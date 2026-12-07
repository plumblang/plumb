use super::fits::{Column, ColumnType, Hdu, Numeric, TableLayout};
use super::{DataError, DenseArtifact, deflate, rice};
use std::borrow::Cow;
use std::ops::Range;

const MAX_TILED_PIXELS: usize = 1 << 24;
const MAX_TILE_BYTES: usize = 32 << 20;
const MAX_HEAP_EXPANSION_RATIO: usize = 2048;
const MIN_DECODED_BUDGET: usize = 1 << 20;

#[derive(Clone, Copy)]
enum Compression {
    Raw,
    Gzip,
    ShuffledGzip,
    Rice { block: usize },
}

fn invalid(reason: &str) -> DataError {
    DataError(format!("invalid FITS tiled image: {reason}"))
}

struct Image {
    shape: Vec<usize>,
    width: usize,
    height: usize,
    tile_width: usize,
    tile_height: usize,
    numeric: Numeric,
    compression: Compression,
}

impl Image {
    fn read(hdu: &Hdu<'_>) -> Result<Self, DataError> {
        let h = &hdu.header;
        for (key, expected) in [("ZSCALE", 1), ("ZZERO", 0), ("BSCALE", 1), ("BZERO", 0)] {
            h.identity(key, expected)?;
        }
        if h.optional("ZTABLE").is_some_and(|v| v != "F") {
            return Err(invalid("compressed binary tables are unsupported"));
        }
        // NO_DITHER describes a quantizer when scale/zero columns are present.
        if !matches!(
            h.string("ZQUANTIZ")?.as_deref(),
            None | Some("NONE" | "NO_DITHER")
        ) {
            return Err(invalid("lossy or unsupported ZQUANTIZ"));
        }
        if ["ZBLANK", "BLANK", "ZMASKCMP", "ZDITHER0"]
            .iter()
            .any(|key| h.has(key))
        {
            return Err(invalid("null pixels, masks and dithering are unsupported"));
        }
        let numeric = match h.get("ZBITPIX")? {
            "-32" => Numeric::F32,
            "-64" => Numeric::F64,
            "8" => Numeric::U8,
            "16" => Numeric::I16,
            "32" => Numeric::I32,
            _ => return Err(invalid("unsupported ZBITPIX")),
        };
        let dims = h.number("ZNAXIS")?;
        if !matches!(dims, 1 | 2) {
            return Err(invalid("ZNAXIS must be 1 or 2"));
        }
        h.check_indices("ZNAXIS", dims)?;
        h.check_indices("ZTILE", dims)?;
        let width = h.positive("ZNAXIS1")?;
        let height = if dims == 2 { h.positive("ZNAXIS2")? } else { 1 };
        let pixels = width as u128 * height as u128;
        if pixels > MAX_TILED_PIXELS as u128 {
            return Err(DataError(format!(
                "tiled FITS image has {pixels} pixels, exceeding Plumb's limit of {MAX_TILED_PIXELS} pixels"
            )));
        }
        let tile = |key, default| {
            if h.has(key) {
                h.positive(key)
            } else {
                Ok(default)
            }
        };
        let tile_width = tile("ZTILE1", width)?;
        let tile_height = tile("ZTILE2", 1)?;
        let tile_bytes = width.min(tile_width) * height.min(tile_height) * numeric.width();
        if tile_bytes > MAX_TILE_BYTES {
            return Err(DataError(format!(
                "tiled FITS tile requires {tile_bytes} bytes, exceeding Plumb's per-tile limit of {MAX_TILE_BYTES} bytes"
            )));
        }
        let compression = match h.string("ZCMPTYPE")?.as_deref() {
            Some("NOCOMPRESS") => Compression::Raw,
            Some("GZIP_1") => Compression::Gzip,
            Some("GZIP_2") => Compression::ShuffledGzip,
            Some("RICE_1") if matches!(numeric, Numeric::U8 | Numeric::I16 | Numeric::I32) => {
                h.check_indices("ZNAME", 2)?;
                h.check_indices("ZVAL", 2)?;
                for (key, expected) in [("ZNAME1", "BLOCKSIZE"), ("ZNAME2", "BYTEPIX")] {
                    if h.string(key)?.is_some_and(|name| name != expected) {
                        return Err(invalid("unsupported Rice parameter name"));
                    }
                }
                let block = tile("ZVAL1", 32)?;
                let bytepix = tile("ZVAL2", 4)?;
                if !matches!(block, 16 | 32) || bytepix != numeric.width() {
                    return Err(invalid("unsupported Rice BLOCKSIZE or BYTEPIX"));
                }
                Compression::Rice { block }
            }
            Some("RICE_1") => return Err(invalid("Rice requires integer pixels")),
            _ => return Err(invalid("unsupported ZCMPTYPE")),
        };
        if !matches!(compression, Compression::Rice { .. }) {
            h.check_indices("ZNAME", 0)?;
            h.check_indices("ZVAL", 0)?;
        }
        let shape = if dims == 2 {
            vec![height, width]
        } else {
            vec![width]
        };
        Ok(Self {
            shape,
            width,
            height,
            tile_width,
            tile_height,
            numeric,
            compression,
        })
    }

    fn write_tile(
        &self,
        input: Tile<'_>,
        target: &mut [f64],
        width: usize,
        height: usize,
    ) -> Result<(), DataError> {
        let pixels = width * height;
        let pixel_bytes = self.numeric.width();
        let size = pixels * pixel_bytes;
        let (bytes, shuffled) = match input {
            Tile::Raw(bytes) => (Cow::Borrowed(bytes), false),
            Tile::Compressed(bytes) => match self.compression {
                Compression::Raw => (Cow::Borrowed(bytes), false),
                Compression::Gzip => (Cow::Owned(deflate::gzip(bytes, size)?), false),
                Compression::ShuffledGzip => (Cow::Owned(deflate::gzip(bytes, size)?), true),
                Compression::Rice { block } => (
                    Cow::Owned(rice::decode(bytes, pixels, pixel_bytes, block)?),
                    false,
                ),
            },
        };
        if bytes.len() != size {
            return Err(invalid("decoded size does not match tile dimensions"));
        }
        let mut unshuffled = [0; 8];
        let target_pixels = target
            .chunks_mut(self.width)
            .take(height)
            .flat_map(|row| &mut row[..width]);
        for (i, (pixel, target)) in bytes
            .chunks_exact(pixel_bytes)
            .zip(target_pixels)
            .enumerate()
        {
            let value = if shuffled {
                for (j, byte) in unshuffled[..pixel_bytes].iter_mut().enumerate() {
                    *byte = bytes[j * pixels + i];
                }
                self.numeric.value(&unshuffled[..pixel_bytes])
            } else {
                self.numeric.value(pixel)
            };
            if !value.is_finite() {
                return Err(invalid("non-finite decoded float"));
            }
            *target = value;
        }
        Ok(())
    }
}

enum Tile<'a> {
    Compressed(&'a [u8]),
    Raw(&'a [u8]),
}

struct Tiles<'a, 'b> {
    heap: &'a [u8],
    compressed: &'b Column,
    fallback: Option<&'b Column>,
}

impl<'a, 'b> Tiles<'a, 'b> {
    fn new(hdu: &Hdu<'a>, layout: &'b TableLayout, numeric: Numeric) -> Result<Self, DataError> {
        let heap_start = if hdu.header.has("THEAP") {
            hdu.header.number("THEAP")?
        } else {
            layout.table_end
        };
        if heap_start < layout.table_end {
            return Err(invalid("THEAP precedes end of table rows"));
        }
        let heap = hdu
            .data
            .get(heap_start..)
            .ok_or_else(|| invalid("THEAP lies outside HDU data"))?;
        let mut compressed = None;
        let mut fallback = None;
        for column in &layout.columns {
            match (&*column.name, column.ty) {
                (
                    "COMPRESSED_DATA",
                    ColumnType::Descriptor {
                        element: Numeric::U8,
                        ..
                    },
                ) => {
                    compressed = Some(column);
                }
                ("UNCOMPRESSED_DATA", ColumnType::Descriptor { element, .. })
                    if element == Numeric::U8 || element == numeric =>
                {
                    fallback = Some(column);
                }
                _ => return Err(invalid("unsupported tile column or descriptor type")),
            }
        }
        Ok(Self {
            heap,
            compressed: compressed.ok_or_else(|| invalid("missing COMPRESSED_DATA column"))?,
            fallback,
        })
    }

    fn descriptor(&self, row: &[u8], column: &Column) -> Result<Range<usize>, DataError> {
        let bytes = &row[column.start..column.end];
        let ColumnType::Descriptor { word, element, max } = column.ty else {
            unreachable!("tile columns have variable-length array descriptors");
        };
        let signed = |b: &[u8]| {
            let n = if word == 4 {
                i64::from(i32::from_be_bytes(b.try_into().unwrap()))
            } else {
                i64::from_be_bytes(b.try_into().unwrap())
            };
            usize::try_from(n).map_err(|_| invalid("negative or oversized heap descriptor"))
        };
        let count = signed(&bytes[..word])?;
        let offset = signed(&bytes[word..])?;
        if max.is_some_and(|n| count > n) {
            return Err(invalid("heap descriptor exceeds TFORM maximum"));
        }
        let end = count
            .checked_mul(element.width())
            .and_then(|n| offset.checked_add(n))
            .ok_or_else(|| invalid("heap descriptor size overflow"))?;
        if end > self.heap.len() {
            return Err(invalid("heap descriptor is outside the FITS heap"));
        }
        Ok(offset..end)
    }

    fn read(&self, row: &[u8]) -> Result<(Tile<'a>, Range<usize>), DataError> {
        let compressed = self.descriptor(row, self.compressed)?;
        let raw = self
            .fallback
            .map(|column| self.descriptor(row, column))
            .transpose()?
            .unwrap_or_default();
        match (compressed.is_empty(), raw.is_empty()) {
            (false, true) => Ok((Tile::Compressed(&self.heap[compressed.clone()]), compressed)),
            (true, false) => Ok((Tile::Raw(&self.heap[raw.clone()]), raw)),
            _ => Err(invalid(
                "each tile requires exactly one nonempty data descriptor",
            )),
        }
    }
}

pub(super) fn decode(hdu: &Hdu<'_>) -> Result<DenseArtifact, DataError> {
    let image = Image::read(hdu)?;
    let layout = TableLayout::read(&hdu.header, true)?;
    let across = image.width.div_ceil(image.tile_width);
    let down = image.height.div_ceil(image.tile_height);
    if across * down != layout.row_count {
        return Err(invalid("NAXIS2 does not match the tile grid"));
    }
    let tiles = Tiles::new(hdu, &layout, image.numeric)?;
    let pixels = image.width * image.height;
    let heap_len = tiles.heap.len();
    let decoded_bytes = pixels * image.numeric.width();
    let heap_budget = heap_len
        .saturating_mul(MAX_HEAP_EXPANSION_RATIO)
        .max(MIN_DECODED_BUDGET);
    if decoded_bytes > heap_budget {
        return Err(DataError(format!(
            "tiled FITS image expands {heap_len} compressed heap bytes to {decoded_bytes} bytes, exceeding Plumb's {MAX_HEAP_EXPANSION_RATIO}:1 limit; store it with smaller tiles or uncompressed"
        )));
    }
    let mut rows = hdu.data[..layout.table_end].chunks_exact(layout.row_bytes);
    // Validate the entire heap layout before allocating or inflating any pixels.
    let mut spans = Vec::with_capacity(layout.row_count);
    for (index, row) in rows.clone().enumerate() {
        let (_, span) = tiles.read(row)?;
        spans.push((span.start, span.end, index + 1));
    }
    spans.sort_unstable();
    for pair in spans.windows(2) {
        let [(_, end, a), (offset, _, b)] = [pair[0], pair[1]];
        if end > offset {
            return Err(DataError(format!(
                "FITS tile {b} overlaps tile {a} in the FITS heap; each tile must occupy distinct bytes"
            )));
        }
    }
    drop(spans);
    let mut data = vec![0.; pixels];
    for y in (0..image.height).step_by(image.tile_height) {
        let height = image.tile_height.min(image.height - y);
        for x in (0..image.width).step_by(image.tile_width) {
            let width = image.tile_width.min(image.width - x);
            let (tile, _) = tiles.read(rows.next().unwrap())?;
            image.write_tile(tile, &mut data[y * image.width + x..], width, height)?;
        }
    }
    Ok(DenseArtifact {
        shape: image.shape,
        data: data.into(),
        exact: true,
    })
}
