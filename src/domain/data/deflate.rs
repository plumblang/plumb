use super::DataError;

fn invalid(reason: &str) -> DataError {
    DataError(format!("invalid gzip tile: {reason}"))
}

pub(super) fn gzip(mut input: &[u8], expected: usize) -> Result<Vec<u8>, DataError> {
    let mut output = Vec::new();
    while !input.is_empty() {
        let header_end = gzip_header(input)?;
        let start = output.len();
        let consumed = inflate(&input[header_end..], &mut output, expected, start)?;
        let trailer = input
            .get(header_end + consumed..)
            .ok_or_else(|| invalid("missing trailer"))?;
        let Some((footer, rest)) = trailer.split_first_chunk::<8>() else {
            return Err(invalid("truncated trailer"));
        };
        let member = &output[start..];
        if u32::from_le_bytes(footer[..4].try_into().unwrap()) != crc32(member) {
            return Err(invalid("CRC32 mismatch"));
        }
        if u32::from_le_bytes(footer[4..].try_into().unwrap()) != member.len() as u32 {
            return Err(invalid("ISIZE mismatch"));
        }
        input = rest;
    }
    if output.len() != expected {
        return Err(invalid("decoded size does not match tile dimensions"));
    }
    Ok(output)
}

fn gzip_header(input: &[u8]) -> Result<usize, DataError> {
    let Some((header, mut rest)) = input.split_first_chunk::<10>() else {
        return Err(invalid("truncated header"));
    };
    let flags = header[3];
    if header[..3] != [0x1f, 0x8b, 8] || flags & 0xe0 != 0 {
        return Err(invalid("unsupported header"));
    }
    if flags & 4 != 0 {
        let (length, extra) = rest
            .split_first_chunk::<2>()
            .ok_or_else(|| invalid("truncated extra field"))?;
        rest = extra
            .get(usize::from(u16::from_le_bytes(*length))..)
            .ok_or_else(|| invalid("truncated extra field"))?;
    }
    for flag in [8, 16] {
        if flags & flag != 0 {
            let end = rest
                .iter()
                .position(|&byte| byte == 0)
                .ok_or_else(|| invalid("unterminated header string"))?;
            rest = &rest[end + 1..];
        }
    }
    let mut end = input.len() - rest.len();
    if flags & 2 != 0 {
        let Some(checksum) = rest.first_chunk::<2>() else {
            return Err(invalid("truncated header CRC"));
        };
        if u16::from_le_bytes(*checksum) != crc32(&input[..end]) as u16 {
            return Err(invalid("header CRC mismatch"));
        }
        end += 2;
    }
    Ok(end)
}

fn crc32(bytes: &[u8]) -> u32 {
    const TABLE: [u32; 256] = {
        let mut table = [0; 256];
        let mut i = 0;
        while i < table.len() {
            let mut crc = i as u32;
            let mut bit = 0;
            while bit < 8 {
                crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                bit += 1;
            }
            table[i] = crc;
            i += 1;
        }
        table
    };
    !bytes.iter().fold(!0, |crc, &byte| {
        (crc >> 8) ^ TABLE[((crc as u8) ^ byte) as usize]
    })
}

struct Bits<'a> {
    rest: &'a [u8],
    byte: u8,
    remaining: u8,
}

impl Bits<'_> {
    fn read(&mut self, n: u8) -> Result<u16, DataError> {
        let mut value = 0;
        let mut read = 0;
        while read < n {
            if self.remaining == 0 {
                let (&byte, rest) = self
                    .rest
                    .split_first()
                    .ok_or_else(|| invalid("truncated DEFLATE stream"))?;
                self.rest = rest;
                self.byte = byte;
                self.remaining = 8;
            }
            let take = self.remaining.min(n - read);
            let part = (u16::from(self.byte) >> (8 - self.remaining)) & ((1 << take) - 1);
            value |= part << read;
            self.remaining -= take;
            read += take;
        }
        Ok(value)
    }
}

#[derive(Debug)]
struct Huffman {
    counts: [u16; 16],
    symbols: Vec<u16>,
    max: u8,
}

impl Huffman {
    fn new(lengths: &[u8], allow_single: bool, allow_empty: bool) -> Result<Self, DataError> {
        let mut counts = [0; 16];
        for &length in lengths.iter().filter(|&&length| length != 0) {
            counts[usize::from(length)] += 1;
        }
        let max = lengths.iter().copied().max().unwrap_or(0);
        let mut available = 1i32;
        let mut offsets = [0; 16];
        for len in 1..=15 {
            available = 2 * available - i32::from(counts[len]);
            if available < 0 {
                return Err(invalid("oversubscribed Huffman tree"));
            }
            offsets[len] = offsets[len - 1] + counts[len - 1];
        }
        if available != 0 && !(allow_single && max == 1 || allow_empty && max == 0) {
            return Err(invalid("incomplete Huffman tree"));
        }
        let mut symbols = vec![0; lengths.len() - lengths.iter().filter(|&&n| n == 0).count()];
        for (symbol, &length) in lengths.iter().enumerate().filter(|(_, n)| **n != 0) {
            let offset = &mut offsets[usize::from(length)];
            symbols[usize::from(*offset)] = symbol as u16;
            *offset += 1;
        }
        Ok(Self {
            counts,
            symbols,
            max,
        })
    }

    fn symbol(&self, bits: &mut Bits<'_>) -> Result<u16, DataError> {
        // Canonical codes are ordered by length and then by symbol index.
        let (mut code, mut first, mut index) = (0u16, 0u16, 0usize);
        for len in 1..=usize::from(self.max) {
            code = (code << 1) | bits.read(1)?;
            let count = self.counts[len];
            if code - first < count {
                return Ok(self.symbols[index + usize::from(code - first)]);
            }
            index += usize::from(count);
            first = (first + count) << 1;
        }
        Err(invalid("invalid Huffman symbol"))
    }
}

fn fixed() -> Result<(Huffman, Huffman), DataError> {
    let mut lengths = [8; 288];
    lengths[144..256].fill(9);
    lengths[256..280].fill(7);
    Ok((
        Huffman::new(&lengths, false, false)?,
        Huffman::new(&[5; 32], false, false)?,
    ))
}

fn dynamic(bits: &mut Bits<'_>) -> Result<(Huffman, Huffman), DataError> {
    let literals = usize::from(bits.read(5)?) + 257;
    let distances = usize::from(bits.read(5)?) + 1;
    let codes = usize::from(bits.read(4)?) + 4;
    if literals > 286 {
        return Err(invalid("reserved literal count"));
    }
    if distances > 30 {
        return Err(invalid("reserved distance count"));
    }
    const ORDER: [usize; 19] = [
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
    ];
    let mut code_lengths = [0; 19];
    for &symbol in &ORDER[..codes] {
        code_lengths[symbol] = bits.read(3)? as u8;
    }
    let tree = Huffman::new(&code_lengths, false, false)?;
    let total = literals + distances;
    let mut lengths = Vec::with_capacity(total);
    while lengths.len() < total {
        let (length, count) = match tree.symbol(bits)? {
            16 => (
                *lengths
                    .last()
                    .ok_or_else(|| invalid("missing previous code length"))?,
                bits.read(2)? + 3,
            ),
            17 => (0, bits.read(3)? + 3),
            18 => (0, bits.read(7)? + 11),
            length => (length as u8, 1),
        };
        let end = lengths.len() + usize::from(count);
        if end > total {
            return Err(invalid("excess Huffman code lengths"));
        }
        lengths.resize(end, length);
    }
    if lengths[256] == 0 {
        return Err(invalid("missing end-of-block code"));
    }
    Ok((
        Huffman::new(&lengths[..literals], true, false)?,
        Huffman::new(&lengths[literals..], true, true)?,
    ))
}

fn inflate(
    input: &[u8],
    output: &mut Vec<u8>,
    max: usize,
    member_start: usize,
) -> Result<usize, DataError> {
    let mut bits = Bits {
        rest: input,
        byte: 0,
        remaining: 0,
    };
    loop {
        let last = bits.read(1)? == 1;
        match bits.read(2)? {
            0 => {
                bits.remaining = 0;
                let length = bits.read(16)?;
                if bits.read(16)? != !length {
                    return Err(invalid("stored block length mismatch"));
                }
                let n = usize::from(length);
                let (block, rest) = bits
                    .rest
                    .split_at_checked(n)
                    .ok_or_else(|| invalid("truncated stored block"))?;
                if n > max - output.len() {
                    return Err(invalid("decoded data exceed tile size"));
                }
                output.extend_from_slice(block);
                bits.rest = rest;
            }
            kind @ (1 | 2) => {
                let (literals, distances) = if kind == 1 {
                    fixed()?
                } else {
                    dynamic(&mut bits)?
                };
                compressed_block(&mut bits, output, max, member_start, &literals, &distances)?;
            }
            _ => return Err(invalid("reserved DEFLATE block type")),
        }
        if last {
            return Ok(input.len() - bits.rest.len());
        }
    }
}

fn compressed_block(
    bits: &mut Bits<'_>,
    output: &mut Vec<u8>,
    max: usize,
    member_start: usize,
    literals: &Huffman,
    distances: &Huffman,
) -> Result<(), DataError> {
    const LENGTHS: [u16; 29] = [
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
        131, 163, 195, 227, 258,
    ];
    loop {
        match literals.symbol(bits)? {
            n @ 0..=255 if output.len() < max => output.push(n as u8),
            0..=255 => return Err(invalid("decoded data exceed tile size")),
            256 => return Ok(()),
            n @ 257..=285 => {
                let index = n - 257;
                let extra = if index < 8 || index == 28 {
                    0
                } else {
                    (index / 4 - 1) as u8
                };
                let length = usize::from(LENGTHS[usize::from(index)] + bits.read(extra)?);
                let code = distances.symbol(bits)?;
                let distance = match code {
                    0..=3 => usize::from(code) + 1,
                    4..=29 => {
                        let extra = (code / 2 - 1) as u8;
                        (usize::from(2 + (code & 1)) << extra) + 1 + usize::from(bits.read(extra)?)
                    }
                    _ => return Err(invalid("reserved DEFLATE distance")),
                };
                if distance > output.len() - member_start {
                    return Err(invalid("DEFLATE distance precedes member output"));
                }
                if length > max - output.len() {
                    return Err(invalid("decoded data exceed tile size"));
                }
                for _ in 0..length {
                    output.push(output[output.len() - distance]);
                }
            }
            _ => return Err(invalid("reserved DEFLATE length")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independently_encoded_dynamic_and_stored_blocks() {
        // gzip.compress(b"a" * 6000, mtime=0)
        let dynamic = [
            31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 237, 193, 49, 1, 0, 0, 0, 194, 160, 172, 235, 95,
            194, 16, 190, 64, 1, 0, 0, 0, 0, 0, 175, 1, 155, 223, 169, 41, 112, 23, 0, 0,
        ];
        let mut stored = vec![31, 139, 8, 0, 0, 0, 0, 0, 4, 255, 1, 16, 0, 239, 255];
        stored.extend([0; 16]);
        stored.extend([85, 75, 187, 236, 16, 0, 0, 0]);
        assert_eq!(gzip(&dynamic, 6000).unwrap(), vec![b'a'; 6000]);
        assert_eq!(gzip(&stored, 16).unwrap(), vec![0; 16]);
        let mut combined = stored.clone();
        combined.extend(dynamic);
        assert_eq!(
            gzip(&combined, 6016).unwrap(),
            [vec![0; 16], vec![b'a'; 6000]].concat()
        );
        assert!(gzip(&dynamic, 5999).unwrap_err().0.contains("tile size"));
        assert!(
            gzip(&dynamic, 6001)
                .unwrap_err()
                .0
                .contains("tile dimensions")
        );
        stored[13] = 0;
        assert!(
            gzip(&stored, 16)
                .unwrap_err()
                .0
                .contains("stored block length")
        );
    }

    #[test]
    fn refuses_reserved_dynamic_distance_counts() {
        for count in [31u16, 32] {
            let header = ((count - 1) << 5).to_le_bytes();
            let mut bits = Bits {
                rest: &header,
                byte: 0,
                remaining: 0,
            };
            assert_eq!(
                dynamic(&mut bits).unwrap_err().0,
                "invalid gzip tile: reserved distance count"
            );
        }
    }

    #[test]
    fn optional_gzip_header_and_truncated_or_trailing_data() {
        // gzip.compress(b"\x00", mtime=0), with all optional header fields added.
        let mut gzip_bytes = vec![31, 139, 8, 31, 0, 0, 0, 0, 0, 255, 2, 0, 88, 89];
        gzip_bytes.extend(b"tile\0metadata\0");
        gzip_bytes.extend((crc32(&gzip_bytes) as u16).to_le_bytes());
        gzip_bytes.extend([99, 0, 0, 141, 239, 2, 210, 1, 0, 0, 0]);
        assert_eq!(gzip(&gzip_bytes, 1).unwrap(), [0]);
        for len in 0..gzip_bytes.len() {
            assert!(gzip(&gzip_bytes[..len], 1).is_err(), "length {len}");
        }
        let mut trailing = gzip_bytes.clone();
        trailing.push(0);
        assert!(gzip(&trailing, 1).is_err());
        gzip_bytes[12] ^= 1;
        assert!(
            gzip(&gzip_bytes, 1)
                .unwrap_err()
                .0
                .contains("header CRC mismatch")
        );
    }
}
