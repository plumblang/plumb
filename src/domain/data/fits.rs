use super::{DataError, DenseArtifact, reject_lfs_pointer};
use std::collections::BTreeMap;

pub fn decode(bytes: &[u8]) -> Result<DenseArtifact, DataError> {
    let err = |s: &str| DataError(s.to_owned());
    reject_lfs_pointer(bytes)?;
    let mut fields = BTreeMap::new();
    let mut offset = 0usize;
    'header: loop {
        let block = bytes
            .get(offset..offset + 2880)
            .ok_or_else(|| err("truncated FITS header"))?;
        offset += 2880;
        for (i, card) in block.as_chunks::<80>().0.iter().enumerate() {
            if !card.iter().all(|b| (0x20..=0x7e).contains(b)) {
                return Err(err("non-ASCII FITS header card"));
            }
            let card = std::str::from_utf8(card).map_err(|_| err("invalid FITS card"))?;
            let key = card[..8].trim_end();
            if offset == 2880 && i == 0 && key != "SIMPLE" {
                return Err(err("expected primary FITS SIMPLE card"));
            }
            if key == "END" {
                if card[8..].trim_end() != "" || block[80 * (i + 1)..].iter().any(|b| *b != b' ') {
                    return Err(err("invalid END card or header padding"));
                }
                break 'header;
            }
            match key {
                "BLANK" | "XTENSION" => {
                    return Err(DataError(format!("unsupported FITS keyword {key}")));
                }
                "SIMPLE" | "BITPIX" | "NAXIS" | "NAXIS1" | "NAXIS2" | "BSCALE" | "BZERO" => {
                    let value = card[8..]
                        .strip_prefix("= ")
                        .ok_or_else(|| err("invalid FITS assignment"))?
                        .split('/')
                        .next()
                        .unwrap_or_default()
                        .trim();
                    if fields.insert(key, value).is_some() {
                        return Err(DataError(format!("duplicate FITS keyword {key}")));
                    }
                }
                key if key
                    .strip_prefix("NAXIS")
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit())) =>
                {
                    return Err(err("extra FITS axis"));
                }
                _ => {}
            }
        }
    }
    let get = |k: &str| {
        fields
            .get(k)
            .copied()
            .ok_or_else(|| DataError(format!("missing FITS keyword {k}")))
    };
    if get("SIMPLE")? != "T" {
        return Err(err("expected SIMPLE = T"));
    }
    for (k, v) in [("BSCALE", 1), ("BZERO", 0)] {
        if let Some(s) = fields.get(k)
            && !exact_integer(s, v)
        {
            return Err(DataError(format!("unsupported {k} = {s}")));
        }
    }
    let width = match get("BITPIX")? {
        "-32" => 4,
        "-64" => 8,
        _ => return Err(err("unsupported BITPIX")),
    };
    let dims = match get("NAXIS")? {
        "1" if !fields.contains_key("NAXIS2") => 1,
        "2" => 2,
        _ => return Err(err("unsupported NAXIS")),
    };
    let mut shape = Vec::new();
    let mut count = 1usize;
    for key in ["NAXIS1", "NAXIS2"].iter().take(dims) {
        let n = get(key)?
            .parse::<usize>()
            .ok()
            .filter(|n| *n > 0)
            .ok_or_else(|| err("invalid FITS axis length"))?;
        count = count
            .checked_mul(n)
            .filter(|n| *n <= 1 << 31)
            .ok_or_else(|| err("FITS element count exceeds limit"))?;
        shape.push(n);
    }
    shape.reverse();
    let size = count
        .checked_mul(width)
        .ok_or_else(|| err("FITS size overflow"))?;
    if size.div_ceil(2880).checked_mul(2880) != Some(bytes.len() - offset) {
        return Err(err("incorrect FITS file length"));
    }
    if bytes[offset + size..].iter().any(|b| *b != 0) {
        return Err(err("invalid FITS image padding"));
    }
    let data = bytes[offset..offset + size]
        .chunks_exact(width)
        .enumerate()
        .map(|(i, chunk)| {
            let x = if width == 4 {
                f32::from_be_bytes(chunk.try_into().unwrap()) as f64
            } else {
                f64::from_be_bytes(chunk.try_into().unwrap())
            };
            if x.is_finite() {
                Ok(x)
            } else {
                Err(DataError(format!("non-finite value at flat index {i}")))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(DenseArtifact {
        shape,
        data: data.into(),
        exact: true,
    })
}

fn exact_integer(s: &str, expected: i32) -> bool {
    // Scaling cards are decimal. A value just above one can itself round to one in binary64.
    let s = s.replace(['D', 'd'], "E");
    let (mantissa, exp) = s.split_once(['e', 'E']).unwrap_or((&s, "0"));
    let Ok(exp) = exp.parse::<i32>() else {
        return false;
    };
    let mantissa = mantissa.strip_prefix('+').unwrap_or(mantissa);
    let mantissa = if expected == 0 {
        mantissa.strip_prefix('-').unwrap_or(mantissa)
    } else {
        mantissa
    };
    let (whole, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{whole}{frac}");
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    let digits = digits.trim_start_matches('0');
    if expected == 0 {
        return digits.is_empty();
    }
    digits.trim_end_matches('0') == "1"
        && i64::from(exp) + digits.len() as i64 - 1 == frac.len() as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_primary_images() {
        let valid = include_bytes!("../../../examples/data/synthetic_flux.fits");
        assert_eq!(&*decode(valid).unwrap().data, &[1., 2., 3., 4.]);
        let mut single = valid.to_vec();
        single[80..160].copy_from_slice(format!("{:<80}", "BITPIX  = -32").as_bytes());
        single[2880..].fill(0);
        for (i, x) in [-0.0f32, 1.5, -2.25, f32::MIN_POSITIVE].iter().enumerate() {
            single[2880 + 4 * i..2884 + 4 * i].copy_from_slice(&x.to_be_bytes());
        }
        let d = decode(&single).unwrap();
        assert_eq!(d.data[0].to_bits(), (-0.0f64).to_bits());
        assert_eq!(&d.data[1..], &[1.5, -2.25, f32::MIN_POSITIVE as f64]);
        for card in [
            "BSCALE  = 2",
            "BSCALE  = 1.0000000000000000001",
            "BITPIX  = 16",
            "XTENSION= 'IMAGE'",
            "END     = 1",
            "BLANK   = 0",
        ] {
            let mut bytes = valid.to_vec();
            bytes[400..480].copy_from_slice(format!("{:<80}", "END").as_bytes());
            bytes[320..400].copy_from_slice(format!("{card:<80}").as_bytes());
            assert!(decode(&bytes).is_err(), "{card}");
        }
        let mut nan = valid.to_vec();
        nan[2888..2896].copy_from_slice(&f64::NAN.to_be_bytes());
        assert!(decode(&nan).unwrap_err().to_string().contains("index 1"));
        assert!(decode(&valid[..3000]).is_err());
        let mut trailing = valid.to_vec();
        trailing.resize(8640, 0);
        assert!(decode(&trailing).is_err());
    }
}
