use super::DataError;

fn invalid(reason: &str) -> DataError {
    DataError(format!("invalid FITS Rice tile: {reason}"))
}

struct Bits<'a> {
    bytes: &'a [u8],
    bit: usize,
}

impl Bits<'_> {
    fn read(&mut self, count: u8) -> Result<u32, DataError> {
        let mut value = 0;
        for _ in 0..count {
            let byte = self
                .bytes
                .get(self.bit / 8)
                .ok_or_else(|| invalid("truncated stream"))?;
            value = (value << 1) | u32::from((byte >> (7 - self.bit % 8)) & 1);
            self.bit += 1;
        }
        Ok(value)
    }
}

pub(super) fn decode(
    input: &[u8],
    pixels: usize,
    width: usize,
    block: usize,
) -> Result<Vec<u8>, DataError> {
    let (selector_bits, direct) = match width {
        1 => (3, 7),
        2 => (4, 15),
        4 => (5, 26),
        _ => return Err(invalid("unsupported pixel width")),
    };
    let mut bits = Bits {
        bytes: input,
        bit: 0,
    };
    let pixel_bits = (width * 8) as u8;
    let mut last = bits.read(pixel_bits)?;
    let mut output = Vec::new();
    for start in (0..pixels).step_by(block) {
        let selector = bits.read(selector_bits)?;
        if selector > direct {
            return Err(invalid("reserved block selector"));
        }
        for index in start..(start + block).min(pixels) {
            let mapped = match selector {
                0 => 0,
                n if n == direct => bits.read(pixel_bits)?,
                n => {
                    let shift = n - 1;
                    let max = (u32::MAX >> (32 - u32::from(pixel_bits))) >> shift;
                    let mut quotient = 0;
                    while bits.read(1)? == 0 {
                        if quotient == max {
                            return Err(invalid("out-of-range Rice difference"));
                        }
                        quotient += 1;
                    }
                    (quotient << shift) | bits.read(shift as u8)?
                }
            };
            if index == 0 && mapped != 0 {
                return Err(invalid("first pixel difference must be zero"));
            }
            // Signed differences are zigzag mapped and accumulated modulo the pixel width.
            let delta = (mapped >> 1) ^ 0u32.wrapping_sub(mapped & 1);
            last = last.wrapping_add(delta);
            output.extend_from_slice(&last.to_be_bytes()[4 - width..]);
        }
    }
    let padding = (8 - bits.bit % 8) % 8;
    if bits.read(padding as u8)? != 0 || bits.bit / 8 != input.len() {
        return Err(invalid("nonzero padding or trailing bytes"));
    }
    Ok(output)
}
