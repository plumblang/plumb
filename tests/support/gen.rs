//! Deterministic xorshift64 generator for seeded algebraic families. No external randomness.

use super::oracle::{Rat, rat};

#[derive(Clone, Debug)]
pub struct Gen {
    state: u64,
}

impl Gen {
    pub fn new(seed: u64) -> Gen {
        Gen {
            state: seed.max(1) ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    /// Uniform integer in `lo..=hi`.
    pub fn int(&mut self, lo: i128, hi: i128) -> i128 {
        assert!(lo <= hi, "HARNESS: empty generator range");
        let span = (hi - lo + 1) as u128;
        lo + (u128::from(self.next_u64()) % span) as i128
    }

    /// Non-zero rational `p / q` with `1 <= |p| <= max_num`, `1 <= q <= max_den`.
    pub fn nonzero_rat(&mut self, max_num: i128, max_den: i128) -> Rat {
        let p = self.int(1, max_num);
        let sign = if self.next_u64() & 1 == 0 { 1 } else { -1 };
        rat(sign * p, self.int(1, max_den))
    }

    pub fn rat(&mut self, max_num: i128, max_den: i128) -> Rat {
        rat(self.int(-max_num, max_num), self.int(1, max_den))
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.int(0, items.len() as i128 - 1) as usize]
    }
}

/// The seeds every family test iterates; fixed so failures reproduce exactly.
pub fn seeds() -> impl Iterator<Item = u64> {
    (1..=32u64).map(|i| i.wrapping_mul(0x2545_F491_4F6C_DD1D))
}
