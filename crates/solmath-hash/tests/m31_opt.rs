//! Differential test (100,000 random + boundary inputs) for the optimised
//! M31 width-24 Poseidon2 kernel.
#![cfg(feature = "m31")]
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::Permutation;
use solmath_fields::{M31, P};
use solmath_hash::poseidon2::m31 as poseidon2;

const N: usize = 100_000;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn limb(&mut self) -> u32 {
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => P - 1,
            3 => P - 2,
            _ => (self.next() % P as u64) as u32,
        }
    }
    fn limbs<const K: usize>(&mut self) -> [u32; K] {
        core::array::from_fn(|_| self.limb())
    }
}

fn m(x: u32) -> M31 {
    M31::new(x).unwrap()
}

#[test]
fn poseidon2_m31_100k_matches_plonky3() {
    let reference = default_mersenne31_poseidon2_24();
    let mut r = Rng(303);
    for k in 0..N {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [P - 1; 24],
            2 => [1; 24],
            3 => core::array::from_fn(|i| if i % 2 == 0 { P - 1 } else { 0 }),
            _ => r.limbs(),
        };
        let mut got = a.map(m);
        poseidon2::permute(&mut got);
        let want = reference.permute(a.map(Mersenne31::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}
