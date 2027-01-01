//! Differential tests for the optimised Goldilocks Poseidon2 code against
//! `u128` arithmetic and the previous implementation in `oracle_ed968ae`.
#![cfg(feature = "goldilocks")]
#![allow(clippy::needless_range_loop)]

#[allow(dead_code, unused_imports, clippy::all)]
#[path = "../src/poseidon2/goldilocks.rs"]
mod gl_p2;

use solmath_fields::{goldilocks::P, Goldilocks};

const N: usize = 1_000_000;
const EPS: u64 = 0xFFFF_FFFF;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn any(&mut self) -> u64 {
        match self.next() % 16 {
            0 => EDGES[(self.next() % EDGES.len() as u64) as usize],
            1 => self.next() & EPS,
            2 => self.next() << 32,
            3 => (self.next() << 32) | (self.next() % 4),
            4 => u64::MAX - (self.next() % (1 << 33)),
            5 => P.wrapping_add(self.next() % 8).wrapping_sub(4),
            _ => self.next(),
        }
    }
    fn canon(&mut self) -> u64 {
        self.any() % P
    }
}

const EDGES: [u64; 28] = [
    0,
    1,
    2,
    3,
    7,
    EPS - 1,
    EPS,
    EPS + 1,
    EPS + 2,
    (1 << 33) - 1,
    1 << 33,
    (1 << 63) - 1,
    1 << 63,
    (1 << 63) + 1,
    P - 2,
    P - 1,
    P,
    P + 1,
    P + 2,
    0xFFFF_FFFF_0000_0000 - 1,
    0xFFFF_FFFE_FFFF_FFFF,
    0xFFFF_FFFE_0000_0001,
    0x0000_0001_0000_0001,
    0x8000_0000_8000_0000,
    0xFFFF_FFFF_7FFF_FFFF,
    u64::MAX - 2,
    u64::MAX - 1,
    u64::MAX,
];

fn mulmod(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % P as u128) as u64
}

#[allow(dead_code, unused_imports, clippy::all)]
#[path = "../../solmath-fields/tests/oracle_ed968ae/mod.rs"]
mod old;

#[test]
fn sbox_matches_previous() {
    let mut r = Rng(0x1006);
    for i in 0..N + EDGES.len() {
        let x = if i < EDGES.len() { EDGES[i] } else { r.any() };
        let want = mulmod(mulmod(mulmod(x, x), mulmod(x, x)), mulmod(mulmod(x, x), x));
        assert_eq!(gl_p2::sbox(x), want, "sbox {x:#x}");
        assert_eq!(gl_p2::sbox(x % P), old::poseidon2::sbox(x % P));
    }
}

/// The linear layers of the Poseidon2 rounds against a `u128` model, on lanes
/// drawn from the edge values, including the cases in which the lane sum or
/// an intermediate negation is zero.
#[test]
fn poseidon2_linear_layers_match_model() {
    use gl_p2 as p2;
    const ROUNDS: usize = 400_000;
    fn mulm(a: u64, b: u64) -> u64 {
        ((a as u128 * b as u128) % P as u128) as u64
    }
    fn addm(a: u64, b: u64) -> u64 {
        ((a as u128 + b as u128) % P as u128) as u64
    }
    fn negm(a: u64) -> u64 {
        (P - a) % P
    }
    fn pow7(x: u64) -> u64 {
        let x2 = mulm(x, x);
        let x3 = mulm(x2, x);
        mulm(mulm(x3, x3), x)
    }
    // (numerator, log2 of the denominator) of each diagonal entry.
    fn diag(v: (i64, u32)) -> u64 {
        let num = if v.0 < 0 {
            negm((-v.0) as u64)
        } else {
            v.0 as u64
        };
        let den = Goldilocks::new(if v.1 == 32 { 1u64 << 32 } else { 1u64 << v.1 }).unwrap();
        mulm(num, den.try_inv().unwrap().get())
    }
    const M4: [[u64; 4]; 4] = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];
    let mut r = Rng(0x1008);
    // block4 on every combination of a short edge list, then on mixed lanes.
    let short = [
        0u64,
        1,
        2,
        P - 1,
        P - 2,
        P.div_ceil(2),
        (P - 1) / 2,
        1 << 32,
        (1 << 32) - 1,
        P - (1 << 32),
    ];
    let check4 = |x: [u64; 4]| {
        let got = p2::block4(x[0], x[1], x[2], x[3]);
        for i in 0..4 {
            let mut want = 0u64;
            for j in 0..4 {
                want = addm(want, mulm(M4[i][j], x[j]));
            }
            assert_eq!(got[i], want, "block4 {x:?} lane {i}");
        }
    };
    for &a in &short {
        for &b in &short {
            for &c in &short {
                for &d in &short {
                    check4([a, b, c, d]);
                }
            }
        }
    }
    for _ in 0..ROUNDS {
        check4([r.canon(), r.canon(), r.canon(), r.canon()]);
    }
    macro_rules! width {
        ($w:literal, $m:ident, $v:expr) => {{
            let v: [(i64, u32); $w] = $v;
            let d: [u64; $w] = core::array::from_fn(|i| diag(v[i]));
            for it in 0..ROUNDS {
                // Lanes from the edge list three times out of four.
                let s: [u64; $w] = core::array::from_fn(|_| {
                    if r.next() % 4 == 0 {
                        r.canon()
                    } else {
                        short[(r.next() % short.len() as u64) as usize]
                    }
                });
                // External layer: circ(2 M4, M4, ..., M4).
                let mut e = s;
                p2::$m::ext_linear(&mut e);
                let mut blocks = [[0u64; 4]; $w / 4];
                for (k, blk) in blocks.iter_mut().enumerate() {
                    for i in 0..4 {
                        for j in 0..4 {
                            blk[i] = addm(blk[i], mulm(M4[i][j], s[4 * k + j]));
                        }
                    }
                }
                for k in 0..$w / 4 {
                    for i in 0..4 {
                        let mut want = blocks[k][i];
                        for blk in blocks.iter() {
                            want = addm(want, blk[i]);
                        }
                        assert_eq!(
                            e[4 * k + i],
                            want,
                            "ext_linear width {} lane {}",
                            $w,
                            4 * k + i
                        );
                    }
                }
                // Negated lane sum.
                let mut rest = 0u64;
                for &x in &s[1..] {
                    rest = addm(rest, x);
                }
                assert_eq!(p2::$m::neg_sum_rest(&s), negm(rest));
                // Partial round. Every third case forces `sum = 0`, every
                // third case `x0 = 0`.
                let rc = match it % 3 {
                    1 => negm(s[0]),
                    _ => r.canon(),
                };
                let x0 = pow7(addm(s[0], rc));
                let nrest = match it % 3 {
                    0 => x0,
                    _ => negm(rest),
                };
                let sum = addm(x0, negm(nrest));
                let mut t = s;
                let got = p2::$m::partial_step(&mut t, nrest, rc);
                let mut new_rest = 0u64;
                for i in 0..$w {
                    let lane = if i == 0 { x0 } else { s[i] };
                    let want = addm(sum, mulm(d[i], lane));
                    assert_eq!(t[i], want, "partial_step width {} lane {i} case {it}", $w);
                    if i > 0 {
                        new_rest = addm(new_rest, want);
                    }
                }
                assert_eq!(got, negm(new_rest), "partial_step width {} rest", $w);
            }
        }};
    }
    width!(
        8,
        w8,
        [
            (-2, 0),
            (1, 0),
            (2, 0),
            (1, 1),
            (3, 0),
            (-1, 1),
            (-3, 0),
            (-4, 0)
        ]
    );
    width!(
        12,
        w12,
        [
            (-2, 0),
            (1, 0),
            (2, 0),
            (1, 1),
            (3, 0),
            (4, 0),
            (-1, 1),
            (-3, 0),
            (-4, 0),
            (1, 2),
            (-1, 2),
            (1, 3)
        ]
    );
    width!(
        16,
        w16,
        [
            (-2, 0),
            (1, 0),
            (2, 0),
            (1, 1),
            (3, 0),
            (4, 0),
            (-1, 1),
            (-3, 0),
            (-4, 0),
            (1, 3),
            (1, 4),
            (1, 5),
            (-1, 3),
            (-1, 4),
            (-1, 5),
            (1, 32)
        ]
    );
}

#[test]
fn poseidon2_matches_previous() {
    use solmath_hash::poseidon2::goldilocks as new_p2;
    const STATES: usize = 100_000;
    let mut r = Rng(0x1007);
    macro_rules! width {
        ($w:literal, $m:ident) => {{
            for i in 0..STATES {
                // The first states are constant and single-lane edge states.
                let vals: [u64; $w] = core::array::from_fn(|k| {
                    if i < EDGES.len() {
                        EDGES[i] % P
                    } else if i < EDGES.len() * ($w + 1) {
                        if (i / EDGES.len()) - 1 == k {
                            EDGES[i % EDGES.len()] % P
                        } else {
                            0
                        }
                    } else {
                        r.canon()
                    }
                });
                let mut a: [Goldilocks; $w] =
                    core::array::from_fn(|k| Goldilocks::new(vals[k]).unwrap());
                let mut b: [old::Goldilocks; $w] =
                    core::array::from_fn(|k| old::Goldilocks::new(vals[k]).unwrap());
                new_p2::$m::permute(&mut a);
                old::poseidon2::$m::permute(&mut b);
                for k in 0..$w {
                    assert_eq!(a[k].get(), b[k].get(), "width {} state {i} lane {k}", $w);
                }
            }
        }};
    }
    width!(8, w8);
    width!(12, w12);
    width!(16, w16);
    // Sponge and compression entry points on a few thousand inputs.
    for i in 0..2_000usize {
        let len = i % 40;
        let input: Vec<u64> = (0..len).map(|_| r.canon()).collect();
        let d = r.canon();
        let a: Vec<Goldilocks> = input.iter().map(|&v| Goldilocks::new(v).unwrap()).collect();
        let b: Vec<old::Goldilocks> = input
            .iter()
            .map(|&v| old::Goldilocks::new(v).unwrap())
            .collect();
        let (da, db) = (
            Goldilocks::new(d).unwrap(),
            old::Goldilocks::new(d).unwrap(),
        );
        let l: [u64; 4] = core::array::from_fn(|_| r.canon());
        let rr: [u64; 4] = core::array::from_fn(|_| r.canon());
        let ln = l.map(|v| Goldilocks::new(v).unwrap());
        let rn = rr.map(|v| Goldilocks::new(v).unwrap());
        let lo = l.map(|v| old::Goldilocks::new(v).unwrap());
        let ro = rr.map(|v| old::Goldilocks::new(v).unwrap());
        assert_eq!(
            new_p2::w8::hash(da, &a).map(Goldilocks::get),
            old::poseidon2::w8::hash(db, &b).map(old::Goldilocks::get)
        );
        assert_eq!(
            new_p2::w12::hash(da, &a).map(Goldilocks::get),
            old::poseidon2::w12::hash(db, &b).map(old::Goldilocks::get)
        );
        assert_eq!(
            new_p2::w16::hash(da, &a).map(Goldilocks::get),
            old::poseidon2::w16::hash(db, &b).map(old::Goldilocks::get)
        );
        assert_eq!(
            new_p2::w8::compress(&ln, &rn).map(Goldilocks::get),
            old::poseidon2::w8::compress(&lo, &ro).map(old::Goldilocks::get)
        );
        assert_eq!(
            new_p2::w12::compress(da, &ln, &rn).map(Goldilocks::get),
            old::poseidon2::w12::compress(db, &lo, &ro).map(old::Goldilocks::get)
        );
        assert_eq!(
            new_p2::w16::compress(da, &ln, &rn).map(Goldilocks::get),
            old::poseidon2::w16::compress(db, &lo, &ro).map(old::Goldilocks::get)
        );
    }
}

