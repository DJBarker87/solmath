//! Differential tests for the optimised Goldilocks code: 1,000,000 random
//! inputs per kernel plus boundary values, against `u128` arithmetic and
//! against the previous implementation, whose source files are kept in
//! `tests/oracle_ed968ae` and compiled into this test as the oracle.
#![cfg(all(feature = "goldilocks", feature = "poseidon2"))]
#![allow(clippy::needless_range_loop)]

// The crate source is compiled a second time into this test so that the
// crate-private kernels, which accept unreduced inputs, can be called directly.
#[allow(dead_code, unused_imports, clippy::all)]
#[path = "../src/goldilocks/mod.rs"]
mod src;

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
    /// Any `u64`, biased towards boundary values and sparse bit patterns.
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
    /// A canonical value with the same bias.
    fn canon(&mut self) -> u64 {
        self.any() % P
    }
}

/// Boundary values: the ones named in the task plus the neighbours of `P`,
/// `2^32`, `2^63` and `2^64`.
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

/// The previous implementation (the two source files at commit ed968ae,
/// unmodified), compiled into this test as the oracle.
#[allow(dead_code, unused_imports, clippy::all)]
#[path = "oracle_ed968ae/mod.rs"]
mod old;

/// The fixed 72-operation chain of the previous `try_inv`.
fn old_inv(x: u64) -> Option<u64> {
    old::Goldilocks::new(x)
        .unwrap()
        .try_inv()
        .map(old::Goldilocks::get)
}

#[test]
fn wide_products_are_exact() {
    let check = |a: u64, b: u64| {
        let (lo, hi) = src::mul_wide(a, b);
        assert_eq!(
            ((hi as u128) << 64) | lo as u128,
            a as u128 * b as u128,
            "mul_wide {a:#x} {b:#x}"
        );
        let (lo, hi) = src::square_wide(a);
        assert_eq!(
            ((hi as u128) << 64) | lo as u128,
            a as u128 * a as u128,
            "square_wide {a:#x}"
        );
    };
    for &a in &EDGES {
        for &b in &EDGES {
            check(a, b);
        }
    }
    let mut r = Rng(0x1001);
    for _ in 0..N {
        check(r.any(), r.any());
    }
}

#[test]
fn wide_reductions() {
    let check = |lo: u64, hi: u64| {
        let want = ((((hi as u128) << 64) | lo as u128) % P as u128) as u64;
        assert_eq!(
            src::reduce_wide(lo, hi),
            want,
            "reduce_wide {lo:#x} {hi:#x}"
        );
        let lazy = src::reduce_wide_lazy(lo, hi);
        assert_eq!(lazy % P, want, "reduce_wide_lazy {lo:#x} {hi:#x}");
    };
    for &lo in &EDGES {
        for &hi in &EDGES {
            check(lo, hi);
        }
    }
    let mut r = Rng(0x1002);
    for _ in 0..N {
        // `any()` produces `hi` with a zero low half about once in eight
        // draws: the negative branch of the reduction.
        check(r.any(), r.any());
    }
}

#[test]
fn mul_and_square_match_previous_and_u128() {
    let check = |a: u64, b: u64| {
        // Unreduced inputs against u128.
        assert_eq!(src::mul_raw(a, b), mulmod(a, b), "mul_raw {a:#x} {b:#x}");
        assert_eq!(src::square_raw(a), mulmod(a, a), "square_raw {a:#x}");
        assert_eq!(
            src::mul_lazy(a, b) % P,
            mulmod(a, b),
            "mul_lazy {a:#x} {b:#x}"
        );
        assert_eq!(src::square_lazy(a) % P, mulmod(a, a), "square_lazy {a:#x}");
        // Canonical inputs against the previous kernels and through the public API.
        let (x, y) = (a % P, b % P);
        assert_eq!(src::mul_raw(x, y), old::mul_raw(x, y));
        assert_eq!(src::square_raw(x), old::square_raw(x));
        let (gx, gy) = (Goldilocks::new(x).unwrap(), Goldilocks::new(y).unwrap());
        assert_eq!(gx.mul(gy).get(), old::mul_raw(x, y));
        assert_eq!(gx.square().get(), old::square_raw(x));
    };
    for &a in &EDGES {
        for &b in &EDGES {
            check(a, b);
        }
    }
    let mut r = Rng(0x1003);
    for _ in 0..N {
        check(r.any(), r.any());
    }
}

#[test]
fn inverse_and_pow_match_previous() {
    let mut r = Rng(0x1004);
    for i in 0..20_000 {
        let x = if i < EDGES.len() {
            EDGES[i] % P
        } else {
            r.canon()
        };
        let g = Goldilocks::new(x).unwrap();
        assert_eq!(
            g.try_inv().map(Goldilocks::get),
            old_inv(x),
            "try_inv {x:#x}"
        );
        let e = r.any();
        let mut want = 1u64;
        for bit in (0..64).rev() {
            want = mulmod(want, want);
            if (e >> bit) & 1 == 1 {
                want = mulmod(want, x);
            }
        }
        assert_eq!(g.pow(e).get(), want, "pow {x:#x} {e:#x}");
    }
}

#[test]
fn vartime_inverse_matches_fixed_chain() {
    use solmath_fields::{GoldilocksExt2, GoldilocksExt5};
    let g = |x: u64| Goldilocks::new(x).unwrap();
    assert_eq!(Goldilocks::ZERO.try_inv_vartime(), None);
    let mut r = Rng(0x1005);
    // Consecutive Fibonacci numbers give the longest quotient sequences.
    let (mut f0, mut f1) = (1u64, 1u64);
    let mut fibs = Vec::new();
    while let Some(f2) = f0.checked_add(f1) {
        fibs.push(f1 % P);
        fibs.push(P - f1 % P);
        (f0, f1) = (f1, f2);
    }
    for i in 0..N + EDGES.len() + fibs.len() {
        let x = if i < EDGES.len() {
            EDGES[i] % P
        } else if i < EDGES.len() + fibs.len() {
            fibs[i - EDGES.len()]
        } else {
            r.canon()
        };
        let got = g(x).try_inv_vartime().map(Goldilocks::get);
        if x == 0 {
            assert_eq!(got, None);
        } else {
            let inv = got.unwrap();
            assert!(inv < P);
            assert_eq!(mulmod(inv, x), 1, "try_inv_vartime {x:#x}");
            if i < 50_000 {
                assert_eq!(got, old_inv(x));
            }
        }
    }
    for i in 0..20_000 {
        let mut c = [0u64; 5];
        for (k, v) in c.iter_mut().enumerate() {
            *v = if i % 7 == k { 0 } else { r.canon() };
        }
        let e2 = GoldilocksExt2::new(g(c[0]), g(c[1]));
        assert_eq!(e2.try_inv_vartime(), e2.try_inv());
        let e5 = GoldilocksExt5::new(g(c[0]), g(c[1]), g(c[2]), g(c[3]), g(c[4]));
        assert_eq!(e5.try_inv_vartime(), e5.try_inv());
    }
    assert_eq!(GoldilocksExt2::ZERO.try_inv_vartime(), None);
    assert_eq!(GoldilocksExt5::ZERO.try_inv_vartime(), None);
    // Batch inversions: same results and same failure behaviour.
    for len in [0usize, 1, 2, 3, 17, 64] {
        for zero_at in [None, Some(0usize), Some(len / 2)] {
            let mut b: Vec<Goldilocks> = (0..len).map(|_| g(r.canon().max(1))).collect();
            let mut b2: Vec<GoldilocksExt2> = (0..len)
                .map(|_| GoldilocksExt2::new(g(r.canon().max(1)), g(r.canon())))
                .collect();
            let mut b5: Vec<GoldilocksExt5> = (0..len)
                .map(|_| {
                    GoldilocksExt5::new(
                        g(r.canon().max(1)),
                        g(r.canon()),
                        g(r.canon()),
                        g(r.canon()),
                        g(r.canon()),
                    )
                })
                .collect();
            if let Some(z) = zero_at {
                if z < len {
                    b[z] = Goldilocks::ZERO;
                    b2[z] = GoldilocksExt2::ZERO;
                    b5[z] = GoldilocksExt5::ZERO;
                }
            }
            let (mut v, mut w) = (b.clone(), b.clone());
            let mut s = vec![Goldilocks::ZERO; len];
            assert_eq!(
                Goldilocks::batch_inv_vartime(&mut v, &mut s),
                Goldilocks::batch_inv(&mut w, &mut s)
            );
            assert_eq!(v, w);
            let (mut v, mut w) = (b2.clone(), b2.clone());
            let mut s = vec![GoldilocksExt2::ZERO; len];
            assert_eq!(
                GoldilocksExt2::batch_inv_vartime(&mut v, &mut s),
                GoldilocksExt2::batch_inv(&mut w, &mut s)
            );
            assert_eq!(v, w);
            let (mut v, mut w) = (b5.clone(), b5.clone());
            let mut s = vec![GoldilocksExt5::ZERO; len];
            assert_eq!(
                GoldilocksExt5::batch_inv_vartime(&mut v, &mut s),
                GoldilocksExt5::batch_inv(&mut w, &mut s)
            );
            assert_eq!(v, w);
            if len > 0 {
                let mut short = vec![Goldilocks::ZERO; len - 1];
                let mut v = b.clone();
                assert!(!Goldilocks::batch_inv_vartime(&mut v, &mut short));
                assert_eq!(v, b);
            }
        }
    }
}

#[cfg(feature = "poseidon2")]
#[test]
fn sbox_matches_previous() {
    let mut r = Rng(0x1006);
    for i in 0..N + EDGES.len() {
        let x = if i < EDGES.len() { EDGES[i] } else { r.any() };
        let want = mulmod(mulmod(mulmod(x, x), mulmod(x, x)), mulmod(mulmod(x, x), x));
        assert_eq!(src::poseidon2::sbox(x), want, "sbox {x:#x}");
        assert_eq!(src::poseidon2::sbox(x % P), old::poseidon2::sbox(x % P));
    }
}

#[cfg(feature = "poseidon2")]
/// The linear layers of the Poseidon2 rounds against a `u128` model, on lanes
/// drawn from the edge values, including the cases in which the lane sum or
/// an intermediate negation is zero.
#[test]
fn poseidon2_linear_layers_match_model() {
    use src::poseidon2 as p2;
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
    use solmath_fields::goldilocks::poseidon2 as new_p2;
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

fn g(x: u64) -> Goldilocks {
    Goldilocks::new(x).unwrap()
}
fn og(x: u64) -> old::Goldilocks {
    old::Goldilocks::new(x).unwrap()
}

#[test]
fn extensions_match_previous() {
    use solmath_fields::{GoldilocksExt2, GoldilocksExt5};
    let mut r = Rng(0x1008);
    let e2 = |c: [u64; 2]| GoldilocksExt2::new(g(c[0]), g(c[1]));
    let o2 = |c: [u64; 2]| old::GoldilocksExt2::new(og(c[0]), og(c[1]));
    let e5 = |c: [u64; 5]| GoldilocksExt5::new(g(c[0]), g(c[1]), g(c[2]), g(c[3]), g(c[4]));
    let o5 =
        |c: [u64; 5]| old::GoldilocksExt5::new(og(c[0]), og(c[1]), og(c[2]), og(c[3]), og(c[4]));
    let v2 = |x: GoldilocksExt2| x.coords().map(Goldilocks::get);
    let w2 = |x: old::GoldilocksExt2| x.coords().map(old::Goldilocks::get);
    let v5 = |x: GoldilocksExt5| x.coords().map(Goldilocks::get);
    let w5 = |x: old::GoldilocksExt5| x.coords().map(old::Goldilocks::get);
    for i in 0..N {
        // Edge coordinates first, then biased random ones.
        let mut c = [0u64; 10];
        for (k, v) in c.iter_mut().enumerate() {
            *v = if i < EDGES.len() * EDGES.len() {
                EDGES[(if k % 2 == 0 {
                    i / EDGES.len()
                } else {
                    i % EDGES.len()
                } + k / 2)
                    % EDGES.len()]
                    % P
            } else {
                r.canon()
            };
        }
        let (a2, b2) = ([c[0], c[1]], [c[2], c[3]]);
        assert_eq!(
            v2(e2(a2).mul(e2(b2))),
            w2(o2(a2).mul(o2(b2))),
            "ext2 mul {c:x?}"
        );
        assert_eq!(
            v2(e2(a2).square()),
            w2(o2(a2).square()),
            "ext2 square {c:x?}"
        );
        assert_eq!(v2(e2(a2).mul_base(g(c[4]))), w2(o2(a2).mul_base(og(c[4]))));
        let (a5, b5) = (
            [c[0], c[1], c[2], c[3], c[4]],
            [c[5], c[6], c[7], c[8], c[9]],
        );
        assert_eq!(
            v5(e5(a5).mul(e5(b5))),
            w5(o5(a5).mul(o5(b5))),
            "ext5 mul {c:x?}"
        );
        assert_eq!(
            v5(e5(a5).square()),
            w5(o5(a5).square()),
            "ext5 square {c:x?}"
        );
        assert_eq!(v5(e5(a5).mul_base(g(c[5]))), w5(o5(a5).mul_base(og(c[5]))));
        if i % 64 == 0 {
            assert_eq!(
                e2(a2).try_inv().map(v2),
                o2(a2).try_inv().map(w2),
                "ext2 inv {c:x?}"
            );
            assert_eq!(
                e5(a5).try_inv().map(v5),
                o5(a5).try_inv().map(w5),
                "ext5 inv {c:x?}"
            );
        }
    }
}

#[test]
fn slices_match_previous() {
    use solmath_fields::{GoldilocksExt2, GoldilocksExt5};
    let mut r = Rng(0x1009);
    // 1,000,000 terms in total for each slice kernel, over many lengths
    // (all residues modulo the unrolling factors, empty and unequal lengths).
    let mut terms = 0usize;
    let mut round = 0usize;
    while terms < N {
        let len = match round % 6 {
            0 => round % 40,
            1 => 64 + round % 9,
            2 => 255 + round % 3,
            3 => 1000,
            4 => 4097,
            _ => (r.next() % 300) as usize,
        };
        let blen = if round % 11 == 0 {
            len / 2
        } else {
            len + round % 2
        };
        round += 1;
        terms += len.max(1);
        // Every value is canonical; whole slices of P - 1 or 2^32 - 1 exercise the largest sums.
        let pick = |r: &mut Rng, mode: usize| match mode % 5 {
            0 => P - 1,
            1 => EPS,
            2 => 0xFFFF_FFFF_0000_0000 - 1,
            _ => r.canon(),
        };
        let mode = if round % 4 == 0 { round / 4 } else { 3 };
        let a: Vec<u64> = (0..len).map(|_| pick(&mut r, mode)).collect();
        let b: Vec<u64> = (0..blen).map(|_| pick(&mut r, mode + round)).collect();
        let x = r.canon();
        let ga: Vec<Goldilocks> = a.iter().map(|&v| g(v)).collect();
        let gb: Vec<Goldilocks> = b.iter().map(|&v| g(v)).collect();
        let oa: Vec<old::Goldilocks> = a.iter().map(|&v| og(v)).collect();
        let ob: Vec<old::Goldilocks> = b.iter().map(|&v| og(v)).collect();
        assert_eq!(
            Goldilocks::dot_product(&ga, &gb).get(),
            old::Goldilocks::dot_product(&oa, &ob).get(),
            "dot len {len} {blen}"
        );
        assert_eq!(
            Goldilocks::sum(&ga).get(),
            old::Goldilocks::sum(&oa).get(),
            "sum len {len}"
        );
        assert_eq!(
            Goldilocks::eval_poly(&ga, g(x)).get(),
            old::Goldilocks::eval_poly(&oa, og(x)).get(),
            "eval_poly len {len}"
        );
        // Extension slices reuse the same values as coordinates.
        let n2 = len / 2;
        let a2: Vec<GoldilocksExt2> = (0..n2)
            .map(|j| GoldilocksExt2::new(ga[2 * j], ga[2 * j + 1]))
            .collect();
        let o2: Vec<old::GoldilocksExt2> = (0..n2)
            .map(|j| old::GoldilocksExt2::new(oa[2 * j], oa[2 * j + 1]))
            .collect();
        let m2 = blen / 2;
        let b2: Vec<GoldilocksExt2> = (0..m2)
            .map(|j| GoldilocksExt2::new(gb[2 * j], gb[2 * j + 1]))
            .collect();
        let p2: Vec<old::GoldilocksExt2> = (0..m2)
            .map(|j| old::GoldilocksExt2::new(ob[2 * j], ob[2 * j + 1]))
            .collect();
        let c2 = |x: GoldilocksExt2| x.coords().map(Goldilocks::get);
        let d2 = |x: old::GoldilocksExt2| x.coords().map(old::Goldilocks::get);
        assert_eq!(
            c2(GoldilocksExt2::dot_base(&a2, &gb)),
            d2(old::GoldilocksExt2::dot_base(&o2, &ob))
        );
        assert_eq!(
            c2(GoldilocksExt2::dot_product(&a2, &b2)),
            d2(old::GoldilocksExt2::dot_product(&o2, &p2))
        );
        let x2 = GoldilocksExt2::new(g(x), g(r.canon()));
        let ox2 = old::GoldilocksExt2::new(og(x2.coords()[0].get()), og(x2.coords()[1].get()));
        assert_eq!(
            c2(GoldilocksExt2::eval_poly(&a2, x2)),
            d2(old::GoldilocksExt2::eval_poly(&o2, ox2))
        );
        let n5 = len / 5;
        let a5: Vec<GoldilocksExt5> = (0..n5)
            .map(|j| {
                GoldilocksExt5::new(
                    ga[5 * j],
                    ga[5 * j + 1],
                    ga[5 * j + 2],
                    ga[5 * j + 3],
                    ga[5 * j + 4],
                )
            })
            .collect();
        let o5: Vec<old::GoldilocksExt5> = (0..n5)
            .map(|j| {
                old::GoldilocksExt5::new(
                    oa[5 * j],
                    oa[5 * j + 1],
                    oa[5 * j + 2],
                    oa[5 * j + 3],
                    oa[5 * j + 4],
                )
            })
            .collect();
        let m5 = blen / 5;
        let b5: Vec<GoldilocksExt5> = (0..m5)
            .map(|j| {
                GoldilocksExt5::new(
                    gb[5 * j],
                    gb[5 * j + 1],
                    gb[5 * j + 2],
                    gb[5 * j + 3],
                    gb[5 * j + 4],
                )
            })
            .collect();
        let p5: Vec<old::GoldilocksExt5> = (0..m5)
            .map(|j| {
                old::GoldilocksExt5::new(
                    ob[5 * j],
                    ob[5 * j + 1],
                    ob[5 * j + 2],
                    ob[5 * j + 3],
                    ob[5 * j + 4],
                )
            })
            .collect();
        let c5 = |x: GoldilocksExt5| x.coords().map(Goldilocks::get);
        let d5 = |x: old::GoldilocksExt5| x.coords().map(old::Goldilocks::get);
        assert_eq!(
            c5(GoldilocksExt5::dot_base(&a5, &gb)),
            d5(old::GoldilocksExt5::dot_base(&o5, &ob))
        );
        assert_eq!(
            c5(GoldilocksExt5::dot_product(&a5, &b5)),
            d5(old::GoldilocksExt5::dot_product(&o5, &p5))
        );
        if round % 8 == 0 {
            let xs: [u64; 5] = core::array::from_fn(|_| r.canon());
            let x5 = GoldilocksExt5::new(g(xs[0]), g(xs[1]), g(xs[2]), g(xs[3]), g(xs[4]));
            let ox5 =
                old::GoldilocksExt5::new(og(xs[0]), og(xs[1]), og(xs[2]), og(xs[3]), og(xs[4]));
            assert_eq!(
                c5(GoldilocksExt5::eval_poly(&a5, x5)),
                d5(old::GoldilocksExt5::eval_poly(&o5, ox5))
            );
        }
    }
}

/// Slices longer than one `1_048_576`-term chunk, with the values that make
/// every step borrow (`P - 1`) and with random values.
#[test]
fn long_slices_cross_the_chunk_boundary() {
    let mut r = Rng(0x100a);
    for (len, all_max) in [
        (1_048_576usize, true),
        (1_048_577, true),
        (2_097_160, true),
        (1_048_583, false),
    ] {
        let a: Vec<u64> = (0..len)
            .map(|_| if all_max { P - 1 } else { r.canon() })
            .collect();
        let b: Vec<u64> = (0..len)
            .map(|_| if all_max { P - 1 } else { r.canon() })
            .collect();
        let ga: Vec<Goldilocks> = a.iter().map(|&v| g(v)).collect();
        let gb: Vec<Goldilocks> = b.iter().map(|&v| g(v)).collect();
        let mut dot = 0u64;
        let mut sum = 0u64;
        for j in 0..len {
            dot = ((dot as u128 + mulmod(a[j], b[j]) as u128) % P as u128) as u64;
            sum = ((sum as u128 + a[j] as u128) % P as u128) as u64;
        }
        assert_eq!(
            Goldilocks::dot_product(&ga, &gb).get(),
            dot,
            "dot len {len}"
        );
        assert_eq!(Goldilocks::sum(&ga).get(), sum, "sum len {len}");
    }
}
