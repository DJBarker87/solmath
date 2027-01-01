//! Independent pre-publication review of 0.2.0 (code) — regression suite.
//!
//! Tests named `fixed_*` lock in fixes made after the second independent review.
//! Tests named `sound_*` are checks that found the code correct; they stay as
//! regression cover.
#![cfg(all(
    feature = "m31",
    feature = "baby-bear",
    feature = "koala-bear",
    feature = "goldilocks",
    feature = "poseidon2"
))]
// A dropped `#[must_use]` value is a hard error in this file.
#![deny(unused_must_use)]
#![allow(clippy::needless_range_loop, clippy::type_complexity)]

use p3_baby_bear::{
    default_babybear_poseidon2_16, default_babybear_poseidon2_24, BabyBear as P3BabyBear,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32, PrimeField64};
use p3_goldilocks::{
    default_goldilocks_poseidon2_12, default_goldilocks_poseidon2_16,
    default_goldilocks_poseidon2_8, Goldilocks as P3Goldilocks,
};
use p3_koala_bear::{
    default_koalabear_poseidon2_16, default_koalabear_poseidon2_24, KoalaBear as P3KoalaBear,
};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::{Permutation, PseudoCompressionFunction, TruncatedPermutation};
use solmath_fields::{
    baby_bear, decic, goldilocks, koala_bear, poseidon2, quintic, BabyBear, BabyBearExt10,
    BabyBearExt4, BabyBearExt4Wide, BabyBearExt5, Decic, Goldilocks, GoldilocksExt2,
    GoldilocksExt5, KoalaBear, KoalaBearExt10, KoalaBearExt4, KoalaBearExt4Wide, KoalaBearExt5,
    Qm31, Quintic, M31,
};

const MP: u64 = 0x7fff_ffff;
const BP: u64 = 0x7800_0001;
const KP: u64 = 0x7f00_0001;
const GP: u64 = 0xFFFF_FFFF_0000_0001;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// Canonical modulo `p`, boundary values over-represented.
    fn lim(&mut self, p: u64) -> u64 {
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => p - 1,
            3 => p - 2,
            _ => self.next() % p,
        }
    }
}

fn mulm(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}
fn addm(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 + b as u128) % p as u128) as u64
}
fn subm(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 + p as u128 - b as u128) % p as u128) as u64
}

fn hx(s: &str) -> [u8; 32] {
    let b = s.as_bytes();
    core::array::from_fn(|i| {
        let h = (b[2 * i] as char).to_digit(16).unwrap() as u8;
        let l = (b[2 * i + 1] as char).to_digit(16).unwrap() as u8;
        h << 4 | l
    })
}

// ---------------------------------------------------------------------------
// A small field interface over the crate's fifteen element types, so that one
// generic check runs against every type that offers a given slice helper.
// ---------------------------------------------------------------------------

trait Fe: Copy + PartialEq + core::fmt::Debug + Default {
    const NAME: &'static str;
    fn one() -> Self;
    fn fadd(self, o: Self) -> Self;
    fn fmul(self, o: Self) -> Self;
    fn finv(self) -> Option<Self>;
    /// Every coordinate at `P - 1`.
    fn maxv() -> Self;
    fn rnd(r: &mut Rng) -> Self;
}

fn m(x: u64) -> M31 {
    M31::new(x as u32).unwrap()
}
fn bb(x: u64) -> BabyBear {
    BabyBear::new(x as u32).unwrap()
}
fn kb(x: u64) -> KoalaBear {
    KoalaBear::new(x as u32).unwrap()
}
fn gl(x: u64) -> Goldilocks {
    Goldilocks::new(x).unwrap()
}
fn q5(l: [u64; 5]) -> Quintic {
    Quintic::from_limbs(l.map(|v| v as u32)).unwrap()
}
fn b5(l: [u64; 5]) -> BabyBearExt5 {
    BabyBearExt5::from_limbs(l.map(|v| v as u32)).unwrap()
}
fn k5(l: [u64; 5]) -> KoalaBearExt5 {
    KoalaBearExt5::from_limbs(l.map(|v| v as u32)).unwrap()
}

macro_rules! fe_impl {
    ($t:ty, $name:literal, $one:expr, $max:expr, |$r:ident| $rnd:expr) => {
        impl Fe for $t {
            const NAME: &'static str = $name;
            fn one() -> Self {
                $one
            }
            fn fadd(self, o: Self) -> Self {
                self.add(o)
            }
            fn fmul(self, o: Self) -> Self {
                self.mul(o)
            }
            fn finv(self) -> Option<Self> {
                self.try_inv()
            }
            fn maxv() -> Self {
                $max
            }
            fn rnd($r: &mut Rng) -> Self {
                $rnd
            }
        }
    };
}

fe_impl!(M31, "M31", M31::ONE, m(MP - 1), |r| m(r.lim(MP)));
fe_impl!(BabyBear, "BabyBear", BabyBear::ONE, bb(BP - 1), |r| bb(r.lim(BP)));
fe_impl!(KoalaBear, "KoalaBear", KoalaBear::ONE, kb(KP - 1), |r| kb(r.lim(KP)));
fe_impl!(Goldilocks, "Goldilocks", Goldilocks::ONE, gl(GP - 1), |r| gl(r.lim(GP)));
fe_impl!(
    Qm31,
    "Qm31",
    Qm31::ONE,
    Qm31::new(m(MP - 1), m(MP - 1), m(MP - 1), m(MP - 1)),
    |r| Qm31::new(m(r.lim(MP)), m(r.lim(MP)), m(r.lim(MP)), m(r.lim(MP)))
);
fe_impl!(
    BabyBearExt4,
    "BabyBearExt4",
    BabyBearExt4::ONE,
    BabyBearExt4::new(bb(BP - 1), bb(BP - 1), bb(BP - 1), bb(BP - 1)),
    |r| BabyBearExt4::new(bb(r.lim(BP)), bb(r.lim(BP)), bb(r.lim(BP)), bb(r.lim(BP)))
);
fe_impl!(
    KoalaBearExt4,
    "KoalaBearExt4",
    KoalaBearExt4::ONE,
    KoalaBearExt4::new(kb(KP - 1), kb(KP - 1), kb(KP - 1), kb(KP - 1)),
    |r| KoalaBearExt4::new(kb(r.lim(KP)), kb(r.lim(KP)), kb(r.lim(KP)), kb(r.lim(KP)))
);
fe_impl!(Quintic, "Quintic(M31)", Quintic::ONE, q5([MP - 1; 5]), |r| q5(
    core::array::from_fn(|_| r.lim(MP))
));
fe_impl!(BabyBearExt5, "BabyBearExt5", BabyBearExt5::ONE, b5([BP - 1; 5]), |r| b5(
    core::array::from_fn(|_| r.lim(BP))
));
fe_impl!(KoalaBearExt5, "KoalaBearExt5", KoalaBearExt5::ONE, k5([KP - 1; 5]), |r| k5(
    core::array::from_fn(|_| r.lim(KP))
));
fe_impl!(
    Decic,
    "Decic(M31)",
    Decic::ONE,
    Decic::new(q5([MP - 1; 5]), q5([MP - 1; 5])),
    |r| Decic::new(Quintic::rnd(r), Quintic::rnd(r))
);
fe_impl!(
    BabyBearExt10,
    "BabyBearExt10",
    BabyBearExt10::ONE,
    BabyBearExt10::new(b5([BP - 1; 5]), b5([BP - 1; 5])),
    |r| BabyBearExt10::new(BabyBearExt5::rnd(r), BabyBearExt5::rnd(r))
);
fe_impl!(
    KoalaBearExt10,
    "KoalaBearExt10",
    KoalaBearExt10::ONE,
    KoalaBearExt10::new(k5([KP - 1; 5]), k5([KP - 1; 5])),
    |r| KoalaBearExt10::new(KoalaBearExt5::rnd(r), KoalaBearExt5::rnd(r))
);
fe_impl!(
    GoldilocksExt2,
    "GoldilocksExt2",
    GoldilocksExt2::ONE,
    GoldilocksExt2::new(gl(GP - 1), gl(GP - 1)),
    |r| GoldilocksExt2::new(gl(r.lim(GP)), gl(r.lim(GP)))
);
fe_impl!(
    GoldilocksExt5,
    "GoldilocksExt5",
    GoldilocksExt5::ONE,
    GoldilocksExt5::new(gl(GP - 1), gl(GP - 1), gl(GP - 1), gl(GP - 1), gl(GP - 1)),
    |r| GoldilocksExt5::new(
        gl(r.lim(GP)),
        gl(r.lim(GP)),
        gl(r.lim(GP)),
        gl(r.lim(GP)),
        gl(r.lim(GP))
    )
);

/// Every length from empty to past the largest small unroll (4, 8, 16, 32 and
/// the 64-entry chunk of the quintic batch inversion), and the next boundary.
fn lens() -> Vec<usize> {
    let mut v: Vec<usize> = (0..=70).collect();
    v.extend([126, 127, 128, 129, 130, 191, 192, 193]);
    v
}

fn patterns<T: Fe>(r: &mut Rng, n: usize) -> Vec<Vec<T>> {
    vec![
        vec![T::maxv(); n],
        (0..n).map(|_| T::rnd(r)).collect(),
        (0..n).map(|i| if i % 2 == 0 { T::maxv() } else { T::default() }).collect(),
        (0..n).map(|i| if i % 5 == 4 { T::rnd(r) } else { T::maxv() }).collect(),
    ]
}

fn naive_dot<A: Fe, B: Copy>(a: &[A], b: &[B], mul: &dyn Fn(A, B) -> A) -> A {
    let mut acc = A::default();
    for (x, y) in a.iter().zip(b.iter()) {
        acc = acc.fadd(mul(*x, *y));
    }
    acc
}

fn check_dot<A: Fe, B: Fe>(dot: &dyn Fn(&[A], &[B]) -> A, mul: &dyn Fn(A, B) -> A) {
    let mut r = Rng(0xd07 ^ A::NAME.len() as u64);
    for n in lens() {
        for (pa, pb) in patterns::<A>(&mut r, n).into_iter().zip(patterns::<B>(&mut r, n)) {
            assert_eq!(dot(&pa, &pb), naive_dot(&pa, &pb, mul), "{} dot n={n}", A::NAME);
            // The common prefix is used when the lengths differ, whichever is longer.
            for extra in [1usize, 3, 9] {
                let mut la = pa.clone();
                la.extend((0..extra).map(|_| A::maxv()));
                assert_eq!(dot(&la, &pb), naive_dot(&pa, &pb, mul), "{} a longer", A::NAME);
                let mut lb = pb.clone();
                lb.extend((0..extra).map(|_| B::maxv()));
                assert_eq!(dot(&pa, &lb), naive_dot(&pa, &pb, mul), "{} b longer", A::NAME);
            }
        }
    }
}

fn check_eval<T: Fe>(eval: &dyn Fn(&[T], T) -> T) {
    let mut r = Rng(0xe7a1 ^ T::NAME.len() as u64);
    for n in lens() {
        for coeffs in patterns::<T>(&mut r, n) {
            for x in [T::maxv(), T::default(), T::one(), T::rnd(&mut r)] {
                let mut want = T::default();
                for c in coeffs.iter().rev() {
                    want = want.fmul(x).fadd(*c);
                }
                assert_eq!(eval(&coeffs, x), want, "{} eval_poly n={n}", T::NAME);
            }
        }
    }
}

fn check_batch<T: Fe>(
    batch_inv: &dyn Fn(&mut [T], &mut [T]) -> bool,
    batch_inv_into: &dyn Fn(&[T], &mut [T]) -> bool,
) {
    let mut r = Rng(0xba7c ^ T::NAME.len() as u64);
    for n in lens() {
        for mut xs in patterns::<T>(&mut r, n) {
            for v in xs.iter_mut() {
                if *v == T::default() {
                    *v = T::one().fadd(T::one());
                }
            }
            // Success: in place, out of place, and with an over-long scratch.
            let mut vals = xs.clone();
            let mut scratch = vec![T::maxv(); n + 3];
            assert!(batch_inv(&mut vals, &mut scratch), "{} batch_inv n={n}", T::NAME);
            let mut out = vec![T::maxv(); n];
            assert!(batch_inv_into(&xs, &mut out), "{} batch_inv_into n={n}", T::NAME);
            for i in 0..n {
                assert_eq!(xs[i].fmul(vals[i]), T::one(), "{} inv n={n} i={i}", T::NAME);
                assert_eq!(out[i], vals[i], "{} into n={n} i={i}", T::NAME);
                assert_eq!(Some(vals[i]), xs[i].finv(), "{} try_inv n={n} i={i}", T::NAME);
            }
            // Length failures, the same for every type.
            if n > 0 {
                let mut vals = xs.clone();
                let mut short = vec![T::default(); n - 1];
                assert!(!batch_inv(&mut vals, &mut short), "{} short scratch", T::NAME);
                assert_eq!(vals, xs, "{} vals changed on short scratch", T::NAME);
                let mut out = vec![T::default(); n - 1];
                assert!(!batch_inv_into(&xs, &mut out), "{} short out", T::NAME);
            }
            let mut out = vec![T::default(); n + 1];
            assert!(!batch_inv_into(&xs, &mut out), "{} long out n={n}", T::NAME);
            // A zero at each interesting position: `false`, and `vals` untouched.
            let mut pos = vec![0usize, n / 2, n.saturating_sub(1)];
            pos.extend([3, 4, 5, 62, 63, 64, 65, 127, 128]);
            for z in pos {
                if z >= n {
                    continue;
                }
                let mut with_zero = xs.clone();
                with_zero[z] = T::default();
                let mut vals = with_zero.clone();
                let mut scratch = vec![T::default(); n];
                assert!(!batch_inv(&mut vals, &mut scratch), "{} zero at {z}/{n}", T::NAME);
                assert_eq!(vals, with_zero, "{} vals changed, zero at {z}/{n}", T::NAME);
                let mut out = vec![T::default(); n];
                assert!(!batch_inv_into(&with_zero, &mut out), "{} into zero {z}/{n}", T::NAME);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Regression tests for second-review fixes
// ---------------------------------------------------------------------------

/// Regression test: every failure-reporting function (`bool` / `Option` returns)
/// and `hash` / `compress` / `root_from_path` carries `#[must_use]`, and failure
/// returns behave as documented when checked.
#[test]
fn fixed_failure_returns_are_must_use_and_checked() {
    // batch_inv on a slice with a zero: returns false, leaves `vals` as they were.
    let mut vals = [m(3), M31::ZERO, m(7)];
    let before = vals;
    let mut scratch = [M31::ZERO; 3];
    assert!(!M31::batch_inv(&mut vals, &mut scratch));
    assert_eq!(vals, before);
    assert_ne!(vals[0].mul(before[0]), M31::ONE);

    let xs = [gl(3), Goldilocks::ZERO];
    let mut out = [Goldilocks::ZERO; 2];
    assert!(!Goldilocks::batch_inv_into(&xs, &mut out));
    assert!(!Goldilocks::batch_inv_vartime(&mut [gl(0)], &mut [gl(0)]));
    assert!(!BabyBearExt4::batch_inv(
        &mut [BabyBearExt4::ZERO],
        &mut [BabyBearExt4::ZERO]
    ));
    assert!(!KoalaBearExt5::batch_inv_into(
        &[KoalaBearExt5::ZERO],
        &mut [KoalaBearExt5::ZERO]
    ));
    assert!(!BabyBearExt10::batch_inv(
        &mut [BabyBearExt10::ZERO],
        &mut [BabyBearExt10::ZERO]
    ));

    // verify_path with a wrong root returns false.
    let leaf = poseidon2::merkle::leaf(poseidon2::merkle::LEAF_DOMAIN, &[m(1)]);
    let wrong_root = [m(9); poseidon2::DIGEST];
    assert!(!poseidon2::merkle::verify_path(
        &wrong_root,
        &leaf,
        0,
        &[leaf],
        1
    ));
    let gleaf = goldilocks::poseidon2::w8::merkle::leaf(gl(1), &[gl(1)]);
    assert!(!goldilocks::poseidon2::w8::merkle::verify_path(
        &[gl(9); 4],
        &gleaf,
        0,
        &[gleaf],
        1
    ));
    let bleaf = baby_bear::poseidon2::w16::merkle::leaf(bb(1), &[bb(1)]);
    assert!(!baby_bear::poseidon2::w16::merkle::verify_path(
        &[bb(9); 8],
        &bleaf,
        0,
        &[bleaf],
        1
    ));

    assert!(m(5).try_inv().is_some());
    assert_eq!(poseidon2::hash(m(0), &[m(1)]).len(), poseidon2::DIGEST);

    // Verify every public `bool`/`Option` function and every `hash`, `compress`,
    // and `root_from_path` in `src/` carries `#[must_use = ...]`.
    fn collect_rs(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                collect_rs(&path, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                out.push(path);
            }
        }
    }
    let mut files = Vec::new();
    collect_rs(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src"), &mut files);
    files.sort();
    let mut checked = 0usize;
    for path in files {
        let src = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = src.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            let t = line.trim();
            let rest = match t.strip_prefix("pub fn ").or_else(|| t.strip_prefix("pub const fn ")) {
                Some(r) => r,
                None => continue,
            };
            let name = rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').next().unwrap();
            let mut sig = String::from(t);
            let mut j = i + 1;
            while !sig.contains('{') && j < lines.len() {
                sig.push(' ');
                sig.push_str(lines[j].trim());
                j += 1;
            }
            let head = sig.split('{').next().unwrap();
            let needs_must_use = head.contains("-> bool")
                || head.contains("-> Option<")
                || matches!(name, "hash" | "compress" | "root_from_path");
            if needs_must_use {
                let mut k = i;
                let mut found = false;
                while k > 0 {
                    k -= 1;
                    let prev = lines[k].trim();
                    if prev.starts_with("#[must_use") {
                        found = true;
                        break;
                    }
                    if !prev.starts_with("#[") {
                        break;
                    }
                }
                assert!(found, "missing #[must_use] on {name} at {}:{}: {t}", path.display(), i + 1);
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 108, "expected 108 #[must_use] public functions");
}

/// Regression test (`src/poseidon2.rs`, `compress`): for every single-block
/// input `x` of length `0..=14`, with `pad` equal to `x` zero-padded to 14
/// elements, `hash(d, &x)` equals `compress(M31::ZERO, &pad[..10], &[pad[10], pad[11], pad[12], pad[13], d, M31::reduce(x.len() as u64), 0, 0, 0, 0])`.
#[test]
fn fixed_m31_compress_doc_formula_for_lengths_0_to_14() {
    let mut r = Rng(0x14);
    for len in 0..=14usize {
        let x: Vec<M31> = (0..len).map(|_| m(r.lim(MP))).collect();
        let d = m(r.lim(MP));
        let mut pad = [M31::ZERO; 14];
        pad[..len].copy_from_slice(&x);
        let left: [M31; 10] = core::array::from_fn(|i| pad[i]);
        let right = |lane15: u64| -> [M31; 10] {
            [
                pad[10],
                pad[11],
                pad[12],
                pad[13],
                d,
                M31::reduce(lane15),
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
            ]
        };
        let h = poseidon2::hash(d, &x);
        // Documented formula: lane 15 carries `x.len()`.
        assert_eq!(h, poseidon2::compress(M31::ZERO, &left, &right(len as u64)), "len={len}");
        // Literal 14 in lane 15 matches only at length 14.
        let with_14 = poseidon2::compress(M31::ZERO, &left, &right(14));
        assert_eq!(h == with_14, len == 14, "len={len}");
    }
}

/// Behaviour to know (documented): `root_from_path` reads only the low
/// `path.len()` bits of `index`, so on its own it accepts any index that
/// agrees in those bits. Only `verify_path` rejects an out-of-range index.
#[test]
fn behaviour_root_from_path_ignores_high_index_bits() {
    use poseidon2::merkle;
    let l0 = merkle::leaf(merkle::LEAF_DOMAIN, &[m(1)]);
    let l1 = merkle::leaf(merkle::LEAF_DOMAIN, &[m(2)]);
    let root = merkle::node(&l0, &l1);
    assert_eq!(merkle::root_from_path(&l1, 1, &[l0]), root);
    assert_eq!(merkle::root_from_path(&l1, 3, &[l0]), root);
    assert_eq!(merkle::root_from_path(&l1, u64::MAX, &[l0]), root);
    assert!(merkle::verify_path(&root, &l1, 1, &[l0], 1));
    assert!(!merkle::verify_path(&root, &l1, 3, &[l0], 1));
    assert!(!merkle::verify_path(&root, &l1, u64::MAX, &[l0], 1));
}

// ---------------------------------------------------------------------------
// Sound: canonical form on every route a safe caller has to a value.
// ---------------------------------------------------------------------------

#[test]
fn sound_every_constructor_yields_canonical_values() {
    // Checked constructors and decoders: P, P + 1 and the all-ones word are refused.
    for bad in [MP as u32, MP as u32 + 1, u32::MAX] {
        assert!(M31::new(bad).is_none());
        assert!(M31::from_le_bytes(bad.to_le_bytes()).is_none());
    }
    for bad in [BP as u32, BP as u32 + 1, u32::MAX] {
        assert!(BabyBear::new(bad).is_none());
        assert!(BabyBear::from_le_bytes(bad.to_le_bytes()).is_none());
        assert!(BabyBear::from_monty(bad).is_none());
        assert!(BabyBearExt4Wide::new(0, 0, bad as u64, 0).is_none());
        assert!(BabyBearExt4Wide::new(u64::MAX, 0, 0, 0).is_none());
    }
    for bad in [KP as u32, KP as u32 + 1, u32::MAX] {
        assert!(KoalaBear::new(bad).is_none());
        assert!(KoalaBear::from_le_bytes(bad.to_le_bytes()).is_none());
        assert!(KoalaBear::from_monty(bad).is_none());
        assert!(KoalaBearExt4Wide::new(0, bad as u64, 0, 0).is_none());
        assert!(KoalaBearExt4Wide::new(0, 0, 0, 1 << 32).is_none());
    }
    for bad in [GP, GP + 1, u64::MAX] {
        assert!(Goldilocks::new(bad).is_none());
        assert!(Goldilocks::from_le_bytes(bad.to_le_bytes()).is_none());
    }
    // A non-canonical limb in every position of every multi-limb decoder.
    for pos in 0..5 {
        for (p, bad) in [(MP, MP as u32), (BP, BP as u32), (KP, KP as u32)] {
            let mut limbs = [(p - 1) as u32; 5];
            limbs[pos] = bad;
            let mut bytes = [0u8; 20];
            for (i, l) in limbs.iter().enumerate() {
                bytes[4 * i..4 * i + 4].copy_from_slice(&l.to_le_bytes());
            }
            let mut b40 = [0u8; 40];
            b40[..20].copy_from_slice(&bytes);
            let mut b40hi = [0u8; 40];
            b40hi[20..].copy_from_slice(&bytes);
            if p == MP {
                assert!(Quintic::from_limbs(limbs).is_none());
                assert!(Quintic::from_le_bytes(&bytes).is_none());
                assert!(Decic::from_le_bytes(&b40).is_none());
                assert!(Decic::from_le_bytes(&b40hi).is_none());
            } else if p == BP {
                assert!(BabyBearExt5::from_limbs(limbs).is_none());
                assert!(BabyBearExt5::from_le_bytes(&bytes).is_none());
                assert!(BabyBearExt10::from_le_bytes(&b40).is_none());
                assert!(BabyBearExt10::from_le_bytes(&b40hi).is_none());
            } else {
                assert!(KoalaBearExt5::from_limbs(limbs).is_none());
                assert!(KoalaBearExt5::from_le_bytes(&bytes).is_none());
                assert!(KoalaBearExt10::from_le_bytes(&b40).is_none());
                assert!(KoalaBearExt10::from_le_bytes(&b40hi).is_none());
            }
        }
        let mut g = [(GP - 1).to_le_bytes(); 5];
        g[pos] = GP.to_le_bytes();
        let mut b = [0u8; 40];
        for i in 0..5 {
            b[8 * i..8 * i + 8].copy_from_slice(&g[i]);
        }
        assert!(GoldilocksExt5::from_le_bytes(&b).is_none());
    }
    for pos in 0..4 {
        for (p, which) in [(MP, 0), (BP, 1), (KP, 2)] {
            let mut b = [0u8; 16];
            for i in 0..4 {
                let v = if i == pos { p as u32 } else { (p - 1) as u32 };
                b[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes());
            }
            match which {
                0 => assert!(Qm31::from_le_bytes(&b).is_none()),
                1 => assert!(BabyBearExt4::from_le_bytes(&b).is_none()),
                _ => assert!(KoalaBearExt4::from_le_bytes(&b).is_none()),
            }
        }
    }
    for pos in 0..2 {
        let mut b = [0u8; 16];
        for i in 0..2 {
            let v = if i == pos { GP } else { GP - 1 };
            b[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
        }
        assert!(GoldilocksExt2::from_le_bytes(&b).is_none());
    }

    // Reducing constructors and the raw-integer helpers stay below P for any input.
    for x in [0u64, 1, MP, MP + 1, u32::MAX as u64, 1 << 62, u64::MAX - 1, u64::MAX] {
        assert_eq!(M31::reduce(x).get() as u64, x % MP);
        assert_eq!(BabyBear::reduce(x).get() as u64, x % BP);
        assert_eq!(KoalaBear::reduce(x).get() as u64, x % KP);
        assert_eq!(Goldilocks::reduce(x).get(), x % GP);
        assert!(M31::add_wide(x, x) < MP && M31::sub_wide(x, x) < MP && M31::mul_wide(x, x) < MP);
        assert!(BabyBear::add_wide(x, x) < BP && BabyBear::mul_wide(x, x) < BP);
        assert!(KoalaBear::sub_wide(x, x) < KP && KoalaBear::mul_wide(x, x) < KP);
        assert!(quintic::fold_m31(x) < MP && (quintic::red1(x) as u64) < MP);
        assert!((quintic::red_u64(x) as u64) < MP);
        assert!(baby_bear::quintic::fold_u64(x) < BP && (baby_bear::quintic::red1(x) as u64) < BP);
        assert!(koala_bear::quintic::fold_u64(x) < KP);
        assert!((koala_bear::quintic::red_u64(x) as u64) < KP);
        // An unchecked raw scalar is reduced, not stored.
        let c = x as u32;
        let a = q5([MP - 1; 5]).add_m31(c);
        assert_eq!(a, q5([MP - 1; 5]).add(Quintic::from_m31(M31::reduce(c as u64))));
        let a = b5([BP - 1; 5]).add_base(c);
        assert_eq!(a, b5([BP - 1; 5]).add(BabyBearExt5::from_base(BabyBear::reduce(c as u64))));
        let a = k5([KP - 1; 5]).add_base(c);
        assert_eq!(a, k5([KP - 1; 5]).add(KoalaBearExt5::from_base(KoalaBear::reduce(c as u64))));
        let w = BabyBearExt4Wide::from_ext4(BabyBearExt4::maxv()).mul_base(x);
        assert!(w.coords().iter().all(|&l| l < BP));
        let w = KoalaBearExt4Wide::from_ext4(KoalaBearExt4::maxv()).mul_base(x);
        assert!(w.coords().iter().all(|&l| l < KP));
    }
    // A caller-supplied matrix with entries far above P still gives canonical limbs.
    let wild = [[u64::MAX; 5]; 4];
    assert!(quintic::frob_apply(q5([MP - 1; 5]), &wild).to_limbs().iter().all(|&l| (l as u64) < MP));
    let f = baby_bear::quintic::frob_apply(b5([BP - 1; 5]), &wild);
    assert!(f.to_limbs().iter().all(|&l| (l as u64) < BP));
    let f = koala_bear::quintic::frob_apply(k5([KP - 1; 5]), &wild);
    assert!(f.to_limbs().iter().all(|&l| (l as u64) < KP));

    // Defaults and constants are canonical and are the additive identity.
    assert_eq!(M31::default(), M31::ZERO);
    assert_eq!(Qm31::default(), Qm31::ZERO);
    assert_eq!(Quintic::default(), Quintic::ZERO);
    assert_eq!(Decic::default(), Decic::ZERO);
    assert_eq!(BabyBearExt4Wide::default(), BabyBearExt4Wide::ZERO);
    assert_eq!(GoldilocksExt5::default(), GoldilocksExt5::ZERO);
    assert_eq!(baby_bear::W.get(), 11);
    assert_eq!(koala_bear::W.get(), 3);
    assert_eq!(goldilocks::W2.get(), 7);
    assert_eq!(goldilocks::W5.get(), 3);
    assert_eq!(Decic::Y.mul(Decic::Y), Decic::ONE.neg());
    assert_eq!(BabyBearExt10::Y.square(), BabyBearExt10::from_base(bb(11)));
    assert_eq!(KoalaBearExt10::Y.square(), KoalaBearExt10::from_base(kb(3)));
    for row in quintic::FROB1.iter().chain(quintic::FROB2.iter()) {
        assert!(row.iter().all(|&v| v < MP));
    }
    for row in koala_bear::quintic::FROB1.iter().chain(koala_bear::quintic::FROB2.iter()) {
        assert!(row.iter().all(|&v| v < KP));
    }
    for row in baby_bear::quintic::FROB1.iter().chain(baby_bear::quintic::FROB2.iter()) {
        assert!(row.iter().all(|&v| v < BP));
    }

    // Montgomery codec: inverse pair, and R_INV is 2^-32.
    assert_eq!(mulm(baby_bear::R_INV as u64, (1u64 << 32) % BP, BP), 1);
    assert_eq!(mulm(koala_bear::R_INV as u64, (1u64 << 32) % KP, KP), 1);
    let mut r = Rng(0x4d);
    for _ in 0..20_000 {
        let x = r.lim(BP);
        assert_eq!(bb(x).to_monty() as u64, mulm(x, (1u64 << 32) % BP, BP));
        assert_eq!(BabyBear::from_monty(bb(x).to_monty()), Some(bb(x)));
        assert_eq!(bb(x).to_monty(), P3BabyBear::from_u32(x as u32).to_unique_u32_monty());
        let x = r.lim(KP);
        assert_eq!(kb(x).to_monty() as u64, mulm(x, (1u64 << 32) % KP, KP));
        assert_eq!(KoalaBear::from_monty(kb(x).to_monty()), Some(kb(x)));
        assert_eq!(kb(x).to_monty(), P3KoalaBear::from_u32(x as u32).to_unique_u32_monty());
    }
}

trait MontyRaw {
    fn to_unique_u32_monty(self) -> u32;
}
impl MontyRaw for P3BabyBear {
    fn to_unique_u32_monty(self) -> u32 {
        // Plonky3 stores x * 2^32 mod P; recover it from the canonical value.
        mulm(self.as_canonical_u32() as u64, (1u64 << 32) % BP, BP) as u32
    }
}
impl MontyRaw for P3KoalaBear {
    fn to_unique_u32_monty(self) -> u32 {
        mulm(self.as_canonical_u32() as u64, (1u64 << 32) % KP, KP) as u32
    }
}

/// Byte codecs round-trip on every type, at the maximal element and at random.
#[test]
fn sound_byte_codecs_round_trip_on_all_types() {
    let mut r = Rng(0xc0dec);
    for i in 0..2_000 {
        macro_rules! pick {
            ($t:ty) => {
                if i == 0 { <$t>::maxv() } else { <$t>::rnd(&mut r) }
            };
        }
        let x = pick!(M31);
        assert_eq!(M31::from_le_bytes(x.to_le_bytes()), Some(x));
        let x = pick!(BabyBear);
        assert_eq!(BabyBear::from_le_bytes(x.to_le_bytes()), Some(x));
        let x = pick!(KoalaBear);
        assert_eq!(KoalaBear::from_le_bytes(x.to_le_bytes()), Some(x));
        let x = pick!(Goldilocks);
        assert_eq!(Goldilocks::from_le_bytes(x.to_le_bytes()), Some(x));
        let x = pick!(Qm31);
        assert_eq!(Qm31::from_le_bytes(&x.to_le_bytes()), Some(x));
        assert_eq!(Qm31::new(x.coords()[0], x.coords()[1], x.coords()[2], x.coords()[3]), x);
        let x = pick!(BabyBearExt4);
        assert_eq!(BabyBearExt4::from_le_bytes(&x.to_le_bytes()), Some(x));
        assert_eq!(BabyBearExt4Wide::from_ext4(x).to_ext4(), x);
        let c = BabyBearExt4Wide::from_ext4(x).coords();
        assert_eq!(BabyBearExt4Wide::new(c[0], c[1], c[2], c[3]), Some(BabyBearExt4Wide::from_ext4(x)));
        let x = pick!(KoalaBearExt4);
        assert_eq!(KoalaBearExt4::from_le_bytes(&x.to_le_bytes()), Some(x));
        assert_eq!(KoalaBearExt4Wide::from_ext4(x).to_ext4(), x);
        let x = pick!(Quintic);
        assert_eq!(Quintic::from_le_bytes(&x.to_le_bytes()), Some(x));
        assert_eq!(Quintic::from_limbs(x.to_limbs()), Some(x));
        let mut buf = [0xAAu8; 20];
        x.write_le_bytes(&mut buf);
        assert_eq!(buf, x.to_le_bytes());
        let x = pick!(BabyBearExt5);
        assert_eq!(BabyBearExt5::from_le_bytes(&x.to_le_bytes()), Some(x));
        let mut buf = [0xAAu8; 20];
        x.write_le_bytes(&mut buf);
        assert_eq!(buf, x.to_le_bytes());
        let x = pick!(KoalaBearExt5);
        assert_eq!(KoalaBearExt5::from_le_bytes(&x.to_le_bytes()), Some(x));
        let mut buf = [0xAAu8; 20];
        x.write_le_bytes(&mut buf);
        assert_eq!(buf, x.to_le_bytes());
        let x = pick!(Decic);
        assert_eq!(Decic::from_le_bytes(&x.to_le_bytes()), Some(x));
        assert_eq!(Decic::new(x.lo(), x.hi()), x);
        let x = pick!(BabyBearExt10);
        assert_eq!(BabyBearExt10::from_le_bytes(&x.to_le_bytes()), Some(x));
        let x = pick!(KoalaBearExt10);
        assert_eq!(KoalaBearExt10::from_le_bytes(&x.to_le_bytes()), Some(x));
        let x = pick!(GoldilocksExt2);
        assert_eq!(GoldilocksExt2::from_le_bytes(&x.to_le_bytes()), Some(x));
        let x = pick!(GoldilocksExt5);
        assert_eq!(GoldilocksExt5::from_le_bytes(&x.to_le_bytes()), Some(x));
    }
    // Wrong slice lengths are refused, not indexed.
    for n in [0usize, 1, 19, 21, 39, 40, 41, 64] {
        let b = vec![0u8; n];
        assert_eq!(Quintic::from_le_bytes(&b).is_some(), n == 20);
        assert_eq!(BabyBearExt5::from_le_bytes(&b).is_some(), n == 20);
        assert_eq!(KoalaBearExt5::from_le_bytes(&b).is_some(), n == 20);
        assert_eq!(Decic::from_le_bytes(&b).is_some(), n == 40);
        assert_eq!(BabyBearExt10::from_le_bytes(&b).is_some(), n == 40);
        assert_eq!(KoalaBearExt10::from_le_bytes(&b).is_some(), n == 40);
    }
}

// ---------------------------------------------------------------------------
// Sound: kernels on every corner of the limb box.
//
// The kernels sum several 62-bit products in a `u64` before reducing, with
// wrapping operations, so an overflow would be silent under either setting of
// `overflow-checks`. A sum of products is largest at a corner of the box
// `[0, P - 1]^n`, and the signed forms (`x + bias - y`) are largest where the
// subtracted limbs are zero, so every corner is tried.
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq)]
enum Q5 {
    M31,
    Bb,
    Kb,
}

fn naive5(a: [u64; 5], b: [u64; 5], p: u64, kind: Q5) -> [u64; 5] {
    let mut c = [0u64; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] = addm(c[i + j], mulm(a[i], b[j], p), p);
        }
    }
    for k in (5..9).rev() {
        let h = c[k];
        match kind {
            // X^5 = X + 6
            Q5::M31 => {
                c[k - 4] = addm(c[k - 4], h, p);
                c[k - 5] = addm(c[k - 5], mulm(6, h, p), p);
            }
            // X^5 = 2
            Q5::Bb => c[k - 5] = addm(c[k - 5], mulm(2, h, p), p),
            // X^5 = 1 - X^2
            Q5::Kb => {
                c[k - 5] = addm(c[k - 5], h, p);
                c[k - 3] = subm(c[k - 3], h, p);
            }
        }
    }
    [c[0], c[1], c[2], c[3], c[4]]
}

fn add5(a: [u64; 5], b: [u64; 5], p: u64) -> [u64; 5] {
    core::array::from_fn(|i| addm(a[i], b[i], p))
}
fn scale5(a: [u64; 5], s: u64, p: u64) -> [u64; 5] {
    core::array::from_fn(|i| mulm(a[i], s, p))
}

macro_rules! quintic_corners {
    ($name:ident, $p:expr, $kind:expr, $ctor:ident, $module:path, $raw_bounds:expr, $lazy_bounds:expr) => {
        #[test]
        fn $name() {
            use $module as qm;
            let p: u64 = $p;
            let vals = [0u64, 1, p - 2, p - 1];
            let raw_bounds: [u64; 5] = $raw_bounds;
            let lazy_bounds: [u64; 5] = $lazy_bounds;
            let addend = [p - 1; 5];
            let mut checked = 0u64;
            for code in 0u32..(1 << 20) {
                let a: [u64; 5] = core::array::from_fn(|i| vals[((code >> (2 * i)) & 3) as usize]);
                let b: [u64; 5] =
                    core::array::from_fn(|i| vals[((code >> (10 + 2 * i)) & 3) as usize]);
                let want = naive5(a, b, p, $kind);
                let (x, y) = ($ctor(a), $ctor(b));
                assert_eq!(x.mul(y), $ctor(want), "mul {a:?} {b:?}");
                let raw = x.mul_raw(y);
                let lazy = x.mul_lazy(y);
                for k in 0..5 {
                    assert_eq!(raw[k] % p, want[k], "mul_raw {a:?} {b:?}");
                    assert!(raw[k] <= raw_bounds[k], "mul_raw bound limb {k} {a:?} {b:?}");
                    assert_eq!(lazy[k] % p, want[k], "mul_lazy {a:?} {b:?}");
                    assert!(lazy[k] <= lazy_bounds[k], "mul_lazy bound limb {k} {a:?} {b:?}");
                }
                assert_eq!(x.mul_double(y), $ctor(scale5(want, 2, p)), "mul_double {a:?} {b:?}");
                let with_add = $ctor(add5(want, addend, p));
                assert_eq!(x.mul_add(y, $ctor(addend)), with_add, "mul_add {a:?} {b:?}");
                let prep = qm::Prepared::new(x);
                assert_eq!(prep.value(), x);
                assert_eq!(prep.mul(y), $ctor(want), "Prepared::mul {a:?} {b:?}");
                assert_eq!(prep.mul_add(y, $ctor(addend)), with_add, "Prepared::mul_add");
                if a == b {
                    assert_eq!(x.square(), $ctor(want), "square {a:?}");
                    assert_eq!(x.pow5(), x.mul(x).mul(x).mul(x).mul(x), "pow5 {a:?}");
                    match x.try_inv() {
                        Some(inv) => assert_eq!(x.mul(inv), qm::Quintic::ONE, "inv {a:?}"),
                        None => assert_eq!(a, [0; 5]),
                    }
                    assert_eq!(qm::inv_f(x), x.try_inv());
                }
                checked += 1;
            }
            assert_eq!(checked, 1 << 20);
        }
    };
}

quintic_corners!(
    sound_m31_quintic_kernels_on_every_corner,
    MP,
    Q5::M31,
    q5,
    solmath_fields::quintic,
    // Documented on `mul_raw`: r[0] <= 7 (P - 1), r[1..=3] <= 8 (P - 1), r[4] <= 2 (P - 1).
    [7 * (MP - 1), 8 * (MP - 1), 8 * (MP - 1), 8 * (MP - 1), 2 * (MP - 1)],
    // Documented on `mul_lazy`.
    [
        (MP - 1) * (MP - 1) + 6 * (MP - 1),
        2 * (MP - 1) * (MP - 1) + 7 * (MP - 1),
        3 * (MP - 1) * (MP - 1) + 7 * (MP - 1),
        18_446_744_054_382_198_786,
        (MP - 1) * (MP - 1) + 2 * (MP - 1)
    ]
);
quintic_corners!(
    sound_baby_bear_quintic_kernels_on_every_corner,
    BP,
    Q5::Bb,
    b5,
    solmath_fields::baby_bear::quintic,
    [3 * (BP - 1), 3 * (BP - 1), 3 * (BP - 1), 3 * (BP - 1), BP - 1],
    [
        (BP - 1) * (BP - 1) + 2 * (BP - 1),
        2 * (BP - 1) * (BP - 1) + 2 * (BP - 1),
        3 * (BP - 1) * (BP - 1) + 2 * (BP - 1),
        16_212_958_662_560_317_440,
        (BP - 1) * (BP - 1) + (BP - 1)
    ]
);
quintic_corners!(
    sound_koala_bear_quintic_kernels_on_every_corner,
    KP,
    Q5::Kb,
    k5,
    solmath_fields::koala_bear::quintic,
    // Documented strict bounds r[0] < 3P, r[1] < 2P, r[2] < 4P, r[3] < 3P, r[4] < 2P.
    [3 * KP - 1, 2 * KP - 1, 4 * KP - 1, 3 * KP - 1, 2 * KP - 1],
    [
        (KP - 1) * (KP - 1) + 2 * KP - 1,
        2 * (KP - 1) * (KP - 1) + KP - 1,
        3 * (KP - 1) * (KP - 1) + 3 * KP - 2,
        18_159_639_618_771_746_817,
        (KP - 1) * (KP - 1) + 2 * KP - 1
    ]
);

/// `(a0 + a1 Y)(b0 + b1 Y)` with `Y^2 = w` (`w` given modulo `p`).
fn naive10(a: [[u64; 5]; 2], b: [[u64; 5]; 2], p: u64, kind: Q5, w: u64) -> [[u64; 5]; 2] {
    let p00 = naive5(a[0], b[0], p, kind);
    let p11 = naive5(a[1], b[1], p, kind);
    let p01 = naive5(a[0], b[1], p, kind);
    let p10 = naive5(a[1], b[0], p, kind);
    [add5(p00, scale5(p11, w, p), p), add5(p01, p10, p)]
}

macro_rules! decic_corners {
    ($name:ident, $p:expr, $kind:expr, $w:expr, $q:ident, $ty:ty) => {
        #[test]
        fn $name() {
            let p: u64 = $p;
            let mk = |v: [[u64; 5]; 2]| <$ty>::new($q(v[0]), $q(v[1]));
            let addend = [[p - 1; 5]; 2];
            // Every corner of {0, P - 1}^20.
            for code in 0u32..(1 << 20) {
                let limb = |i: u32| if (code >> i) & 1 == 1 { p - 1 } else { 0 };
                let a = [core::array::from_fn(|i| limb(i as u32)), core::array::from_fn(|i| limb(5 + i as u32))];
                let b = [
                    core::array::from_fn(|i| limb(10 + i as u32)),
                    core::array::from_fn(|i| limb(15 + i as u32)),
                ];
                let want = naive10(a, b, p, $kind, $w);
                let (x, y) = (mk(a), mk(b));
                assert_eq!(x.mul(y), mk(want), "mul {a:?} {b:?}");
                let want_add = [add5(want[0], addend[0], p), add5(want[1], addend[1], p)];
                assert_eq!(x.mul_add(y, mk(addend)), mk(want_add), "mul_add {a:?} {b:?}");
                // G x F forms against the full product with a zero Y part.
                let f_only = [b[0], [0; 5]];
                let want_f = naive10(a, f_only, p, $kind, $w);
                assert_eq!(x.mul_f($q(b[0])), mk(want_f), "mul_f");
                let want_fa = [add5(want_f[0], addend[0], p), add5(want_f[1], addend[1], p)];
                assert_eq!(x.mul_f_add($q(b[0]), mk(addend)), mk(want_fa), "mul_f_add");
                // Linear operations, by limb.
                let sum = [add5(a[0], b[0], p), add5(a[1], b[1], p)];
                assert_eq!(x.add(y), mk(sum));
                assert_eq!(x.add(y).sub(y), x);
                assert_eq!(x.add(x.neg()), <$ty>::ZERO);
                assert_eq!(x.double(), x.add(x));
                assert_eq!(x.add_f($q(b[0])), mk([sum[0], a[1]]));
                assert_eq!(x.add_f($q(b[0])).sub_f($q(b[0])), x);
                assert_eq!(<$ty>::from_f($q(a[0])), mk([a[0], [0; 5]]));
                assert_eq!((x.lo(), x.hi()), ($q(a[0]), $q(a[1])));
                if code & 0x3ff == (code >> 10) {
                    assert_eq!(x.square(), mk(want), "square {a:?}");
                    match x.try_inv() {
                        Some(inv) => assert_eq!(x.mul(inv), <$ty>::ONE, "inv {a:?}"),
                        None => assert_eq!(a, [[0; 5]; 2]),
                    }
                }
            }
        }
    };
}

decic_corners!(sound_m31_decic_kernels_on_every_corner, MP, Q5::M31, MP - 1, q5, Decic);
decic_corners!(sound_baby_bear_decic_kernels_on_every_corner, BP, Q5::Bb, 11, b5, BabyBearExt10);
decic_corners!(sound_koala_bear_decic_kernels_on_every_corner, KP, Q5::Kb, 3, k5, KoalaBearExt10);

fn naive4(a: [u64; 4], b: [u64; 4], p: u64, w: u64) -> [u64; 4] {
    let mut c = [0u64; 7];
    for i in 0..4 {
        for j in 0..4 {
            c[i + j] = addm(c[i + j], mulm(a[i], b[j], p), p);
        }
    }
    core::array::from_fn(|i| if i < 3 { addm(c[i], mulm(w, c[i + 4], p), p) } else { c[3] })
}

/// `Qm31`: `(a + b i) + (c + d i) u`, `i^2 = -1`, `u^2 = 2 + i`.
fn naive_qm31(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let p = MP;
    let cmul = |x: [u64; 2], y: [u64; 2]| -> [u64; 2] {
        [
            subm(mulm(x[0], y[0], p), mulm(x[1], y[1], p), p),
            addm(mulm(x[0], y[1], p), mulm(x[1], y[0], p), p),
        ]
    };
    let cadd = |x: [u64; 2], y: [u64; 2]| [addm(x[0], y[0], p), addm(x[1], y[1], p)];
    let (a0, a1, b0, b1) = ([a[0], a[1]], [a[2], a[3]], [b[0], b[1]], [b[2], b[3]]);
    let lo = cadd(cmul(a0, b0), cmul(cmul(a1, b1), [2, 1]));
    let hi = cadd(cmul(a0, b1), cmul(a1, b0));
    [lo[0], lo[1], hi[0], hi[1]]
}

#[test]
fn sound_quartic_kernels_on_every_corner() {
    for code in 0u32..(1 << 16) {
        let pick = |p: u64, i: u32| [0u64, 1, p - 2, p - 1][((code >> (2 * i)) & 3) as usize];
        // Qm31
        let a: [u64; 4] = core::array::from_fn(|i| pick(MP, i as u32));
        let b: [u64; 4] = core::array::from_fn(|i| pick(MP, 4 + i as u32));
        let mk = |v: [u64; 4]| Qm31::new(m(v[0]), m(v[1]), m(v[2]), m(v[3]));
        let want = naive_qm31(a, b);
        assert_eq!(mk(a).mul(mk(b)), mk(want), "qm31 mul {a:?} {b:?}");
        assert_eq!(mk(a).mul_m31(m(b[0])), mk(a.map(|v| mulm(v, b[0], MP))));
        if a == b {
            assert_eq!(mk(a).square(), mk(want), "qm31 square {a:?}");
            match mk(a).try_inv() {
                Some(inv) => assert_eq!(mk(a).mul(inv), Qm31::ONE, "qm31 inv {a:?}"),
                None => assert_eq!(a, [0; 4]),
            }
        }
        // BabyBear and KoalaBear, packed and wide.
        macro_rules! ext4 {
            ($p:expr, $w:expr, $f:ident, $t:ty, $wide:ty) => {{
                let a: [u64; 4] = core::array::from_fn(|i| pick($p, i as u32));
                let b: [u64; 4] = core::array::from_fn(|i| pick($p, 4 + i as u32));
                let mk = |v: [u64; 4]| <$t>::new($f(v[0]), $f(v[1]), $f(v[2]), $f(v[3]));
                let want = naive4(a, b, $p, $w);
                assert_eq!(mk(a).mul(mk(b)), mk(want), "ext4 mul {a:?} {b:?}");
                let (wa, wb) = (<$wide>::from_ext4(mk(a)), <$wide>::from_ext4(mk(b)));
                assert_eq!(wa.mul(wb).to_ext4(), mk(want), "wide mul {a:?} {b:?}");
                assert_eq!(wa.add(wb).to_ext4(), mk(a).add(mk(b)));
                assert_eq!(wa.sub(wb).to_ext4(), mk(a).sub(mk(b)));
                assert_eq!(wa.neg().to_ext4(), mk(a).neg());
                assert_eq!(wa.mul_base(b[0]).to_ext4(), mk(a).mul_base($f(b[0])));
                assert!(wa.mul(wb).coords().iter().all(|&l| l < $p));
                assert_eq!(mk(a).add(mk(b)).sub(mk(b)), mk(a));
                assert_eq!(mk(a).add(mk(a).neg()), <$t>::ZERO);
                if a == b {
                    assert_eq!(mk(a).square(), mk(want), "ext4 square {a:?}");
                    assert_eq!(wa.square().to_ext4(), mk(want), "wide square {a:?}");
                    match mk(a).try_inv() {
                        Some(inv) => assert_eq!(mk(a).mul(inv), <$t>::ONE, "ext4 inv {a:?}"),
                        None => assert_eq!(a, [0; 4]),
                    }
                }
            }};
        }
        ext4!(BP, 11, bb, BabyBearExt4, BabyBearExt4Wide);
        ext4!(KP, 3, kb, KoalaBearExt4, KoalaBearExt4Wide);
    }
}

#[test]
fn sound_31_bit_base_fields_on_edge_grids() {
    macro_rules! grid {
        ($t:ty, $f:ident, $p:expr) => {{
            let p: u64 = $p;
            let e = [0u64, 1, 2, 3, p / 2, p / 2 + 1, (1 << 16) - 1, 1 << 16, (1 << 30) + 1, p - 3, p - 2, p - 1];
            for &a in &e {
                for &b in &e {
                    assert_eq!($f(a).mul($f(b)).get() as u64, mulm(a, b, p));
                    assert_eq!($f(a).add($f(b)).get() as u64, addm(a, b, p));
                    assert_eq!($f(a).sub($f(b)).get() as u64, subm(a, b, p));
                    assert_eq!(<$t>::add_wide(a, b), addm(a, b, p));
                    assert_eq!(<$t>::sub_wide(a, b), subm(a, b, p));
                    assert_eq!(<$t>::mul_wide(a, b), mulm(a, b, p));
                }
                assert_eq!($f(a).square().get() as u64, mulm(a, a, p));
                assert_eq!($f(a).neg().get() as u64, subm(0, a, p));
                match $f(a).try_inv() {
                    Some(inv) => assert_eq!(mulm(inv.get() as u64, a, p), 1),
                    None => assert_eq!(a, 0),
                }
            }
            // Inverse on a dense low range and on the top of the field.
            for a in (1..20_000u64).chain(p - 20_000..p) {
                let inv = $f(a).try_inv().unwrap();
                assert!((inv.get() as u64) < p);
                assert_eq!(mulm(inv.get() as u64, a, p), 1);
            }
        }};
    }
    grid!(M31, m, MP);
    grid!(BabyBear, bb, BP);
    grid!(KoalaBear, kb, KP);
    for a in [0u64, 1, MP / 2, MP / 2 + 1, MP - 1] {
        assert_eq!(m(a).double().get() as u64, addm(a, a, MP));
    }
}

fn gl_edges() -> [u64; 12] {
    [
        0,
        1,
        2,
        0xFFFF_FFFF,
        0x1_0000_0000,
        0x1_0000_0001,
        1 << 63,
        0xFFFF_FFFE_FFFF_FFFF,
        0xFFFF_FFFF_0000_0000 - 0xFFFF_FFFF,
        GP - 0x1_0000_0000,
        GP - 2,
        GP - 1,
    ]
}

#[test]
fn sound_goldilocks_kernels_on_edge_grids() {
    let e = gl_edges();
    // Base field: every pair of edges, and the two inverses on every edge.
    for &a in &e {
        for &b in &e {
            assert_eq!(gl(a).mul(gl(b)).get(), mulm(a, b, GP));
            assert_eq!(gl(a).add(gl(b)).get(), addm(a, b, GP));
            assert_eq!(gl(a).sub(gl(b)).get(), subm(a, b, GP));
        }
        assert_eq!(gl(a).square().get(), mulm(a, a, GP));
        assert_eq!(gl(a).neg().get(), subm(0, a, GP));
        assert_eq!(gl(a).try_inv_vartime(), gl(a).try_inv());
        match gl(a).try_inv() {
            Some(inv) => assert_eq!(mulm(inv.get(), a, GP), 1),
            None => assert_eq!(a, 0),
        }
        for exp in [0u64, 1, 2, 7, GP - 2, GP - 1, u64::MAX] {
            let mut want = 1u64;
            let mut base = a;
            let mut k = exp;
            while k > 0 {
                if k & 1 == 1 {
                    want = mulm(want, base, GP);
                }
                base = mulm(base, base, GP);
                k >>= 1;
            }
            assert_eq!(gl(a).pow(exp).get(), want, "pow {a} {exp}");
        }
    }
    // Small values walk the Euclidean loop through its shortest and longest exits.
    for a in (1u64..=2_000).chain(GP - 2_000..GP) {
        let inv = gl(a).try_inv_vartime().unwrap();
        assert!(inv.get() < GP);
        assert_eq!(mulm(inv.get(), a, GP), 1, "vartime inverse of {a}");
        assert_eq!(Some(inv), gl(a).try_inv());
    }
    // Consecutive Fibonacci numbers are the worst case of the Euclidean algorithm.
    let (mut f0, mut f1) = (1u64, 2u64);
    while f1 < GP / 2 {
        for a in [f0, f1, GP - f0, GP - f1] {
            assert_eq!(gl(a).try_inv_vartime(), gl(a).try_inv(), "fib {a}");
        }
        (f0, f1) = (f1, f0 + f1);
    }
    // Quadratic extension: every quadruple of edges.
    for &a0 in &e {
        for &a1 in &e {
            let x = GoldilocksExt2::new(gl(a0), gl(a1));
            for &b0 in &e {
                for &b1 in &e {
                    let y = GoldilocksExt2::new(gl(b0), gl(b1));
                    let c0 = addm(mulm(a0, b0, GP), mulm(7, mulm(a1, b1, GP), GP), GP);
                    let c1 = addm(mulm(a0, b1, GP), mulm(a1, b0, GP), GP);
                    assert_eq!(x.mul(y), GoldilocksExt2::new(gl(c0), gl(c1)));
                }
            }
            assert_eq!(x.square(), x.mul(x));
            assert_eq!(x.try_inv_vartime(), x.try_inv());
            match x.try_inv() {
                Some(inv) => assert_eq!(x.mul(inv), GoldilocksExt2::ONE),
                None => assert_eq!((a0, a1), (0, 0)),
            }
        }
    }
    // Quintic extension: every corner of a four-value box.
    let vals = [0u64, GP - 1, 0xFFFF_FFFF, 0xFFFF_FFFE_FFFF_FFFF];
    for code in 0u32..(1 << 20) {
        let a: [u64; 5] = core::array::from_fn(|i| vals[((code >> (2 * i)) & 3) as usize]);
        let b: [u64; 5] = core::array::from_fn(|i| vals[((code >> (10 + 2 * i)) & 3) as usize]);
        let mut c = [0u64; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] = addm(c[i + j], mulm(a[i], b[j], GP), GP);
            }
        }
        let want: [u64; 5] =
            core::array::from_fn(|i| if i < 4 { addm(c[i], mulm(3, c[i + 5], GP), GP) } else { c[4] });
        let mk = |v: [u64; 5]| GoldilocksExt5::new(gl(v[0]), gl(v[1]), gl(v[2]), gl(v[3]), gl(v[4]));
        assert_eq!(mk(a).mul(mk(b)), mk(want), "gl5 mul {a:?} {b:?}");
        if a == b {
            assert_eq!(mk(a).square(), mk(want), "gl5 square {a:?}");
            assert_eq!(mk(a).try_inv_vartime(), mk(a).try_inv());
            match mk(a).try_inv() {
                Some(inv) => assert_eq!(mk(a).mul(inv), GoldilocksExt5::ONE, "gl5 inv {a:?}"),
                None => assert_eq!(a, [0; 5]),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Sound: every slice helper at every length around its unroll boundaries, with
// maximal values in every position and with operands of different lengths.
// ---------------------------------------------------------------------------

#[test]
fn sound_dot_products_at_every_length_and_with_unequal_lengths() {
    check_dot::<M31, M31>(&|a, b| M31::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<BabyBear, BabyBear>(&|a, b| BabyBear::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<KoalaBear, KoalaBear>(&|a, b| KoalaBear::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<Goldilocks, Goldilocks>(&|a, b| Goldilocks::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<BabyBearExt4, BabyBearExt4>(&|a, b| BabyBearExt4::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<KoalaBearExt4, KoalaBearExt4>(&|a, b| KoalaBearExt4::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<BabyBearExt5, BabyBearExt5>(&|a, b| BabyBearExt5::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<KoalaBearExt5, KoalaBearExt5>(&|a, b| KoalaBearExt5::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<BabyBearExt10, BabyBearExt10>(&|a, b| BabyBearExt10::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<KoalaBearExt10, KoalaBearExt10>(&|a, b| KoalaBearExt10::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<GoldilocksExt2, GoldilocksExt2>(&|a, b| GoldilocksExt2::dot_product(a, b), &|x, y| x.mul(y));
    check_dot::<GoldilocksExt5, GoldilocksExt5>(&|a, b| GoldilocksExt5::dot_product(a, b), &|x, y| x.mul(y));
    // Extension by base.
    check_dot::<BabyBearExt4, BabyBear>(&|a, b| BabyBearExt4::dot_base(a, b), &|x, y| x.mul_base(y));
    check_dot::<KoalaBearExt4, KoalaBear>(&|a, b| KoalaBearExt4::dot_base(a, b), &|x, y| x.mul_base(y));
    check_dot::<BabyBearExt5, BabyBear>(&|a, b| BabyBearExt5::dot_base(a, b), &|x, y| x.mul_base(y));
    check_dot::<KoalaBearExt5, KoalaBear>(&|a, b| KoalaBearExt5::dot_base(a, b), &|x, y| x.mul_base(y));
    check_dot::<BabyBearExt5, BabyBear>(&|a, b| baby_bear::quintic::base_dot(a, b), &|x, y| x.mul_base(y));
    check_dot::<KoalaBearExt5, KoalaBear>(&|a, b| koala_bear::quintic::base_dot(a, b), &|x, y| x.mul_base(y));
    check_dot::<Quintic, M31>(&|a, b| quintic::m31_dot(a, b), &|x, y| x.mul_m31(y));
    check_dot::<BabyBearExt10, BabyBear>(&|a, b| BabyBearExt10::dot_base(a, b), &|x, y| x.mul_base(y));
    check_dot::<KoalaBearExt10, KoalaBear>(&|a, b| KoalaBearExt10::dot_base(a, b), &|x, y| x.mul_base(y));
    check_dot::<BabyBearExt10, BabyBearExt5>(&|a, b| BabyBearExt10::dot_f(a, b), &|x, y| x.mul_f(y));
    check_dot::<KoalaBearExt10, KoalaBearExt5>(&|a, b| KoalaBearExt10::dot_f(a, b), &|x, y| x.mul_f(y));
    check_dot::<GoldilocksExt2, Goldilocks>(&|a, b| GoldilocksExt2::dot_base(a, b), &|x, y| x.mul_base(y));
    check_dot::<GoldilocksExt5, Goldilocks>(&|a, b| GoldilocksExt5::dot_base(a, b), &|x, y| x.mul_base(y));
    // The streaming accumulators agree with the slice forms.
    check_dot::<Quintic, Quintic>(
        &|a, b| {
            let mut d = quintic::DenseDot::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul(y),
    );
    check_dot::<Quintic, M31>(
        &|a, b| {
            let mut d = quintic::ScalarDot::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul_m31(y),
    );
    check_dot::<Decic, Quintic>(
        &|a, b| {
            let mut d = decic::DenseDotGF::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul_f(y),
    );
    check_dot::<BabyBearExt5, BabyBearExt5>(
        &|a, b| {
            let mut d = baby_bear::quintic::DenseDot::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul(y),
    );
    check_dot::<KoalaBearExt5, KoalaBearExt5>(
        &|a, b| {
            let mut d = koala_bear::quintic::DenseDot::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul(y),
    );
    check_dot::<BabyBearExt5, BabyBear>(
        &|a, b| {
            let mut d = baby_bear::quintic::ScalarDot::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul_base(y),
    );
    check_dot::<KoalaBearExt5, KoalaBear>(
        &|a, b| {
            let mut d = koala_bear::quintic::ScalarDot::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul_base(y),
    );
    check_dot::<BabyBearExt10, BabyBearExt5>(
        &|a, b| {
            let mut d = baby_bear::decic::DenseDotGF::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul_f(y),
    );
    check_dot::<KoalaBearExt10, KoalaBearExt5>(
        &|a, b| {
            let mut d = koala_bear::decic::DenseDotGF::new();
            a.iter().zip(b).for_each(|(x, y)| d.push(*x, *y));
            d.finish()
        },
        &|x, y| x.mul_f(y),
    );
}

#[test]
fn sound_eval_poly_at_every_length() {
    check_eval::<M31>(&|c, x| M31::eval_poly(c, x));
    check_eval::<BabyBear>(&|c, x| BabyBear::eval_poly(c, x));
    check_eval::<KoalaBear>(&|c, x| KoalaBear::eval_poly(c, x));
    check_eval::<Goldilocks>(&|c, x| Goldilocks::eval_poly(c, x));
    check_eval::<BabyBearExt4>(&|c, x| BabyBearExt4::eval_poly(c, x));
    check_eval::<KoalaBearExt4>(&|c, x| KoalaBearExt4::eval_poly(c, x));
    check_eval::<BabyBearExt5>(&|c, x| BabyBearExt5::eval_poly(c, x));
    check_eval::<KoalaBearExt5>(&|c, x| KoalaBearExt5::eval_poly(c, x));
    check_eval::<GoldilocksExt2>(&|c, x| GoldilocksExt2::eval_poly(c, x));
    check_eval::<GoldilocksExt5>(&|c, x| GoldilocksExt5::eval_poly(c, x));
}

#[test]
fn sound_batch_inversion_contract_identical_on_all_twelve_types() {
    check_batch::<M31>(&|v, s| M31::batch_inv(v, s), &|x, o| M31::batch_inv_into(x, o));
    check_batch::<BabyBear>(&|v, s| BabyBear::batch_inv(v, s), &|x, o| BabyBear::batch_inv_into(x, o));
    check_batch::<KoalaBear>(&|v, s| KoalaBear::batch_inv(v, s), &|x, o| KoalaBear::batch_inv_into(x, o));
    check_batch::<Goldilocks>(&|v, s| Goldilocks::batch_inv(v, s), &|x, o| Goldilocks::batch_inv_into(x, o));
    check_batch::<BabyBearExt4>(&|v, s| BabyBearExt4::batch_inv(v, s), &|x, o| BabyBearExt4::batch_inv_into(x, o));
    check_batch::<KoalaBearExt4>(&|v, s| KoalaBearExt4::batch_inv(v, s), &|x, o| KoalaBearExt4::batch_inv_into(x, o));
    check_batch::<BabyBearExt5>(&|v, s| BabyBearExt5::batch_inv(v, s), &|x, o| BabyBearExt5::batch_inv_into(x, o));
    check_batch::<KoalaBearExt5>(&|v, s| KoalaBearExt5::batch_inv(v, s), &|x, o| KoalaBearExt5::batch_inv_into(x, o));
    check_batch::<BabyBearExt10>(&|v, s| BabyBearExt10::batch_inv(v, s), &|x, o| BabyBearExt10::batch_inv_into(x, o));
    check_batch::<KoalaBearExt10>(&|v, s| KoalaBearExt10::batch_inv(v, s), &|x, o| KoalaBearExt10::batch_inv_into(x, o));
    check_batch::<GoldilocksExt2>(&|v, s| GoldilocksExt2::batch_inv(v, s), &|x, o| GoldilocksExt2::batch_inv_into(x, o));
    check_batch::<GoldilocksExt5>(&|v, s| GoldilocksExt5::batch_inv(v, s), &|x, o| GoldilocksExt5::batch_inv_into(x, o));
    // The variable-time forms keep the same contract.
    check_batch::<Goldilocks>(&|v, s| Goldilocks::batch_inv_vartime(v, s), &|x, o| Goldilocks::batch_inv_into(x, o));
    check_batch::<GoldilocksExt2>(&|v, s| GoldilocksExt2::batch_inv_vartime(v, s), &|x, o| GoldilocksExt2::batch_inv_into(x, o));
    check_batch::<GoldilocksExt5>(&|v, s| GoldilocksExt5::batch_inv_vartime(v, s), &|x, o| GoldilocksExt5::batch_inv_into(x, o));
}

/// The million-term chunk boundaries of `sum` and of the Goldilocks inner
/// products, with every term at the value that makes each column largest.
#[test]
fn sound_million_term_chunk_boundaries() {
    const C: usize = 1 << 20;
    for n in [C - 1, C, C + 1, C + 31, C + 32, C + 33, 2 * C, 2 * C + 1] {
        let xs = vec![m(MP - 1); n];
        assert_eq!(M31::sum(&xs).get() as u64, mulm(n as u64, MP - 1, MP), "m31 sum {n}");
    }
    for n in [0usize, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65] {
        let xs = vec![m(MP - 1); n];
        assert_eq!(M31::sum(&xs).get() as u64, mulm(n as u64, MP - 1, MP), "m31 sum {n}");
        let xs = vec![gl(GP - 1); n];
        assert_eq!(Goldilocks::sum(&xs).get(), mulm(n as u64, GP - 1, GP), "gl sum {n}");
    }
    // 0xFFFFFFFE_FFFFFFFF has both 32-bit halves near their maximum.
    let heavy = 0xFFFF_FFFE_FFFF_FFFFu64;
    for v in [GP - 1, heavy, 0xFFFF_FFFF] {
        for n in [C - 1, C, C + 1, C + 5, 2 * C + 3] {
            let xs = vec![gl(v); n];
            assert_eq!(Goldilocks::sum(&xs).get(), mulm(n as u64 % GP, v, GP), "gl sum {v:x} {n}");
            let want = mulm(n as u64, mulm(v, v, GP), GP);
            assert_eq!(Goldilocks::dot_product(&xs, &xs).get(), want, "gl dot {v:x} {n}");
        }
        for n in [C, C + 1] {
            let e2 = vec![GoldilocksExt2::new(gl(v), gl(v)); n];
            let bs = vec![gl(v); n];
            let term = mulm(n as u64, mulm(v, v, GP), GP);
            assert_eq!(GoldilocksExt2::dot_base(&e2, &bs), GoldilocksExt2::new(gl(term), gl(term)));
            let e5 = vec![GoldilocksExt5::new(gl(v), gl(v), gl(v), gl(v), gl(v)); n];
            let got = GoldilocksExt5::dot_base(&e5, &bs);
            assert_eq!(got, GoldilocksExt5::new(gl(term), gl(term), gl(term), gl(term), gl(term)));
        }
        const H: usize = 1 << 19;
        for n in [H - 1, H, H + 1, 2 * H + 1] {
            let x2 = GoldilocksExt2::new(gl(v), gl(v));
            let e2 = vec![x2; n];
            let one = x2.mul(x2);
            let want = one.mul_base(gl(n as u64));
            assert_eq!(GoldilocksExt2::dot_product(&e2, &e2), want, "gl2 dot {v:x} {n}");
            let x5 = GoldilocksExt5::new(gl(v), gl(v), gl(v), gl(v), gl(v));
            let e5 = vec![x5; n];
            let want = x5.mul(x5).mul_base(gl(n as u64));
            assert_eq!(GoldilocksExt5::dot_product(&e5, &e5), want, "gl5 dot {v:x} {n}");
        }
    }
}

/// Every `DenseDot` at its documented capacity and one push past it, every
/// limb of every operand at `P - 1` (the input that makes each accumulator
/// limb largest). The accumulators do not count pushes and do not panic; the
/// documented limits are safe, with slack: M31 states `2^27` where the limbs
/// first wrap near `2^30` (`mul_raw` limbs are at most `8 (P - 1)`, and the
/// `DenseDot` doc uses `64 P`). Ignored by default: six billion pushes.
#[test]
#[ignore = "about 95 s in release: cargo test --release --test review2 -- --ignored"]
fn sound_dense_dot_accumulators_at_documented_capacity_and_one_past() {
    use core::hint::black_box;
    // M31: 2^27, 2^27 + 1, and 2^30 (eight times the documented limit).
    let x = q5([MP - 1; 5]);
    let one = x.mul(x);
    let mut d = quintic::DenseDot::new();
    let mut g = decic::DenseDotGF::new();
    let xg = Decic::new(x, x);
    let mut n = 0u64;
    for stop in [1u64 << 27, (1 << 27) + 1, 1 << 30] {
        while n < stop {
            d.push(black_box(x), x);
            g.push(xg, black_box(x));
            n += 1;
        }
        assert_eq!(d.finish(), one.mul_m31(m(n % MP)), "m31 DenseDot after {n}");
    }
    // `DenseDotGF` is neither `Clone` nor `Copy` (`DenseDot` is both), so it
    // can be read once only: here after the last push.
    let gf = g.finish();
    assert_eq!((gf.lo(), gf.hi()), (one.mul_m31(m(n % MP)), one.mul_m31(m(n % MP))));
    // BabyBear: 3_054_198_966 and one past.
    let x = b5([BP - 1; 5]);
    let one = x.mul(x);
    let mut d = baby_bear::quintic::DenseDot::new();
    let mut g = baby_bear::decic::DenseDotGF::new();
    let xg = BabyBearExt10::new(x, x);
    let mut n = 0u64;
    for stop in [3_054_198_966u64, 3_054_198_967] {
        while n < stop {
            d.push(black_box(x), x);
            g.push(xg, black_box(x));
            n += 1;
        }
        let want = one.mul_base(bb(n % BP));
        assert_eq!(d.finish(), want, "baby bear DenseDot after {n}");
    }
    let (gf, want) = (g.finish(), one.mul_base(bb(n % BP)));
    assert_eq!((gf.lo(), gf.hi()), (want, want));
    // KoalaBear: 2_164_392_967 and one past.
    let x = k5([KP - 1; 5]);
    let one = x.mul(x);
    let mut d = koala_bear::quintic::DenseDot::new();
    let mut g = koala_bear::decic::DenseDotGF::new();
    let xg = KoalaBearExt10::new(x, x);
    let mut n = 0u64;
    for stop in [2_164_392_967u64, 2_164_392_968] {
        while n < stop {
            d.push(black_box(x), x);
            g.push(xg, black_box(x));
            n += 1;
        }
        let want = one.mul_base(kb(n % KP));
        assert_eq!(d.finish(), want, "koala bear DenseDot after {n}");
    }
    let (gf, want) = (g.finish(), one.mul_base(kb(n % KP)));
    assert_eq!((gf.lo(), gf.hi()), (want, want));
    // ScalarDot folds every four pushes, so it has no capacity; a long run of
    // maximal terms with `finish` taken at every residue of the fold cadence.
    let (x, y) = (q5([MP - 1; 5]), m(MP - 1));
    let mut s = quintic::ScalarDot::new();
    for n in 1..=1_000_003u64 {
        s.push(x, y);
        if n > 999_990 {
            assert_eq!(s.finish(), x.mul_m31(y).mul_m31(m(n % MP)));
        }
    }
}

// ---------------------------------------------------------------------------
// Sound: circle helpers, packers and fixed-arity sums on maximal values.
// ---------------------------------------------------------------------------

#[test]
fn sound_m31_quintic_helpers_on_maximal_values() {
    let mut r = Rng(0xc1c);
    let mut elems: Vec<Quintic> = vec![q5([MP - 1; 5]), q5([0, MP - 1, 0, 0, 0]), q5([MP - 1, 1, 0, 0, 0])];
    elems.extend((0..2_000).map(|_| Quintic::rnd(&mut r)));
    for &t in &elems {
        let in_base = t.to_limbs()[1..].iter().all(|&l| l == 0);
        match quintic::circle_point_from_param_f(t) {
            None => assert!(in_base, "None for a parameter outside M31: {t:?}"),
            Some(pt) => {
                assert!(!in_base);
                assert_eq!(pt.x().square().add(pt.y().square()), Quintic::ONE);
                assert_eq!(quintic::QuinticCirclePoint::new(pt.x(), pt.y()), Some(pt));
                // The doubling map is the x-coordinate of the doubled point.
                let x2 = pt.x().square().sub(pt.y().square());
                assert_eq!(quintic::double_x_f(pt.x()), x2);
            }
        }
        assert_eq!(quintic::double_x_f(t), t.square().double().sub(Quintic::ONE));
        assert_eq!(quintic::frob_apply(quintic::frob_apply(t, &quintic::FROB1), &quintic::FROB1),
            quintic::frob_apply(t, &quintic::FROB2));
        assert_eq!(quintic::frob_apply(t, &quintic::FROB1), t.pow(MP));
    }
    // A parameter in the base field gives `None` (the doc says "over F \ M31"
    // and does not name the `None` case); the default point is (1, 0).
    for k in [0u64, 1, 2, MP - 1] {
        assert_eq!(quintic::circle_point_from_param_f(Quintic::from_m31(m(k))), None);
    }
    let unit = quintic::QuinticCirclePoint::default();
    assert_eq!((unit.x(), unit.y()), (Quintic::ONE, Quintic::ZERO));
    assert_eq!(quintic::QuinticCirclePoint::new(unit.x(), unit.y()), Some(unit));
    assert_eq!(quintic::QuinticCirclePoint::new(Quintic::ZERO, Quintic::ZERO), None);
    assert_eq!(quintic::QuinticCirclePoint::new(q5([MP - 1; 5]), q5([MP - 1; 5])), None);
    for w in elems.windows(4) {
        let x = [w[0], w[1], w[2], w[3]];
        let xx = Quintic::X;
        let want = x[0].add(x[1].mul(xx)).add(x[2].mul(xx.square())).add(x[3].mul(xx.square().mul(xx)));
        assert_eq!(quintic::pack_base4(&x), want);
        let y = [w[3], w[2], w[1], w[0]];
        assert_eq!(quintic::sum_products2([x[0], x[1]], [y[0], y[1]]), x[0].mul(y[0]).add(x[1].mul(y[1])));
        let s3 = x[0].mul(y[0]).add(x[1].mul(y[1])).add(x[2].mul(y[2]));
        assert_eq!(quintic::sum_products3([x[0], x[1], x[2]], [y[0], y[1], y[2]]), s3);
        assert_eq!(quintic::sum_products4(x, y), s3.add(x[3].mul(y[3])));
        let prep = [quintic::Prepared::new(x[0]), quintic::Prepared::new(x[1]), quintic::Prepared::new(x[2])];
        assert_eq!(quintic::sum_products3_prepared(&prep, &[y[0], y[1], y[2]]), s3);
    }
    // The same fixed-arity helpers on the other two quintic fields.
    macro_rules! other {
        ($module:path, $t:ty, $base:ident, $p:expr) => {{
            use $module as qm;
            let mut elems: Vec<$t> = vec![<$t>::maxv(); 5];
            elems.extend((0..2_000).map(|_| <$t>::rnd(&mut r)));
            for w in elems.windows(4) {
                let x = [w[0], w[1], w[2], w[3]];
                let xx = <$t>::X;
                let want =
                    x[0].add(x[1].mul(xx)).add(x[2].mul(xx.square())).add(x[3].mul(xx.square().mul(xx)));
                assert_eq!(qm::pack_base4(&x), want);
                let y = [w[3], w[2], w[1], w[0]];
                let s3 = x[0].mul(y[0]).add(x[1].mul(y[1])).add(x[2].mul(y[2]));
                assert_eq!(qm::sum_products2([x[0], x[1]], [y[0], y[1]]), x[0].mul(y[0]).add(x[1].mul(y[1])));
                assert_eq!(qm::sum_products3([x[0], x[1], x[2]], [y[0], y[1], y[2]]), s3);
                assert_eq!(qm::sum_products4(x, y), s3.add(x[3].mul(y[3])));
                let prep = [qm::Prepared::new(x[0]), qm::Prepared::new(x[1]), qm::Prepared::new(x[2])];
                assert_eq!(qm::sum_products3_prepared(&prep, &[y[0], y[1], y[2]]), s3);
                assert_eq!(w[0].frobenius(), w[0].pow($p));
                assert_eq!(w[0].frobenius2(), w[0].frobenius().frobenius());
                assert_eq!(qm::frob_apply(w[0], &qm::FROB1), w[0].frobenius());
                assert_eq!(qm::frob_apply(w[0], &qm::FROB2), w[0].frobenius2());
                assert_eq!(w[0].double(), w[0].add(w[0]));
                assert_eq!(w[0].sub(w[1]).add(w[1]), w[0]);
                assert_eq!(w[0].add(w[0].neg()), <$t>::ZERO);
            }
        }};
    }
    other!(solmath_fields::baby_bear::quintic, BabyBearExt5, bb, BP);
    other!(solmath_fields::koala_bear::quintic, KoalaBearExt5, kb, KP);
}

// ---------------------------------------------------------------------------
// Sound: Poseidon2 against Plonky3 0.8.0 on states the existing tests omit
// (all zero, all P - 1, zero-sum blocks), sponge with every input at P - 1,
// compression against `TruncatedPermutation`, and Merkle edge cases.
// ---------------------------------------------------------------------------

fn hard_states<const W: usize>(p: u64, r: &mut Rng) -> Vec<[u64; W]> {
    let mut v = vec![[0u64; W], [p - 1; W], [1u64; W], [p / 2; W], [p / 2 + 1; W]];
    // Every 4-lane block sums to zero modulo p; every column sums to zero.
    v.push(core::array::from_fn(|i| if i % 2 == 0 { 1 } else { p - 1 }));
    v.push(core::array::from_fn(|i| if i % 4 < 2 { p - 1 } else { 1 }));
    v.push(core::array::from_fn(|i| if (i / 4) % 2 == 0 { 5 } else { p - 5 }));
    v.push(core::array::from_fn(|i| if i == 0 { 1 } else if i == W - 1 { p - 1 } else { 0 }));
    v.push(core::array::from_fn(|i| if i == 0 { 0 } else { p - 1 }));
    v.push(core::array::from_fn(|i| if i == 0 { p - 1 } else { 0 }));
    for _ in 0..3_000 {
        v.push(core::array::from_fn(|_| r.lim(p)));
    }
    v
}

#[test]
fn sound_permutations_match_plonky3_on_zero_max_and_zero_sum_states() {
    let mut r = Rng(0x9e2);
    let p3 = default_mersenne31_poseidon2_24();
    for s in hard_states::<24>(MP, &mut r) {
        let mut got = s.map(m);
        poseidon2::permute(&mut got);
        let want = p3.permute(s.map(|v| Mersenne31::from_u32(v as u32)));
        assert_eq!(got.map(|v| v.get()), want.map(|v| v.as_canonical_u32()), "m31 {s:?}");
    }
    macro_rules! p32 {
        ($w:literal, $p:expr, $f:ident, $perm:path, $p3:expr, $p3ty:ty) => {{
            let p3 = $p3;
            for s in hard_states::<$w>($p, &mut r) {
                let mut got = s.map($f);
                $perm(&mut got);
                let want = p3.permute(s.map(|v| <$p3ty>::from_u32(v as u32)));
                assert_eq!(got.map(|v| v.get()), want.map(|v| v.as_canonical_u32()), "{s:?}");
            }
        }};
    }
    p32!(16, BP, bb, baby_bear::poseidon2::permute_16, default_babybear_poseidon2_16(), P3BabyBear);
    p32!(24, BP, bb, baby_bear::poseidon2::permute_24, default_babybear_poseidon2_24(), P3BabyBear);
    p32!(16, KP, kb, koala_bear::poseidon2::permute_16, default_koalabear_poseidon2_16(), P3KoalaBear);
    p32!(24, KP, kb, koala_bear::poseidon2::permute_24, default_koalabear_poseidon2_24(), P3KoalaBear);
    macro_rules! p64 {
        ($w:literal, $perm:path, $p3:expr) => {{
            let p3 = $p3;
            for s in hard_states::<$w>(GP, &mut r) {
                let mut got = s.map(gl);
                $perm(&mut got);
                let want = p3.permute(s.map(P3Goldilocks::new));
                assert_eq!(got.map(|v| v.get()), want.map(|v| v.as_canonical_u64()), "{s:?}");
            }
        }};
    }
    p64!(8, goldilocks::poseidon2::permute_8, default_goldilocks_poseidon2_8());
    p64!(12, goldilocks::poseidon2::permute_12, default_goldilocks_poseidon2_12());
    p64!(16, goldilocks::poseidon2::permute_16, default_goldilocks_poseidon2_16());
    // The re-exported names are the same functions as the module ones.
    let mut a = [bb(3); 16];
    let mut b = a;
    baby_bear::poseidon2::permute_16(&mut a);
    baby_bear::poseidon2::w16::permute(&mut b);
    assert_eq!(a, b);
}

/// Sponge model written from the doc comment of `hash`: domain in lane RATE,
/// length in lane RATE + 1, blocks added into lanes `0..RATE`, one permutation
/// per block (one for the empty input), digest from the first lanes.
fn model<const W: usize>(
    p: u64,
    rate: usize,
    domain: u64,
    input: &[u64],
    perm: &dyn Fn([u64; W]) -> [u64; W],
) -> ([u64; W], [u64; W]) {
    let mut st = [0u64; W];
    st[rate] = domain;
    st[rate + 1] = input.len() as u64 % p;
    let mut before = st;
    if input.is_empty() {
        return (before, perm(st));
    }
    for block in input.chunks(rate) {
        for (lane, v) in block.iter().enumerate() {
            st[lane] = addm(st[lane], *v, p);
        }
        before = st;
        st = perm(st);
    }
    (before, st)
}

#[test]
fn sound_sponge_compress_and_merkle_against_plonky3_for_all_eight_layouts() {
    let mut r = Rng(0x5b0);
    macro_rules! layout {
        (
            $module:path, $w:literal, $p:expr, $f:ident, $perm:expr,
            compress = $compress:expr, node_domain = $node_domain:expr, p3compress = $p3c:expr
        ) => {{
            use $module as lay;
            let p: u64 = $p;
            let perm = $perm;
            // Sponge: every length from 0 to 3 RATE + 2, inputs all at P - 1,
            // random, and sparse, for several domains including P - 1.
            for len in 0..=(3 * lay::RATE + 2) {
                for dom in [0u64, 1, 2, p - 1] {
                    for pat in 0..3 {
                        let inp: Vec<u64> = (0..len)
                            .map(|i| match pat {
                                0 => p - 1,
                                1 => r.lim(p),
                                _ => if i % lay::RATE == lay::RATE - 1 { p - 1 } else { 0 },
                            })
                            .collect();
                        let (before, after) = model::<$w>(p, lay::RATE, dom, &inp, &perm);
                        let ours: Vec<_> = inp.iter().map(|&v| $f(v)).collect();
                        let got = lay::hash($f(dom), &ours);
                        assert_eq!(got.map(|v| v.get() as u64)[..], after[..lay::DIGEST], "hash len={len}");
                        assert_eq!(lay::merkle::leaf($f(dom), &ours), got);
                        // The digest is a prefix of one permutation output, so it
                        // is the permutation of the state just before the last call.
                        let mut st = before.map($f);
                        lay::permute(&mut st);
                        assert_eq!(st[..lay::DIGEST], got[..]);
                    }
                }
            }
            // Inputs that differ only by trailing zeros, or only in the domain,
            // reach different states and different digests.
            let base: Vec<_> = (0..lay::RATE - 1).map(|i| $f(i as u64 + 1)).collect();
            let mut padded = base.clone();
            padded.push($f(0));
            assert_ne!(lay::hash($f(1), &base), lay::hash($f(1), &padded));
            assert_ne!(lay::hash($f(1), &base), lay::hash($f(2), &base));
            assert_ne!(lay::hash($f(0), &[]), lay::hash($f(0), &[$f(0)]));
            let mut two_blocks = padded.clone();
            two_blocks.extend((0..lay::RATE).map(|_| $f(0)));
            assert_ne!(lay::hash($f(1), &padded), lay::hash($f(1), &two_blocks));
            // Compression: digests at P - 1, random, zero; against the model
            // state and against Plonky3's TruncatedPermutation at domain zero.
            for pat in 0..40 {
                let pickv = |r: &mut Rng| match pat {
                    0 => p - 1,
                    1 => 0,
                    _ => r.lim(p),
                };
                let l: [u64; lay::DIGEST] = core::array::from_fn(|_| pickv(&mut r));
                let rt: [u64; lay::DIGEST] = core::array::from_fn(|_| pickv(&mut r));
                let (lf, rf) = (l.map($f), rt.map($f));
                let mut st = [0u64; $w];
                st[..lay::DIGEST].copy_from_slice(&l);
                st[lay::DIGEST..2 * lay::DIGEST].copy_from_slice(&rt);
                if let Some(d) = $node_domain {
                    st[$w - 1] = d;
                }
                let want = perm(st);
                let got = $compress(&lf, &rf);
                assert_eq!(got.map(|v| v.get() as u64)[..], want[..lay::DIGEST], "node");
                assert_eq!(lay::merkle::node(&lf, &rf), got);
                let p3want: [u64; lay::DIGEST] = $p3c(l, rt);
                let zero_dom: [u64; lay::DIGEST] = {
                    let mut st = [0u64; $w];
                    st[..lay::DIGEST].copy_from_slice(&l);
                    st[lay::DIGEST..2 * lay::DIGEST].copy_from_slice(&rt);
                    core::array::from_fn(|i| perm(st)[i])
                };
                assert_eq!(p3want, zero_dom, "TruncatedPermutation is the zero-domain compression");
            }
            // Merkle: depth 0, an 8-leaf tree, out-of-range indices, wrong
            // lengths, and the depths at which the index check changes (63, 64, 65).
            let leaves: Vec<lay::Digest> =
                (0..8u64).map(|i| lay::merkle::leaf($f(1), &[$f(i), $f(p - 1 - i)])).collect();
            let l1: Vec<lay::Digest> = leaves.chunks(2).map(|c| lay::merkle::node(&c[0], &c[1])).collect();
            let l2: Vec<lay::Digest> = l1.chunks(2).map(|c| lay::merkle::node(&c[0], &c[1])).collect();
            let root = lay::merkle::node(&l2[0], &l2[1]);
            assert!(lay::merkle::verify_path(&leaves[0], &leaves[0], 0, &[], 0));
            assert!(!lay::merkle::verify_path(&leaves[0], &leaves[0], 1, &[], 0));
            assert!(!lay::merkle::verify_path(&leaves[0], &leaves[0], u64::MAX, &[], 0));
            assert!(!lay::merkle::verify_path(&leaves[1], &leaves[0], 0, &[], 0));
            assert_eq!(lay::merkle::root_from_path(&leaves[3], 99, &[]), leaves[3]);
            for i in 0..8usize {
                let path = [leaves[i ^ 1], l1[(i >> 1) ^ 1], l2[(i >> 2) ^ 1]];
                assert!(lay::merkle::verify_path(&root, &leaves[i], i as u64, &path, 3));
                assert_eq!(lay::merkle::root_from_path(&leaves[i], i as u64, &path), root);
                for wrong in (0..8u64).filter(|&j| j != i as u64) {
                    assert!(!lay::merkle::verify_path(&root, &leaves[i], wrong, &path, 3));
                }
                for high in [8u64, 16, 1 << 40, 1 << 63] {
                    assert!(!lay::merkle::verify_path(&root, &leaves[i], i as u64 | high, &path, 3));
                }
                assert!(!lay::merkle::verify_path(&root, &leaves[i], i as u64, &path, 2));
                assert!(!lay::merkle::verify_path(&root, &leaves[i], i as u64, &path, 4));
                assert!(!lay::merkle::verify_path(&root, &leaves[i], i as u64, &path[..2], 3));
                assert!(!lay::merkle::verify_path(&root, &leaves[i], i as u64, &path[..2], 2));
                // An internal node offered as a leaf one level up is accepted only
                // at the shorter depth: the depth is what tells the two apart.
                assert!(lay::merkle::verify_path(&root, &l1[i >> 1], (i >> 1) as u64, &path[1..], 2));
                assert!(!lay::merkle::verify_path(&root, &l1[i >> 1], (i >> 1) as u64, &path[1..], 3));
                let mut bad = path;
                bad[1][0] = bad[1][0].add($f(1));
                assert!(!lay::merkle::verify_path(&root, &leaves[i], i as u64, &bad, 3));
            }
            for depth in [63usize, 64, 65, 70] {
                let path = vec![leaves[5]; depth];
                for index in [0u64, 1, 1 << 62, (1 << 63) - 1, 1 << 63, u64::MAX] {
                    let top = lay::merkle::root_from_path(&leaves[2], index, &path);
                    let in_range = depth >= 64 || index >> depth == 0;
                    assert_eq!(
                        lay::merkle::verify_path(&top, &leaves[2], index, &path, depth),
                        in_range,
                        "depth {depth} index {index:x}"
                    );
                    assert!(!lay::merkle::verify_path(&top, &leaves[2], index, &path, depth + 1));
                    assert!(!lay::merkle::verify_path(&top, &leaves[2], index, &path[1..], depth));
                }
            }
        }};
    }

    let p3m = default_mersenne31_poseidon2_24();
    let tm = TruncatedPermutation::<_, 2, 10, 24>::new(default_mersenne31_poseidon2_24());
    layout!(
        solmath_fields::poseidon2, 24, MP, m,
        |s: [u64; 24]| p3m.permute(s.map(|v| Mersenne31::from_u32(v as u32))).map(|v| v.as_canonical_u32() as u64),
        compress = |l: &poseidon2::Digest, rt: &poseidon2::Digest| poseidon2::compress(poseidon2::merkle::NODE_DOMAIN, l, rt),
        node_domain = Some(2u64),
        p3compress = |l: [u64; 10], rt: [u64; 10]| tm
            .compress([l.map(|v| Mersenne31::from_u32(v as u32)), rt.map(|v| Mersenne31::from_u32(v as u32))])
            .map(|v| v.as_canonical_u32() as u64)
    );
    macro_rules! layout32 {
        ($module:path, $w:literal, $d:literal, $p:expr, $f:ident, $p3:expr, $p3ty:ty, $nd:expr, $compress:expr) => {{
            let p3 = $p3;
            let t = TruncatedPermutation::<_, 2, $d, $w>::new($p3);
            layout!(
                $module, $w, $p, $f,
                |s: [u64; $w]| p3.permute(s.map(|v| <$p3ty>::from_u32(v as u32))).map(|v| v.as_canonical_u32() as u64),
                compress = $compress,
                node_domain = $nd,
                p3compress = |l: [u64; $d], rt: [u64; $d]| t
                    .compress([l.map(|v| <$p3ty>::from_u32(v as u32)), rt.map(|v| <$p3ty>::from_u32(v as u32))])
                    .map(|v| v.as_canonical_u32() as u64)
            );
        }};
    }
    layout32!(
        solmath_fields::baby_bear::poseidon2::w16, 16, 8, BP, bb, default_babybear_poseidon2_16(), P3BabyBear,
        None::<u64>,
        |l: &[BabyBear; 8], rt: &[BabyBear; 8]| baby_bear::poseidon2::w16::compress(l, rt)
    );
    layout32!(
        solmath_fields::baby_bear::poseidon2::w24, 24, 8, BP, bb, default_babybear_poseidon2_24(), P3BabyBear,
        Some(2u64),
        |l: &[BabyBear; 8], rt: &[BabyBear; 8]| baby_bear::poseidon2::w24::compress(bb(2), l, rt)
    );
    layout32!(
        solmath_fields::koala_bear::poseidon2::w16, 16, 8, KP, kb, default_koalabear_poseidon2_16(), P3KoalaBear,
        None::<u64>,
        |l: &[KoalaBear; 8], rt: &[KoalaBear; 8]| koala_bear::poseidon2::w16::compress(l, rt)
    );
    layout32!(
        solmath_fields::koala_bear::poseidon2::w24, 24, 8, KP, kb, default_koalabear_poseidon2_24(), P3KoalaBear,
        Some(2u64),
        |l: &[KoalaBear; 8], rt: &[KoalaBear; 8]| koala_bear::poseidon2::w24::compress(kb(2), l, rt)
    );
    macro_rules! layout64 {
        ($module:path, $w:literal, $p3:expr, $nd:expr, $compress:expr) => {{
            let p3 = $p3;
            let t = TruncatedPermutation::<_, 2, 4, $w>::new($p3);
            layout!(
                $module, $w, GP, gl,
                |s: [u64; $w]| p3.permute(s.map(P3Goldilocks::new)).map(|v| v.as_canonical_u64()),
                compress = $compress,
                node_domain = $nd,
                p3compress = |l: [u64; 4], rt: [u64; 4]| t
                    .compress([l.map(P3Goldilocks::new), rt.map(P3Goldilocks::new)])
                    .map(|v| v.as_canonical_u64())
            );
        }};
    }
    layout64!(
        solmath_fields::goldilocks::poseidon2::w8, 8, default_goldilocks_poseidon2_8(), None::<u64>,
        |l: &[Goldilocks; 4], rt: &[Goldilocks; 4]| goldilocks::poseidon2::w8::compress(l, rt)
    );
    layout64!(
        solmath_fields::goldilocks::poseidon2::w12, 12, default_goldilocks_poseidon2_12(), Some(2u64),
        |l: &[Goldilocks; 4], rt: &[Goldilocks; 4]| goldilocks::poseidon2::w12::compress(gl(2), l, rt)
    );
    layout64!(
        solmath_fields::goldilocks::poseidon2::w16, 16, default_goldilocks_poseidon2_16(), Some(2u64),
        |l: &[Goldilocks; 4], rt: &[Goldilocks; 4]| goldilocks::poseidon2::w16::compress(gl(2), l, rt)
    );
}

/// The statements the docs make about which public calls collide by
/// construction, each checked in both directions (the stated overlap exists;
/// the stated separation holds on every single-block state).
#[test]
fn sound_documented_overlaps_are_exact() {
    let mut r = Rng(0x0e1);
    // Width 24 over BabyBear and KoalaBear, widths 12 and 16 over Goldilocks:
    // the only single-block overlap with a zero-domain compression is the
    // empty input at domain zero.
    macro_rules! only_zero_overlap {
        ($module:path, $f:ident, $p:expr) => {{
            use $module as lay;
            let z = [$f(0); lay::DIGEST];
            assert_eq!(lay::hash($f(0), &[]), lay::compress($f(0), &z, &z));
            assert_ne!(lay::hash($f(1), &[]), lay::compress($f(0), &z, &z));
            assert_ne!(lay::hash($f(0), &[]), lay::compress($f(1), &z, &z));
            assert_ne!(lay::hash($f(0), &[]), lay::merkle::node(&z, &z));
            // For every single-block input the state before the permutation has
            // a zero last lane, and lane RATE + 1 holds a non-zero length: a
            // compression state has lane RATE + 1 (inside its zero run or its
            // right digest) fixed by the caller, so equality needs these exact
            // digests; with the node domain in the last lane it cannot hold.
            for len in 0..=lay::RATE {
                let x: Vec<_> = (0..len).map(|_| $f(r.lim($p))).collect();
                let d = $f(r.lim($p));
                let mut st = [$f(0); lay::WIDTH];
                st[..len].copy_from_slice(&x);
                st[lay::RATE] = d;
                st[lay::RATE + 1] = $f(len as u64);
                assert_eq!(st[lay::WIDTH - 1], $f(0), "last lane of a single-block state");
                let mut after = st;
                lay::permute(&mut after);
                assert_eq!(lay::hash(d, &x)[..], after[..lay::DIGEST]);
                // Read the state back as (left, right, tail). A node has the
                // domain 2 in the last lane; this state has zero there.
                let left: lay::Digest = core::array::from_fn(|i| st[i]);
                let right: lay::Digest = core::array::from_fn(|i| st[lay::DIGEST + i]);
                assert_ne!(lay::merkle::node(&left, &right), lay::hash(d, &x));
                let tail_zero = st[2 * lay::DIGEST..].iter().all(|&v| v == $f(0));
                assert_eq!(
                    lay::compress($f(0), &left, &right) == lay::hash(d, &x),
                    tail_zero,
                    "zero-domain compression equals the hash exactly when the tail is zero"
                );
            }
        }};
    }
    only_zero_overlap!(solmath_fields::baby_bear::poseidon2::w24, bb, BP);
    only_zero_overlap!(solmath_fields::koala_bear::poseidon2::w24, kb, KP);
    only_zero_overlap!(solmath_fields::goldilocks::poseidon2::w12, gl, GP);
    only_zero_overlap!(solmath_fields::goldilocks::poseidon2::w16, gl, GP);
    only_zero_overlap!(solmath_fields::poseidon2, m, MP);
}

// ---------------------------------------------------------------------------
// Sound: the 256-bit samplers against values computed with arbitrary-precision
// integers (Python), on the blocks where the end-around carry and the digit
// carries are exercised.
// ---------------------------------------------------------------------------

#[test]
fn sound_samplers_match_big_integer_reference_on_carry_edges() {
    for (block, ordinary, gamma) in m31_sampler_vectors() {
        assert_eq!(quintic::ordinary_sample_f(&block).to_limbs(), ordinary);
        assert_eq!(quintic::gamma_sample_f(&block).to_limbs(), gamma);
        assert_ne!(quintic::gamma_sample_f(&block), Quintic::ZERO);
        let g = decic::gamma_sample_g(&block, &block);
        assert_eq!((g.lo().to_limbs(), g.hi().to_limbs()), (gamma, ordinary));
        let o = decic::ordinary_sample_g(&block, &[0xff; 32]);
        assert_eq!(o.lo().to_limbs(), ordinary);
    }
    for (block, ordinary, gamma) in bb_sampler_vectors() {
        assert_eq!(baby_bear::quintic::ordinary_sample_f(&block).to_limbs(), ordinary);
        assert_eq!(baby_bear::quintic::gamma_sample_f(&block).to_limbs(), gamma);
        let g = baby_bear::decic::gamma_sample_g(&block, &block);
        assert_eq!((g.lo().to_limbs(), g.hi().to_limbs()), (gamma, ordinary));
        let o = baby_bear::decic::ordinary_sample_g(&[0; 32], &block);
        assert_eq!(o.hi().to_limbs(), ordinary);
    }
    for (block, ordinary, gamma) in kb_sampler_vectors() {
        assert_eq!(koala_bear::quintic::ordinary_sample_f(&block).to_limbs(), ordinary);
        assert_eq!(koala_bear::quintic::gamma_sample_f(&block).to_limbs(), gamma);
        let g = koala_bear::decic::gamma_sample_g(&block, &block);
        assert_eq!((g.lo().to_limbs(), g.hi().to_limbs()), (gamma, ordinary));
        let o = koala_bear::decic::ordinary_sample_g(&[0; 32], &block);
        assert_eq!(o.hi().to_limbs(), ordinary);
    }
}

// Generated with Python integers: (block, rank mod P^5, (rank mod (P^5 - 1)) + 1),
// both results as five base-P digits, least significant first.
fn m31_sampler_vectors() -> Vec<([u8; 32], [u32; 5], [u32; 5])> {
    vec![
        (hx("0000000000000000000000000000000000000000000000000000000000000000"), [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]),
        (hx("0100000000000000000000000000000000000000000000000000000000000000"), [1, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("fdffff7f02000080fdffff3f010000b0ffffff07000000000000000000000000"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("feffff7f02000080fdffff3f010000b0ffffff07000000000000000000000000"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("ffffff7f02000080fdffff3f010000b0ffffff07000000000000000000000000"), [0, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("0000008002000080fdffff3f010000b0ffffff07000000000000000000000000"), [1, 0, 0, 0, 0], [3, 0, 0, 0, 0]),
        (hx("fbffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483644, 2147483646, 2147483646, 2147483646, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("fcffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("fdffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"), [255, 2048, 7168, 14336, 17920], [14592, 9216, 9216, 14592, 17920]),
        (hx("feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"), [254, 2048, 7168, 14336, 17920], [14591, 9216, 9216, 14592, 17920]),
        (hx("ffb9ffff7f480000c0b8ffffdf1b0000a0fbffffffffffffffffffffffffffff"), [2147469310, 2147476478, 2147481598, 2147483390, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("00baffff7f480000c0b8ffffdf1b0000a0fbffffffffffffffffffffffffffff"), [2147469311, 2147476478, 2147481598, 2147483390, 2147483646], [1, 0, 0, 0, 0]),
        (hx("01baffff7f480000c0b8ffffdf1b0000a0fbffffffffffffffffffffffffffff"), [2147469312, 2147476478, 2147481598, 2147483390, 2147483646], [2, 0, 0, 0, 0]),
        (hx("00ddffffff4f000000baffffff1b0000a0fbffffffffffffffffffffffffffff"), [0, 0, 0, 0, 0], [14337, 7168, 2048, 256, 0]),
        (hx("ffdcffffff4f000000baffffff1b0000a0fbffffffffffffffffffffffffffff"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [14336, 7168, 2048, 256, 0]),
        (hx("00baffff7f480000c0b8ffffdf1b0000a0fbffffffffffffffffffffffffffff"), [2147469311, 2147476478, 2147481598, 2147483390, 2147483646], [1, 0, 0, 0, 0]),
        (hx("ffb9ffff7f480000c0b8ffffdf1b0000a0fbffffffffffffffffffffffffffff"), [2147469310, 2147476478, 2147481598, 2147483390, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("01baffff7f480000c0b8ffffdf1b0000a0fbffffffffffffffffffffffffffff"), [2147469312, 2147476478, 2147481598, 2147483390, 2147483646], [2, 0, 0, 0, 0]),
        (hx("fdffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("fcffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("ffffff7f04000000fbffff7f02000060ffffff0f000000000000000000000000"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [2, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("fcffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("fdffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("fbffffff04000000fbffff7f02000060ffffff0f000000000000000000000000"), [2147483644, 2147483646, 2147483646, 2147483646, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("fdffffff02000080fdffff3f010000b0ffffff07000000000000000000000000"), [2147483646, 0, 0, 0, 0], [1, 1, 0, 0, 0]),
        (hx("feffffff02000080fdffff3f010000b0ffffff07000000000000000000000000"), [0, 1, 0, 0, 0], [2, 1, 0, 0, 0]),
        (hx("ffffff7f010000c0fdffff3f010000b0ffffff07000000000000000000000000"), [2147483646, 2147483646, 0, 0, 0], [1, 0, 1, 0, 0]),
        (hx("ffffff7f02000080fdffff3f010000b0ffffff07000000000000000000000000"), [0, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("00000000fdffffbf03000080fdffffef000000d0ffffff030000000000000000"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [0, 1, 0, 0, 0]),
        (hx("fffffffffcffffbf03000080fdffffef000000d0ffffff030000000000000000"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [2147483646, 0, 0, 0, 0]),
        (hx("02000080fcffffbf03000080fdffffef000000d0ffffff030000000000000000"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("02000080fcffffbf03000080fdffffef000000d0ffffff030000000000000000"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("03000080fcffffbf03000080fdffffef000000d0ffffff030000000000000000"), [1, 2147483646, 2147483646, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("01000080fcffffbf03000080fdffffef000000d0ffffff030000000000000000"), [2147483646, 2147483645, 2147483646, 2147483646, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("00000000fbffff3f06000040fcffff3f010000c8ffffff030000000000000000"), [2147483646, 0, 0, 0, 0], [2147483646, 1, 0, 0, 0]),
        (hx("01000000fbffff3f06000040fcffff3f010000c8ffffff030000000000000000"), [0, 1, 0, 0, 0], [0, 2, 0, 0, 0]),
        (hx("02000080f9ffff7f06000040fcffff3f010000c8ffffff030000000000000000"), [2147483646, 2147483646, 0, 0, 0], [2147483646, 0, 1, 0, 0]),
        (hx("02000080faffff3f06000040fcffff3f010000c8ffffff030000000000000000"), [0, 0, 0, 0, 0], [0, 1, 0, 0, 0]),
        (hx("ffffff7fffffff3f010000c0feffff9f000000d8ffffff030000000000000000"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [1, 1, 0, 0, 0]),
        (hx("feffff7fffffff3f010000c0feffff9f000000d8ffffff030000000000000000"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [0, 1, 0, 0, 0]),
        (hx("01000000ffffff3f010000c0feffff9f000000d8ffffff030000000000000000"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("00000000ffffff3f010000c0feffff9f000000d8ffffff030000000000000000"), [2147483646, 2147483645, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("01000000ffffff3f010000c0feffff9f000000d8ffffff030000000000000000"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("fffffffffeffff3f010000c0feffff9f000000d8ffffff030000000000000000"), [2147483645, 2147483645, 2147483646, 2147483646, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("ffffff7ffdffffbf03000080fdffffef000000d0ffffff030000000000000000"), [2147483646, 0, 0, 0, 0], [0, 2, 0, 0, 0]),
        (hx("00000080fdffffbf03000080fdffffef000000d0ffffff030000000000000000"), [0, 1, 0, 0, 0], [1, 2, 0, 0, 0]),
        (hx("01000000fcffffff03000080fdffffef000000d0ffffff030000000000000000"), [2147483646, 2147483646, 0, 0, 0], [0, 1, 1, 0, 0]),
        (hx("01000000fdffffbf03000080fdffffef000000d0ffffff030000000000000000"), [0, 0, 0, 0, 0], [1, 1, 0, 0, 0]),
        (hx("feffff7f030000c0faffff5f040000d0fdffffa7000000e4ffffff0100000000"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [0, 0, 1, 0, 0]),
        (hx("fdffff7f030000c0faffff5f040000d0fdffffa7000000e4ffffff0100000000"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [2147483646, 2147483646, 0, 0, 0]),
        (hx("00000000030000c0faffff5f040000d0fdffffa7000000e4ffffff0100000000"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [1, 2147483646, 0, 0, 0]),
        (hx("feffff7f04000080faffff5f040000d0fdffffa7000000e4ffffff0100000000"), [0, 0, 2147483646, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("ffffff7f04000080faffff5f040000d0fdffffa7000000e4ffffff0100000000"), [1, 0, 2147483646, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("fdffff7f04000080faffff5f040000d0fdffffa7000000e4ffffff0100000000"), [2147483646, 2147483646, 2147483645, 2147483646, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("feffff7f01000040fdffff1f03000020feffff9f000000e4ffffff0100000000"), [2147483646, 0, 0, 0, 0], [2147483646, 0, 1, 0, 0]),
        (hx("ffffff7f01000040fdffff1f03000020feffff9f000000e4ffffff0100000000"), [0, 1, 0, 0, 0], [0, 1, 1, 0, 0]),
        (hx("0000000000000080fdffff1f03000020feffff9f000000e4ffffff0100000000"), [2147483646, 2147483646, 0, 0, 0], [2147483646, 2147483646, 1, 0, 0]),
        (hx("0000000001000040fdffff1f03000020feffff9f000000e4ffffff0100000000"), [0, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
        (hx("00000000fcffffff06000000f9ffff5f04000040feffff6f000000f0ffffff00"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [0, 0, 0, 1, 0]),
        (hx("fffffffffbffffff06000000f9ffff5f04000040feffff6f000000f0ffffff00"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [2147483646, 2147483646, 2147483646, 0, 0]),
        (hx("02000080fbffffff06000000f9ffff5f04000040feffff6f000000f0ffffff00"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [1, 2147483646, 2147483646, 0, 0]),
        (hx("02000080faffffbf070000e0f8ffff5f04000040feffff6f000000f0ffffff00"), [0, 0, 0, 2147483646, 2147483646], [1, 0, 0, 0, 0]),
        (hx("03000080faffffbf070000e0f8ffff5f04000040feffff6f000000f0ffffff00"), [1, 0, 0, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("01000080faffffbf070000e0f8ffff5f04000040feffff6f000000f0ffffff00"), [2147483646, 2147483646, 2147483646, 2147483645, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("00000000faffff7f090000c0f7ffffaf04000038feffff6f000000f0ffffff00"), [2147483646, 0, 0, 0, 0], [2147483646, 0, 0, 1, 0]),
        (hx("01000000faffff7f090000c0f7ffffaf04000038feffff6f000000f0ffffff00"), [0, 1, 0, 0, 0], [0, 1, 0, 1, 0]),
        (hx("02000080f8ffffbf090000c0f7ffffaf04000038feffff6f000000f0ffffff00"), [2147483646, 2147483646, 0, 0, 0], [2147483646, 2147483646, 0, 1, 0]),
        (hx("02000080f9ffff7f090000c0f7ffffaf04000038feffff6f000000f0ffffff00"), [0, 0, 0, 0, 0], [0, 0, 0, 1, 0]),
        (hx("ffffff7ffeffff7f04000040faffff0f04000048feffff6f000000f0ffffff00"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [1, 0, 0, 1, 0]),
        (hx("feffff7ffeffff7f04000040faffff0f04000048feffff6f000000f0ffffff00"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [0, 0, 0, 1, 0]),
        (hx("01000000feffff7f04000040faffff0f04000048feffff6f000000f0ffffff00"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [2, 2147483646, 2147483646, 0, 0]),
        (hx("00000000fdffff3f05000020faffff0f04000048feffff6f000000f0ffffff00"), [2147483646, 2147483646, 2147483646, 2147483645, 2147483646], [1, 0, 0, 0, 0]),
        (hx("01000000fdffff3f05000020faffff0f04000048feffff6f000000f0ffffff00"), [0, 0, 0, 2147483646, 2147483646], [2, 0, 0, 0, 0]),
        (hx("fffffffffcffff3f05000020faffff0f04000048feffff6f000000f0ffffff00"), [2147483645, 2147483646, 2147483646, 2147483645, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("ffffff7ffcffffff06000000f9ffff5f04000040feffff6f000000f0ffffff00"), [2147483646, 0, 0, 0, 0], [0, 1, 0, 1, 0]),
        (hx("00000080fcffffff06000000f9ffff5f04000040feffff6f000000f0ffffff00"), [0, 1, 0, 0, 0], [1, 1, 0, 1, 0]),
        (hx("01000000fbffff3f07000000f9ffff5f04000040feffff6f000000f0ffffff00"), [2147483646, 2147483646, 0, 0, 0], [0, 0, 1, 1, 0]),
        (hx("01000000fcffffff06000000f9ffff5f04000040feffff6f000000f0ffffff00"), [0, 0, 0, 0, 0], [1, 0, 0, 1, 0]),
        (hx("7eeeff7f02280080fddcff3f010e00b0cffdff07000000000000000000000080"), [2147483646, 2147483646, 2147483646, 2147483646, 2147483646], [7169, 3584, 1024, 128, 0]),
        (hx("7deeff7f02280080fddcff3f010e00b0cffdff07000000000000000000000080"), [2147483645, 2147483646, 2147483646, 2147483646, 2147483646], [7168, 3584, 1024, 128, 0]),
        (hx("80eeffff01280080fddcff3f010e00b0cffdff07000000000000000000000080"), [0, 2147483646, 2147483646, 2147483646, 2147483646], [7170, 3583, 1024, 128, 0]),
        (hx("fedcff7f422400805ddcff3ff10d00b0cffdff07000000000000000000000080"), [2147476478, 2147480062, 2147482622, 2147483518, 2147483646], [1, 0, 0, 0, 0]),
        (hx("ffdcff7f422400805ddcff3ff10d00b0cffdff07000000000000000000000080"), [2147476479, 2147480062, 2147482622, 2147483518, 2147483646], [2, 0, 0, 0, 0]),
        (hx("fddcff7f422400805ddcff3ff10d00b0cffdff07000000000000000000000080"), [2147476477, 2147480062, 2147482622, 2147483518, 2147483646], [2147483646, 2147483646, 2147483646, 2147483646, 2147483646]),
        (hx("7eeeff7f0028000000ddffffff0d0000d0fdffffffffffffffffffffffffff7f"), [2147483646, 0, 0, 0, 0], [7168, 3585, 1024, 128, 0]),
        (hx("7feeff7f0028000000ddffffff0d0000d0fdffffffffffffffffffffffffff7f"), [0, 1, 0, 0, 0], [7169, 3585, 1024, 128, 0]),
        (hx("80eefffffe27004000ddffffff0d0000d0fdffffffffffffffffffffffffff7f"), [2147483646, 2147483646, 0, 0, 0], [7168, 3584, 1025, 128, 0]),
        (hx("80eeffffff27000000ddffffff0d0000d0fdffffffffffffffffffffffffff7f"), [0, 0, 0, 0, 0], [7169, 3584, 1024, 128, 0]),
        (hx("f6e0d7d5dc5f8cd6ea39acc8f74c7cf6e10941cd960e6c89c91a2b3ff001dca7"), [333319228, 77355379, 1703342297, 752819572, 593513050], [136088756, 1365894926, 1401417271, 752819740, 593513050]),
        (hx("cd0e0b7c8a998eab531fb4c1fa24e901ad2ca1d044205e3bbdfb865a61947fd6"), [1084349251, 1589244608, 1552623360, 1221341663, 1471929799], [846572761, 1056984642, 475356770, 1221341878, 1471929799]),
        (hx("8a64769e0c40f71c240a1942a1ab077d094bb67a67ad8fec61fbaf3b4155e273"), [1670005073, 720471606, 360648045, 841341263, 1374934463], [1173899120, 790286255, 111784362, 841341379, 1374934463]),
        (hx("3d3a58c1097b4afcf1ecf599235957762b18863f535c342c16ebdc27718fb91f"), [661600403, 931866154, 748175930, 1436151312, 1155206858], [364744529, 943455033, 157285324, 1436151344, 1155206858]),
        (hx("626d4ad5bec2004e56941ce81f3db68854fd23ef13204f0e1369b7dd601ae2d6"), [1920695047, 317274905, 936262915, 2071233660, 1212924700], [361906741, 404744806, 685470761, 2071233875, 1212924700]),
        (hx("567ffd7426dac5bb268ddc33ea053d627efbf980fdb7e1ac9b317ed4fb5bbe27"), [2020914210, 1866917288, 621735725, 1691276771, 2033614850], [549190207, 689259093, 71102038, 1691276811, 2033614850]),
        (hx("d5f8f80d10412c01eab1609822fc378ca3eb18523057f9b6d5e5f334c8974617"), [882056596, 832248266, 2141150918, 914696102, 1667452885], [1724940148, 1705496188, 585843611, 914696126, 1667452885]),
        (hx("74b156be80a3137e85d3b7dae3e9b6b1361979f44618a8eac3cdedaafb4445ea"), [767500718, 428304535, 1722094456, 1599615103, 681300657], [1053513263, 1198285831, 155687072, 1599615338, 681300657]),
    ]
}
fn bb_sampler_vectors() -> Vec<([u8; 32], [u32; 5], [u32; 5])> {
    vec![
        (hx("0000000000000000000000000000000000000000000000000000000000000000"), [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]),
        (hx("0100000000000000000000000000000000000000000000000000000000000000"), [1, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("ffffff57020080320200ac070150cc3d8027cb05000000000000000000000000"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("00000058020080320200ac070150cc3d8027cb05000000000000000000000000"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("01000058020080320200ac070150cc3d8027cb05000000000000000000000000"), [0, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("02000058020080320200ac070150cc3d8027cb05000000000000000000000000"), [1, 0, 0, 0, 0], [3, 0, 0, 0, 0]),
        (hx("ffffffaf040000650400580f02a0987b004f960b000000000000000000000000"), [2013265918, 2013265920, 2013265920, 2013265920, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("000000b0040000650400580f02a0987b004f960b000000000000000000000000"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000b0040000650400580f02a0987b004f960b000000000000000000000000"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"), [632010851, 1757680738, 1258182720, 429180686, 1076787967], [638866179, 867169076, 1282962959, 429181115, 1076787967]),
        (hx("feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"), [632010850, 1757680738, 1258182720, 429180686, 1076787967], [638866178, 867169076, 1282962959, 429181115, 1076787967]),
        (hx("ffffff776b3644c5956d8698be6898d384bde6fcffffffffffffffffffffffff"), [2006410593, 890511661, 1988485682, 2013265491, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("000000786b3644c5956d8698be6898d384bde6fcffffffffffffffffffffffff"), [2006410594, 890511661, 1988485682, 2013265491, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000786b3644c5956d8698be6898d384bde6fcffffffffffffffffffffffff"), [2006410595, 890511661, 1988485682, 2013265491, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ed98ce0c2b454533bd835fc8ea6898d384bde6fcffffffffffffffffffffffff"), [0, 0, 0, 0, 0], [6855328, 1122754259, 24780238, 429, 0]),
        (hx("ec98ce0c2b454533bd835fc8ea6898d384bde6fcffffffffffffffffffffffff"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [6855327, 1122754259, 24780238, 429, 0]),
        (hx("000000786b3644c5956d8698be6898d384bde6fcffffffffffffffffffffffff"), [2006410594, 890511661, 1988485682, 2013265491, 2013265920], [1, 0, 0, 0, 0]),
        (hx("ffffff776b3644c5956d8698be6898d384bde6fcffffffffffffffffffffffff"), [2006410593, 890511661, 1988485682, 2013265491, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("010000786b3644c5956d8698be6898d384bde6fcffffffffffffffffffffffff"), [2006410595, 890511661, 1988485682, 2013265491, 2013265920], [2, 0, 0, 0, 0]),
        (hx("010000b0040000650400580f02a0987b004f960b000000000000000000000000"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("000000b0040000650400580f02a0987b004f960b000000000000000000000000"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("01000038040000650400580f02a0987b004f960b000000000000000000000000"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [2, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("000000b0040000650400580f02a0987b004f960b000000000000000000000000"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000b0040000650400580f02a0987b004f960b000000000000000000000000"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffffaf040000650400580f02a0987b004f960b000000000000000000000000"), [2013265918, 2013265920, 2013265920, 2013265920, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("010000d0020080320200ac070150cc3d8027cb05000000000000000000000000"), [2013265920, 0, 0, 0, 0], [1, 1, 0, 0, 0]),
        (hx("020000d0020080320200ac070150cc3d8027cb05000000000000000000000000"), [0, 1, 0, 0, 0], [2, 1, 0, 0, 0]),
        (hx("010000480300c06a0200ac070150cc3d8027cb05000000000000000000000000"), [2013265920, 2013265920, 0, 0, 0], [1, 0, 1, 0, 0]),
        (hx("01000058020080320200ac070150cc3d8027cb05000000000000000000000000"), [0, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("000000d00200c04b0300580f02f064b900edc222843ab7020000000000000000"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [0, 1, 0, 0, 0]),
        (hx("ffffffcf0200c04b0300580f02f064b900edc222843ab7020000000000000000"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [2013265920, 0, 0, 0, 0]),
        (hx("000000580200c04b0300580f02f064b900edc222843ab7020000000000000000"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("000000580200c04b0300580f02f064b900edc222843ab7020000000000000000"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000580200c04b0300580f02f064b900edc222843ab7020000000000000000"), [1, 2013265920, 2013265920, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffff570200c04b0300580f02f064b900edc222843ab7020000000000000000"), [2013265920, 2013265919, 2013265920, 2013265920, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("000000f0000040190100ac0701a0987b80c5f71c843ab7020000000000000000"), [2013265920, 0, 0, 0, 0], [2013265920, 1, 0, 0, 0]),
        (hx("010000f0000040190100ac0701a0987b80c5f71c843ab7020000000000000000"), [0, 1, 0, 0, 0], [0, 2, 0, 0, 0]),
        (hx("00000068010080510100ac0701a0987b80c5f71c843ab7020000000000000000"), [2013265920, 2013265920, 0, 0, 0], [2013265920, 0, 1, 0, 0]),
        (hx("00000078000040190100ac0701a0987b80c5f71c843ab7020000000000000000"), [0, 0, 0, 0, 0], [0, 1, 0, 0, 0]),
        (hx("010000280500407e05000417034031f780148e28843ab7020000000000000000"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [1, 1, 0, 0, 0]),
        (hx("000000280500407e05000417034031f780148e28843ab7020000000000000000"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [0, 1, 0, 0, 0]),
        (hx("010000b00400407e05000417034031f780148e28843ab7020000000000000000"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("000000b00400407e05000417034031f780148e28843ab7020000000000000000"), [2013265920, 2013265919, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000b00400407e05000417034031f780148e28843ab7020000000000000000"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffffaf0400407e05000417034031f780148e28843ab7020000000000000000"), [2013265919, 2013265919, 2013265920, 2013265920, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("010000480300c04b0300580f02f064b900edc222843ab7020000000000000000"), [2013265920, 0, 0, 0, 0], [0, 2, 0, 0, 0]),
        (hx("020000480300c04b0300580f02f064b900edc222843ab7020000000000000000"), [0, 1, 0, 0, 0], [1, 2, 0, 0, 0]),
        (hx("010000c0030000840300580f02f064b900edc222843ab7020000000000000000"), [2013265920, 2013265920, 0, 0, 0], [0, 1, 1, 0, 0]),
        (hx("010000d00200c04b0300580f02f064b900edc222843ab7020000000000000000"), [0, 0, 0, 0, 0], [1, 1, 0, 0, 0]),
        (hx("000000480300409d0400da9a033096b0813daa799c9902f36de3450100000000"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [0, 0, 1, 0, 0]),
        (hx("ffffff470300409d0400da9a033096b0813daa799c9902f36de3450100000000"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [2013265920, 2013265920, 0, 0, 0]),
        (hx("000000d00200409d0400da9a033096b0813daa799c9902f36de3450100000000"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [1, 2013265920, 0, 0, 0]),
        (hx("00000058020000650400da9a033096b0813daa799c9902f36de3450100000000"), [0, 0, 2013265920, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("01000058020000650400da9a033096b0813daa799c9902f36de3450100000000"), [1, 0, 2013265920, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffff57020000650400da9a033096b0813daa799c9902f36de3450100000000"), [2013265920, 2013265920, 2013265919, 2013265920, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("000000680100c06a02002e9302e0c9720116df739c9902f36de3450100000000"), [2013265920, 0, 0, 0, 0], [2013265920, 0, 1, 0, 0]),
        (hx("010000680100c06a02002e9302e0c9720116df739c9902f36de3450100000000"), [0, 1, 0, 0, 0], [0, 1, 1, 0, 0]),
        (hx("000000e0010000a302002e9302e0c9720116df739c9902f36de3450100000000"), [2013265920, 2013265920, 0, 0, 0], [2013265920, 2013265920, 1, 0, 0]),
        (hx("000000f00000c06a02002e9302e0c9720116df739c9902f36de3450100000000"), [0, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
        (hx("000000c003000027060090c405602c6103a4704471660a4c6f1b2f8b9bc29800"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [0, 0, 0, 1, 0]),
        (hx("ffffffbf03000027060090c405602c6103a4704471660a4c6f1b2f8b9bc29800"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [2013265920, 2013265920, 2013265920, 0, 0]),
        (hx("0000004803000027060090c405602c6103a4704471660a4c6f1b2f8b9bc29800"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [1, 2013265920, 2013265920, 0, 0]),
        (hx("000000580200407e050032aa05602c6103a4704471660a4c6f1b2f8b9bc29800"), [0, 0, 0, 2013265920, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000580200407e050032aa05602c6103a4704471660a4c6f1b2f8b9bc29800"), [1, 0, 0, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffff570200407e050032aa05602c6103a4704471660a4c6f1b2f8b9bc29800"), [2013265920, 2013265920, 2013265920, 2013265919, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("000000e0010080f40300e4bc04106023837ca53e71660a4c6f1b2f8b9bc29800"), [2013265920, 0, 0, 0, 0], [2013265920, 0, 0, 1, 0]),
        (hx("010000e0010080f40300e4bc04106023837ca53e71660a4c6f1b2f8b9bc29800"), [0, 1, 0, 0, 0], [0, 1, 0, 1, 0]),
        (hx("000000580200c02c0400e4bc04106023837ca53e71660a4c6f1b2f8b9bc29800"), [2013265920, 2013265920, 0, 0, 0], [2013265920, 2013265920, 0, 1, 0]),
        (hx("00000068010080f40300e4bc04106023837ca53e71660a4c6f1b2f8b9bc29800"), [0, 0, 0, 0, 0], [0, 0, 0, 1, 0]),
        (hx("010000180600805908003ccc06b0f89e83cb3b4a71660a4c6f1b2f8b9bc29800"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [1, 0, 0, 1, 0]),
        (hx("000000180600805908003ccc06b0f89e83cb3b4a71660a4c6f1b2f8b9bc29800"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [0, 0, 0, 1, 0]),
        (hx("010000a00500805908003ccc06b0f89e83cb3b4a71660a4c6f1b2f8b9bc29800"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [2, 2013265920, 2013265920, 0, 0]),
        (hx("000000b00400c0b00700deb106b0f89e83cb3b4a71660a4c6f1b2f8b9bc29800"), [2013265920, 2013265920, 2013265920, 2013265919, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000b00400c0b00700deb106b0f89e83cb3b4a71660a4c6f1b2f8b9bc29800"), [0, 0, 0, 2013265920, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffffaf0400c0b00700deb106b0f89e83cb3b4a71660a4c6f1b2f8b9bc29800"), [2013265919, 2013265920, 2013265920, 2013265919, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("0100003804000027060090c405602c6103a4704471660a4c6f1b2f8b9bc29800"), [2013265920, 0, 0, 0, 0], [0, 1, 0, 1, 0]),
        (hx("0200003804000027060090c405602c6103a4704471660a4c6f1b2f8b9bc29800"), [0, 1, 0, 0, 0], [1, 1, 0, 1, 0]),
        (hx("010000b00400405f060090c405602c6103a4704471660a4c6f1b2f8b9bc29800"), [2013265920, 2013265920, 0, 0, 0], [0, 0, 1, 1, 0]),
        (hx("010000c003000027060090c405602c6103a4704471660a4c6f1b2f8b9bc29800"), [0, 0, 0, 0, 0], [1, 0, 0, 1, 0]),
        (hx("764c67b296a2e2b2dfc105e8755cb28882f25801000000000000000000000080"), [2013265920, 2013265920, 2013265920, 2013265920, 2013265920], [3427664, 1568010090, 1019023079, 214, 0]),
        (hx("754c67b296a2e2b2dfc105e8755cb28882f25801000000000000000000000080"), [2013265919, 2013265920, 2013265920, 2013265920, 2013265920], [3427663, 1568010090, 1019023079, 214, 0]),
        (hx("764c673a96a2e2b2dfc105e8755cb28882f25801000000000000000000000080"), [0, 2013265920, 2013265920, 2013265920, 2013265920], [3427665, 1568010089, 1019023079, 214, 0]),
        (hx("000000e8361be2fbcb3619d05f5cb28882f25801000000000000000000000080"), [2009838257, 445255830, 994242841, 2013265706, 2013265920], [1, 0, 0, 0, 0]),
        (hx("010000e8361be2fbcb3619d05f5cb28882f25801000000000000000000000080"), [2009838258, 445255830, 994242841, 2013265706, 2013265920], [2, 0, 0, 0, 0]),
        (hx("ffffffe7361be2fbcb3619d05f5cb28882f25801000000000000000000000080"), [2009838256, 445255830, 994242841, 2013265706, 2013265920], [2013265920, 2013265920, 2013265920, 2013265920, 2013265920]),
        (hx("764c67d294a26280ddc159e0740ce64a02cb8dfbffffffffffffffffffffff7f"), [2013265920, 0, 0, 0, 0], [3427663, 1568010091, 1019023079, 214, 0]),
        (hx("774c67d294a26280ddc159e0740ce64a02cb8dfbffffffffffffffffffffff7f"), [0, 1, 0, 0, 0], [3427664, 1568010091, 1019023079, 214, 0]),
        (hx("764c674a95a2a2b8ddc159e0740ce64a02cb8dfbffffffffffffffffffffff7f"), [2013265920, 2013265920, 0, 0, 0], [3427663, 1568010090, 1019023080, 214, 0]),
        (hx("764c675a94a26280ddc159e0740ce64a02cb8dfbffffffffffffffffffffff7f"), [0, 0, 0, 0, 0], [3427664, 1568010090, 1019023079, 214, 0]),
        (hx("8062b6a65ac815ea9ef978cda220217549ec562c958ccb242096a8c3bd87566e"), [1788964264, 1299624170, 1594585683, 227009874, 1133093830], [1729662545, 445984438, 1408703401, 227010059, 1133093830]),
        (hx("0a9345196aaade9d0b495abbed149e99f70b2953d8b5bcd22683fb278d4e8fb9"), [1287500934, 149042951, 1103168911, 1722828695, 667310431], [354649999, 1206793306, 1035810037, 1722829006, 667310431]),
        (hx("42248482d6f93fb50c010d49a96c4db262de9f82efd1fc29efe7ad947e3b83eb"), [1143438209, 999540385, 389460710, 128622299, 220531128], [1745487603, 1023009060, 1756402191, 128622693, 220531128]),
        (hx("26a81e7c1ff00ce3ddf452cc6f78831bcd368c42546230ef091e9cef5ba1d26e"), [995513810, 1177947949, 2002739097, 795325533, 873567330], [1149226127, 1180570189, 1439137746, 795325719, 873567330]),
        (hx("55cc7f58bf9cbc9844b6de813db033b880e2b59887959c3eeee7708859582b12"), [1616652194, 1645252450, 1058260302, 1501891034, 1179081940], [310639814, 1631870659, 1961560577, 1501891064, 1179081940]),
        (hx("e723dd429d97913e7daefc376fe6d5588ac7c1f6d80cdba205ac5f34e2d834c4"), [641979297, 1278796465, 1758724436, 1543241648, 1814486616], [1685287640, 611173786, 1373178917, 1543241977, 1814486616]),
        (hx("c9f2dc98e45df68aafe7e641c5249ae8d1154f351fc91af156b1015d45066981"), [1693592150, 1260395988, 17273953, 1405866076, 1052652912], [371028023, 1188494940, 1767800211, 1405866292, 1052652912]),
        (hx("4adc3e82c61c0817d530f6f8367596af2737a6e2415928918694df323ffe6ba1"), [1994976539, 446380250, 1187260166, 95448065, 1818364026], [1223326824, 983734174, 211767995, 95448336, 1818364026]),
    ]
}
fn kb_sampler_vectors() -> Vec<([u8; 32], [u32; 5], [u32; 5])> {
    vec![
        (hx("0000000000000000000000000000000000000000000000000000000000000000"), [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]),
        (hx("0100000000000000000000000000000000000000000000000000000000000000"), [1, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("ffffff7a02000a7602f68e38067687cc823db107000000000000000000000000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("0000007b02000a7602f68e38067687cc823db107000000000000000000000000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("0100007b02000a7602f68e38067687cc823db107000000000000000000000000"), [0, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("0200007b02000a7602f68e38067687cc823db107000000000000000000000000"), [1, 0, 0, 0, 0], [3, 0, 0, 0, 0]),
        (hx("fffffff5040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706430, 2130706432, 2130706432, 2130706432, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("000000f6040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("010000f6040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"), [1539525976, 1261153412, 1969546126, 1544481308, 1871195519], [345677080, 1595064798, 1069254750, 1544481581, 1871195519]),
        (hx("feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"), [1539525975, 1261153412, 1969546126, 1544481308, 1871195519], [345677079, 1595064798, 1069254750, 1544481581, 1871195519]),
        (hx("ffffff1d3a3266ef877a4a84e6da5eead09a3ef9ffffffffffffffffffffffff"), [1193848896, 1796795047, 900291375, 2130706160, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("0000001e3a3266ef877a4a84e6da5eead09a3ef9ffffffffffffffffffffffff"), [1193848897, 1796795047, 900291375, 2130706160, 2130706432], [1, 0, 0, 0, 0]),
        (hx("0100001e3a3266ef877a4a84e6da5eead09a3ef9ffffffffffffffffffffffff"), [1193848898, 1796795047, 900291375, 2130706160, 2130706432], [2, 0, 0, 0, 0]),
        (hx("fa0a1508eece0a293707eecb07db5eead09a3ef9ffffffffffffffffffffffff"), [0, 0, 0, 0, 0], [936857537, 333911385, 1230415057, 272, 0]),
        (hx("f90a1508eece0a293707eecb07db5eead09a3ef9ffffffffffffffffffffffff"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [936857536, 333911385, 1230415057, 272, 0]),
        (hx("0000001e3a3266ef877a4a84e6da5eead09a3ef9ffffffffffffffffffffffff"), [1193848897, 1796795047, 900291375, 2130706160, 2130706432], [1, 0, 0, 0, 0]),
        (hx("ffffff1d3a3266ef877a4a84e6da5eead09a3ef9ffffffffffffffffffffffff"), [1193848896, 1796795047, 900291375, 2130706160, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("0100001e3a3266ef877a4a84e6da5eead09a3ef9ffffffffffffffffffffffff"), [1193848898, 1796795047, 900291375, 2130706160, 2130706432], [2, 0, 0, 0, 0]),
        (hx("010000f6040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("000000f6040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("01000077040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [2, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("000000f6040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("010000f6040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("fffffff5040014ec04ec1d710cec0e99057b620f000000000000000000000000"), [2130706430, 2130706432, 2130706432, 2130706432, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("010000fa02000a7602f68e38067687cc823db107000000000000000000000000"), [2130706432, 0, 0, 0, 0], [1, 1, 0, 0, 0]),
        (hx("020000fa02000a7602f68e38067687cc823db107000000000000000000000000"), [0, 1, 0, 0, 0], [2, 1, 0, 0, 0]),
        (hx("0100007903000bb502f68e38067687cc823db107000000000000000000000000"), [2130706432, 2130706432, 0, 0, 0], [1, 0, 1, 0, 0]),
        (hx("0100007b02000a7602f68e38067687cc823db107000000000000000000000000"), [0, 0, 0, 0, 0], [2, 0, 0, 0, 0]),
        (hx("000000fa02000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [0, 1, 0, 0, 0]),
        (hx("fffffff902000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [2130706432, 0, 0, 0, 0]),
        (hx("0000007b02000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("0000007b02000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("0100007b02000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [1, 2130706432, 2130706432, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("ffffff7a02000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [2130706432, 2130706431, 2130706432, 2130706432, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("000000fe0000053b01f68e380bec0e168d3377e383edd0030000000000000000"), [2130706432, 0, 0, 0, 0], [2130706432, 1, 0, 0, 0]),
        (hx("010000fe0000053b01f68e380bec0e168d3377e383edd0030000000000000000"), [0, 1, 0, 0, 0], [0, 2, 0, 0, 0]),
        (hx("0000007d0100067a01f68e380bec0e168d3377e383edd0030000000000000000"), [2130706432, 2130706432, 0, 0, 0], [2130706432, 0, 1, 0, 0]),
        (hx("0000007f0000053b01f68e380bec0e168d3377e383edd0030000000000000000"), [0, 0, 0, 0, 0], [0, 1, 0, 0, 0]),
        (hx("010000750500192706e2aca917d81daf92aed9f283edd0030000000000000000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [1, 1, 0, 0, 0]),
        (hx("000000750500192706e2aca917d81daf92aed9f283edd0030000000000000000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [0, 1, 0, 0, 0]),
        (hx("010000f60400192706e2aca917d81daf92aed9f283edd0030000000000000000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("000000f60400192706e2aca917d81daf92aed9f283edd0030000000000000000"), [2130706432, 2130706431, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("010000f60400192706e2aca917d81daf92aed9f283edd0030000000000000000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("fffffff50400192706e2aca917d81daf92aed9f283edd0030000000000000000"), [2130706431, 2130706431, 2130706432, 2130706432, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("0100007903000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [2130706432, 0, 0, 0, 0], [0, 2, 0, 0, 0]),
        (hx("0200007903000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [0, 1, 0, 0, 0], [1, 2, 0, 0, 0]),
        (hx("010000f8030010f003ec1d71116296e20f7128eb83edd0030000000000000000"), [2130706432, 2130706432, 0, 0, 0], [0, 1, 1, 0, 0]),
        (hx("010000fa02000fb103ec1d71116296e20f7128eb83edd0030000000000000000"), [0, 0, 0, 0, 0], [1, 1, 0, 0, 0]),
        (hx("000000790300152b055df445273ab489b60b91cc9afd7975d4a5e40100000000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [0, 0, 1, 0, 0]),
        (hx("ffffff780300152b055df445273ab489b60b91cc9afd7975d4a5e40100000000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [2130706432, 2130706432, 0, 0, 0]),
        (hx("000000fa0200152b055df445273ab489b60b91cc9afd7975d4a5e40100000000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [1, 2130706432, 0, 0, 0]),
        (hx("0000007b020014ec045df445273ab489b60b91cc9afd7975d4a5e40100000000"), [0, 0, 2130706432, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("0100007b020014ec045df445273ab489b60b91cc9afd7975d4a5e40100000000"), [1, 0, 2130706432, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("ffffff7a020014ec045df445273ab489b60b91cc9afd7975d4a5e40100000000"), [2130706432, 2130706432, 2130706431, 2130706432, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("0000007d01000bb50267650d21c42cbd33cedfc49afd7975d4a5e40100000000"), [2130706432, 0, 0, 0, 0], [2130706432, 0, 1, 0, 0]),
        (hx("0100007d01000bb50267650d21c42cbd33cedfc49afd7975d4a5e40100000000"), [0, 1, 0, 0, 0], [0, 1, 1, 0, 0]),
        (hx("000000fc01000cf40267650d21c42cbd33cedfc49afd7975d4a5e40100000000"), [2130706432, 2130706432, 0, 0, 0], [2130706432, 2130706432, 1, 0, 0]),
        (hx("000000fe00000bb50267650d21c42cbd33cedfc49afd7975d4a5e40100000000"), [0, 0, 0, 0, 0], [0, 0, 1, 0, 0]),
        (hx("000000f803001ce406c853d64c7468059074e15a6af2f540a42a2c68446ef000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [0, 0, 0, 1, 0]),
        (hx("fffffff703001ce406c853d64c7468059074e15a6af2f540a42a2c68446ef000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [2130706432, 2130706432, 2130706432, 0, 0]),
        (hx("0000007903001ce406c853d64c7468059074e15a6af2f540a42a2c68446ef000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [1, 2130706432, 2130706432, 0, 0]),
        (hx("0000007b02001927064912b74c7468059074e15a6af2f540a42a2c68446ef000"), [0, 0, 0, 2130706432, 2130706432], [1, 0, 0, 0, 0]),
        (hx("0100007b02001927064912b74c7468059074e15a6af2f540a42a2c68446ef000"), [1, 0, 0, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("ffffff7a02001927064912b74c7468059074e15a6af2f540a42a2c68446ef000"), [2130706432, 2130706432, 2130706432, 2130706431, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("000000fc0100126e04d2c49d46fee0380d3730536af2f540a42a2c68446ef000"), [2130706432, 0, 0, 0, 0], [2130706432, 0, 0, 1, 0]),
        (hx("010000fc0100126e04d2c49d46fee0380d3730536af2f540a42a2c68446ef000"), [0, 1, 0, 0, 0], [0, 1, 0, 1, 0]),
        (hx("0000007b020013ad04d2c49d46fee0380d3730536af2f540a42a2c68446ef000"), [2130706432, 2130706432, 0, 0, 0], [2130706432, 2130706432, 0, 1, 0]),
        (hx("0000007d0100126e04d2c49d46fee0380d3730536af2f540a42a2c68446ef000"), [0, 0, 0, 0, 0], [0, 0, 0, 1, 0]),
        (hx("010000730600265a09bee20e53eaefd112b292626af2f540a42a2c68446ef000"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [1, 0, 0, 1, 0]),
        (hx("000000730600265a09bee20e53eaefd112b292626af2f540a42a2c68446ef000"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [0, 0, 0, 1, 0]),
        (hx("010000f40500265a09bee20e53eaefd112b292626af2f540a42a2c68446ef000"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [2, 2130706432, 2130706432, 0, 0]),
        (hx("000000f60400239d083fa1ef52eaefd112b292626af2f540a42a2c68446ef000"), [2130706432, 2130706432, 2130706432, 2130706431, 2130706432], [1, 0, 0, 0, 0]),
        (hx("010000f60400239d083fa1ef52eaefd112b292626af2f540a42a2c68446ef000"), [0, 0, 0, 2130706432, 2130706432], [2, 0, 0, 0, 0]),
        (hx("fffffff50400239d083fa1ef52eaefd112b292626af2f540a42a2c68446ef000"), [2130706431, 2130706432, 2130706432, 2130706431, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("0100007704001ce406c853d64c7468059074e15a6af2f540a42a2c68446ef000"), [2130706432, 0, 0, 0, 0], [0, 1, 0, 1, 0]),
        (hx("0200007704001ce406c853d64c7468059074e15a6af2f540a42a2c68446ef000"), [0, 1, 0, 0, 0], [1, 1, 0, 1, 0]),
        (hx("010000f604001d2307c853d64c7468059074e15a6af2f540a42a2c68446ef000"), [2130706432, 2130706432, 0, 0, 0], [0, 0, 1, 1, 0]),
        (hx("010000f803001ce406c853d64c7468059074e15a6af2f540a42a2c68446ef000"), [0, 0, 0, 0, 0], [1, 0, 0, 1, 0]),
        (hx("7d850a7f79678f0a9ef9851e8ae3b641eb8a5004000000000000000000000080"), [2130706432, 2130706432, 2130706432, 2130706432, 2130706432], [468428769, 1232308909, 615207528, 136, 0]),
        (hx("7c850a7f79678f0a9ef9851e8ae3b641eb8a5004000000000000000000000080"), [2130706431, 2130706432, 2130706432, 2130706432, 2130706432], [468428768, 1232308909, 615207528, 136, 0]),
        (hx("7d850a0079678f0a9ef9851e8ae3b641eb8a5004000000000000000000000080"), [0, 2130706432, 2130706432, 2130706432, 2130706432], [468428770, 1232308908, 615207528, 136, 0]),
        (hx("0000008a1f19bd6d4633b47a79e3b641eb8a5004000000000000000000000080"), [1662277664, 898397523, 1515498904, 2130706296, 2130706432], [1, 0, 0, 0, 0]),
        (hx("0100008a1f19bd6d4633b47a79e3b641eb8a5004000000000000000000000080"), [1662277665, 898397523, 1515498904, 2130706296, 2130706432], [2, 0, 0, 0, 0]),
        (hx("ffffff891f19bd6d4633b47a79e3b641eb8a5004000000000000000000000080"), [1662277663, 898397523, 1515498904, 2130706296, 2130706432], [2130706432, 2130706432, 2130706432, 2130706432, 2130706432]),
        (hx("7d850a83776785949b03f7e5836d2f75684d9ffcffffffffffffffffffffff7f"), [2130706432, 0, 0, 0, 0], [468428768, 1232308910, 615207528, 136, 0]),
        (hx("7e850a83776785949b03f7e5836d2f75684d9ffcffffffffffffffffffffff7f"), [0, 1, 0, 0, 0], [468428769, 1232308910, 615207528, 136, 0]),
        (hx("7d850a02786786d39b03f7e5836d2f75684d9ffcffffffffffffffffffffff7f"), [2130706432, 2130706432, 0, 0, 0], [468428768, 1232308909, 615207529, 136, 0]),
        (hx("7d850a04776785949b03f7e5836d2f75684d9ffcffffffffffffffffffffff7f"), [0, 0, 0, 0, 0], [468428769, 1232308909, 615207528, 136, 0]),
        (hx("8278e47738c18dc16801ac0c4badc705cc52b38c4ca2e5841ebc1f9019d8443f"), [1046493492, 1073010165, 1292827073, 2104116222, 729510954], [1078013077, 1731520077, 2072554806, 2104116289, 729510954]),
        (hx("34196d20cf8d273de638ca9b77828536b76f477d8258c6cddf0f3870afab0761"), [1796969011, 983996026, 610381791, 1369337634, 628150814], [557183802, 1409228459, 1277740457, 1369337737, 628150814]),
        (hx("c5482011367cbb8330e13be2567b89941325efca9f8ab61bdc5d213089554390"), [208834033, 20149190, 723997192, 1016154505, 126413612], [2015495538, 2028654363, 2012823275, 1016154658, 126413612]),
        (hx("7583c54b6ffec2bd54a01103fda743d06d8524743feb87f203da76747a8d3764"), [84997787, 354910391, 848539598, 1863983768, 1711731710], [437819495, 691683070, 223450384, 1863983875, 1711731710]),
        (hx("03a0f45e4ba9b8892509ec67d53786d3eaa1a1d4d2b93d5820b9be17a1dde8a7"), [330485041, 783537182, 1329927481, 533438322, 2079478594], [1057653412, 2088666912, 867017433, 533438501, 2079478594]),
        (hx("b490cf16f7bb520bb5264819b075cbc4d4f59d25f915377ed16f341aa79c26df"), [671090905, 1276547103, 1717936008, 407602678, 1462165888], [899091817, 856211389, 868047659, 407602916, 1462165888]),
        (hx("3a051aefa2749e21be288d9e7d32ea93b39c686edf6add8a4d5244aed9045b7b"), [361580332, 1547441948, 1420513392, 264848604, 1175622040], [438882660, 1875474834, 21750605, 264848736, 1175622040]),
        (hx("323ca5de4184bb77f234234731d5801cc6ba95778ccc27acd221e6ec5c2a2d4a"), [615380847, 939085126, 372596918, 283810246, 831127747], [390926863, 1363127865, 329507091, 283810325, 831127747]),
    ]
}
