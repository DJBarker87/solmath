//! Candidate kernels. `P = 2^64 - 2^32 + 1`, `EPS = 2^32 - 1 = 2^64 mod P`.
pub const P: u64 = 0xFFFF_FFFF_0000_0001;
pub const EPS: u64 = 0xFFFF_FFFF;

// ---------------------------------------------------------------- baseline (commit ed968ae)
#[inline(always)]
pub const fn reduce_parts(lo: u64, hi_lo: u64, hi_hi: u64) -> u64 {
    let mut t0 = lo.wrapping_sub(hi_hi);
    if lo < hi_hi {
        t0 = t0.wrapping_sub(EPS);
    }
    let t1 = hi_lo.wrapping_mul(EPS);
    let c = P.wrapping_sub(t1);
    if t0 >= c {
        t0.wrapping_sub(c)
    } else {
        t0.wrapping_add(t1)
    }
}
#[inline(always)]
pub const fn mul0(a: u64, b: u64) -> u64 {
    let lo = a.wrapping_mul(b);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let b0 = b & EPS;
    let b1 = b >> 32u32;
    let p00 = a0.wrapping_mul(b0);
    let p01 = a0.wrapping_mul(b1);
    let p10 = a1.wrapping_mul(b0);
    let p11 = a1.wrapping_mul(b1);
    let mid = p01.wrapping_add(p10);
    let mut hi = p11.wrapping_add(mid >> 32u32);
    if lo < p00 {
        hi = hi.wrapping_add(1);
    }
    let mut hi_hi = hi >> 32u32;
    if mid < p01 {
        hi_hi = hi_hi.wrapping_add(1);
    }
    reduce_parts(lo, hi & EPS, hi_hi)
}
#[inline(always)]
pub const fn sq0(a: u64) -> u64 {
    let lo = a.wrapping_mul(a);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let p00_hi = a0.wrapping_mul(a0) >> 32u32;
    let p01 = a0.wrapping_mul(a1);
    let p11 = a1.wrapping_mul(a1);
    let m = p00_hi.wrapping_add((p01 & EPS) << 1u32);
    let hi = p11.wrapping_add((p01 >> 32u32) << 1u32).wrapping_add(m >> 32u32);
    reduce_parts(lo, hi & EPS, hi >> 32u32)
}

// ---------------------------------------------------------------- 128-bit reductions
/// Canonical `(lo + hi * 2^64) mod P` for any `lo, hi`.
///
/// `w = (hi + (hi >> 32)) * EPS mod 2^64` equals `hi_lo * EPS - hi_hi` modulo
/// `2^64`; the true value lies in `(-2^32, P - 2^32]` and is negative exactly
/// when `hi_lo = 0 < hi_hi`, which shows as `w >= P`.
#[inline(always)]
pub const fn red_b(lo: u64, hi: u64) -> u64 {
    let w = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
    if w >= P {
        // w = 2^64 - hi_hi: subtract hi_hi (< 2^32) from lo.
        let hh = 0u64.wrapping_sub(w);
        let r = lo % P;
        if r >= hh {
            r.wrapping_sub(hh)
        } else {
            r.wrapping_add(P).wrapping_sub(hh)
        }
    } else {
        let c = P.wrapping_sub(w);
        if lo >= c {
            lo.wrapping_sub(c)
        } else {
            lo.wrapping_add(w)
        }
    }
}
/// As `red_b`, lazy add then `% P`.
#[inline(always)]
pub const fn red_c(lo: u64, hi: u64) -> u64 {
    let w = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
    if w >= P {
        let hh = 0u64.wrapping_sub(w);
        let r = lo % P;
        if r >= hh {
            r.wrapping_sub(hh)
        } else {
            r.wrapping_add(P).wrapping_sub(hh)
        }
    } else {
        let mut s = lo.wrapping_add(w);
        if s < w {
            s = s.wrapping_add(EPS);
        }
        s % P
    }
}
/// `hh = (hi - 1) >> 32` makes `w` the exact non-negative `hl * EPS - hh` with
/// `hl` in `[1, 2^32]`; `hi = 0` is the one excluded case.
#[inline(always)]
pub const fn red_d(lo: u64, hi: u64) -> u64 {
    if hi == 0 {
        return lo % P;
    }
    let w = hi.wrapping_add(hi.wrapping_sub(1) >> 32u32).wrapping_mul(EPS);
    let mut s = lo.wrapping_add(w);
    if s < w {
        s = s.wrapping_add(EPS);
    }
    s % P
}
/// Lazy result (any u64 congruent to the input), rare case as `red_b`.
#[inline(always)]
pub const fn red_lazy(lo: u64, hi: u64) -> u64 {
    let w = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
    let mut s = lo.wrapping_add(w);
    if w >= P {
        // true w is w - 2^64: a carry makes s exact, no carry needs + P.
        if s >= w {
            s = s.wrapping_add(P);
        }
    } else if s < w {
        s = s.wrapping_add(EPS);
    }
    s
}

// ---------------------------------------------------------------- 128-bit products
/// `(lo, hi)` of `a * a`: `hi = p11 + ((p01 + (p00 >> 33)) >> 31)`, no carries.
#[inline(always)]
pub const fn sq_wide(a: u64) -> (u64, u64) {
    let lo = a.wrapping_mul(a);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let p00 = a0.wrapping_mul(a0);
    let p01 = a0.wrapping_mul(a1);
    let p11 = a1.wrapping_mul(a1);
    let hi = p11.wrapping_add(p01.wrapping_add(p00 >> 33u32) >> 31u32);
    (lo, hi)
}
/// `(lo, hi)` of `a * b`, one carry test on the middle sum.
#[inline(always)]
pub const fn mul_wide_br(a: u64, b: u64) -> (u64, u64) {
    let lo = a.wrapping_mul(b);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let b0 = b & EPS;
    let b1 = b >> 32u32;
    let p00 = a0.wrapping_mul(b0);
    let p01 = a0.wrapping_mul(b1);
    let p10 = a1.wrapping_mul(b0);
    let p11 = a1.wrapping_mul(b1);
    let t = p01.wrapping_add(p00 >> 32u32);
    let m = t.wrapping_add(p10);
    let mut hi = p11.wrapping_add(m >> 32u32);
    if m < p10 {
        hi = hi.wrapping_add(1u64 << 32u32);
    }
    (lo, hi)
}
/// `(lo, hi)` of `a * b`, carry-free chain.
#[inline(always)]
pub const fn mul_wide_cf(a: u64, b: u64) -> (u64, u64) {
    let lo = a.wrapping_mul(b);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let b0 = b & EPS;
    let b1 = b >> 32u32;
    let p00 = a0.wrapping_mul(b0);
    let p01 = a0.wrapping_mul(b1);
    let p10 = a1.wrapping_mul(b0);
    let p11 = a1.wrapping_mul(b1);
    let t = p01.wrapping_add(p00 >> 32u32);
    let u = p10.wrapping_add(t & EPS);
    let hi = p11.wrapping_add(t >> 32u32).wrapping_add(u >> 32u32);
    (lo, hi)
}

/// `w = (hi + (hi >> 32) + 1) * EPS mod 2^64` is the exact value
/// `hi_lo * EPS - hi_hi + EPS`, which lies in `[0, P - 1]` for every `hi`.
/// `lo + hi * 2^64 = lo + w - EPS (mod P)`; when `lo + w` wraps, the lost
/// `2^64 = EPS (mod P)` cancels the `- EPS`.
#[inline(always)]
pub const fn red_g(lo: u64, hi: u64) -> u64 {
    let w = hi.wrapping_add(hi >> 32u32).wrapping_add(1).wrapping_mul(EPS);
    let s = lo.wrapping_add(w);
    if s < w {
        s
    } else if s >= EPS {
        s.wrapping_sub(EPS)
    } else {
        s.wrapping_sub(EPS).wrapping_sub(EPS)
    }
}
/// `red_g` with the borrow test after the subtraction.
#[inline(always)]
pub const fn red_h(lo: u64, hi: u64) -> u64 {
    let w = hi.wrapping_add(hi >> 32u32).wrapping_add(1).wrapping_mul(EPS);
    let mut s = lo.wrapping_add(w);
    if s >= w {
        s = s.wrapping_sub(EPS);
        if s >= P {
            s = s.wrapping_sub(EPS);
        }
    }
    s
}
/// `(lo, hi)` of `a * b`; the carry is applied to `p11` before the shift.
#[inline(always)]
pub const fn mul_wide_br2(a: u64, b: u64) -> (u64, u64) {
    let lo = a.wrapping_mul(b);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let b0 = b & EPS;
    let b1 = b >> 32u32;
    let p00 = a0.wrapping_mul(b0);
    let p01 = a0.wrapping_mul(b1);
    let p10 = a1.wrapping_mul(b0);
    let mut p11 = a1.wrapping_mul(b1);
    let t = p01.wrapping_add(p00 >> 32u32);
    let m = t.wrapping_add(p10);
    if m < t {
        p11 = p11.wrapping_add(1u64 << 32u32);
    }
    (lo, p11.wrapping_add(m >> 32u32))
}

/// `red_g` with `w = !(hi + (hi >> 32)) * P`, the same value modulo `2^64`.
#[inline(always)]
pub const fn red_i(lo: u64, hi: u64) -> u64 {
    let w = (!hi.wrapping_add(hi >> 32u32)).wrapping_mul(P);
    let s = lo.wrapping_add(w);
    if s < w {
        s
    } else if s >= EPS {
        s.wrapping_add(P)
    } else {
        s.wrapping_add(P).wrapping_add(P)
    }
}
#[inline(always)]
pub const fn red_j(lo: u64, hi: u64) -> u64 {
    let w = (!hi.wrapping_add(hi >> 32u32)).wrapping_mul(P);
    let mut s = lo.wrapping_add(w);
    if s >= w {
        if s < EPS {
            s = s.wrapping_add(P);
        }
        s = s.wrapping_add(P);
    }
    s
}
/// z-form: `v = (hi + (hi >> 32)) * EPS`, `z = lo + v`, fix by `+ EPS` when
/// `z` wrapped or reached `P - 1`; `v > P - 1` is the negative case.
#[inline(always)]
pub const fn red_k(lo: u64, hi: u64) -> u64 {
    let v = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
    let mut z = lo.wrapping_add(v);
    if v > P - 1 {
        // v = 2^64 - hi_hi: z = lo - hi_hi mod 2^64
        if z < v {
            if z >= P {
                z = z.wrapping_add(EPS);
            }
        } else {
            z = z.wrapping_sub(EPS);
        }
        return z;
    }
    if z < v {
        z = z.wrapping_add(EPS);
    }
    if z >= P {
        z = z.wrapping_add(EPS);
    }
    z
}

#[cold]
#[inline(never)]
pub const fn red_cold(s: u64) -> u64 {
    s.wrapping_add(P).wrapping_add(P)
}
/// `red_i` with the never-on-random-inputs branch behind a cold call.
#[inline(always)]
pub const fn red_m(lo: u64, hi: u64) -> u64 {
    let w = (!hi.wrapping_add(hi >> 32u32)).wrapping_mul(P);
    let s = lo.wrapping_add(w);
    if s < w {
        return s;
    }
    if s < EPS {
        return red_cold(s);
    }
    s.wrapping_add(P)
}
/// `red_g` (`+ 1`, `* EPS`) with the cold call.
#[inline(always)]
pub const fn red_n(lo: u64, hi: u64) -> u64 {
    let w = hi.wrapping_add(hi >> 32u32).wrapping_add(1).wrapping_mul(EPS);
    let s = lo.wrapping_add(w);
    if s < w {
        return s;
    }
    if s < EPS {
        return red_cold(s);
    }
    s.wrapping_sub(EPS)
}

/// Slow path of `red_p`: `w < EPS`, so `w = EPS - hi_hi` with `hi_lo = 0`.
#[cold]
#[inline(never)]
pub const fn red_p_cold(lo: u64, w: u64) -> u64 {
    let hh = EPS.wrapping_sub(w);
    let t = lo % P;
    if t >= hh {
        t.wrapping_sub(hh)
    } else {
        t.wrapping_add(P).wrapping_sub(hh)
    }
}
/// `w = (hi + (hi >> 32) + 1) * EPS` is exactly `hi_lo * EPS - hi_hi + EPS`
/// in `[0, P - 1]`; `w < EPS` only when `hi_lo = 0 < hi_hi`.
#[inline(always)]
pub const fn red_p(lo: u64, hi: u64) -> u64 {
    let w = hi.wrapping_add(hi >> 32u32).wrapping_add(1).wrapping_mul(EPS);
    if w < EPS {
        return red_p_cold(lo, w);
    }
    let s = lo.wrapping_add(w);
    if s < w {
        s
    } else {
        s.wrapping_sub(EPS)
    }
}
/// Same with `!x * P`.
#[inline(always)]
pub const fn red_q(lo: u64, hi: u64) -> u64 {
    let w = (!hi.wrapping_add(hi >> 32u32)).wrapping_mul(P);
    if w < EPS {
        return red_p_cold(lo, w);
    }
    let s = lo.wrapping_add(w);
    if s < w {
        s
    } else {
        s.wrapping_add(P)
    }
}

macro_rules! comb {
    ($name:ident, $wide:ident, $red:ident, 2) => {
        #[inline(always)]
        pub const fn $name(a: u64, b: u64) -> u64 {
            let (lo, hi) = $wide(a, b);
            $red(lo, hi)
        }
    };
    ($name:ident, $wide:ident, $red:ident, 1) => {
        #[inline(always)]
        pub const fn $name(a: u64) -> u64 {
            let (lo, hi) = $wide(a);
            $red(lo, hi)
        }
    };
}
#[inline(always)]
pub const fn red_a(lo: u64, hi: u64) -> u64 {
    reduce_parts(lo, hi & EPS, hi >> 32u32)
}
comb!(sq1a, sq_wide, red_a, 1);
comb!(sq1b, sq_wide, red_b, 1);
comb!(sq1c, sq_wide, red_c, 1);
comb!(sq1d, sq_wide, red_d, 1);
comb!(sq1l, sq_wide, red_lazy, 1);
comb!(mul1a, mul_wide_br, red_a, 2);
comb!(mul1b, mul_wide_br, red_b, 2);
comb!(mul1c, mul_wide_br, red_c, 2);
comb!(mul1d, mul_wide_br, red_d, 2);
comb!(mul1l, mul_wide_br, red_lazy, 2);
comb!(mul2a, mul_wide_cf, red_a, 2);
comb!(mul2b, mul_wide_cf, red_b, 2);
comb!(mul2d, mul_wide_cf, red_d, 2);
comb!(mul2l, mul_wide_cf, red_lazy, 2);
comb!(sq1g, sq_wide, red_g, 1);
comb!(sq1h, sq_wide, red_h, 1);
comb!(mul1g, mul_wide_br, red_g, 2);
comb!(mul1h, mul_wide_br, red_h, 2);
comb!(mul3g, mul_wide_br2, red_g, 2);
comb!(mul3h, mul_wide_br2, red_h, 2);
comb!(sq1i, sq_wide, red_i, 1);
comb!(sq1j, sq_wide, red_j, 1);
comb!(sq1k, sq_wide, red_k, 1);
comb!(mul1i, mul_wide_br, red_i, 2);
comb!(mul1j, mul_wide_br, red_j, 2);
comb!(mul1k, mul_wide_br, red_k, 2);
comb!(sq1m, sq_wide, red_m, 1);
comb!(sq1n, sq_wide, red_n, 1);
comb!(mul1m, mul_wide_br, red_m, 2);
comb!(mul1n, mul_wide_br, red_n, 2);
comb!(sq1p, sq_wide, red_p, 1);
comb!(sq1q, sq_wide, red_q, 1);
comb!(mul1p, mul_wide_br, red_p, 2);
comb!(mul1q, mul_wide_br, red_q, 2);

// ---------------------------------------------------------------------------
// Variable-time inverse candidates. Every wrapper maps x to a fresh nonzero
// canonical input first; that overhead is the same for all of them.
// ---------------------------------------------------------------------------
const XK: u64 = 0x1234_5678_9abc_def1;
#[inline(always)]
fn fresh(x: u64) -> u64 {
    let a = (x ^ XK) % P;
    if a == 0 {
        1
    } else {
        a
    }
}
/// Overhead only.
pub fn inv_none(x: u64) -> u64 {
    fresh(x)
}
/// V0: q = r0 / r1; r0 %= r1 (the compiler rewrites the remainder as r0 - q * r1).
#[inline(never)]
fn euclid0(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        let q = r0 / r1;
        r0 %= r1;
        if r0 == 0 {
            return t1;
        }
        t0 = t0.wrapping_add(q.wrapping_mul(t1));
        let q = r1 / r0;
        r1 %= r0;
        if r1 == 0 {
            return P.wrapping_sub(t0);
        }
        t1 = t1.wrapping_add(q.wrapping_mul(t0));
    }
}
pub fn inv_v0(x: u64) -> u64 {
    euclid0(fresh(x))
}
/// V1: remainder first, quotient as (r0 - r) / r1.
#[inline(never)]
fn euclid1(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        let r = r0 % r1;
        let q = r0.wrapping_sub(r) / r1;
        r0 = r;
        if r0 == 0 {
            return t1;
        }
        t0 = t0.wrapping_add(q.wrapping_mul(t1));
        let r = r1 % r0;
        let q = r1.wrapping_sub(r) / r0;
        r1 = r;
        if r1 == 0 {
            return P.wrapping_sub(t0);
        }
        t1 = t1.wrapping_add(q.wrapping_mul(t0));
    }
}
pub fn inv_v1(x: u64) -> u64 {
    euclid1(fresh(x))
}
/// V2: as V1 with six division steps per loop iteration.
#[inline(never)]
fn euclid2(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        let mut k = 0u32;
        while k < 3 {
            let r = r0 % r1;
            let q = r0.wrapping_sub(r) / r1;
            r0 = r;
            if r0 == 0 {
                return t1;
            }
            t0 = t0.wrapping_add(q.wrapping_mul(t1));
            let r = r1 % r0;
            let q = r1.wrapping_sub(r) / r0;
            r1 = r;
            if r1 == 0 {
                return P.wrapping_sub(t0);
            }
            t1 = t1.wrapping_add(q.wrapping_mul(t0));
            k += 1;
        }
    }
}
pub fn inv_v2(x: u64) -> u64 {
    euclid2(fresh(x))
}
/// V3: the subtraction written out: q = r0 / r1; r0 -= q * r1.
#[inline(never)]
fn euclid3(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        let q = r0 / r1;
        r0 = r0.wrapping_sub(q.wrapping_mul(r1));
        if r0 == 0 {
            return t1;
        }
        t0 = t0.wrapping_add(q.wrapping_mul(t1));
        let q = r1 / r0;
        r1 = r1.wrapping_sub(q.wrapping_mul(r0));
        if r1 == 0 {
            return P.wrapping_sub(t0);
        }
        t1 = t1.wrapping_add(q.wrapping_mul(t0));
    }
}
pub fn inv_v3(x: u64) -> u64 {
    euclid3(fresh(x))
}
/// V4: one division step per iteration with an explicit swap and a parity flag.
#[inline(never)]
fn euclid4(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    let mut neg = false;
    loop {
        let r = r0 % r1;
        if r == 0 {
            return if neg { P.wrapping_sub(t1) } else { t1 };
        }
        let q = r0.wrapping_sub(r) / r1;
        let t = t0.wrapping_add(q.wrapping_mul(t1));
        r0 = r1;
        r1 = r;
        t0 = t1;
        t1 = t;
        neg = !neg;
    }
}
pub fn inv_v4(x: u64) -> u64 {
    euclid4(fresh(x))
}
/// V5: remainder first; after the exit test r != 0, so q = (r0 - 1) / r1.
#[inline(never)]
fn euclid5(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        let r = r0 % r1;
        if r == 0 {
            return t1;
        }
        let q = r0.wrapping_sub(1) / r1;
        r0 = r;
        t0 = t0.wrapping_add(q.wrapping_mul(t1));
        let r = r1 % r0;
        if r == 0 {
            return P.wrapping_sub(t0);
        }
        let q = r1.wrapping_sub(1) / r0;
        r1 = r;
        t1 = t1.wrapping_add(q.wrapping_mul(t0));
    }
}
pub fn inv_v5(x: u64) -> u64 {
    euclid5(fresh(x))
}
macro_rules! estep {
    ($r0:ident, $r1:ident, $t0:ident, $t1:ident, $ret:expr) => {
        let r = $r0 % $r1;
        if r == 0 {
            return $ret;
        }
        let q = $r0.wrapping_sub(1) / $r1;
        $r0 = r;
        $t0 = $t0.wrapping_add(q.wrapping_mul($t1));
    };
}
/// V6: V5 with six division steps per loop iteration.
#[inline(never)]
fn euclid6(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
    }
}
pub fn inv_v6(x: u64) -> u64 {
    euclid6(fresh(x))
}
/// V7: V6 with twelve steps per iteration.
#[inline(never)]
fn euclid7(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
        estep!(r0, r1, t0, t1, t1);
        estep!(r1, r0, t1, t0, P.wrapping_sub(t0));
    }
}
pub fn inv_v7(x: u64) -> u64 {
    euclid7(fresh(x))
}

// ---------------------------------------------------------------------------
// Addition and S-box candidates.
// ---------------------------------------------------------------------------
#[inline(always)]
pub const fn add0(a: u64, b: u64) -> u64 {
    let t = P.wrapping_sub(b);
    if a >= t {
        a.wrapping_sub(t)
    } else {
        a.wrapping_add(b)
    }
}
/// Wrapping add, +EPS on wrap, then one conditional subtraction.
#[inline(always)]
pub const fn add1(a: u64, b: u64) -> u64 {
    let mut s = a.wrapping_add(b);
    if s < a {
        s = s.wrapping_add(EPS);
    }
    if s >= P {
        s = s.wrapping_add(EPS);
    }
    s
}
/// Same with the two cases exclusive.
#[inline(always)]
pub const fn add2(a: u64, b: u64) -> u64 {
    let mut s = a.wrapping_add(b);
    if s < a {
        s = s.wrapping_add(EPS);
    } else if s >= P {
        s = s.wrapping_sub(P);
    }
    s
}
/// Lazy add: any a, canonical b, any output.
#[inline(always)]
pub const fn add_lazy(a: u64, b: u64) -> u64 {
    let mut s = a.wrapping_add(b);
    if s < a {
        s = s.wrapping_add(EPS);
    }
    s
}
#[inline(always)]
pub const fn mul_k(a: u64, b: u64) -> u64 {
    let (lo, hi) = mul_wide_br(a, b);
    red_k(lo, hi)
}
#[inline(always)]
pub const fn sq_k(a: u64) -> u64 {
    let (lo, hi) = sq_wide(a);
    red_k(lo, hi)
}
#[inline(always)]
pub const fn mul_l(a: u64, b: u64) -> u64 {
    let (lo, hi) = mul_wide_br(a, b);
    red_lazy(lo, hi)
}
#[inline(always)]
pub const fn sq_l(a: u64) -> u64 {
    let (lo, hi) = sq_wide(a);
    red_lazy(lo, hi)
}
/// S0: the shipped chain x2, x3, x6, x7 with canonical kernels, as a call.
#[inline(never)]
pub fn sbox0(x: u64) -> u64 {
    let x2 = sq_k(x);
    let x3 = mul_k(x2, x);
    let x6 = sq_k(x3);
    mul_k(x6, x)
}
/// S1: same chain inlined.
#[inline(always)]
pub fn sbox1(x: u64) -> u64 {
    let x2 = sq_k(x);
    let x3 = mul_k(x2, x);
    let x6 = sq_k(x3);
    mul_k(x6, x)
}
/// S2: lazy intermediates, inlined.
#[inline(always)]
pub fn sbox2(x: u64) -> u64 {
    let x2 = sq_l(x);
    let x3 = mul_l(x2, x);
    let x6 = sq_l(x3);
    mul_k(x6, x)
}
/// S3: chain x2, x3, x4, x7 with lazy intermediates, inlined.
#[inline(always)]
pub fn sbox3(x: u64) -> u64 {
    let x2 = sq_l(x);
    let x3 = mul_l(x2, x);
    let x4 = sq_l(x2);
    mul_k(x4, x3)
}
/// S4: S2 as a call.
#[inline(never)]
pub fn sbox4(x: u64) -> u64 {
    sbox2(x)
}
/// S5: S3 as a call.
#[inline(never)]
pub fn sbox5(x: u64) -> u64 {
    sbox3(x)
}

// ---------------------------------------------------------------------------
// Inner-product candidates over u64 slices of canonical values.
// ---------------------------------------------------------------------------
#[inline(always)]
const fn reduce_lo_hi(lo: u64, hi: u64) -> u64 {
    let t1 = hi.wrapping_mul(EPS);
    let c = P.wrapping_sub(t1);
    if lo >= c {
        lo.wrapping_sub(c)
    } else {
        lo.wrapping_add(t1)
    }
}
#[inline(always)]
const fn sub0(a: u64, b: u64) -> u64 {
    let d = a.wrapping_sub(b);
    if a < b {
        d.wrapping_add(P)
    } else {
        d
    }
}
#[inline(always)]
const fn reduce_4limb(s0: u64, s1: u64, s2: u64, s3: u64) -> u64 {
    let m1 = s1.wrapping_add(s0 >> 32u32);
    let lo = (s0 & EPS) | (m1 << 32u32);
    let m2 = s2.wrapping_add(m1 >> 32u32);
    let hi_lo = m2 & EPS;
    let hi_hi = s3.wrapping_add(m2 >> 32u32);
    let r = reduce_lo_hi(lo, hi_lo);
    sub0(r, hi_hi % P)
}
#[inline(always)]
const fn finish_4pass(r0: u64, h1: u64, r1: u64, h2: u64, r2: u64, h3: u64) -> u64 {
    let s0 = r0.wrapping_sub(h1 << 32u32);
    let s1 = h1.wrapping_add(r1.wrapping_sub(h2 << 32u32));
    let s2 = h2.wrapping_add(r2.wrapping_sub(h3 << 32u32));
    reduce_4limb(s0, s1, s2, h3)
}
macro_rules! pass4 {
    ($a:ident, $b:ident, $r:ident, $h:ident, $fa:expr, $fb:expr) => {{
        let mut pa = $a;
        let mut pb = $b;
        while pa.len() >= 4 && pb.len() >= 4 {
            let p = $fa(pa[0]).wrapping_mul($fb(pb[0]));
            $r = $r.wrapping_add(p);
            $h = $h.wrapping_add(p >> 32u32);
            let p = $fa(pa[1]).wrapping_mul($fb(pb[1]));
            $r = $r.wrapping_add(p);
            $h = $h.wrapping_add(p >> 32u32);
            let p = $fa(pa[2]).wrapping_mul($fb(pb[2]));
            $r = $r.wrapping_add(p);
            $h = $h.wrapping_add(p >> 32u32);
            let p = $fa(pa[3]).wrapping_mul($fb(pb[3]));
            $r = $r.wrapping_add(p);
            $h = $h.wrapping_add(p >> 32u32);
            pa = &pa[4..];
            pb = &pb[4..];
        }
        while !pa.is_empty() && !pb.is_empty() {
            let p = $fa(pa[0]).wrapping_mul($fb(pb[0]));
            $r = $r.wrapping_add(p);
            $h = $h.wrapping_add(p >> 32u32);
            pa = &pa[1..];
            pb = &pb[1..];
        }
    }};
}
#[inline(always)]
fn lo32(x: u64) -> u64 {
    x as u32 as u64
}
#[inline(always)]
fn hi32(x: u64) -> u64 {
    x >> 32u32
}
/// D0: the shipped four-pass kernel.
#[inline(never)]
pub fn dot_d0(a: &[u64], b: &[u64]) -> u64 {
    let (mut r0, mut h1, mut r1, mut h2, mut r2, mut h3) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    pass4!(a, b, r0, h1, lo32, lo32);
    pass4!(a, b, r1, h2, lo32, hi32);
    pass4!(a, b, r1, h2, hi32, lo32);
    pass4!(a, b, r2, h3, hi32, hi32);
    finish_4pass(r0, h1, r1, h2, r2, h3)
}
/// `c0 + c1 * 2^32 + c2 * 2^64 + k0 * 2^64 + k1 * 2^96 + k2 * 2^128 (mod P)`.
#[inline(always)]
fn finish3(c0: u64, c1: u64, c2: u64, k0: u64, k1: u64, k2: u64) -> u64 {
    let r1 = red_k(c0, c2);
    let r2 = reduce_lo_hi(c1 << 32u32, c1 >> 32u32);
    let pos = k0.wrapping_mul(EPS);
    let neg = k1.wrapping_add(k2 << 32u32);
    add0(add0(r1, r2), sub0(pos, neg))
}
macro_rules! acc {
    ($c:ident, $k:ident, $p:expr, $inc:expr) => {
        let p = $p;
        $c = $c.wrapping_add(p);
        if $c < p {
            $k = $k.wrapping_add($inc);
        }
    };
}
macro_rules! term1 {
    ($x:expr, $y:expr, $c0:ident, $c1:ident, $c2:ident, $k0:ident, $k1:ident, $k2:ident, $i0:expr, $i1:expr, $i2:expr) => {
        let a0 = lo32($x);
        let a1 = hi32($x);
        let b0 = lo32($y);
        let b1 = hi32($y);
        acc!($c0, $k0, a0.wrapping_mul(b0), $i0);
        acc!($c1, $k1, a0.wrapping_mul(b1), $i1);
        acc!($c1, $k1, a1.wrapping_mul(b0), $i1);
        acc!($c2, $k2, a1.wrapping_mul(b1), $i2);
    };
}
/// D1: one pass, three column accumulators, three unit wrap counters.
#[inline(never)]
pub fn dot_d1(a: &[u64], b: &[u64]) -> u64 {
    let (mut c0, mut c1, mut c2, mut k0, mut k1, mut k2) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut pa = a;
    let mut pb = b;
    while !pa.is_empty() && !pb.is_empty() {
        term1!(pa[0], pb[0], c0, c1, c2, k0, k1, k2, 1, 1, 1);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish3(c0, c1, c2, k0, k1, k2)
}
/// D2: one pass, one packed wrap counter with increments 2, 2^22, 2^44.
#[inline(never)]
pub fn dot_d2(a: &[u64], b: &[u64]) -> u64 {
    let (mut c0, mut c1, mut c2, mut k) = (0u64, 0u64, 0u64, 0u64);
    let mut pa = a;
    let mut pb = b;
    while !pa.is_empty() && !pb.is_empty() {
        term1!(pa[0], pb[0], c0, c1, c2, k, k, k, 1u64 << 44, 1u64 << 22, 2);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish3(c0, c1, c2, k >> 44u32, (k >> 22u32) & 0x3f_ffff, (k >> 1u32) & 0x1f_ffff)
}
/// D3: two passes (p00 and p11, then p01 and p10), unit counters.
#[inline(never)]
pub fn dot_d3(a: &[u64], b: &[u64]) -> u64 {
    let (mut c0, mut c1, mut c2, mut k0, mut k1, mut k2) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut pa = a;
    let mut pb = b;
    while !pa.is_empty() && !pb.is_empty() {
        acc!(c0, k0, lo32(pa[0]).wrapping_mul(lo32(pb[0])), 1);
        acc!(c2, k2, hi32(pa[0]).wrapping_mul(hi32(pb[0])), 1);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut pa = a;
    let mut pb = b;
    while !pa.is_empty() && !pb.is_empty() {
        acc!(c1, k1, lo32(pa[0]).wrapping_mul(hi32(pb[0])), 1);
        acc!(c1, k1, hi32(pa[0]).wrapping_mul(lo32(pb[0])), 1);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish3(c0, c1, c2, k0, k1, k2)
}
/// D4: two passes, packed counters with non-unit increments.
#[inline(never)]
pub fn dot_d4(a: &[u64], b: &[u64]) -> u64 {
    let (mut c0, mut c1, mut c2, mut k, mut k1) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut pa = a;
    let mut pb = b;
    while !pa.is_empty() && !pb.is_empty() {
        acc!(c0, k, lo32(pa[0]).wrapping_mul(lo32(pb[0])), 1u64 << 32);
        acc!(c2, k, hi32(pa[0]).wrapping_mul(hi32(pb[0])), 2);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut pa = a;
    let mut pb = b;
    while !pa.is_empty() && !pb.is_empty() {
        acc!(c1, k1, lo32(pa[0]).wrapping_mul(hi32(pb[0])), 2);
        acc!(c1, k1, hi32(pa[0]).wrapping_mul(lo32(pb[0])), 2);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish3(c0, c1, c2, k >> 32u32, k1 >> 1u32, (k & EPS) >> 1u32)
}
/// D5: one pass; the wrap increments are run-time values (always 1).
#[inline(never)]
pub fn dot_d5(a: &[u64], b: &[u64], one: u64) -> u64 {
    let (mut c0, mut c1, mut c2, mut k0, mut k1, mut k2) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut pa = a;
    let mut pb = b;
    while !pa.is_empty() && !pb.is_empty() {
        term1!(pa[0], pb[0], c0, c1, c2, k0, k1, k2, one, one, one);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish3(c0, c1, c2, k0, k1, k2)
}

// ---------------------------------------------------------------------------
// The crate's Ext5 operations, each in its own function for disassembly.
// ---------------------------------------------------------------------------
use solmath_fields::GoldilocksExt5;
#[inline(always)]
pub fn e5_mul(a: GoldilocksExt5, b: GoldilocksExt5) -> GoldilocksExt5 {
    a.mul(b)
}
#[inline(always)]
pub fn e5_square(a: GoldilocksExt5, _b: GoldilocksExt5) -> GoldilocksExt5 {
    a.square()
}
