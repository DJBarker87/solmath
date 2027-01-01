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
    if z >= P - 1 {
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
