//! Goldilocks optimisation candidates, one opcode each, measured with the
//! bench runner (`runner one ELF OP N`). Input format is the bench program's.
#![no_std]
#![allow(clippy::all)]
use core::{hint::black_box, panic::PanicInfo};

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

mod k;

macro_rules! chain {
    ($n:expr, $x:ident, $e:expr) => {{
        for _ in 0..$n {
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
        }
        let _ = black_box($x);
    }};
}
macro_rules! fib {
    ($n:expr, $x:ident, $y:ident, $e:expr) => {{
        for _ in 0..$n {
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
        }
        let _ = black_box(($x, $y));
    }};
}

pub struct In {
    d: *const u8,
}
impl In {
    #[inline(always)]
    fn w(&self, i: usize) -> u32 {
        unsafe { (self.d.add(8 + 4 * (i % 24)) as *const u32).read_unaligned() }
    }
    #[inline(always)]
    fn w64(&self, j: usize) -> u64 {
        let mut z = (self.w(2 * j) as u64) | ((self.w(2 * j + 1) as u64) << 32) ^ ((j as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        z ^= z >> 30;
        z = z.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z % k::P
    }
}

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    let d = input.add(16);
    let op0 = *d;
    let op: u16 = if op0 == 255 { u16::from_le_bytes([*d.add(2), *d.add(3)]) } else { op0 as u16 };
    let n = *d.add(1) as u32;
    let i = In { d };
    if run(op, n, &i) {
        0
    } else {
        1
    }
}

include!("ops.rs");
