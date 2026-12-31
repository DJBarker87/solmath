//! One kernel per opcode, called in a chain. The runner divides out the setup.
#![no_std]
#![feature(alloc_error_handler)]
#[alloc_error_handler] fn oom(_: Layout) -> ! { loop {} }
extern crate alloc;
use core::{alloc::{GlobalAlloc, Layout}, hint::black_box, panic::PanicInfo};
struct Bump;
const HEAP: usize = 0x3_0000_0000;
unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = HEAP as *mut usize;
        let mut cur = *p; if cur == 0 { cur = HEAP + 32 * 1024; }
        cur = cur.saturating_sub(l.size()) & !(l.align() - 1);
        if cur < HEAP + 8 { return core::ptr::null_mut(); }
        *p = cur; cur as *mut u8
    }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}
#[global_allocator] static A: Bump = Bump;
#[panic_handler] fn panic(_: &PanicInfo) -> ! { loop {} }

macro_rules! chain { ($n:expr, $x:ident, $e:expr) => {{ for _ in 0..$n { $x=$e;$x=$e;$x=$e;$x=$e;$x=$e;$x=$e;$x=$e;$x=$e; } black_box($x); }} }

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    // no accounts: [0u64 count][u64 len][data]
    let d = input.add(16);
    let op = *d; let n = *d.add(1) as u32;
    let w = |i: usize| (d.add(8 + 4*i) as *const u32).read_unaligned();
    use solmath_fields::*;
    match op {
        1 => { let mut x = M31::reduce(w(0) as u64); let y = M31::reduce(w(1) as u64); chain!(n, x, x.mul(y)); }
        2 => { let v=|i| M31::reduce(w(i) as u64); let mut x = Qm31::new(v(0),v(1),v(2),v(3)); let y = Qm31::new(v(4),v(5),v(6),v(7)); chain!(n, x, x.mul(y)); }
        3 => { let mut x = Quintic([w(0),w(1),w(2),w(3),w(4)]); let y = Quintic([w(5),w(6),w(7),w(8),w(9)]); chain!(n, x, x.mul(y)); }
        4 => { let mut s: [M31;24] = core::array::from_fn(|i| M31::reduce(w(i) as u64)); for _ in 0..n { poseidon2::permute(&mut s); } black_box(s); }
        5 => { let mut x = Decic::new(Quintic([w(0),w(1),w(2),w(3),w(4)]),Quintic([w(5),w(6),w(7),w(8),w(9)])); let y = x; chain!(n, x, x.mul(y)); }
        21 => { use p3_field::PrimeCharacteristicRing; use p3_mersenne_31::Mersenne31; let mut x = Mersenne31::from_u32(w(0)); let y = Mersenne31::from_u32(w(1)); chain!(n, x, x*y); }
        24 => { use p3_field::PrimeCharacteristicRing; use p3_symmetric::Permutation; use p3_mersenne_31::*; let p = default_mersenne31_poseidon2_24(); let mut s: [Mersenne31;24] = core::array::from_fn(|i| Mersenne31::from_u32(w(i))); for _ in 0..n { p.permute_mut(&mut s); } black_box(s); }
        _ => return 1,
    }
    0
}
