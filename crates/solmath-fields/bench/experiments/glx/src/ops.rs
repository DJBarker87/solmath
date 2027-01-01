macro_rules! ops {
    ($( $op:literal $kind:ident $f:ident; )*) => {
        $( ops!(@def $kind $f); )*
        #[inline(never)]
        fn run(op: u16, n: u32, i: &In) -> bool {
            let x = i.w64(0);
            let y = i.w64(1);
            match op {
                $( $op => $f(n, x, y), )*
                _ => return false,
            }
            true
        }
    };
    (@def fib $f:ident) => {
        #[inline(never)]
        fn $f(n: u32, mut x: u64, mut y: u64) {
            fib!(n, x, y, k::$f(x, y))
        }
    };
    (@def chain $f:ident) => {
        #[inline(never)]
        fn $f(n: u32, mut x: u64, _y: u64) {
            chain!(n, x, k::$f(x))
        }
    };
}
ops! {
    1 fib mul0;
    2 chain sq0;
    3 chain sq1a;
    4 chain sq1b;
    5 chain sq1c;
    6 chain sq1d;
    7 chain sq1l;
    10 fib mul1a;
    11 fib mul1b;
    12 fib mul1c;
    13 fib mul1d;
    14 fib mul1l;
    20 chain sq1g;
    21 chain sq1h;
    22 fib mul1g;
    23 fib mul1h;
    24 fib mul3g;
    25 fib mul3h;
    26 chain sq1i;
    27 chain sq1j;
    28 chain sq1k;
    29 fib mul1i;
    30 fib mul1j;
    31 fib mul1k;
    32 chain sq1m;
    33 chain sq1n;
    34 fib mul1m;
    35 fib mul1n;
    36 chain sq1p;
    37 chain sq1q;
    38 fib mul1p;
    39 fib mul1q;
}
