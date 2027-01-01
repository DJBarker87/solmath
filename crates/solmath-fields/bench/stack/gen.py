#!/usr/bin/env python3
"""Writes src/lib.rs: one non-inlined probe per public function."""
import os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
probes = []
def P(name, body):
    probes.append((name, body))
for T, ext, mod in [("M31", "Qm31", None), ("BabyBear", "BabyBearExt4", "baby_bear"), ("KoalaBear", "KoalaBearExt4", "koala_bear")]:
    t = T.lower()
    P(f"{t}_add", f"let a={T}::reduce(rd(i,0)); let b={T}::reduce(rd(i,1)); wr(o, a.add(b).get() as u64)")
    P(f"{t}_sub", f"let a={T}::reduce(rd(i,0)); let b={T}::reduce(rd(i,1)); wr(o, a.sub(b).get() as u64)")
    P(f"{t}_neg", f"let a={T}::reduce(rd(i,0)); wr(o, a.neg().get() as u64)")
    P(f"{t}_mul", f"let a={T}::reduce(rd(i,0)); let b={T}::reduce(rd(i,1)); wr(o, a.mul(b).get() as u64)")
    P(f"{t}_square", f"let a={T}::reduce(rd(i,0)); wr(o, a.square().get() as u64)")
    P(f"{t}_reduce", f"wr(o, {T}::reduce(rd(i,0)).get() as u64)")
    P(f"{t}_new", f"wr(o, {T}::new(rd(i,0) as u32).map(|x| x.get()).unwrap_or(0) as u64)")
    P(f"{t}_try_inv", f"let a={T}::reduce(rd(i,0)); wr(o, a.try_inv().map(|x| x.get()).unwrap_or(0) as u64)")
    P(f"{t}_from_le_bytes", f"wr(o, {T}::from_le_bytes((rd(i,0) as u32).to_le_bytes()).map(|x| x.get()).unwrap_or(0) as u64)")
    P(f"{t}_to_le_bytes", f"let a={T}::reduce(rd(i,0)); wr(o, u32::from_le_bytes(a.to_le_bytes()) as u64)")
    P(f"{t}_dot_product", f"let a:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k))); let b:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k+8))); wr(o, {T}::dot_product(&a, &b).get() as u64)")
    P(f"{t}_eval_poly", f"let c:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k))); wr(o, {T}::eval_poly(&c, {T}::reduce(rd(i,8))).get() as u64)")
    if mod:
        P(f"{t}_to_monty", f"let a={T}::reduce(rd(i,0)); wr(o, a.to_monty() as u64)")
        P(f"{t}_from_monty", f"wr(o, {T}::from_monty(rd(i,0) as u32).map(|x| x.get()).unwrap_or(0) as u64)")
        P(f"{t}_batch_inv", f"let mut a:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k)|1)); let mut s=[{T}::ZERO;8]; let ok={T}::batch_inv(&mut a, &mut s); wr(o, (a[0].get() as u64) ^ (ok as u64))")
        P(f"{t}_batch_inv_into", f"let a:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k)|1)); let mut s=[{T}::ZERO;8]; let ok={T}::batch_inv_into(&a, &mut s); wr(o, (s[0].get() as u64) ^ (ok as u64))")
    else:
        P(f"{t}_sum", f"let a:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k))); wr(o, {T}::sum(&a).get() as u64)")
        P(f"{t}_batch_inv", f"let mut a:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k)|1)); let mut s=[{T}::ZERO;8]; let ok={T}::batch_inv(&mut a, &mut s); wr(o, (a[0].get() as u64) ^ (ok as u64))")
        P(f"{t}_batch_inv_into", f"let a:[{T};8]=core::array::from_fn(|k| {T}::reduce(rd(i,k)|1)); let mut s=[{T}::ZERO;8]; let ok={T}::batch_inv_into(&a, &mut s); wr(o, (s[0].get() as u64) ^ (ok as u64))")
    e = ext.lower()
    mk = lambda k: f"{ext}::new({T}::reduce(rd(i,{k})),{T}::reduce(rd(i,{k+1})),{T}::reduce(rd(i,{k+2})),{T}::reduce(rd(i,{k+3})))"
    out = "wr(o, {x}.coords()[0].get() as u64 ^ {x}.coords()[3].get() as u64)"
    ops = [("add", f"{mk(0)}.add({mk(4)})"), ("sub", f"{mk(0)}.sub({mk(4)})"), ("neg", f"{mk(0)}.neg()"), ("mul", f"{mk(0)}.mul({mk(4)})"),
           ("square", f"{mk(0)}.square()"), ("try_inv", f"{mk(0)}.try_inv().unwrap_or({ext}::ZERO)")]
    if mod:
        ops += [("mul_base", f"{mk(0)}.mul_base({T}::reduce(rd(i,4)))")]
    else:
        ops += [("mul_m31", f"{mk(0)}.mul_m31(M31::reduce(rd(i,4)))")]
    for op, expr in ops:
        P(f"{e}_{op}", f"let x={expr}; " + out.format(x="x"))
    if mod:
        P(f"{e}_dot_base", f"let a:[{ext};4]=core::array::from_fn(|k| {ext}::new({T}::reduce(rd(i,k)),{T}::reduce(rd(i,k+1)),{T}::reduce(rd(i,k+2)),{T}::reduce(rd(i,k+3)))); let b:[{T};4]=core::array::from_fn(|k| {T}::reduce(rd(i,k+8))); let x={ext}::dot_base(&a, &b); " + out.format(x="x"))
        P(f"{e}_dot_product", f"let a:[{ext};4]=core::array::from_fn(|k| {ext}::new({T}::reduce(rd(i,k)),{T}::reduce(rd(i,k+1)),{T}::reduce(rd(i,k+2)),{T}::reduce(rd(i,k+3)))); let b:[{ext};4]=core::array::from_fn(|k| {ext}::new({T}::reduce(rd(i,k+4)),{T}::reduce(rd(i,k+5)),{T}::reduce(rd(i,k+6)),{T}::reduce(rd(i,k+7)))); let x={ext}::dot_product(&a, &b); " + out.format(x="x"))
        P(f"{e}_batch_inv", f"let mut a:[{ext};4]=core::array::from_fn(|k| {ext}::new({T}::reduce(rd(i,k)|1),{T}::reduce(rd(i,k+1)),{T}::reduce(rd(i,k+2)),{T}::reduce(rd(i,k+3)))); let mut s=[{ext}::ZERO;4]; let ok={ext}::batch_inv(&mut a, &mut s); wr(o, (a[0].coords()[0].get() as u64) ^ (ok as u64))")
        P(f"{e}_batch_inv_into", f"let a:[{ext};4]=core::array::from_fn(|k| {ext}::new({T}::reduce(rd(i,k)|1),{T}::reduce(rd(i,k+1)),{T}::reduce(rd(i,k+2)),{T}::reduce(rd(i,k+3)))); let mut s=[{ext}::ZERO;4]; let ok={ext}::batch_inv_into(&a, &mut s); wr(o, (s[0].coords()[0].get() as u64) ^ (ok as u64))")
        P(f"{e}_eval_poly", f"let c:[{ext};4]=core::array::from_fn(|k| {ext}::new({T}::reduce(rd(i,k)),{T}::reduce(rd(i,k+1)),{T}::reduce(rd(i,k+2)),{T}::reduce(rd(i,k+3)))); let x={ext}::eval_poly(&c, {mk(4)}); " + out.format(x="x"))
        P(f"{e}wide_mul", f"let a={ext}Wide::from_ext4({mk(0)}); let b={ext}Wide::from_ext4({mk(4)}); let x=a.mul(b).coords(); wr(o, x[0] ^ x[3])")
    P(f"{e}_from_le_bytes", f"let mut b=[0u8;16]; for k in 0..16 {{ b[k]=rd(i,k) as u8; }} let x={ext}::from_le_bytes(&b).unwrap_or({ext}::ZERO); " + out.format(x="x"))
    P(f"{e}_to_le_bytes", f"let b={mk(0)}.to_le_bytes(); wr(o, b[0] as u64 ^ b[15] as u64)")
q = lambda k: f"Quintic::from_limbs([rd(i,{k}) as u32 & 0x3fffffff,rd(i,{k+1}) as u32 & 0x3fffffff,rd(i,{k+2}) as u32 & 0x3fffffff,rd(i,{k+3}) as u32 & 0x3fffffff,rd(i,{k+4}) as u32 & 0x3fffffff]).unwrap_or(Quintic::ZERO)"
for op, expr in [("add", f"{q(0)}.add({q(5)})"), ("sub", f"{q(0)}.sub({q(5)})"), ("mul", f"{q(0)}.mul({q(5)})"), ("square", f"{q(0)}.square()"),
                 ("mul_m31", f"{q(0)}.mul_m31(M31::reduce(rd(i,5)))"), ("try_inv", f"{q(0)}.try_inv().unwrap_or(Quintic::ZERO)"), ("pow", f"{q(0)}.pow(rd(i,5))")]:
    P(f"quintic_{op}", f"let x={expr}.to_limbs(); wr(o, x[0] as u64 ^ x[4] as u64)")
P("quintic_from_le_bytes", "let mut b=[0u8;20]; for k in 0..20 { b[k]=rd(i,k) as u8; } let x=Quintic::from_le_bytes(&b).unwrap_or(Quintic::ZERO).to_limbs(); wr(o, x[0] as u64)")
P("quintic_to_le_bytes", f"let b={q(0)}.to_le_bytes(); wr(o, b[0] as u64 ^ b[19] as u64)")
d = lambda k: f"Decic::new({q(k)},{q(k+5)})"
for op, expr in [("add", f"{d(0)}.add({d(10)})"), ("sub", f"{d(0)}.sub({d(10)})"), ("mul", f"{d(0)}.mul({d(10)})"), ("square", f"{d(0)}.square()"),
                 ("try_inv", f"{d(0)}.try_inv().unwrap_or(Decic::ZERO)")]:
    P(f"decic_{op}", f"let x={expr}; let b=x.to_le_bytes(); wr(o, b[0] as u64 ^ b[39] as u64)")
P("decic_from_le_bytes", "let mut b=[0u8;40]; for k in 0..40 { b[k]=rd(i,k) as u8; } let x=Decic::from_le_bytes(&b).unwrap_or(Decic::ZERO); wr(o, x.to_le_bytes()[0] as u64)")
P("decic_to_le_bytes", f"let b={d(0)}.to_le_bytes(); wr(o, b[0] as u64 ^ b[39] as u64)")
for prefix, T, E5, E10 in [
    ("bb", "BabyBear", "BabyBearExt5", "BabyBearExt10"),
    ("kb", "KoalaBear", "KoalaBearExt5", "KoalaBearExt10"),
]:
    q5 = lambda k, E5=E5: f"{E5}::from_limbs([rd(i,{k}) as u32 & 0x3fffffff,rd(i,{k+1}) as u32 & 0x3fffffff,rd(i,{k+2}) as u32 & 0x3fffffff,rd(i,{k+3}) as u32 & 0x3fffffff,rd(i,{k+4}) as u32 & 0x3fffffff]).unwrap_or({E5}::ZERO)"
    for op, expr in [
        ("add", f"{q5(0)}.add({q5(5)})"),
        ("sub", f"{q5(0)}.sub({q5(5)})"),
        ("mul", f"{q5(0)}.mul({q5(5)})"),
        ("square", f"{q5(0)}.square()"),
        ("mul_base", f"{q5(0)}.mul_base({T}::reduce(rd(i,5)))"),
        ("frobenius", f"{q5(0)}.frobenius()"),
        ("try_inv", f"{q5(0)}.try_inv().unwrap_or({E5}::ZERO)"),
        ("pow", f"{q5(0)}.pow(rd(i,5))"),
    ]:
        P(f"{prefix}5_{op}", f"let x={expr}.to_limbs(); wr(o, x[0] as u64 ^ x[4] as u64)")
    P(f"{prefix}5_dot_base", f"let a:[{E5};4]=core::array::from_fn(|k| {E5}::from_limbs([rd(i,k) as u32 & 0x3fffffff,rd(i,k+1) as u32 & 0x3fffffff,rd(i,k+2) as u32 & 0x3fffffff,rd(i,k+3) as u32 & 0x3fffffff,rd(i,k+4) as u32 & 0x3fffffff]).unwrap_or({E5}::ZERO)); let b:[{T};4]=core::array::from_fn(|k| {T}::reduce(rd(i,k+8))); let x={E5}::dot_base(&a,&b).to_limbs(); wr(o, x[0] as u64 ^ x[4] as u64)")
    P(f"{prefix}5_dot_product", f"let a:[{E5};4]=core::array::from_fn(|k| {E5}::from_limbs([rd(i,k) as u32 & 0x3fffffff,rd(i,k+1) as u32 & 0x3fffffff,rd(i,k+2) as u32 & 0x3fffffff,rd(i,k+3) as u32 & 0x3fffffff,rd(i,k+4) as u32 & 0x3fffffff]).unwrap_or({E5}::ZERO)); let b:[{E5};4]=core::array::from_fn(|k| {E5}::from_limbs([rd(i,k+4) as u32 & 0x3fffffff,rd(i,k+5) as u32 & 0x3fffffff,rd(i,k+6) as u32 & 0x3fffffff,rd(i,k+7) as u32 & 0x3fffffff,rd(i,k+8) as u32 & 0x3fffffff]).unwrap_or({E5}::ZERO)); let x={E5}::dot_product(&a,&b).to_limbs(); wr(o, x[0] as u64 ^ x[4] as u64)")
    P(f"{prefix}5_batch_inv", f"let mut a:[{E5};4]=core::array::from_fn(|k| {E5}::from_limbs([(rd(i,k) as u32 & 0x3fffffff)|1,rd(i,k+1) as u32 & 0x3fffffff,rd(i,k+2) as u32 & 0x3fffffff,rd(i,k+3) as u32 & 0x3fffffff,rd(i,k+4) as u32 & 0x3fffffff]).unwrap_or({E5}::ONE)); let mut s=[{E5}::ZERO;4]; let ok={E5}::batch_inv(&mut a,&mut s); wr(o, (a[0].to_limbs()[0] as u64)^(ok as u64))")
    P(f"{prefix}5_batch_inv_into", f"let a:[{E5};4]=core::array::from_fn(|k| {E5}::from_limbs([(rd(i,k) as u32 & 0x3fffffff)|1,rd(i,k+1) as u32 & 0x3fffffff,rd(i,k+2) as u32 & 0x3fffffff,rd(i,k+3) as u32 & 0x3fffffff,rd(i,k+4) as u32 & 0x3fffffff]).unwrap_or({E5}::ONE)); let mut s=[{E5}::ZERO;4]; let ok={E5}::batch_inv_into(&a,&mut s); wr(o, (s[0].to_limbs()[0] as u64)^(ok as u64))")
    P(f"{prefix}5_eval_poly", f"let c:[{E5};4]=core::array::from_fn(|k| {E5}::from_limbs([rd(i,k) as u32 & 0x3fffffff,rd(i,k+1) as u32 & 0x3fffffff,rd(i,k+2) as u32 & 0x3fffffff,rd(i,k+3) as u32 & 0x3fffffff,rd(i,k+4) as u32 & 0x3fffffff]).unwrap_or({E5}::ZERO)); let x={E5}::eval_poly(&c,{q5(4)}).to_limbs(); wr(o, x[0] as u64 ^ x[4] as u64)")
    P(f"{prefix}5_from_le_bytes", f"let mut b=[0u8;20]; for k in 0..20 {{ b[k]=rd(i,k) as u8; }} let x={E5}::from_le_bytes(&b).unwrap_or({E5}::ZERO).to_limbs(); wr(o, x[0] as u64)")
    P(f"{prefix}5_to_le_bytes", f"let b={q5(0)}.to_le_bytes(); wr(o, b[0] as u64 ^ b[19] as u64)")
    d10 = lambda k, E10=E10, q5=q5: f"{E10}::new({q5(k)},{q5(k+5)})"
    for op, expr in [
        ("add", f"{d10(0)}.add({d10(10)})"),
        ("sub", f"{d10(0)}.sub({d10(10)})"),
        ("mul", f"{d10(0)}.mul({d10(10)})"),
        ("square", f"{d10(0)}.square()"),
        ("mul_base", f"{d10(0)}.mul_base({T}::reduce(rd(i,10)))"),
        ("mul_f", f"{d10(0)}.mul_f({q5(10)})"),
        ("try_inv", f"{d10(0)}.try_inv().unwrap_or({E10}::ZERO)"),
    ]:
        P(f"{prefix}10_{op}", f"let x={expr}; let b=x.to_le_bytes(); wr(o, b[0] as u64 ^ b[39] as u64)")
    P(f"{prefix}10_from_le_bytes", f"let mut b=[0u8;40]; for k in 0..40 {{ b[k]=rd(i,k) as u8; }} let x={E10}::from_le_bytes(&b).unwrap_or({E10}::ZERO); wr(o, x.to_le_bytes()[0] as u64)")
    P(f"{prefix}10_to_le_bytes", f"let b={d10(0)}.to_le_bytes(); wr(o, b[0] as u64 ^ b[39] as u64)")
    P(f"{prefix}10_batch_inv", f"let mut a:[{E10};4]=core::array::from_fn(|k| {E10}::new({E5}::from_limbs([(rd(i,k) as u32 & 0x3fffffff)|1,0,0,0,0]).unwrap_or({E5}::ONE), {E5}::ZERO)); let mut s=[{E10}::ZERO;4]; let ok={E10}::batch_inv(&mut a,&mut s); wr(o, (a[0].lo().to_limbs()[0] as u64)^(ok as u64))")
    P(f"{prefix}10_batch_inv_into", f"let a:[{E10};4]=core::array::from_fn(|k| {E10}::new({E5}::from_limbs([(rd(i,k) as u32 & 0x3fffffff)|1,0,0,0,0]).unwrap_or({E5}::ONE), {E5}::ZERO)); let mut s=[{E10}::ZERO;4]; let ok={E10}::batch_inv_into(&a,&mut s); wr(o, (s[0].lo().to_limbs()[0] as u64)^(ok as u64))")
# Goldilocks base, Ext2, Ext5
P("goldilocks_add", "let a=Goldilocks::reduce(rd(i,0)); let b=Goldilocks::reduce(rd(i,1)); wr(o, a.add(b).get())")
P("goldilocks_sub", "let a=Goldilocks::reduce(rd(i,0)); let b=Goldilocks::reduce(rd(i,1)); wr(o, a.sub(b).get())")
P("goldilocks_neg", "let a=Goldilocks::reduce(rd(i,0)); wr(o, a.neg().get())")
P("goldilocks_mul", "let a=Goldilocks::reduce(rd(i,0)); let b=Goldilocks::reduce(rd(i,1)); wr(o, a.mul(b).get())")
P("goldilocks_square", "let a=Goldilocks::reduce(rd(i,0)); wr(o, a.square().get())")
P("goldilocks_reduce", "wr(o, Goldilocks::reduce(rd(i,0)).get())")
P("goldilocks_new", "wr(o, Goldilocks::new(rd(i,0)).map(|x| x.get()).unwrap_or(0))")
P("goldilocks_pow", "let a=Goldilocks::reduce(rd(i,0)); wr(o, a.pow(rd(i,1)).get())")
P("goldilocks_try_inv", "let a=Goldilocks::reduce(rd(i,0)); wr(o, a.try_inv().map(|x| x.get()).unwrap_or(0))")
P("goldilocks_try_inv_vartime", "let a=Goldilocks::reduce(rd(i,0)); wr(o, a.try_inv_vartime().map(|x| x.get()).unwrap_or(0))")
P("goldilocks_from_le_bytes", "wr(o, Goldilocks::from_le_bytes(rd(i,0).to_le_bytes()).map(|x| x.get()).unwrap_or(0))")
P("goldilocks_to_le_bytes", "let a=Goldilocks::reduce(rd(i,0)); wr(o, u64::from_le_bytes(a.to_le_bytes()))")
P("goldilocks_sum", "let a:[Goldilocks;8]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k))); wr(o, Goldilocks::sum(&a).get())")
P("goldilocks_dot_product", "let a:[Goldilocks;8]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k))); let b:[Goldilocks;8]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k+8))); wr(o, Goldilocks::dot_product(&a, &b).get())")
P("goldilocks_eval_poly", "let c:[Goldilocks;8]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k))); wr(o, Goldilocks::eval_poly(&c, Goldilocks::reduce(rd(i,8))).get())")
P("goldilocks_batch_inv", "let mut a:[Goldilocks;8]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k)|1)); let mut s=[Goldilocks::ZERO;8]; let ok=Goldilocks::batch_inv(&mut a, &mut s); wr(o, a[0].get() ^ (ok as u64))")
P("goldilocks_batch_inv_vartime", "let mut a:[Goldilocks;8]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k)|1)); let mut s=[Goldilocks::ZERO;8]; let ok=Goldilocks::batch_inv_vartime(&mut a, &mut s); wr(o, a[0].get() ^ (ok as u64))")
P("goldilocks_batch_inv_into", "let a:[Goldilocks;8]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k)|1)); let mut s=[Goldilocks::ZERO;8]; let ok=Goldilocks::batch_inv_into(&a, &mut s); wr(o, s[0].get() ^ (ok as u64))")
g2 = lambda k: f"GoldilocksExt2::new(Goldilocks::reduce(rd(i,{k})),Goldilocks::reduce(rd(i,{k+1})))"
for op, expr in [("add", f"{g2(0)}.add({g2(2)})"), ("sub", f"{g2(0)}.sub({g2(2)})"), ("neg", f"{g2(0)}.neg()"),
                 ("mul", f"{g2(0)}.mul({g2(2)})"), ("square", f"{g2(0)}.square()"), ("mul_base", f"{g2(0)}.mul_base(Goldilocks::reduce(rd(i,2)))"),
                 ("try_inv", f"{g2(0)}.try_inv().unwrap_or(GoldilocksExt2::ZERO)"),
                 ("try_inv_vartime", f"{g2(0)}.try_inv_vartime().unwrap_or(GoldilocksExt2::ZERO)")]:
    P(f"goldilocksext2_{op}", f"let x={expr}; wr(o, x.coords()[0].get() ^ x.coords()[1].get())")
P("goldilocksext2_dot_base", "let a:[GoldilocksExt2;4]=core::array::from_fn(|k| GoldilocksExt2::new(Goldilocks::reduce(rd(i,k)),Goldilocks::reduce(rd(i,k+1)))); let b:[Goldilocks;4]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k+8))); let x=GoldilocksExt2::dot_base(&a, &b); wr(o, x.coords()[0].get() ^ x.coords()[1].get())")
P("goldilocksext2_dot_product", "let a:[GoldilocksExt2;4]=core::array::from_fn(|k| GoldilocksExt2::new(Goldilocks::reduce(rd(i,k)),Goldilocks::reduce(rd(i,k+1)))); let b:[GoldilocksExt2;4]=core::array::from_fn(|k| GoldilocksExt2::new(Goldilocks::reduce(rd(i,k+4)),Goldilocks::reduce(rd(i,k+5)))); let x=GoldilocksExt2::dot_product(&a, &b); wr(o, x.coords()[0].get() ^ x.coords()[1].get())")
P("goldilocksext2_batch_inv", "let mut a:[GoldilocksExt2;4]=core::array::from_fn(|k| GoldilocksExt2::new(Goldilocks::reduce(rd(i,k)|1),Goldilocks::reduce(rd(i,k+1)))); let mut s=[GoldilocksExt2::ZERO;4]; let ok=GoldilocksExt2::batch_inv(&mut a, &mut s); wr(o, a[0].coords()[0].get() ^ (ok as u64))")
P("goldilocksext2_batch_inv_vartime", "let mut a:[GoldilocksExt2;4]=core::array::from_fn(|k| GoldilocksExt2::new(Goldilocks::reduce(rd(i,k)|1),Goldilocks::reduce(rd(i,k+1)))); let mut s=[GoldilocksExt2::ZERO;4]; let ok=GoldilocksExt2::batch_inv_vartime(&mut a, &mut s); wr(o, a[0].coords()[0].get() ^ (ok as u64))")
P("goldilocksext2_batch_inv_into", "let a:[GoldilocksExt2;4]=core::array::from_fn(|k| GoldilocksExt2::new(Goldilocks::reduce(rd(i,k)|1),Goldilocks::reduce(rd(i,k+1)))); let mut s=[GoldilocksExt2::ZERO;4]; let ok=GoldilocksExt2::batch_inv_into(&a, &mut s); wr(o, s[0].coords()[0].get() ^ (ok as u64))")
P("goldilocksext2_eval_poly", f"let c:[GoldilocksExt2;4]=core::array::from_fn(|k| GoldilocksExt2::new(Goldilocks::reduce(rd(i,k)),Goldilocks::reduce(rd(i,k+1)))); let x=GoldilocksExt2::eval_poly(&c, {g2(4)}); wr(o, x.coords()[0].get() ^ x.coords()[1].get())")
P("goldilocksext2_from_le_bytes", "let mut b=[0u8;16]; for k in 0..16 { b[k]=rd(i,k) as u8; } let x=GoldilocksExt2::from_le_bytes(&b).unwrap_or(GoldilocksExt2::ZERO); wr(o, x.coords()[0].get() ^ x.coords()[1].get())")
P("goldilocksext2_to_le_bytes", f"let b={g2(0)}.to_le_bytes(); wr(o, b[0] as u64 ^ b[15] as u64)")
g5 = lambda k: f"GoldilocksExt5::new(Goldilocks::reduce(rd(i,{k})),Goldilocks::reduce(rd(i,{k+1})),Goldilocks::reduce(rd(i,{k+2})),Goldilocks::reduce(rd(i,{k+3})),Goldilocks::reduce(rd(i,{k+4})))"
for op, expr in [("add", f"{g5(0)}.add({g5(5)})"), ("sub", f"{g5(0)}.sub({g5(5)})"), ("neg", f"{g5(0)}.neg()"),
                 ("mul", f"{g5(0)}.mul({g5(5)})"), ("square", f"{g5(0)}.square()"), ("mul_base", f"{g5(0)}.mul_base(Goldilocks::reduce(rd(i,5)))"),
                 ("try_inv", f"{g5(0)}.try_inv().unwrap_or(GoldilocksExt5::ZERO)"),
                 ("try_inv_vartime", f"{g5(0)}.try_inv_vartime().unwrap_or(GoldilocksExt5::ZERO)")]:
    P(f"goldilocksext5_{op}", f"let x={expr}; wr(o, x.coords()[0].get() ^ x.coords()[4].get())")
P("goldilocksext5_dot_base", "let a:[GoldilocksExt5;4]=core::array::from_fn(|k| GoldilocksExt5::new(Goldilocks::reduce(rd(i,k)),Goldilocks::reduce(rd(i,k+1)),Goldilocks::reduce(rd(i,k+2)),Goldilocks::reduce(rd(i,k+3)),Goldilocks::reduce(rd(i,k+4)))); let b:[Goldilocks;4]=core::array::from_fn(|k| Goldilocks::reduce(rd(i,k+8))); let x=GoldilocksExt5::dot_base(&a, &b); wr(o, x.coords()[0].get() ^ x.coords()[4].get())")
P("goldilocksext5_dot_product", "let a:[GoldilocksExt5;4]=core::array::from_fn(|k| GoldilocksExt5::new(Goldilocks::reduce(rd(i,k)),Goldilocks::reduce(rd(i,k+1)),Goldilocks::reduce(rd(i,k+2)),Goldilocks::reduce(rd(i,k+3)),Goldilocks::reduce(rd(i,k+4)))); let b:[GoldilocksExt5;4]=core::array::from_fn(|k| GoldilocksExt5::new(Goldilocks::reduce(rd(i,k+4)),Goldilocks::reduce(rd(i,k+5)),Goldilocks::reduce(rd(i,k+6)),Goldilocks::reduce(rd(i,k+7)),Goldilocks::reduce(rd(i,k+8)))); let x=GoldilocksExt5::dot_product(&a, &b); wr(o, x.coords()[0].get() ^ x.coords()[4].get())")
P("goldilocksext5_batch_inv", "let mut a:[GoldilocksExt5;4]=core::array::from_fn(|k| GoldilocksExt5::new(Goldilocks::reduce(rd(i,k)|1),Goldilocks::reduce(rd(i,k+1)),Goldilocks::reduce(rd(i,k+2)),Goldilocks::reduce(rd(i,k+3)),Goldilocks::reduce(rd(i,k+4)))); let mut s=[GoldilocksExt5::ZERO;4]; let ok=GoldilocksExt5::batch_inv(&mut a, &mut s); wr(o, a[0].coords()[0].get() ^ (ok as u64))")
P("goldilocksext5_batch_inv_vartime", "let mut a:[GoldilocksExt5;4]=core::array::from_fn(|k| GoldilocksExt5::new(Goldilocks::reduce(rd(i,k)|1),Goldilocks::reduce(rd(i,k+1)),Goldilocks::reduce(rd(i,k+2)),Goldilocks::reduce(rd(i,k+3)),Goldilocks::reduce(rd(i,k+4)))); let mut s=[GoldilocksExt5::ZERO;4]; let ok=GoldilocksExt5::batch_inv_vartime(&mut a, &mut s); wr(o, a[0].coords()[0].get() ^ (ok as u64))")
P("goldilocksext5_batch_inv_into", "let a:[GoldilocksExt5;4]=core::array::from_fn(|k| GoldilocksExt5::new(Goldilocks::reduce(rd(i,k)|1),Goldilocks::reduce(rd(i,k+1)),Goldilocks::reduce(rd(i,k+2)),Goldilocks::reduce(rd(i,k+3)),Goldilocks::reduce(rd(i,k+4)))); let mut s=[GoldilocksExt5::ZERO;4]; let ok=GoldilocksExt5::batch_inv_into(&a, &mut s); wr(o, s[0].coords()[0].get() ^ (ok as u64))")
P("goldilocksext5_eval_poly", f"let c:[GoldilocksExt5;4]=core::array::from_fn(|k| GoldilocksExt5::new(Goldilocks::reduce(rd(i,k)),Goldilocks::reduce(rd(i,k+1)),Goldilocks::reduce(rd(i,k+2)),Goldilocks::reduce(rd(i,k+3)),Goldilocks::reduce(rd(i,k+4)))); let x=GoldilocksExt5::eval_poly(&c, {g5(5)}); wr(o, x.coords()[0].get() ^ x.coords()[4].get())")
P("goldilocksext5_from_le_bytes", "let mut b=[0u8;40]; for k in 0..40 { b[k]=rd(i,k) as u8; } let x=GoldilocksExt5::from_le_bytes(&b).unwrap_or(GoldilocksExt5::ZERO); wr(o, x.coords()[0].get() ^ x.coords()[4].get())")
P("goldilocksext5_to_le_bytes", f"let b={g5(0)}.to_le_bytes(); wr(o, b[0] as u64 ^ b[39] as u64)")
for name, T, path, W, DG, dom in [("m31_w24", "M31", "solmath_hash::poseidon2::m31", 24, 10, True),
        ("babybear_w16", "BabyBear", "solmath_hash::poseidon2::baby_bear::w16", 16, 8, False),
        ("babybear_w24", "BabyBear", "solmath_hash::poseidon2::baby_bear::w24", 24, 8, True),
        ("koalabear_w16", "KoalaBear", "solmath_hash::poseidon2::koala_bear::w16", 16, 8, False),
        ("koalabear_w24", "KoalaBear", "solmath_hash::poseidon2::koala_bear::w24", 24, 8, True),
        ("goldilocks_w8", "Goldilocks", "solmath_hash::poseidon2::goldilocks::w8", 8, 4, False),
        ("goldilocks_w12", "Goldilocks", "solmath_hash::poseidon2::goldilocks::w12", 12, 4, True),
        ("goldilocks_w16", "Goldilocks", "solmath_hash::poseidon2::goldilocks::w16", 16, 4, True)]:
    P(f"p2_{name}_permute", f"let mut s:[{T};{W}]=core::array::from_fn(|k| {T}::reduce(rd(i,k))); {path}::permute(&mut s); wr(o, s[0].get() as u64)")
    P(f"p2_{name}_hash64", f"let v:[{T};64]=core::array::from_fn(|k| {T}::reduce(rd(i,k))); wr(o, {path}::hash({T}::ONE, &v)[0].get() as u64)")
    c = f"{path}::compress({T}::ONE, &l, &r)" if dom else f"{path}::compress(&l, &r)"
    P(f"p2_{name}_compress", f"let l:[{T};{DG}]=core::array::from_fn(|k| {T}::reduce(rd(i,k))); let r:[{T};{DG}]=core::array::from_fn(|k| {T}::reduce(rd(i,k+{DG}))); wr(o, {c}[0].get() as u64)")
    P(f"p2_{name}_merkle_verify", f"let l:[{T};{DG}]=core::array::from_fn(|k| {T}::reduce(rd(i,k))); let p:[[{T};{DG}];2]=[core::array::from_fn(|k| {T}::reduce(rd(i,k+1))), core::array::from_fn(|k| {T}::reduce(rd(i,k+2)))]; let r={path}::merkle::root_from_path(&l, 1, &p); wr(o, {path}::merkle::verify_path(&r, &l, 1, &p, 2) as u64)")
src = ['''//! One non-inlined probe per public function: the probe's stack frame is the
//! frame a caller needs for that function's inlined body (functions marked
//! `#[inline(never)]` in the crate keep their own frame and are listed too).
//! Generated by bench/stack/gen.py; do not edit.
#![no_std]
#![allow(clippy::all)]
use solmath_fields::*;
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
#[inline(always)]
fn rd(i: *const u64, k: usize) -> u64 {
    unsafe { i.add(k).read_unaligned() }
}
#[inline(always)]
fn wr(o: *mut u64, v: u64) {
    unsafe { o.write_unaligned(v) }
}
''']
for name, body in probes:
    src.append(f"#[no_mangle]\n#[inline(never)]\npub extern \"C\" fn probe_{name}(i: *const u64, o: *mut u64) {{\n    {body};\n}}\n")
src.append('''#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    let i = input.add(16) as *const u64;
    let o = input.add(16) as *mut u64;
    match *input.add(16) {
''')
for k, (name, _) in enumerate(probes):
    src.append(f"        {k} => probe_{name}(i, o),\n")
src.append("        _ => return 1,\n    }\n    0\n}\n")
open("src/lib.rs", "w").write("".join(src))
