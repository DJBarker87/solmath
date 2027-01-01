| key | operation | solmath-fields | solmath-fields (wide) | Plonky3 0.8.0 | Starkraft stark-field | sbpf-stark-preview (8a8839bb) | risc0-core 3.0.2 | Aspis Pool (vendored) | ed25519-pokos (7dfab6fd) | aten-constraints (a9401253) | zqash-core (ad3ab6f2) | audren-stark-core (9192e4a0) | zk9-withdraw-arith (848c8bee) |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `m31.add` | M31 add | 3.12 |  | 7.86 |  |  |  |  |  |  |  |  |  |
| `m31.sub` | M31 sub | 3.88 |  | 7.76 / 10.8 |  |  |  |  |  |  |  |  |  |
| `m31.neg` | M31 neg incl. black_box | 6.62 |  | 5.62 / 8.62 |  |  |  |  |  |  |  |  |  |
| `m31.mul` | M31 mul | 2.88 | 2.62 | 12.8 |  |  |  |  |  |  |  |  |  |
| `m31.square` | M31 square | 2.88 |  | 13.1 |  |  |  |  |  |  |  |  |  |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 |  |  |  | 11.2 / 12.2 |  |  |  |  |  |  |  |
| `m31.inv` | M31 inverse | 89.6 |  | 1,027 / 1,452 |  |  |  |  |  |  |  |  |  |
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.u32` | M31 get/new round trip | 5.62 |  | 18.6 |  |  |  |  |  |  |  |  |  |
| `qm31.add` | QM31 add | 16.1 |  | 33.8 / 37.2 |  | 55.0 / 54.5 |  |  |  | 29.1 / 41.9 |  |  |  |
| `qm31.sub` | QM31 sub | 14.9 / 15.0 |  | 44.7 / 52.9 |  |  |  |  |  | 26.2 / 51.0 |  |  |  |
| `qm31.neg` | QM31 neg incl. black_box | 18.6 / 18.9 |  |  |  |  |  |  |  | 27.0 / 38.5 |  |  |  |
| `qm31.mul` | QM31 mul | 79.4 / 78.9 |  | 314 / 378 |  | 605 |  |  |  | 281 / 379 |  |  |  |
| `qm31.square` | QM31 square | 44.0 |  | 241 / 273 |  |  |  |  |  | 244 / 347 |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |  |  |  |  |  |  |  |
| `qm31.inv` | QM31 inverse | 190 |  | 1,386 / 1,856 |  |  |  |  |  | 1,294 / 1,376 |  |  |  |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 139 / 140 |  |  |  |  |  |  |  |  |  |  |  |
| `qm31.mul_karatsuba9` | QM31 mul (mul_karatsuba9) |  |  |  |  | 461 |  |  |  |  |  |  |  |
| `quintic.add` | Quintic add | 18.8 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.sub` | Quintic sub | 23.8 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.mul` | Quintic mul | 124 / 126 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.square` | Quintic square | 66.6 / 68.1 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.mul_base` | Quintic mul by M31 | 11.9 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.inv` | Quintic inverse | 589 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 30.9 / 30.6 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.add` | Decic add | 40.0 / 40.2 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.sub` | Decic sub | 49.8 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.mul` | Decic mul | 508 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.square` | Decic square | 329 / 325 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.inv` | Decic inverse | 1,046 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.bytes` | Decic to/from_le_bytes round trip | 65.2 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.add` | BabyBear add | 3.12 |  | 6.36 / 9.36 | 5.88 / 6.88 |  | 6.36 |  |  |  |  |  | 5.88 |
| `bb.sub` | BabyBear sub | 3.88 |  | 8.02 | 6 / 7 |  |  |  |  |  |  |  | 5.88 |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 |  | 8.75 | 8.75 |  |  |  |  |  |  |  | 8.75 / 9.5 |
| `bb.mul` | BabyBear mul | 2.88 | 2.62 | 13.9 | 2.88 / 3 |  | 11.3 / 16.4 |  |  |  |  |  | 2.88 |
| `bb.square` | BabyBear square | 2.88 |  | 13.8 | 2.88 |  |  |  |  |  |  |  |  |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.inv` | BabyBear inverse | 88.6 |  | 970 / 1,322 | 463 |  | 933 / 1,238 |  |  |  |  |  | 529 |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.u32` | BabyBear get/new round trip | 5.62 |  | 16.6 | 5.62 |  |  |  |  |  |  |  | 5.62 |
| `bb.monty` | BabyBear to/from_monty round trip | 11.8 |  |  | 12.0 |  |  |  |  |  |  |  | 20.8 |
| `bb4.add` | BabyBear Ext4 add | 16.0 | 14.1 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 | 23.7 / 27.8 |  |  |  |  |  |  |
| `bb4.sub` | BabyBear Ext4 sub | 15.0 | 13.0 | 44.7 | 26.9 / 28.3 |  |  |  |  |  |  |  |  |
| `bb4.mul` | BabyBear Ext4 mul | 68.5 | 67.5 / 68.5 | 182 / 244 | 71.8 | 983 | 332 / 403 |  |  |  |  |  |  |
| `bb4.square` | BabyBear Ext4 square | 38.8 | 37.8 | 144 / 173 | 46.9 / 47.4 |  |  |  |  |  |  |  |  |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 | 8.62 |  |  |  |  |  |  |  |  |  |  |
| `bb4.inv` | BabyBear Ext4 inverse | 171 |  | 1,358 / 1,848 | 649 / 788 |  | 1,326 / 1,712 |  |  |  |  |  |  |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 23.0 |  |  | 122 |  |  |  |  |  |  |  |  |
| `bb4.mul_schoolbook` | BabyBear Ext4 mul (mul_schoolbook) |  |  |  |  | 1,563 |  |  |  |  |  |  |  |
| `kb.add` | KoalaBear add | 3.12 |  | 6.2 / 9.2 |  |  |  |  |  |  |  | 4.89 |  |
| `kb.sub` | KoalaBear sub | 3.88 |  | 8.18 |  |  |  |  |  |  |  | 5.87 |  |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 |  | 8.75 |  |  |  |  |  |  |  | 8.75 |  |
| `kb.mul` | KoalaBear mul | 2.88 | 2.62 | 13.9 |  |  |  |  |  |  | 2.62 | 10.9 |  |
| `kb.square` | KoalaBear square | 2.88 |  | 13.8 |  |  |  |  |  |  |  | 11.1 |  |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |  |  |  |  | 2.88 |  |
| `kb.inv` | KoalaBear inverse | 88.6 |  | 1,038 / 1,468 |  |  |  |  |  |  | 371 / 311 | 385 |  |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.u32` | KoalaBear get/new round trip | 5.62 |  | 16.6 |  |  |  |  |  |  |  | 5.62 |  |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.8 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.add` | KoalaBear Ext4 add | 16.0 | 14.1 | 28.0 / 46.6 |  |  |  |  | 18.0 / 37.0 |  |  | 27.0 |  |
| `kb4.sub` | KoalaBear Ext4 sub | 15.0 | 13.0 | 44.7 |  |  |  |  | 17.1 / 14.9 |  |  | 26.5 |  |
| `kb4.mul` | KoalaBear Ext4 mul | 68.5 | 67.5 / 68.0 | 182 / 244 |  |  |  |  | 67.5 / 79.8 |  |  | 145 |  |
| `kb4.square` | KoalaBear Ext4 square | 38.8 | 37.8 | 144 / 173 |  |  |  |  |  |  |  | 103 |  |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 | 8.62 |  |  |  |  |  | 8.88 / 8.62 |  |  | 42.6 |  |
| `kb4.inv` | KoalaBear Ext4 inverse | 170 |  | 1,359 / 1,853 |  |  |  |  |  |  |  | 754 |  |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 23.0 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 8,575 |  | 35,281 / 37,811 |  |  |  | 29,826 / 33,184 |  |  |  |  |  |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 8,749 |  | 35,333 / 37,863 |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 17,454 |  | 70,674 / 75,734 |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 43,977 |  | 176,690 / 189,340 |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 8,614 |  | 35,379 / 37,909 |  |  |  | 29,876 / 33,234 |  |  |  |  |  |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 172,592 |  | 707,592 / 758,232 |  |  |  | 597,611 / 664,771 |  |  |  |  |  |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 17,692 |  | 71,153 / 76,213 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 4,624 |  | 19,292 / 20,960 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.hash8` | BabyBear width 16 hash of 8 elements | 4,785 |  | 19,354 / 21,021 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.hash16` | BabyBear width 16 hash of 16 elements | 9,539 |  | 38,689 / 42,023 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.hash64` | BabyBear width 16 hash of 64 elements | 38,063 |  | 154,638 / 167,968 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 4,654 |  | 19,346 / 21,011 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 93,246 |  | 386,698 / 420,001 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.pair32` | BabyBear width 16 hash of two 32-byte values | 14,395 |  | 58,277 / 63,273 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 8,224 |  | 36,607 / 40,316 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.hash8` | BabyBear width 24 hash of 8 elements | 8,398 |  | 36,700 / 40,411 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.hash16` | BabyBear width 24 hash of 16 elements | 8,533 |  | 36,747 / 40,456 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.hash64` | BabyBear width 24 hash of 64 elements | 34,003 |  | 146,869 / 161,713 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 8,259 |  | 36,692 / 40,398 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 165,363 |  | 734,321 / 808,514 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.pair32` | BabyBear width 24 hash of two 32-byte values | 16,990 |  | 73,622 / 81,048 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 4,823 |  | 18,115 / 20,750 |  |  |  |  |  |  | 6,854 / 10,756 |  |  |
| `p2.kbw16.hash8` | KoalaBear width 16 hash of 8 elements | 4,984 |  | 18,213 / 20,842 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.hash16` | KoalaBear width 16 hash of 16 elements | 9,937 |  | 36,377 / 41,644 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.hash64` | KoalaBear width 16 hash of 64 elements | 39,655 |  | 145,408 / 166,456 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 4,853 |  | 18,172 / 20,809 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 97,253 |  | 363,410 / 416,065 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.pair32` | KoalaBear width 16 hash of two 32-byte values | 14,992 |  | 54,885 / 62,779 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 7,680 |  | 31,747 / 35,772 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.hash8` | KoalaBear width 24 hash of 8 elements | 7,854 |  | 31,832 / 35,866 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.hash16` | KoalaBear width 24 hash of 16 elements | 7,989 |  | 31,902 / 35,931 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.hash64` | KoalaBear width 24 hash of 64 elements | 31,827 |  | 127,458 / 143,584 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 7,715 |  | 31,844 / 35,876 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 154,486 |  | 637,492 / 718,157 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.pair32` | KoalaBear width 24 hash of two 32-byte values | 15,902 |  | 63,997 / 72,062 |  |  |  |  |  |  |  |  |  |
| `ip.m31` | M31 1,000-term inner product | 11,030 |  | 26,250 |  |  |  |  |  |  |  |  |  |
| `ip.bb` | BabyBear 1,000-term inner product | 11,030 |  | 24,139 / 27,144 | 14,019 |  |  |  |  |  |  |  |  |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,030 |  | 24,173 / 27,178 |  |  |  |  |  |  |  |  |  |
| `dot.m31` | M31 dot_product, 1,000 terms | 4,905 |  |  |  |  |  |  |  |  |  |  |  |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |  |  |  |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |  |  |  |  | 5,772 |  |
| `m31.sum` | M31 sum, 1,000 terms | 2,281 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.eval_poly` | M31 eval_poly, 1,000 terms | 4,788 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.batch_inv_into` | M31 batch_inv_into, 64 elements | 1,079 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.batch_inv` | M31 batch_inv, 64 elements | 1,073 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,395 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,395 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |  |  |  |  | 7,952 / 8,084 |  |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.rawext_add` | KoalaBear Ext4 add (RawExt [u32; 4]) |  |  |  |  |  |  |  | 28.5 / 47.8 |  |  |  |  |
| `kb4.rawext_sub` | KoalaBear Ext4 sub (RawExt [u32; 4]) |  |  |  |  |  |  |  | 28.3 / 45.2 |  |  |  |  |
| `kb4.rawext_neg` | KoalaBear Ext4 neg incl. black_box (RawExt) |  |  |  |  |  |  |  | 27.1 / 33.6 |  |  |  |  |
| `kb4.rawext_mul` | KoalaBear Ext4 mul (RawExt [u32; 4]) |  |  |  |  |  |  |  | 70.2 / 77.2 |  |  |  |  |
| `kb5.add` | KoalaBear Ext5 add |  |  |  |  |  |  |  |  |  | 34.5 |  |  |
| `kb5.sub` | KoalaBear Ext5 sub |  |  |  |  |  |  |  |  |  | 39.5 / 47.5 |  |  |
| `kb5.mul` | KoalaBear Ext5 mul |  |  |  |  |  |  |  |  |  | 144 / 248 |  |  |
| `kb5.mul_base` | KoalaBear Ext5 mul by base |  |  |  |  |  |  |  |  |  | 11.9 |  |  |
| `kb5.inv` | KoalaBear Ext5 inverse |  |  |  |  |  |  |  |  |  | 4,955 / 27,109 |  |  |
| `kb5.dot_base` | KoalaBear Ext5 dot, 256 terms |  |  |  |  |  |  |  |  |  | 7,853 / 13,423 |  |  |
| `kb5.eval_poly` | KoalaBear Ext5 horner_base, 64 terms |  |  |  |  |  |  |  |  |  | 1,612 / 20,942 |  |  |
| `kb8.add` | KoalaBear Ext8 add |  |  |  |  |  |  |  |  |  | 53.0 |  |  |
| `kb8.sub` | KoalaBear Ext8 sub |  |  |  |  |  |  |  |  |  | 62.0 / 83.2 |  |  |
| `kb8.mul` | KoalaBear Ext8 mul |  |  |  |  |  |  |  |  |  | 968 / 4,985 |  |  |
| `kb8.mul_base` | KoalaBear Ext8 mul by base |  |  |  |  |  |  |  |  |  | 19.0 |  |  |
| `kb8.inv` | KoalaBear Ext8 inverse |  |  |  |  |  |  |  |  |  | 18,470 / 96,667 |  |  |
| `kb8.dot_base` | KoalaBear Ext8 dot, 256 terms |  |  |  |  |  |  |  |  |  | 13,847 / 21,133 |  |  |
| `kb8.eval_poly` | KoalaBear Ext8 horner_base, 64 terms |  |  |  |  |  |  |  |  |  | 3,178 / 33,320 |  |  |
| `p2.kbw16.compress_dm` | KoalaBear width 16 Davies-Meyer compress |  |  |  |  |  |  |  |  |  | 6,935 / 10,884 |  |  |
| `kb4.neg` | KoalaBear Ext4 neg incl. black_box |  |  |  |  |  |  |  |  |  |  | 30.8 |  |
| `kb4.dot_product_128` | KoalaBear Ext4 dot_kb4_kb4, 128 terms |  |  |  |  |  |  |  |  |  |  | 15,113 |  |
| `p2.kbw32.perm` | KoalaBear width 32 Poseidon2 permutation (untweaked) |  |  | 51,818 / 56,999 |  |  |  |  |  |  |  | 29,341 / 52,592 |  |
| `p2.kbw32.perm_tweaked` | KoalaBear width 32 Poseidon2 permutation (tweaked) |  |  |  |  |  |  |  |  |  |  | 29,318 / 52,568 |  |
| `bb8.add` | BabyBear Ext8 add |  |  |  |  |  |  |  |  |  |  |  | 76.9 / 118 |
| `bb8.sub` | BabyBear Ext8 sub |  |  |  |  |  |  |  |  |  |  |  | 79.0 / 105 |
| `bb8.neg` | BabyBear Ext8 neg incl. black_box |  |  |  |  |  |  |  |  |  |  |  | 58.9 / 92.6 |
| `bb8.mul` | BabyBear Ext8 mul |  |  |  |  |  |  |  |  |  |  |  | 1,302 / 1,366 |
| `bb8.mul_base` | BabyBear Ext8 mul by base |  |  |  |  |  |  |  |  |  |  |  | 19.1 / 18.9 |
| `bb8.inv` | BabyBear Ext8 inverse |  |  |  |  |  |  |  |  |  |  |  | 3,390 / 3,484 |
| `bb8.bytes` | BabyBear Ext8 encode/decode round trip |  |  |  |  |  |  |  |  |  |  |  | 42.6 |
| `p2.bbw32.perm` | BabyBear width 32 Poseidon2 permutation |  |  | 60,038 / 65,051 |  |  |  |  |  |  |  |  |  |
| `bb.batch_inv_into` | BabyBear batch_inv_into, 64 elements | 1,644 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.batch_inv_into` | BabyBear Ext4 batch_inv_into, 64 elements | 7,409 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.batch_inv_into` | KoalaBear batch_inv_into, 64 elements | 1,644 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.batch_inv_into` | KoalaBear Ext4 batch_inv_into, 64 elements | 7,345 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.merkle20_verify` | M31 width 24 merkle::verify_path depth 20 | 172,541 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.merkle20_verify` | BabyBear width 16 merkle::verify_path depth 20 | 93,192 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.merkle20_verify` | BabyBear width 24 merkle::verify_path depth 20 | 165,339 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.merkle20_verify` | KoalaBear width 16 merkle::verify_path depth 20 | 97,172 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.merkle20_verify` | KoalaBear width 24 merkle::verify_path depth 20 | 154,459 |  |  |  |  |  |  |  |  |  |  |  |

Reference kernels (not library code):

| key | kernel | CU (checks off / on) |
|:--|:--|--:|
| `bb.mul_monty_inline` | BabyBear inline Montgomery mul | 11.0 / 11.0 |
| `kb.mul_monty_inline` | KoalaBear inline Montgomery mul | 11.0 / 11.0 |
| `baseline.black_box` | black_box of a 4-byte value (neg baseline) | 4.62 / 4.62 |
| `baseline.black_box16` | black_box of a 16-byte value (QM31 neg baseline) | 7.12 / 7.12 |

Negation net of the `black_box` that keeps the chain from folding (derived: measured row minus measured baseline row):

| key | library | net CU (checks off / on) |
|:--|:--|--:|
| `m31.neg` | solmath-fields | 2.00 / 2.00 |
| `m31.neg` | Plonky3 0.8.0 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 11.50 / 11.76 |
| `qm31.neg` | aten-constraints (a9401253) | 19.88 / 31.38 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `bb.neg` | zk9-withdraw-arith (848c8bee) | 4.13 / 4.88 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `kb.neg` | audren-stark-core (9192e4a0) | 4.13 / 4.13 |
| `kb4.rawext_neg` | ed25519-pokos (7dfab6fd) | 20.00 / 26.50 |
| `kb4.neg` | audren-stark-core (9192e4a0) | 23.63 / 23.63 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,944 | 2,072 | 8 |
| m31 poseidon2 | 17,560 | 14,800 | 864 |
| baby-bear | 3,560 | 2,776 | 8 |
| baby-bear poseidon2 | 59,408 | 55,000 | 8 |
| koala-bear | 3,072 | 2,192 | 8 |
| koala-bear poseidon2 | 48,632 | 44,056 | 8 |

| function | frame bytes |
|:--|--:|
| (own frame) poseidon2::permute | 288 |
| p2_babybear_w24_merkle_verify | 224 |
| p2_koalabear_w24_merkle_verify | 224 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_merkle_verify | 216 |
| p2_m31_w24_permute | 216 |
| (own frame) decic::5D::try_inv | 184 |
| p2_babybear_w16_merkle_verify | 184 |
| p2_koalabear_w16_merkle_verify | 184 |
| p2_m31_w24_compress | 184 |
| (own frame) poseidon2::add_col_reduce_init_partial | 160 |
| p2_babybear_w24_compress | 152 |
| p2_koalabear_w24_compress | 152 |
| decic_mul | 136 |
| quintic_pow | 128 |
| (own frame) quintic::inv_f | 120 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| babybearext4_batch_inv | 112 |
| babybearext4_batch_inv_into | 112 |
| koalabearext4_batch_inv | 112 |
| koalabearext4_batch_inv_into | 112 |
| (own frame) baby_bear::12Ba::eval_poly | 96 |
| (own frame) koala_bear::13Ko::eval_poly | 96 |
| (own frame) poseidon2::merkle::root_from_path | 96 |
| babybearext4_eval_poly | 96 |
| decic_try_inv | 96 |
| koalabearext4_eval_poly | 96 |
| babybearext4_dot_product | 88 |
| koalabearext4_dot_product | 88 |
| p2_babybear_w24_hash64 | 72 |
| p2_koalabear_w24_hash64 | 72 |
| p2_babybear_w16_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| (own frame) poseidon2::full_round_carry | 48 |
| (own frame) poseidon2::partial_k2_last | 48 |
| quintic_try_inv | 44 |
| babybear_batch_inv | 40 |
| decic_square | 40 |
| koalabear_batch_inv | 40 |
| m31_batch_inv | 40 |
| babybear_batch_inv_into | 32 |
| koalabear_batch_inv_into | 32 |
| m31_batch_inv_into | 32 |
| (own frame) baby_bear::poseidon2::w24::permute_lanes | 24 |
| babybearext4_try_inv | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| qm31_try_inv | 24 |
| (own frame) koala_bear::poseidon2::w24::permute_lanes | 16 |
| (own frame) koala_bear::poseidon2::w16::mix_all_cols | 8 |
| babybearext4wide_mul | 8 |
| koalabearext4wide_mul | 8 |
| quintic_mul | 8 |
