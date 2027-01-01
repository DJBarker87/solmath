| key | operation | solmath-fields | Plonky3 0.8.0 | Starkraft stark-field | sbpf-stark-preview (8a8839bb) | risc0-core 3.0.2 | Aspis Pool (vendored) |
|:--|:--|--:|--:|--:|--:|--:|--:|
| `m31.add` | M31 add | 3.12 | 7.86 |  |  |  |  |
| `m31.sub` | M31 sub | 3.88 | 7.76 / 10.8 |  |  |  |  |
| `m31.neg` | M31 neg incl. black_box | 7.62 | 5.62 / 8.62 |  |  |  |  |
| `m31.mul` | M31 mul | 2.88 | 12.8 |  |  |  |  |
| `m31.square` | M31 square | 2.88 | 13.1 |  |  |  |  |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 |  |  | 11.2 / 12.2 |  |  |
| `m31.inv` | M31 inverse | 89.6 | 1,027 / 1,452 |  |  |  |  |
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `m31.u32` | M31 get/new round trip | 5.62 | 18.6 |  |  |  |  |
| `qm31.add` | QM31 add | 16.1 | 33.8 / 37.2 |  | 55.0 / 54.5 |  |  |
| `qm31.sub` | QM31 sub | 14.9 / 15.0 | 44.7 / 52.9 |  |  |  |  |
| `qm31.neg` | QM31 neg incl. black_box | 22.6 / 23.1 |  |  |  |  |  |
| `qm31.mul` | QM31 mul | 79.4 / 78.9 | 314 / 378 |  | 605 |  |  |
| `qm31.square` | QM31 square | 44.0 | 241 / 273 |  |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |  |
| `qm31.inv` | QM31 inverse | 190 | 1,386 / 1,856 |  |  |  |  |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 139 / 140 |  |  |  |  |  |
| `qm31.mul_karatsuba9` | QM31 mul (mul_karatsuba9) |  |  |  | 461 |  |  |
| `quintic.add` | Quintic add | 18.8 |  |  |  |  |  |
| `quintic.sub` | Quintic sub | 23.8 |  |  |  |  |  |
| `quintic.mul` | Quintic mul | 124 / 126 |  |  |  |  |  |
| `quintic.square` | Quintic square | 66.6 / 68.1 |  |  |  |  |  |
| `quintic.mul_base` | Quintic mul by M31 | 11.9 |  |  |  |  |  |
| `quintic.inv` | Quintic inverse | 589 |  |  |  |  |  |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 30.9 / 30.6 |  |  |  |  |  |
| `decic.add` | Decic add | 40.0 / 40.2 |  |  |  |  |  |
| `decic.sub` | Decic sub | 49.8 |  |  |  |  |  |
| `decic.mul` | Decic mul | 508 |  |  |  |  |  |
| `decic.square` | Decic square | 329 / 325 |  |  |  |  |  |
| `decic.inv` | Decic inverse | 1,046 |  |  |  |  |  |
| `decic.bytes` | Decic to/from_le_bytes round trip | 65.2 |  |  |  |  |  |
| `bb.add` | BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 |  | 6.36 |  |
| `bb.sub` | BabyBear sub | 3.88 | 8.02 | 6 / 7 |  |  |  |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 | 8.75 | 8.75 |  |  |  |
| `bb.mul` | BabyBear mul | 2.88 | 13.9 | 2.88 / 3 |  | 11.3 / 16.4 |  |
| `bb.square` | BabyBear square | 2.88 | 13.8 | 2.88 |  |  |  |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |
| `bb.inv` | BabyBear inverse | 88.6 | 970 / 1,322 | 463 |  | 933 / 1,238 |  |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `bb.u32` | BabyBear get/new round trip | 5.62 | 16.6 | 5.62 |  |  |  |
| `bb.monty` | BabyBear to/from_monty round trip | 11.8 |  | 12.0 |  |  |  |
| `bb4.add` | BabyBear Ext4 add | 16.0 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 | 23.7 / 27.8 |  |
| `bb4.sub` | BabyBear Ext4 sub | 15.0 | 44.7 | 26.9 / 28.3 |  |  |  |
| `bb4.mul` | BabyBear Ext4 mul | 68.5 | 182 / 244 | 71.8 | 983 | 332 / 403 |  |
| `bb4.square` | BabyBear Ext4 square | 38.8 | 144 / 173 | 46.9 / 47.4 |  |  |  |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 |  |  |  |  |  |
| `bb4.inv` | BabyBear Ext4 inverse | 171 | 1,358 / 1,848 | 649 / 788 |  | 1,326 / 1,712 |  |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 23.0 |  | 122 |  |  |  |
| `bb4.mul_schoolbook` | BabyBear Ext4 mul (mul_schoolbook) |  |  |  | 1,563 |  |  |
| `kb.add` | KoalaBear add | 3.12 | 6.2 / 9.2 |  |  |  |  |
| `kb.sub` | KoalaBear sub | 3.88 | 8.18 |  |  |  |  |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 | 8.75 |  |  |  |  |
| `kb.mul` | KoalaBear mul | 2.88 | 13.9 |  |  |  |  |
| `kb.square` | KoalaBear square | 2.88 | 13.8 |  |  |  |  |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |
| `kb.inv` | KoalaBear inverse | 88.6 | 1,038 / 1,468 |  |  |  |  |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `kb.u32` | KoalaBear get/new round trip | 5.62 | 16.6 |  |  |  |  |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.8 |  |  |  |  |  |
| `kb4.add` | KoalaBear Ext4 add | 16.0 | 28.0 / 46.6 |  |  |  |  |
| `kb4.sub` | KoalaBear Ext4 sub | 15.0 | 44.7 |  |  |  |  |
| `kb4.mul` | KoalaBear Ext4 mul | 68.5 | 182 / 244 |  |  |  |  |
| `kb4.square` | KoalaBear Ext4 square | 38.8 | 144 / 173 |  |  |  |  |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 |  |  |  |  |  |
| `kb4.inv` | KoalaBear Ext4 inverse | 170 | 1,359 / 1,853 |  |  |  |  |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 23.0 |  |  |  |  |  |
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 8,575 | 35,281 / 37,811 |  |  |  | 29,826 / 33,184 |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 8,749 | 35,333 / 37,863 |  |  |  |  |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 17,454 | 70,674 / 75,734 |  |  |  |  |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 43,977 | 176,690 / 189,340 |  |  |  |  |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 8,614 | 35,379 / 37,909 |  |  |  | 29,876 / 33,234 |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 172,592 | 707,592 / 758,232 |  |  |  | 597,611 / 664,771 |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 17,692 | 71,153 / 76,213 |  |  |  |  |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 4,624 | 19,292 / 20,960 |  |  |  |  |
| `p2.bbw16.hash8` | BabyBear width 16 hash of 8 elements | 4,785 | 19,354 / 21,021 |  |  |  |  |
| `p2.bbw16.hash16` | BabyBear width 16 hash of 16 elements | 9,539 | 38,689 / 42,023 |  |  |  |  |
| `p2.bbw16.hash64` | BabyBear width 16 hash of 64 elements | 38,063 | 154,638 / 167,968 |  |  |  |  |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 4,654 | 19,346 / 21,011 |  |  |  |  |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 93,246 | 386,698 / 420,001 |  |  |  |  |
| `p2.bbw16.pair32` | BabyBear width 16 hash of two 32-byte values | 14,395 | 58,277 / 63,273 |  |  |  |  |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 8,224 | 37,605 / 41,874 |  |  |  |  |
| `p2.bbw24.hash8` | BabyBear width 24 hash of 8 elements | 8,398 | 37,698 / 41,969 |  |  |  |  |
| `p2.bbw24.hash16` | BabyBear width 24 hash of 16 elements | 8,533 | 37,747 / 42,016 |  |  |  |  |
| `p2.bbw24.hash64` | BabyBear width 24 hash of 64 elements | 34,003 | 150,872 / 167,955 |  |  |  |  |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 8,259 | 37,694 / 41,960 |  |  |  |  |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 165,363 | 754,343 / 839,736 |  |  |  |  |
| `p2.bbw24.pair32` | BabyBear width 24 hash of two 32-byte values | 16,990 | 75,619 / 84,165 |  |  |  |  |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 4,823 | 18,950 / 21,673 |  |  |  |  |
| `p2.kbw16.hash8` | KoalaBear width 16 hash of 8 elements | 4,984 | 19,047 / 21,764 |  |  |  |  |
| `p2.kbw16.hash16` | KoalaBear width 16 hash of 16 elements | 9,937 | 38,046 / 43,488 |  |  |  |  |
| `p2.kbw16.hash64` | KoalaBear width 16 hash of 64 elements | 39,655 | 152,082 / 173,836 |  |  |  |  |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 4,853 | 19,008 / 21,732 |  |  |  |  |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 97,253 | 380,060 / 434,475 |  |  |  |  |
| `p2.kbw16.pair32` | KoalaBear width 16 hash of two 32-byte values | 14,992 | 57,388 / 65,543 |  |  |  |  |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 7,680 | 31,747 / 35,772 |  |  |  |  |
| `p2.kbw24.hash8` | KoalaBear width 24 hash of 8 elements | 7,854 | 31,832 / 35,866 |  |  |  |  |
| `p2.kbw24.hash16` | KoalaBear width 24 hash of 16 elements | 7,989 | 31,902 / 35,931 |  |  |  |  |
| `p2.kbw24.hash64` | KoalaBear width 24 hash of 64 elements | 31,827 | 127,458 / 143,584 |  |  |  |  |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 7,715 | 31,844 / 35,876 |  |  |  |  |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 154,486 | 637,492 / 718,157 |  |  |  |  |
| `p2.kbw24.pair32` | KoalaBear width 24 hash of two 32-byte values | 15,902 | 63,997 / 72,062 |  |  |  |  |
| `ip.m31` | M31 1,000-term inner product | 11,030 | 26,250 |  |  |  |  |
| `ip.bb` | BabyBear 1,000-term inner product | 11,030 | 24,139 / 27,144 | 14,019 |  |  |  |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,030 | 24,173 / 27,178 |  |  |  |  |
| `dot.m31` | M31 dot_product, 1,000 terms | 4,905 |  |  |  |  |  |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |
| `m31.sum` | M31 sum, 1,000 terms | 2,281 |  |  |  |  |  |
| `m31.eval_poly` | M31 eval_poly, 1,000 terms | 4,788 |  |  |  |  |  |
| `m31.batch_inv` | M31 batch_inv, 64 elements | 1,079 |  |  |  |  |  |
| `m31.batch_inv_in_place` | M31 batch_inv_in_place, 64 elements | 1,073 |  |  |  |  |  |
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,395 |  |  |  |  |  |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 |  |  |  |  |  |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,395 |  |  |  |  |  |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 |  |  |  |  |  |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `bb5.add` | BabyBear Ext5 add | 20.4 | 36.5 / 62.3 |  |  |  |  |
| `bb5.sub` | BabyBear Ext5 sub | 22.1 | 59.4 |  |  |  |  |
| `bb5.neg` | BabyBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |
| `bb5.mul` | BabyBear Ext5 mul | 118 | 295 / 375 |  |  |  |  |
| `bb5.square` | BabyBear Ext5 square | 61.2 | 216 / 242 |  |  |  |  |
| `bb5.mul_base` | BabyBear Ext5 mul by base | 11.9 |  |  |  |  |  |
| `bb5.frobenius` | BabyBear Ext5 frobenius | 9.62 | 85.8 |  |  |  |  |
| `bb5.inv` | BabyBear Ext5 inverse | 374 | 1,976 / 2,573 |  |  |  |  |
| `bb5.bytes` | BabyBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |
| `bb5.dot_base` | BabyBear Ext5 dot_base, 256 terms | 6,141 |  |  |  |  |  |
| `bb5.dot_product` | BabyBear Ext5 dot_product, 256 terms | 35,305 |  |  |  |  |  |
| `bb5.batch_inv` | BabyBear Ext5 batch_inv, 64 elements | 27,103 |  |  |  |  |  |
| `bb5.eval_poly` | BabyBear Ext5 eval_poly, 64 terms | 8,646 |  |  |  |  |  |
| `bb5.mul_add` | BabyBear Ext5 mul_add | 130 / 129 |  |  |  |  |  |
| `bb5.mul_double` | BabyBear Ext5 mul_double | 125 |  |  |  |  |  |
| `bb10.add` | BabyBear Ext10 add | 43.8 |  |  |  |  |  |
| `bb10.sub` | BabyBear Ext10 sub | 71.4 |  |  |  |  |  |
| `bb10.neg` | BabyBear Ext10 neg incl. black_box | 53.9 |  |  |  |  |  |
| `bb10.mul` | BabyBear Ext10 mul | 507 |  |  |  |  |  |
| `bb10.square` | BabyBear Ext10 square | 351 |  |  |  |  |  |
| `bb10.mul_base` | BabyBear Ext10 mul by base | 27.1 |  |  |  |  |  |
| `bb10.mul_f` | BabyBear Ext10 mul by Ext5 | 270 |  |  |  |  |  |
| `bb10.inv` | BabyBear Ext10 inverse | 858 |  |  |  |  |  |
| `bb10.bytes` | BabyBear Ext10 to/from_le_bytes round trip | 51.6 |  |  |  |  |  |
| `bb10.dot_f` | BabyBear Ext10 dot_f, 64 terms | 18,742 |  |  |  |  |  |
| `bb10.dot_product` | BabyBear Ext10 dot_product, 64 terms | 31,044 |  |  |  |  |  |
| `bb10.batch_inv` | BabyBear Ext10 batch_inv, 64 elements | 57,246 |  |  |  |  |  |
| `bb10.dot_base` | BabyBear Ext10 dot_base, 64 terms | 4,995 |  |  |  |  |  |
| `bb10.mul_add` | BabyBear Ext10 mul_add | 532 |  |  |  |  |  |
| `kb5.add` | KoalaBear Ext5 add | 20.4 | 37.2 / 62.6 |  |  |  |  |
| `kb5.sub` | KoalaBear Ext5 sub | 24.1 | 58.9 / 60.0 |  |  |  |  |
| `kb5.neg` | KoalaBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |
| `kb5.mul` | KoalaBear Ext5 mul | 128 | 324 / 444 |  |  |  |  |
| `kb5.square` | KoalaBear Ext5 square | 71.2 | 272 / 338 |  |  |  |  |
| `kb5.mul_base` | KoalaBear Ext5 mul by base | 11.9 |  |  |  |  |  |
| `kb5.frobenius` | KoalaBear Ext5 frobenius | 65.1 | 143 / 156 |  |  |  |  |
| `kb5.inv` | KoalaBear Ext5 inverse | 605 | 2,444 / 3,128 |  |  |  |  |
| `kb5.bytes` | KoalaBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |
| `kb5.dot_base` | KoalaBear Ext5 dot_base, 256 terms | 6,141 |  |  |  |  |  |
| `kb5.dot_product` | KoalaBear Ext5 dot_product, 256 terms | 35,318 |  |  |  |  |  |
| `kb5.batch_inv` | KoalaBear Ext5 batch_inv, 64 elements | 30,217 |  |  |  |  |  |
| `kb5.eval_poly` | KoalaBear Ext5 eval_poly, 64 terms | 8,461 |  |  |  |  |  |
| `kb5.mul_add` | KoalaBear Ext5 mul_add | 134 |  |  |  |  |  |
| `kb5.mul_double` | KoalaBear Ext5 mul_double | 136 |  |  |  |  |  |
| `kb10.add` | KoalaBear Ext10 add | 43.4 |  |  |  |  |  |
| `kb10.sub` | KoalaBear Ext10 sub | 71.6 |  |  |  |  |  |
| `kb10.neg` | KoalaBear Ext10 neg incl. black_box | 53.9 |  |  |  |  |  |
| `kb10.mul` | KoalaBear Ext10 mul | 543 |  |  |  |  |  |
| `kb10.square` | KoalaBear Ext10 square | 380 |  |  |  |  |  |
| `kb10.mul_base` | KoalaBear Ext10 mul by base | 27.2 |  |  |  |  |  |
| `kb10.mul_f` | KoalaBear Ext10 mul by Ext5 | 294 |  |  |  |  |  |
| `kb10.inv` | KoalaBear Ext10 inverse | 1,136 |  |  |  |  |  |
| `kb10.bytes` | KoalaBear Ext10 to/from_le_bytes round trip | 51.5 |  |  |  |  |  |
| `kb10.dot_f` | KoalaBear Ext10 dot_f, 64 terms | 20,529 |  |  |  |  |  |
| `kb10.dot_product` | KoalaBear Ext10 dot_product, 64 terms | 32,591 |  |  |  |  |  |
| `kb10.batch_inv` | KoalaBear Ext10 batch_inv, 64 elements | 62,917 |  |  |  |  |  |
| `kb10.dot_base` | KoalaBear Ext10 dot_base, 64 terms | 4,989 |  |  |  |  |  |
| `kb10.mul_add` | KoalaBear Ext10 mul_add | 579 |  |  |  |  |  |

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
| `m31.neg` | solmath-fields | 3.00 / 3.00 |
| `m31.neg` | Plonky3 0.8.0 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 15.50 / 16.00 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `bb5.neg` | solmath-fields | 28.13 / 28.13 |
| `bb10.neg` | solmath-fields | 49.26 / 49.26 |
| `kb5.neg` | solmath-fields | 28.13 / 28.13 |
| `kb10.neg` | solmath-fields | 49.26 / 49.26 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,944 | 2,072 | 8 |
| m31 poseidon2 | 17,560 | 14,800 | 864 |
| baby-bear | 3,560 | 2,776 | 8 |
| baby-bear poseidon2 | 59,376 | 55,000 | 8 |
| koala-bear | 3,072 | 2,192 | 8 |
| koala-bear poseidon2 | 48,632 | 44,056 | 8 |

| function | frame bytes |
|:--|--:|
| kb5_batch_inv | 320 |
| bb5_batch_inv | 304 |
| (own frame) poseidon2::permute | 288 |
| (own frame) koala_bear::decic::5D::try_inv | 216 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_permute | 216 |
| (own frame) decic::5D::try_inv | 184 |
| p2_m31_w24_compress | 184 |
| (own frame) baby_bear::decic::5D::try_inv | 176 |
| kb10_mul | 168 |
| (own frame) poseidon2::add_col_reduce_init_partial | 160 |
| p2_babybear_w24_compress | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) koala_bear::quintic::7Q::eval_poly | 144 |
| kb5_pow | 144 |
| (own frame) baby_bear::quintic::7Q::eval_poly | 136 |
| (own frame) koala_bear::quintic::inv_f | 136 |
| decic_mul | 136 |
| bb10_mul | 128 |
| bb5_pow | 128 |
| quintic_pow | 128 |
| (own frame) quintic::inv_f | 120 |
| bb5_eval_poly | 120 |
| kb5_dot_product | 120 |
| kb5_eval_poly | 120 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| babybearext4_batch_inv | 112 |
| koalabearext4_batch_inv | 112 |
| (own frame) baby_bear::12Ba::eval_poly | 96 |
| (own frame) baby_bear::quintic::inv_f | 96 |
| (own frame) koala_bear::13Ko::eval_poly | 96 |
| babybearext4_eval_poly | 96 |
| bb10_try_inv | 96 |
| decic_try_inv | 96 |
| kb10_try_inv | 96 |
| koalabearext4_eval_poly | 96 |
| babybearext4_dot_product | 88 |
| koalabearext4_dot_product | 88 |
| bb5_dot_product | 80 |
| p2_babybear_w24_hash64 | 72 |
| p2_koalabear_w24_hash64 | 72 |
| p2_babybear_w16_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| (own frame) poseidon2::full_round_carry | 48 |
| (own frame) poseidon2::partial_k2_last | 48 |
| bb5_try_inv | 44 |
| kb5_try_inv | 44 |
| quintic_try_inv | 44 |
| babybear_batch_inv | 40 |
| decic_square | 40 |
| kb10_mul_f | 40 |
| kb10_square | 40 |
| kb5_mul | 40 |
| koalabear_batch_inv | 40 |
| m31_batch_inv_in_place | 40 |
| m31_batch_inv | 32 |
| (own frame) baby_bear::poseidon2::w24::permute_lanes | 24 |
| babybearext4_try_inv | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| qm31_try_inv | 24 |
| (own frame) koala_bear::poseidon2::w24::permute_lanes | 16 |
| bb10_square | 16 |
| bb5_mul | 16 |
| (own frame) koala_bear::poseidon2::w16::mix_all_cols | 8 |
| babybearext4_mul | 8 |
| koalabearext4_mul | 8 |
| quintic_mul | 8 |
