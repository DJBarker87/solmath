| key | operation | solmath-fields | Plonky3 0.6.1 | Starkraft stark-field | sbpf-stark-preview (8a8839bb) | risc0-core 3.0.2 | Aspis Pool (vendored) |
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
| `qm31.mul` | QM31 mul | 79.4 / 78.9 | 314 / 374 |  | 605 |  |  |
| `qm31.square` | QM31 square | 44.0 | 255 / 302 |  |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |  |
| `qm31.inv` | QM31 inverse | 190 | 1,386 / 1,854 |  |  |  |  |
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
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,394 |  |  |  |  |  |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 |  |  |  |  |  |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,394 |  |  |  |  |  |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 |  |  |  |  |  |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `gl.add` | Goldilocks add | 6.68 | 15.5 / 13.6 |  |  |  |  |
| `gl.sub` | Goldilocks sub | 4.24 | 7.12 |  |  |  |  |
| `gl.neg` | Goldilocks neg incl. black_box | 7.62 | 7.62 |  |  |  |  |
| `gl.mul` | Goldilocks mul | 35.9 | 64.9 / 69.5 |  |  |  |  |
| `gl.square` | Goldilocks square | 24.1 | 63.6 / 68.5 |  |  |  |  |
| `gl.reduce` | Goldilocks reduce(u64) incl. one xor | 3 |  |  |  |  |  |
| `gl.inv` | Goldilocks inverse | 1,879 | 1,632 / 3,018 |  |  |  |  |
| `gl.pow` | Goldilocks pow(64-bit exp) | 2,963 | 6,379 / 6,910 |  |  |  |  |
| `gl.bytes` | Goldilocks to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `gl.u64` | Goldilocks get/new round trip | 5.62 | 5.62 |  |  |  |  |
| `gl2.add` | Goldilocks Ext2 add | 12.8 | 29.0 / 27.6 |  |  |  |  |
| `gl2.sub` | Goldilocks Ext2 sub | 8.11 | 13.8 / 14.5 |  |  |  |  |
| `gl2.neg` | Goldilocks Ext2 neg incl. black_box | 12.6 | 12.6 |  |  |  |  |
| `gl2.mul` | Goldilocks Ext2 mul | 157 | 332 / 355 |  |  |  |  |
| `gl2.square` | Goldilocks Ext2 square | 110 | 269 / 288 |  |  |  |  |
| `gl2.mul_base` | Goldilocks Ext2 mul by base | 68.9 |  |  |  |  |  |
| `gl2.inv` | Goldilocks Ext2 inverse | 2,041 | 1,957 / 3,374 |  |  |  |  |
| `gl2.bytes` | Goldilocks Ext2 to/from_le_bytes round trip | 13.8 |  |  |  |  |  |
| `gl5.add` | Goldilocks Ext5 add | 43.3 | 79.3 / 73.3 |  |  |  |  |
| `gl5.sub` | Goldilocks Ext5 sub | 25.9 | 40.9 / 42.5 |  |  |  |  |
| `gl5.neg` | Goldilocks Ext5 neg incl. black_box | 27.9 | 33.2 |  |  |  |  |
| `gl5.mul` | Goldilocks Ext5 mul | 902 | 1,910 / 1,961 |  |  |  |  |
| `gl5.square` | Goldilocks Ext5 square | 631 | 1,186 / 1,225 |  |  |  |  |
| `gl5.mul_base` | Goldilocks Ext5 mul by base | 185 |  |  |  |  |  |
| `gl5.inv` | Goldilocks Ext5 inverse | 4,555 | 7,024 / 8,525 |  |  |  |  |
| `gl5.bytes` | Goldilocks Ext5 to/from_le_bytes round trip | 27.6 |  |  |  |  |  |
| `ip.gl` | Goldilocks 1,000-term inner product | 53,664 | 82,726 / 86,725 |  |  |  |  |
| `dot.gl` | Goldilocks dot_product, 1,000 terms | 29,101 |  |  |  |  |  |
| `gl.sum` | Goldilocks sum, 1,000 terms | 4,024 |  |  |  |  |  |
| `gl.eval_poly` | Goldilocks eval_poly, 1,000 terms | 36,205 |  |  |  |  |  |
| `gl.batch_inv` | Goldilocks batch_inv, 64 elements | 10,373 |  |  |  |  |  |
| `gl2.dot_base` | Goldilocks Ext2 dot_base, 256 terms | 17,471 |  |  |  |  |  |
| `gl2.dot_product` | Goldilocks Ext2 dot_product, 256 terms | 36,364 |  |  |  |  |  |
| `gl2.batch_inv` | Goldilocks Ext2 batch_inv, 64 elements | 19,556 |  |  |  |  |  |
| `gl2.eval_poly` | Goldilocks Ext2 eval_poly, 64 terms | 9,794 |  |  |  |  |  |
| `gl5.dot_base` | Goldilocks Ext5 dot_base, 256 terms | 43,615 |  |  |  |  |  |
| `gl5.dot_product` | Goldilocks Ext5 dot_product, 256 terms | 227,574 |  |  |  |  |  |
| `gl5.batch_inv` | Goldilocks Ext5 batch_inv, 64 elements | 186,812 |  |  |  |  |  |
| `gl5.eval_poly` | Goldilocks Ext5 eval_poly, 64 terms | 55,052 |  |  |  |  |  |
| `gl.inv_vartime` | Goldilocks variable-time inverse (same chain as gl.inv) | 245 |  |  |  |  |  |
| `gl.inv_vartime_fresh` | Goldilocks variable-time inverse, fresh input each time, incl. one reduce(x ^ k) | 261 |  |  |  |  |  |
| `gl.inv_fresh` | Goldilocks inverse, fresh input each time, incl. one reduce(x ^ k) | 1,882 |  |  |  |  |  |
| `gl2.inv_vartime` | Goldilocks Ext2 variable-time inverse | 489 |  |  |  |  |  |
| `gl5.inv_vartime` | Goldilocks Ext5 variable-time inverse | 2,911 |  |  |  |  |  |
| `gl.batch_inv_vartime` | Goldilocks batch_inv_vartime, 64 elements | 8,688 |  |  |  |  |  |
| `gl2.batch_inv_vartime` | Goldilocks Ext2 batch_inv_vartime, 64 elements | 18,317 |  |  |  |  |  |
| `gl5.batch_inv_vartime` | Goldilocks Ext5 batch_inv_vartime, 64 elements | 185,187 |  |  |  |  |  |
| `p2.glw8.perm` | Goldilocks width 8 Poseidon2 permutation | 16,981 | 33,768 / 36,257 |  |  |  |  |
| `p2.glw8.hash8` | Goldilocks width 8 hash of 8 elements | 34,111 | 67,615 / 72,596 |  |  |  |  |
| `p2.glw8.hash16` | Goldilocks width 8 hash of 16 elements | 68,226 | 135,185 / 145,160 |  |  |  |  |
| `p2.glw8.hash64` | Goldilocks width 8 hash of 64 elements | 272,782 | 540,547 / 580,434 |  |  |  |  |
| `p2.glw8.compress` | Goldilocks width 8 2-to-1 compress | 17,014 | 33,813 / 36,309 |  |  |  |  |
| `p2.glw8.merkle20` | Goldilocks width 8 depth-20 Merkle path | 340,064 | 676,200 / 726,124 |  |  |  |  |
| `p2.glw8.pair32` | Goldilocks width 8 hash of two 32-byte values | 51,222 | 101,609 / 109,074 |  |  |  |  |
| `p2.glw12.perm` | Goldilocks width 12 Poseidon2 permutation | 24,356 | 48,341 / 51,753 |  |  |  |  |
| `p2.glw12.hash8` | Goldilocks width 12 hash of 8 elements | 24,534 | 48,440 / 51,853 |  |  |  |  |
| `p2.glw12.hash16` | Goldilocks width 12 hash of 16 elements | 49,028 | 96,824 / 103,647 |  |  |  |  |
| `p2.glw12.hash64` | Goldilocks width 12 hash of 64 elements | 195,994 | 387,059 / 414,356 |  |  |  |  |
| `p2.glw12.compress` | Goldilocks width 12 2-to-1 compress | 24,384 | 48,421 / 51,828 |  |  |  |  |
| `p2.glw12.merkle20` | Goldilocks width 12 depth-20 Merkle path | 487,487 | 968,472 / 1,036,760 |  |  |  |  |
| `p2.glw12.pair32` | Goldilocks width 12 hash of two 32-byte values | 48,956 | 96,964 / 103,798 |  |  |  |  |
| `p2.glw16.perm` | Goldilocks width 16 Poseidon2 permutation | 31,755 | 66,138 / 71,002 |  |  |  |  |
| `p2.glw16.hash8` | Goldilocks width 16 hash of 8 elements | 31,939 | 66,241 / 71,104 |  |  |  |  |
| `p2.glw16.hash16` | Goldilocks width 16 hash of 16 elements | 63,848 | 132,392 / 142,111 |  |  |  |  |
| `p2.glw16.hash64` | Goldilocks width 16 hash of 64 elements | 191,803 | 397,086 / 426,268 |  |  |  |  |
| `p2.glw16.compress` | Goldilocks width 16 2-to-1 compress | 31,788 | 66,185 / 71,052 |  |  |  |  |
| `p2.glw16.merkle20` | Goldilocks width 16 depth-20 Merkle path | 635,869 | 1,324,531 / 1,421,861 |  |  |  |  |
| `p2.glw16.pair32` | Goldilocks width 16 hash of two 32-byte values | 32,078 | 66,419 / 71,296 |  |  |  |  |

Reference kernels (not library code):

| key | kernel | CU (checks off / on) |
|:--|:--|--:|
| `bb.mul_monty_inline` | BabyBear inline Montgomery mul | 11.0 / 11.0 |
| `kb.mul_monty_inline` | KoalaBear inline Montgomery mul | 11.0 / 11.0 |
| `baseline.black_box` | black_box of a 4-byte value (neg baseline) | 4.62 / 4.62 |
| `baseline.black_box16` | black_box of a 16-byte value (QM31 neg baseline) | 7.12 / 7.12 |
| `baseline.black_box8` | black_box of an 8-byte value (Goldilocks neg baseline) | 4.62 / 4.62 |
| `baseline.black_box40` | black_box of a 40-byte value (Goldilocks Ext5 neg baseline) | 12.6 / 12.6 |

Negation net of the `black_box` that keeps the chain from folding (derived: measured row minus measured baseline row):

| key | library | net CU (checks off / on) |
|:--|:--|--:|
| `m31.neg` | solmath-fields | 3.00 / 3.00 |
| `m31.neg` | Plonky3 0.6.1 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 15.50 / 16.00 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |
| `gl.neg` | solmath-fields | 3.00 / 3.00 |
| `gl.neg` | Plonky3 0.6.1 | 3.00 / 3.00 |
| `gl2.neg` | solmath-fields | 5.50 / 5.50 |
| `gl2.neg` | Plonky3 0.6.1 | 5.50 / 5.50 |
| `gl5.neg` | solmath-fields | 15.26 / 15.26 |
| `gl5.neg` | Plonky3 0.6.1 | 20.63 / 20.63 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,944 | 2,072 | 8 |
| m31 poseidon2 | 17,560 | 14,800 | 864 |
| baby-bear | 3,560 | 2,776 | 8 |
| baby-bear poseidon2 | 59,408 | 55,000 | 8 |
| koala-bear | 3,072 | 2,192 | 8 |
| koala-bear poseidon2 | 48,632 | 44,056 | 8 |
| goldilocks | 42,088 | 41,120 | 8 |
| goldilocks poseidon2 | 77,592 | 72,176 | 2,312 |

| function | frame bytes |
|:--|--:|
| goldilocksext5_batch_inv | 672 |
| goldilocksext5_batch_inv_vartime | 672 |
| p2_goldilocks_w16_hash64 | 648 |
| p2_goldilocks_w12_hash64 | 616 |
| (own frame) goldilocks::dot_chunk | 488 |
| goldilocksext5_dot_product | 368 |
| (own frame) goldilocks::14Gol::eval_poly | 304 |
| (own frame) poseidon2::permute | 288 |
| goldilocksext5_eval_poly | 248 |
| (own frame) goldilocks::ext2_dot_pair | 216 |
| (own frame) goldilocks::ext5_dot_pair | 216 |
| goldilocksext5_mul | 216 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_permute | 216 |
| (own frame) goldilocks::ext2_dot_coord_base | 200 |
| (own frame) goldilocks::ext5_dot_coord_base | 200 |
| goldilocksext5_dot_base | 200 |
| p2_goldilocks_w16_permute | 200 |
| (own frame) decic::5D::try_inv | 184 |
| (own frame) goldilocks::14Gol::try_inv | 184 |
| (own frame) goldilocks::14Gol::try_inv_vartime | 184 |
| p2_m31_w24_compress | 184 |
| goldilocksext2_batch_inv | 168 |
| goldilocksext2_batch_inv_vartime | 168 |
| (own frame) poseidon2::add_col_reduce_init_partial | 160 |
| goldilocks_batch_inv | 152 |
| goldilocks_batch_inv_vartime | 152 |
| p2_babybear_w24_compress | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) goldilocks::poseidon2::w16::ext_linear | 144 |
| decic_mul | 136 |
| goldilocks_dot_product | 136 |
| p2_goldilocks_w12_permute | 136 |
| p2_goldilocks_w16_compress | 136 |
| (own frame) goldilocks::ext5_dot_chunk | 128 |
| (own frame) goldilocks::poseidon2::w16::partial_step | 128 |
| goldilocksext2_dot_product | 128 |
| quintic_pow | 128 |
| (own frame) quintic::inv_f | 120 |
| goldilocksext5_square | 120 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| babybearext4_batch_inv | 112 |
| koalabearext4_batch_inv | 112 |
| p2_goldilocks_w12_compress | 104 |
| (own frame) baby_bear::12Ba::eval_poly | 96 |
| (own frame) goldilocks::14Go::eval_poly | 96 |
| (own frame) goldilocks::poseidon2::w12::ext_linear | 96 |
| (own frame) goldilocks::poseidon2::w12::partial_step | 96 |
| (own frame) koala_bear::13Ko::eval_poly | 96 |
| babybearext4_eval_poly | 96 |
| decic_try_inv | 96 |
| goldilocksext2_dot_base | 96 |
| koalabearext4_eval_poly | 96 |
| babybearext4_dot_product | 88 |
| goldilocksext5_try_inv | 88 |
| goldilocksext5_try_inv_vartime | 88 |
| koalabearext4_dot_product | 88 |
| goldilocksext2_eval_poly | 80 |
| (own frame) goldilocks::10::eval_poly | 72 |
| goldilocks_eval_poly | 72 |
| p2_babybear_w24_hash64 | 72 |
| p2_goldilocks_w8_compress | 72 |
| p2_goldilocks_w8_permute | 72 |
| p2_koalabear_w24_hash64 | 72 |
| (own frame) goldilocks::poseidon2::w8::ext_linear | 64 |
| p2_babybear_w16_hash64 | 64 |
| p2_goldilocks_w8_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| (own frame) goldilocks::poseidon2::w8::partial_step | 56 |
| (own frame) poseidon2::full_round_carry | 48 |
| (own frame) poseidon2::partial_k2_last | 48 |
| quintic_try_inv | 44 |
| babybear_batch_inv | 40 |
| decic_square | 40 |
| koalabear_batch_inv | 40 |
| m31_batch_inv_in_place | 40 |
| (own frame) goldilocks::10::try_inv | 32 |
| (own frame) goldilocks::poseidon2::block4 | 32 |
| m31_batch_inv | 32 |
| (own frame) baby_bear::poseidon2::w24::permute_lanes | 24 |
| (own frame) goldilocks::poseidon2::w12::full_round | 24 |
| (own frame) goldilocks::poseidon2::w16::full_round | 24 |
| (own frame) goldilocks::poseidon2::w8::full_round | 24 |
| babybearext4_try_inv | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| qm31_try_inv | 24 |
| (own frame) goldilocks::ext2_dot_chunk | 16 |
| (own frame) koala_bear::poseidon2::w24::permute_lanes | 16 |
| goldilocks_pow | 16 |
| goldilocksext2_mul | 16 |
| goldilocksext2_square | 16 |
| goldilocksext2_try_inv | 16 |
| (own frame) koala_bear::poseidon2::w16::mix_all_cols | 8 |
| babybearext4_mul | 8 |
| goldilocksext2_mul_base | 8 |
| goldilocksext2_try_inv_vartime | 8 |
| goldilocksext5_from_le_bytes | 8 |
| goldilocksext5_mul_base | 8 |
| koalabearext4_mul | 8 |
| quintic_mul | 8 |
