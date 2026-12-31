| key | operation | solmath-fields | Plonky3 0.6.1 | Starkraft stark-field | risc0-core 3.0.2 | Aspis Pool (vendored) |
|:--|:--|--:|--:|--:|--:|--:|
| `m31.add` | M31 add | 5.34 | 7.86 |  |  |  |
| `m31.sub` | M31 sub | 6.11 | 7.76 / 10.8 |  |  |  |
| `m31.neg` | M31 neg incl. black_box | 7.62 | 5.62 / 8.62 |  |  |  |
| `m31.mul` | M31 mul | 2.88 | 12.8 |  |  |  |
| `m31.square` | M31 square | 2.88 | 13.1 |  |  |  |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 |  |  |  |  |
| `m31.inv` | M31 inverse | 93.6 | 1,027 / 1,452 |  |  |  |
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 |  |  |  |  |
| `m31.u32` | M31 get/new round trip | 5.62 | 18.6 |  |  |  |
| `qm31.add` | QM31 add | 20.9 / 20.6 | 33.8 / 37.2 |  |  |  |
| `qm31.sub` | QM31 sub | 22.7 / 24.2 |  |  |  |  |
| `qm31.neg` | QM31 neg incl. black_box | 22.6 |  |  |  |  |
| `qm31.mul` | QM31 mul | 80.0 | 314 / 374 |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 136 |  |  |  |  |
| `qm31.square` | QM31 square |  | 255 / 302 |  |  |  |
| `quintic.add` | Quintic add | 37.1 / 56.1 |  |  |  |  |
| `quintic.sub` | Quintic sub | 33.2 / 65.6 |  |  |  |  |
| `quintic.mul` | Quintic mul | 163 / 182 |  |  |  |  |
| `quintic.square` | Quintic square | 111 / 112 |  |  |  |  |
| `quintic.mul_base` | Quintic mul by M31 | 11.9 / 12.1 |  |  |  |  |
| `quintic.inv` | Quintic inverse | 769 / 782 |  |  |  |  |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 30.0 |  |  |  |  |
| `decic.add` | Decic add | 84.4 / 125 |  |  |  |  |
| `decic.sub` | Decic sub | 67.6 / 145 |  |  |  |  |
| `decic.mul` | Decic mul | 713 / 753 |  |  |  |  |
| `decic.square` | Decic square | 426 / 505 |  |  |  |  |
| `decic.inv` | Decic inverse | 1,515 / 1,737 |  |  |  |  |
| `decic.bytes` | Decic to/from_le_bytes round trip | 64.4 |  |  |  |  |
| `bb.add` | BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | 6.36 |  |
| `bb.sub` | BabyBear sub | 3.88 | 8.02 | 6 / 7 |  |  |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 | 8.75 | 8.75 |  |  |
| `bb.mul` | BabyBear mul | 2.88 | 13.9 | 2.88 / 3 | 11.3 / 16.4 |  |
| `bb.square` | BabyBear square | 2.88 | 13.8 | 2.88 |  |  |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |
| `bb.inv` | BabyBear inverse | 95.6 | 970 / 1,322 | 463 | 933 / 1,238 |  |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 |  |  |  |  |
| `bb.u32` | BabyBear get/new round trip | 5.62 | 16.6 | 5.62 |  |  |
| `bb.monty` | BabyBear to/from_monty round trip | 11.8 |  | 12.0 |  |  |
| `bb4.add` | BabyBear Ext4 add | 16.1 | 28.0 / 46.5 | 28.2 / 42.6 | 23.7 / 27.8 |  |
| `bb4.sub` | BabyBear Ext4 sub | 14.9 | 44.7 | 26.9 / 28.3 |  |  |
| `bb4.mul` | BabyBear Ext4 mul | 68.0 | 182 / 244 | 71.8 | 332 / 403 |  |
| `bb4.square` | BabyBear Ext4 square | 38.9 | 144 / 173 | 46.9 / 47.4 |  |  |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 |  |  |  |  |
| `bb4.inv` | BabyBear Ext4 inverse | 237 | 1,358 / 1,848 | 649 / 788 | 1,326 / 1,712 |  |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 136 |  | 122 |  |  |
| `kb.add` | KoalaBear add | 3.12 | 6.2 / 9.2 |  |  |  |
| `kb.sub` | KoalaBear sub | 3.88 | 8.18 |  |  |  |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 | 8.75 |  |  |  |
| `kb.mul` | KoalaBear mul | 2.88 | 13.9 |  |  |  |
| `kb.square` | KoalaBear square | 2.88 | 13.8 |  |  |  |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |
| `kb.inv` | KoalaBear inverse | 96.6 | 1,038 / 1,468 |  |  |  |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 |  |  |  |  |
| `kb.u32` | KoalaBear get/new round trip | 5.62 | 16.6 |  |  |  |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.8 |  |  |  |  |
| `kb4.add` | KoalaBear Ext4 add | 16.1 | 28.0 / 46.6 |  |  |  |
| `kb4.sub` | KoalaBear Ext4 sub | 14.9 | 44.7 |  |  |  |
| `kb4.mul` | KoalaBear Ext4 mul | 68.0 | 182 / 244 |  |  |  |
| `kb4.square` | KoalaBear Ext4 square | 38.9 | 144 / 173 |  |  |  |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 |  |  |  |  |
| `kb4.inv` | KoalaBear Ext4 inverse | 238 | 1,359 / 1,853 |  |  |  |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 136 |  |  |  |  |
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 11,743 | 35,281 / 37,811 |  |  | 29,826 / 33,184 |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 11,909 | 35,333 / 37,863 |  |  |  |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 23,774 | 70,674 / 75,734 |  |  |  |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 59,753 | 176,690 / 189,340 |  |  |  |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 11,782 | 35,379 / 37,909 |  |  | 29,876 / 33,234 |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 235,952 | 706,311 / 756,951 |  |  | 597,611 / 664,771 |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 24,006 | 71,153 / 76,213 |  |  |  |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 6,680 | 19,292 / 20,960 |  |  |  |
| `p2.bbw16.hash8` | BabyBear width 16 hash of 8 elements | 6,841 | 19,354 / 21,021 |  |  |  |
| `p2.bbw16.hash16` | BabyBear width 16 hash of 16 elements | 13,651 | 38,689 / 42,023 |  |  |  |
| `p2.bbw16.hash64` | BabyBear width 16 hash of 64 elements | 54,511 | 154,638 / 167,968 |  |  |  |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 6,710 | 19,346 / 21,011 |  |  |  |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 134,366 | 386,698 / 420,001 |  |  |  |
| `p2.bbw16.pair32` | BabyBear width 16 hash of two 32-byte values | 20,563 | 58,277 / 63,273 |  |  |  |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 12,179 | 37,605 / 41,874 |  |  |  |
| `p2.bbw24.hash8` | BabyBear width 24 hash of 8 elements | 12,353 | 37,698 / 41,969 |  |  |  |
| `p2.bbw24.hash16` | BabyBear width 24 hash of 16 elements | 12,488 | 37,747 / 42,016 |  |  |  |
| `p2.bbw24.hash64` | BabyBear width 24 hash of 64 elements | 49,823 | 150,872 / 167,955 |  |  |  |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 12,214 | 37,694 / 41,960 |  |  |  |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 244,463 | 754,343 / 839,736 |  |  |  |
| `p2.bbw24.pair32` | BabyBear width 24 hash of two 32-byte values | 24,900 | 75,619 / 84,165 |  |  |  |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 6,859 | 18,950 / 21,673 |  |  |  |
| `p2.kbw16.hash8` | KoalaBear width 16 hash of 8 elements | 7,020 | 19,047 / 21,764 |  |  |  |
| `p2.kbw16.hash16` | KoalaBear width 16 hash of 16 elements | 14,009 | 38,046 / 43,488 |  |  |  |
| `p2.kbw16.hash64` | KoalaBear width 16 hash of 64 elements | 55,943 | 152,082 / 173,836 |  |  |  |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 6,889 | 19,008 / 21,732 |  |  |  |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 137,973 | 380,060 / 434,475 |  |  |  |
| `p2.kbw16.pair32` | KoalaBear width 16 hash of two 32-byte values | 21,100 | 57,388 / 65,543 |  |  |  |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 11,441 | 31,747 / 35,772 |  |  |  |
| `p2.kbw24.hash8` | KoalaBear width 24 hash of 8 elements | 11,615 | 31,832 / 35,866 |  |  |  |
| `p2.kbw24.hash16` | KoalaBear width 24 hash of 16 elements | 11,750 | 31,902 / 35,931 |  |  |  |
| `p2.kbw24.hash64` | KoalaBear width 24 hash of 64 elements | 46,871 | 127,458 / 143,584 |  |  |  |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 11,476 | 31,844 / 35,876 |  |  |  |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 229,706 | 637,492 / 718,157 |  |  |  |
| `p2.kbw24.pair32` | KoalaBear width 24 hash of two 32-byte values | 23,424 | 63,997 / 72,062 |  |  |  |
| `ip.m31` | M31 1,000-term inner product | 11,030 | 26,250 |  |  |  |
| `ip.bb` | BabyBear 1,000-term inner product | 11,028 | 24,139 / 27,144 | 14,019 |  |  |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,028 | 24,173 / 27,178 |  |  |  |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 6,699 |  |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 6,699 |  |  |  |  |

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
| `m31.neg` | Plonky3 0.6.1 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 15.50 / 15.50 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,536 | 1,752 | 8 |
| m31 poseidon2 | 16,224 | 14,208 | 864 |
| baby-bear | 3,312 | 2,432 | 8 |
| baby-bear poseidon2 | 26,264 | 23,280 | 1,432 |
| koala-bear | 3,320 | 2,440 | 8 |
| koala-bear poseidon2 | 25,848 | 22,816 | 1,464 |

| function | frame bytes |
|:--|--:|
| (own frame) poseidon2::permute | 392 |
| (own frame) baby_bear::poseidon2::w24::permute | 384 |
| (own frame) koala_bear::poseidon2::w24::permute | 376 |
| (own frame) baby_bear::poseidon2::w16::permute | 264 |
| (own frame) koala_bear::poseidon2::w16::permute | 264 |
| (own frame) decic::5D::try_inv | 248 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_permute | 216 |
| p2_m31_w24_compress | 184 |
| p2_babybear_w24_compress | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) quintic::inv_f | 144 |
| quintic_pow | 144 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| decic_try_inv | 96 |
| decic_mul | 88 |
| p2_babybear_w24_hash64 | 72 |
| p2_koalabear_w24_hash64 | 72 |
| p2_babybear_w16_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| decic_square | 56 |
| quintic_try_inv | 44 |
| quintic_mul | 32 |
| babybearext4_try_inv | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| babybearext4_mul | 8 |
| koalabearext4_mul | 8 |
