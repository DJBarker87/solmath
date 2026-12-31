use mollusk_svm::Mollusk;
use solana_instruction::Instruction;
fn main() {
    let elf = std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let id = [7u8; 32].into();
    let mut m = Mollusk::default();
    m.add_program_with_loader_and_elf(&id, &mollusk_svm::program::loader_keys::LOADER_V3, &elf);
    m.compute_budget.compute_unit_limit = 1_400_000;
    let run = |op: u8, n: u8| {
        let mut d = vec![op, n, 0, 0, 0, 0, 0, 0];
        for i in 0..24u32 {
            d.extend(
                (((i as u64 + 1) * 1_234_567_891) % 2_013_265_921).to_le_bytes()[..4].iter(),
            );
        }
        let r = m.process_instruction(
            &Instruction {
                program_id: id,
                accounts: vec![],
                data: d,
            },
            &[],
        );
        (r.program_result.is_ok(), r.compute_units_consumed, r.raw_result)
    };
    // (name, opcode, operations per loop step, low and high step counts)
    for (name, op, per, lo, hi) in [
        ("M31 multiply", 1u8, 8u64, 20u8, 120u8),
        ("M31 multiply, Plonky3", 21, 8u64, 20u8, 120u8),
        ("QM31 multiply", 2, 8u64, 20u8, 120u8),
        ("Quintic multiply", 3, 8u64, 20u8, 120u8),
        ("Decic multiply", 5, 8u64, 20u8, 120u8),
        ("M31 Poseidon2 width 24", 4, 1, 1, 9),
        ("M31 Poseidon2 width 24, Plonky3", 24, 1, 1, 9),
        ("BabyBear add", 50, 8u64, 20u8, 120u8),
        ("BabyBear add, Plonky3", 60, 8u64, 20u8, 120u8),
        ("BabyBear add, Starkraft", 56, 8u64, 20u8, 120u8),
        ("BabyBear multiply (canonical)", 10, 8u64, 20u8, 120u8),
        ("BabyBear multiply (inline Montgomery)", 14, 8u64, 20u8, 120u8),
        ("BabyBear multiply, Plonky3", 30, 8u64, 20u8, 120u8),
        ("BabyBear multiply, risc0-core", 40, 8u64, 20u8, 120u8),
        ("BabyBear multiply, Starkraft", 54, 8u64, 20u8, 120u8),
        ("BabyBear inverse", 52, 8, 1, 3),
        ("BabyBear inverse, Plonky3", 62, 8, 1, 3),
        ("BabyBear inverse, Starkraft", 58, 8, 1, 3),
        ("BabyBear Ext4 multiply", 11, 8u64, 20u8, 120u8),
        ("BabyBear Ext4 multiply, Plonky3", 31, 8u64, 20u8, 120u8),
        ("BabyBear Ext4 multiply, risc0-core", 41, 8u64, 20u8, 120u8),
        ("BabyBear Ext4 multiply, Starkraft", 55, 8u64, 20u8, 120u8),
        ("BabyBear Ext4 square", 51, 8u64, 20u8, 120u8),
        ("BabyBear Ext4 square, Plonky3", 61, 8u64, 20u8, 120u8),
        ("BabyBear Ext4 square, Starkraft", 57, 8u64, 20u8, 120u8),
        ("BabyBear Ext4 inverse", 53, 8, 1, 3),
        ("BabyBear Ext4 inverse, Plonky3", 63, 8, 1, 3),
        ("BabyBear Ext4 inverse, Starkraft", 59, 8, 1, 3),
        ("BabyBear Poseidon2 width 16", 12, 1, 1, 9),
        ("BabyBear Poseidon2 width 16, Plonky3", 32, 1, 1, 9),
        ("BabyBear Poseidon2 width 24", 13, 1, 1, 9),
        ("BabyBear Poseidon2 width 24, Plonky3", 33, 1, 1, 9),
        ("KoalaBear add", 70, 8u64, 20u8, 120u8),
        ("KoalaBear add, Plonky3", 80, 8u64, 20u8, 120u8),
        ("KoalaBear multiply (canonical)", 15, 8u64, 20u8, 120u8),
        ("KoalaBear multiply (inline Montgomery)", 19, 8u64, 20u8, 120u8),
        ("KoalaBear multiply, Plonky3", 35, 8u64, 20u8, 120u8),
        ("KoalaBear inverse", 72, 8, 1, 3),
        ("KoalaBear inverse, Plonky3", 82, 8, 1, 3),
        ("KoalaBear Ext4 multiply", 16, 8u64, 20u8, 120u8),
        ("KoalaBear Ext4 multiply, Plonky3", 36, 8u64, 20u8, 120u8),
        ("KoalaBear Ext4 square", 71, 8u64, 20u8, 120u8),
        ("KoalaBear Ext4 square, Plonky3", 81, 8u64, 20u8, 120u8),
        ("KoalaBear Ext4 inverse", 73, 8, 1, 3),
        ("KoalaBear Ext4 inverse, Plonky3", 83, 8, 1, 3),
        ("KoalaBear Poseidon2 width 16", 17, 1, 1, 9),
        ("KoalaBear Poseidon2 width 16, Plonky3", 37, 1, 1, 9),
        ("KoalaBear Poseidon2 width 24", 18, 1, 1, 9),
        ("KoalaBear Poseidon2 width 24, Plonky3", 38, 1, 1, 9),
    ] {
        let (x, y) = (run(op, lo), run(op, hi));
        assert!(x.0 && y.0, "{name} failed: {:?} {:?}", x.2, y.2);
        println!(
            "{name}: {:.1} CU",
            (y.1 - x.1) as f64 / ((hi - lo) as u64 * per) as f64
        );
    }
}
