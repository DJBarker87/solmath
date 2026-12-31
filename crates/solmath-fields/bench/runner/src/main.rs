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
    for (name, op, per) in [
        ("M31 multiply", 1u8, 8u64),
        ("M31 multiply, Plonky3", 21, 8),
        ("QM31 multiply", 2, 8),
        ("Quintic multiply", 3, 8),
        ("Decic multiply", 5, 8),
        ("M31 Poseidon2 width 24", 4, 1),
        ("M31 Poseidon2 width 24, Plonky3", 24, 1),
        ("BabyBear multiply (canonical)", 10, 8),
        ("BabyBear multiply (inline Montgomery)", 14, 8),
        ("BabyBear multiply, Plonky3", 30, 8),
        ("BabyBear multiply, risc0-core", 40, 8),
        ("BabyBear Ext4 multiply", 11, 8),
        ("BabyBear Ext4 multiply, Plonky3", 31, 8),
        ("BabyBear Ext4 multiply, risc0-core", 41, 8),
        ("BabyBear Poseidon2 width 16", 12, 1),
        ("BabyBear Poseidon2 width 16, Plonky3", 32, 1),
        ("BabyBear Poseidon2 width 24", 13, 1),
        ("BabyBear Poseidon2 width 24, Plonky3", 33, 1),
        ("KoalaBear multiply (canonical)", 15, 8),
        ("KoalaBear multiply (inline Montgomery)", 19, 8),
        ("KoalaBear multiply, Plonky3", 35, 8),
        ("KoalaBear Ext4 multiply", 16, 8),
        ("KoalaBear Ext4 multiply, Plonky3", 36, 8),
        ("KoalaBear Poseidon2 width 16", 17, 1),
        ("KoalaBear Poseidon2 width 16, Plonky3", 37, 1),
        ("KoalaBear Poseidon2 width 24", 18, 1),
        ("KoalaBear Poseidon2 width 24, Plonky3", 38, 1),
    ] {
        let (lo, hi) = if per == 1 { (1, 9) } else { (20, 120) };
        let (x, y) = (run(op, lo), run(op, hi));
        assert!(x.0 && y.0, "{name} failed: {:?} {:?}", x.2, y.2);
        println!(
            "{name}: {:.1} CU",
            (y.1 - x.1) as f64 / ((hi - lo) as u64 * per) as f64
        );
    }
}
