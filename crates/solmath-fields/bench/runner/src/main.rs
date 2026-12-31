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
        for i in 0..24u32 { d.extend((((i as u64 + 1) * 1_234_567_891) % 2_147_483_647).to_le_bytes()[..4].iter()); }
        let r = m.process_instruction(&Instruction { program_id: id, accounts: vec![], data: d }, &[]);
        (r.program_result.is_ok(), r.compute_units_consumed, r.raw_result)
    };
    for (name, op, per) in [
        ("M31 multiply", 1u8, 8u64),
        ("M31 multiply, Plonky3", 21, 8),
        ("QM31 multiply", 2, 8),
        ("Quintic multiply", 3, 8),
        ("Decic multiply", 5, 8),
        ("Poseidon2 width 24", 4, 1),
        ("Poseidon2 width 24, Plonky3", 24, 1),
    ] {
        let (lo, hi) = if per == 1 { (1, 9) } else { (20, 120) };
        let (x, y) = (run(op, lo), run(op, hi));
        assert!(x.0 && y.0, "{name} failed: {:?} {:?}", x.2, y.2);
        println!("{name}: {:.1} CU", (y.1 - x.1) as f64 / ((hi - lo) as u64 * per) as f64);
    }
}
