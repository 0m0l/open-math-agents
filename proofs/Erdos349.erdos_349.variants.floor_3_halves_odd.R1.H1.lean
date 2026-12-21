import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1
import Mathlib

theorem floor_eq349 (n : ℕ) : ⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ) := by
  rw [show (3 / 2 : ℝ) ^ n = ((3 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) by push_cast; rw [div_pow],
    ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hle⟩ := h (a + 1)
  refine ⟨n, ?_, by omega⟩
  show Odd ⌊(3 / 2 : ℝ) ^ n⌋
  rw [floor_eq349]
  refine (Int.odd_coe_nat _).2 (Nat.odd_iff.2 ?_)
  have e : 3 ^ n % 2 ^ (n + 1) / 2 ^ n = 3 ^ n / 2 ^ n % 2 := by
    rw [pow_succ]; exact Nat.mod_mul_right_div_self _ _ _
  have h1 : 1 ≤ 3 ^ n % 2 ^ (n + 1) / 2 ^ n :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hle)
  omega
