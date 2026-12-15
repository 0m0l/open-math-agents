import OMAStatements.S_arxiv_1801_04214
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have sq : Squarefree (5:ℤ) := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree
  have hu : IsUnit (⟨1 + ((2:ℕ):ℤ)^2 * 2, ((2:ℕ):ℤ)^2 * 1⟩ : ℤ√5) := by
    refine IsUnit.of_mul_eq_one (⟨9, -4⟩ : ℤ√5) ?_
    ext <;> norm_num
  obtain ⟨a, b, hX, -⟩ := (h 2 2 5 2 1 Nat.prime_two le_rfl sq).mp hu
  push_cast at hX
  omega
