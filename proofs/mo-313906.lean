import OMAStatements.S_mo_313906
import Mathlib.Tactic.Abel

open OMA.S_mo_313906

theorem OMA.solution : type_of% @OMA.S_mo_313906.main := by
  intro A _ _ _ _ x y
  refine ⟨?_, ?_, ?_⟩
  · intro hx hy
    rw [IsSelfAdjoint, jmul, star_smul, star_trivial, star_add, star_mul, star_mul,
      hx.star_eq, hy.star_eq, add_comm]
  · simp only [jmul, add_comm]
  · have hxx : jmul x x = x * x := by
      unfold jmul
      rw [← two_smul ℝ (x * x), smul_smul]
      norm_num
    rw [hxx]
    unfold jmul
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, add_mul, mul_add, mul_assoc]
    abel
