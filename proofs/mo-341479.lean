import OMAStatements.S_mo_341479
open OMA.S_mo_341479
-- Test with f = p • 1. If n = 0 the empty product contradicts the cokernel map for m • 1;
-- otherwise uniqueness for g = 0 forces p • 1 = 0, false at entry (0,0) and the point 1.
private def p : R := ⟨fun x => max x 0, by fun_prop⟩
private def m : R := ⟨fun x => max (-x) 0, by fun_prop⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341479.main) := fun H => by
  obtain ⟨_ | n, q, hq, U⟩ := H (p • 1)
  · obtain ⟨h, hh, -⟩ := U 1 (m • 1) (by simp [smul_smul, show p * m = 0 by ext x; simp [p, m, le_total]])
    simpa [m, Matrix.empty_mul_empty] using congrArg (· 0 0 (-1)) hh
  · have := congrArg (· 0 0 1) ((U _ 0 (Matrix.zero_mul _)).unique (y₁ := p • 1) (by rw [Matrix.smul_mul, Matrix.one_mul]; simpa using hq) (Matrix.zero_mul q))
    norm_num [p] at this
