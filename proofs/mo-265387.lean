import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  ext v
  by_contra hv
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (h Set.univ)
  have hmem := hC ⟨((|C| + 1) / f v) • v, Set.mem_univ _, rfl⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (by simpa using hv)] at hmem
  simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ |C| + 1)] at hmem
  linarith [le_abs_self C]
