import OMAStatements.S_mo_355873

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have := B.finite
  simp_rw [← B.basis_eq_pow]
  generalize B.basis = b
  have p := ((b.coord i).ker.closed_of_finiteDimensional.notMem_iff_infDist_pos ⟨0, zero_mem _⟩).1 (by simp : b i ∉ _)
  refine ⟨p, fun a => ?_⟩
  by_cases h : a i = 0
  · simp [h, p.le, mul_nonneg]
  rw [le_inv_mul_iff₀' p, ← le_inv_mul_iff₀ (norm_pos_iff.2 h)]
  simpa [norm_smul] using Metric.infDist_le_dist_of_mem (x := b i) (y := b i - (a i)⁻¹ • ∑ j, a j • b j) (s := (b.coord i).ker) (by simp [h, Finsupp.single_apply])
