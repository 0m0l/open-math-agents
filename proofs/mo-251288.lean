import OMAStatements.S_mo_251288

theorem OMA.solution : type_of% @OMA.S_mo_251288.main := by
  refine ⟨fun Q => ⟨fun v => ⟨?_, ?_⟩, fun x hx => ?_⟩, ?_⟩
  · simp [OMA.S_mo_251288.cliffordNorm, CliffordAlgebra.involute_ι, CliffordAlgebra.reverse_ι,
      CliffordAlgebra.ι_sq_scalar]
  · simp [OMA.S_mo_251288.cliffordNorm', CliffordAlgebra.reverse_ι, CliffordAlgebra.ι_sq_scalar]
  · simp [OMA.S_mo_251288.cliffordNorm, OMA.S_mo_251288.cliffordNorm', hx]
  · intro h
    have hmem : CliffordAlgebra.ι (QuadraticMap.sq (R := ℝ)) 1 ∈
        {x | OMA.S_mo_251288.cliffordNorm' (QuadraticMap.sq (R := ℝ)) x = 1} := by
      simp [OMA.S_mo_251288.cliffordNorm', CliffordAlgebra.reverse_ι, CliffordAlgebra.ι_sq_scalar]
    rw [← h] at hmem
    simp only [Set.mem_setOf_eq, OMA.S_mo_251288.cliffordNorm, CliffordAlgebra.involute_ι,
      map_neg, CliffordAlgebra.reverse_ι, neg_mul, CliffordAlgebra.ι_sq_scalar,
      QuadraticMap.sq_apply, one_pow, map_one] at hmem
    let f : CliffordAlgebra (QuadraticMap.sq (R := ℝ)) →ₐ[ℝ] ℝ :=
      CliffordAlgebra.lift _ ⟨LinearMap.id, fun r => by simp [sq]⟩
    have hf := congrArg f hmem
    simp at hf
    norm_num at hf
