import OMAStatements.S_mo_491703

theorem OMA.solution : type_of% @OMA.S_mo_491703.main := by
  classical
  intro E _ _ _ h
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := ℂ) (M := E)
  haveI : Infinite ι := not_finite_iff_infinite.mp fun hf => h (Module.Finite.of_basis b)
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  let index : ι → ℕ := Function.invFun e
  have hindex (n : ℕ) : index (e n) = n := Function.leftInverse_invFun e.injective n
  let f : E →ₗ[ℂ] ℂ := b.constr ℂ fun i => ((index i : ℝ) * ‖b i‖ : ℝ)
  refine ⟨f, fun hf => ?_⟩
  obtain ⟨C, -, hC⟩ := SemilinearMapClass.bound_of_continuous f hf
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hbound := hC (b (e n))
  have hvalue : f (b (e n)) = (((n : ℝ) * ‖b (e n)‖ : ℝ) : ℂ) := by
    dsimp only [f]
    rw [b.constr_basis, hindex]
  rw [hvalue, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hbound
  have hpos : 0 < ‖b (e n)‖ := norm_pos_iff.mpr (b.ne_zero _)
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right hn hpos)
