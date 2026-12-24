import OMAStatements.S_mo_246926

theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  constructor
  · intro G M _ _ _ _ x y S r hs hb hsing g
    by_contra! h
    have hy : g⁻¹ • y ∈ S := by
      apply hb
      rw [Metric.mem_ball, ← dist_smul g, smul_inv_smul, dist_comm]
      exact h
    apply hsing g
    intro k hk
    rw [MulAction.mem_stabilizer_iff] at hk ⊢
    have hf := hs.2.2 (g⁻¹ * k * g) _ hy (by
      simpa only [mul_smul, smul_inv_smul, hk] using hy)
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul] at hf
    simpa only [smul_inv_smul] using congrArg (fun z : M => g • z) hf
  · rintro ⟨ε, hε, hall⟩
    let x : ℂ := ↑(ε / 2)
    have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    obtain ⟨S, hs, hb⟩ := hall x hx
    have hz : (0 : ℂ) ∈ S := by
      apply hb
      rw [Metric.mem_ball, dist_zero_left]
      simpa only [x, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)] using
        half_lt_self hε
    have hf := hs.2.2 (-1 : Circle) 0 hz (by simpa [Circle.smul_def] using hz)
    rw [MulAction.mem_stabilizer_iff] at hf
    exact hx (neg_eq_self.mp (by simpa [Circle.smul_def] using hf))
