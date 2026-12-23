import OMAStatements.S_mo_398126

theorem OMA.solution : type_of% @OMA.S_mo_398126.main := by
  intro n hn ℳ 𝒜 hpos rescale p hcrit
  obtain ⟨ε, γ, hε, hγ0, hscale⟩ := rescale p
  have h0 : HasDerivAt (𝒜 ∘ γ) 0 0 := hcrit ε γ hε hγ0
  have hlin : HasDerivAt (fun t : ℝ => -(n : ℝ) / 2 * t) (-(n : ℝ) / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(n : ℝ) / 2)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(n : ℝ) / 2 * t))
      (Real.exp (-(n : ℝ) / 2 * 0) * (-(n : ℝ) / 2)) 0 :=
    hlin.exp
  have hmul : HasDerivAt (fun t : ℝ => Real.exp (-(n : ℝ) / 2 * t) * 𝒜 p)
      ((-(n : ℝ) / 2) * 𝒜 p) 0 := by
    simpa using hexp.mul_const (𝒜 p)
  have heq : (𝒜 ∘ γ) =ᶠ[nhds 0] (fun t : ℝ => Real.exp (-(n : ℝ) / 2 * t) * 𝒜 p) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    have habs : |t| < ε := by
      simpa [Real.dist_eq] using ht
    exact hscale t habs
  have h1 : HasDerivAt (𝒜 ∘ γ) ((-(n : ℝ) / 2) * 𝒜 p) 0 := hmul.congr_of_eventuallyEq heq
  have hzero : (-(n : ℝ) / 2) * 𝒜 p = 0 := h1.unique h0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hneg : -(n : ℝ) / 2 * 𝒜 p < 0 := by
    have hA : 0 < 𝒜 p := hpos p
    nlinarith
  linarith
