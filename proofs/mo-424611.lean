import OMAStatements.S_mo_424611

open OMA.S_mo_424611

theorem OMA.solution : type_of% @OMA.S_mo_424611.main := by
  intro Ω _ μ rate hrate initial arrivals law τ hτ h
  obtain ⟨s, t, hst⟩ := hτ
  have hae : {ω | arrivals ω (τ s) = 0} =ᵐ[μ] {ω | arrivals ω (τ t) = 0} := by
    filter_upwards [h] with ω hω
    have h2 : arrivals ω (τ s) = arrivals ω (τ t) := by
      have := hω s t
      omega
    show (arrivals ω (τ s) = 0) = (arrivals ω (τ t) = 0)
    rw [h2]
  have e := MeasureTheory.measure_congr hae
  rw [law, law] at e
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at e
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp,
    neg_inj] at e
  have h3 : ((τ s : ℝ)) = τ t := mul_left_cancel₀ hrate.ne' e
  exact hst (NNReal.coe_injective h3)
