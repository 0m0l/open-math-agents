import OMAStatements.S_mo_327176

theorem OMA.solution : type_of% @OMA.S_mo_327176.main := by
  intro k _ _ _ ⟨β, hS, hX, hinf⟩
  have hall : ∀ v : IsDedekindDomain.HeightOneSpectrum (Polynomial k),
      v.valuation (RatFunc k) β ≤ 1 := by
    intro v
    by_cases hv : v = Polynomial.idealX k
    · subst hv
      rw [zero_sub, Valuation.map_neg] at hX
      exact hX.le
    · exact hS v hv
  obtain ⟨p, hp⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc k) β hall
  have h1p : 1 - p ≠ 0 := by
    intro h
    have hp1 : p = 1 := (sub_eq_zero.mp h).symm
    rw [hp1, map_one] at hp
    rw [← hp, zero_sub, Valuation.map_neg, Valuation.map_one] at hX
    exact lt_irrefl 1 hX
  have h1β : 1 - β = algebraMap (Polynomial k) (RatFunc k) (1 - p) := by
    rw [map_sub, map_one, hp]
  rw [h1β, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k h1p] at hinf
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hinf
  omega
