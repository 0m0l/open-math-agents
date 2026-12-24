import OMAStatements.S_mo_512547

theorem OMA.solution : type_of% @OMA.S_mo_512547.main := by
  intro φ hper hodd
  constructor
  · have h1 : φ (-starRingEnd ℂ Complex.I) = -φ Complex.I := hodd Complex.I
    have h2 : -starRingEnd ℂ Complex.I = Complex.I := by simp
    rw [h2] at h1
    have h3 : φ Complex.I + φ Complex.I = 0 := by
      calc φ Complex.I + φ Complex.I = φ Complex.I + (-φ Complex.I) := by rw [← h1]
        _ = 0 := add_neg_cancel _
    have h4 : (2 : ℂ) * φ Complex.I = 0 := by
      rw [two_mul]
      exact h3
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  · set ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
    have hω_eq : ω = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
      have harg : (Real.pi : ℂ) * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [show ω = Complex.exp ((Real.pi : ℂ) * Complex.I / 3) from rfl, harg, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      ring
    have hconj : -starRingEnd ℂ ω = ω - 1 := by
      rw [hω_eq]
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    have h1 : φ ω = -φ ω := by
      calc φ ω = φ ((ω - 1) + 1) := by ring_nf
        _ = φ (ω - 1) := hper (ω - 1)
        _ = φ (-starRingEnd ℂ ω) := by rw [hconj]
        _ = -φ ω := hodd ω
    have h2 : (2 : ℂ) * φ ω = 0 := by
      rw [two_mul]
      calc φ ω + φ ω = φ ω + (-φ ω) := by rw [← h1]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
