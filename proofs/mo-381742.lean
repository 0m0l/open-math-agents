import OMAStatements.S_mo_381742

open OMA.S_mo_381742 MeasureTheory FourierTransform

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381742.main) := by
  intro h
  let V : Pekar.Spectrum 1 := ⟨0, inferInstance⟩
  obtain ⟨u, _, _, hr, _⟩ := h 1 (by decide) V
  obtain ⟨hu, _, e, he, hs⟩ := hr
  have hnorm : ‖u‖ ^ 2 = 1 := hu.1
  have hi : Integrable (Pekar.moment (𝓕 u)) := hu.2.1
  have hscale (t : ℝ) : Pekar.moment (𝓕 (u + t • u)) =ᵐ[volume]
      fun k => (1 + t) ^ 2 * Pekar.moment (𝓕 u) k := by
    rw [show u + t • u = (1 + t) • u by rw [add_smul, one_smul]]
    have hf : 𝓕 ((1 + t) • u) = ((↑(1 + t) : ℂ) • (𝓕 u : Pekar.Wave 1)) := by
      change 𝓕 ((↑(1 + t) : ℂ) • u) = _
      exact fourier_smul _ _
    rw [hf]
    filter_upwards [Lp.coeFn_smul (↑(1 + t) : ℂ) (𝓕 u : Pekar.Wave 1)] with k hk
    simp only [Pekar.moment, hk, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hd (t : ℝ) : Pekar.domain V (u + t • u) :=
    ⟨(hi.const_mul ((1 + t) ^ 2)).congr (hscale t).symm, integrable_zero_measure⟩
  let A := (2 * Real.pi) ^ 2 * (∫ k, Pekar.moment (𝓕 u) k)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun k => by
      dsimp [Pekar.moment]
      positivity)
  have henergy : (fun t : ℝ => Pekar.energy V (u + t • u)) =
      fun t : ℝ => (1 + t) ^ 2 * A := by
    funext t
    unfold Pekar.energy
    change (2 * Real.pi) ^ 2 * (∫ k, Pekar.moment (𝓕 (u + t • u)) k) -
      (∫ k, ‖Pekar.densityFT (u + t • u) k‖ ^ 2 ∂(0 : Measure (Pekar.X 1))) = _
    rw [integral_zero_measure, sub_zero, integral_congr_ae (hscale t), integral_const_mul]
    dsimp [A]
    ring
  have hp : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * A) (2 * A) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).mul_const A)
  have hre : (inner ℂ u u).re = 1 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) u).trans hnorm
  have hs' := hs u hd
  rw [henergy, hre, mul_one] at hs'
  linarith [hp.unique hs']
