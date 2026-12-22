import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

-- Step wp-generalized-riemann-hypothesis-for-selberg-class.R1.H1: hypothesis H1 of reduction wp-generalized-riemann-hypothesis-for-selberg-class.R1
-- Credit: @ryanchard
-- Reflect a zero in the left half-strip through the functional equation.

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H1 := by
  intro h2 a F hF s h0 h1 hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ha1, hser, han, ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, hω, hfe⟩, hram, heul⟩ := hF
    have hfe' := hfe s h0 h1
    simp only [hs, mul_zero] at hfe'
    have hω0 : ω ≠ 0 := by
      intro h
      rw [h] at hω
      simp at hω
    have hX := (mul_eq_zero.mp hfe'.symm).resolve_left hω0
    rw [map_eq_zero] at hX
    have hre : (1 - starRingEnd ℂ s).re = 1 - s.re := by simp
    have hr1 : 1 / 2 < (1 - starRingEnd ℂ s).re := by rw [hre]; linarith
    have hr2 : (1 - starRingEnd ℂ s).re < 1 := by rw [hre]; linarith
    apply h2 a F ⟨ha1, hser, han, ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, hω, hfe⟩, hram, heul⟩ _ hr1 hr2
    rcases mul_eq_zero.mp hX with hA | hA
    · rcases mul_eq_zero.mp hA with hB | hB
      · exfalso
        rw [Complex.cpow_eq_zero_iff] at hB
        exact hQ.ne' (by exact_mod_cast hB.1)
      · exfalso
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hB
        refine Complex.Gamma_ne_zero_of_re_pos ?_ hi
        have h3 := hlam i
        have h4 := hmu i
        rw [Complex.add_re, Complex.re_ofReal_mul, hre]
        nlinarith
    · exact hA
  · exact h2 a F hF s hgt h1 hs
