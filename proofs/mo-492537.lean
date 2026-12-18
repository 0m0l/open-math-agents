import OMAStatements.S_mo_492537

/-!
# A Dirac marginal forces the first-order term to vanish

Source: https://mathoverflow.net/questions/492537, equation (1).
This shortens the proof by @AndrewG179 in #178821. Use the first marginal
to transfer an almost-everywhere equality directly. The claimed derivative
at the moving law δ₁ would then be both 2 and 0.
-/

open MeasureTheory OMA.S_mo_492537

theorem OMA.solution : type_of% @OMA.S_mo_492537.main := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simpa [moment] using hasDerivAt_pow 2 a
  · simpa [smul_eq_mul] using (lipschitzWith_smul (β := ℝ) (2 : ℝ))
  rintro ⟨π, h, d⟩
  have z (a : ℝ) : firstTerm (π a) = 0 := by
    apply integral_eq_zero_of_ae
    have ha : ∀ᵐ x ∂(π a).map Prod.fst, x = (0 : ℝ) := by
      simp [(h a).2.1]
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha] with p hp
    simp [show p.1 = 0 from hp]
  have hderiv := (d 1).deriv
  norm_num [z] at hderiv
