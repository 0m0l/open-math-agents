import OMAStatements.S_mo_68190

open MeasureTheory OMA.S_mo_68190

theorem OMA.solution : type_of% @OMA.S_mo_68190.main := by
  intro Ω m₀ μ _ m hm A E hA hE
  have pair (S T : Set Ω) (hS : MeasurableSet[m₀] S) :
      (∫ x, eventIndicator S x * (μ[eventIndicator T | m]) x ∂μ) =
        ∫ x, (μ[eventIndicator S | m]) x * (μ[eventIndicator T | m]) x ∂μ := by
    let g := μ[eventIndicator T | m]
    have hg : StronglyMeasurable[m] g := stronglyMeasurable_condExp
    have heq : eventIndicator S * g = S.indicator g := by
      funext x
      by_cases hx : x ∈ S <;> simp [eventIndicator, hx]
    have hprod : Integrable (eventIndicator S * g) μ := by
      rw [heq]
      exact integrable_condExp.indicator hS
    have hi : Integrable (eventIndicator S) μ := (integrable_const (1 : ℝ)).indicator hS
    exact (integral_condExp (f := eventIndicator S * g) hm).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hg hprod hi))
  refine ⟨pair E A hE, (pair E A hE).trans ?_⟩
  simpa only [mul_comm] using (pair A E hA).symm
