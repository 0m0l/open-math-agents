import OMAStatements.S_mo_303813

open OMA.S_mo_303813

namespace OMA.P_mo_303813
open MeasureTheory Filter
open scoped Topology

lemma intP (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℝ → ℝ) (hF : Integrable F μ) (t : ℝ) :
    ∫ x, P μ t F x ∂μ = ∫ x, F x ∂μ := by
  unfold P
  have h1 : Integrable (fun x => Real.exp (-t) * (F x - ∫ y, F y ∂μ)) μ :=
    (hF.sub (integrable_const (∫ y, F y ∂μ))).const_mul _
  have h2 : Integrable (fun x => F x - ∫ y, F y ∂μ) μ := hF.sub (integrable_const _)
  rw [integral_add (integrable_const _) h1, integral_const_mul,
    integral_sub hF (integrable_const _)]
  simp
end OMA.P_mo_303813

open MeasureTheory Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_303813.main := by
  intro μ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF t
    exact OMA.P_mo_303813.intP μ F hF t
  · intro F hF s t x
    rw [show P μ s (P μ t F) x = (∫ y, P μ t F y ∂μ) + Real.exp (-s) *
        (P μ t F x - ∫ y, P μ t F y ∂μ) from rfl, OMA.P_mo_303813.intP μ F hF t]
    simp only [P]
    rw [show -(s + t) = -s + -t by ring, Real.exp_add]
    ring
  · intro F x
    simp [P]
  · intro t x
    simp [P]
  · intro F hF hF0 t ht x
    simp only [P]
    have hc : 0 ≤ ∫ y, F y ∂μ := integral_nonneg hF0
    have he0 := Real.exp_pos (-t)
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 he1) hc, mul_nonneg he0.le (hF0 x)]
  · intro F x t
    have h := (((hasDerivAt_neg t).exp).mul_const (F x - ∫ y, F y ∂μ)).const_add
      (∫ y, F y ∂μ)
    show HasDerivAt (fun u => (∫ y, F y ∂μ) + Real.exp (-u) * (F x - ∫ y, F y ∂μ))
      (-correction μ t F x) t
    refine h.congr_deriv ?_
    simp only [correction]
    ring
  · intro F x
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (F x - ∫ y, F y ∂μ)
    simpa [correction] using h
  · intro F t x
    simp [P, correction]
