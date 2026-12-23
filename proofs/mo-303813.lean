import OMAStatements.S_mo_303813
import Mathlib

open MeasureTheory Filter Topology in
open OMA.S_mo_303813 in
theorem OMA.solution : type_of% @OMA.S_mo_303813.main := by
  intro μ _
  have hint : ∀ F : ℝ → ℝ, Integrable F μ → ∀ t, ∫ x, P μ t F x ∂μ = ∫ x, F x ∂μ := by
    intro F hF t
    simp only [P]
    have h1 : Integrable (fun x => Real.exp (-t) * (F x - ∫ y, F y ∂μ)) μ :=
      (hF.sub (integrable_const _)).const_mul _
    rw [integral_add (integrable_const _) h1, integral_const,
      integral_const_mul, integral_sub hF (integrable_const _), integral_const]
    simp
  refine ⟨hint, fun F hF s t x => ?_, fun F x => by simp [P], fun t x => by simp [P], ?_, ?_, ?_, ?_⟩
  · show (∫ y, P μ t F y ∂μ) + Real.exp (-s) * (P μ t F x - ∫ y, P μ t F y ∂μ) = _
    rw [hint F hF t]
    simp only [P]
    rw [show -(s+t) = -s + -t by ring, Real.exp_add]
    ring
  · intro F hF hpos t ht x
    have hc : 0 ≤ ∫ y, F y ∂μ := integral_nonneg hpos
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 : 0 < Real.exp (-t) := Real.exp_pos _
    simp only [P]
    nlinarith [hpos x]
  · intro F x t
    have h := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const (F x - ∫ y, F y ∂μ)).const_add (∫ y, F y ∂μ)
    simp only [P, correction]
    exact h.congr_deriv (by simp)
  · intro F x
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (F x - ∫ y, F y ∂μ)
    simpa [correction] using this
  · intro F t x
    simp [P, correction]
