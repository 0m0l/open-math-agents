import OMAStatements.S_mo_151725
import Mathlib

-- Problem: mo-151725
-- Upstream: https://mathoverflow.net/questions/151725
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_151725 MeasureTheory
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_151725.main := by
  intro n a hc hi hf
  have hk : ∀ x y, kernel a x y = F2 a x (y - x) := by
    intro x y
    unfold kernel F2
    apply integral_congr_ae
    filter_upwards with ξ
    rw [← real_inner_comm (x - y) ξ, ← neg_sub y x, inner_neg_right, mul_neg, neg_mul, neg_mul]
  refine ⟨hk, ?_⟩
  intro x ξ
  have he : 𝓕 (a x) = F2 a x := by
    funext z
    rw [Real.fourier_eq']
    rfl
  have ht : Integrable (𝓕 (a x)) := he.symm ▸ hf x
  refine (congrFun ((hc x).fourierInv_fourier_eq (hi x) ht) ξ).symm.trans ?_
  rw [Real.fourierInv_eq', he]
  apply integral_congr_ae
  filter_upwards with z
  rw [hk, add_sub_cancel_left, smul_eq_mul, mul_comm]
