import OMAStatements.S_arxiv_2004_09860
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hS hL _ oc nn nw dt hdt
  refine ⟨by ring, ?_⟩
  have hAC : ∀ a b : ℝ, AbsolutelyContinuousOnInterval S a b := fun a b =>
    (hL.lipschitzOnWith).absolutelyContinuousOnInterval
  have hI : ∀ a b : ℝ, IntervalIntegrable (deriv S) MeasureTheory.volume a b := fun a b =>
    (hAC a b).intervalIntegrable_deriv
  have hIz : ∀ a b : ℝ, IntervalIntegrable (fun z => z * deriv S z) MeasureTheory.volume a b :=
    fun a b => (hI a b).continuousOn_mul continuousOn_id
  have hD : ∀ z, 0 ≤ deriv S z := fun z => hS.deriv_nonneg
  set nc := nn - nw with hnc
  have hE : OMA.S_arxiv_2004_09860.capillaryEnergy S nc - OMA.S_arxiv_2004_09860.capillaryEnergy S oc
      = ∫ z in oc..nc, z * deriv S z := by
    unfold OMA.S_arxiv_2004_09860.capillaryEnergy
    exact intervalIntegral.integral_interval_sub_left (hIz 0 nc) (hIz 0 oc)
  have hF : S nc - S oc = ∫ z in oc..nc, deriv S z := ((hAC oc nc).integral_deriv_eq_sub).symm
  have key : ∫ z in oc..nc, z * deriv S z ≤ nc * (S nc - S oc) := by
    rw [hF, ← intervalIntegral.integral_const_mul, ← sub_nonneg,
      ← intervalIntegral.integral_sub ((hI oc nc).const_mul nc) (hIz oc nc)]
    have hpt : ∀ z, nc * deriv S z - z * deriv S z = (nc - z) * deriv S z := fun z => by ring
    simp_rw [hpt]
    rcases le_total oc nc with h | h
    · refine intervalIntegral.integral_nonneg h (fun z hz => ?_)
      exact mul_nonneg (by linarith [hz.2]) (hD z)
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg h (fun z hz => ?_)
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith [hz.1]) (hD z))
  rw [hE, mul_div_assoc', div_le_div_iff_of_pos_right hdt]
  exact key
