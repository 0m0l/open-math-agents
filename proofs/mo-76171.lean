import OMAStatements.S_mo_76171
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_76171.main := by
  intro Ω _ μ _ n a b F _ _ _ hF
  have hae : ∀ᵐ ω ∂μ, OMA.S_mo_76171.flux (a ω) (b ω) (F ω) =
      OMA.S_mo_76171.divVolume (a ω) (b ω) (F ω) := by
    filter_upwards [hF] with ω ⟨hle, hd, hi⟩
    unfold OMA.S_mo_76171.flux OMA.S_mo_76171.divVolume
    unfold OMA.S_mo_76171.divAt at hi ⊢
    exact (integral_divergence_of_hasFDerivAt_off_countable (a ω) (b ω) hle (F ω)
      (fderiv ℝ (F ω)) ∅ countable_empty hd.continuous.continuousOn
      (fun x _ => (hd x).hasFDerivAt) hi).symm
  refine ⟨hae, fun p _ => ?_⟩
  apply integral_congr_ae
  filter_upwards [hae] with ω h
  rw [h]
