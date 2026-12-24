import OMAStatements.S_mo_236709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236709.main := by
  intro T E _ _ _ A P ev t₀ v₀ hP hA hv hPv
  have hc : ContinuousAt (fun t => P t v₀) t₀ :=
    (ContinuousLinearMap.apply ℝ E v₀).continuous.continuousAt.comp hP
  have hn : ContinuousAt (fun t => ‖P t v₀‖) t₀ := hc.norm
  have h0 : ‖P t₀ v₀‖ ≠ 0 := by rw [hPv, hv]; norm_num
  refine ⟨fun t => ‖P t v₀‖⁻¹ • P t v₀, (hn.inv₀ h0).smul hc, ?_, ?_⟩
  · simp [hPv, hv]
  · have hev : ∀ᶠ t in nhds t₀, ‖P t v₀‖ ≠ 0 := hn.eventually_ne h0
    filter_upwards [hev] with t ht
    refine ⟨?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht]
    · rw [map_smul, hA, smul_comm]

