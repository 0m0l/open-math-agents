import OMAStatements.S_mo_243120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243120.main := by
  intro V _ _ _ Z S
  have hZc : Continuous Z := LinearMap.continuous_of_finiteDimensional Z
  set N := (fun v : V => ‖v‖⁻¹ • v) '' (S \ {0}) with hN
  have hZn : ∀ v : V, ‖Z (‖v‖⁻¹ • v)‖ = ‖v‖⁻¹ * ‖Z v‖ := by
    intro v
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  constructor
  · rintro ⟨D, hD, hb⟩
    have hsub : closure N ⊆ {u | 1 ≤ D * ‖Z u‖} := by
      apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul (hZc.norm)))
      rintro _ ⟨v, ⟨hvS, hv0⟩, rfl⟩
      have hv : v ≠ 0 := hv0
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      show 1 ≤ D * ‖Z (‖v‖⁻¹ • v)‖
      rw [hZn]
      have := hb v hvS
      rw [← mul_assoc, mul_comm D, mul_assoc]
      rw [le_inv_mul_iff₀ hvn]
      linarith
    rw [Set.disjoint_left]
    intro w hw hwk
    have h1 := hsub hw
    simp only [Set.mem_ofPred_eq] at h1
    have : Z w = 0 := hwk
    rw [this, norm_zero, mul_zero] at h1
    linarith
  · intro hdisj
    have hNs : N ⊆ Metric.sphere 0 1 := by
      rintro _ ⟨v, ⟨_, hv0⟩, rfl⟩
      have hv : v ≠ 0 := hv0
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hK : IsCompact (closure N) :=
      (isCompact_sphere 0 1).of_isClosed_subset isClosed_closure
        (closure_minimal hNs Metric.isClosed_sphere)
    rcases (closure N).eq_empty_or_nonempty with hE | hne
    · refine ⟨1, one_pos, fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · rw [hv0, norm_zero]; positivity
      · exfalso
        have : ‖v‖⁻¹ • v ∈ closure N := subset_closure ⟨v, ⟨hv, hv0⟩, rfl⟩
        rw [hE] at this
        exact this
    · obtain ⟨w, hwK, hmin⟩ := hK.exists_isMinOn hne (hZc.norm.continuousOn)
      have hc : 0 < ‖Z w‖ := by
        apply norm_pos_iff.mpr
        intro hz
        exact Set.disjoint_left.mp hdisj hwK hz
      refine ⟨‖Z w‖⁻¹, inv_pos.mpr hc, fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · rw [hv0, norm_zero]; positivity
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hmem : ‖v‖⁻¹ • v ∈ closure N := subset_closure ⟨v, ⟨hv, hv0⟩, rfl⟩
        have h1 : ‖Z w‖ ≤ ‖Z (‖v‖⁻¹ • v)‖ := hmin hmem
        rw [hZn] at h1
        rw [le_inv_mul_iff₀ hvn] at h1
        rw [inv_mul_eq_div, le_div_iff₀ hc]
        linarith [mul_comm ‖v‖ ‖Z w‖]
