import OMAStatements.S_mo_243120
import Mathlib

/-!
The normalised set N lies in the unit sphere, so its closure C is compact.
(→) N lies in the closed set where the norm of Z is at least D⁻¹, hence so does C,
which then misses the kernel. (←) If C is empty every element of S is 0; otherwise the
norm of Z attains a positive minimum m on C, and D := m⁻¹ works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243120.main := by
  intro V _ _ _ Z S
  have hZ : Continuous Z := Z.continuous_of_finiteDimensional
  constructor
  · rintro ⟨D, hD, hS⟩
    have hF : IsClosed {w : V | D⁻¹ ≤ ‖Z w‖} :=
      isClosed_le continuous_const (continuous_norm.comp hZ)
    have hNF : (fun v : V => ‖v‖⁻¹ • v) '' (S \ {0}) ⊆ {w : V | D⁻¹ ≤ ‖Z w‖} := by
      rintro _ ⟨v, ⟨hvS, hv0⟩, rfl⟩
      have hv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      show D⁻¹ ≤ ‖Z (‖v‖⁻¹ • v)‖
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hv,
        inv_mul_le_iff₀ hD]
      exact hS v hvS
    have hC := closure_minimal hNF hF
    rw [Set.disjoint_left]
    intro w hw hwk
    have h2 : D⁻¹ ≤ ‖Z w‖ := hC hw
    have h3 : Z w = 0 := LinearMap.mem_ker.mp hwk
    rw [h3, norm_zero] at h2
    linarith [inv_pos.mpr hD]
  · intro hdis
    have hsph : (fun v : V => ‖v‖⁻¹ • v) '' (S \ {0}) ⊆ Metric.sphere (0 : V) 1 := by
      rintro _ ⟨v, ⟨_, hv0⟩, rfl⟩
      have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
    have hCs := closure_minimal hsph Metric.isClosed_sphere
    have hCc : IsCompact (closure ((fun v : V => ‖v‖⁻¹ • v) '' (S \ {0}))) :=
      (isCompact_sphere (0 : V) 1).of_isClosed_subset isClosed_closure hCs
    rcases (closure ((fun v : V => ‖v‖⁻¹ • v) '' (S \ {0}))).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0
        simp
      · exfalso
        have hmem : ‖v‖⁻¹ • v ∈ closure ((fun v : V => ‖v‖⁻¹ • v) '' (S \ {0})) :=
          subset_closure ⟨v, ⟨hv, hv0⟩, rfl⟩
        rw [h] at hmem
        exact hmem
    · obtain ⟨w₀, hw₀, hmin⟩ := hCc.exists_isMinOn h (continuous_norm.comp hZ).continuousOn
      have hm : 0 < ‖Z w₀‖ := by
        rw [norm_pos_iff]
        intro h0
        exact Set.disjoint_left.mp hdis hw₀ (LinearMap.mem_ker.mpr h0)
      refine ⟨‖Z w₀‖⁻¹, inv_pos.mpr hm, fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0
        simp
      · have hmem : ‖v‖⁻¹ • v ∈ closure ((fun v : V => ‖v‖⁻¹ • v) '' (S \ {0})) :=
          subset_closure ⟨v, ⟨hv, hv0⟩, rfl⟩
        have h4 : ‖Z w₀‖ ≤ ‖Z (‖v‖⁻¹ • v)‖ := isMinOn_iff.mp hmin _ hmem
        have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hvp] at h4
        rw [inv_mul_eq_div, le_div_iff₀ hm]
        linarith [mul_comm ‖v‖ ‖Z w₀‖]
