import OMAStatements.S_mo_279903
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279903.main := by
  intro E _ _ _ _ R hc hp
  obtain ⟨x, hx, h⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have b (v : E) : R x x * ‖v‖ ^ 2 ≤ R v v := by
    by_cases hv : v = 0
    · simp [hv]
    have hn := norm_pos_iff.mpr hv
    have H : R x x ≤ R (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := h (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 by
      simp [Metric.mem_sphere, norm_smul, hv])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at H
    field_simp at H
    linarith
  refine ⟨_, hp x ?_, b, ?_⟩
  · rintro rfl
    simp at hx
  · intro G d hd g v
    rw [← hd g v]
    exact b _
