import OMAStatements.S_mo_279903
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_279903.main := by
  intro E _ _ _ _ Ric hcont hpos
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨‖x‖⁻¹ • x, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ hxn]
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  have hk_pos : 0 < Ric v₀ v₀ := hpos v₀ hv₀_ne
  have hbound : ∀ v : E, Ric v₀ v₀ * ‖v‖ ^ 2 ≤ Ric v v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hvn_ne : ‖v‖ ≠ 0 := ne_of_gt hvn_pos
      set u : E := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvn_pos), inv_mul_cancel₀ hvn_ne]
      have hle : Ric v₀ v₀ ≤ Ric u u := hv₀_min hu_mem
      have hscale : Ric u u = (‖v‖⁻¹) ^ 2 * Ric v v := by
        simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      have hcancel : (‖v‖⁻¹) ^ 2 * Ric v v * ‖v‖ ^ 2 = Ric v v := by
        field_simp [hvn_ne]
      linarith
  refine ⟨Ric v₀ v₀, hk_pos, hbound, ?_⟩
  intro G dL_inv hiso g v
  rw [← hiso g v]
  exact hbound (dL_inv g v)
