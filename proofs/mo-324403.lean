-- Upstream: statements/mo-324403.lean (declaration OMA.S_mo_324403.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_324403
import Mathlib

open OMA.S_mo_324403

theorem OMA.solution : type_of% @OMA.S_mo_324403.main := by
  intro E _ _ _ x hx
  obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have hus : u ∈ Metric.sphere (0 : E) 1 := by simpa using hu
  have hne : (Metric.sphere (0 : E) 1).Nonempty := ⟨u, hus⟩
  apply le_antisymm
  · by_cases h0 : x = 0
    · subst h0
      calc Metric.infDist (0 : E) (Metric.sphere (0 : E) 1) ≤ dist (0 : E) u :=
            Metric.infDist_le_dist_of_mem hus
        _ = 1 - ‖(0 : E)‖ := by simp [hu]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
      have hv : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
      have hvs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by simpa using hv
      have hc : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hxpos).2 hx.le
      calc Metric.infDist x (Metric.sphere (0 : E) 1) ≤ dist x (‖x‖⁻¹ • x) :=
            Metric.infDist_le_dist_of_mem hvs
        _ = 1 - ‖x‖ := by
          have h1 : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
          rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          field_simp
          ring
  · refine (Metric.le_infDist hne).2 fun y hy => ?_
    have hy1 : ‖y‖ = 1 := by simpa using hy
    rw [dist_comm, dist_eq_norm]
    have := norm_sub_norm_le y x
    linarith
