import OMAStatements.S_mo_192145
import Mathlib
open OMA.S_mo_192145
theorem OMA.solution : type_of% @OMA.S_mo_192145.main := by
  intro k hk X hsa hnc hu
  have hn (x : E k) (hx : x ≠ 0) : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp [norm_ne_zero_iff.mpr hx]
  refine ⟨fun ⟨x, ⟨_, hx⟩, he⟩ => by have := hn x hx; simp_all, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨x, hx, hlarge⟩ := hu ε⁻¹
  have hp : 0 < ‖x‖ := (inv_pos.2 hε).trans hlarge
  refine ⟨_, ⟨x, ⟨hx, norm_pos_iff.1 hp⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_zero_right, hn x (norm_pos_iff.1 hp)]
  simpa using (inv_lt_inv₀ hp (inv_pos.2 hε)).2 hlarge
