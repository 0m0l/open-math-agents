import OMAStatements.S_mo_203788
import Mathlib

/-!
The smooth residual is Lipschitz on a compact collar of the frontier.
Compare it with its zero value at a nearest boundary point and use the unit normal bound.
-/

open Set Metric OMA.S_mo_203788 in
open scoped Gradient in
theorem OMA.solution : type_of% @OMA.S_mo_203788.main := by
  intro n hn Ω U φ d h
  let _ : NeZero n := ⟨by omega⟩
  have hc : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (h.domain_bounded.closure.subset frontier_subset_closure)
  obtain ⟨r, hr, hU⟩ := hc.exists_cthickening_subset_open h.collar_open h.collar_contains
  have hloc : LocallyLipschitzOn (cthickening r (frontier Ω)) (residual φ d) := by
    intro x hx
    have hs : ContDiffAt ℝ 1 (residual φ d) x :=
      ((h.smooth_residual x (hU hx)).contDiffAt (h.collar_open.mem_nhds (hU hx))).of_le (by norm_num)
    obtain ⟨K, t, ht, hKt⟩ := hs.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hc.cthickening
  refine ⟨1, by decide, (K : ℝ) + 1, by positivity, r, hr, ?_⟩
  intro x hx hxr
  have hne : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr ⟨⟨x, hx⟩, fun he =>
    NormedSpace.unbounded_univ ℝ (Space n) (he ▸ h.domain_bounded)⟩
  obtain ⟨y, hy, hxy⟩ := hc.exists_infDist_eq_dist hne x
  have hx' : x ∈ cthickening r (frontier Ω) :=
    closedBall_subset_cthickening hy r (show dist x y ≤ r by linarith)
  have he := hK.dist_le_mul x hx' y (self_subset_cthickening _ hy)
  rw [(h.boundary_values y hy).2, dist_zero_right, ← hxy] at he
  calc
    |inner ℝ (residual φ d x) (gradient d x)| ≤ ‖residual φ d x‖ * ‖gradient d x‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖residual φ d x‖ := by rw [h.unit_normal x (hU hx'), mul_one]
    _ ≤ (K : ℝ) * infDist x (frontier Ω) := he
    _ ≤ ((K : ℝ) + 1) * infDist x (frontier Ω) ^ 1 := by
      rw [pow_one]
      linarith [infDist_nonneg (x := x) (s := frontier Ω)]
