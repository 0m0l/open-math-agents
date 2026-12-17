import OMAStatements.S_mo_293360
import Mathlib

/-!
Projection-based multiplier initialization. With `B = (Dh x)*` and `K = range B`, the projection
`P(-∇f x)` lies in `K`, so `P(-∇f x) = B μ` for some `μ`. The orthogonal projection minimizes the
distance from `-∇f x` to `K` (`starProjection_minimal`). Since every `B ν ∈ K`,
`‖∇f x + B μ‖ ≤ ‖∇f x + B ν‖`, and the squared KKT residual is minimized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293360.main := by
  intro E F _ _ _ _ _ _ f h x _ _ B K
  obtain ⟨μ, hμ⟩ := K.starProjection_apply_mem (-gradient f x)
  have hμ' : B μ = K.starProjection (-gradient f x) := hμ
  refine ⟨μ, hμ', fun ν => ?_⟩
  have hmin : ‖-gradient f x - K.starProjection (-gradient f x)‖ ≤ ‖-gradient f x - B ν‖ := by
    rw [K.starProjection_minimal (-gradient f x)]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
      (⟨B ν, LinearMap.mem_range_self _ ν⟩ : K)
  have key : ‖gradient f x + B μ‖ ≤ ‖gradient f x + B ν‖ := by
    calc ‖gradient f x + B μ‖
        = ‖-gradient f x - K.starProjection (-gradient f x)‖ := by
          rw [hμ', ← norm_neg]; congr 1; abel
      _ ≤ ‖-gradient f x - B ν‖ := hmin
      _ = ‖gradient f x + B ν‖ := by rw [← norm_neg]; congr 1; abel
  have hsq := pow_le_pow_left₀ (norm_nonneg _) key 2
  linarith
