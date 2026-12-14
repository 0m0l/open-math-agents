import OMAStatements.S_mo_153803
import Mathlib

open scoped Topology BoundedContinuousFunction
open Filter MeasureTheory OMA.S_mo_153803

theorem OMA.solution : type_of% @OMA.S_mo_153803.main := by
  rintro ⟨μ, -, hzero, hb, hcont⟩
  let F : State →ᵇ ℝ :=
    { toFun := fun v => min 1 |v leftEnd|
      continuous_toFun := continuous_const.min ((ContinuousEvalConst.continuous_eval_const leftEnd).abs)
      map_bounded' := by
        refine ⟨1, fun x y => ?_⟩
        rw [Real.dist_eq, abs_le]
        have hx : 0 ≤ min 1 |x leftEnd| := le_min (by norm_num) (abs_nonneg _)
        have hy : 0 ≤ min 1 |y leftEnd| := le_min (by norm_num) (abs_nonneg _)
        constructor <;>
          linarith [min_le_left (1 : ℝ) |x leftEnd|, min_le_left (1 : ℝ) |y leftEnd|] }
  let u : State := ContinuousMap.const _ 1
  have hz : (∫ v, F v ∂(μ 0 u)) = 1 := by
    rw [hzero, integral_dirac]
    simp [F, u]
  have he : (fun t : ℝ => ∫ v, F v ∂(μ t u)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    calc
      (∫ v, F v ∂(μ t u)) = ∫ _v : State, (0 : ℝ) ∂(μ t u) := by
        apply integral_congr_ae
        filter_upwards [hb t u ht] with v hv
        simp [F, hv, min_eq_right]
      _ = 0 := integral_zero _ _
  have h1 := hcont F u
  rw [hz] at h1
  haveI : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) h1)
