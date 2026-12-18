import OMAStatements.S_mo_136963
import Mathlib

-- Problem: mo-136963
-- Upstream: https://mathoverflow.net/questions/136963
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set Filter
open scoped ContDiff Topology


open OMA.S_mo_136963

theorem OMA.solution : type_of% @OMA.S_mo_136963.main := by
  intro V H _ _ _ _ _ _ T _ i _ _ A u f u₀ h
  refine ⟨⟨f - A.onTime u, ?_, sub_add_cancel _ _⟩, h.2⟩
  intro φ
  apply ContinuousLinearMap.ext
  intro v
  have hd : MemLp (deriv φ.toFun) 2 (timeMeasure T) :=
    (φ.smooth.continuous_deriv (by simp)).memLp_of_hasCompactSupport φ.compact.deriv
  have hi : Integrable (fun t => deriv φ.toFun t • i (u t)) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((i.comp_memLp u).smul hd)
  have he : ∀ᵐ t ∂timeMeasure T, separatedTest φ v t = φ.toFun t • v := by
    have hp : MemLp φ.toFun 2 (timeMeasure T) :=
      φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
    let L : ℝ →L[ℝ] V := (ContinuousLinearMap.lsmul ℝ ℝ).flip v
    filter_upwards [L.coeFn_compLp (hp.toLp φ.toFun), hp.coeFn_toLp] with t ht ht'
    rw [ht'] at ht
    exact ht
  change -inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v) =
    f (separatedTest φ v) - A.onTime u (separatedTest φ v)
  rw [real_inner_comm, ← integral_inner hi, A.pairing, ← h.1 v φ]
  have ha : (∫ t, A.atTime t (u t) (separatedTest φ v t) ∂timeMeasure T) =
      ∫ t, φ.toFun t * A.atTime t (u t) v ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht, map_smul, smul_eq_mul]
  rw [ha, add_sub_cancel_right]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [real_inner_comm, real_inner_smul_left]
