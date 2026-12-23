import OMAReductions.R_mo_324112_R1
import Mathlib
open OMA.S_mo_324112 MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_mo_324112_R1.H2 := by
  intro d n _ _ P w i
  have : Nonempty (Fin n) := ⟨i⟩
  have := P.prob
  have le w x i : lowerEnvelope P w x ≤ dist x (P.site i) ^ 2 - w i :=
    ciInf_le (Finite.bddBelow_range _) i
  have half w v x : lowerEnvelope P w x - ‖w - v‖ ≤ lowerEnvelope P v x := le_ciInf fun i => by
    have := (abs_le.1 (norm_le_pi_norm (w - v) i)).1
    have := le w x i
    simp at *
    linarith
  have I w v : Integrable (fun x => lowerEnvelope P w x - lowerEnvelope P v x) P.μ :=
    .of_bound (by unfold lowerEnvelope; fun_prop) ‖w - v‖ (.of_forall fun x => by
      have := half w v x
      have := half v w x
      rw [norm_sub_rev] at this
      exact abs_le.2 (by constructor <;> linarith))
  have M w : MeasurableSet (cell P w i) := by
    simp only [cell, Set.ofPred_forall]
    exact .iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  have C : Continuous (profile P w i) := by
    refine continuous_iff_continuousAt.2 fun u => (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (M _) (fun _ => M _) ?_)
    have (j) (h : j ≠ i) : ∀ᵐ x ∂P.μ, dist x (P.site i) ^ 2 - u ≠ dist x (P.site j) ^ 2 - w j := by
      refine P.ac.ae_le ?_
      by_contra k
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero k
      refine k (measure_mono_null (fun x hx => ?_) (Measure.addHaar_affineSubspace volume
        (.mk' y (Submodule.span ℝ {P.site i - P.site j})ᗮ) fun k => ?_))
      · simp [dist_eq_norm, norm_sub_sq_real, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_sub_right] at *
        linarith
      · have := congr(AffineSubspace.direction $k)
        simp [sub_eq_zero, P.distinct.eq_iff, h.symm] at this
    filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (this j)] with x hx
    refine (eventually_all.2 fun j => ?_).mono fun s hs => forall_congr' hs
    by_cases h : j = i
    · simp [h]
    simp [h]
    rcases lt_or_gt_of_ne (hx j h) with k | k
    · filter_upwards [lt_mem_nhds (sub_lt_comm.1 k)] with s hs
      grind
    · filter_upwards [gt_mem_nhds (lt_sub_comm.1 k)] with s hs
      grind
  have F s t : dual P (Function.update w i s) - dual P (Function.update w i t) ≤ (s - t) * (P.α i - profile P w i t) := by
    have := integral_mono (I (Function.update w i s) (Function.update w i t)) ((integrable_const (t - s)).indicator (M (Function.update w i t))) fun x => by
      by_cases h : x ∈ cell P (Function.update w i t) i
      · have := le (Function.update w i s) x i
        have : _ ≤ lowerEnvelope P (Function.update w i t) x := le_ciInf h
        simp [h] at *
        linarith
      · obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j => dist x (P.site j) ^ 2 - Function.update w i t j)
        have k : j ≠ i := by
          rintro rfl
          exact h fun k => hj.trans_le (le ..)
        have := le (Function.update w i s) x j
        simp [h, k] at *
        exact this.trans_eq hj
    rw [integral_indicator_const _ (M _)] at this
    have e := integral_sub (I (Function.update w i s) 0) (I (Function.update w i t) 0)
    simp [dual, profile, mass, Function.update_apply, Finset.sum_ite, Finset.filter_eq'] at *
    linarith
  refine ⟨C, hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun c hc => ?_)⟩
  filter_upwards [Metric.tendsto_nhds.1 (C.tendsto (w i)) c hc] with s hs
  have a := F s (w i)
  have b := F (w i) s
  have e : profile P w i (w i) = mass P w i := by simp [profile]
  rw [Real.dist_eq] at hs
  have := mul_le_mul_of_nonneg_left hs.le (abs_nonneg (s - w i))
  rw [← abs_mul] at this
  have := abs_le.1 this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_le, ← e]
  constructor <;> linarith
