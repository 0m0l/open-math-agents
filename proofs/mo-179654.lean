import OMAStatements.S_mo_179654
import Mathlib

-- ID: mo-179654
-- UTC: 2026-12-23T22:21:46Z
-- SHA: ff1f59be845195647e272dc53cfc70f01c4e858b
-- Model: GPT-6

open MeasureTheory Set OMA.S_mo_179654.Parabolic
open scoped RealInnerProductSpace

set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179654.main) := by
  intro H
  let I := Ioo (0 : ℝ) 2
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let u := fun z : ℝ × ℝ => if z.1 = 1 then (0 : ℝ) else -z.1
  let A := fun _ : ℝ × ℝ => ContinuousLinearMap.id ℝ ℝ
  have hm : μ (I ×ˢ I) = ENNReal.ofReal 2 * ENNReal.ofReal 2 := by
    simp [μ, I, Measure.prod_prod, Real.volume_Ioo]
  haveI : IsFiniteMeasure (μ.restrict (I ×ˢ I)) := by
    rw [isFiniteMeasure_restrict, hm]
    finiteness
  have avoid : ∀ a : ℝ, ∀ᵐ t : ℝ, t ≠ a := by
    intro a
    rw [ae_iff]
    simp
  have av : ∀ a : ℝ, ∀ᵐ z ∂μ.restrict (I ×ˢ I), z.1 ≠ a := by
    intro a
    apply ae_restrict_of_ae
    exact Measure.quasiMeasurePreserving_fst.ae (avoid a)
  have he : ∀ (p : ℝ → ℝ), tsupport p ⊆ I → p 0 = 0 ∧ p 2 = 0 := by
    intro p hp
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _) (hp h).1),
      image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _) (hp h).2)⟩
  have hi : ∀ g : ℝ → ℝ, (∫ t in I, g t) = ∫ t in (0 : ℝ)..2, g t := by
    intro g
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    unfold I
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hw : WeakSubsolution volume I 2 A (fun _ => 0) (fun _ => 0) (fun _ => -1) u := by
    refine ⟨memLp_const _, memLp_const _, memLp_const _, ⟨1, by norm_num, ?_⟩,
      memLp_const _, Filter.Eventually.of_forall (fun _ => by norm_num), ?_,
      fun _ => 0, memLp_const _, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ v => by simp [A]
    · refine MemLp.of_bound (by
        apply (continuous_fst.neg.aestronglyMeasurable :
          AEStronglyMeasurable (fun z : ℝ × ℝ => -z.1) (μ.restrict (I ×ˢ I))).congr
        filter_upwards [av 1] with z hz
        simp [u, hz]) 2 ?_
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioo.prod measurableSet_Ioo :
          MeasurableSet (I ×ˢ I))] with z hz
      simp only [u]
      split
      · norm_num
      · rw [norm_neg, Real.norm_eq_abs, abs_of_pos hz.1.1]
        exact hz.1.2.le
    · refine Filter.Eventually.of_forall ?_
      intro t q hq _ hs v
      have hd : (∫ x in I, deriv q x) = 0 := by
        rw [hi, intervalIntegral.integral_deriv_eq_sub
          (fun x _ => hq.differentiable (by simp) x)
          ((hq.continuous_deriv (by simp)).intervalIntegrable _ _), (he q hs).1, (he q hs).2, sub_zero]
      have hv : ∀ x, fderiv ℝ q x v = v * deriv q x := by
        intro x
        rw [(hq.differentiable (by simp) x).hasDerivAt.hasFDerivAt.fderiv]
        rfl
      simp only [u, hv, integral_const_mul, hd, inner_zero_left, zero_mul,
        integral_zero, neg_zero, mul_zero]
    · intro p hp _ hs q _ _ _
      have ht : (∫ t in I, (if t = 1 then (0 : ℝ) else -t) * deriv p t) = ∫ t in I, p t := by
        calc
          _ = ∫ t in I, -t * deriv p t := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_of_ae (s := I) (avoid 1)] with t h
            rw [if_neg h]
          _ = _ := by
            rw [hi, hi, intervalIntegral.integral_mul_deriv_eq_deriv_mul
              (u := fun t : ℝ => -t) (u' := fun _ => -1) (v := p)
              (fun t _ => (hasDerivAt_id' t).neg)
              (fun t _ => (hp.differentiable (by simp) t).hasDerivAt)
              intervalIntegrable_const ((hp.continuous_deriv (by simp)).intervalIntegrable _ _)]
            simp [(he p hs).2]
      rw [← integral_neg]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      unfold I at ht
      simp only [u, ht, inner_zero_left, zero_mul, sub_zero, map_zero, neg_mul,
        one_mul, integral_neg, integral_const_mul, neg_neg]
      rw [mul_comm]
  have hx : InteriorMax μ (I ×ˢ I) u := by
    refine ⟨(1,1), by norm_num [I], 0, Or.inl ⟨by simp [u], ?_⟩⟩
    intro z hz
    simp only [u]
    split
    · exact le_rfl
    · exact neg_nonpos.mpr hz.1.1.le
  obtain ⟨k,hk⟩ := H ℝ volume I isOpen_Ioo (isConnected_Ioo (by norm_num)) 2
    (by norm_num) A _ _ _ u hw hx
  have hf : ∀ᵐ _z ∂μ.restrict (I ×ˢ I), False := by
    filter_upwards [av 1, av (-k), hk] with z h1 h2 h3
    simp only [u, if_neg h1] at h3
    exact h2 (by linarith)
  rw [ae_iff] at hf
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ, hm] at hf
  norm_num at hf
