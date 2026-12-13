import OMAStatements.S_mo_486041

open Set Filter
open scoped Topology

namespace BrownianExitContinuity

noncomputable section

theorem candidates_nonempty (p : ℝ → ℝ) (T R x : ℝ) :
    (candidates p T R x).Nonempty := ⟨T, by simp [candidates]⟩

theorem candidate_nonneg (p : ℝ → ℝ) (T R x t : ℝ) (hT : 0 ≤ T)
    (h : t ∈ candidates p T R x) : 0 ≤ t := by
  rcases mem_insert_iff.mp h with rfl | h
  · exact hT
  · exact h.1.1

theorem candidates_bddBelow (p : ℝ → ℝ) (T R x : ℝ) (hT : 0 ≤ T) :
    BddBelow (candidates p T R x) :=
  ⟨0, fun t h => candidate_nonneg p T R x t hT h⟩

theorem exit_in_range (p : ℝ → ℝ) (T R x : ℝ) (hT : 0 ≤ T) :
    stoppedTime p T R x ∈ Icc (0:ℝ) T := by
  exact ⟨le_csInf (candidates_nonempty p T R x) (fun t h => candidate_nonneg p T R x t hT h),
    csInf_le (candidates_bddBelow p T R x hT) (by simp [candidates])⟩

theorem before_exit (p : ℝ → ℝ) (T R x t : ℝ) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hbefore : t < stoppedTime p T R x) : |x+p t| < R := by
  by_contra! violate
  have hle : t ≤ T := hbefore.le.trans (exit_in_range p T R x hT).2
  have candidate : t ∈ candidates p T R x := mem_insert_of_mem _ ⟨⟨ht,hle⟩, violate⟩
  exact (not_le_of_gt hbefore) (csInf_le (candidates_bddBelow p T R x hT) candidate)

theorem before_stays_before (p : ℝ → ℝ) (hp : Continuous p) (T R x a : ℝ)
    (hT : 0 ≤ T) (ha : a < stoppedTime p T R x) :
    ∀ᶠ y in 𝓝 x, a < stoppedTime p T R y := by
  by_cases below : a < 0
  · exact Eventually.of_forall fun y => below.trans_le (exit_in_range p T R y hT).1
  · let u := (a+stoppedTime p T R x)/2
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hau : a < u := by dsimp [u]; linarith
    have hut : u < stoppedTime p T R x := by dsimp [u]; linarith
    have huT := hut.le.trans (exit_in_range p T R x hT).2
    let f := fun t => |x+p t|
    have fc : Continuous f := (continuous_const.add hp).abs
    obtain ⟨v, hv, maxv⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hu0) fc.continuousOn
    have margin : f v < R := before_exit p T R x v hT hv.1 (hv.2.trans_lt hut)
    have ev : ∀ᶠ y : ℝ in 𝓝 x, dist y x < R-f v :=
      Metric.ball_mem_nhds x (sub_pos.mpr margin)
    filter_upwards [ev] with y close
    apply hau.trans_le
    apply le_csInf (candidates_nonempty p T R y)
    intro t cand
    rcases mem_insert_iff.mp cand with rfl | cand
    · exact huT
    · by_contra! tooSoon
      have ht : t ∈ Icc (0:ℝ) u := ⟨cand.1.1,tooSoon.le⟩
      have safe := calc
        |y+p t| = |(x+p t)+(y-x)| := by congr 1; ring
        _ ≤ f t + |y-x| := abs_add_le _ _
        _ < R := by
          have up : f t ≤ f v := maxv ht
          rw [Real.dist_eq] at close
          linarith
      exact (not_lt_of_ge cand.2) safe

theorem after_stays_after (p : ℝ → ℝ) (T R x b : ℝ) (hT : 0 ≤ T)
    (cross : strictCrossing p T R x) (hbefore : stoppedTime p T R x < b) :
    ∀ᶠ y in 𝓝 x, stoppedTime p T R y < b := by
  by_cases past : T < b
  · exact Eventually.of_forall fun y => (exit_in_range p T R y hT).2.trans_lt past
  · obtain ⟨t, ht, htb, beyond⟩ := cross b hbefore (le_of_not_gt past)
    have c : Continuous (fun y : ℝ => |y+p t|) :=
      (continuous_id.add continuous_const).abs
    have ev : ∀ᶠ y in 𝓝 x, R < |y+p t| :=
      tendsto_const_nhds.eventually_lt (c.continuousAt (x := x)) beyond
    filter_upwards [ev] with y h
    exact (csInf_le (candidates_bddBelow p T R y hT)
      (mem_insert_of_mem _ ⟨ht,h.le⟩)).trans_lt htb

theorem path_continuity (p : ℝ → ℝ) (hp : Continuous p) (T R x : ℝ)
    (hT : 0 ≤ T) (cross : strictCrossing p T R x) :
    ContinuousAt (stoppedTime p T R) x ∧ ContinuousAt (stoppedPair p T R) x := by
  have ht : ContinuousAt (stoppedTime p T R) x := by
    exact tendsto_order.2 ⟨fun a => before_stays_before p hp T R x a hT,
      fun b => after_stays_after p T R x b hT cross⟩
  exact ⟨ht, ht.prodMk (continuousAt_id.add (hp.continuousAt.comp ht))⟩


end

end BrownianExitContinuity

open Set Filter MeasureTheory
open scoped Topology

namespace BrownianExitContinuity

noncomputable section

theorem bounded_test {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℝ → ℝ) (T R x : ℝ) (hT : 0 ≤ T)
    (regular : ∀ᵐ ω ∂μ, Continuous (path ω) ∧ strictCrossing (path ω) T R x)
    (test : ℝ × ℝ → ℝ) (hc : Continuous test) (B : ℝ)
    (bound : ∀ z, ‖test z‖ ≤ B)
    (meas : ∀ y, Measurable fun ω => stoppedPair (path ω) T R y) :
    ContinuousAt (fun y => ∫ ω, test (stoppedPair (path ω) T R y) ∂μ) x := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun y => (hc.measurable.comp (meas y)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => ae_of_all μ fun ω => bound _
  · exact integrable_const _
  · filter_upwards [regular] with ω reg
    exact hc.continuousAt.comp (path_continuity (path ω) reg.1 T R x hT reg.2).2

theorem weighted_identity (d u t : ℝ) (ht : 0 < t) :
    t*Real.exp (u^2/(2*t))*hitShape d t = weightedShape d u t := by
  have power : t*t^(-(3:ℝ)/2) = t^(-(1:ℝ)/2) := by
    calc
      _ = t^(1:ℝ)*t^(-(3:ℝ)/2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht]; congr 1; norm_num
  have exp_eq : Real.exp (u^2/(2*t))*Real.exp (-d^2/(2*t)) =
      Real.exp ((u^2-d^2)/(2*t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = d*(t*t^(-(3:ℝ)/2))*(Real.exp (u^2/(2*t))*Real.exp (-d^2/(2*t))) := by unfold hitShape; ring
    _ = _ := by rw [power, exp_eq, weightedShape]

theorem weighted_at_cutoff (d T : ℝ) (hT : 0 < T) :
    IntegrableOn (weightedShape d d) (Ioo (0:ℝ) T) := by
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1:ℝ)/2) hT).2 (by norm_num)
  have same : weightedShape d d = fun x => d*x^(-(1:ℝ)/2) := by
    funext x
    simp [weightedShape]
  rw [same]
  exact hi.const_mul d

theorem weighted_beyond_cutoff (d u T : ℝ) (hd : 0 < d) (hu : d < u) (hT : 0 < T) :
    ¬ IntegrableOn (weightedShape d u) (Ioo (0:ℝ) T) := by
  intro hi
  let c := (u^2-d^2)/2
  have hc : 0 < c := by dsimp [c]; nlinarith [mul_pos (sub_pos.mpr hu) (add_pos (hd.trans hu) hd)]
  have coeff : 0 < d*c := mul_pos hd hc
  have lower : IntegrableOn (fun t => (d*c)*t^(-(3:ℝ)/2)) (Ioo (0:ℝ) T) := by
    have meas : Measurable (fun t : ℝ => (d*c)*t^(-(3:ℝ)/2)) := by fun_prop
    apply hi.mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg coeff.le (Real.rpow_nonneg ht.1.le _))]
    have expBound : c/t ≤ Real.exp (c/t) := by linarith [Real.add_one_le_exp (c/t)]
    have pow_eq : t^(-(1:ℝ)/2)/t = t^(-(3:ℝ)/2) := by
      calc
        _ = t^(-(1:ℝ)/2) / t^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub ht.1]; congr 1; norm_num
    calc
      _ = (d*t^(-(1:ℝ)/2))*(c/t) := by rw [← pow_eq]; ring
      _ ≤ d*t^(-(1:ℝ)/2)*Real.exp (c/t) :=
        mul_le_mul_of_nonneg_left expBound (mul_nonneg hd.le (Real.rpow_nonneg ht.1.le _))
      _ = weightedShape d u t := by
        have exponent : c/t = (u^2-d^2)/(2*t) := by dsimp [c]; field_simp [ht.1.ne']
        rw [exponent, weightedShape]
  have final : IntegrableOn (fun t => t^(-(3:ℝ)/2)) (Ioo (0:ℝ) T) := by
    have h := lower.const_mul (d*c)⁻¹
    have same : (fun t : ℝ => (d*c)⁻¹ * ((d*c)*t^(-(3:ℝ)/2))) =
        (fun t : ℝ => t^(-(3:ℝ)/2)) := by
      funext t
      rw [← mul_assoc, inv_mul_cancel₀ coeff.ne', one_mul]
    rwa [same] at h
  have impossible := (intervalIntegral.integrableOn_Ioo_rpow_iff (s:= -(3:ℝ)/2) hT).1 final
  norm_num at impossible

theorem far_hit_small (d D : ℝ) (hd : 0 < d) (hD : d < D) :
    ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → hitShape D t ≤ hitShape d t/2 := by
  let c := (D^2-d^2)/2
  have D0 := hd.trans hD
  have hc : 0 < c := by dsimp [c]; nlinarith [mul_pos (sub_pos.mpr hD) (add_pos D0 hd)]
  refine ⟨c*d/(2*D), by positivity, ?_⟩
  intro t ht hsmall
  have small : D*(t/c) ≤ d/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*D)).1 hsmall
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hc).2 (by linarith [h])
  have est : Real.exp (-c/t) ≤ t/c := by
    have expBound : c/t ≤ Real.exp (c/t) := by linarith [Real.add_one_le_exp (c/t)]
    have inv := inv_le_inv₀ (Real.exp_pos (c/t)) (div_pos hc ht)
    simpa only [← Real.exp_neg, neg_div, inv_div] using inv.2 expBound
  have step : D*Real.exp (-c/t) ≤ d/2 :=
    (mul_le_mul_of_nonneg_left est D0.le).trans small
  have identity : Real.exp (-D^2/(2*t)) = Real.exp (-c/t)*Real.exp (-d^2/(2*t)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  unfold hitShape
  rw [identity]
  have factor := mul_le_mul_of_nonneg_right step
    (mul_nonneg (Real.rpow_nonneg ht.le (-(3:ℝ)/2)) (Real.exp_pos (-d^2/(2*t))).le)
  linarith [factor]


end

end BrownianExitContinuity

open BrownianExitContinuity in
theorem OMA.solution : type_of% @OMA.S_mo_486041.main :=
  ⟨path_continuity, fun Ω _ => @bounded_test Ω _, weighted_identity,
    weighted_at_cutoff, weighted_beyond_cutoff, far_hit_small⟩
