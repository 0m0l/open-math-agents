import OMAStatements.S_mo_284602

open OMA.S_mo_284602
open Filter Function.Periodic

namespace OMA.P_mo_284602

theorem q_mem_ball {z : ℂ} (hz : 0 < z.im) :
    qParam 1 z ∈ Metric.ball 0 1 :=
  mem_ball_zero_iff.mpr (norm_qParam_lt_one one_pos hz)

theorem inv_im_pos {q : ℂ} (hq : q ∈ Metric.ball 0 1) (hne : q ≠ 0) :
    0 < (invQParam 1 q).im := by
  apply (norm_qParam_lt_iff (h := 1) one_pos 0 _).mp
  simpa only [qParam_right_inv one_ne_zero hne, mul_zero, zero_div, Real.exp_zero]
    using mem_ball_zero_iff.mp hq

theorem eventually_im_pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
  tendsto_comap.eventually (eventually_gt_atTop 0)

theorem compose_tendsto {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (nhds (F 0)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  exact (hF.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).continuousAt.tendsto.comp
    ((qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds)

theorem q_periodic : Function.Periodic (qParam 1) 1 := by
  intro z
  simp only [qParam, Complex.ofReal_one, div_one, mul_add, mul_one]
  exact Complex.exp_periodic _

end OMA.P_mo_284602

open OMA.P_mo_284602

theorem OMA.solution : type_of% @OMA.S_mo_284602.main := by
  constructor
  · intro f
    constructor
    · rintro ⟨hp, hd, hb⟩
      have hp' : Function.Periodic f ((1 : ℝ) : ℂ) := by simpa using hp
      refine ⟨cuspFunction 1 f, ?_, funext fun z => (eq_cuspFunction one_ne_zero hp' z).symm⟩
      intro q hq
      apply DifferentiableAt.differentiableWithinAt
      by_cases hne : q = 0
      · subst q
        exact differentiableAt_cuspFunction_zero one_pos hp'
          (eventually_im_pos.mono fun z hz => hd z hz) hb
      · rw [← qParam_right_inv one_ne_zero hne]
        exact differentiableAt_cuspFunction one_ne_zero hp' (hd _ (inv_im_pos hq hne))
    · rintro ⟨F, hF, rfl⟩
      refine ⟨fun z => congrArg F (q_periodic z), ?_, (compose_tendsto hF).isBigO_one ℝ⟩
      intro z hz
      exact (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (q_mem_ball hz))).comp z
        (differentiable_qParam (h := 1) z)
  · intro F hF
    refine ⟨compose_tendsto hF, ?_, ?_⟩
    · intro z hz
      simpa only [sub_zero, smul_eq_mul, mul_assoc]
        using Complex.hasSum_taylorSeries_on_ball hF (q_mem_ball hz)
    · intro G hG heq q hq
      by_cases hne : q = 0
      · subst q
        haveI : NeBot (comap Complex.im atTop) :=
          (inferInstance : NeBot (atTop : Filter ℝ)).comap_of_surj
            (fun x => ⟨(x : ℂ) * Complex.I, by simp⟩)
        exact tendsto_nhds_unique_of_eventuallyEq (compose_tendsto hF) (compose_tendsto hG)
          (eventually_im_pos.mono fun z hz => heq z hz)
      · simpa only [qParam_right_inv one_ne_zero hne] using heq _ (inv_im_pos hq hne)
