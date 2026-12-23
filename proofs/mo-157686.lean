import OMAStatements.S_mo_157686
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Topology

private lemma tendsto_pow_mul_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ n * Real.exp (-lam * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ n * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have h2 : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
    Tendsto.const_mul_atTop hlam tendsto_id
  have h3 := (h1.comp h2).const_mul (1 / lam ^ n)
  rw [mul_zero] at h3
  refine h3.congr fun t => ?_
  dsimp only [Function.comp_def]
  rw [mul_pow, neg_mul]
  have hne : lam ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hlam)
  field_simp [hne]

private lemma exp_moment_zero {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => lam * Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume ∧
    (∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t)) = 1 := by
  let F : ℝ → ℝ := fun t => -Real.exp (-lam * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (lam * Real.exp (-lam * t)) t := by
    intro t _
    have he : HasDerivAt (fun s => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam * 1)) t :=
      ((hasDerivAt_id t).const_mul (-lam)).exp
    have hn := he.neg
    have hval : lam * Real.exp (-lam * t) = -(Real.exp (-lam * t) * (-lam * 1)) := by ring
    rw [hval]
    exact hn
  have htend : Tendsto F atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_mul hlam 0).neg
    simpa [F] using h0
  have hint : IntegrableOn (fun t : ℝ => lam * Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
      (fun t ht => hderiv t (le_of_lt ht.out))
      (fun t _ => by positivity)
      htend
  refine ⟨hint, ?_⟩
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using heq

private lemma exp_moment_one {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => t * (lam * Real.exp (-lam * t))) (Ioi (0 : ℝ)) volume ∧
    (∫ t in Ioi (0 : ℝ), t * (lam * Real.exp (-lam * t))) = 1 / lam := by
  let F : ℝ → ℝ := fun t => -(t + 1 / lam) * Real.exp (-lam * t)
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * (lam * Real.exp (-lam * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -(s + 1 / lam)) (-1) t :=
      ((hasDerivAt_id t).add_const (1 / lam)).neg
    have h2 : HasDerivAt (fun s => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam * 1)) t :=
      ((hasDerivAt_id t).const_mul (-lam)).exp
    have hmul := h1.mul h2
    have hval : t * (lam * Real.exp (-lam * t)) =
        -1 * Real.exp (-lam * t) + -(t + 1 / lam) * (Real.exp (-lam * t) * (-lam * 1)) := by
      field_simp [hne]
      ring
    rw [hval]
    exact hmul
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_mul hlam 1).neg
    have h0 := ((tendsto_pow_mul_exp_neg_mul hlam 0).const_mul (-(1 / lam)))
    have hsum := h1.add h0
    simp only [neg_zero, mul_zero, add_zero] at hsum
    refine hsum.congr fun t => ?_
    simp only [F, pow_one, pow_zero, one_mul]
    ring
  have hint : IntegrableOn (fun t : ℝ => t * (lam * Real.exp (-lam * t))) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
      (fun t ht => hderiv t (le_of_lt ht.out))
      (fun t ht => mul_nonneg (le_of_lt ht) (by positivity))
      htend
  refine ⟨hint, ?_⟩
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using heq

private lemma exp_moment_two {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => t ^ 2 * (lam * Real.exp (-lam * t))) (Ioi (0 : ℝ)) volume ∧
    (∫ t in Ioi (0 : ℝ), t ^ 2 * (lam * Real.exp (-lam * t))) = 2 / lam ^ 2 := by
  let F : ℝ → ℝ := fun t => -(t ^ 2 + 2 / lam * t + 2 / lam ^ 2) * Real.exp (-lam * t)
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t ^ 2 * (lam * Real.exp (-lam * t))) t := by
    intro t _
    have hp1 : HasDerivAt (fun s => s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hp1' : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
      have heq : (fun s : ℝ => s ^ 2) = fun s => s * s := funext fun s => sq s
      rw [heq]
      have hv : 2 * t = 1 * t + t * 1 := by ring
      rw [hv]
      exact hp1
    have hp2 : HasDerivAt (fun s => 2 / lam * s) (2 / lam * 1) t :=
      (hasDerivAt_id t).const_mul (2 / lam)
    have h1 : HasDerivAt (fun s => -(s ^ 2 + 2 / lam * s + 2 / lam ^ 2))
        (-(2 * t + 2 / lam * 1)) t :=
      ((hp1'.add hp2).add_const (2 / lam ^ 2)).neg
    have h2 : HasDerivAt (fun s => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam * 1)) t :=
      ((hasDerivAt_id t).const_mul (-lam)).exp
    have hmul := h1.mul h2
    have hval : t ^ 2 * (lam * Real.exp (-lam * t)) =
        -(2 * t + 2 / lam * 1) * Real.exp (-lam * t) +
          -(t ^ 2 + 2 / lam * t + 2 / lam ^ 2) * (Real.exp (-lam * t) * (-lam * 1)) := by
      field_simp [hne]
      ring
    rw [hval]
    exact hmul
  have htend : Tendsto F atTop (𝓝 0) := by
    have h2 := (tendsto_pow_mul_exp_neg_mul hlam 2).neg
    have h1 := (tendsto_pow_mul_exp_neg_mul hlam 1).const_mul (-(2 / lam))
    have h0 := (tendsto_pow_mul_exp_neg_mul hlam 0).const_mul (-(2 / lam ^ 2))
    have hsum := (h2.add h1).add h0
    simp only [neg_zero, mul_zero, add_zero] at hsum
    refine hsum.congr fun t => ?_
    simp only [F, pow_one, pow_zero, one_mul]
    ring
  have hint : IntegrableOn (fun t : ℝ => t ^ 2 * (lam * Real.exp (-lam * t)))
      (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
      (fun t ht => hderiv t (le_of_lt ht.out))
      (fun t _ => by positivity)
      htend
  refine ⟨hint, ?_⟩
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using heq

theorem OMA.solution : type_of% @OMA.S_mo_157686.main := by
  constructor
  · -- Part 1: Gamma process Lévy measure has infinite total mass
    intro hint
    set M : ℝ := ∫ x in Ioi (0 : ℝ), Real.exp (-x) / x
    set ε : ℝ := Real.exp (-(Real.exp 1 * max M 0 + 1))
    have hε_pos : 0 < ε := Real.exp_pos _
    have hε_lt1 : ε < 1 := by
      rw [show (1 : ℝ) = Real.exp 0 by simp]
      apply Real.exp_lt_exp.mpr
      have : 0 ≤ Real.exp 1 * max M 0 := mul_nonneg (le_of_lt (Real.exp_pos 1)) (le_max_right M 0)
      linarith
    have hlog_eq : ∫ x in ε..1, (1 : ℝ) / x = -Real.log ε := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := ε) (b := 1)
        (f := Real.log) (f' := fun x => x⁻¹)
        (fun x hx => by
          rw [uIcc_of_le (le_of_lt hε_lt1)] at hx
          exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hε_pos hx.1)))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le (le_of_lt hε_lt1)]
          exact continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hε_pos hx.1)))
      simpa [one_div] using h1
    have hlb : Real.exp (-1) * (-Real.log ε) ≤ ∫ x in ε..1, Real.exp (-x) / x := by
      rw [← hlog_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (le_of_lt hε_lt1) ?_ ?_ ?_
      · exact (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le (le_of_lt hε_lt1)]
          exact (continuousOn_const.mul (continuousOn_const.div continuousOn_id
            fun x hx => ne_of_gt (lt_of_lt_of_le hε_pos hx.1)))))
      · exact (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le (le_of_lt hε_lt1)]
          exact ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
            fun x hx => ne_of_gt (lt_of_lt_of_le hε_pos hx.1))))
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hε_pos hx.1
        have hexp : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hexp (le_of_lt hxpos)
    have hub : (∫ x in ε..1, Real.exp (-x) / x) ≤ M := by
      rw [intervalIntegral.integral_of_le (le_of_lt hε_lt1)]
      refine setIntegral_mono_set hint ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
          div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hx)
      · exact Filter.Eventually.of_forall fun x hx => lt_trans hε_pos hx.1
    have hlog_val : -Real.log ε = Real.exp 1 * max M 0 + 1 := by
      simp [ε]
    rw [hlog_val] at hlb
    have hcancel : Real.exp (-1) * (Real.exp 1 * max M 0 + 1) = max M 0 + Real.exp (-1) := by
      rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one]
    rw [hcancel] at hlb
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hMle : M ≤ max M 0 := le_max_left M 0
    linarith
  · -- Part 2: Finite-activity compound Poisson inter-jump times Exp(lam)
    intro lam hlam
    obtain ⟨hint0, heq0⟩ := exp_moment_zero hlam
    obtain ⟨hint1, heq1⟩ := exp_moment_one hlam
    obtain ⟨hint2, heq2⟩ := exp_moment_two hlam
    have hvar_eq_fn : (fun t : ℝ => (t - 1 / lam) ^ 2 * (lam * Real.exp (-lam * t))) =
        fun t => t ^ 2 * (lam * Real.exp (-lam * t)) +
          (-(2 / lam)) * (t * (lam * Real.exp (-lam * t))) +
          (1 / lam ^ 2) * (lam * Real.exp (-lam * t)) := by
      ext t
      ring
    have h1c : IntegrableOn (fun t : ℝ => (-(2 / lam)) * (t * (lam * Real.exp (-lam * t))))
        (Ioi (0 : ℝ)) volume := hint1.const_mul _
    have h0c : IntegrableOn (fun t : ℝ => (1 / lam ^ 2) * (lam * Real.exp (-lam * t)))
        (Ioi (0 : ℝ)) volume := hint0.const_mul _
    have h12 : IntegrableOn (fun t : ℝ => t ^ 2 * (lam * Real.exp (-lam * t)) +
        (-(2 / lam)) * (t * (lam * Real.exp (-lam * t)))) (Ioi (0 : ℝ)) volume := hint2.add h1c
    have hint_var : IntegrableOn (fun t : ℝ => (t - 1 / lam) ^ 2 * (lam * Real.exp (-lam * t)))
        (Ioi (0 : ℝ)) volume := by
      rw [hvar_eq_fn]
      exact h12.add h0c
    have heq_var : (∫ t in Ioi (0 : ℝ), (t - 1 / lam) ^ 2 * (lam * Real.exp (-lam * t))) =
        1 / lam ^ 2 := by
      rw [hvar_eq_fn, integral_add h12 h0c, integral_add hint2 h1c,
        integral_const_mul, integral_const_mul, heq2, heq1, heq0]
      have hne : lam ≠ 0 := ne_of_gt hlam
      field_simp [hne]
      ring
    exact ⟨hint0, heq0, hint1, heq1, hint_var, heq_var⟩
