import OMAStatements.S_arxiv_2304_04823
import Mathlib

namespace OMA.P_arxiv_2304_04823

open MeasureTheory Filter Topology OMA.S_arxiv_2304_04823

lemma sechSq_eq (x : ℝ) : sechSq x = 1 - Real.tanh x ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := Real.cosh_sq_sub_sinh_sq x
  rw [sechSq, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

lemma sechSq_nonneg (x : ℝ) : 0 ≤ sechSq x := by
  unfold sechSq; positivity

lemma sechSq_le_one (x : ℝ) : sechSq x ≤ 1 := by
  rw [sechSq_eq]; nlinarith [sq_nonneg (Real.tanh x)]

lemma continuous_sechSq : Continuous sechSq := by
  unfold sechSq
  exact continuous_const.div (Real.continuous_cosh.pow 2)
    (fun x => by have := Real.cosh_pos x; positivity)

lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (sechSq x) x := by
  have hfun : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [hfun]
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine h.congr_deriv ?_
  unfold sechSq
  have := Real.cosh_sq_sub_sinh_sq x
  congr 1
  nlinarith

lemma tanh_eq_alt (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have he : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos x
  rw [Real.tanh_eq, he, Real.exp_neg]
  field_simp
  ring

lemma tendsto_tanh_atTop' : Tendsto Real.tanh atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have h2 : Tendsto (fun x : ℝ => 2 / (Real.exp (2 * x) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at h3
  refine h3.congr (fun x => ?_)
  rw [tanh_eq_alt]

lemma tendsto_tanh_atBot' : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (2 * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have h2 : Tendsto (fun x : ℝ => 1 - 2 / (Real.exp (2 * x) + 1)) atBot
      (𝓝 (1 - 2 / (0 + 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div (h1.add tendsto_const_nhds) (by norm_num))
  have h4 : (1 : ℝ) - 2 / (0 + 1) = -1 := by norm_num
  rw [h4] at h2
  refine h2.congr (fun x => ?_)
  rw [tanh_eq_alt]

lemma integrable_sechSq : Integrable sechSq := by
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (μ := volume)
    (a := fun i : ℝ => -i) (b := fun i : ℝ => i) 2 (fun i => ?_) tendsto_neg_atTop_atBot
    tendsto_id ?_
  · exact (continuous_sechSq.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Eventually.of_forall (fun i => ?_)
    have hn : (fun x => ‖sechSq x‖) = sechSq := by
      funext x; rw [Real.norm_eq_abs, abs_of_nonneg (sechSq_nonneg x)]
    simp only [hn]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_tanh' x)
      (continuous_sechSq.intervalIntegrable _ _)]
    have := Real.tanh_lt_one i
    have := Real.neg_one_lt_tanh (-i)
    linarith

lemma abs_bound (a b c d s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |(a * s + b * s ^ 2) * (c + d * s)| ≤ (|a| + |b|) * (|c| + |d|) * s := by
  have e : (a * s + b * s ^ 2) * (c + d * s) = s * ((a + b * s) * (c + d * s)) := by ring
  have hab : |a + b * s| ≤ |a| + |b| := by
    calc |a + b * s| ≤ |a| + |b * s| := abs_add_le _ _
      _ = |a| + |b| * s := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ |a| + |b| := by nlinarith [abs_nonneg b]
  have hcd : |c + d * s| ≤ |c| + |d| := by
    calc |c + d * s| ≤ |c| + |d * s| := abs_add_le _ _
      _ = |c| + |d| * s := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ |c| + |d| := by nlinarith [abs_nonneg d]
  rw [e, abs_mul, abs_mul, abs_of_nonneg h0]
  have := mul_le_mul hab hcd (abs_nonneg _) (by positivity)
  nlinarith

lemma integrable_index (ε : ℝ) : Integrable (indexIntegrand ε) := by
  refine Integrable.mono' (integrable_sechSq.const_mul
    ((|1 - 4 * ε ^ 2| + |6 * ε ^ 2|) * (|-(1 + 2 * ε ^ 2) / 2| + |(3 / 2) * ε ^ 2|)))
    ?_ (Eventually.of_forall (fun x => ?_))
  · unfold indexIntegrand
    have hs := continuous_sechSq
    exact (by fun_prop : Continuous fun x => ((1 - 4 * ε ^ 2) * sechSq x + 6 * ε ^ 2 * sechSq x ^ 2) *
      (-(1 + 2 * ε ^ 2) / 2 + (3 / 2) * ε ^ 2 * sechSq x)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_bound _ _ _ _ _ (sechSq_nonneg x) (sechSq_le_one x)

noncomputable def Pf (ε t : ℝ) : ℝ :=
  ((1 - 4 * ε ^ 2) + 6 * ε ^ 2) * (-(1 + 2 * ε ^ 2) / 2 + (3 / 2) * ε ^ 2) * t
  - ((1 - 4 * ε ^ 2) * ((3 / 2) * ε ^ 2) + 6 * ε ^ 2 * (-(1 + 2 * ε ^ 2) / 2)
      + 2 * (6 * ε ^ 2) * ((3 / 2) * ε ^ 2)) / 3 * t ^ 3
  + (6 * ε ^ 2) * ((3 / 2) * ε ^ 2) / 5 * t ^ 5

lemma continuous_Pf (ε : ℝ) : Continuous (Pf ε) := by
  unfold Pf; fun_prop

lemma hasDerivAt_F (ε x : ℝ) :
    HasDerivAt (fun y => Pf ε (Real.tanh y)) (indexIntegrand ε x) x := by
  have hT := hasDerivAt_tanh' x
  have h := (((hT.const_mul (((1 - 4 * ε ^ 2) + 6 * ε ^ 2) *
      (-(1 + 2 * ε ^ 2) / 2 + (3 / 2) * ε ^ 2))).sub ((hT.pow 3).const_mul
      (((1 - 4 * ε ^ 2) * ((3 / 2) * ε ^ 2) + 6 * ε ^ 2 * (-(1 + 2 * ε ^ 2) / 2)
      + 2 * (6 * ε ^ 2) * ((3 / 2) * ε ^ 2)) / 3))).add ((hT.pow 5).const_mul
      ((6 * ε ^ 2) * ((3 / 2) * ε ^ 2) / 5)))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pf, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  · unfold indexIntegrand
    simp only [show (3 : ℕ) - 1 = 2 from rfl, show (5 : ℕ) - 1 = 4 from rfl]
    rw [sechSq_eq]
    push_cast
    ring

theorem solution_main : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  refine ⟨integrable_index ε, ?_⟩
  have hbot : Tendsto (fun y => Pf ε (Real.tanh y)) atBot (𝓝 (Pf ε (-1))) :=
    ((continuous_Pf ε).tendsto (-1)).comp tendsto_tanh_atBot'
  have htop : Tendsto (fun y => Pf ε (Real.tanh y)) atTop (𝓝 (Pf ε 1)) :=
    ((continuous_Pf ε).tendsto 1).comp tendsto_tanh_atTop'
  rw [integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_F ε x) (integrable_index ε)
    hbot htop]
  unfold Pf
  ring

end OMA.P_arxiv_2304_04823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main :=
  OMA.P_arxiv_2304_04823.solution_main
