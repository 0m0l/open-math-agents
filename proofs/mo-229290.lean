import OMAStatements.S_mo_229290
import Mathlib

open MeasureTheory Filter Set Complex
open scoped Topology

namespace M229


noncomputable def ff (c : ℂ) (x : ℝ) : ℂ := cexp (c * (x:ℂ)^2 + I * x)
noncomputable def DD (c : ℂ) (x : ℝ) : ℂ := 2 * c * x + I
noncomputable def QQ (c : ℂ) (x : ℝ) : ℂ := ff c x * (1 / DD c x + 2 * c / DD c x ^ 3)

lemma norm_ff (c : ℂ) (x : ℝ) : ‖ff c x‖ = Real.exp (c.re * x^2) := by
  unfold ff; rw [Complex.norm_exp]; congr 1
  simp [pow_two]

lemma norm_ff_le (c : ℂ) (hc : c.re ≤ 0) (x : ℝ) : ‖ff c x‖ ≤ 1 := by
  rw [norm_ff]; apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg x)

lemma DD_im (c : ℂ) (hc : c.im = 1) (x : ℝ) : (DD c x).im = 2*x+1 := by
  simp [DD, hc]

lemma norm_DD (c : ℂ) (hc : c.im = 1) (x : ℝ) (hx : 0 ≤ x) : 2 * x + 1 ≤ ‖DD c x‖ := by
  have := Complex.abs_im_le_norm (DD c x)
  rw [DD_im c hc] at this; rwa [abs_of_nonneg (by linarith)] at this

lemma DD_ne (c : ℂ) (hc : c.im = 1) (x : ℝ) (hx : 0 ≤ x) : DD c x ≠ 0 := by
  intro h; have := norm_DD c hc x hx; rw [h, norm_zero] at this; linarith

lemma ff_cont (c : ℂ) : Continuous (ff c) := by
  unfold ff; fun_prop

lemma ff_int (c : ℂ) (hc : c.re < 0) : Integrable (ff c) := by
  refine (integrable_cexp_quadratic' hc I 0).congr ?_
  filter_upwards with x; simp [ff]

lemma hasDerivAt_QQ (c : ℂ) (hc : c.im = 1) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (QQ c) (ff c x - 12 * c^2 * ff c x / DD c x ^ 4) x := by
  have hD : (2 * c * (x:ℂ) + I) ≠ 0 := DD_ne c hc x hx
  have h1 : HasDerivAt (fun z : ℂ => c * z^2 + I * z) (c * (2 * x) + I) (x:ℂ) := by
    exact (((hasDerivAt_pow 2 (x:ℂ)).const_mul c).add
      ((hasDerivAt_id (x:ℂ)).const_mul I)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun z : ℂ => 2 * c * z + I) (2 * c) (x:ℂ) := by
    exact (((hasDerivAt_id (x:ℂ)).const_mul (2*c)).add_const I).congr_deriv (by simp)
  have h3 := h1.cexp
  have h4 : HasDerivAt (fun z : ℂ => (2*c*z+I)⁻¹) (-(2*c) / (2*c*x+I)^2) (x:ℂ) := h2.inv hD
  have h5 : HasDerivAt (fun z : ℂ => ((2*c*z+I)^3)⁻¹)
      (-(3*(2*c*x+I)^2*(2*c)) / ((2*c*x+I)^3)^2) (x:ℂ) := by
    exact ((h2.pow 3).inv (pow_ne_zero 3 hD)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
  have h6 := h3.mul (h4.add (h5.const_mul (2*c)))
  have h7 := h6.comp_ofReal
  unfold QQ ff DD
  convert h7 using 1
  · ext y; simp [div_eq_mul_inv]
  · simp only [Pi.add_apply]
    rw [show c * (2 * (x:ℂ)) + I = 2*c*x + I by ring]
    generalize 2*c*(x:ℂ) + I = D at hD ⊢
    generalize cexp (c * ↑x ^ 2 + I * ↑x) = F
    field_simp
    ring

lemma inv_DD_le (c : ℂ) (hc : c.im = 1) (x : ℝ) (hx : 0 < x) : ‖DD c x‖⁻¹ ≤ (2*x)⁻¹ := by
  have := norm_DD c hc x hx.le
  exact inv_anti₀ (by positivity) (by linarith)

lemma gg_bound (c : ℂ) (hre : c.re ≤ 0) (him : c.im = 1) (hn : ‖c‖ ≤ 2) (x : ℝ) (hx : 0 < x) :
    ‖12 * c^2 * ff c x / DD c x ^ 4‖ ≤ 3 * x ^ (-4:ℝ) := by
  have h1 := inv_DD_le c him x hx
  have h2 := norm_ff_le c hre x
  have hD : 0 < ‖DD c x‖ := norm_pos_iff.mpr (DD_ne c him x hx.le)
  rw [Real.rpow_neg hx.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, div_eq_mul_inv, ← inv_pow]
  have h3 : (‖DD c x‖⁻¹)^4 ≤ ((2*x)⁻¹)^4 := pow_le_pow_left₀ (by positivity) h1 4
  have h4 : ‖c‖^2 ≤ 4 := by nlinarith [norm_nonneg c]
  have h5 : ((2*x)⁻¹)^4 = (x^4)⁻¹ / 16 := by field_simp; ring
  rw [h5] at h3
  have : ‖(12:ℂ)‖ = 12 := by simp
  rw [this]
  calc 12 * ‖c‖ ^ 2 * ‖ff c x‖ * (‖DD c x‖⁻¹)^4 ≤ 12 * 4 * 1 * ((x^4)⁻¹ / 16) := by
        gcongr
    _ = 3 * (x^4)⁻¹ := by ring

lemma gg_cont (c : ℂ) (hc : c.im = 1) (y : ℝ) (hy : 0 ≤ y) :
    ContinuousOn (fun x => 12 * c^2 * ff c x / DD c x ^ 4) (Ioi y) := by
  apply ContinuousOn.div
  · exact (continuous_const.mul (ff_cont c)).continuousOn
  · exact (by unfold DD; fun_prop : Continuous fun x => DD c x ^ 4).continuousOn
  · intro x hx; exact pow_ne_zero _ (DD_ne c hc x (by linarith [hx.out]))

lemma gg_int (c : ℂ) (hre : c.re ≤ 0) (him : c.im = 1) (hn : ‖c‖ ≤ 2) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun x => 12 * c^2 * ff c x / DD c x ^ 4) (Ioi y) := by
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hy).const_mul 3)
    ((gg_cont c him y hy.le).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact gg_bound c hre him hn x (lt_trans hy hx)

lemma QQ_norm (c : ℂ) (hre : c.re ≤ 0) (him : c.im = 1) (hn : ‖c‖ ≤ 2) (x : ℝ) (hx : 0 < x) :
    ‖QQ c x‖ ≤ (2*x)⁻¹ + 4 * ((2*x)⁻¹)^3 := by
  have h1 := inv_DD_le c him x hx
  have h2 := norm_ff_le c hre x
  unfold QQ
  rw [norm_mul]
  have h3 : ‖1 / DD c x + 2 * c / DD c x ^ 3‖ ≤ (2*x)⁻¹ + 4 * ((2*x)⁻¹)^3 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_one, one_div]; exact h1
    · rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv, ← inv_pow]
      have : ‖(2:ℂ)‖ = 2 := by simp
      rw [this]
      have h3 : (‖DD c x‖⁻¹)^3 ≤ ((2*x)⁻¹)^3 := pow_le_pow_left₀ (by positivity) h1 3
      nlinarith [norm_nonneg c, pow_nonneg (inv_nonneg.mpr (norm_nonneg (DD c x))) 3]
  calc ‖ff c x‖ * ‖1 / DD c x + 2 * c / DD c x ^ 3‖ ≤ 1 * ((2*x)⁻¹ + 4 * ((2*x)⁻¹)^3) := by
        gcongr
    _ = _ := one_mul _

lemma QQ_tendsto (c : ℂ) (hre : c.re < 0) (him : c.im = 1) (hn : ‖c‖ ≤ 2) :
    Tendsto (QQ c) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ => Real.exp (c.re * x^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg hre)
  have h5 : Tendsto (fun x : ℝ => 5 * Real.exp (c.re * x^2)) atTop (𝓝 0) := by
    simpa using hexp.const_mul 5
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h1 := inv_DD_le c him x (by linarith)
  unfold QQ; rw [norm_mul, norm_ff]
  have h3 : ‖1 / DD c x + 2 * c / DD c x ^ 3‖ ≤ 5 := by
    have hD : 1 ≤ ‖DD c x‖ := by have := norm_DD c him x (by linarith); linarith
    have hi : ‖DD c x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, one_div, norm_div, norm_mul, norm_pow, div_eq_mul_inv, ← inv_pow]
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this]
    have h3 : (‖DD c x‖⁻¹)^3 ≤ 1 := pow_le_one₀ (by positivity) hi
    nlinarith [norm_nonneg c, pow_nonneg (inv_nonneg.mpr (norm_nonneg (DD c x))) 3]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

lemma tail_formula (c : ℂ) (hre : c.re < 0) (him : c.im = 1) (hn : ‖c‖ ≤ 2) (y : ℝ) (hy : 1 ≤ y) :
    (∫ x in Ioi y, ff c x) + QQ c y = ∫ x in Ioi y, 12 * c^2 * ff c x / DD c x ^ 4 := by
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0)
    (fun x hx => hasDerivAt_QQ c him x (by linarith [hx.out]))
    (((ff_int c hre).integrableOn).sub (gg_int c hre.le him hn y (by linarith)))
    (QQ_tendsto c hre him hn)
  rw [integral_sub (ff_int c hre).integrableOn (gg_int c hre.le him hn y (by linarith))] at hI
  linear_combination hI

lemma tail_bound (c : ℂ) (hre : c.re < 0) (him : c.im = 1) (hn : ‖c‖ ≤ 2) (y : ℝ) (hy : 1 ≤ y) :
    ‖(∫ x in Ioi y, ff c x) + QQ c y‖ ≤ (y^3)⁻¹ := by
  rw [tail_formula c hre him hn y hy]
  have hy0 : 0 < y := by linarith
  have hb := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hy0).const_mul 3
  refine (norm_integral_le_of_norm_le hb ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun x hx => gg_bound c hre.le him hn x (lt_trans hy0 hx)))).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hy0]
  rw [show (-4:ℝ) + 1 = -3 by norm_num, Real.rpow_neg hy0.le,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  push_cast; ring

lemma tail_norm (c : ℂ) (hre : c.re < 0) (him : c.im = 1) (hn : ‖c‖ ≤ 2) (y : ℝ) (hy : 1 ≤ y) :
    ‖∫ x in Ioi y, ff c x‖ ≤ 2 * y⁻¹ := by
  have h1 := tail_bound c hre him hn y hy
  have h2 := QQ_norm c hre.le him hn y (by linarith)
  have h3 : ‖∫ x in Ioi y, ff c x‖ ≤ ‖(∫ x in Ioi y, ff c x) + QQ c y‖ + ‖QQ c y‖ := by
    have := norm_sub_le ((∫ x in Ioi y, ff c x) + QQ c y) (QQ c y)
    simpa using this
  have hy0 : 0 < y := by linarith
  have e1 : (2*y)⁻¹ = y⁻¹ / 2 := by field_simp
  have e2 : (y^3)⁻¹ ≤ y⁻¹ := by
    apply inv_anti₀ hy0; nlinarith [mul_le_mul hy hy zero_le_one hy0.le]
  have e3 : ((2*y)⁻¹)^3 = (y^3)⁻¹ / 8 := by field_simp; ring
  linarith



lemma antitone3 (x : Fin 3 → ℝ) : Antitone x ↔ x 1 ≤ x 0 ∧ x 2 ≤ x 1 := by
  constructor
  · intro h; exact ⟨h (by decide), h (by decide)⟩
  · rintro ⟨h1, h2⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def] <;> linarith

noncomputable def e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 1).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

lemma e3_mp : MeasurePreserving e3 := by
  unfold e3
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

lemma e3_apply (x : Fin 3 → ℝ) : e3 x = (x 1, (x 0, x 2)) := by
  simp [e3, MeasurableEquiv.piFinSuccAbove_apply]
  rfl

lemma chamber (F1 F2 F3 : ℝ → ℂ) (c1 : Continuous F1) (c2 : Continuous F2) (c3 : Continuous F3)
    (h1 : Integrable F1) (h2 : Integrable F2) (h3 : Integrable F3) :
    ∫ x in {x : Fin 3 → ℝ | Antitone x}, F1 (x 0) * F2 (x 1) * F3 (x 2) =
      ∫ y, F2 y * ((∫ u in Ici y, F1 u) * (∫ v in Iic y, F3 v)) ∧
    Integrable (fun y => F2 y * ((∫ u in Ici y, F1 u) * (∫ v in Iic y, F3 v))) := by
  set Q : ℝ × ℝ × ℝ → ℂ := fun p => if p.1 ≤ p.2.1 then (if p.2.2 ≤ p.1 then
    F2 p.1 * (F1 p.2.1 * F3 p.2.2) else 0) else 0 with hQ
  have hS : {x : Fin 3 → ℝ | Antitone x} = {x | x 1 ≤ x 0} ∩ {x | x 2 ≤ x 1} := by
    ext x; simp [antitone3]
  have hSm : MeasurableSet ({x | x 1 ≤ x 0} ∩ {x | x 2 ≤ x 1} : Set (Fin 3 → ℝ)) :=
    (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1))
  have hQm : Measurable Q := by
    apply Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
    · apply Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst)
      · exact (c2.measurable.comp measurable_fst).mul ((c1.measurable.comp
          (measurable_fst.comp measurable_snd)).mul (c3.measurable.comp (measurable_snd.comp measurable_snd)))
      · exact measurable_const
    · exact measurable_const
  have hQi : Integrable Q (volume.prod (volume.prod volume)) := by
    have hP := h2.mul_prod (h1.mul_prod h3 (μ := volume) (ν := volume))
    refine hP.norm.mono' hQm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [hQ]
    split_ifs <;> simp <;> positivity
  have hin : ∀ y, ∫ w, Q (y, w) = F2 y * ((∫ u in Ici y, F1 u) * (∫ v in Iic y, F3 v)) := by
    intro y
    have : (fun w : ℝ × ℝ => Q (y, w)) =
        fun w => F2 y * ((Ici y).indicator F1 w.1 * (Iic y).indicator F3 w.2) := by
      ext w; simp only [hQ, indicator, mem_Ici, mem_Iic]
      by_cases ha : y ≤ w.1 <;> by_cases hb : w.2 ≤ y <;> simp [ha, hb]
    rw [this, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (f := (Ici y).indicator F1)
      (g := (Iic y).indicator F3), integral_indicator measurableSet_Ici,
      integral_indicator measurableSet_Iic]
  refine ⟨?_, ?_⟩
  swap
  · refine (hQi.integral_prod_left).congr (Eventually.of_forall fun y => ?_)
    exact hin y
  rw [hS, ← integral_indicator hSm]
  have step1 : ∫ x, ({x | x 1 ≤ x 0} ∩ {x | x 2 ≤ x 1} : Set (Fin 3 → ℝ)).indicator
      (fun x => F1 (x 0) * F2 (x 1) * F3 (x 2)) x = ∫ x, Q (e3 x) := by
    congr 1; ext x
    rw [e3_apply]
    simp only [indicator, mem_inter_iff, mem_setOf_eq, hQ]
    by_cases ha : x 1 ≤ x 0 <;> by_cases hb : x 2 ≤ x 1 <;> simp [ha, hb]; ring
  rw [step1, e3_mp.integral_comp' (g := Q)]
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, integral_prod Q hQi]
  congr 1; ext y
  rw [← hin y, Measure.volume_eq_prod]


noncomputable def G2 (t : ℝ) (y : ℝ) : ℂ := cexp ((-I - t) * (y:ℂ)^2 + (-I) * y)

lemma G2_cont (t : ℝ) : Continuous (G2 t) := by unfold G2; fun_prop

lemma G2_int (t : ℝ) (ht : 0 < t) : Integrable (G2 t) := by
  refine (integrable_cexp_quadratic' (b := -I - t) (by simp [ht]) (-I) 0).congr ?_
  filter_upwards with x; simp [G2]

lemma G2_norm (t : ℝ) (ht : 0 ≤ t) (y : ℝ) : ‖G2 t y‖ ≤ 1 := by
  unfold G2; rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
  simp [pow_two]; nlinarith [mul_self_nonneg y]

lemma G2_ff (t y : ℝ) : G2 t y * ff (I - t) y = (Real.exp (-(2*t) * y^2) : ℂ) := by
  unfold G2 ff; rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring

lemma cre (t : ℝ) : (I - (t:ℂ)).re = -t := by simp
lemma cim (t : ℝ) : (I - (t:ℂ)).im = 1 := by simp
lemma cnorm (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖I - (t:ℂ)‖ ≤ 2 := by
  calc ‖I - (t:ℂ)‖ ≤ ‖I‖ + ‖(t:ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by simp [abs_of_nonneg h0]; linarith

lemma g_le (s : ℝ) (hs : 0 < s) (y : ℝ) :
    ‖∫ v in Iic y, ff (I - s) v‖ ≤ ∫ v, ‖ff (I - s) v‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (ff_int _ (by simp [hs])).norm (Eventually.of_forall fun _ => norm_nonneg _))

lemma g_le2 (s : ℝ) (hs : 0 < s) (y : ℝ) (hy : y ≤ 1) :
    ‖∫ v in Iic y, ff (I - s) v‖ ≤ √(Real.pi/s) * Real.exp s * Real.exp (-s*y^2) := by
  have hn : ∀ x, ‖ff (I - s) x‖ = Real.exp (-s * x^2) := by intro x; rw [norm_ff]; simp
  have hint : Integrable (fun x : ℝ => Real.exp (-s*x^2)) := integrable_exp_neg_mul_sq hs
  have h1 : ‖∫ v in Iic y, ff (I - s) v‖ ≤ ∫ v in Iic y, Real.exp (-s*v^2) :=
    norm_integral_le_of_norm_le hint.integrableOn (Eventually.of_forall fun x => (hn x).le)
  have hsq : 0 ≤ √(Real.pi/s) := Real.sqrt_nonneg _
  by_cases hy0 : y ≤ 0
  · have hint2 : Integrable (fun v : ℝ => Real.exp (-s*y^2) * Real.exp (-s*(v-y)^2)) :=
      (hint.comp_sub_right y).const_mul _
    have h2 : ∫ v in Iic y, Real.exp (-s*v^2) ≤
        ∫ v in Iic y, Real.exp (-s*y^2) * Real.exp (-s*(v-y)^2) := by
      refine setIntegral_mono_on hint.integrableOn hint2.integrableOn measurableSet_Iic ?_
      intro x hx
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hx' : x ≤ y := hx
      nlinarith [mul_nonneg (mul_nonneg hs.le (neg_nonneg.mpr hy0)) (sub_nonneg.mpr hx')]
    have h3 : ∫ v in Iic y, Real.exp (-s*y^2) * Real.exp (-s*(v-y)^2) ≤
        ∫ v, Real.exp (-s*y^2) * Real.exp (-s*(v-y)^2) :=
      setIntegral_le_integral hint2 (Eventually.of_forall fun v => by positivity)
    have h4 : ∫ v, Real.exp (-s*y^2) * Real.exp (-s*(v-y)^2) = Real.exp (-s*y^2) * √(Real.pi/s) := by
      rw [integral_const_mul]
      congr 1
      have := integral_sub_right_eq_self (μ := volume) (fun v : ℝ => Real.exp (-s * v^2)) y
      rw [this, integral_gaussian]
    have h5 : 1 ≤ Real.exp s := Real.one_le_exp hs.le
    have h6 : 0 < Real.exp (-s*y^2) := Real.exp_pos _
    calc _ ≤ Real.exp (-s*y^2) * √(Real.pi/s) := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg hsq h6.le]
  · have h2 : ∫ v in Iic y, Real.exp (-s*v^2) ≤ ∫ v, Real.exp (-s*v^2) :=
      setIntegral_le_integral hint (Eventually.of_forall fun v => by positivity)
    rw [integral_gaussian] at h2
    have h3 : 1 ≤ Real.exp s * Real.exp (-s*y^2) := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      push Not at hy0
      nlinarith [mul_le_mul hy hy hy0.le zero_le_one]
    calc _ ≤ √(Real.pi/s) := by linarith
      _ ≤ √(Real.pi/s) * (Real.exp s * Real.exp (-s*y^2)) := le_mul_of_one_le_right hsq h3
      _ = _ := by ring

lemma T_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (y : ℝ) (hy : y ≤ 1) :
    ‖∫ u in Ioi y, ff (I - t) u‖ ≤ 3 - y := by
  have hint := ff_int (I - t) (by simp [ht0])
  rw [← Ioc_union_Ioi_eq_Ioi hy, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint.integrableOn hint.integrableOn]
  have h1 : ‖∫ u in Ioc y 1, ff (I - t) u‖ ≤ 1 * (volume (Ioc y 1)).toReal :=
    norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (fun x _ => norm_ff_le _ (by simp [ht0.le]) x)
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at h1
  have h2 := tail_norm (I - t) (by simp [ht0]) (cim t) (cnorm t ht0.le ht1) 1 le_rfl
  have := norm_add_le (∫ u in Ioc y 1, ff (I - t) u) (∫ u in Ioi 1, ff (I - t) u)
  simp at h2
  linarith

lemma PhiM (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1) (y : ℝ) (hy : 1 < y) :
    ‖G2 t y * ((∫ u in Ioi y, ff (I - t) u) * (∫ v in Iic y, ff (I - s) v)) -
      (-(∫ v, ff (I - s) v) * ((Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y))‖ ≤
      (1 + 2 * ∫ v, ‖ff (I - s) v‖) * y^(-2:ℝ) := by
  have hy0 : 0 < y := by linarith
  have hF : (∫ v, ff (I - s) v) = (∫ v in Iic y, ff (I - s) v) + ∫ v in Ioi y, ff (I - s) v := by
    rw [← integral_add_compl measurableSet_Iic (ff_int _ (by simp [hs0])), compl_Iic]
  have nT := tail_bound (I - t) (by simp [ht0]) (cim t) (cnorm t ht0.le ht1) y hy.le
  have nh := tail_norm (I - s) (by simp [hs0]) (cim s) (cnorm s hs0.le hs1) y hy.le
  have ng := g_le s hs0 y
  have nG := G2_norm t ht0.le y
  have nE : ‖((Real.exp (-(2*t)*y^2) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  have nD := inv_DD_le (I - t) (cim t) y hy0
  have nc := cnorm t ht0.le ht1
  have hGs : 0 ≤ ∫ v, ‖ff (I - s) v‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hE := (G2_ff t y).symm
  set T := ∫ u in Ioi y, ff (I - t) u
  set gy := ∫ v in Iic y, ff (I - s) v
  set hy' := ∫ v in Ioi y, ff (I - s) v
  set Gs := ∫ v, ‖ff (I - s) v‖
  set D := DD (I - t) y
  set E2 : ℂ := ((Real.exp (-(2*t)*y^2) : ℝ) : ℂ)
  have hid : G2 t y * (T * gy) - (-(∫ v, ff (I - s) v) * (E2 / D)) =
      G2 t y * (T + QQ (I - t) y) * gy + E2 * hy' / D - 2 * (I - (t:ℂ)) * E2 * gy / D^3 := by
    rw [hF, hE]; unfold QQ; ring
  rw [hid]
  have n1 : ‖G2 t y * (T + QQ (I - t) y) * gy‖ ≤ 1 * (y^3)⁻¹ * Gs := by
    rw [norm_mul, norm_mul]; gcongr
  have n2 : ‖E2 * hy' / D‖ ≤ 1 * (2 * y⁻¹) * (2*y)⁻¹ := by
    rw [norm_div, norm_mul, div_eq_mul_inv]; gcongr
  have n3 : ‖2 * (I - (t:ℂ)) * E2 * gy / D^3‖ ≤ 2 * 2 * 1 * Gs * ((2*y)⁻¹)^3 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, div_eq_mul_inv, ← inv_pow]
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this]; gcongr
  have tri := norm_sub_le (G2 t y * (T + QQ (I - t) y) * gy + E2 * hy' / D) (2 * (I - (t:ℂ)) * E2 * gy / D^3)
  have tri2 := norm_add_le (G2 t y * (T + QQ (I - t) y) * gy) (E2 * hy' / D)
  have hr : y^(-2:ℝ) = (y⁻¹)^2 := by rw [Real.rpow_neg hy0.le, Real.rpow_two, inv_pow]
  have e1 : (y^3)⁻¹ = (y⁻¹)^3 := (inv_pow y 3).symm
  have e2 : (2*y)⁻¹ = y⁻¹/2 := by rw [mul_inv]; ring
  rw [e1] at n1; rw [e2] at n2 n3; rw [hr]
  have hu0 : 0 < y⁻¹ := inv_pos.mpr hy0
  have hu1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy.le
  set u := y⁻¹
  have h3 : Gs * u^3 ≤ Gs * u^2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 3); nlinarith
  nlinarith

lemma j_int (t : ℝ) (ht0 : 0 < t) :
    IntegrableOn (fun y : ℝ => (Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y) (Ioi 1) := by
  have hc : ContinuousOn (fun y : ℝ => (Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y) (Ioi 1) := by
    apply ContinuousOn.div
    · exact (by fun_prop : Continuous fun y : ℝ => ((Real.exp (-(2*t)*y^2) : ℝ) : ℂ)).continuousOn
    · exact (by unfold DD; fun_prop : Continuous fun y => DD (I - t) y).continuousOn
    · intro y hy; exact DD_ne _ (cim t) y (by linarith [hy.out])
  refine Integrable.mono' (integrable_exp_neg_mul_sq (by positivity : 0 < 2*t)).integrableOn
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
  have hy1 : 1 < y := hy
  have hD := norm_DD (I - t) (cim t) y (by linarith)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [div_le_iff₀ (by linarith)]
  have := Real.exp_pos (-(2*t)*y^2)
  nlinarith

lemma Jlow (t R : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hR : 1 ≤ R) (htR : 2*t*R^2 ≤ 1) :
    Real.exp (-1) * Real.log R / 6 ≤
      ‖∫ y in Ioi 1, (Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y‖ := by
  set j := fun y : ℝ => (Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y with hj
  have hji : IntegrableOn j (Ioi 1) := j_int t ht0
  have him : ∀ y, -(j y).im = Real.exp (-(2*t)*y^2) * (2*y+1) / ((2*t*y)^2 + (2*y+1)^2) := by
    intro y
    have hD : DD (I - t) y = ⟨-2*t*y, 2*y+1⟩ := by apply Complex.ext <;> simp [DD] <;> ring
    simp only [hj, hD, Complex.div_im, Complex.normSq_mk, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hIm : (∫ y in Ioi 1, j y).im = ∫ y in Ioi 1, (j y).im := by
    have := integral_im hji
    simpa using this.symm
  have hle : -(∫ y in Ioi 1, j y).im ≤ ‖∫ y in Ioi 1, j y‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  refine le_trans ?_ hle
  rw [hIm, ← integral_neg]
  have hφi : IntegrableOn (fun y => -(j y).im) (Ioi 1) := hji.im.neg
  have hφ0 : ∀ y ∈ Ioi (1:ℝ), 0 ≤ -(j y).im := by
    intro y hy; rw [him]; have : (1:ℝ) < y := hy; positivity
  have step1 : ∫ y in Ioc 1 R, -(j y).im ≤ ∫ y in Ioi 1, -(j y).im :=
    setIntegral_mono_set hφi ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hφ0))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hinv : IntegrableOn (fun y : ℝ => Real.exp (-1) / 6 * y⁻¹) (Ioc 1 R) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun y hy => ne_of_gt (by show (0:ℝ) < y; linarith [hy.1]))
  have step2 : ∫ y in Ioc 1 R, Real.exp (-1) / 6 * y⁻¹ ≤ ∫ y in Ioc 1 R, -(j y).im := by
    refine setIntegral_mono_on hinv (hφi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
    intro y hy
    have hy1 : 1 < y := hy.1
    have hyR : y ≤ R := hy.2
    rw [him]
    have hN : (2*t*y)^2 + (2*y+1)^2 ≤ 6*y*(2*y+1) := by
      nlinarith [mul_le_mul ht1 ht1 ht0.le zero_le_one, mul_pos ht0 ht0]
    have hr : Real.exp (-1) ≤ Real.exp (-(2*t)*y^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul hyR hyR (by linarith) (by linarith)]
    have hNp : 0 < (2*t*y)^2 + (2*y+1)^2 := by positivity
    calc Real.exp (-1) / 6 * y⁻¹ = Real.exp (-1) * (2*y+1) / (6*y*(2*y+1)) := by
          field_simp
      _ ≤ Real.exp (-(2*t)*y^2) * (2*y+1) / (6*y*(2*y+1)) := by gcongr
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) hNp hN
  have step3 : ∫ y in Ioc 1 R, Real.exp (-1) / 6 * y⁻¹ = Real.exp (-1) * Real.log R / 6 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hR, integral_inv_of_pos one_pos
      (by linarith), div_one]
    ring
  linarith

lemma F3ne (s : ℝ) (hs : 0 < s) : (∫ v, ff (I - s) v) ≠ 0 := by
  have h := integral_cexp_quadratic (b := I - s) (by simp [hs]) I 0
  have : (∫ v, ff (I - s) v) = ∫ x : ℝ, cexp ((I - s) * x^2 + I * x + 0) := by
    congr 1; ext x; simp [ff]
  rw [this, h]
  have hc : (I - (s:ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  apply mul_ne_zero
  · rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, -⟩
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact Real.pi_ne_zero (by exact_mod_cast h0)
    · exact hc (neg_eq_zero.mp h0)
  · exact Complex.exp_ne_zero _

lemma damped_eq (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    OMA.S_mo_229290.damped ![1,-1,1] ![1,-1,1] ![t,t,s] =
      ∫ y, G2 t y * ((∫ u in Ici y, ff (I - t) u) * (∫ v in Iic y, ff (I - s) v)) := by
  rw [← (chamber (ff (I - t)) (G2 t) (ff (I - s)) (ff_cont _) (G2_cont t) (ff_cont _)
    (ff_int _ (by simp [ht])) (G2_int t ht) (ff_int _ (by simp [hs]))).1]
  unfold OMA.S_mo_229290.damped
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fin.sum_univ_three, ff, G2, ← Complex.exp_add]
  congr 1
  simp
  ring

lemma Phi_Iic (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (y : ℝ) (hy : y ≤ 1) :
    ‖G2 t y * ((∫ u in Ioi y, ff (I - t) u) * (∫ v in Iic y, ff (I - s) v))‖ ≤
      (3 - y) * (√(Real.pi/s) * Real.exp s * Real.exp (-s*y^2)) := by
  rw [norm_mul, norm_mul]
  have h1 := G2_norm t ht0.le y
  have h2 := T_le t ht0 ht1 y hy
  have h3 := g_le2 s hs0 y hy
  calc ‖G2 t y‖ * (‖∫ u in Ioi y, ff (I - t) u‖ * ‖∫ v in Iic y, ff (I - s) v‖)
      ≤ 1 * ((3 - y) * (√(Real.pi/s) * Real.exp s * Real.exp (-s*y^2))) := by
        gcongr
        linarith [norm_nonneg (∫ u in Ioi y, ff (I - t) u)]
    _ = _ := one_mul _

lemma key (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖∫ v, ff (I - s) v‖ * ‖∫ y in Ioi 1, (Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y‖ ≤
      ‖∫ y, G2 t y * ((∫ u in Ici y, ff (I - t) u) * (∫ v in Iic y, ff (I - s) v))‖ + B := by
  set K := 1 + 2 * ∫ v, ‖ff (I - s) v‖
  set Cs := √(Real.pi/s) * Real.exp s
  refine ⟨(∫ y in Ioi (1:ℝ), K * y^(-2:ℝ)) + ∫ y in Iic (1:ℝ), (3 - y) * (Cs * Real.exp (-s*y^2)), ?_⟩
  intro t ht0 ht1
  set Φ := fun y => G2 t y * ((∫ u in Ici y, ff (I - t) u) * (∫ v in Iic y, ff (I - s) v)) with hΦ
  have hΦi : Integrable Φ := (chamber (ff (I - t)) (G2 t) (ff (I - s)) (ff_cont _) (G2_cont t)
    (ff_cont _) (ff_int _ (by simp [ht0])) (G2_int t ht0) (ff_int _ (by simp [hs0]))).2
  have hΦ' : ∀ y, Φ y = G2 t y * ((∫ u in Ioi y, ff (I - t) u) * (∫ v in Iic y, ff (I - s) v)) := by
    intro y; simp only [hΦ, integral_Ici_eq_integral_Ioi]
  set J := ∫ y in Ioi 1, (Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y
  set M := fun y : ℝ => -(∫ v, ff (I - s) v) * ((Real.exp (-(2*t)*y^2) : ℂ) / DD (I - t) y) with hM
  have hMi : IntegrableOn M (Ioi 1) := (j_int t ht0).const_mul _
  have split1 : ∫ y, Φ y = (∫ y in Ioi 1, Φ y) + ∫ y in Iic 1, Φ y := by
    rw [← integral_add_compl measurableSet_Ioi hΦi, compl_Ioi]
  have split2 : ∫ y in Ioi 1, Φ y = (∫ y in Ioi 1, M y) + ∫ y in Ioi 1, (Φ y - M y) := by
    rw [integral_sub hΦi.integrableOn hMi]; ring
  have hMint : ∫ y in Ioi 1, M y = -(∫ v, ff (I - s) v) * J := integral_const_mul _ _
  have b1 : ‖∫ y in Ioi 1, (Φ y - M y)‖ ≤ ∫ y in Ioi (1:ℝ), K * y^(-2:ℝ) := by
    refine norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul K)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_))
    rw [hΦ', hM]
    exact PhiM t s ht0 ht1 hs0 hs1 y hy
  have hbi : Integrable (fun y : ℝ => (3 - y) * (Cs * Real.exp (-s*y^2))) := by
    refine (((integrable_exp_neg_mul_sq hs0).const_mul (3*Cs)).sub
      ((integrable_mul_exp_neg_mul_sq hs0).const_mul Cs)).congr ?_
    exact Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring
  have b2 : ‖∫ y in Iic 1, Φ y‖ ≤ ∫ y in Iic (1:ℝ), (3 - y) * (Cs * Real.exp (-s*y^2)) := by
    refine norm_integral_le_of_norm_le hbi.integrableOn
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy => ?_))
    rw [hΦ']
    exact Phi_Iic t s ht0 ht1 hs0 y hy
  have hfin : ‖∫ v, ff (I - s) v‖ * ‖J‖ = ‖∫ y in Ioi 1, M y‖ := by
    rw [hMint, norm_mul, norm_neg]
  rw [hfin]
  have : ∫ y in Ioi 1, M y = (∫ y, Φ y) - (∫ y in Ioi 1, (Φ y - M y)) - ∫ y in Iic 1, Φ y := by
    rw [split1, split2]; ring
  rw [this]
  have t1 := norm_sub_le ((∫ y, Φ y) - (∫ y in Ioi 1, (Φ y - M y))) (∫ y in Iic 1, Φ y)
  have t2 := norm_sub_le (∫ y, Φ y) (∫ y in Ioi 1, (Φ y - M y))
  linarith

open Filter Topology in
theorem disproof_main : ¬ (∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → ℝ),
    (∀ j, a j ≠ 0 ∧ b j ≠ 0) →
    ∃ L : ℂ, Tendsto (OMA.S_mo_229290.damped a b)
      (𝓝[{η : Fin n → ℝ | ∀ j, 0 < η j}] 0) (𝓝 L)) := by
  intro H
  obtain ⟨L, hL⟩ := H 3 (by norm_num) ![1,-1,1] ![1,-1,1] (by intro j; fin_cases j <;> simp)
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  obtain ⟨δ, hδ, hδL⟩ := hL 1 one_pos
  set s := min (δ/2) 1 with hs
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨B, hB⟩ := M229.key s hs0 hs1
  have hF := norm_pos_iff.mpr (M229.F3ne s hs0)
  set F := ‖∫ v, M229.ff (Complex.I - s) v‖
  set Y := (‖L‖ + 1 + B) / F + 1
  set X := max (6 * Real.exp 1 * Y) (1/δ) with hX
  set R := Real.exp X
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR1 : 1 ≤ R := Real.one_le_exp hX0.le
  have hRX : X < R := by have := Real.add_one_le_exp X; simp only [R]; linarith
  set t := 1 / (2 * R^2)
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by positivity
  have hRR : R ≤ R^2 := by nlinarith
  have ht1 : t ≤ 1 := by
    simp only [t]; rw [div_le_one (by positivity)]; nlinarith
  have htδ : t < δ := by
    have h1 : 1/δ < R := lt_of_le_of_lt (le_max_right _ _) hRX
    have h2 : 1 < δ * R := by rwa [div_lt_iff₀ hδ, mul_comm] at h1
    simp only [t]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have htR : 2 * t * R^2 ≤ 1 := by simp only [t]; field_simp; rfl
  have hJ := M229.Jlow t R ht0 ht1 hR1 htR
  have hlog : Real.log R = X := Real.log_exp X
  rw [hlog] at hJ
  have hJ2 : Y ≤ ‖∫ y in Ioi 1, (Real.exp (-(2*t)*y^2) : ℂ) / M229.DD (Complex.I - t) y‖ := by
    have : Y ≤ Real.exp (-1) * X / 6 := by
      have h1 : 6 * Real.exp 1 * Y ≤ X := le_max_left _ _
      have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have h3 : 0 < Real.exp (-1) := Real.exp_pos _
      have h4 : Real.exp (-1) * (6 * Real.exp 1 * Y) = 6 * Y := by
        rw [show Real.exp (-1) * (6 * Real.exp 1 * Y) = (Real.exp (-1) * Real.exp 1) * (6 * Y) by ring,
          h2, one_mul]
      have h5 := mul_le_mul_of_nonneg_left h1 h3.le
      linarith
    linarith
  have hmem : (![t,t,s] : Fin 3 → ℝ) ∈ {η : Fin 3 → ℝ | ∀ j, 0 < η j} := by
    intro j; fin_cases j <;> simp [ht0, hs0]
  have hdist : dist (![t,t,s] : Fin 3 → ℝ) 0 < δ := by
    rw [dist_pi_lt_iff hδ]
    intro j; fin_cases j <;> simp [abs_of_pos ht0, abs_of_pos hs0, htδ, hsδ]
  have hclose := hδL hmem hdist
  rw [M229.damped_eq t s ht0 hs0, dist_eq_norm] at hclose
  have hnorm : ‖∫ y, M229.G2 t y * ((∫ u in Ici y, M229.ff (Complex.I - t) u) *
      (∫ v in Iic y, M229.ff (Complex.I - s) v))‖ < ‖L‖ + 1 := by
    have := norm_le_insert' (∫ y, M229.G2 t y * ((∫ u in Ici y, M229.ff (Complex.I - t) u) *
      (∫ v in Iic y, M229.ff (Complex.I - s) v))) L
    linarith
  have hk := hB t ht0 ht1
  have hY : F * Y = ‖L‖ + 1 + B + F := by
    simp only [Y]; field_simp
  have : F * Y ≤ F * ‖∫ y in Ioi 1, (Real.exp (-(2*t)*y^2) : ℂ) / M229.DD (Complex.I - t) y‖ :=
    mul_le_mul_of_nonneg_left hJ2 hF.le
  linarith

end M229

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229290.main) := M229.disproof_main
