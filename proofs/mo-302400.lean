import OMAStatements.S_mo_302400

open Complex Set Metric MeasureTheory Filter Asymptotics
open scoped Topology
namespace OMA

noncomputable def lg (r : ℝ) : ℝ := 1 - Real.log r
noncomputable def bump (z : ℂ) : ℝ := (z ^ 3).re / Complex.normSq z / lg (Complex.normSq z)

lemma lg_ge {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) : 1 ≤ lg r := by
  unfold lg
  linarith [Real.log_nonpos hr0 hr]

lemma bump_zero : bump 0 = 0 := by simp [bump]

lemma ns (z : ℂ) : Complex.normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm

lemma bump_bound {z : ℂ} (hz : ‖z‖ ≤ 1) : |bump z| ≤ ‖z‖ / lg (Complex.normSq z) := by
  have hg : 0 < lg (Complex.normSq z) := zero_lt_one.trans_le (lg_ge (Complex.normSq_nonneg _) (by rw [ns]; nlinarith [norm_nonneg z]))
  obtain rfl | hn := eq_or_ne z 0
  · simp [bump]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hn
  rw [bump, abs_div, abs_div, abs_of_pos hg, abs_of_nonneg (Complex.normSq_nonneg _)]
  apply div_le_div_of_nonneg_right _ hg.le
  rw [ns, div_le_iff₀ (sq_pos_of_pos hzn), ← pow_succ']
  exact (norm_pow z 3) ▸ Complex.abs_re_le_norm (z ^ 3)

lemma lg_tendsto : Tendsto lg (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero) (1 - n)] with r hr
  unfold lg
  linarith

lemma ns_tendsto : Tendsto Complex.normSq (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun z : ℂ => normSq z) _ _
    simp_rw [ns]
    have hc : Continuous (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
    simpa using hc.continuousAt (x := (0 : ℂ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with z hz
    exact (Complex.normSq_pos).2 hz

lemma ns_diff (z : ℂ) : HasFDerivAt (fun w : ℂ => Complex.normSq w)
    ((2*z.re) • Complex.reCLM + (2*z.im) • Complex.imCLM) z := by
  have h := (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
    (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt) (x := z)
  apply h.congr_fderiv
  ext w
  simp
  ring

lemma bump_deriv_zero : HasFDerivAt bump (0 : ℂ →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  have hei : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (1 / c : ℝ) ≤ lg (Complex.normSq z) :=
    (tendsto_atTop.1 (lg_tendsto.comp ns_tendsto)) _
  have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz
    exact (by simpa [Metric.mem_ball] using hz : ‖z‖ < 1).le
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖bump z‖ ≤ c * ‖z‖ := by
    filter_upwards [hei, hb] with z he hz
    have hh : 0 < lg (Complex.normSq z) := (one_div_pos.mpr hc).trans_le he
    rw [Real.norm_eq_abs]
    refine (bump_bound hz).trans ((div_le_iff₀ hh).2 ?_)
    have := (div_le_iff₀ hc).1 he
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr this)]
  have hh : ∀ᶠ z in 𝓝 (0 : ℂ), ‖bump z‖ ≤ c * ‖z‖ := by
    rw [← nhdsNE_sup_pure, Filter.eventually_sup]
    exact ⟨he, by simp [bump_zero]⟩
  simpa [bump_zero] using hh

lemma bump_diff_off {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 bump z := by
  have hp : 0 < Complex.normSq z := Complex.normSq_pos.mpr hn
  have hg : lg (Complex.normSq z) ≠ 0 := (zero_lt_one.trans_le (lg_ge hp.le (by rw [ns]; nlinarith [norm_nonneg z]))).ne'
  have hN : ContDiffAt ℝ 1 (fun w : ℂ => Complex.normSq w) z := by
    change ContDiffAt ℝ 1 (fun w : ℂ => w.re*w.re+w.im*w.im) z
    exact (Complex.reCLM.contDiff.contDiffAt.mul Complex.reCLM.contDiff.contDiffAt).add
      (Complex.imCLM.contDiff.contDiffAt.mul Complex.imCLM.contDiff.contDiffAt)
  have hP : ContDiffAt ℝ 1 (fun w : ℂ => (w ^ 3).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z (contDiffAt_id.pow 3)
  exact (hP.div hN hp.ne').div (contDiffAt_const.sub (hN.log hp.ne')) hg

lemma cbound_formula {z v : ℂ} (hn : normSq z ≠ 0) (hL : lg (normSq z) ≠ 0) :
    fderiv ℝ bump z v = ((3 * z ^ 2 * v).re / normSq z - (z ^ 3).re * (2*z.re*v.re + 2*z.im*v.im) / normSq z ^ 2) / lg (normSq z) +
      ((z ^ 3).re / normSq z) * ((2*z.re*v.re + 2*z.im*v.im) / normSq z) / lg (normSq z) ^ 2 := by
  have hh := Complex.reCLM.hasFDerivAt.comp z ((hasDerivAt_pow 3 z).complexToReal_fderiv)
  have hk := ns_diff z
  have hlg := (hasFDerivAt_const (1 : ℝ) z).sub (hk.log hn)
  have hki := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) z (hasDerivAt_inv hn) hk
  have hli := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) z (hasDerivAt_inv hL) hlg
  have h := HasFDerivAt.mul (𝕜 := ℝ) (HasFDerivAt.mul (𝕜 := ℝ) hh hki) hli
  change HasFDerivAt (fun w : ℂ => (w^3).re * (normSq w)⁻¹ * (lg (normSq w))⁻¹) _ z at h
  have he : (fun w : ℂ => (w^3).re * (normSq w)⁻¹ * (lg (normSq w))⁻¹) = bump := rfl
  rw [← he, h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_apply, smul_eq_mul, zero_sub, neg_apply, Nat.cast_ofNat, Nat.reduceSub, one_apply_eq_self,
    Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
  unfold lg at hL ⊢
  field_simp [hn, hL] <;> ring

lemma cbound {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < 1) : ‖fderiv ℝ bump z‖ ≤ 11 / lg (normSq z) := by
  let R := ‖z‖
  let L := lg (normSq z)
  have hR : 0 < R := norm_pos_iff.mpr hn
  have hns : 0 < normSq z := normSq_pos.mpr hn
  have hns' : normSq z = R ^ 2 := ns z
  have hL : 1 ≤ L := lg_ge hns.le (by rw [hns']; nlinarith)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by norm_num) hL'.le)
  intro v
  rw [cbound_formula hns.ne' hL'.ne', Real.norm_eq_abs]
  let N := 2*z.re*v.re + 2*z.im*v.im
  have hN : |N| ≤ 4 * R * ‖v‖ := calc
    |N| ≤ |2*z.re*v.re| + |2*z.im*v.im| := abs_add_le ..
    _ ≤ 4 * R * ‖v‖ := by
      norm_num only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left (abs_re_le_norm z) (by norm_num : (0 : ℝ) ≤ 2)) (abs_re_le_norm v) (abs_nonneg _) (by positivity)
      have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (abs_im_le_norm z) (by norm_num : (0 : ℝ) ≤ 2)) (abs_im_le_norm v) (abs_nonneg _) (by positivity)
      dsimp [R]
      linarith
  have h₁ : |(3 * z ^ 2 * v).re / normSq z| ≤ 3 * ‖v‖ := by
    rw [abs_div, abs_of_pos hns, div_le_iff₀ hns]
    calc
      _ ≤ ‖(3 : ℂ) * z ^ 2 * v‖ := abs_re_le_norm _
      _ = _ := by simp [norm_pow, ns]; ring
  have hP : |(z^3).re| ≤ R^3 := (norm_pow z 3) ▸ abs_re_le_norm (z^3)
  have h₂ : |(z ^ 3).re * N / normSq z ^ 2| ≤ 4 * ‖v‖ := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (normSq z)), abs_mul, div_le_iff₀ (sq_pos_of_pos hns)]
    calc
      _ ≤ R^3 * (4 * R * ‖v‖) := mul_le_mul hP hN (abs_nonneg _) (by positivity)
      _ = _ := by rw [hns']; ring
  have h₃ : |((z ^ 3).re / normSq z) * (N / normSq z) / L ^ 2| ≤ 4 * ‖v‖ / L := by
    rw [abs_div, abs_of_nonneg (sq_nonneg L), abs_mul, abs_div, abs_div, abs_of_pos hns, hns']
    calc
      _ ≤ (R^3 / R^2) * ((4 * R * ‖v‖) / R^2) / L^2 := by gcongr
      _ = 4 * ‖v‖ / L^2 := by field_simp [hR.ne']
      _ ≤ _ := by gcongr; nlinarith
  change |((3 * z ^ 2 * v).re / normSq z - (z ^ 3).re * N / normSq z ^ 2) / L + _| ≤ 11 / L * ‖v‖
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_of_pos hL']
  have ha := (abs_sub _ _).trans (add_le_add h₁ h₂)
  have hb := add_le_add (div_le_div_of_nonneg_right ha hL'.le) h₃
  exact hb.trans_eq (by ring)

lemma fderivC {F : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (h : ContDiffOn ℝ 1 F s) : ContinuousOn (fderiv ℝ F) s :=
  ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).1 h).2.2.continuousOn

lemma bump_CD : ContDiffOn ℝ 1 bump (ball 0 1) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  have hz0 : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ < 1 := fun z hz => by simpa [mem_ball] using hz
  refine ⟨?_, by simp, contDiffOn_zero.mpr ?_⟩
  · intro z hz
    by_cases e : z = 0
    · subst z; exact bump_deriv_zero.differentiableAt.differentiableWithinAt
    · exact ((bump_diff_off e (hz0 z hz)).differentiableAt (by norm_num)).differentiableWithinAt
  · intro z hz
    by_cases e : z = 0
    · subst z
      apply ContinuousAt.continuousWithinAt
      rw [ContinuousAt, bump_deriv_zero.fderiv, tendsto_zero_iff_norm_tendsto_zero]
      apply tendsto_order.2
      refine ⟨fun q hq => Filter.Eventually.of_forall fun _ => hq.trans_le (norm_nonneg _), fun q hq => ?_⟩
      have hg := (tendsto_atTop.1 (lg_tendsto.comp ns_tendsto)) (12 / q)
      rw [eventually_nhdsWithin_iff] at hg
      filter_upwards [hg, ball_mem_nhds (0 : ℂ) zero_lt_one] with z hg hz
      by_cases e : z = 0
      · simp [e, bump_deriv_zero.fderiv, hq]
      have hgl := hg (show z ∈ ({0} : Set ℂ)ᶜ from e)
      refine (cbound e (hz0 z hz)).trans_lt ((div_lt_iff₀ ((div_pos (by norm_num) hq).trans_le hgl)).2 ?_)
      linarith [(div_le_iff₀ hq).1 hgl]
    · let s := ball (0 : ℂ) 1 \ {0}
      have hs : IsOpen s := isOpen_ball.sdiff isClosed_singleton
      have hCD : ContDiffOn ℝ 1 bump s := fun x hx => (bump_diff_off hx.2 (hz0 x hx.1)).contDiffWithinAt
      have hD := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).1 hCD).2.2.continuousOn
      exact (hD.continuousAt (hs.mem_nhds ⟨hz, e⟩)).continuousWithinAt

noncomputable def C (t : ℝ) : ℂ := (Real.cos t : ℂ) - (Real.sin t : ℂ) * I
noncomputable def polar (r t : ℝ) : ℂ := (r : ℂ) * circleMap 0 1 t
noncomputable def int (f : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..(2 * Real.pi), f t
noncomputable def A (W P : ℂ → ℂ) (r t : ℝ) : ℂ := C t * W (polar r t) + C t ^ 2 * (Real.cos t : ℂ) * P (polar r t)
noncomputable def B (W P : ℂ → ℂ) (r t : ℝ) : ℂ := -I * C t * W (polar r t) + C t ^ 2 * (Real.sin t : ℂ) * P (polar r t)
noncomputable def Ar (W P : ℂ → ℂ) (r t : ℝ) : ℂ := C t * fderiv ℝ W (polar r t) (circleMap 0 1 t) + C t ^ 2 * (Real.cos t : ℂ) * fderiv ℝ P (polar r t) (circleMap 0 1 t)

lemma circle_cart (t : ℝ) : circleMap 0 1 t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  rw [circleMap, Complex.exp_mul_I]
  simp

lemma C_deriv (t : ℝ) : HasDerivAt C (-I * C t) t := by
  have hcos := ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hsin := (ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).mul_const I
  apply (hcos.sub hsin).congr_deriv
  change ((-Real.sin t : ℝ) : ℂ) - (Real.cos t : ℂ) * I = -I * C t
  rw [C, Complex.ofReal_neg]
  linear_combination -(Real.sin t : ℂ) * Complex.I_sq

lemma polar_radial (r t : ℝ) : HasDerivAt (fun s => polar s t) (circleMap 0 1 t) r := by
  simpa [polar] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := r)).mul_const (circleMap 0 1 t)

lemma polar_angular (r t : ℝ) : HasDerivAt (polar r) (I * polar r t) t := by
  have h : HasDerivAt (fun t => (r : ℂ) * circleMap 0 1 t) ((r : ℂ) * (circleMap 0 1 t * I)) t :=
    (hasDerivAt_circleMap 0 1 t).const_mul (r : ℂ)
  exact h.congr_deriv (by simp [polar, mul_comm, mul_left_comm])

lemma normpolar (r t : ℝ) : ‖polar r t‖ = |r| := by simp [polar, norm_circleMap_zero]

lemma polar_mem {ρ r : ℝ} (hr : r ∈ Ioo (-ρ) ρ) (t : ℝ) : polar r t ∈ ball (0 : ℂ) ρ := by
  rw [mem_ball, dist_zero_right, normpolar, abs_lt]
  exact hr

lemma Ar_deriv {ρ : ℝ} {W P : ℂ → ℂ} (hW : ContDiffOn ℝ 1 W (ball 0 ρ))
    (hP : ContDiffOn ℝ 1 P (ball 0 ρ)) {r : ℝ} (hr : r ∈ Ioo (-ρ) ρ) (t : ℝ) :
    HasDerivAt (fun s => A W P s t) (Ar W P r t) r := by
  have hn := isOpen_ball.mem_nhds (polar_mem hr t)
  have hw := (hW.contDiffAt hn).differentiableAt (by norm_num)
  have hp := (hP.contDiffAt hn).differentiableAt (by norm_num)
  exact ((hw.hasFDerivAt.comp_hasDerivAt r (polar_radial r t)).const_mul _).add
    ((hp.hasFDerivAt.comp_hasDerivAt r (polar_radial r t)).const_mul _)

lemma lin (l : ℂ →L[ℝ] ℂ) (w : ℂ) : l w = (w.re : ℂ) * l 1 + (w.im : ℂ) * l I := by
  have h : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul]
  rfl

lemma polar_alg (W P : ℂ → ℂ) (r t : ℝ)
    (he : fderiv ℝ W (polar r t) I = I * (fderiv ℝ W (polar r t) 1 + fderiv ℝ P (polar r t) 1)) :
    (r : ℂ) * Ar W P r t = -I * C t * fderiv ℝ W (polar r t) (I * polar r t) +
      C t ^ 2 * (Real.sin t : ℂ) * fderiv ℝ P (polar r t) (I * polar r t) := by
  let Z := polar r t
  change fderiv ℝ W Z I = I * (fderiv ℝ W Z 1 + fderiv ℝ P Z 1) at he
  have hw := lin (fderiv ℝ W Z) (circleMap 0 1 t)
  have hp := lin (fderiv ℝ P Z) (circleMap 0 1 t)
  have hw' := lin (fderiv ℝ W Z) (I * polar r t)
  have hp' := lin (fderiv ℝ P Z) (I * polar r t)
  unfold Ar
  change (r : ℂ) * (C t * (fderiv ℝ W Z) (circleMap 0 1 t) + _) = _
  rw [hw, hp, hw', hp', he]
  simp only [polar, circle_cart, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one,
    one_mul, sub_zero, zero_add, add_zero, zero_sub, Complex.ofReal_neg, Complex.ofReal_mul]
  have ht : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by exact_mod_cast (Real.cos_sq_add_sin_sq t)
  have e : C t = (Real.cos t : ℂ) - (Real.sin t : ℂ) * I := rfl
  linear_combination (norm := ring_nf)
    (r : ℂ) * C t * (Real.cos t : ℂ) * (fderiv ℝ W Z 1 + fderiv ℝ P Z 1) * Complex.I_sq +
    (r : ℂ) * C t ^ 2 * fderiv ℝ P Z 1 * ht + (r : ℂ) * C t * fderiv ℝ P Z 1 * e

lemma B_deriv {ρ : ℝ} {W P : ℂ → ℂ} (hW : ContDiffOn ℝ 1 W (ball 0 ρ))
    (hP : ContDiffOn ℝ 1 P (ball 0 ρ)) {r : ℝ} (hr : r ∈ Ioo (-ρ) ρ) (t : ℝ)
    (he : fderiv ℝ W (polar r t) I = I * (fderiv ℝ W (polar r t) 1 + fderiv ℝ P (polar r t) 1)) :
    HasDerivAt (B W P r) ((r : ℂ) * Ar W P r t - A W P r t + 2 * C t ^ 3 * P (polar r t)) t := by
  have hn := isOpen_ball.mem_nhds (polar_mem hr t)
  have hw := (hW.contDiffAt hn).differentiableAt (by norm_num)
  have hp := (hP.contDiffAt hn).differentiableAt (by norm_num)
  have hdw := hw.hasFDerivAt.comp_hasDerivAt t (polar_angular r t)
  have hdp := hp.hasFDerivAt.comp_hasDerivAt t (polar_angular r t)
  have hsin := ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  apply (((C_deriv t).const_mul (-I)).mul hdw |>.add ((((C_deriv t).pow 2).mul hsin).mul hdp)).congr_deriv
  rw [polar_alg W P r t he]
  simp only [A, Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply, ofRealCLM_apply, Pi.pow_apply, Pi.mul_apply]
  have hh : C t = (Real.cos t : ℂ) - (Real.sin t : ℂ) * I := rfl
  linear_combination (norm := ring_nf) C t * W (polar r t) * Complex.I_sq - 2 * C t ^ 2 * P (polar r t) * hh

lemma A_cont {ρ : ℝ} {W P : ℂ → ℂ} (hW : ContDiffOn ℝ 1 W (ball 0 ρ))
    (hP : ContDiffOn ℝ 1 P (ball 0 ρ)) :
    ContinuousOn (Function.uncurry (A W P)) (Ioo (-ρ) ρ ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (Ar W P)) (Ioo (-ρ) ρ ×ˢ univ) := by
  let s := Ioo (-ρ) ρ ×ˢ (univ : Set ℝ)
  have hpol : Continuous (Function.uncurry polar) := by
    change Continuous (fun x : ℝ × ℝ => (x.1 : ℂ) * circleMap 0 1 x.2)
    simp_rw [circle_cart]
    fun_prop
  have hmap : MapsTo (Function.uncurry polar) s (ball 0 ρ) := fun x hx => polar_mem hx.1 x.2
  have hc : Continuous (fun x : ℝ × ℝ => C x.2) := by unfold C; fun_prop
  have hd : Continuous (fun x : ℝ × ℝ => circleMap 0 1 x.2) := by simp_rw [circle_cart]; fun_prop
  have he : Continuous (fun x : ℝ × ℝ => (Real.cos x.2 : ℂ)) := by fun_prop
  exact ⟨(hc.continuousOn.mul (hW.continuousOn.comp hpol.continuousOn hmap)).add
      (((hc.pow 2).mul he).continuousOn.mul (hP.continuousOn.comp hpol.continuousOn hmap)),
    (hc.continuousOn.mul (((fderivC isOpen_ball hW).comp hpol.continuousOn hmap).clm_apply hd.continuousOn)).add
      (((hc.pow 2).mul he).continuousOn.mul (((fderivC isOpen_ball hP).comp hpol.continuousOn hmap).clm_apply hd.continuousOn))⟩

lemma cont_slice {ρ r : ℝ} {F : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Ioo (-ρ) ρ ×ˢ univ)) (hr : r ∈ Ioo (-ρ) ρ) : Continuous (F r) := by
  rw [← continuousOn_univ]
  exact hc.comp (by fun_prop : ContinuousOn (fun t : ℝ => (r,t)) univ) (fun t _ => ⟨hr, mem_univ t⟩)

lemma rad_int {ρ : ℝ} {F F' : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Ioo (-ρ) ρ ×ˢ univ))
    (hc' : ContinuousOn (Function.uncurry F') (Ioo (-ρ) ρ ×ˢ univ))
    (hd : ∀ r ∈ Ioo (-ρ) ρ, ∀ t, HasDerivAt (fun s => F s t) (F' r t) r)
    {r : ℝ} (hr : r ∈ Ioo (-ρ) ρ) : HasDerivAt (fun s => int (F s)) (int (F' r)) r := by
  obtain ⟨ε,hε,hεs⟩ := Metric.isOpen_iff.mp isOpen_Ioo r hr
  let s := Icc (r - ε/2) (r + ε/2)
  have hsn : s ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hs : s ⊆ Ioo (-ρ) ρ := by
    intro x hx
    apply hεs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change r - ε/2 ≤ x ∧ x ≤ r + ε/2 at hx
    constructor <;> linarith [hx.1, hx.2]
  have hcsub : ContinuousOn (Function.uncurry F') (s ×ˢ uIcc 0 (2 * Real.pi)) :=
    hc'.mono (prod_mono hs (subset_univ _))
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hcsub
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume) (bound := fun _ => K) hsn
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun x hx => (cont_slice hc hx).aestronglyMeasurable)
    ((cont_slice hc hr).intervalIntegrable _ _) (cont_slice hc' hr).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht x hx => hK (x,t) ⟨hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun t _ x hx => hd x (hs hx) t)).2

lemma cont_trace {F : ℂ → ℂ} {ρ r : ℝ} (hF : ContinuousOn F (ball 0 ρ)) (hr : r ∈ Ioo (-ρ) ρ) :
    Continuous (fun t => F (polar r t)) := by
  rw [← continuousOn_univ]
  apply hF.comp
  · unfold polar
    simp_rw [circle_cart]
    fun_prop
  · exact fun t _ => polar_mem hr t

lemma int_deriv {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') (he : f (2 * Real.pi) = f 0) : int f' = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hc.intervalIntegrable 0 (2 * Real.pi))
  simpa [int, he] using h

lemma int_C_pow {n : ℕ} (hn : n ≠ 0) : int (fun t => C t ^ n) = 0 := by
  let K : ℂ := ((n : ℂ) * -I)⁻¹
  have hK : K * ((n : ℂ) * -I) = 1 := inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (neg_ne_zero.mpr I_ne_zero))
  apply int_deriv (f := fun t => K * C t ^ n)
  · intro t
    apply ((C_deriv t).pow n |>.const_mul K).congr_deriv
    calc
      K * (↑n * C t ^ (n - 1) * (-I * C t)) = (K * (↑n * -I)) * (C t ^ (n - 1) * C t) := by ring
      _ = C t ^ n := by rw [hK, one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  · unfold C; fun_prop
  · simp [C]

lemma conj_circle (t : ℝ) : star (circleMap 0 1 t) = C t := by
  rw [C, circle_cart]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

lemma norm_C (t : ℝ) : ‖C t‖ = 1 := by
  rw [← conj_circle]
  simp [norm_circleMap_zero]

lemma polar_bump {r : ℝ} (hr : 0 < r) (t : ℝ) :
    bump (polar r t) = r / lg (r^2) * ((circleMap 0 1 t) ^ 3).re := by
  unfold bump
  have nk : normSq (polar r t) = r ^ 2 := by rw [ns, normpolar, sq_abs]
  rw [nk]
  simp only [polar, mul_pow, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  field_simp [hr.ne']

lemma pow_coeff (t : ℝ) : C t ^ 3 * (((circleMap 0 1 t) ^ 3).re : ℂ) = (1 + C t ^ 6) / 2 := by
  have hC : C t * circleMap 0 1 t = 1 := by
    rw [← conj_circle, mul_comm]
    have he : normSq (circleMap 0 1 t) = 1 := by rw [ns]; simp [norm_circleMap_zero]
    exact (Complex.mul_conj _).trans (by simp [he])
  have he : (((circleMap 0 1 t) ^ 3).re : ℂ) = ((circleMap 0 1 t) ^ 3 + C t ^ 3) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    have hh : star (circleMap 0 1 t ^ 3) = C t ^ 3 := (star_pow _ _).trans (congrArg (fun z : ℂ => z ^ 3) (conj_circle t))
    rw [← hh]
    generalize circleMap 0 1 t ^ 3 = u
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [he, ← mul_div_assoc, mul_add, ← mul_pow, hC, one_pow, ← pow_add]

lemma int_coeff : int (fun t => C t ^ 3 * (((circleMap 0 1 t) ^ 3).re : ℂ)) = (Real.pi : ℂ) := by
  have ii : IntervalIntegrable (fun t => C t ^ 6) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold C
    fun_prop
  simp_rw [pow_coeff]
  unfold int
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add intervalIntegrable_const ii]
  have h := int_C_pow (n := 6) (by decide)
  unfold int at h
  rw [h]
  simp
  ring

lemma projection_pos {W : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hL : 0 < lg (r^2))
    (hclose : ∀ t, ‖W (polar r t) / W 0 - 1‖ ≤ 1/4)
    (hc : Continuous (fun t => W (polar r t))) :
    Real.pi / 2 * (r / lg (r^2)) ≤
      (int (fun t => C t ^ 3 * ((bump (polar r t) : ℂ) * W (polar r t))) / W 0).re := by
  let K := fun t : ℝ => C t ^ 3 * (((circleMap 0 1 t) ^ 3).re : ℂ)
  let D := fun t : ℝ => K t * (W (polar r t) / W 0 - 1)
  have cK : Continuous K := by unfold K C; simp_rw [circle_cart]; fun_prop
  have cD : Continuous D := cK.mul ((hc.div_const _).sub continuous_const)
  have hD : ‖int D‖ ≤ Real.pi / 2 := by
    unfold int
    calc
      _ ≤ (1/4 : ℝ) * |2 * Real.pi - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        have hK : ‖K t‖ ≤ 1 := by
          unfold K
          rw [norm_mul, norm_pow, norm_C, one_pow, one_mul, norm_real, Real.norm_eq_abs]
          exact (abs_re_le_norm _).trans_eq (by simp [norm_pow, norm_circleMap_zero])
        dsimp only [D]
        rw [norm_mul]
        nlinarith [mul_le_mul hK (hclose t) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
      _ = _ := by rw [sub_zero, abs_of_pos (by positivity)]; ring
  have hint : int (fun t => C t ^ 3 * ((bump (polar r t) : ℂ) * W (polar r t))) / W 0 =
      ((r / lg (r^2) : ℝ) : ℂ) * (int D + Real.pi) := by
    have hK := int_coeff
    unfold int at *
    rw [← intervalIntegral.integral_div]
    trans ∫ t in (0 : ℝ)..(2 * Real.pi), ((r / lg (r^2) : ℝ) : ℂ) * (D t + K t)
    · apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [polar_bump hr, ofReal_mul]
      unfold D K
      ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (cD.intervalIntegrable _ _) (cK.intervalIntegrable _ _)]
    exact congrArg (fun x : ℂ => ((r / lg (r^2) : ℝ) : ℂ) * ((∫ t : ℝ in 0..2 * Real.pi, D t) + x)) hK
  rw [hint, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, ofReal_re]
  have hed := (abs_le.mp ((abs_re_le_norm _).trans hD)).1
  rw [mul_comm (Real.pi / 2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr.le hL.le)

lemma lg_sqtend : Tendsto (fun r : ℝ => lg (r^2)) (𝓝[>] 0) atTop := by
  apply lg_tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hh : ContinuousAt (fun x : ℝ => x ^ 2) 0 := by fun_prop
    simpa using hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    exact sq_pos_of_pos (show 0 < r from hr)

lemma loglg_deriv {x : ℝ} (hx : 0 < x) (hL : 0 < lg (x^2)) :
    HasDerivAt (fun r : ℝ => Real.log (lg (r^2))) (-2 / (x * lg (x^2))) x := by
  have h := (((hasDerivAt_id x).pow 2).log (pow_ne_zero _ hx.ne')).const_sub 1
  apply (h.log hL.ne').congr_deriv
  simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  change -(2 * x / x^2) / lg (x^2) = _
  field_simp [hx.ne', hL.ne']

lemma impossible {J : ℝ → ℝ} {j δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1)
    (hJ : Tendsto J (𝓝[>] 0) (𝓝 j))
    (hJ' : ∀ r ∈ Ioo 0 δ, ∃ j', HasDerivAt J j' r ∧ j' ≤ -Real.pi / (r * lg (r^2))) : False := by
  let H := fun r : ℝ => J r - (Real.pi / 2) * Real.log (lg (r^2))
  have hH' : ∀ r ∈ Ioo 0 δ, ∃ h', HasDerivAt H h' r ∧ h' ≤ 0 := by
    intro r hr
    have ha : r ≤ 1 := hr.2.le.trans hδ
    obtain ⟨j', hj', hjle⟩ := hJ' r hr
    have hL : 0 < lg (r^2) := zero_lt_one.trans_le (lg_ge (sq_nonneg r) (by nlinarith [hr.1, ha]))
    refine ⟨_, hj'.sub ((loglg_deriv hr.1 hL).const_mul _), ?_⟩
    have he : (Real.pi / 2) * (-2 / (r * lg (r^2))) = -Real.pi / (r * lg (r^2)) := by ring
    rwa [he, sub_nonpos]
  have hant : AntitoneOn H (Ioo 0 δ) := by
    have hd' : DifferentiableOn ℝ H (Ioo 0 δ) := fun x hx => ((hH' x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hd'.continuousOn
    · rwa [isOpen_Ioo.interior_eq]
    · rw [isOpen_Ioo.interior_eq]
      intro x hx
      obtain ⟨d, hh, hh'⟩ := hH' x hx
      rwa [hh.deriv]
  let s := δ / 2
  have hs : s ∈ Ioo 0 δ := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have e₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), J r < j + 1 := hJ.eventually (Iio_mem_nhds (by linarith))
  have e₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (j + 1 - H s) / (Real.pi / 2) ≤ Real.log (lg (r^2)) :=
    (tendsto_atTop.1 (Real.tendsto_log_atTop.comp lg_sqtend)) _
  have e₃ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < s := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.1 : Iio s ∈ 𝓝 (0 : ℝ))
  have e₄ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, h1, h2, h3, h4⟩ := (e₁.and (e₂.and (e₃.and e₄))).exists
  have he := hant ⟨h4, h3.trans hs.2⟩ hs h3.le
  have hh := (div_le_iff₀ (half_pos Real.pi_pos)).mp h2
  change H s ≤ J r - (Real.pi / 2) * Real.log (lg (r^2)) at he
  linarith

lemma circEq (W P : ℂ → ℂ) (r : ℝ)
    (hcA : Continuous (A W P r)) (hcAr : Continuous (Ar W P r)) (hcP : Continuous (fun t => P (polar r t)))
    (hang : ∀ t, HasDerivAt (B W P r) ((r : ℂ) * Ar W P r t - A W P r t + 2 * C t ^ 3 * P (polar r t)) t) :
    (r : ℂ) * int (Ar W P r) - int (A W P r) + 2 * int (fun t => C t ^ 3 * P (polar r t)) = 0 := by
  have hcC : Continuous C := by unfold C; fun_prop
  let a := fun t => (r : ℂ) * Ar W P r t
  let b := A W P r
  let c := fun t => C t ^ 3 * P (polar r t)
  have ha : Continuous a := hcAr.const_mul _
  have hb : Continuous b := hcA
  have hc : Continuous c := (hcC.pow 3).mul hcP
  have e := int_deriv (f' := fun t => (a-b) t + 2 * c t)
    (fun t => (hang t).congr_deriv (by dsimp [a, b, c]; ring))
    ((ha.sub hb).add (hc.const_mul 2)) (by simp [B, C, polar, circle_cart])
  have e' : int (fun t => (a-b) t + 2 * c t) = int a - int b + 2 * int c := by
    unfold int
    rw [intervalIntegral.integral_add ((ha.sub hb).intervalIntegrable _ _) ((hc.const_mul 2).intervalIntegrable _ _)]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
    congr 1
    exact intervalIntegral.integral_const_mul _ _
  rw [e'] at e
  have ea : int a = (r : ℂ) * int (Ar W P r) := by
    unfold a int
    rw [intervalIntegral.integral_const_mul]
  rwa [ea] at e

lemma derFinish {r : ℝ} (hr : 0 < r) {H : ℝ → ℂ} {Y X Z : ℂ}
    (hd : HasDerivAt H Y r) (e : (r : ℂ) * Y - H r + 2 * X = 0) :
    HasDerivAt (fun r : ℝ => (H r / (r : ℂ) / Z).re) ((-(2 / r^2 : ℝ)) * (X / Z).re) r := by
  have hR : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hDer : HasDerivAt (fun s => H s / (s : ℂ)) ((-2 : ℂ) * X / (r : ℂ)^2) r := by
    apply (hd.div (ofRealCLM.hasFDerivAt.hasDerivAt (x := r)) hR).congr_deriv
    change (Y * (r : ℂ) - H r * 1) / (r : ℂ)^2 = _
    congr 1
    linear_combination e
  apply (reCLM.hasFDerivAt.comp_hasDerivAt r (hDer.div_const Z)).congr_deriv
  have hh : (-2 : ℂ) * X / (r : ℂ)^2 / Z = ((-(2 / r^2 : ℝ)) : ℂ) * (X / Z) := by push_cast; ring
  rw [hh]
  simp only [reCLM_apply, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, zero_mul, sub_zero]

lemma close_at {ρ : ℝ} (hρ : 0 < ρ) {W : ℂ → ℂ} (h0 : W 0 ≠ 0) (hW : ContinuousOn W (ball 0 ρ)) :
    ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, ‖W z / W 0 - 1‖ < 1/4 := by
  have hcont : ContinuousAt (fun z : ℂ => W z / W 0 - 1) 0 :=
    ((hW.continuousAt (ball_mem_nhds 0 hρ)).div_const _).sub continuousAt_const
  have hN : Tendsto (fun z : ℂ => ‖W z / W 0 - 1‖) (𝓝 0) (𝓝 (0 : ℝ)) := by simpa [h0] using hcont.norm.tendsto
  exact Metric.mem_nhds_iff.mp (hN (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))

set_option maxHeartbeats 1000000 in
lemma bad (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (W : ℂ → ℂ) (h0 : W 0 ≠ 0)
    (hW : ContDiffOn ℝ 1 W (ball 0 ρ))
    (hpde : ∀ z ∈ ball 0 ρ, fderiv ℝ W z I = I * fderiv ℝ (fun z => (1 + (bump z : ℂ)) * W z) z 1) : False := by
  let P := fun z : ℂ => (bump z : ℂ) * W z
  have hb : ContDiffOn ℝ 1 (fun z => (bump z : ℂ)) (ball 0 ρ) :=
    ofRealCLM.contDiff.contDiffOn.comp (bump_CD.mono (ball_subset_ball hρ1)) (mapsTo_univ ..)
  have hP : ContDiffOn ℝ 1 P (ball 0 ρ) := hb.mul hW
  have hp0 : P 0 = 0 := by simp [P, bump_zero]
  have pde (z : ℂ) (hz : z ∈ ball 0 ρ) : fderiv ℝ W z I = I * (fderiv ℝ W z 1 + fderiv ℝ P z 1) := by
    have hd := (hW.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have he := (hP.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have eq : (fun z => (1 + (bump z : ℂ)) * W z) = W + P := by funext z; simp [P, add_mul]
    simpa only [eq, fderiv_add hd he, add_apply] using hpde z hz
  let H := fun r => int (A W P r)
  let J := fun r : ℝ => (H r / (r : ℂ) / W 0).re
  have hc := A_cont hW hP
  have hd (r : ℝ) (hr : r ∈ Ioo (-ρ) ρ) : HasDerivAt H (int (Ar W P r)) r :=
    rad_int hc.1 hc.2 (fun _ hx t => Ar_deriv hW hP hx t) hr
  have hz : 0 ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have H0 : H 0 = 0 := by
    have e : A W P 0 = fun t => C t * W 0 := by funext t; simp [A, polar, hp0]
    have he : int C = 0 := by simpa using int_C_pow (n := 1) (by decide)
    unfold H
    rw [e]
    unfold int at *
    rw [intervalIntegral.integral_mul_const, he, zero_mul]
  have lim : Tendsto J (𝓝[>] 0) (𝓝 ((int (Ar W P 0) / W 0).re)) := by
    have hlim := (hd 0 hz).tendsto_slope_zero_right
    simp only [zero_add, H0, sub_zero, Complex.real_smul, ofReal_inv] at hlim
    have hh : Tendsto (fun r : ℝ => H r / (r : ℂ)) (𝓝[>] 0) (𝓝 (int (Ar W P 0))) := by
      simpa only [div_eq_mul_inv, mul_comm] using hlim
    exact Complex.continuous_re.continuousAt.tendsto.comp (hh.div_const _)
  obtain ⟨ε,hε,hε'⟩ := close_at hρ h0 hW.continuousOn
  let δ := min ε ρ
  have hδ : 0 < δ := lt_min hε hρ
  apply impossible hδ ((min_le_right ε ρ).trans hρ1) lim
  intro r hr
  have hrρ : r ∈ Ioo (-ρ) ρ := ⟨by linarith [hr.1], hr.2.trans_le (min_le_right _ _)⟩
  have hrR : 0 < r := hr.1
  have hL : 0 < lg (r^2) := zero_lt_one.trans_le
    (lg_ge (sq_nonneg r) (by have hle := hrρ.2.le.trans hρ1; nlinarith))
  let X := int (fun t => C t ^ 3 * P (polar r t))
  have e : (r : ℂ) * int (Ar W P r) - H r + 2 * X = 0 :=
    circEq W P r (cont_slice hc.1 hrρ) (cont_slice hc.2 hrρ) (cont_trace hP.continuousOn hrρ)
      (fun t => B_deriv hW hP hrρ t (pde _ (polar_mem hrρ t)))
  have hJ : HasDerivAt J ((-(2 / r^2 : ℝ)) * (X / W 0).re) r := derFinish hrR (hd r hrρ) e
  refine ⟨_, hJ, ?_⟩
  have hclose (t : ℝ) : ‖W (polar r t) / W 0 - 1‖ ≤ 1/4 := by
    apply le_of_lt (hε' _ ?_)
    rw [mem_ball, dist_zero_right, normpolar, abs_of_pos hrR]
    exact hr.2.trans_le (min_le_left _ _)
  have hpos : Real.pi / 2 * (r / lg (r^2)) ≤ (X / W 0).re :=
    projection_pos hrR hL hclose (cont_trace hW.continuousOn hrρ)
  calc
    _ ≤ -(2 / r^2) * (Real.pi / 2 * (r / lg (r^2))) :=
      mul_le_mul_of_nonpos_left hpos (neg_nonpos.mpr (by positivity))
    _ = _ := by field_simp [hrR.ne', hL.ne']

noncomputable def cp : ℂ ≃ₗᵢ[ℝ] S_mo_302400.Plane := Complex.orthonormalBasisOneI.repr

lemma cp_one : cp 1 = WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) := by
  apply cp.symm.injective
  simp [cp, Complex.orthonormalBasisOneI_repr_symm_apply]

lemma cp_I : cp I = WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) := by
  apply cp.symm.injective
  simp [cp, Complex.orthonormalBasisOneI_repr_symm_apply]

lemma cp_mem {z : ℂ} {r : ℝ} : cp z ∈ ball 0 r ↔ z ∈ ball 0 r := by
  simp [Metric.mem_ball, dist_zero_right]

end OMA

open OMA in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302400.main) := by
  intro h
  have hp : ∀ z ∈ ball (0 : ℂ) 1, 0 < 1 + bump z := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have hL := lg_ge (normSq_nonneg z) (by rw [ns]; nlinarith [norm_nonneg z])
    have hb := (bump_bound hz'.le).trans (div_le_self (norm_nonneg z) hL)
    linarith [(abs_le.mp hb).1]
  let G : S_mo_302400.Plane → ℝ := fun z => (1 + bump (cp.symm z)) ^ 2
  have hmem : ∀ z ∈ ball (0 : S_mo_302400.Plane) 1, cp.symm z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    apply cp_mem.mp
    simpa using hz
  have hG : ContDiffOn ℝ 1 G (ball 0 1) :=
    (contDiffOn_const.add (bump_CD.comp cp.symm.toContinuousLinearEquiv.contDiff.contDiffOn hmem)).pow 2
  obtain ⟨s,p,q,hs,hsub,hp',hq',hn,hpq⟩ := h (ball 0 1) 0 (fun _ => 1) G isOpen_ball
    (mem_ball_self zero_lt_one) contDiffOn_const hG (fun z hz => ⟨zero_lt_one, pow_pos (hp _ (hmem _ hz)) _⟩)
  let r := min s 1
  have hr : 0 < r := lt_min hs zero_lt_one
  have hrs : r ≤ s := min_le_left ..
  have hr1 : r ≤ 1 := min_le_right ..
  have hin : ∀ z ∈ ball (0 : ℂ) r, cp z ∈ ball (0 : S_mo_302400.Plane) s :=
    fun z hz => ball_subset_ball hrs (cp_mem.mpr hz)
  let P := fun z : ℂ => p (cp z)
  let Q := fun z : ℂ => q (cp z)
  let W := fun z => (P z : ℂ) + (Q z : ℂ) * I
  have hP := hp'.comp cp.toContinuousLinearEquiv.contDiff.contDiffOn hin
  have hQ := hq'.comp cp.toContinuousLinearEquiv.contDiff.contDiffOn hin
  have hW : ContDiffOn ℝ 1 W (ball 0 r) :=
    (ofRealCLM.contDiff.contDiffOn.comp hP (mapsTo_univ ..)).add
      ((ofRealCLM.contDiff.contDiffOn.comp hQ (mapsTo_univ ..)).mul contDiffOn_const)
  have hW0 : W 0 ≠ 0 := by
    intro hz
    have he := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp [W, P, Q, add_re, add_im, mul_re, mul_im] at he hi
    exact hn.elim (fun h => h he) (fun h => h hi)
  apply bad r hr hr1 W hW0 hW
  intro z hz
  have hx := hin z hz
  have hloc : ∀ᶠ x in nhds (cp z), Real.sqrt (G x) = 1 + bump (cp.symm x) := by
    filter_upwards [isOpen_ball.mem_nhds (hsub hx)] with x hx'
    exact (Real.sqrt_sq_eq_abs _).trans (abs_of_pos (hp _ (hmem _ hx')))
  have e := hpq (cp z) hx
  simp only [Real.sqrt_one, mul_one] at e
  let U := fun x => p x * Real.sqrt (G x)
  let V := fun x => q x * Real.sqrt (G x)
  have hU : ContDiffOn ℝ 1 U (ball 0 s) := hp'.mul ((hG.sqrt (fun x hx => (pow_pos (hp _ (hmem _ hx)) 2).ne')).mono hsub)
  have hV : ContDiffOn ℝ 1 V (ball 0 s) := hq'.mul ((hG.sqrt (fun x hx => (pow_pos (hp _ (hmem _ hx)) 2).ne')).mono hsub)
  have hLp := ((hp'.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt.comp z cp.toContinuousLinearEquiv.hasFDerivAt
  have hLq := ((hq'.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt.comp z cp.toContinuousLinearEquiv.hasFDerivAt
  have hLu := ((hU.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt.comp z cp.toContinuousLinearEquiv.hasFDerivAt
  have hLv := ((hV.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt.comp z cp.toContinuousLinearEquiv.hasFDerivAt
  have hLw : HasFDerivAt W (_ : ℂ →L[ℝ] ℂ) z := (ofRealCLM.hasFDerivAt.comp z hLp).add ((ofRealCLM.hasFDerivAt.comp z hLq).mul_const I)
  have hLuv : HasFDerivAt (fun t => (U (cp t) : ℂ) + (V (cp t) : ℂ) * I) (_ : ℂ →L[ℝ] ℂ) z :=
    (ofRealCLM.hasFDerivAt.comp z hLu).add ((ofRealCLM.hasFDerivAt.comp z hLv).mul_const I)
  have eq : (fun t => (U (cp t) : ℂ) + (V (cp t) : ℂ) * I) =ᶠ[nhds z]
      (fun t => (1 + (bump t : ℂ)) * W t) := by
    filter_upwards [cp.continuous.continuousAt.eventually hloc] with t ht
    simp [U, V, W, P, Q, ht, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [← eq.fderiv_eq, hLw.fderiv, hLuv.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    smul_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, cp_one, cp_I]
  change fderiv ℝ p (cp z) _ = - fderiv ℝ V (cp z) _ ∧ fderiv ℝ q (cp z) _ = fderiv ℝ U (cp z) _ at e
  rw [e.1, e.2]
  push_cast
  linear_combination -(fderiv ℝ V (cp z) (WithLp.toLp 2 (![1,0] : Fin 2 → ℝ)) : ℂ) * Complex.I_sq
