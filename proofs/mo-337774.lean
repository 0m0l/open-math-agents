import OMAStatements.S_mo_337774
import Mathlib
-- Credit: @pankajarm
-- Local zero sum for zeta'/zeta via an elementary continuation of zeta to Re s > 0,
-- Jensen's formula (Mathlib), and the Borel-Caratheodory theorem (Mathlib).
open Complex

namespace X346Z

noncomputable def aT (n : ℕ) (s : ℂ) : ℂ :=
  ((n:ℂ) + 1) ^ (-s) - (((n:ℂ) + 2) ^ (1 - s) - ((n:ℂ) + 1) ^ (1 - s)) / (1 - s)

lemma aT_bound (n : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖aT n s‖ ≤ ‖s‖ * ((n:ℝ) + 1) ^ (-s.re - 1) := by
  set x0 : ℝ := (n:ℝ) + 1 with hx0
  have hx0pos : 0 < x0 := by positivity
  have hx01 : 1 ≤ x0 := by simp [hx0]
  set B : ℝ := ‖s‖ * x0 ^ (-s.re - 1) with hB
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1' : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  -- derivative of y ↦ y^(-s)
  have hd1 : ∀ y ∈ Set.Icc x0 (x0 + 1),
      HasDerivWithinAt (fun y : ℝ => (y:ℂ) ^ (-s)) ((-s) * (y:ℂ) ^ (-s - 1)) (Set.Icc x0 (x0+1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    exact (hasDerivAt_ofReal_cpow_const hy0 (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hb1 : ∀ y ∈ Set.Icc x0 (x0 + 1), ‖(-s) * (y:ℂ) ^ (-s - 1)‖ ≤ B := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0pos hy.1 (by linarith))
      (norm_nonneg _)
  have step1 : ∀ y ∈ Set.Icc x0 (x0 + 1), ‖(y:ℂ) ^ (-s) - (x0:ℂ) ^ (-s)‖ ≤ B := by
    intro y hy
    have := (convex_Icc x0 (x0+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hb1
      (Set.left_mem_Icc.mpr (by linarith)) hy
    have hB0 : 0 ≤ B := by positivity
    calc _ ≤ B * ‖y - x0‖ := this
      _ ≤ B * 1 := by
        gcongr
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hy.1, hy.2]
      _ = B := mul_one B
  have hd2 : ∀ y ∈ Set.Icc x0 (x0 + 1),
      HasDerivWithinAt (fun y : ℝ => (y:ℂ) ^ (1 - s) / (1 - s) - (y:ℂ) * (x0:ℂ) ^ (-s))
        ((y:ℂ) ^ (-s) - (x0:ℂ) ^ (-s)) (Set.Icc x0 (x0+1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h1 := (hasDerivAt_ofReal_cpow_const hy0 hs1').div_const (1 - s)
    have h2 := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const ((x0:ℂ) ^ (-s))
    have h3 := h1.sub h2
    have e : (1 - s) * (y:ℂ) ^ (1 - s - 1) / (1 - s) - Complex.ofRealCLM 1 * (x0:ℂ) ^ (-s)
        = (y:ℂ) ^ (-s) - (x0:ℂ) ^ (-s) := by
      rw [mul_div_cancel_left₀ _ hs1']
      simp
    rw [e] at h3
    exact h3.hasDerivWithinAt
  have step2 := (convex_Icc x0 (x0+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd2 step1
      (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have e2 : ((((x0 + 1 : ℝ)) : ℂ) ^ (1 - s) / (1 - s) - ((x0 + 1 : ℝ) : ℂ) * (x0:ℂ) ^ (-s)) -
      ((x0:ℂ) ^ (1 - s) / (1 - s) - (x0:ℂ) * (x0:ℂ) ^ (-s)) = - aT n s := by
    simp only [aT, hx0]
    push_cast
    ring_nf
  rw [e2, norm_neg] at step2
  calc ‖aT n s‖ ≤ B * ‖x0 + 1 - x0‖ := step2
    _ = B := by simp

lemma summable_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => ((n:ℝ) + 1) ^ (-δ - 1)) := by
  have h := (Real.summable_one_div_nat_rpow (p := δ + 1)).mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  push_cast
  rw [one_div, ← Real.rpow_neg (by positivity)]
  ring_nf

lemma aT_summable {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : Summable (fun n => aT n s) := by
  refine Summable.of_norm_bounded ((summable_bound hs).mul_left ‖s‖) (fun n => aT_bound n hs hs1)

lemma zeta_eq_aux {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + ∑' n, aT n s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs1' : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  set b : ℕ → ℂ := fun n => (((n:ℂ) + 2) ^ (1 - s) - ((n:ℂ) + 1) ^ (1 - s)) / (1 - s) with hb
  have hterm : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1) ^ s) := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    refine h.congr (fun n => ?_)
    push_cast; rfl
  have hsplit : ∀ n : ℕ, 1 / ((n:ℂ) + 1) ^ s = aT n s + b n := by
    intro n
    simp only [aT, hb]
    rw [cpow_neg, one_div]; ring
  have hbs : Summable b := by
    refine (hterm.sub (aT_summable hs0 hs1)).congr (fun n => ?_)
    rw [hsplit n]; ring
  have hbsum : ∑' n, b n = 1 / (s - 1) := by
    have h1 := hbs.hasSum.tendsto_sum_nat
    have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, b i =
        (((N:ℂ) + 1) ^ (1 - s) - 1) / (1 - s) := by
      intro N
      have := Finset.sum_range_sub (fun i : ℕ => ((i:ℂ) + 1) ^ (1 - s) / (1 - s)) N
      simp only [hb]
      have e1 : (((N:ℂ) + 1) ^ (1 - s) - 1) / (1 - s) =
          ((N:ℂ) + 1) ^ (1 - s) / (1 - s) - (((0:ℕ):ℂ) + 1) ^ (1 - s) / (1 - s) := by
        simp [sub_div]
      rw [e1, ← this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      push_cast
      rw [sub_div]; ring_nf
    have h2 : Filter.Tendsto (fun N : ℕ => (((N:ℂ) + 1) ^ (1 - s) - 1) / (1 - s))
        Filter.atTop (nhds ((0 - 1) / (1 - s))) := by
      refine ((Filter.Tendsto.sub ?_ tendsto_const_nhds).div_const _)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have e : ∀ N : ℕ, ‖((N:ℂ) + 1) ^ (1 - s)‖ = ((N:ℝ) + 1) ^ (1 - s.re) := by
        intro N
        have := norm_cpow_eq_rpow_re_of_pos (x := (N:ℝ) + 1) (by positivity) (1 - s)
        push_cast at this
        rw [this]; simp
      simp_rw [e]
      have h3 : Filter.Tendsto (fun N : ℕ => ((N:ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h4 := (tendsto_rpow_neg_atTop (y := s.re - 1) (by linarith)).comp h3
      refine h4.congr (fun N => ?_)
      simp only [Function.comp]
      ring_nf
    simp_rw [hpart] at h1
    have := tendsto_nhds_unique h1 h2
    rw [this]
    field_simp
    ring
  rw [show (fun n : ℕ => 1 / ((n:ℂ) + 1) ^ s) = fun n => aT n s + b n from funext hsplit,
    (aT_summable hs0 hs1).tsum_add hbs, hbsum]
  ring

lemma aT_differentiableAt (n : ℕ) {s : ℂ} (hs1 : s ≠ 1) : DifferentiableAt ℂ (aT n) s := by
  have hs1' : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hn1 : ((n:ℂ) + 1) ≠ 0 := by norm_cast
  have hn2 : ((n:ℂ) + 2) ≠ 0 := by norm_cast
  unfold aT
  refine (differentiableAt_id.neg.const_cpow (Or.inl hn1)).sub
    (((((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hn2)).sub
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hn1))).div
      ((differentiableAt_const _).sub differentiableAt_id) hs1')

lemma tsum_aT_differentiableAt {s0 : ℂ} (hs : 0 < s0.re) (hs1 : s0 ≠ 1) :
    DifferentiableAt ℂ (fun s => ∑' n, aT n s) s0 := by
  set W : Set ℂ := {s | s0.re / 2 < s.re} ∩ {s | ‖s‖ < ‖s0‖ + 1} ∩ {1}ᶜ with hW
  have hWo : IsOpen W := by
    refine ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)).inter isOpen_compl_singleton
  have hs0W : s0 ∈ W := ⟨⟨by simp; linarith, by simp⟩, hs1⟩
  have hd : DifferentiableOn ℂ (fun s => ∑' n, aT n s) W := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_bound (δ := s0.re / 2) (by linarith)).mul_left (‖s0‖ + 1))
      (fun n s hs => (aT_differentiableAt n hs.2).differentiableWithinAt) hWo ?_
    intro n s hsW
    have h1 : s0.re / 2 < s.re := hsW.1.1
    have h2 : ‖s‖ < ‖s0‖ + 1 := hsW.1.2
    refine (aT_bound n (by linarith) hsW.2).trans ?_
    have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by simp
    exact mul_le_mul h2.le (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
      (by positivity)
  exact hd.differentiableAt (hWo.mem_nhds hs0W)

lemma zeta_eq_half {e : ℝ} (he : e ≠ 0) {s : ℂ} (hs : 0 < s.re) (hse : 1 < e * s.im) :
    riemannZeta s = 1 / (s - 1) + ∑' n, aT n s := by
  set V : Set ℂ := {s | 0 < s.re} ∩ {s | 1 < e * s.im} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  have hne1 : ∀ s ∈ V, s ≠ 1 := by
    rintro s ⟨-, h⟩ rfl; norm_num at h
  have hVc : Convex ℝ V := by
    refine (convex_halfSpace_re_gt 0).inter ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hx hy ⊢
    have : e * (a * x.im + b * y.im) = a * (e * x.im) + b * (e * y.im) := by ring
    rw [this]
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp at hab; subst hab; linarith
    · nlinarith
  have hf : AnalyticOnNhd ℂ riemannZeta V :=
    DifferentiableOn.analyticOnNhd (f := riemannZeta)
      (fun s hs => (differentiableAt_riemannZeta (hne1 s hs)).differentiableWithinAt) hVo
  have hg : AnalyticOnNhd ℂ (fun s => 1 / (s - 1) + ∑' n, aT n s) V := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hVo
    have h1 : w - 1 ≠ 0 := sub_ne_zero.mpr (hne1 w hw)
    have hA : DifferentiableAt ℂ (fun s : ℂ => 1 / (s - 1)) w := by
      fun_prop (disch := exact h1)
    exact (hA.add (tsum_aT_differentiableAt hw.1 (hne1 w hw))).differentiableWithinAt
  set z0 : ℂ := (2:ℂ) + (2 / e : ℝ) * I with hz0
  have hz0re : z0.re = 2 := by simp [hz0]
  have hz0im : z0.im = 2 / e := by simp [hz0]
  have hz0V : z0 ∈ V := by
    refine ⟨show 0 < z0.re by rw [hz0re]; norm_num, ?_⟩
    show 1 < e * z0.im
    rw [hz0im, mul_div_cancel₀ _ he]; norm_num
  have hev : riemannZeta =ᶠ[nhds z0] (fun s => 1 / (s - 1) + ∑' n, aT n s) := by
    have : {s : ℂ | 1 < s.re} ∈ nhds z0 :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp [hz0re])
    filter_upwards [this] with s hs
    exact zeta_eq_aux hs
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hVc.isPreconnected hz0V hev ⟨hs, hse⟩

lemma zeta_eq_strip {s : ℂ} (hs : 0 < s.re) (him : 1 < |s.im|) :
    riemannZeta s = 1 / (s - 1) + ∑' n, aT n s := by
  rcases le_or_gt 0 s.im with h | h
  · rw [abs_of_nonneg h] at him
    exact zeta_eq_half one_ne_zero hs (by linarith)
  · rw [abs_of_neg h] at him
    exact zeta_eq_half (e := -1) (by norm_num) hs (by linarith)

/-- Polynomial bound. -/
lemma zeta_norm_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (him : 1 < |s.im|) :
    ‖riemannZeta s‖ ≤ 1 + ‖s‖ * ∑' n : ℕ, ((n:ℝ) + 1) ^ (-δ - 1) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at him
  rw [zeta_eq_strip hs0 him]
  have h1 : ‖1 / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have : 1 ≤ ‖s - 1‖ := by
      have := abs_im_le_norm (s - 1)
      simp at this; linarith
    exact (div_le_one (by linarith)).mpr this
  have h2 : ‖∑' n, aT n s‖ ≤ ‖s‖ * ∑' n : ℕ, ((n:ℝ) + 1) ^ (-δ - 1) := by
    rw [← tsum_mul_left]
    refine tsum_of_norm_bounded (((summable_bound hδ).mul_left ‖s‖).hasSum) ?_
    · intro n
      refine (aT_bound n hs0 hs1).trans ?_
      have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by simp
      gcongr
  calc _ ≤ ‖1 / (s - 1)‖ + ‖∑' n, aT n s‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2

open ArithmeticFunction in
lemma zeta_lower : ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, s.re = 3 / 2 → 1 ≤ K * ‖riemannZeta s‖ := by
  have hsum : Summable (fun n => ‖LSeries.term (1 : ℕ → ℂ) ((3:ℂ) / 2) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num)).norm
  set K : ℝ := ∑' n, ‖LSeries.term (1 : ℕ → ℂ) ((3:ℂ) / 2) n‖ with hK
  have hK0 : 0 < K := by
    have h1 : ‖LSeries.term (1 : ℕ → ℂ) ((3:ℂ) / 2) 1‖ = 1 := by simp [LSeries.term]
    have := hsum.le_tsum 1 (fun j _ => norm_nonneg _)
    rw [h1] at this; rw [hK]; linarith
  refine ⟨K, hK0, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have hmul := LSeries_one_mul_Lseries_moebius hs1
  rw [LSeries_one_eq_riemannZeta hs1] at hmul
  have hbound : ‖LSeries (fun n => ((moebius n : ℤ) : ℂ)) s‖ ≤ K := by
    unfold LSeries
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact (LSeriesSummable_moebius_iff.mpr hs1).norm
    · refine Summable.tsum_le_tsum (fun n => ?_) (LSeriesSummable_moebius_iff.mpr hs1).norm hsum
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      split_ifs with hn
      · rfl
      · have hre : ((3:ℂ) / 2).re = s.re := by rw [hs]; norm_num
        rw [hre]
        gcongr
        simp only [Pi.one_apply, norm_one]
        have := abs_moebius_le_one (n := n)
        rw [Complex.norm_intCast]
        exact_mod_cast this
  have := congrArg norm hmul
  rw [norm_mul, norm_one] at this
  calc (1:ℝ) = ‖riemannZeta s‖ * ‖LSeries (fun n => ((moebius n : ℤ) : ℂ)) s‖ := this.symm
    _ ≤ ‖riemannZeta s‖ * K := by gcongr
    _ = K * ‖riemannZeta s‖ := by ring

lemma factor_one {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {a : ℂ}
    (ha : a ∈ U) (hfin : analyticOrderAt f a ≠ ⊤) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g a ≠ 0 ∧
      ∀ z, f z = (z - a) ^ analyticOrderNatAt f a * g z := by
  have hfa : AnalyticAt ℂ f a := hf.analyticAt (hU.mem_nhds ha)
  obtain ⟨p, hp⟩ := hfa
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hfin
    rw [analyticOrderAt_eq_top]
    exact hp.locally_zero_iff.mpr rfl
  set g := (Function.swap dslope a)^[p.order] f with hg
  have hga : AnalyticAt ℂ g a := ⟨_, hp.has_fpower_series_iterate_dslope_fslope p.order⟩
  have hgne : g a ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp0
  have heq : ∀ z, f z = (z - a) ^ p.order * g z := fun z => by
    have := hp.eq_pow_order_mul_iterate_dslope z
    simpa [smul_eq_mul] using this
  have hord : analyticOrderNatAt f a = p.order := by
    have h1 : analyticOrderAt f a = (p.order : ℕ∞) := by
      rw [hp.analyticAt.analyticOrderAt_eq_natCast]
      exact ⟨g, hga, hgne, Filter.Eventually.of_forall (fun z => by rw [heq z, smul_eq_mul])⟩
    simp [analyticOrderNatAt, h1]
  have hgd : ∀ k : ℕ, DifferentiableOn ℂ ((Function.swap dslope a)^[k] f) U := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (differentiableOn_dslope (hU.mem_nhds ha)).mpr ih
  refine ⟨g, hgd _, hgne, fun z => ?_⟩
  rw [hord]; exact heq z

lemma factor_finset {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (S : Finset ℂ) (hS : ∀ u ∈ S, u ∈ U) (hfin : ∀ u ∈ S, analyticOrderAt f u ≠ ⊤) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ u ∈ S, g u ≠ 0) ∧
      ∀ z, f z = (∏ u ∈ S, (z - u) ^ analyticOrderNatAt f u) * g z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert a S haS ih =>
    obtain ⟨g1, hg1d, hg1ne, hg1eq⟩ := ih (fun u hu => hS u (Finset.mem_insert_of_mem hu))
      (fun u hu => hfin u (Finset.mem_insert_of_mem hu))
    set P : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ analyticOrderNatAt f u with hP
    have hPd : Differentiable ℂ P := by
      intro z
      simp only [hP]
      fun_prop
    have hPa : P a ≠ 0 := by
      simp only [hP]
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => haS (h ▸ hu)))
    have haU : a ∈ U := hS a (Finset.mem_insert_self a S)
    have hfeq : f = P * g1 := funext hg1eq
    have hg1a : AnalyticAt ℂ g1 a := hg1d.analyticAt (hU.mem_nhds haU)
    have hordeq : analyticOrderAt g1 a = analyticOrderAt f a := by
      rw [hfeq, analyticOrderAt_mul (hPd.analyticAt a) hg1a]
      rw [(analyticOrderAt_eq_zero).mpr (Or.inr hPa), zero_add]
    have hfin1 : analyticOrderAt g1 a ≠ ⊤ := hordeq ▸ hfin a (Finset.mem_insert_self a S)
    have hnat : analyticOrderNatAt g1 a = analyticOrderNatAt f a := by
      simp [analyticOrderNatAt, hordeq]
    obtain ⟨g2, hg2d, hg2a, hg2eq⟩ := factor_one hU hg1d haU hfin1
    refine ⟨g2, hg2d, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hg2a
      · intro h0
        apply hg1ne u hu
        rw [hg2eq u, h0, mul_zero]
    · intro z
      rw [Finset.prod_insert haS, hg1eq z, hg2eq z, hnat]
      ring

lemma logDeriv_bound {g : ℂ → ℂ} {c : ℂ} {r0 r1 A : ℝ} (hr0 : 0 ≤ r0) (hr01 : r0 < r1)
    (hA : 0 < A) (hgd : DifferentiableOn ℂ g (Metric.ball c r1))
    (hg0 : ∀ z ∈ Metric.ball c r1, g z ≠ 0)
    (hgA : ∀ z ∈ Metric.ball c r1, ‖g z‖ ≤ Real.exp A * ‖g c‖) :
    ∀ s ∈ Metric.closedBall c r0,
      ‖logDeriv g s‖ ≤ 2 * A * ((r0 + r1) / 2) / ((r1 - r0) / 2) / ((r1 - r0) / 2) := by
  intro s hs
  have hr1 : 0 < r1 := by linarith
  have hcB : c ∈ Metric.ball c r1 := Metric.mem_ball_self hr1
  set B := Metric.ball c r1 with hB
  have hBo : IsOpen B := Metric.isOpen_ball
  set L : ℂ → ℂ := fun z => deriv g z / g z with hL
  have hLd : DifferentiableOn ℂ L B := (hgd.deriv hBo).div hgd hg0
  obtain ⟨H, hHc, hH⟩ := (hLd.isExactOn_ball).with_val_at c 0
  have hHd : DifferentiableOn ℂ H B := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  -- g = g c * exp H on B
  have hk : ∀ z ∈ B, g z * Complex.exp (-H z) = g c := by
    set k : ℂ → ℂ := fun z => g z * Complex.exp (-H z) with hk
    have hkd : ∀ z ∈ B, HasDerivAt k 0 z := by
      intro z hz
      have h1 : HasDerivAt g (deriv g z) z :=
        (hgd.differentiableAt (hBo.mem_nhds hz)).hasDerivAt
      have h2 := ((hH z hz).neg).cexp
      have h3 := h1.mul h2
      have e : deriv g z * Complex.exp ((-H) z) + g z * (Complex.exp ((-H) z) * -L z) = 0 := by
        simp only [hL]
        field_simp [hg0 z hz]
        ring
      rw [e] at h3
      exact h3
    have hkD : DifferentiableOn ℂ k B := fun z hz => (hkd z hz).differentiableAt.differentiableWithinAt
    intro z hz
    have := hBo.is_const_of_deriv_eq_zero (convex_ball c r1).isPreconnected hkD
      (fun w hw => (hkd w hw).deriv) hz hcB
    simpa [hk, hHc] using this
  have hgc : g c ≠ 0 := hg0 c hcB
  have hre : ∀ z ∈ B, (H z).re ≤ A := by
    intro z hz
    have e : g z = g c * Complex.exp (H z) := by
      have := hk z hz
      rw [← this, mul_assoc, ← Complex.exp_add]; simp
    have h1 := hgA z hz
    rw [e, norm_mul, Complex.norm_exp, mul_comm] at h1
    have h2 : Real.exp (H z).re ≤ Real.exp A := le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hgc)
    exact Real.exp_le_exp.mp h2
  -- Borel-Carathéodory
  set r2 := (r0 + r1) / 2 with hr2
  set δ := (r1 - r0) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hBC : ∀ z ∈ Metric.closedBall c r2, ‖H z‖ ≤ 2 * A * r2 / δ := by
    intro z hz
    set F : ℂ → ℂ := fun w => H (c + w) with hF
    have hFd : DifferentiableOn ℂ F (Metric.ball 0 r1) := by
      intro w hw
      have : c + w ∈ B := by
        simp only [hB, Metric.mem_ball, dist_eq_norm] at hw ⊢
        simpa using hw
      exact ((hHd.differentiableAt (hBo.mem_nhds this)).comp w
        ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
    have hFm : Set.MapsTo F (Metric.ball 0 r1) {z | z.re ≤ A} := by
      intro w hw
      have : c + w ∈ B := by
        simp only [hB, Metric.mem_ball, dist_eq_norm] at hw ⊢
        simpa using hw
      exact hre _ this
    have hzw : z - c ∈ Metric.ball (0:ℂ) r1 := by
      simp only [Metric.mem_ball, dist_zero_right]
      have := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at this
      linarith
    have := Complex.borelCaratheodory hA hFd hFm hr1 hzw
    have hF0 : F 0 = 0 := by simp [hF, hHc]
    rw [hF0, norm_zero, zero_mul, zero_div, add_zero] at this
    simp only [hF, add_sub_cancel] at this
    have hn : ‖z - c‖ ≤ r2 := by
      have := Metric.mem_closedBall.mp hz; rwa [dist_eq_norm] at this
    have hr2d : r1 - r2 = δ := by rw [hr2, hδ]; ring
    calc ‖H z‖ ≤ 2 * A * ‖z - c‖ / (r1 - ‖z - c‖) := this
      _ ≤ 2 * A * r2 / (r1 - r2) := by
        have : 0 < r1 - r2 := by linarith
        gcongr
      _ = 2 * A * r2 / δ := by rw [hr2d]
  -- Cauchy estimate
  have hsub : Metric.closedBall s δ ⊆ Metric.closedBall c r2 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz hs ⊢
    have := dist_triangle z s c
    rw [hr2]; rw [hδ] at hz; linarith
  have hsubB : Metric.closedBall c r2 ⊆ B := by
    apply Metric.closedBall_subset_ball
    rw [hr2]; linarith
  have hdc : DiffContOnCl ℂ H (Metric.ball s δ) :=
    hHd.diffContOnCl_ball (hsub.trans hsubB)
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0 hdc
    (fun z hz => hBC z (hsub (Metric.sphere_subset_closedBall hz)))
  have hsB : s ∈ B := hsubB (Metric.closedBall_subset_closedBall (by rw [hr2]; linarith) hs)
  rw [(hH s hsB).deriv] at hC
  rw [logDeriv_apply]
  exact hC

open MeromorphicOn in
lemma jensen_count {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) (hfc : f c ≠ 0)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M)
    (Z : Finset ℂ) (hZ : ∀ u ∈ Z, u ∈ Metric.closedBall c r) :
    ((∑ u ∈ Z, analyticOrderNatAt f u : ℕ) : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  classical
  have hR : 0 < R := hr.trans hrR
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall c |R|) := by rwa [abs_of_pos hR]
  have hb' : ∀ z ∈ Metric.sphere c |R|, ‖f z‖ ≤ M := by rwa [abs_of_pos hR]
  have hJ := AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM hf' hfc hb'
  rw [abs_of_pos hr] at hJ
  set D := divisor f (Metric.closedBall c r) with hD
  have hfr : AnalyticOnNhd ℂ f (Metric.closedBall c r) :=
    hf.mono (Metric.closedBall_subset_closedBall hrR.le)
  have hDnn : 0 ≤ D := hfr.divisor_nonneg
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c r)
  set T := hfin.toFinset ∪ Z with hT
  have hsupp : Function.support D ⊆ (T : Set ℂ) := by
    intro x hx; simp [hT, hx]
  have hfs : ∑ᶠ u, D u = ∑ u ∈ T, D u := finsum_eq_sum_of_support_subset _ hsupp
  have hval : ∀ u ∈ Z, D u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    rw [hD, hfr.divisor_apply (hZ u hu)]
    unfold analyticOrderNatAt
    cases h : analyticOrderAt f u with
    | top => simp
    | coe n => simp
  have hle : (∑ u ∈ Z, (analyticOrderNatAt f u : ℤ)) ≤ ∑ᶠ u, D u := by
    rw [hfs]
    calc (∑ u ∈ Z, (analyticOrderNatAt f u : ℤ)) = ∑ u ∈ Z, D u :=
          Finset.sum_congr rfl (fun u hu => (hval u hu).symm)
      _ ≤ ∑ u ∈ T, D u := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun u _ _ => hDnn u)
  have hle' : ((∑ u ∈ Z, analyticOrderNatAt f u : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    have : ((∑ u ∈ Z, analyticOrderNatAt f u : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
      push_cast; exact hle
    exact_mod_cast this
  exact hle'.trans hJ

lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

lemma stripPoint_re (x t : ℝ) : (OMA.S_mo_337774.stripPoint x t).re = x := by
  simp [OMA.S_mo_337774.stripPoint]

lemma stripPoint_im (x t : ℝ) : (OMA.S_mo_337774.stripPoint x t).im = t := by
  simp [OMA.S_mo_337774.stripPoint]

lemma logDeriv_prod_pow (Z : Finset ℂ) (m : ℂ → ℕ) {s : ℂ} (hs : ∀ u ∈ Z, s ≠ u) :
    logDeriv (fun z => ∏ u ∈ Z, (z - u) ^ m u) s = ∑ u ∈ Z, (m u : ℂ) / (s - u) := by
  rw [logDeriv_prod]
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [logDeriv_fun_pow (by fun_prop)]
    rw [logDeriv_apply]
    simp [div_eq_mul_inv]
  · intro u hu
    exact pow_ne_zero _ (sub_ne_zero.mpr (hs u hu))
  · intro u hu; fun_prop

lemma alg_bound {M Zc q r1 d Gc e : ℝ} {N : ℕ} (hZc : 0 < Zc) (hr1 : 0 < r1) (hd : 0 < d)
    (hq : q = r1 / d) (hM : 0 ≤ M) (he : 1 ≤ e) (hGc : Zc ≤ r1 ^ N * Gc) :
    M / d ^ N ≤ (M / Zc) * q ^ N * e * Gc := by
  have hr1N : 0 < r1 ^ N := pow_pos hr1 N
  have hdN : 0 < d ^ N := pow_pos hd N
  have hGc0 : 0 ≤ Gc := by
    by_contra h
    push Not at h
    nlinarith
  have e1 : M / d ^ N = (M / Zc) * q ^ N * (Zc / r1 ^ N) := by
    rw [hq, div_pow]; field_simp
  rw [e1]
  have h2 : Zc / r1 ^ N ≤ Gc := by rw [div_le_iff₀ hr1N, mul_comm]; exact hGc
  have h3 : 0 ≤ (M / Zc) * q ^ N := by
    rw [hq]; positivity
  calc (M / Zc) * q ^ N * (Zc / r1 ^ N) ≤ (M / Zc) * q ^ N * Gc :=
        mul_le_mul_of_nonneg_left h2 h3
    _ ≤ (M / Zc) * q ^ N * e * Gc := by
        have : 0 ≤ (M / Zc) * q ^ N * Gc := mul_nonneg h3 hGc0
        nlinarith

set_option maxHeartbeats 1000000 in
theorem key : ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 ≤ |t| →
        ∃ Z : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ Z ↔
            riemannZeta ρ = 0 ∧ ‖ρ - OMA.S_mo_337774.stripPoint (3 / 2) t‖ ≤ 3 / 2 - 3 * σ / 4) ∧
          ∀ x : ℝ, σ ≤ x → x ≤ 1 → riemannZeta (OMA.S_mo_337774.stripPoint x t) ≠ 0 →
            ‖logDeriv riemannZeta (OMA.S_mo_337774.stripPoint x t) +
              1 / (OMA.S_mo_337774.stripPoint x t - 1) -
              ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) /
                (OMA.S_mo_337774.stripPoint x t - ρ)‖ ≤ C * Real.log |t| := by
  intro σ hσ hσ1
  obtain ⟨K0, hK0, hlow⟩ := zeta_lower
  set S : ℝ := ∑' n : ℕ, ((n:ℝ) + 1) ^ (-(σ / 2) - 1) with hSdef
  have hS : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  set K1 : ℝ := 1 + 2 * S with hK1
  have hK1pos : 1 ≤ K1 := by rw [hK1]; linarith
  set r0 : ℝ := 3 / 2 - σ with hr0
  set r1 : ℝ := 3 / 2 - 3 * σ / 4 with hr1
  set R : ℝ := 3 / 2 - σ / 2 with hR
  have hr0nn : 0 ≤ r0 := by rw [hr0]; linarith
  have hr01 : r0 < r1 := by rw [hr0, hr1]; linarith
  have hr1R : r1 < R := by rw [hr1, hR]; linarith
  have hr1pos : 0 < r1 := by linarith
  have hRpos : 0 < R := by linarith
  have hR32 : R < 3 / 2 := by rw [hR]; linarith
  set q : ℝ := r1 / (R - r1) with hq
  have hRr1 : 0 < R - r1 := by linarith
  have hq1 : 1 ≤ q := by
    rw [hq, le_div_iff₀ hRr1, hr1, hR]; linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  set lam : ℝ := Real.log (R / r1) with hlam
  have hlampos : 0 < lam := Real.log_pos ((one_lt_div hr1pos).mpr hr1R)
  set a1 : ℝ := 1 + |Real.log (K1 * K0)| with ha1def
  have ha1 : 1 ≤ a1 := by rw [ha1def]; linarith [abs_nonneg (Real.log (K1 * K0))]
  set K2 : ℝ := 2 * ((r0 + r1) / 2) / ((r1 - r0) / 2) / ((r1 - r0) / 2) with hK2def
  have hK2 : 0 ≤ K2 := by
    rw [hK2def]; have : 0 < r1 - r0 := by linarith
    positivity
  refine ⟨K2 * (a1 + a1 * Real.log q / lam + 1) + 1, by positivity, ?_⟩
  intro t ht
  set c : ℂ := OMA.S_mo_337774.stripPoint (3 / 2) t with hc
  have hcre : c.re = 3 / 2 := stripPoint_re _ _
  have hcim : c.im = t := stripPoint_im _ _
  set Lg : ℝ := Real.log |t| with hLg
  have hLg1 : 1 ≤ Lg := by
    have := Real.log_le_log (by norm_num) ht
    linarith [log_three_gt_one]
  have ht1 : 1 ≤ |t| := by linarith
  -- geometry of the big disk
  have hgeo : ∀ z ∈ Metric.closedBall c R, σ / 2 ≤ z.re ∧ 1 < |z.im| ∧ ‖z‖ ≤ 2 * |t| := by
    intro z hz
    have hz' : ‖z - c‖ ≤ R := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz
    have h1 := abs_re_le_norm (z - c)
    have h2 := abs_im_le_norm (z - c)
    rw [sub_re, hcre] at h1
    rw [sub_im, hcim] at h2
    refine ⟨?_, ?_, ?_⟩
    · have := (abs_le.mp (h1.trans hz')).1; rw [hR] at this; linarith
    · have h3 := abs_sub_abs_le_abs_sub z.im t
      have : |t| - |z.im| ≤ |z.im - t| := by
        have := abs_sub_abs_le_abs_sub t z.im
        rw [abs_sub_comm] at this; linarith
      linarith
    · have hcn : ‖c‖ ≤ 3 / 2 + |t| := by
        rw [hc, OMA.S_mo_337774.stripPoint]
        refine (norm_add_le _ _).trans ?_
        simp
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ R + (3 / 2 + |t|) := add_le_add hz' hcn
        _ ≤ 2 * |t| := by rw [hR]; linarith
  set M : ℝ := |t| * K1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hzetaM : ∀ z ∈ Metric.closedBall c R, ‖riemannZeta z‖ ≤ M := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hgeo z hz
    refine (zeta_norm_le (δ := σ / 2) (by linarith) h1 h2).trans ?_
    rw [← hSdef, hM, hK1]
    nlinarith
  -- holomorphy
  set U : Set ℂ := Metric.ball c (3 / 2) with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have h1U : ∀ z ∈ U, z ≠ 1 := by
    rintro z hz rfl
    have := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at this
    have h2 := abs_im_le_norm (1 - c)
    rw [sub_im, hcim] at h2
    simp at h2
    linarith
  have hBU : Metric.closedBall c R ⊆ U := Metric.closedBall_subset_ball hR32
  have hζd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (h1U z hz)).differentiableWithinAt
  have hζa : AnalyticOnNhd ℂ riemannZeta U := hζd.analyticOnNhd hUo
  have hcU : c ∈ U := Metric.mem_ball_self (by norm_num)
  have hζc : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hcre]; norm_num)
  have hζclow : 1 ≤ K0 * ‖riemannZeta c‖ := hlow c hcre
  have hζcpos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hζc
  -- zeros
  have hfinZ : (Metric.closedBall c r1 ∩ riemannZetaZeros).Finite :=
    (isCompact_closedBall c r1).inter_riemannZetaZeros_finite
  set Z : Finset ℂ := hfinZ.toFinset with hZ
  have hZmem : ∀ ρ, ρ ∈ Z ↔ riemannZeta ρ = 0 ∧ ‖ρ - c‖ ≤ r1 := by
    intro ρ
    simp [hZ, mem_riemannZetaZeros, dist_eq_norm, and_comm]
  refine ⟨Z, hZmem, ?_⟩
  intro x hx hx1 hzs
  set s : ℂ := OMA.S_mo_337774.stripPoint x t with hs
  have hZball : ∀ u ∈ Z, u ∈ Metric.closedBall c r1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm]; exact ((hZmem u).mp hu).2
  have hfin : ∀ u ∈ Z, analyticOrderAt riemannZeta u ≠ ⊤ := by
    intro u hu
    have hc0 : analyticOrderAt riemannZeta c ≠ ⊤ := by
      rw [(analyticOrderAt_eq_zero).mpr (Or.inr hζc)]; simp
    exact hζa.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c (3 / 2)).isPreconnected hcU
      (hBU (Metric.closedBall_subset_closedBall hr1R.le (hZball u hu))) hc0
  obtain ⟨G, hGd, hGne, hGeq⟩ := factor_finset hUo hζd Z
    (fun u hu => hBU (Metric.closedBall_subset_closedBall hr1R.le (hZball u hu))) hfin
  set m : ℂ → ℕ := fun u => analyticOrderNatAt riemannZeta u with hm
  set N : ℕ := ∑ u ∈ Z, m u with hN
  set P : ℂ → ℂ := fun z => ∏ u ∈ Z, (z - u) ^ m u with hP
  have hζPG : ∀ z, riemannZeta z = P z * G z := hGeq
  -- Jensen
  have hJ : (N : ℝ) ≤ Real.log (M / ‖riemannZeta c‖) / lam :=
    jensen_count hr1pos hr1R hM1 (hζa.mono hBU) hζc
      (fun z hz => hzetaM z (Metric.sphere_subset_closedBall hz)) Z hZball
  set W : ℝ := Real.log (M / ‖riemannZeta c‖) with hW
  have hζcM : ‖riemannZeta c‖ ≤ M := hzetaM c (Metric.mem_closedBall_self hRpos.le)
  have hW0 : 0 ≤ W := Real.log_nonneg ((one_le_div hζcpos).mpr hζcM)
  have hWle : W ≤ a1 * Lg := by
    have h1 : M / ‖riemannZeta c‖ ≤ |t| * (K1 * K0) := by
      rw [div_le_iff₀ hζcpos, hM]
      have : 0 ≤ |t| * K1 := by positivity
      nlinarith
    have h2 : W ≤ Real.log (|t| * (K1 * K0)) :=
      Real.log_le_log (div_pos (by linarith) hζcpos) h1
    rw [Real.log_mul (by positivity) (by positivity)] at h2
    have h3 := le_abs_self (Real.log (K1 * K0))
    have h4 : |Real.log (K1 * K0)| ≤ |Real.log (K1 * K0)| * Lg :=
      le_mul_of_one_le_right (abs_nonneg _) hLg1
    calc W ≤ Lg + Real.log (K1 * K0) := h2
      _ ≤ Lg + |Real.log (K1 * K0)| * Lg := by linarith
      _ = a1 * Lg := by rw [ha1def]; ring
  -- product bounds
  have hPnorm : ∀ z, ‖P z‖ = ∏ u ∈ Z, ‖z - u‖ ^ m u := by
    intro z; simp [hP, norm_prod, norm_pow]
  have hPlow : ∀ z ∈ Metric.sphere c R, (R - r1) ^ N ≤ ‖P z‖ := by
    intro z hz
    rw [hPnorm, hN, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun u _ => by positivity) (fun u hu => ?_)
    gcongr
    have h1 := Metric.mem_sphere.mp hz
    have h2 := Metric.mem_closedBall.mp (hZball u hu)
    have h3 := dist_triangle z u c
    rw [dist_eq_norm z u] at h3
    linarith
  have hPup : ‖P c‖ ≤ r1 ^ N := by
    rw [hPnorm, hN, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun u _ => by positivity) (fun u hu => ?_)
    gcongr
    have h2 := Metric.mem_closedBall.mp (hZball u hu)
    rw [dist_eq_norm] at h2
    rw [norm_sub_rev]; exact h2
  have hRr1N : 0 < (R - r1) ^ N := pow_pos hRr1 N
  have hGsph : ∀ z ∈ Metric.sphere c R, ‖G z‖ ≤ M / (R - r1) ^ N := by
    intro z hz
    rw [le_div_iff₀ hRr1N]
    have h1 := hzetaM z (Metric.sphere_subset_closedBall hz)
    rw [hζPG z, norm_mul] at h1
    calc ‖G z‖ * (R - r1) ^ N ≤ ‖G z‖ * ‖P z‖ :=
          mul_le_mul_of_nonneg_left (hPlow z hz) (norm_nonneg _)
      _ = ‖P z‖ * ‖G z‖ := mul_comm _ _
      _ ≤ M := h1
  have hGball : ∀ z ∈ Metric.closedBall c R, ‖G z‖ ≤ M / (R - r1) ^ N := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (hGd.diffContOnCl_ball hBU) ?_ ?_
    · rw [frontier_ball c hRpos.ne']; exact hGsph
    · rw [closure_ball c hRpos.ne']; exact hz
  have hGc : ‖riemannZeta c‖ ≤ r1 ^ N * ‖G c‖ := by
    rw [hζPG c, norm_mul]
    exact mul_le_mul_of_nonneg_right hPup (norm_nonneg _)
  have hG0 : ∀ z ∈ Metric.closedBall c r1, G z ≠ 0 := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · exact hGne z hzZ
    · intro h0
      apply hzZ
      rw [hZmem]
      refine ⟨by rw [hζPG z, h0, mul_zero], ?_⟩
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz
  -- the constant A
  set A : ℝ := W + N * Real.log q + 1 with hA
  have hApos : 0 < A := by rw [hA]; positivity
  have hGA : ∀ z ∈ Metric.ball c r1, ‖G z‖ ≤ Real.exp A * ‖G c‖ := by
    intro z hz
    have hz' : z ∈ Metric.closedBall c R :=
      Metric.closedBall_subset_closedBall hr1R.le (Metric.ball_subset_closedBall hz)
    refine (hGball z hz').trans ?_
    have hexp : Real.exp A = (M / ‖riemannZeta c‖) * q ^ N * Real.exp 1 := by
      rw [hA, Real.exp_add, Real.exp_add, hW, Real.exp_log (div_pos (by linarith) hζcpos),
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hexp]
    have he1 : 1 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ); linarith
    exact alg_bound hζcpos hr1pos hRr1 hq (by linarith) he1 hGc
  -- the point s
  have hsre : s.re = x := stripPoint_re _ _
  have hsim : s.im = t := stripPoint_im _ _
  have hsc : s ∈ Metric.closedBall c r0 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : s - c = ((x - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hsre, hsim, hcre, hcim]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), hr0]
    linarith
  have hLD := logDeriv_bound hr0nn hr01 hApos (hGd.mono
      ((Metric.ball_subset_ball hr1R.le).trans (Metric.ball_subset_closedBall.trans hBU)))
    (fun z hz => hG0 z (Metric.ball_subset_closedBall hz)) hGA s hsc
  have hLD' : ‖logDeriv G s‖ ≤ K2 * A := by
    refine hLD.trans (le_of_eq ?_); rw [hK2def]; ring
  -- decomposition of the log derivative
  have hsU : s ∈ U := hBU (Metric.closedBall_subset_closedBall (by linarith) hsc)
  have hPs : P s ≠ 0 := fun h => hzs (by rw [hζPG s, h, zero_mul])
  have hGs : G s ≠ 0 := fun h => hzs (by rw [hζPG s, h, mul_zero])
  have hsZ : ∀ u ∈ Z, s ≠ u := by
    intro u hu h
    apply hzs; rw [h]; exact ((hZmem u).mp hu).1
  have hζfun : riemannZeta = fun z => P z * G z := funext hζPG
  have hdec : logDeriv riemannZeta s = ∑ u ∈ Z, (m u : ℂ) / (s - u) + logDeriv G s := by
    rw [hζfun, logDeriv_mul s hPs hGs (by simp only [hP]; fun_prop)
      (hGd.differentiableAt (hUo.mem_nhds hsU))]
    rw [logDeriv_prod_pow Z m hsZ]
  have hs1 : ‖1 / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have h2 := abs_im_le_norm (s - 1)
    rw [sub_im, hsim] at h2; simp at h2
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hfinal : logDeriv riemannZeta s + 1 / (s - 1) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ) = logDeriv G s + 1 / (s - 1) := by
    rw [hdec]; simp only [hm]; ring
  rw [hfinal]
  have hNle : (N : ℝ) * Real.log q ≤ a1 * Lg / lam * Real.log q := by
    gcongr
    exact hJ.trans (by gcongr)
  have hAle : A ≤ (a1 + a1 * Real.log q / lam + 1) * Lg := by
    have e : (a1 + a1 * Real.log q / lam + 1) * Lg = a1 * Lg + a1 * Lg / lam * Real.log q + Lg := by
      field_simp
    rw [e, hA]
    linarith
  calc ‖logDeriv G s + 1 / (s - 1)‖ ≤ ‖logDeriv G s‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
    _ ≤ K2 * A + 1 := add_le_add hLD' hs1
    _ ≤ K2 * ((a1 + a1 * Real.log q / lam + 1) * Lg) + Lg := by gcongr
    _ = (K2 * (a1 + a1 * Real.log q / lam + 1) + 1) * Lg := by ring

end X346Z

theorem OMA.solution : type_of% @OMA.S_mo_337774.main := X346Z.key
