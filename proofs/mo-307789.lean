import OMAStatements.S_mo_307789

open Filter Set Complex
open scoped Topology BigOperators

namespace OMA307789

noncomputable def base (p : Nat.Primes) (s : ℂ) : ℂ := (↑(p : ℕ) : ℂ) ^ (-s)
noncomputable def err (p : Nat.Primes) (s : ℂ) : ℂ := base p s ^ 2 / (4 * (1 - base p s))
noncomputable def G (s : ℂ) : ℂ := ∑' t : Finset Nat.Primes, ∏ p ∈ t, err p s
noncomputable def halfplane (r : ℝ) : Set ℂ := {s | r < s.re}
noncomputable def w (s : ℂ) : ℂ := (s - 1) / 2
noncomputable def a : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
noncomputable def slice (s : ℂ) : OMA.S_mo_307789.Point := (w s, w s, log a, log (-a))

lemma pge (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le

lemma norm_base (p : Nat.Primes) (s : ℂ) : ‖base p s‖ = (p : ℕ) ^ (-s.re) := by
  simpa only [base, Complex.neg_re] using Complex.norm_natCast_cpow_of_pos p.property.pos (-s)

lemma base_lt (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) : ‖base p s‖ < 1 := by
  rw [norm_base]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [pge p]) (neg_neg_of_pos hs)

lemma base_ne (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) : 1 - base p s ≠ 0 := by
  intro h
  have hh : base p s = 1 := (sub_eq_zero.mp h).symm
  simpa [hh] using base_lt p hs

lemma diff_base (p : Nat.Primes) : Differentiable ℂ (base p) := by
  have h : (↑(p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have he : base p = fun s => exp (log (↑(p : ℕ) : ℂ) * (-s)) :=
    funext fun s => Complex.cpow_def_of_ne_zero h (-s)
  rw [he]
  fun_prop

lemma open_halfplane (r : ℝ) : IsOpen (halfplane r) := isOpen_lt continuous_const Complex.continuous_re

lemma conv_halfplane (r : ℝ) : Convex ℝ (halfplane r) := by
  intro x hx y hy b c hb hc hbc
  change r < x.re at hx
  change r < y.re at hy
  change r < (b • x + c • y).re
  rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have hd : b * (x.re - r) + c * (y.re - r) > 0 := by
    rcases hb.eq_or_lt with he | he
    · have hc' : 0 < c := by linarith
      nlinarith [mul_pos hc' (sub_pos.mpr hy)]
    · nlinarith [mul_pos he (sub_pos.mpr hx), mul_nonneg hc (sub_nonneg.mpr hy.le)]
  nlinarith [congrArg (fun t : ℝ => t * r) hbc]

lemma w_re (s : ℂ) : (w s).re = (s.re - 1) / 2 := by
  rw [w, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]

lemma diff_slice : Differentiable ℂ slice := by
  unfold slice w
  fun_prop

lemma err_bound {r : ℝ} (hr : 0 < r) (p : Nat.Primes) {s : ℂ} (hs : s ∈ halfplane r) :
    ‖err p s‖ ≤ (4 * (1 - (2 : ℝ) ^ (-r)))⁻¹ * (p : ℕ) ^ (-2 * r) := by
  change r < s.re at hs
  have hp : (1 : ℝ) ≤ (p : ℕ) := by linarith [pge p]
  have hb : ‖base p s‖ ≤ (p : ℕ) ^ (-r) := by
    rw [norm_base]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have h2 : (p : ℕ) ^ (-r) ≤ (2 : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (pge p) (by linarith)
  have hd : 0 < 4 * (1 - (2 : ℝ) ^ (-r)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (show (1 : ℝ) < 2 by norm_num) (neg_neg_of_pos hr)
    linarith
  have hden : 4 * (1 - (2 : ℝ) ^ (-r)) ≤ 4 * ‖1 - base p s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (base p s)
    rw [norm_one] at this
    linarith
  have hnum : ‖base p s‖ ^ 2 ≤ (p : ℕ) ^ (-2 * r) := by
    have he : ((p : ℕ) : ℝ) ^ (-2 * r) = (((p : ℕ) : ℝ) ^ (-r)) ^ (2 : ℕ) := by
      rw [show -2 * r = -r * (2 : ℝ) by ring, Real.rpow_mul (by positivity), Real.rpow_two]
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  rw [err, norm_div, norm_pow, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  conv_rhs => rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hd hden).trans
    (div_le_div_of_nonneg_right hnum hd.le)

lemma diff_err (p : Nat.Primes) : DifferentiableOn ℂ (err p) (halfplane 0) := by
  intro s hs
  have hd : Differentiable ℂ (fun z => 4 * (1 - base p z)) := by
    have := diff_base p
    fun_prop
  exact (((diff_base p).differentiableAt.pow 2).div hd.differentiableAt
    (mul_ne_zero (by norm_num) (base_ne p hs))).differentiableWithinAt

lemma summable_base {s : ℂ} (hs : 1 < s.re) : Summable (fun p => ‖base p s‖) := by
  simpa only [norm_base] using Nat.Primes.summable_rpow.mpr (show -s.re < -1 by linarith)

lemma summable_err {s : ℂ} (hs : s ∈ halfplane (1 / 2)) : Summable (fun p => ‖err p s‖) := by
  have hs' : (1 / 2 : ℝ) < s.re := hs
  let r := ((1 / 2 : ℝ) + s.re) / 2
  have hr : (1 / 2 : ℝ) < r := by dsimp [r]; linarith
  have hsr : s ∈ halfplane r := by change r < s.re; dsimp [r]; linarith
  have hb := (Nat.Primes.summable_rpow.mpr (show -2 * r < -1 by linarith)).mul_left
    ((4 * (1 - (2 : ℝ) ^ (-r)))⁻¹)
  exact hb.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => err_bound (by linarith) p hsr)

lemma hasProd_G {s : ℂ} (hs : s ∈ halfplane (1 / 2)) : HasProd (fun p => 1 + err p s) (G s) := by
  have h := summable_finsetProd_of_summable_norm (summable_err hs)
  rw [G, ← tprod_one_add h]
  exact (multipliable_one_add_of_summable_prod h).hasProd

lemma analytic_G : AnalyticOnNhd ℂ G (halfplane (1 / 2)) := by
  intro s hs
  have hs' : (1 / 2 : ℝ) < s.re := hs
  let r := ((1 / 2 : ℝ) + s.re) / 2
  have hr : (1 / 2 : ℝ) < r := by dsimp [r]; linarith
  have hsr : s ∈ halfplane r := by change r < s.re; dsimp [r]; linarith
  let b (p : Nat.Primes) := (4 * (1 - (2 : ℝ) ^ (-r)))⁻¹ * ((p : ℕ) : ℝ) ^ (-2 * r)
  have hb : Summable b := (Nat.Primes.summable_rpow.mpr (show -2 * r < -1 by linarith)).mul_left _
  have hbn (p) : 0 ≤ b p := (norm_nonneg _).trans (err_bound (by linarith) p hsr)
  have hdiff : DifferentiableOn ℂ G (halfplane r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_finsetProd_of_summable_nonneg hbn hb) ?_ (open_halfplane r) ?_
    · intro t
      exact DifferentiableOn.fun_finsetProd fun p _ => (diff_err p).mono (fun z hz => lt_trans (by linarith) (show r < z.re from hz))
    · intro t z hz
      rw [norm_prod]
      exact Finset.prod_le_prod (fun p _ => norm_nonneg _) (fun p _ => err_bound (by linarith) p hz)
  exact (Complex.analyticOnNhd_iff_differentiableOn (open_halfplane r)).mpr hdiff s hsr

open OMA.S_mo_307789

lemma a_sq : a ^ 2 = (1 / 2 : ℂ) := by
  rw [a, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  norm_num

lemma a_ne : a ≠ 0 := by
  intro h
  have := a_sq
  rw [h] at this
  norm_num at this

lemma exp_a_mul : exp (log a + log (-a)) = -(1 / 2 : ℂ) := by
  rw [exp_add, exp_log a_ne, exp_log (neg_ne_zero.mpr a_ne), mul_neg, ← pow_two, a_sq]

lemma w_eq (s : ℂ) : 1 + w s + w s = s := by unfold w; ring

lemma U_eq (s : ℂ) : U (w s) (w s) (log a) (log (-a)) = ∏' p, (1 - base p s / 2) := by
  unfold U
  congr 1
  funext p
  change 1 - exp (log a) / ((↑(p : ℕ) : ℂ) ^ (1 + w s)) - exp (log (-a)) / ((↑(p : ℕ) : ℂ) ^ (1 + w s)) + exp (log a + log (-a)) / ((↑(p : ℕ) : ℂ) ^ (1 + w s + w s)) = _
  rw [exp_log a_ne, exp_log (neg_ne_zero.mpr a_ne), exp_a_mul, w_eq, base, cpow_neg]
  simp only [neg_div, sub_neg_eq_add, sub_add_cancel]
  ring

lemma V_sq {s : ℂ} (hw : 0 < (w s).re) :
    (V (w s) (w s) (log a) (log (-a)) hw hw) ^ 2 = (riemannZeta s)⁻¹ := by
  unfold V zetaPower
  rw [exp_log a_ne, exp_log (neg_ne_zero.mpr a_ne), exp_a_mul, ← exp_add, neg_neg, neg_mul, neg_add_cancel, exp_zero, one_mul]
  have he (x : ℂ) : exp (-(1 / 2 : ℂ) * x) ^ 2 = (exp x)⁻¹ := by
    rw [pow_two, ← exp_add, ← exp_neg]
    congr 1
    ring
  rw [he, (eulerZetaLog _ _).property, w_eq]

lemma ratio_sq {s : ℂ} (hs : 1 < s.re) (hw : 0 < (w s).re) :
    (U (w s) (w s) (log a) (log (-a)) / V (w s) (w s) (log a) (log (-a)) hw hw) ^ 2 = G s := by
  rw [div_pow, V_sq, div_inv_eq_mul, U_eq]
  have he : Summable (fun p => ‖-(base p s / 2)‖) := by
    simpa [norm_div, div_eq_mul_inv, show ‖(2 : ℂ)‖ = 2 by norm_num] using (summable_base hs).mul_right (2 : ℝ)⁻¹
  have hp : HasProd (fun p => 1 - base p s / 2) (∏' p, (1 - base p s / 2)) := by
    simpa only [← sub_eq_add_neg] using (multipliable_one_add_of_summable he).hasProd
  have hz : HasProd (fun p => (1 - base p s)⁻¹) (riemannZeta s) := riemannZeta_eulerProduct_hasProd hs
  rw [pow_two]
  refine ((hp.mul hp).mul hz).unique ?_
  convert hasProd_G (show s ∈ halfplane (1 / 2) from lt_trans (by norm_num) hs) using 1
  ext p
  unfold err
  have hn : 1 - base p s ≠ 0 := base_ne p (by linarith)
  field_simp [hn]
  ring

lemma real_base (p : Nat.Primes) (x : ℝ) : base p (x : ℂ) = ↑(((p : ℕ) : ℝ) ^ (-x)) := by
  have hh := Complex.ofReal_cpow (x := ((p : ℕ) : ℝ)) (by positivity) (-x)
  simpa only [base, Complex.ofReal_natCast, Complex.ofReal_neg] using hh.symm

lemma real_G_bound (t : Finset Nat.Primes) {x : ℝ} (hx : 1 / 2 < x) :
    ∑ p ∈ t, (((p : ℕ) : ℝ) ^ (-x)) ^ (2 : ℕ) ≤ 4 * (G (x : ℂ)).re := by
  classical
  let q (p : Nat.Primes) : ℝ := ((p : ℕ) : ℝ) ^ (-x)
  let d (p : Nat.Primes) : ℝ := q p ^ 2 / (4 * (1 - q p))
  have hq (p : Nat.Primes) : 0 ≤ q p := Real.rpow_nonneg (by positivity) _
  have hq' (p : Nat.Primes) : q p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [pge p]) (by linarith)
  have hd (p : Nat.Primes) : 0 ≤ d p := div_nonneg (sq_nonneg _) (by linarith [hq' p])
  have he (p : Nat.Primes) : err p (x : ℂ) = (d p : ℂ) := by
    simp only [err, real_base, d, q, ofReal_div, ofReal_pow, ofReal_mul, ofReal_sub, ofReal_one, ofReal_ofNat]
  have hep (u : Finset Nat.Primes) : (∏ p ∈ u, err p (x : ℂ)) = (↑(∏ p ∈ u, d p) : ℂ) := by
    simp only [he, ofReal_prod]
  have hsum := summable_err (s := (x : ℂ)) (by change 1 / 2 < (x : ℂ).re; simpa only [ofReal_re] using hx)
  have hd' : Summable d := by
    refine hsum.of_nonneg_of_le hd fun p => ?_
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd p)]
  have hs := summable_finsetProd_of_summable_nonneg hd hd'
  have hG : (G (x : ℂ)).re = ∑' u : Finset Nat.Primes, ∏ p ∈ u, d p := by
    simp only [G, hep]
    exact congrArg Complex.re ((Complex.hasSum_ofReal.mpr hs.hasSum).tsum_eq) |>.trans (ofReal_re _)
  have hi : Function.Injective (fun p : Nat.Primes => ({p} : Finset Nat.Primes)) := by
    intro p q h
    simpa using h
  have ht := hs.sum_le_tsum (t.image fun p => ({p} : Finset Nat.Primes)) (fun u _ => Finset.prod_nonneg fun p _ => hd p)
  rw [Finset.sum_image (fun p _ q _ he => hi he)] at ht
  simp only [Finset.prod_singleton] at ht
  calc
    _ ≤ ∑ p ∈ t, 4 * d p := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hh : 0 < 4 * (1 - q p) := by linarith [hq' p]
      dsimp only [d]
      rw [← mul_div_assoc, le_div_iff₀ hh]
      nlinarith [mul_nonneg (hq p) (sq_nonneg (q p))]
    _ ≤ _ := by rw [← Finset.mul_sum, hG]; linarith

lemma real_G_impossible (H : ℂ → ℂ) (hc : ContinuousAt H (1 / 2 : ℂ))
    (he : EqOn H G (halfplane (1 / 2))) : False := by
  let x₀ : ℝ := 1 / 2
  have hx₀ : (x₀ : ℂ) = 1 / 2 := by norm_num [x₀]
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := 4 * (H (x₀ : ℂ)).re) (fun p => by positivity) ?_
  intro t
  let f (x : ℝ) := ∑ p ∈ t, (((p : ℕ) : ℝ) ^ (-x)) ^ (2 : ℕ)
  have hf : Continuous f := by
    unfold f
    refine continuous_finsetSum _ fun p _ => ?_
    exact (continuous_const.rpow continuous_neg (fun _ => Or.inl (show ((p : ℕ) : ℝ) ≠ 0 by linarith [pge p]))).pow 2
  rw [← hx₀] at hc
  have hg : ContinuousAt (fun x : ℝ => 4 * (H (x : ℂ)).re) x₀ := by
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (hc.comp Complex.continuous_ofReal.continuousAt))
  have hb : f x₀ ≤ 4 * (H (x₀ : ℂ)).re := by
    refine le_of_tendsto_of_tendsto (hf.continuousAt.continuousWithinAt : Tendsto f (𝓝[Set.Ioi x₀] x₀) (𝓝 (f x₀))) hg.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 / 2 < x := hx
    have hmem : (x : ℂ) ∈ halfplane (1 / 2) := by change 1 / 2 < (x : ℂ).re; simpa only [ofReal_re] using hx'
    change f x ≤ 4 * (H (x : ℂ)).re
    rw [he hmem]
    exact real_G_bound t hx'
  have hval : f x₀ = ∑ p ∈ t, 1 / ((p : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), show -x₀ * (2 : ℝ) = -1 by norm_num [x₀], Real.rpow_neg_one, one_div]
  rw [hval] at hb
  exact hb

end OMA307789

open OMA307789

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307789.main) := by
  rintro ⟨F, hF, he⟩
  let H (s : ℂ) := F (slice s) ^ (2 : ℕ)
  have ha : AnalyticOnNhd ℂ H (halfplane 0) := by
    intro s hs
    have hh : -(1 / 2 : ℝ) < (w s).re := by
      have hs' : 0 < s.re := hs
      rw [w_re]
      linarith
    have h := hF (slice s) (show -(1 / 2 : ℝ) < (slice s).1.re ∧ -(1 / 2 : ℝ) < (slice s).2.1.re from ⟨hh, hh⟩)
    exact (h.comp (diff_slice.analyticAt s)).pow 2
  have hEq : EqOn H G (halfplane (1 / 2)) := by
    have hm : AnalyticOnNhd ℂ H (halfplane (1 / 2)) := ha.mono (fun z hz => lt_trans (by norm_num) (show (1 / 2 : ℝ) < z.re from hz))
    apply hm.eqOn_of_preconnected_of_eventuallyEq analytic_G (conv_halfplane _).isPreconnected (z₀ := (2 : ℂ))
    · norm_num [halfplane]
    · have hh : (2 : ℂ) ∈ halfplane 1 := by norm_num [halfplane]
      filter_upwards [(open_halfplane 1).mem_nhds hh] with s hs
      have hs' : 1 < s.re := hs
      have hw : 0 < (w s).re := by rw [w_re]; linarith
      change F (w s, w s, log a, log (-a)) ^ 2 = G s
      rw [he _ _ _ _ hw hw]
      exact ratio_sq hs' hw
  exact real_G_impossible H (ha _ (by norm_num [halfplane])).continuousAt hEq
