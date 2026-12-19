import OMAReductions.R_oeis_a258900_R1
import Mathlib

/-!
Hanna's generalized tangent is the inverse germ of the primitive of `1 / (1 + x^4)`
(OEIS A258901).
Its nonnegative Taylor coefficients also give majorants for Taylor expansions
about complex points. The majorant is strict away from the four axial
directions, giving continuation at the regular points of the convergence circle.
See also Ding, *Analytic Continuation of Generalized Trigonometric Functions*,
arXiv:2106.15109, Theorem 2 with `n = 4` and `k = 1`.
-/

namespace HannaCosine

open Filter Set Topology Metric
open scoped BigOperators

noncomputable section

/-! ## The real inverse germ -/

private def R : ℝ := Real.pi / (2 * Real.sqrt 2)
private theorem R_pos : 0 < R := by unfold R; positivity

private def F (x : ℝ) : ℝ :=
  (Real.arctan (Real.sqrt 2 * x + 1) + Real.arctan (Real.sqrt 2 * x - 1)) /
      (2 * Real.sqrt 2) +
  Real.log ((x ^ 2 + Real.sqrt 2 * x + 1) / (x ^ 2 - Real.sqrt 2 * x + 1)) /
      (4 * Real.sqrt 2)

private theorem quadratics_pos (x : ℝ) :
    0 < x ^ 2 + Real.sqrt 2 * x + 1 ∧ 0 < x ^ 2 - Real.sqrt 2 * x + 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · nlinarith [sq_nonneg (Real.sqrt 2 * x + 1), congrArg (· * x ^ 2) hs]
  · nlinarith [sq_nonneg (Real.sqrt 2 * x - 1), congrArg (· * x ^ 2) hs]

private theorem F_deriv (x : ℝ) : HasDerivAt F (1 / (1 + x ^ 4)) x := by
  have hl := (hasDerivAt_id x).const_mul (Real.sqrt 2)
  have hp := (hasDerivAt_id x).pow 2
  obtain ⟨hq, hq'⟩ := quadratics_pos x
  have ha := (Real.hasDerivAt_arctan _).comp x (hl.add_const 1)
  have hb := (Real.hasDerivAt_arctan _).comp x (hl.sub_const 1)
  have hc := (((hp.add hl).add_const 1).div ((hp.sub hl).add_const 1) hq'.ne').log
    (div_ne_zero hq.ne' hq'.ne')
  convert (ha.add hb).div_const (2 * Real.sqrt 2) |>.add (hc.div_const (4 * Real.sqrt 2))
    using 1 <;> try rfl
  norm_num [id, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have e₁ : 1 + (Real.sqrt 2 * x + 1) ^ 2 =
      2 * (x ^ 2 + Real.sqrt 2 * x + 1) := by
    nlinarith [congrArg (· * x ^ 2) hs]
  have e₂ : 1 + (Real.sqrt 2 * x - 1) ^ 2 =
      2 * (x ^ 2 - Real.sqrt 2 * x + 1) := by
    nlinarith [congrArg (· * x ^ 2) hs]
  rw [e₁, e₂]
  have hfac : (x ^ 2 + Real.sqrt 2 * x + 1) * (x ^ 2 - Real.sqrt 2 * x + 1) =
      1 + x ^ 4 := by nlinarith [congrArg (· * x ^ 2) hs]
  generalize hp' : x ^ 2 + Real.sqrt 2 * x + 1 = P at hq hfac ⊢
  generalize hq'' : x ^ 2 - Real.sqrt 2 * x + 1 = Q at hq' hfac ⊢
  rw [← hfac]
  have hsum : P + Q = 2 * (x ^ 2 + 1) := by rw [← hp', ← hq'']; ring
  have hdiff : Q - P = -2 * Real.sqrt 2 * x := by rw [← hp', ← hq'']; ring
  field_simp [hq.ne', hq'.ne', hpos.ne']
  ring_nf
  nlinarith [congrArg (fun y : ℝ => y * Real.sqrt 2) hsum,
    congrArg (fun y : ℝ => y * x) hdiff]

private theorem F_zero : F 0 = 0 := by
  simp [F, Real.arctan_neg (1 : ℝ)]

private theorem F_mono : StrictMono F :=
  strictMono_of_deriv_pos fun x => by rw [(F_deriv x).deriv]; positivity

private theorem F_odd (x : ℝ) : F (-x) = -F x := by
  unfold F
  rw [show Real.sqrt 2 * -x + 1 = -(Real.sqrt 2 * x - 1) by ring,
    show Real.sqrt 2 * -x - 1 = -(Real.sqrt 2 * x + 1) by ring,
    Real.arctan_neg, Real.arctan_neg,
    show (-x)^2 + Real.sqrt 2 * -x + 1 = x^2 - Real.sqrt 2 * x + 1 by ring,
    show (-x)^2 - Real.sqrt 2 * -x + 1 = x^2 + Real.sqrt 2 * x + 1 by ring,
    show (x^2 - Real.sqrt 2 * x + 1) / (x^2 + Real.sqrt 2 * x + 1) =
      ((x^2 + Real.sqrt 2 * x + 1) / (x^2 - Real.sqrt 2 * x + 1))⁻¹ by rw [inv_div],
    Real.log_inv]
  ring

private theorem F_limit : Tendsto F atTop (𝓝 R) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hl : Tendsto (fun x : ℝ => Real.sqrt 2 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hs).mpr tendsto_id
  have h₁ := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) hl)
  have h₂ := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
    (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hl)
  have ht := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hp := ((ht.const_mul (Real.sqrt 2)).const_add 1).add (ht.pow 2)
  have hm := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul (Real.sqrt 2))).add (ht.pow 2)
  have hquot : Tendsto
      (fun x : ℝ => (x ^ 2 + Real.sqrt 2 * x + 1) / (x ^ 2 - Real.sqrt 2 * x + 1))
      atTop (𝓝 1) := by
    have h := hp.div hm (by norm_num)
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    have hn := (quadratics_pos x).2.ne'
    have hden : 1 - Real.sqrt 2 * x⁻¹ + x⁻¹ ^ 2 ≠ 0 := by
      intro hzero
      apply hn
      calc
        x ^ 2 - Real.sqrt 2 * x + 1 = (1 - Real.sqrt 2 * x⁻¹ + x⁻¹ ^ 2) * x ^ 2 := by
          field_simp
        _ = 0 := by rw [hzero, zero_mul]
    field_simp
  have hg := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hquot
  have h := ((h₁.add h₂).div_const (2 * Real.sqrt 2)).add (hg.div_const (4 * Real.sqrt 2))
  convert h using 1
  · funext x
    simp [F, sub_eq_add_neg]
  · simp [R]

private def U : Set ℝ := Ioo (-R) R
private def tr : ℝ → ℝ := Function.invFun F

private theorem F_tr {x : ℝ} (hx : x ∈ U) : F (tr x) = x := by
  apply Function.invFun_eq
  have ht : ∀ᶠ y : ℝ in atTop, max x (-x) < F y :=
    F_limit.eventually (lt_mem_nhds (max_lt hx.2 (show -x < R by linarith [hx.1])))
  obtain ⟨y, hy, hy'⟩ := (ht.and (eventually_ge_atTop (0 : ℝ))).exists
  have hm : x ∈ Icc (F (-y)) (F y) := by
    rw [F_odd]
    exact ⟨by linarith [lt_of_le_of_lt (le_max_right x (-x)) hy],
      (lt_of_le_of_lt (le_max_left x (-x)) hy).le⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (by linarith : -y ≤ y)
    (fun z _ => (F_deriv z).continuousAt.continuousWithinAt) hm
  exact ⟨z, hz⟩

private theorem tr_zero : tr 0 = 0 :=
  F_mono.injective ((F_tr ⟨neg_lt_zero.mpr R_pos, R_pos⟩).trans F_zero.symm)

private theorem tr_nonneg {x : ℝ} (hx : x ∈ U) (h : 0 ≤ x) : 0 ≤ tr x := by
  rw [← F_mono.le_iff_le, F_zero, F_tr hx]
  exact h

private theorem tr_deriv {x : ℝ} (hx : x ∈ U) : HasDerivAt tr (1 + tr x ^ 4) x := by
  have hU : U ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hcont : ContinuousAt tr x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hl := F_mono (sub_lt_self (tr x) hε)
    have hr := F_mono (lt_add_of_pos_right (tr x) hε)
    rw [F_tr hx] at hl hr
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hU (Ioo_mem_nhds hl hr))
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨hyU, hy'⟩ := hsub (show y ∈ ball x δ from hy)
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h := F_mono.lt_iff_lt.mp (by simpa only [F_tr hyU] using hy'.1 : F (tr x - ε) < F (tr y))
      linarith
    · have h := F_mono.lt_iff_lt.mp (by simpa only [F_tr hyU] using hy'.2 : F (tr y) < F (tr x + ε))
      linarith
  simpa using HasDerivAt.of_local_left_inverse hcont (F_deriv (tr x))
    (by positivity : 1 / (1 + tr x ^ 4) ≠ 0)
    (Filter.Eventually.mono hU fun _ hy => F_tr hy)

/-! ## Differentiation and Taylor majorants -/

/-- Repeated differentiation of (t'=1+t^4) gives polynomials with natural coefficients. -/
private def tanPoly : ℕ → Polynomial ℕ
  | 0 => Polynomial.X
  | n + 1 => (tanPoly n).derivative * (1 + Polynomial.X ^ 4)

private def cosPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => (cosPoly n).derivative * (1 + Polynomial.X ^ 4) -
      Polynomial.X ^ 3 * cosPoly n

private theorem tan_iter {K : Type*} [NontriviallyNormedField K]
    {t : K → K} {s : Set K} (hs : IsOpen s)
    (ht : ∀ x ∈ s, HasDerivAt t (1 + t x ^ 4) x) (n : ℕ) :
    EqOn (iteratedDeriv n t) (fun x => Polynomial.aeval (t x) (tanPoly n)) s := by
  induction n with
  | zero => intro x hx; simp [tanPoly]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hs.mem_nhds hx)).deriv_eq]
    simpa [tanPoly, Function.comp_def] using ((tanPoly n).hasDerivAt_aeval (t x) |>.comp x (ht x hx)).deriv

private theorem cos_iter {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {t c : K → K} {s : Set K} (hs : IsOpen s)
    (ht : ∀ x ∈ s, HasDerivAt t (1 + t x ^ 4) x)
    (hc : ∀ x ∈ s, HasDerivAt c (-(t x ^ 3) * c x) x) (n : ℕ) :
    EqOn (iteratedDeriv n c) (fun x => Polynomial.aeval (t x) (cosPoly n) * c x) s := by
  induction n with
  | zero => intro x hx; simp [cosPoly]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hs.mem_nhds hx)).deriv_eq]
    have hd := (((cosPoly n).hasDerivAt_aeval (t x) |>.comp x (ht x hx)).mul (hc x hx)).deriv
    change deriv (fun z => Polynomial.aeval (t z) (cosPoly n) * c z) x = _ at hd
    rw [hd]
    simp only [cosPoly, map_mul, map_sub, map_pow, map_add, map_one, Polynomial.aeval_X,
      Function.comp_apply]
    ring

private theorem formal_tan {K : Type*} [Field K] [CharZero K] {T : PowerSeries K}
    (ht : PowerSeries.derivative K T = 1 + T ^ 4) (n : ℕ) :
    (PowerSeries.derivative K)^[n] T = Polynomial.aeval T (tanPoly n) := by
  induction n with
  | zero => simp [tanPoly]
  | succ n ih =>
    have H := ((PowerSeries.derivative K).restrictScalars ℕ).map_aeval (tanPoly n) T
    simp only [Derivation.restrictScalars_apply, smul_eq_mul] at H
    rw [Function.iterate_succ_apply', ih, H, ht]
    simp [tanPoly]

private theorem formal_cos {K : Type*} [Field K] [CharZero K] {T C : PowerSeries K}
    (ht : PowerSeries.derivative K T = 1 + T ^ 4)
    (hc : PowerSeries.derivative K C = -(T ^ 3) * C) (n : ℕ) :
    (PowerSeries.derivative K)^[n] C = Polynomial.aeval T (cosPoly n) * C := by
  induction n with
  | zero => simp [cosPoly]
  | succ n ih =>
    have H := ((PowerSeries.derivative K).restrictScalars ℤ).map_aeval (cosPoly n) T
    simp only [Derivation.restrictScalars_apply, smul_eq_mul] at H
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, H, ht, hc]
    simp only [cosPoly, smul_eq_mul, map_sub, map_mul, map_add, map_pow, map_one,
      Polynomial.aeval_X]
    ring

private theorem tcoeff {T : PowerSeries ℝ}
    (h0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n T = Polynomial.aeval (0 : ℝ) (tanPoly n) := by
  rw [← PowerSeries.constantCoeff_iterate_derivative, formal_tan ht]
  simp only [Polynomial.aeval_def, Polynomial.hom_eval₂, h0]
  congr 1

private theorem ccoeff {K : Type*} [Field K] [CharZero K] {T C : PowerSeries K}
    (ht0 : PowerSeries.constantCoeff T = 0)
    (hc0 : PowerSeries.constantCoeff C = 1)
    (ht : PowerSeries.derivative K T = 1 + T ^ 4)
    (hc : PowerSeries.derivative K C = -(T ^ 3) * C) (n : ℕ) :
    (n.factorial : K) * PowerSeries.coeff n C = Polynomial.aeval (0 : K) (cosPoly n) := by
  rw [← PowerSeries.constantCoeff_iterate_derivative, formal_cos ht hc]
  simp only [map_mul, hc0, mul_one, Polynomial.aeval_def, Polynomial.hom_eval₂, ht0]
  congr 1

private theorem real_aeval_nonneg (p : Polynomial ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Polynomial.aeval x p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  positivity

private theorem norm_aeval_le (p : Polynomial ℕ) {w : ℂ} {x : ℝ} (h : ‖w‖ ≤ x) :
    ‖Polynomial.aeval w p‖ ≤ Polynomial.aeval x p := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖((p.coeff i : ℕ) : ℂ) * w ^ i‖ ≤ (p.coeff i : ℝ) * x ^ i
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr

private theorem tr_smooth (n : ℕ) : ContDiffOn ℝ n tr U := by
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr fun x hx => (tr_deriv hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_deriv_of_isOpen (s := U) isOpen_Ioo).2
    refine ⟨fun x hx => (tr_deriv hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_const.add (ih.pow 4)).congr (fun x hx => (tr_deriv hx).deriv)

private theorem taylor_majorant {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < R)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, Polynomial.aeval (tr a) (tanPoly i) / (i.factorial : ℝ) *
      (b - a) ^ i ≤ tr b := by
  cases n with
  | zero =>
    simpa using tr_nonneg ⟨by linarith [R_pos], hb⟩ (ha.trans hab.le)
  | succ n =>
    have hsub : uIcc a b ⊆ U := by
      rw [uIcc_of_le hab.le]
      intro x hx
      exact ⟨by linarith [hx.1, R_pos], hx.2.trans_lt hb⟩
    obtain ⟨y, hy, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hab.ne
      ((tr_smooth (n + 1)).mono hsub)
    have hUy : y ∈ U := hsub (uIoo_subset_uIcc_self hy)
    have hya : a < y := ((uIoo_of_lt hab ▸ hy) : y ∈ Ioo a b).1
    have hN : 0 ≤ iteratedDeriv (n + 1) tr y := by
      rw [tan_iter isOpen_Ioo (fun _ hx => tr_deriv hx) _ hUy]
      exact real_aeval_nonneg _ (tr_nonneg hUy (ha.trans hya.le))
    have hle : taylorWithinEval tr n (uIcc a b) a b ≤ tr b := by
      have hh : 0 ≤ iteratedDeriv (n + 1) tr y * (b - a) ^ (n + 1) / (↑(n + 1).factorial) :=
        div_nonneg (mul_nonneg hN (pow_nonneg (sub_nonneg.mpr hab.le) _)) (by positivity)
      linarith
    have hUa := hsub (left_mem_uIcc (a := a) (b := b))
    rw [taylor_within_apply] at hle
    convert hle using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab.ne)
      ((tr_smooth i).contDiffAt (isOpen_Ioo.mem_nhds hUa)) left_mem_uIcc,
      tan_iter isOpen_Ioo (fun _ hx => tr_deriv hx) _ hUa, smul_eq_mul]
    ring

private theorem summable_majorant {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < R) :
    Summable fun i : ℕ => Polynomial.aeval (tr a) (tanPoly i) / (i.factorial : ℝ) *
      (b - a) ^ i := by
  refine summable_of_sum_range_le (fun i => ?_) (taylor_majorant ha hab hb)
  exact mul_nonneg (div_nonneg (real_aeval_nonneg _ (tr_nonneg
    ⟨by linarith [R_pos], hab.trans hb⟩ ha)) (by positivity))
    (pow_nonneg (sub_nonneg.mpr hab.le) _)

private abbrev ps (a : ℕ → ℂ) := FormalMultilinearSeries.ofScalars ℂ a

private theorem series_deriv {f : ℂ → ℂ} {a : ℕ → ℂ} {w : ℂ} {r : ENNReal}
    (h : HasFPowerSeriesOnBall f (ps a) w r) :
    HasFPowerSeriesOnBall (deriv f) (ps fun n => (n + 1 : ℂ) * a (n + 1)) w r := by
  let L : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  have he : L.compFormalMultilinearSeries (ps a).derivSeries =
      ps (fun n => (n + 1 : ℂ) * a (n + 1)) := by
    ext n
    change (ps a).derivSeries.coeff n 1 = _
    rw [FormalMultilinearSeries.derivSeries_coeff_one]
    simp [nsmul_eq_mul]
  have hL : (L ∘ fderiv ℂ f) = deriv f := by ext x; rfl
  simpa only [he, hL] using L.comp_hasFPowerSeriesOnBall h.fderiv

private theorem scalar_sum {f : ℂ → ℂ} {a : ℕ → ℂ} {w : ℂ} {r : ℝ}
    (h : HasFPowerSeriesOnBall f (ps a) 0 (ENNReal.ofReal r)) (hw : ‖w‖ < r) :
    HasSum (fun n => a n * w ^ n) (f w) := by
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    h.hasSum (y := w) (by rwa [Metric.eball_ofReal, mem_ball_zero_iff])

private theorem series_of_sum {f : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n => a n * w ^ n) (f w)) :
    HasFPowerSeriesOnBall f (ps a) 0 (ENNReal.ofReal r) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun x hx => ?_, by positivity, ?_⟩
  · have hx' : (x : ℝ) < r := by
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp (by simpa only [ENNReal.ofReal_coe_nnreal] using hx)
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      (h (x : ℂ) (by simpa using hx')).summable.norm
  · intro w hw
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hw
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h w hw

private abbrev coeffC (P : PowerSeries ℝ) (n : ℕ) : ℂ := (PowerSeries.coeff n P : ℝ)

/-! ## Convergence and continuation of the tangent -/

private theorem tcoeff_nonneg {T : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4) (n : ℕ) :
    0 ≤ PowerSeries.coeff n T := by
  have hn := tcoeff h0 ht n
  exact nonneg_of_mul_nonneg_right (hn ▸ real_aeval_nonneg _ (le_refl 0)) (by positivity)

private def disk : Set ℂ := ball 0 R

private theorem tan_radius {T : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4) :
    ENNReal.ofReal R ≤ (ps (coeffC T)).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hr' : (r : ℝ) < R := (ENNReal.ofReal_lt_ofReal_iff R_pos).mp
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hr)
  apply FormalMultilinearSeries.le_radius_of_summable
  by_cases h : r = 0
  · subst r
    simpa using (summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp [zero_pow (show n ≠ 0 by simpa using hn)] :
        Summable fun n : ℕ => ‖ps (coeffC T) n‖ * (0 : ℝ) ^ n)
  · have hpos : (0 : ℝ) < r := by exact_mod_cast (pos_iff_ne_zero.mpr h)
    have hsum := summable_majorant (a := 0) (b := r) le_rfl hpos hr'
    simp only [tr_zero, ← tcoeff h0 ht, sub_zero] at hsum
    refine hsum.congr fun n => ?_
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [abs_of_nonneg (tcoeff_nonneg h0 ht n),
      mul_comm (n.factorial : ℝ), hf]

private theorem tan_series {T : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4) :
    HasFPowerSeriesOnBall (ps (coeffC T)).sum (ps (coeffC T)) 0 (ENNReal.ofReal R) := by
  have hR : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr R_pos
  have hr := tan_radius h0 ht
  exact ((ps (coeffC T)).hasFPowerSeriesOnBall (hR.trans_le hr)).mono hR hr

private theorem sum_mul_coeff {S T : PowerSeries ℝ} {w a b : ℂ}
    (hS : HasSum (fun n => coeffC S n * w ^ n) a)
    (hT : HasSum (fun n => coeffC T n * w ^ n) b) :
    HasSum (fun n => coeffC (S * T) n * w ^ n) (a * b) := by
  have hc : ∀ n : ℕ, coeffC (S * T) n * w ^ n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (coeffC S ij.1 * w ^ ij.1) * (coeffC T ij.2 * w ^ ij.2) := by
    intro n
    simp only [coeffC, PowerSeries.coeff_mul, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add, Complex.ofReal_mul]
    ring
  simp_rw [hc]
  have hs := hS.summable.norm
  have ht := hT.summable.norm
  have hh := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs ht).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs ht,
    hS.tsum_eq, hT.tsum_eq] at hh
  exact hh

private theorem tan_equation {T : PowerSeries ℝ} {t : ℂ → ℂ}
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hts : HasFPowerSeriesOnBall t (ps (coeffC T)) 0 (ENNReal.ofReal R)) :
    ∀ w ∈ disk, HasDerivAt t (1 + t w ^ 4) w := by
  intro w hw
  have hw : ‖w‖ < R := mem_ball_zero_iff.mp hw
  have hs := scalar_sum hts hw
  have hd := scalar_sum (series_deriv hts) hw
  have hfour := sum_mul_coeff (sum_mul_coeff (sum_mul_coeff hs hs) hs) hs
  have hone : HasSum (fun n => coeffC 1 n * w ^ n) 1 := by
    convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
    ext n
    cases n <;> simp [PowerSeries.coeff_one]
  have hs' : HasSum (fun n => coeffC (1 + T ^ 4) n * w ^ n) (1 + t w ^ 4) := by
    simpa [coeffC, pow_succ, add_mul] using hone.add hfour
  have hd' : HasSum (fun n => coeffC (PowerSeries.derivative ℝ T) n * w ^ n) (deriv t w) := by
    simpa [coeffC, PowerSeries.coeff_derivative, Complex.ofReal_add, mul_comm] using hd
  rw [ht] at hd'
  have he := hd'.unique hs'
  rw [← he]
  exact ((hts.analyticOnNhd w (by rwa [Metric.eball_ofReal, mem_ball_zero_iff])).differentiableAt).hasDerivAt

private theorem tan_zero {T : PowerSeries ℝ} {t : ℂ → ℂ}
    (h0 : PowerSeries.constantCoeff T = 0)
    (hts : HasFPowerSeriesOnBall t (ps (coeffC T)) 0 (ENNReal.ofReal R)) : t 0 = 0 := by
  have hs := scalar_sum hts (show ‖(0 : ℂ)‖ < R by simpa using R_pos)
  rw [← hs.tsum_eq]
  have hz : (fun n : ℕ => coeffC T n * (0 : ℂ) ^ n) = 0 := by
    ext n
    cases n <;> simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  rw [hz]
  exact tsum_zero

private theorem tcoeff_one {T : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4) : coeffC T 1 = 1 := by
  have h := tcoeff h0 ht 1
  norm_num [tanPoly] at h
  simp only [coeffC, h, Complex.ofReal_one]

private theorem tcoeff_five {T : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4) : coeffC T 5 = 1 / 5 := by
  have h := tcoeff h0 ht 5
  norm_num [tanPoly, Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.derivative_pow, Polynomial.C_eq_natCast] at h
  have hk : Polynomial.aeval (0 : ℝ) (24 : Polynomial ℕ) = 24 :=
    Polynomial.aeval_natCast (0 : ℝ) 24
  rw [hk] at h
  have he : PowerSeries.coeff 5 T = 1 / 5 := by linarith
  simp [coeffC, he]

private theorem tsum_norm_lt {v : ℕ → ℂ} (hv : Summable v) {j k : ℕ} (hjk : j ≠ k)
    (h : ‖v j + v k‖ < ‖v j‖ + ‖v k‖) :
    ‖∑' n, v n‖ < ∑' n, ‖v n‖ := by
  let s : Finset ℕ := {j, k}
  rw [← hv.sum_add_tsum_subtype_compl s, ← hv.norm.sum_add_tsum_subtype_compl s]
  have hsum : ∑ i ∈ s, v i = v j + v k := by simp [s, hjk]
  have hsum' : ∑ i ∈ s, ‖v i‖ = ‖v j‖ + ‖v k‖ := by simp [s, hjk]
  rw [hsum, hsum']
  apply (norm_add_le _ _).trans_lt
  exact add_lt_add_of_lt_of_le h (norm_tsum_le_tsum_norm
    (hv.norm.subtype (fun x => x ∉ s)))

private theorem nonaxial_triangle {w : ℂ} (hw : w ^ 4 ≠ (‖w‖ : ℂ) ^ 4) :
    ‖w + (1 / 5 : ℂ) * w ^ 5‖ < ‖w‖ + ‖(1 / 5 : ℂ) * w ^ 5‖ := by
  apply lt_of_le_of_ne (norm_add_le _ _)
  intro h
  have hw0 : w ≠ 0 := by intro e; simp [e] at hw
  have h' := (norm_add_eq_iff_real.mp h)
  apply hw
  have hE : ((‖w‖ : ℝ) : ℂ) * (w * (w ^ 4 / 5)) =
      (((‖w‖ : ℝ) : ℂ) ^ 5 / 5) * w := by
    have H : ‖(1 / 5 : ℂ) * w ^ 5‖ = ‖w‖ ^ 5 / 5 := by
      rw [norm_mul, norm_div, norm_pow]
      norm_num
      ring
    simp only [H, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat] at h'
    linear_combination -h'
  have hn : (‖w‖ : ℂ) ≠ 0 := by simp [hw0]
  have hcancel := mul_right_cancel₀ hw0 (show
      (‖w‖ : ℂ) * (w ^ 4 / 5) * w = ((‖w‖ : ℂ) ^ 5 / 5) * w by
        linear_combination hE)
  apply mul_left_cancel₀ hn
  linear_combination (5 : ℂ) * hcancel

private theorem tan_strict {T : PowerSeries ℝ} {t : ℂ → ℂ}
    (h0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hts : HasFPowerSeriesOnBall t (ps (coeffC T)) 0 (ENNReal.ofReal R))
    {w : ℂ} (hw : ‖w‖ < R) (hw' : w^4 ≠ (‖w‖ : ℂ)^4) :
    ‖t w‖ < tr ‖w‖ := by
  have hw0 : w ≠ 0 := by intro e; simp [e] at hw'
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hs := scalar_sum hts hw
  rw [← hs.tsum_eq]
  refine (tsum_norm_lt hs.summable (by decide : (1 : ℕ) ≠ 5) ?_).trans_le ?_
  · simpa [tcoeff_one h0 ht, tcoeff_five h0 ht] using nonaxial_triangle hw'
  · apply hs.summable.norm.tsum_le_of_sum_range_le
    intro n
    have H := taylor_majorant (a := 0) le_rfl hpos hw n
    simp only [tr_zero, ← tcoeff h0 ht, sub_zero] at H
    convert H using 1 <;> try rfl
    apply Finset.sum_congr rfl
    intro i hi
    have hf : (i.factorial : ℝ) ≠ 0 := by positivity
    simp [norm_pow, abs_of_nonneg (tcoeff_nonneg h0 ht i),
      mul_comm (i.factorial : ℝ), hf]

private theorem tan_patch {t : ℂ → ℂ} (ht : ∀ w ∈ disk, HasDerivAt t (1 + t w ^ 4) w)
    (hta : AnalyticOnNhd ℂ t disk) {w : ℂ}
    (hw : ‖w‖ = R)
    (hstrict : ‖t (w / 2)‖ < tr (R / 2)) :
    ∃ r : ℝ, ‖w - w / 2‖ < r ∧ ∃ t' : ℂ → ℂ,
      AnalyticOnNhd ℂ t' (ball (w / 2) r) ∧ EqOn t' t (disk ∩ ball (w / 2) r) := by
  let m := w / 2
  have hm : ‖m‖ = R / 2 := by simp [m, hw]
  have hwu : R / 2 ∈ U := ⟨by linarith [R_pos], by linarith [R_pos]⟩
  have hcont := (tr_deriv hwu).continuousAt
  have hev : ∀ᶠ a : ℝ in 𝓝[<] (R / 2), 0 < a ∧ ‖t m‖ < tr a := by
    have hp : ∀ᶠ a : ℝ in 𝓝[<] (R / 2), 0 < a :=
      nhdsWithin_le_nhds (lt_mem_nhds (half_pos R_pos))
    exact hp.and (hcont.continuousWithinAt (lt_mem_nhds hstrict))
  obtain ⟨a, ⟨ha, hat⟩, har⟩ := (hev.and self_mem_nhdsWithin).exists
  have har' : a < R / 2 := har
  let b := (a + R / 2 + R) / 2
  have hab : a < b := by dsimp [b]; linarith [R_pos]
  have hb : b < R := by dsimp [b]; linarith
  have hbr : R / 2 < b - a := by dsimp [b]; linarith
  refine ⟨b - a, ?_, ?_⟩
  · rw [show w - w / 2 = m by dsimp [m]; ring, hm]
    exact hbr
  have hmd : m ∈ disk := mem_ball_zero_iff.mpr (by rw [hm]; linarith [R_pos])
  let p := ps (fun n => iteratedDeriv n t m / (n.factorial : ℂ))
  have hr : ENNReal.ofReal (b - a) ≤ p.radius := by
    let r : NNReal := ⟨b - a, sub_nonneg.mpr hab.le⟩
    have hr' : ENNReal.ofReal (b - a) = (r : ENNReal) := by
      change ENNReal.ofReal (r : ℝ) = _
      exact ENNReal.ofReal_coe_nnreal
    rw [hr']
    apply FormalMultilinearSeries.le_radius_of_summable
    refine (summable_majorant ha.le hab hb).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    change ‖p n‖ * (b - a)^n ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast,
      tan_iter isOpen_ball ht n hmd]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (norm_aeval_le _ hat.le) (by positivity)) (by positivity)
  have hp0 : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  let t' : ℂ → ℂ := fun z => p.sum (z - m)
  have hp : HasFPowerSeriesOnBall t' p m (ENNReal.ofReal (b - a)) := by
    simpa [t'] using (((p.hasFPowerSeriesOnBall (hp0.trans_le hr)).mono hp0 hr).comp_sub m)
  have hpa : AnalyticOnNhd ℂ t' (ball m (b - a)) := by
    simpa only [Metric.eball_ofReal] using hp.analyticOnNhd
  refine ⟨t', hpa, ?_⟩
  have hlocal : t' =ᶠ[𝓝 m] t := by
    obtain ⟨r, hr'⟩ := (hta m hmd).hasFPowerSeriesAt
    have hneigh := inter_mem (Metric.eball_mem_nhds m hp.r_pos) (Metric.eball_mem_nhds m hr'.r_pos)
    filter_upwards [hneigh] with z hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have h₁ := hp.sum (show z - m ∈ eball 0 _ by simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using hz₁)
    have h₂ := hr'.sum (show z - m ∈ eball 0 _ by simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using hz₂)
    simpa only [add_sub_cancel] using h₁.trans h₂.symm
  exact (hpa.mono inter_subset_right).eqOn_of_preconnected_of_eventuallyEq
    (hta.mono inter_subset_left) ((convex_ball (0 : ℂ) R).inter (convex_ball m (b - a))).isPreconnected
    ⟨hmd, mem_ball_self (sub_pos.mpr hab)⟩ hlocal

/-! ## The cosine germ and fourth-power normalization -/

private theorem primitive_cos {t : ℂ → ℂ} {m : ℂ} {r : ℝ}
    (ht : AnalyticOnNhd ℂ t (ball m r)) (v : ℂ) :
    ∃ p : ℂ → ℂ, p m = v ∧ ∀ z ∈ ball m r, HasDerivAt p (-(t z ^ 3)) z := by
  exact ((ht.differentiableOn.pow 3).neg.isExactOn_ball).with_val_at m v

private theorem cos_coefficients {T C : PowerSeries ℝ} {t c : ℂ → ℂ}
    (ht0 : PowerSeries.constantCoeff T = 0) (hc0 : PowerSeries.constantCoeff C = 1)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hc : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    (ht' : ∀ w ∈ disk, HasDerivAt t (1 + t w ^ 4) w)
    (hc' : ∀ w ∈ disk, HasDerivAt c (-(t w ^ 3) * c w) w)
    (htz : t 0 = 0) (hcz : c 0 = 1) :
    HasFPowerSeriesOnBall c (ps (coeffC C)) 0 (ENNReal.ofReal R) := by
  have hd : DifferentiableOn ℂ c disk := fun w hw => (hc' w hw).differentiableAt.differentiableWithinAt
  have hz : (0 : ℂ) ∈ disk := mem_ball_self R_pos
  have ha := (hd.analyticOnNhd isOpen_ball 0 hz).hasFPowerSeriesAt
  have he : (fun n => iteratedDeriv n c 0 / (n.factorial : ℂ)) = coeffC C := by
    funext n
    rw [cos_iter isOpen_ball ht' hc' n hz]
    simp only [htz, hcz, mul_one]
    apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℂ) ≠ 0)).2
    have H := congrArg Complex.ofReal (ccoeff ht0 hc0 ht hc n)
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm] at H
    rw [H]
    simp only [Polynomial.aeval_def]
    change _ = Complex.ofRealHom _
    rw [Polynomial.hom_eval₂, map_zero]
    congr 1
  rw [he] at ha
  apply series_of_sum R_pos
  intro w hw
  obtain ⟨r, hr, hr'⟩ := exists_between hw
  let r' : NNReal := ⟨r, ((norm_nonneg w).trans_lt hr).le⟩
  have hr0 : 0 < r' := (norm_nonneg w).trans_lt hr
  have hb : closedBall (0 : ℂ) (r' : ℝ) ⊆ disk := closedBall_subset_ball hr'
  have H := (hd.mono hb).hasFPowerSeriesOnBall hr0
  have HH := H.hasFPowerSeriesAt.eq_formalMultilinearSeries ha
  rw [HH] at H
  apply scalar_sum (r := (r' : ℝ)) _ hr
  simpa only [ENNReal.ofReal_coe_nnreal] using H

private theorem cos_patch {t t' p : ℂ → ℂ} {m : ℂ} {r : ℝ}
    (hpa : ∀ z ∈ disk, HasDerivAt p (-(t z ^ 3)) z)
    (ht' : AnalyticOnNhd ℂ t' (ball m r)) (hm : m ∈ disk) (hr : 0 < r)
    (ht : EqOn t' t (disk ∩ ball m r)) :
    ∃ c' : ℂ → ℂ, AnalyticOnNhd ℂ c' (ball m r) ∧
      EqOn c' (fun z => Complex.exp (p z)) (disk ∩ ball m r) := by
  obtain ⟨p', hp'm, hp'⟩ := primitive_cos ht' (p m)
  have he : EqOn p' p (disk ∩ ball m r) := by
    apply (isOpen_ball.inter isOpen_ball).eqOn_of_deriv_eq
      ((convex_ball (0 : ℂ) R).inter (convex_ball m r)).isPreconnected
      (fun z hz => (hp' z hz.2).differentiableAt.differentiableWithinAt)
      (fun z hz => (hpa z hz.1).differentiableAt.differentiableWithinAt) _
      ⟨hm, mem_ball_self hr⟩ hp'm
    intro z hz
    rw [(hp' z hz.2).deriv, (hpa z hz.1).deriv, ht hz]
  refine ⟨fun z => Complex.exp (p' z), ?_, fun z hz => congrArg Complex.exp (he hz)⟩
  exact DifferentiableOn.analyticOnNhd
    (fun z hz => (hp' z hz).cexp.differentiableAt.differentiableWithinAt) isOpen_ball

private theorem deriv_map_real (P : PowerSeries ℝ) :
    PowerSeries.derivative ℂ (PowerSeries.map Complex.ofRealHom P) =
      PowerSeries.map Complex.ofRealHom (PowerSeries.derivative ℝ P) := by
  ext n
  simp [PowerSeries.coeff_derivative]

private theorem deriv_rescale (u : ℂ) (P : PowerSeries ℂ) :
    PowerSeries.derivative ℂ (PowerSeries.rescale u P) =
      PowerSeries.C u * PowerSeries.rescale u (PowerSeries.derivative ℂ P) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]
  rw [pow_succ]
  ring

private theorem cos_support {T C : PowerSeries ℝ}
    (ht0 : PowerSeries.constantCoeff T = 0) (hc0 : PowerSeries.constantCoeff C = 1)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hc : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    (n : ℕ) (hn : n % 4 ≠ 0) : coeffC C n = 0 := by
  let T₀ := PowerSeries.map Complex.ofRealHom T
  let C₀ := PowerSeries.map Complex.ofRealHom C
  have ht₀ : PowerSeries.derivative ℂ T₀ = 1 + T₀ ^ 4 := by
    simp [T₀, deriv_map_real, ht]
  have hc₀ : PowerSeries.derivative ℂ C₀ = -(T₀ ^ 3) * C₀ := by
    simp [C₀, T₀, deriv_map_real, hc]
  have htz : PowerSeries.constantCoeff T₀ = 0 := by
    simp [T₀, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ht0]
  have hcz : PowerSeries.constantCoeff C₀ = 1 := by
    simp [C₀, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]
  let i := Complex.I
  let T₁ := PowerSeries.C (-i) * PowerSeries.rescale i T₀
  let C₁ := PowerSeries.rescale i C₀
  have hi : PowerSeries.C (-i) * PowerSeries.C i = (1 : PowerSeries ℂ) := by
    rw [← map_mul]
    simp [i, ← pow_two]
  have hi₄ : (PowerSeries.C (-i) : PowerSeries ℂ)^4 = 1 := by
    rw [← map_pow]
    have e : (-i)^4 = (i^2)^2 := by ring
    simp [e, i]
  have hi₃ : (PowerSeries.C (-i) : PowerSeries ℂ)^3 = PowerSeries.C i := by
    rw [← map_pow]
    have e : (-i)^3 = -(i^3) := by ring
    simp [e, i]
  have ht₁ : PowerSeries.derivative ℂ T₁ = 1 + T₁ ^ 4 := by
    dsimp [T₁]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      deriv_rescale, ht₀, ← mul_assoc, hi, one_mul, map_add, map_one, map_pow, mul_pow, hi₄, one_mul]
  have hc₁ : PowerSeries.derivative ℂ C₁ = -(T₁ ^ 3) * C₁ := by
    dsimp [C₁, T₁]
    rw [deriv_rescale, hc₀, map_mul, map_neg, map_pow, mul_pow, hi₃]
    ring
  have ht₁z : PowerSeries.constantCoeff T₁ = 0 := by
    dsimp only [T₁]
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.rescale i T₀)]
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_zero_eq_constantCoeff_apply, htz]
  have hc₁z : PowerSeries.constantCoeff C₁ = 1 := by
    dsimp only [C₁]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hcz]
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℂ) ≠ 0)
    ((ccoeff ht₁z hc₁z ht₁ hc₁ n).trans (ccoeff htz hcz ht₀ hc₀ n).symm)
  simp only [C₁, C₀, PowerSeries.coeff_rescale, PowerSeries.coeff_map] at he
  by_contra hnz
  have he' : i ^ n = 1 := mul_right_cancel₀ hnz (he.trans (one_mul _).symm)
  have hbad : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  change Complex.I ^ n = 1 at he'
  rw [Complex.I_pow_eq_pow_mod] at he'
  rcases hbad with h | h | h
  · have H := congrArg Complex.im he'; simp [h] at H
  · have H := congrArg Complex.re he'; norm_num [h] at H
  · have H := congrArg Complex.im he'; norm_num [h] at H

private def normCoeff (C : PowerSeries ℝ) (n : ℕ) : ℂ :=
  coeffC C (4 * n) * (R : ℂ) ^ (4 * n)

private abbrev unitDisk : Set ℂ := ball 0 1

private def normCos (C : PowerSeries ℝ) : ℂ → ℂ := (ps (normCoeff C)).sum

private theorem fourth_root_pow (z : ℂ) : (z ^ (4 : ℂ)⁻¹) ^ (4 : ℕ) = z := by
  simp

private theorem fourth_root_norm {z w : ℂ} (h : w ^ 4 = (R : ℂ) ^ 4 * z) :
    ‖w‖ ^ 4 = R ^ 4 * ‖z‖ := by
  simpa [norm_mul, norm_pow, abs_of_pos R_pos] using congrArg norm h

private theorem normalized_sum {C : PowerSeries ℝ} {c : ℂ → ℂ}
    (hc : HasFPowerSeriesOnBall c (ps (coeffC C)) 0 (ENNReal.ofReal R))
    (hC : ∀ n : ℕ, n % 4 ≠ 0 → coeffC C n = 0)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : w ^ 4 = (R : ℂ) ^ 4 * z) :
    HasSum (fun n => normCoeff C n * z ^ n) (c w) := by
  have hw' : ‖w‖ < R := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg w) R_pos.le (by decide : (4 : ℕ) ≠ 0)).mp
    rw [fourth_root_norm hw]
    simpa using mul_lt_mul_of_pos_left hz (pow_pos R_pos 4)
  have he : Function.Injective (fun n : ℕ => 4 * n) := by intro i j h; change 4 * i = 4 * j at h; omega
  have hz' : ∀ k ∉ range (fun n : ℕ => 4 * n), coeffC C k * w ^ k = 0 := by
    intro k hk
    rw [hC k (by
      intro h
      apply hk
      exact ⟨k / 4, by change 4 * (k / 4) = k; omega⟩), zero_mul]
  have hs := (he.hasSum_iff hz').2 (scalar_sum hc hw')
  have hh : ((fun k => coeffC C k * w ^ k) ∘ fun n : ℕ => 4 * n) =
      fun n => normCoeff C n * z ^ n := by
    funext n
    simp only [Function.comp_def, normCoeff, pow_mul _ 4 n, hw, mul_pow]
    ring
  rwa [hh] at hs

private theorem normalized_series {C : PowerSeries ℝ} {c : ℂ → ℂ}
    (hc : HasFPowerSeriesOnBall c (ps (coeffC C)) 0 (ENNReal.ofReal R))
    (hC : ∀ n : ℕ, n % 4 ≠ 0 → coeffC C n = 0) :
    HasFPowerSeriesOnBall (normCos C) (ps (normCoeff C)) 0 1 := by
  rw [← ENNReal.ofReal_one]
  apply series_of_sum (by norm_num)
  intro z hz
  let w := (R : ℂ) * z ^ (4 : ℂ)⁻¹
  have hw : w ^ 4 = (R : ℂ) ^ 4 * z := by rw [mul_pow, fourth_root_pow]
  have hs := normalized_sum hc hC hz hw
  have hh : normCos C z = ∑' n, normCoeff C n * z ^ n := by
    change FormalMultilinearSeries.ofScalarsSum (normCoeff C) z = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    exact tsum_congr fun _ => smul_eq_mul _ _
  rw [hh, hs.tsum_eq]
  exact hs

private theorem normalized_patch {C : PowerSeries ℝ} {c : ℂ → ℂ}
    (hc : HasFPowerSeriesOnBall c (ps (coeffC C)) 0 (ENNReal.ofReal R))
    (hC : ∀ n : ℕ, n % 4 ≠ 0 → coeffC C n = 0)
    (hpatch : ∀ w : ℂ, ‖w‖ = R → w ^ 4 ≠ (R : ℂ) ^ 4 →
      ∃ c' : ℂ → ℂ, AnalyticAt ℂ c' w ∧
        ∀ᶠ u in 𝓝 w, u ∈ disk → c' u = c u)
    {z : ℂ} (hz : ‖z‖ = 1) (hz' : z ≠ 1) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ ∀ᶠ x in 𝓝 z, x ∈ unitDisk → f x = normCos C x := by
  let w := (R : ℂ) * z ^ (4 : ℂ)⁻¹
  have hw : w ^ 4 = (R : ℂ) ^ 4 * z := by rw [mul_pow, fourth_root_pow]
  have hR : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr R_pos.ne'
  have hw' : w ^ 4 ≠ (R : ℂ) ^ 4 := by
    rw [hw]
    intro h
    exact hz' (mul_left_cancel₀ (pow_ne_zero _ hR) (h.trans (mul_one _).symm))
  have hwn : ‖w‖ = R := by
    apply (pow_left_inj₀ (norm_nonneg _) R_pos.le (by decide : (4 : ℕ) ≠ 0)).mp
    rw [fourth_root_norm hw, hz, mul_one]
  obtain ⟨c', hca, he⟩ := hpatch w hwn hw'
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  let root : ℂ → ℂ := fun x => w * (x / z) ^ (4 : ℂ)⁻¹
  have hrz : root z = w := by simp [root, hz0]
  have hra : AnalyticAt ℂ root z := by
    apply analyticAt_const.mul
    apply (analyticAt_id.div_const (c := z)).cpow analyticAt_const
    simp [hz0, Complex.mem_slitPlane_iff]
  have hcar : AnalyticAt ℂ c' (root z) := by rwa [hrz]
  have hf : AnalyticAt ℂ (c' ∘ root) z := hcar.comp hra
  refine ⟨c' ∘ root, hf, ?_⟩
  have hcont : Tendsto root (𝓝 z) (𝓝 w) := by
    rw [← hrz]
    exact hra.continuousAt
  have hs := normalized_series hc hC
  filter_upwards [hcont.eventually he] with x hx hxb
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hxb
  have hxp : root x ^ 4 = (R : ℂ) ^ 4 * x := by
    simp only [root, mul_pow, fourth_root_pow, hw]
    field_simp
  have hxn : root x ∈ disk := by
    apply mem_ball_zero_iff.mpr
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) R_pos.le (by decide : (4 : ℕ) ≠ 0)).mp
    rw [fourth_root_norm hxp]
    simpa using mul_lt_mul_of_pos_left hx' (pow_pos R_pos 4)
  have H := scalar_sum (r := 1) (by simpa using hs) hx'
  exact (hx hxn).trans ((normalized_sum hc hC hx' hxp).unique H)

/-! ## Binomial subtraction and boundary limits -/

private def binR (s : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (-s + (j : ℝ))) / (n.factorial : ℝ)

private theorem bin_choose (s : ℝ) (n : ℕ) :
    (binR s n : ℂ) = Ring.choose (-(s : ℂ) + n - 1) n := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [binR, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_iff hn]
  rw [mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have he (x : ℂ) : (descPochhammer ℤ n).smeval x =
      (descPochhammer ℂ n).eval x := by
    rw [← descPochhammer_map (Int.castRingHom ℂ), Polynomial.eval_map,
      ← Polynomial.eval₂_smulOneHom_eq_smeval]
    congr 1
    exact Subsingleton.elim _ _
  rw [he, descPochhammer_eval_eq_prod_range, Complex.ofReal_prod,
    ← Finset.prod_range_reflect (fun j => (((-s + (j : ℝ)) : ℝ) : ℂ)) n]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_natCast,
    Nat.cast_sub (by have := Finset.mem_range.mp hj; omega),
    Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]
  norm_num
  ring

private def binFun (s : ℝ) (z : ℂ) : ℂ := (1 - z) ^ (s : ℂ)

private theorem bin_series (s : ℝ) :
    HasFPowerSeriesOnBall (binFun s) (ps fun n => (binR s n : ℂ)) 0 1 := by
  have h := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (-(s : ℂ))
  simp only [Complex.cpow_neg, one_div, inv_inv, ← bin_choose] at h
  exact h

private theorem slit_regular {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hl := Complex.re_le_norm z
  left
  simp only [Complex.sub_re, Complex.one_re]
  apply sub_pos.mpr
  by_contra! h
  have hre : z.re = 1 := le_antisymm (hl.trans hz) h
  have hs : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply, hre] at hs
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact hne (Complex.ext (by simpa using hre) (by simpa using him))

private theorem bin_analytic {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) (s : ℝ) :
    AnalyticAt ℂ (binFun s) z :=
  (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (slit_regular hz hne)

private def d : ℝ := 3 * R / 4
private def A : ℝ := d ^ ((1 : ℝ) / 3)
private def B : ℝ := A / 8
private def D : ℝ := (3 / 28) * d ^ ((5 : ℝ) / 3)

private def remCoeff (C : PowerSeries ℝ) (n : ℕ) : ℂ :=
  normCoeff C n -
    ((A : ℂ) * binR (1 / 3) n + (B : ℂ) * binR (4 / 3) n - (D : ℂ) * binR (5 / 3) n)

private def remainder (C : PowerSeries ℝ) (z : ℂ) : ℂ :=
  normCos C z -
    ((A : ℂ) * binFun (1 / 3) z + (B : ℂ) * binFun (4 / 3) z - (D : ℂ) * binFun (5 / 3) z)

private theorem remainder_series {C : PowerSeries ℝ}
    (h : HasFPowerSeriesOnBall (normCos C) (ps (normCoeff C)) 0 1) :
    HasFPowerSeriesOnBall (remainder C) (ps (remCoeff C)) 0 1 := by
  rw [← ENNReal.ofReal_one]
  apply series_of_sum (by norm_num)
  intro z hz
  have h₀ := scalar_sum (r := 1) (by simpa using h) hz
  have h₁ := (scalar_sum (r := 1) (by simpa using bin_series (1 / 3)) hz).mul_left (A : ℂ)
  have h₂ := (scalar_sum (r := 1) (by simpa using bin_series (4 / 3)) hz).mul_left (B : ℂ)
  have h₃ := (scalar_sum (r := 1) (by simpa using bin_series (5 / 3)) hz).mul_left (D : ℂ)
  convert h₀.sub ((h₁.add h₂).sub h₃) using 1 <;> try rfl
  · funext n
    simp only [remCoeff, one_div]
    ring
  · simp only [remainder, one_div]

private theorem deriv2_limit {f F : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ F z)
    (he : ∀ᶠ x in 𝓝 z, x ∈ unitDisk → F x = f x) :
    Tendsto (deriv (deriv f)) (𝓝[unitDisk] z) (𝓝 (deriv (deriv F) z)) := by
  have hh : ∀ᶠ x in 𝓝[unitDisk] z, deriv (deriv f) x = deriv (deriv F) x := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp he
    have H := nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr) (s := unitDisk)
    filter_upwards [H, self_mem_nhdsWithin] with x hx hx'
    have hneigh := (isOpen_ball.inter isOpen_ball).mem_nhds
      (show x ∈ ball z r ∩ unitDisk from ⟨hx, hx'⟩)
    have H' : f =ᶠ[𝓝 x] F := Filter.Eventually.mono hneigh fun y hy => (h y hy.1 hy.2).symm
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using H'.iteratedDeriv_eq 2
  exact (ha.deriv.deriv.continuousAt.continuousWithinAt : Tendsto _ _ _).congr'
    (Filter.EventuallyEq.symm hh)

private theorem continuation {C T : PowerSeries ℝ}
    (hc0 : PowerSeries.constantCoeff C = 1) (ht0 : PowerSeries.constantCoeff T = 0)
    (ht : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hc : PowerSeries.derivative ℝ C = -(T ^ 3) * C) :
    ∃ g : ℂ → ℂ, (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ =>
      (n + 1 : ℂ) * (n + 2 : ℂ) * remCoeff C (n + 2) * z ^ n) (g z)) ∧
      ContinuousOn g (closedBall 0 1 \ {(1 : ℂ)}) := by
  let t := (ps (coeffC T)).sum
  have htS : HasFPowerSeriesOnBall t (ps (coeffC T)) 0 (ENNReal.ofReal R) := tan_series ht0 ht
  have htA : AnalyticOnNhd ℂ t disk := by simpa only [Metric.eball_ofReal, disk] using htS.analyticOnNhd
  have htD := tan_equation ht htS
  obtain ⟨p, hp0, hp⟩ := primitive_cos htA 0
  let c : ℂ → ℂ := fun z => Complex.exp (p z)
  have hcD (z : ℂ) (hz : z ∈ disk) : HasDerivAt c (-(t z ^ 3) * c z) z := by
    simpa [c, mul_comm] using (hp z hz).cexp
  have hcS : HasFPowerSeriesOnBall c (ps (coeffC C)) 0 (ENNReal.ofReal R) :=
    cos_coefficients ht0 hc0 ht hc htD hcD (tan_zero ht0 htS) (by simp [c, hp0])
  have hC := cos_support ht0 hc0 ht hc
  have hpatch (w : ℂ) (hw : ‖w‖ = R) (hw' : w ^ 4 ≠ (R : ℂ) ^ 4) :
      ∃ c' : ℂ → ℂ, AnalyticAt ℂ c' w ∧
        ∀ᶠ u in 𝓝 w, u ∈ disk → c' u = c u := by
    have hm : ‖w / 2‖ = R / 2 := by simp [hw]
    have hm' : (w / 2) ^ 4 ≠ (‖w / 2‖ : ℂ) ^ 4 := by
      intro h
      rw [hm, Complex.ofReal_div, Complex.ofReal_ofNat, div_pow, div_pow] at h
      exact hw' ((div_left_inj' (by norm_num : (2 : ℂ)^4 ≠ 0)).mp h)
    have hstrict : ‖t (w / 2)‖ < tr (R / 2) := by
      rw [← hm]
      exact tan_strict ht0 ht htS (by rw [hm]; linarith [R_pos]) hm'
    obtain ⟨r, hr, t', ht', he⟩ := tan_patch htD htA hw hstrict
    have hr0 := (norm_nonneg _).trans_lt hr
    have hm0 : w / 2 ∈ disk := mem_ball_zero_iff.mpr (by rw [hm]; linarith [R_pos])
    have hwr : w ∈ ball (w / 2) r := by simpa [Metric.mem_ball, dist_eq_norm] using hr
    obtain ⟨c', hca, he'⟩ := cos_patch hp ht' hm0 hr0 he
    exact ⟨c', hca w hwr, Filter.Eventually.mono (isOpen_ball.mem_nhds hwr) fun u hu hud => he' ⟨hud, hu⟩⟩
  have hnorm := normalized_series hcS hC
  have hrem := remainder_series hnorm
  let f := deriv (deriv (remainder C))
  have hfS := series_deriv (series_deriv hrem)
  have hfA : AnalyticOnNhd ℂ f unitDisk := by
    simpa only [← ENNReal.ofReal_one, Metric.eball_ofReal] using hfS.analyticOnNhd
  refine ⟨extendFrom unitDisk f, ?_, ?_⟩
  · intro z hz
    rw [extendFrom_extends hfA.continuousOn z (mem_ball_zero_iff.mpr hz)]
    have H := scalar_sum (r := 1) (by simpa using hfS) hz
    (convert H using 1; try rfl)
    funext n
    ring
  · apply continuousOn_extendFrom
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      exact sdiff_subset
    · intro z hz
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
      have hzne : z ≠ 1 := by simpa using hz.2
      rcases hzn.lt_or_eq with hzi | hzb
      · exact ⟨f z, hfA.continuousOn z (mem_ball_zero_iff.mpr hzi)⟩
      · obtain ⟨F, hFa, hFe⟩ := normalized_patch hcS hC hpatch hzb hzne
        let Fre : ℂ → ℂ := fun x => F x -
          ((A : ℂ) * binFun (1 / 3) x + (B : ℂ) * binFun (4 / 3) x -
            (D : ℂ) * binFun (5 / 3) x)
        have hFre : AnalyticAt ℂ Fre z := hFa.sub
          (((analyticAt_const.mul (bin_analytic hzn hzne (1 / 3))).add
            (analyticAt_const.mul (bin_analytic hzn hzne (4 / 3)))).sub
            (analyticAt_const.mul (bin_analytic hzn hzne (5 / 3))))
        refine ⟨deriv (deriv Fre) z, deriv2_limit hFre ?_⟩
        filter_upwards [hFe] with x hx hxi
        simp only [Fre, remainder, hx hxi]

end

end HannaCosine

theorem OMA.solution : OMA.R_oeis_a258900_R1.H1 := by
  intro C T hc0 ht0 ht hc
  obtain ⟨g, hg, hgc⟩ := HannaCosine.continuation hc0 ht0 ht hc
  refine ⟨g, ?_, hgc⟩
  intro z hz
  (convert hg z hz using 1; try rfl)
  funext n
  dsimp only [HannaCosine.remCoeff, HannaCosine.normCoeff, HannaCosine.coeffC,
    HannaCosine.A, HannaCosine.B, HannaCosine.D, HannaCosine.d, HannaCosine.R, HannaCosine.binR]
  push_cast
  ring
