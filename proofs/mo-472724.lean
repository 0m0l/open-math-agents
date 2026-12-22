import OMAStatements.S_mo_472724

open OMA.S_mo_472724
open Complex Filter MeasureTheory Set
open scoped Asymptotics Topology ENNReal

namespace OMA.P_mo_472724

lemma seed_mellin (a : ℕ → ℂ) (s : ℂ) (ha : a 0 = 0) (hs : 0 < s.re)
    (h : LSeriesSummable a s) :
    (∀ t : ℝ, 0 < t → HasSum (fun n : ℕ => a n * (Real.exp (-((2 * Real.pi) * n) * t) : ℂ))
      (qSeed a t)) ∧ HasMellin (qSeed a) s (mellinFactor s * LSeries a s) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
    convert h.norm using 1
    ext n
    rw [LSeries.norm_term_eq]
    split_ifs with he
    · simp [he, ha]
    · rfl
  have hq (t : ℝ) (ht : 0 < t) : Summable (fun n : ℕ => a n * (Real.exp (-(c * n) * t) : ℂ)) := by
    have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re (c*t) (mul_pos hc ht)).comp
      tendsto_natCast_atTop_atTop
    have hb := hl.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
    apply hn.of_norm_bounded_eventually_nat
    filter_upwards [hb, eventually_gt_atTop (0:ℕ)] with n hbn hnp
    have hp : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by exact_mod_cast hnp) _
    rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, le_div_iff₀ hp]
    have he : -(c * (n:ℝ))*t = -(c*t)*n := by ring
    rw [he]
    calc
      ‖a n‖ * Real.exp (-(c*t)*n) * (n:ℝ)^s.re =
          ‖a n‖ * ((n:ℝ)^s.re * Real.exp (-(c*t)*n)) := by ring
      _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left hbn.le (norm_nonneg _)
      _ = _ := mul_one _
  have hsum : ∀ t ∈ Ioi (0:ℝ), HasSum (fun n : ℕ => a n * (Real.exp (-(c*n)*t) : ℂ)) (qSeed a t) :=
    fun t ht => (hq t ht).hasSum
  have hp (n : ℕ) : a n = 0 ∨ 0 < c * (n:ℝ) := by
    rcases eq_or_ne n 0 with rfl|hn
    · exact Or.inl ha
    · exact Or.inr (mul_pos hc (by exact_mod_cast Nat.pos_of_ne_zero hn))
  have hcn : Summable (fun n : ℕ => ‖a n‖ / (c*n)^s.re) := by
    have eq (n : ℕ) : ‖a n‖ / (c * (n:ℝ))^s.re = (c^s.re)⁻¹ * (‖a n‖ / (n:ℝ)^s.re) := by
      rw [Real.mul_rpow hc.le (Nat.cast_nonneg n)]
      ring
    simp_rw [eq]
    exact hn.mul_left _
  refine ⟨fun t ht => hsum t ht, ?_, ?_⟩
  · let F (n : ℕ) (t : ℝ) : ℂ := (t:ℂ)^(s-1) * (a n * (Real.exp (-(c*n)*t) : ℂ))
    have hm (n : ℕ) : Measurable (F n) := by dsimp [F]; fun_prop
    have hi (n : ℕ) :
        (∫ t in Ioi (0:ℝ), ‖F n t‖) = Real.Gamma s.re * (‖a n‖ / (c*n)^s.re) := by
      rcases hp n with hh|hh
      · simp [F, hh]
      have hh' := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hh
      simp_rw [← neg_mul (c * (n:ℝ)), one_div, Real.inv_rpow hh.le, ← div_eq_inv_mul] at hh'
      rw [← mul_div_assoc, mul_comm (Real.Gamma _), mul_div_assoc, ← hh', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp [F, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, norm_cpow_eq_rpow_re_of_pos ht, sub_re, Complex.norm_exp, Complex.mul_re, Complex.neg_re]
      ring
    have hf (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
      rcases hp n with hh|hh
      · simp [F, hh]
      simp_rw [F, ← mul_assoc, mul_comm _ (a n), mul_assoc]
      have hG := Complex.GammaIntegral_convergent hs
      rw [← mul_zero (c * (n:ℝ)), ← integrableOn_Ioi_comp_mul_left_iff _ _ hh] at hG
      refine (IntegrableOn.congr_fun (hG.const_mul (1 / (c*n : ℝ) ^ (s - 1) : ℂ))
        (fun t (ht : 0 < t) => ?_) measurableSet_Ioi).const_mul _
      simp_rw [mul_comm (↑(Real.exp _) : ℂ), ← mul_assoc, neg_mul]
      rw [ofReal_mul (c * n) t]
      rw [mul_cpow_ofReal_nonneg hh.le ht.le, ← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
      exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hh.ne'))
    have hfin : (∑' n, ∫⁻ t in Ioi (0:ℝ), ‖F n t‖ₑ) ≠ ∞ := by
      have he (n : ℕ) : ∫⁻ t in Ioi (0:ℝ), ‖F n t‖ₑ = ‖∫ t in Ioi (0:ℝ), ‖F n t‖‖ₑ := by
        dsimp [enorm]
        rw [lintegral_coe_eq_integral _ (hf n).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
          Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        simp only [coe_nnnorm]
      simp_rw [he, hi]
      exact tsum_enorm_ne_top_iff_summable_norm.mpr (hcn.mul_left _).norm
    have hI : IntegrableOn (fun t => ∑' n, F n t) (Ioi 0) := by
      refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      apply lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)) _
      rw [lintegral_tsum (fun n => (hm n).aemeasurable.enorm)]
      exact hfin.lt_top
    refine hI.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [F, qSeed, c, smul_eq_mul, tsum_mul_left]
  · have hh := hasSum_mellin hp hs hsum hcn
    have he (n : ℕ) : Gamma s * a n / (c * (n:ℝ) : ℝ) ^ s =
        mellinFactor s * LSeries.term a s n := by
      rcases eq_or_ne n 0 with rfl|hn
      · simp [ha]
      rw [LSeries.term_of_ne_zero hn, ofReal_mul, mul_cpow_ofReal_nonneg hc.le (Nat.cast_nonneg _)]
      change Gamma s * a n / ((c:ℂ)^s * (n:ℂ)^s) = (c:ℂ)^(-s) * Gamma s * (a n / (n:ℂ)^s)
      rw [cpow_neg, div_mul_eq_div_div]
      ring
    have hh' : HasSum (fun n => mellinFactor s * LSeries.term a s n) (mellin (qSeed a) s) :=
      hh.congr_fun (fun n => (he n).symm)
    exact hh'.unique (h.hasSum.mul_left (mellinFactor s))

lemma zeta_eq (s : ℂ) : riemannZeta s = zetaIntegral s := by
  rw [riemannZeta_eq_mul_completedRiemannZeta₀]
  rfl

lemma zeta_mero : Meromorphic riemannZeta := by
  intro s
  rw [show riemannZeta = (fun z : ℂ => (z * completedRiemannZeta₀ z - 1 - z / (1-z)) /
    (2 * (Real.pi:ℂ)^(-z/2) * Gamma (z/2+1))) from funext riemannZeta_eq_mul_completedRiemannZeta₀]
  have h : MeromorphicAt completedRiemannZeta₀ s :=
    differentiable_completedZeta₀.analyticAt s |>.meromorphicAt
  have g : MeromorphicAt (fun z : ℂ => Gamma (z/2+1)) s :=
    Meromorphic.Gamma.meromorphicAt.comp_analyticAt (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z/2+1) s)
  have p : MeromorphicAt (fun z : ℂ => (Real.pi:ℂ)^(-z/2)) s :=
    ((by fun_prop : Differentiable ℂ (fun z : ℂ => -z/2)).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt s |>.meromorphicAt
  fun_prop

lemma regular_mellin {m : ℕ} (f : ℝ → ℂ) (coeff exponent : Fin m → ℂ) (B decay : ℝ)
    (hd : 0 < decay) (hl : LocallyIntegrableOn (fun t => f t - powerPart coeff exponent t) (Ioi 0))
    (ht : (fun t => f t - powerPart coeff exponent t) =O[atTop] fun t => Real.exp (-decay*t))
    (hb : (fun t => f t - powerPart coeff exponent t) =O[𝓝[>] 0] fun t : ℝ => t^B) :
    MeromorphicOn (regularizedMellin f coeff exponent) {s | -B < s.re} ∧
    ∀ s : ℂ, -B < s.re → (∀ j, 0 < s.re + (exponent j).re) →
      HasMellin f s (regularizedMellin f coeff exponent s) := by
  let r := fun t => f t - powerPart coeff exponent t
  have hb' : r =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-B)) := by simpa [r] using hb
  constructor
  · have ho : IsOpen {s : ℂ | -B < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hD : DifferentiableOn ℂ (mellin r) {s | -B < s.re} :=
      fun s hs => (mellin_differentiableAt_of_isBigO_rpow_exp hd hl ht hb' hs).differentiableWithinAt
    intro s hs
    have hA := (hD.analyticOnNhd ho s hs).meromorphicAt
    refine hA.add (MeromorphicAt.fun_sum (fun j _ => ?_))
    fun_prop
  · intro s hs hj
    have hR := mellinConvergent_of_isBigO_rpow_exp hd hl ht hb' hs
    have hP (j : Fin m) : HasMellin
        (fun t => coeff j * (Ioc (0:ℝ) 1).indicator (fun x : ℝ => (x:ℂ)^exponent j) t) s
        (coeff j / (s + exponent j)) := by
      have hh := hasMellin_cpow_Ioc (exponent j) (hj j)
      simpa [smul_eq_mul, hh.2, div_eq_mul_inv] using hasMellin_const_smul hh.1 (coeff j)
    have hsum (u : Finset (Fin m)) :
        HasMellin (fun t => ∑ j ∈ u, coeff j * (Ioc (0:ℝ) 1).indicator (fun x : ℝ => (x:ℂ)^exponent j) t)
          s (∑ j ∈ u, coeff j / (s+exponent j)) := by
      classical
      induction u using Finset.induction_on with
      | empty => simp [HasMellin, MellinConvergent, mellin]
      | insert j u hju ih =>
        simpa [Finset.sum_insert hju, (hP j).2, ih.2] using hasMellin_add (hP j).1 ih.1
    have hp := hsum Finset.univ
    have hF := hasMellin_add hR hp.1
    simpa [r, powerPart, regularizedMellin, hp.2] using hF

lemma coeff_sum (l : ℕ) (s : ℂ) (hs : (l : ℝ)+1 < s.re) :
    LSeriesHasSum (fun n => (ArithmeticFunction.sigma l n : ℂ)) s
      (riemannZeta s * riemannZeta (s-l)) := by
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s-(l:ℂ)).re := by simp [sub_re]; linarith
  have hA := ArithmeticFunction.LSeriesHasSum_zeta h1
  have hB := ArithmeticFunction.LSeriesHasSum_zeta h2
  let b : ArithmeticFunction ℂ := (ArithmeticFunction.pow l : ArithmeticFunction ℂ)
  have hC : LSeriesHasSum (fun n => b n) s (riemannZeta (s-l)) := by
    refine hB.congr_fun (fun n => ?_)
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [b, ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply,
      hn, and_false, if_false, Nat.cast_pow, ArithmeticFunction.zeta_apply_ne hn, Nat.cast_one]
    rw [cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), cpow_natCast]
    field
  have h := hA.convolution hC
  change LSeriesHasSum (LSeries.convolution (⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (⇑b)) s _ at h
  rw [ArithmeticFunction.coe_mul] at h
  change LSeriesHasSum (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * b) n) s _ at h
  simpa only [b, ← ArithmeticFunction.natCoe_mul, ArithmeticFunction.zeta_mul_pow_eq_sigma,
    ArithmeticFunction.natCoe_apply] using h

end OMA.P_mo_472724

open OMA.P_mo_472724

theorem OMA.solution : type_of% @OMA.S_mo_472724.main := by
  refine ⟨seed_mellin, ?_, ?_, ?_⟩
  · intro m f coeff exponent B decay rem hd hl ht hb
    exact regular_mellin f coeff exponent B decay hd hl ht hb
  · intro k hk _
    constructor
    · intro s
      exact (zeta_mero s).mul ((zeta_mero _).comp_analyticAt (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z - ((k-1:ℕ):ℂ)) s))
    · intro s hs
      have hl : ((k-1:ℕ):ℝ)+1 < s.re := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
      have h := coeff_sum (k-1) s hl
      have h' : LSeriesHasSum (eisensteinCoeff k) s (eisensteinL k s) := h
      refine ⟨h', ?_⟩
      have hs0 : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg k) hs
      have hm := (seed_mellin _ s (by simp [eisensteinCoeff]) hs0 h'.LSeriesSummable).2.2
      rw [hm, h'.LSeries_eq, mul_comm, mul_div_cancel_right₀]
      exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (by positivity)))) (Gamma_ne_zero_of_re_pos hs0)
  · intro k s
    simp only [eisensteinL, zeta_eq]
