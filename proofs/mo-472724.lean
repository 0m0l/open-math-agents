import OMAStatements.S_mo_472724

open Complex Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace OMA.S_mo_472724

private theorem qSeed_hasSum {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => a n * (Real.exp (-((2 * Real.pi) * n) * t) : ℂ))
      (qSeed a t) := by
  apply Summable.hasSum
  have hc : 0 < 2 * Real.pi * t := by positivity
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re _ hc).comp
    tendsto_natCast_atTop_atTop
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  change Summable (LSeries.term a s) at ha
  apply ha.norm.of_norm_bounded_eventually_nat
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hnpos
  have hn0 : n ≠ 0 := by omega
  have hpow : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
  rw [LSeries.norm_term_eq, if_neg hn0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), le_div_iff₀ hpow]
  have hexp : (n : ℝ) ^ s.re * Real.exp (-((2 * Real.pi) * n) * t) ≤ 1 := by
    simpa only [Function.comp_apply, show -((2 * Real.pi) * (n : ℝ)) * t =
      -(2 * Real.pi * t) * (n : ℝ) by ring] using le_of_lt hn
  calc
    ‖a n‖ * Real.exp (-((2 * Real.pi) * n) * t) * (n : ℝ) ^ s.re =
        ‖a n‖ * ((n : ℝ) ^ s.re * Real.exp (-((2 * Real.pi) * n) * t)) := by ring
    _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = _ := mul_one _

private theorem mellin_qSeed_convergent {a : ℕ → ℂ} {s : ℂ} {c : ℝ}
    (hc : 0 < c) (ha0 : a 0 = 0) (hs : 0 < s.re)
    (hscaled : Summable fun n : ℕ => ‖a n‖ / (c * (n : ℝ)) ^ s.re)
    (hseed : ∀ t ∈ Ioi 0, HasSum
      (fun n : ℕ => a n * (Real.exp (-(c * n) * t) : ℂ)) (qSeed a t)) :
    MellinConvergent (qSeed a) s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let g (n : ℕ) (t : ℝ) : ℂ :=
    (t : ℂ) ^ (s - 1) * (a n * (Real.exp (-(c * n) * t) : ℂ))
  have hsum : ∀ᵐ t ∂μ, HasSum (fun n => g n t) ((t : ℂ) ^ (s - 1) * qSeed a t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hseed t ht).mul_left _
  have hgM (n : ℕ) : AEStronglyMeasurable (g n) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    have hpow := continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0)
    dsimp [g]
    fun_prop
  have hnorm (n : ℕ) :
      ∫ t, ‖g n t‖ ∂μ = Real.Gamma s.re * (‖a n‖ / (c * (n : ℝ)) ^ s.re) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [g, ha0]
    have hp : 0 < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr hn)
    calc
      ∫ t, ‖g n t‖ ∂μ =
          ∫ t, ‖a n‖ * (t ^ (s.re - 1) * Real.exp (-((c * n) * t))) ∂μ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simp only [g, norm_mul, norm_cpow_eq_rpow_re_of_pos (show 0 < t from ht),
          sub_re, one_re, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
        ring_nf
      _ = _ := by
        rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hp,
          one_div, Real.inv_rpow hp.le, div_eq_mul_inv]
        ring
  have hgI (n : ℕ) : Integrable (fun t => ‖g n t‖) μ := by
    by_cases hn : a n = 0
    · simp [g, hn]
    · apply Integrable.of_integral_ne_zero
      rw [hnorm]
      have hn' : n ≠ 0 := fun h => hn (h ▸ ha0)
      exact mul_ne_zero (Real.Gamma_pos_of_pos hs).ne'
        (div_ne_zero (norm_ne_zero_iff.mpr hn)
          (Real.rpow_pos_of_pos (mul_pos hc (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn'))) _).ne')
  change Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) * qSeed a t) μ
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N : ℕ => ∑ n ∈ Finset.range N, g n)
    (fun N => Finset.aestronglyMeasurable_sum _ fun n _ => hgM n) ?_, ?_⟩
  · filter_upwards [hsum] with t ht
    simpa only [Finset.sum_apply] using ht.tendsto_sum_nat
  · apply lt_of_le_of_lt (b := ∫⁻ t, ∑' n, ‖g n t‖ₑ ∂μ)
    · apply lintegral_mono_ae
      filter_upwards [hsum] with t ht
      rw [← ht.tsum_eq]
      exact enorm_tsum_le_tsum_enorm
    · rw [lintegral_tsum fun n => (hgM n).enorm]
      have heq (n : ℕ) : ∫⁻ t, ‖g n t‖ₑ ∂μ = ‖∫ t, ‖g n t‖ ∂μ‖ₑ := by
        have hgInt := (integrable_norm_iff (hgM n)).mp (hgI n)
        rw [← ofReal_integral_norm_eq_lintegral_enorm hgInt, ← ofReal_norm,
          Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [heq, hnorm]
      exact (tsum_enorm_ne_top_iff_summable_norm.mpr (hscaled.mul_left _).norm).lt_top

private theorem mellin_qSeed {a : ℕ → ℂ} {s : ℂ} (hzero : a 0 = 0)
    (hs : 0 < s.re) (ha : LSeriesSummable a s) :
    HasMellin (qSeed a) s (mellinFactor s * LSeries a s) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hp (n : ℕ) : a n = 0 ∨ 0 < c * (n : ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Or.inl hzero
    · exact Or.inr (mul_pos hc (Nat.cast_pos.mpr hn))
  have hnorm : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
    change Summable (LSeries.term a s) at ha
    refine ha.norm.congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, hzero]
    · rw [LSeries.norm_term_eq, if_neg hn]
  have hscaled : Summable (fun n : ℕ => ‖a n‖ / (c * (n : ℝ)) ^ s.re) := by
    refine (hnorm.mul_left (c ^ s.re)⁻¹).congr fun n => ?_
    simp only [Real.mul_rpow hc.le (Nat.cast_nonneg n), div_eq_mul_inv, mul_inv_rev]
    ring
  have hseed : ∀ t ∈ Ioi 0, HasSum
      (fun n : ℕ => a n * (Real.exp (-(c * n) * t) : ℂ)) (qSeed a t) :=
    fun t ht => qSeed_hasSum ha ht
  refine ⟨mellin_qSeed_convergent hc hzero hs hscaled hseed, ?_⟩
  have hsum := hasSum_mellin (a := a) (p := fun n : ℕ => c * n) hp hs hseed hscaled
  apply hsum.unique
  have hterms (n : ℕ) : Gamma s * a n / ((c * (n : ℝ)) : ℂ) ^ s =
      mellinFactor s * LSeries.term a s n := by
    by_cases hn : n = 0
    · simp [hn, hzero]
    · rw [LSeries.term_of_ne_zero hn, mul_cpow_ofReal_nonneg hc.le (Nat.cast_nonneg n)]
      change _ = ((c : ℂ) ^ (-s) * Gamma s) * (a n / (n : ℂ) ^ s)
      simp only [cpow_neg, ofReal_natCast]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  simp only [ofReal_mul, hterms]
  exact ha.hasSum.mul_left (mellinFactor s)

private theorem eisensteinDirichlet {k : ℕ} (hk : 3 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesHasSum (eisensteinCoeff k) s (eisensteinL k s) := by
  let j := k - 1
  have hkcast : (j : ℝ) = (k : ℝ) - 1 := by
    dsimp [j]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hshift : 1 < (s - (j : ℂ)).re := by
    rw [sub_re, natCast_re, hkcast]
    linarith
  have hbase : 1 < s.re := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let powerCoeff : ℕ → ℂ := ((ArithmeticFunction.pow j : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hpower : LSeriesHasSum powerCoeff s (riemannZeta (s - (j : ℂ))) := by
    have hterms (n : ℕ) : LSeries.term (1 : ℕ → ℂ) (s - (j : ℂ)) n =
        LSeries.term powerCoeff s n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', cpow_sub _ _ hn0]
        simp only [powerCoeff, ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply,
          hn.ne', and_false, if_false, Nat.cast_pow, Pi.one_apply, cpow_natCast]
        rw [one_div_div]
    have h := LSeriesHasSum_one hshift
    unfold LSeriesHasSum at h ⊢
    rwa [funext hterms] at h
  have h := (ArithmeticFunction.LSeriesHasSum_zeta hbase).convolution hpower
  suffices heq : eisensteinCoeff k =
      LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ)) powerCoeff by
    rw [heq]
    exact h
  funext n
  change _ = LSeries.convolution (⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ))
    (⇑(↑(ArithmeticFunction.pow j) : ArithmeticFunction ℂ)) n
  rw [ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
    ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.natCoe_apply]
  rfl

private theorem meromorphic_riemann : Meromorphic riemannZeta := by
  intro s
  have hEntire := (differentiable_completedZeta₀.analyticAt s).meromorphicAt
  have hDenomLinear : AnalyticAt ℂ (fun z : ℂ => 1 - z) s := by fun_prop
  have hNumer : MeromorphicAt
      (fun z : ℂ => z * completedRiemannZeta₀ z - 1 - z / (1 - z)) s :=
    (((MeromorphicAt.id s).mul hEntire).sub (MeromorphicAt.const 1 s)).sub
      ((MeromorphicAt.id s).div hDenomLinear.meromorphicAt)
  have hGamma : MeromorphicAt (fun z : ℂ => Gamma (z / 2 + 1)) s := by
    exact (Meromorphic.Gamma (s / 2 + 1)).comp_analyticAt (g := fun z : ℂ => z / 2 + 1) (x := s)
      (show AnalyticAt ℂ (fun z : ℂ => z / 2 + 1) s by fun_prop)
  have hCpow : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Complex.cpow_def_of_ne_zero hpi]
    fun_prop
  have hDenom : MeromorphicAt (fun z : ℂ => 2 * (Real.pi : ℂ) ^ (-z / 2) *
      Gamma (z / 2 + 1)) s :=
    ((MeromorphicAt.const 2 s).mul hCpow.meromorphicAt).mul hGamma
  exact (funext riemannZeta_eq_mul_completedRiemannZeta₀) ▸ hNumer.div hDenom

private theorem powerPart_hasMellin {ι : Type*} (indices : Finset ι) (coeff exponent : ι → ℂ)
    {s : ℂ} (hs : ∀ j ∈ indices, 0 < s.re + (exponent j).re) :
    HasMellin
      (fun t => ∑ j ∈ indices, coeff j *
        (Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ exponent j) t)
      s (∑ j ∈ indices, coeff j / (s + exponent j)) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | @insert j indices hj ih =>
    have h := hasMellin_cpow_Ioc (exponent j) (hs j (Finset.mem_insert_self j indices))
    have hscaled := hasMellin_const_smul h.1 (coeff j)
    have hind := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have htotal := hasMellin_add hscaled.1 hind.1
    simp_rw [Finset.sum_insert hj]
    have he : mellin
        (fun t => coeff j * (Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ exponent j) t)
        s = coeff j / (s + exponent j) := by
      simpa only [h.2, smul_eq_mul, mul_one_div] using hscaled.2
    simpa only [smul_eq_mul, he, hind.2] using htotal

private theorem regularizedMellin_spec {m : ℕ} (f : ℝ → ℂ) (coeff exponent : Fin m → ℂ)
    (B decay : ℝ)
    (hd : 0 < decay) (hlocal : LocallyIntegrableOn (fun t => f t - powerPart coeff exponent t) (Ioi 0))
    (htop : (fun t => f t - powerPart coeff exponent t) =O[atTop]
      fun t => Real.exp (-decay * t))
    (hzero : (fun t => f t - powerPart coeff exponent t) =O[𝓝[>] 0] fun t : ℝ => t ^ B) :
    MeromorphicOn (regularizedMellin f coeff exponent) {s | -B < s.re} ∧
    ∀ s : ℂ, -B < s.re → (∀ j, 0 < s.re + (exponent j).re) →
      HasMellin f s (regularizedMellin f coeff exponent s) := by
  let rem := fun t => f t - powerPart coeff exponent t
  have hzero' : rem =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-B))) := by simpa using hzero
  constructor
  · have hOpen : IsOpen {s : ℂ | -B < s.re} := isOpen_lt continuous_const continuous_re
    have hM : MeromorphicOn (mellin rem) {s : ℂ | -B < s.re} :=
      (show DifferentiableOn ℂ (mellin rem) {s : ℂ | -B < s.re} from
        fun s hs => (mellin_differentiableAt_of_isBigO_rpow_exp
          hd hlocal htop hzero' hs).differentiableWithinAt).analyticOnNhd hOpen |>.meromorphicOn
    intro s hs
    let term (j : Fin m) (z : ℂ) := coeff j / (z + exponent j)
    have hsum : MeromorphicAt (∑ j, term j) s :=
      MeromorphicAt.sum (s := Finset.univ) fun j _ =>
        (MeromorphicAt.const (coeff j) s).div
          (show AnalyticAt ℂ (fun z : ℂ => z + exponent j) s by fun_prop).meromorphicAt
    have heq : (∑ j, term j) = fun z => ∑ j, coeff j / (z + exponent j) := by
      funext z
      simp only [Finset.sum_apply, term]
    exact (hM s hs).add (heq ▸ hsum)
  · intro s hs hp
    have hrem := mellinConvergent_of_isBigO_rpow_exp hd hlocal htop hzero' hs
    have hpart : HasMellin (powerPart coeff exponent) s (∑ j, coeff j / (s + exponent j)) :=
      powerPart_hasMellin Finset.univ coeff exponent (fun j _ => hp j)
    have htotal := hasMellin_add hrem hpart.1
    have hdecomp (t : ℝ) : rem t + powerPart coeff exponent t = f t := sub_add_cancel _ _
    simpa only [hdecomp, hpart.2, regularizedMellin, rem] using htotal

end OMA.S_mo_472724

open OMA.S_mo_472724

theorem OMA.solution : type_of% @OMA.S_mo_472724.main := by
  constructor
  · intro a s ha0 hs ha
    exact ⟨fun t ht => qSeed_hasSum ha ht, mellin_qSeed ha0 hs ha⟩
  refine ⟨regularizedMellin_spec, ?_, ?_⟩
  · intro k hk _
    constructor
    · intro s
      exact (meromorphic_riemann s).mul
        ((meromorphic_riemann (s - (k - 1 : ℕ))).comp_analyticAt
          (g := fun z : ℂ => z - (k - 1 : ℕ)) (x := s)
          (show AnalyticAt ℂ (fun z : ℂ => z - (k - 1 : ℕ)) s by fun_prop))
    · intro s hs
      have hs0 : 0 < s.re := (Nat.cast_nonneg k).trans_lt hs
      have hDirichlet := eisensteinDirichlet hk hs
      refine ⟨hDirichlet, ?_⟩
      rw [(mellin_qSeed (by simp [eisensteinCoeff]) hs0 hDirichlet.LSeriesSummable).2,
        hDirichlet.LSeries_eq, mul_comm, mul_div_cancel_right₀]
      unfold mellinFactor
      exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (by positivity))))
        (Gamma_ne_zero_of_re_pos hs0)
  · intro k s
    have hzeta (z : ℂ) : riemannZeta z = zetaIntegral z :=
      riemannZeta_eq_mul_completedRiemannZeta₀ z
    rw [eisensteinL, hzeta s, hzeta (s - (k - 1 : ℕ))]
