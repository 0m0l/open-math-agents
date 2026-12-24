import FormalConjectures.ErdosProblems.«200»

namespace OMA.E200
open Asymptotics Filter Topology MeasureTheory Set Finset
open Complex hiding exp log
open scoped BigOperators FourierTransform Chebyshev ArithmeticFunction.vonMangoldt
  Convolution ComplexConjugate SchwartzMap ContDiff

noncomputable def decay (s : ℂ) (x : ℝ) := Complex.exp (-s * x)
noncomputable def psiError (x : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun x ↦ ψ (Real.exp x) / Real.exp x - 1) x
noncomputable def chebC : ℝ := Real.log 4 + 4 + 1
noncomputable def lapB (s : ℂ) := (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1 (1 + s) - 1) / (1 + s)
noncomputable def freq (r : ℝ) : ℂ := (↑(2 * Real.pi * r) : ℂ) * I

lemma norm_decay (s : ℂ) (x : ℝ) : ‖decay s x‖ = Real.exp (-s.re * x) := by simp [decay, Complex.norm_exp, Complex.mul_re]
lemma decay_add (s t : ℂ) (x : ℝ) : decay (s + t) x = decay s x * decay t x := by rw [decay, neg_add, add_mul, Complex.exp_add]; rfl
lemma psiError_meas : Measurable psiError :=
  ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div Real.continuous_exp.measurable |>.sub measurable_const).indicator measurableSet_Ioi

lemma psiError_bound (x : ℝ) : ‖psiError x‖ ≤ chebC := by
  have hC : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [psiError, indicator_of_mem hx, Real.norm_eq_abs, abs_le]
    have := div_nonneg (Chebyshev.psi_nonneg (Real.exp x)) (Real.exp_pos x).le
    have := (div_le_iff₀ (Real.exp_pos x)).2 (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le)
    unfold chebC; constructor <;> linarith
  · rw [psiError, indicator_of_notMem hx, norm_zero]; unfold chebC; linarith

lemma fourier_real (f : ℝ → ℂ) (r : ℝ) : 𝓕 f r = ∫ x, decay (freq r) x * f x := by
  rw [Real.fourier_eq']; simp only [Real.inner_apply, smul_eq_mul, decay, freq]
  congr with x; congr 2; push_cast; ring

lemma lapB_cont : ContinuousOn lapB {s | 0 ≤ s.re} := by
  have hc : Continuous (fun s : ℂ ↦ 1 + s) := by fun_prop
  exact (((ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (q := 1) 1).comp hc.continuousOn
    fun s hs => by simpa [add_re] using hs).sub continuousOn_const).div hc.continuousOn
    fun s hs => Complex.ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith [show 0 ≤ s.re from hs])

lemma psi_laplace {s : ℂ} (hs : 0 < s.re) : (∫ x, (psiError x : ℂ) * decay s x) = lapB s := by
  have hσ : 1 < (1 + s).re := by simpa [add_re] using hs
  have hne : 1 + s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hσ)
  have hsne : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hsint : IntegrableOn (decay s) (Ioi 0) := integrableOn_exp_mul_complex_Ioi (by simpa using neg_lt_zero.2 hs) 0
  have hψint : IntegrableOn (fun x ↦ ((ψ (Real.exp x) / Real.exp x : ℝ) : ℂ) * decay s x) (Ioi 0) :=
    (hsint.norm.const_mul (Real.log 4 + 4)).mono'
      (((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div Real.continuous_exp.measurable).complex_ofReal.mul
        (by unfold decay; fun_prop) |>.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr; exact (div_le_iff₀ (Real.exp_pos x)).2 (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le))
  have htr : (∫ x in Ioi (0 : ℝ), ((ψ (Real.exp x) / Real.exp x : ℝ) : ℂ) * decay s x) =
      ∫ y in Ioi (1 : ℝ), (ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) := by
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero x)),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, decay,
      show (x : ℂ) * -(1 + s + 1) = -s * x + -(x : ℂ) + -(x : ℂ) by ring, Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  have hpsi (x : ℝ) : ψ x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n := by
    rw [Chebyshev.psi_eq_sum_Icc, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp)]; simp
  have hbigO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, Λ k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    simp only [Real.rpow_one]
    refine IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have he := hpsi n; rw [Nat.floor_natCast] at he; rw [← he]
    simpa only [Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg n)] using
      Chebyshev.psi_le_const_mul_self (x := n) (Nat.cast_nonneg n)
  have hL : LSeries (fun n ↦ (Λ n : ℂ)) (1 + s) = (1 + s) * ∫ y in Ioi (1 : ℝ), (ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) := by
    simpa only [← Complex.ofReal_sum, ← hpsi] using
      LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) (r := 1) zero_le_one hσ hbigO fun _ => ArithmeticFunction.vonMangoldt_nonneg
  have hres : ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1 (1 + s) = LSeries (fun n ↦ (Λ n : ℂ)) (1 + s) - 1 / s := by
    rw [ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hσ]
    simp only [Nat.totient_one, Nat.cast_one, inv_one, add_sub_cancel_left, sub_left_inj]
    congr 1; funext n; simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 1]
  calc _ = ∫ x in Ioi (0 : ℝ), (((ψ (Real.exp x) / Real.exp x : ℝ) : ℂ) - 1) * decay s x := by
        rw [← integral_indicator measurableSet_Ioi]; congr with x; simp only [psiError]; by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
    _ = LSeries (fun n ↦ (Λ n : ℂ)) (1 + s) / (1 + s) - 1 / s := by
        simp_rw [sub_mul, one_mul]
        rw [integral_sub hψint hsint, show ∫ x in Ioi (0 : ℝ), decay s x = 1 / s by
          unfold decay; rw [integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.2 hs)]; simp, htr, hL, mul_div_cancel_left₀ _ hne]
    _ = _ := by rw [lapB, hres]; field_simp [hsne, hne]; ring

lemma smoothed_decay (g : ℝ → ℂ) (hg : Integrable g) (hgc : HasCompactSupport g) (hfg : Integrable (𝓕 g)) :
    Tendsto (fun x ↦ ∫ y, (psiError y : ℂ) * 𝓕 g (y - x)) atTop (𝓝 0) := by
  let bdy (r : ℝ) : ℂ := lapB (freq r) * g r
  have eq (x : ℝ) : (∫ y, (psiError y : ℂ) * 𝓕 g (y - x)) = 𝓕 bdy (-x) := by
    let modg (r : ℝ) : ℂ := decay (freq (-x)) r * g r
    have hmodg : Integrable modg := hg.bdd_mul (c := 1) (by unfold decay; fun_prop) (Eventually.of_forall fun r => by simp [norm_decay, freq, Complex.mul_re])
    have hpos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
    have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hfr (r σ : ℝ) : ((σ : ℂ) + freq r).re = σ := by simp [add_re, freq, Complex.mul_re]
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hgc.isCompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport g)).exists_bound_of_continuousOn
      (lapB_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add ((by unfold freq; fun_prop : Continuous freq).comp continuous_snd)).continuousOn
        fun p hp => by simpa [hfr] using hp.1.1)
    have time : Tendsto (fun σ : ℝ ↦ ∫ y, ((psiError y : ℂ) * decay σ y) * 𝓕 g (y - x)) (𝓝[>] 0) (𝓝 (∫ y, (psiError y : ℂ) * 𝓕 g (y - x))) := by
      have htrans : Integrable fun y ↦ 𝓕 g (y - x) := by simpa only [sub_eq_add_neg] using hfg.comp_add_right (-x)
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ chebC * ‖𝓕 g (y - x)‖)
        (Eventually.of_forall fun σ => (psiError_meas.complex_ofReal.mul (by unfold decay; fun_prop : Continuous (decay σ)).measurable |>.aestronglyMeasurable).mul htrans.aestronglyMeasurable)
        (hpos.mono fun σ hσ => Eventually.of_forall fun y => by
          by_cases hy : 0 < y
          · rw [norm_mul, norm_mul, norm_decay, Complex.norm_real, ofReal_re]
            gcongr; exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))).trans (psiError_bound y)
          · rw [psiError, indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy), Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
            have : 0 ≤ chebC := by unfold chebC; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
            exact mul_nonneg this (norm_nonneg _))
        (htrans.norm.const_mul chebC)
        (Eventually.of_forall fun y => by simpa [decay] using ((by unfold decay; fun_prop : Continuous fun σ : ℝ ↦ ((psiError y : ℂ) * decay σ y) * 𝓕 g (y - x)).tendsto 0).mono_left nhdsWithin_le_nhds)
    have spectral : Tendsto (fun σ : ℝ ↦ ∫ r, lapB ((σ : ℂ) + freq r) * modg r) (𝓝[>] 0) (𝓝 (𝓕 bdy (-x))) := by
      rw [fourier_real]
      simp_rw [show ∀ r, decay (freq (-x)) r * bdy r = lapB (freq r) * modg r by intro r; simp only [bdy, modg]; ring]
      refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ C * ‖modg r‖)
        (hpos.mono fun σ hσ => (lapB_cont.comp_continuous (continuous_const.add (by unfold freq; fun_prop)) fun r => by change 0 ≤ ((σ : ℂ) + freq r).re; rw [hfr]; exact hσ.le).aestronglyMeasurable.mul hmodg.aestronglyMeasurable)
        ((hpos.and hsmall).mono fun σ hσ => Eventually.of_forall fun r => by
          by_cases hr : g r = 0
          · simp [modg, hr]
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC (σ, r) ⟨⟨hσ.1.le, hσ.2.le⟩, subset_closure hr⟩) (norm_nonneg _))
        (hmodg.norm.const_mul C)
        (Eventually.of_forall fun r => by
          have hr : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + freq r) (𝓝[>] 0) (𝓝[{s : ℂ | 0 ≤ s.re}] (freq r)) :=
            tendsto_nhdsWithin_iff.2 ⟨by simpa using ((Complex.continuous_ofReal.tendsto 0).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
              hpos.mono fun σ hσ => by change 0 ≤ ((σ : ℂ) + freq r).re; simpa [hfr] using hσ.le⟩
          exact ((lapB_cont (freq r) (by simp [freq, Complex.mul_re])).tendsto.comp hr).mul_const _)
    refine tendsto_nhds_unique (time.congr' ?_) spectral
    filter_upwards [hpos] with σ hσ
    have hd : Integrable fun y ↦ (psiError y : ℂ) * decay σ y :=
      ((integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hσ) 0).const_mul chebC)).mono'
        (psiError_meas.complex_ofReal.mul (by unfold decay; fun_prop : Continuous (decay σ)).measurable).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          by_cases hy : y ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hy, norm_mul, norm_decay, Complex.norm_real, ofReal_re]; gcongr; exact psiError_bound y
          · rw [indicator_of_notMem hy, psiError, indicator_of_notMem hy, Complex.ofReal_zero, zero_mul, norm_zero])
    have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hd hmodg
    rw [flip_innerₗ] at flip
    change (∫ r, 𝓕 (fun y ↦ (psiError y : ℂ) * decay σ y) r * modg r) = ∫ y, ((psiError y : ℂ) * decay σ y) * 𝓕 modg y at flip
    have hdf (r : ℝ) : 𝓕 (fun y ↦ (psiError y : ℂ) * decay σ y) r = lapB ((σ : ℂ) + freq r) := by
      rw [fourier_real, ← psi_laplace (s := (σ : ℂ) + freq r) (by simpa [hfr] using hσ)]; simp_rw [decay_add]; congr with y; ring
    have hfm (y : ℝ) : 𝓕 modg y = 𝓕 g (y - x) := by
      rw [fourier_real, fourier_real]; congr with r
      rw [sub_eq_add_neg y x, show freq (y + -x) = freq y + freq (-x) by unfold freq; push_cast; ring, decay_add, mul_assoc]
    simp_rw [hdf, hfm] at flip; exact flip.symm
  simp_rw [eq]
  exact (Real.zero_at_infty_fourier bdy).comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

lemma theta_eventually_ge (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ θ x := by
  have hpsi_ev (ε' : ℝ) (hε' : 0 < ε') : ∀ᶠ t in atTop, -ε' ≤ psiError t := by
    let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let b (x : ℝ) : ℂ := (bump x : ℝ); let b' (x : ℝ) : ℂ := conj (b (-x))
    have hbc : HasCompactSupport b := bump.hasCompactSupport.comp_left Complex.ofReal_zero
    have hbc' : HasCompactSupport b' := (hbc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)
    have hbd : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp bump.contDiff
    have hb : Integrable b := hbd.continuous.integrable_of_hasCompactSupport hbc
    have hb' : Integrable b' := (Complex.continuous_conj.comp (hbd.continuous.comp continuous_neg)).integrable_of_hasCompactSupport hbc'
    let G : 𝓢(ℝ, ℂ) := 𝓕 (hbc.toSchwartzMap hbd); have hG : (G : ℝ → ℂ) = 𝓕 b := SchwartzMap.fourier_coe _
    let K (y : ℝ) : ℝ := ‖G y‖ ^ 2
    have hKi : Integrable K := (G.integrable.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 G)).mono'
      (G.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
        exact mul_le_mul_of_nonneg_right (G.norm_le_seminorm ℂ y) (norm_nonneg _))
    have hK0 : K 0 ≠ 0 := by
      have hi : 0 < ∫ y : ℝ, (bump y : ℝ) := bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        bump.hasCompactSupport (fun _ => bump.nonneg) (show bump 0 ≠ 0 by rw [bump.one_of_mem_closedBall (by simp [bump])]; norm_num)
      have he : G 0 = Complex.ofReal (∫ y : ℝ, (bump y : ℝ)) := by rw [hG, fourier_real]; simp [freq, decay, b, integral_complex_ofReal]
      change ‖G 0‖ ^ 2 ≠ 0; rw [he, Complex.norm_real, Real.norm_of_nonneg hi.le]; exact pow_ne_zero _ hi.ne'
    let g := b ⋆[ContinuousLinearMap.mul ℂ ℂ] b'
    have hK (y : ℝ) : 𝓕 g y = (K y : ℂ) := by
      have hrc : 𝓕 b' y = conj (𝓕 b y) := by
        rw [fourier_real, fourier_real, ← integral_conj, ← integral_neg_eq_self fun x => decay (freq y) x * conj (b (-x))]
        congr with x; rw [neg_neg, map_mul]; congr 1; simp [decay, freq, ← Complex.exp_conj, map_ofNat]
      rw [Real.fourier_mul_convolution_eq hb hb', hrc, Complex.mul_conj, ← Complex.sq_norm]
      exact congrArg (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) (congrFun hG y).symm
    let M := ∫ y, K y
    have hM : 0 < M := integral_pos_of_integrable_nonneg_nonzero (G.continuous.norm.pow 2) hKi (fun _ => sq_nonneg _) hK0
    have hC : 0 < chebC := by unfold chebC; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hkt : Tendsto (fun R : ℝ ↦ ∫ y in (Icc (-R) R)ᶜ, K y) atTop (𝓝 0) := by
      have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) (fun _ _ h => Icc_subset_Icc (neg_le_neg h) h) hKi.integrableOn
      rw [show (⋃ R : ℝ, Icc (-R) R) = Set.univ by ext y; simp; exact ⟨|y|, neg_abs_le _, le_abs_self _⟩, setIntegral_univ] at ht
      simp_rw [fun R : ℝ => eq_sub_of_add_eq' (integral_add_compl (s := Icc (-R) R) measurableSet_Icc hKi)]
      simpa [M] using ht.const_sub M
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hkt.eventually_lt_const (div_pos (by linarith [mul_pos hε' hM]) (by linarith) : 0 < (ε' * M / 4) / (chebC + ε' / 2)))
    let R' := max R 0; have htail := hR R' (le_max_left _ _)
    let d := Real.log (1 + ε' / 2); have hd : 0 < d := Real.log_pos (by linarith); have hde : Real.exp d = 1 + ε' / 2 := Real.exp_log (by linarith)
    let a := 2 * (R' + 1) / d; have ha : 0 < a := by dsimp [a, R']; positivity
    have had : d / 2 * a = R' + 1 := by dsimp [a]; field_simp [hd.ne']
    have hsc : Tendsto (fun x ↦ ∫ y, psiError (x + y / a) * K y) atTop (𝓝 0) := by
      let g' (r : ℝ) : ℂ := g (r / a)
      have he (y : ℝ) : 𝓕 g' y = (a : ℂ) * (K (a * y) : ℂ) := by
        rw [← hK, fourier_real, fourier_real]
        calc _ = ∫ r, decay (freq (a * y)) (r / a) * g (r / a) := by
              congr with r; congr 1; unfold decay freq; congr 1; push_cast; field_simp [ha.ne']
          _ = _ := by rw [Measure.integral_comp_div fun r => decay (freq (a * y)) r * g r, abs_of_pos ha, Complex.real_smul]
      have hgc' : HasCompactSupport g' := by
        let e : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
        rw [show g' = g ∘ e by funext r; change g (r / a) = g (a⁻¹ * r); rw [div_eq_inv_mul]]
        exact (hbc.convolution _ hbc').comp_homeomorph e
      have ht := smoothed_decay g' ((hb.integrable_convolution _ hb').comp_div ha.ne') hgc'
        (by rw [funext he]; exact ((hKi.comp_mul_left' ha.ne').ofReal (𝕜 := ℂ)).const_mul _)
      have heq (x : ℝ) : (∫ y, (psiError y : ℂ) * 𝓕 g' (y - x)) = Complex.ofReal (∫ y, psiError (x + y / a) * K y) := by
        simp_rw [he, ← Complex.ofReal_mul, integral_complex_ofReal]; congr 1
        let F (y : ℝ) := psiError (x + y / a) * K y
        calc (∫ y, psiError y * (a * K (a * (y - x)))) = ∫ y, a * F (a * (y - x)) := by
              congr with y; have hh : x + a * (y - x) / a = y := by field_simp; ring
              simp only [F, hh]; ring
          _ = ∫ y, a * F (a * y) := integral_sub_right_eq_self (fun y => a * F (a * y)) x
          _ = ∫ y, F y := by rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.2 ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      simp_rw [heq] at ht; exact tendsto_ofReal_iff.1 (by simpa only [Complex.ofReal_zero] using ht)
    have hav : ∀ᶠ t : ℝ in atTop, -(ε' * M / 4) < ∫ y, psiError (t - d / 2 + y / a) * K y := by
      simpa only [Function.comp_apply, id_eq, sub_eq_add_neg, neg_div] using
        ((hsc.comp (tendsto_atTop_add_const_right atTop (-d / 2) tendsto_id)).eventually_const_lt (neg_neg_of_pos (by linarith [mul_pos hε' hM] : 0 < ε' * M / 4)))
    filter_upwards [eventually_gt_atTop d, hav] with t ht' hmean
    by_contra! hbad
    let S := Icc (-R') R'
    have hleft (y : ℝ) (hy : y ∈ S) : psiError (t - d / 2 + y / a) ≤ -(ε' / 2) := by
      have hl : -(d / 2) ≤ y / a := (le_div_iff₀ ha).2 (by rw [neg_mul, had]; linarith [hy.1])
      have hu : y / a ≤ d / 2 := (div_le_iff₀ ha).2 (by rw [had]; linarith [hy.2])
      have hz : 0 < t - d / 2 + y / a := by linarith
      have hzt : t - d / 2 + y / a ≤ t := by linarith
      rw [psiError, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from hz.trans_le hzt)] at hbad
      rw [psiError, indicator_of_mem (show t - d / 2 + y / a ∈ Ioi (0 : ℝ) from hz)]
      have hx : Real.exp (t - (t - d / 2 + y / a)) ≤ 1 + ε' / 2 := hde ▸ Real.exp_le_exp.2 (by linarith)
      calc ψ (Real.exp (t - d / 2 + y / a)) / Real.exp (t - d / 2 + y / a) - 1
          ≤ (ψ (Real.exp t) / Real.exp t) * Real.exp (t - (t - d / 2 + y / a)) - 1 := by
            rw [Real.exp_sub, div_mul_div_cancel₀ (Real.exp_ne_zero t)]
            exact sub_le_sub_right (div_le_div_of_nonneg_right (Chebyshev.psi_mono (Real.exp_le_exp.2 hzt)) (Real.exp_pos _).le) _
        _ ≤ (1 - ε') * (1 + ε' / 2) - 1 := sub_le_sub_right ((mul_le_mul_of_nonneg_left hx (div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) _
        _ ≤ -(ε' / 2) := by nlinarith [sq_nonneg ε']
    have htailInt : Integrable (Sᶜ.indicator K) := hKi.indicator measurableSet_Icc.compl
    have hcmp := integral_mono (hKi.bdd_mul (psiError_meas.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun _ => psiError_bound _))
      ((hKi.const_mul (-(ε' / 2))).add (htailInt.const_mul (chebC + ε' / 2)))
      fun y => show psiError (t - d / 2 + y / a) * K y ≤ -(ε' / 2) * K y + (chebC + ε' / 2) * (Sᶜ.indicator K) y from by
        by_cases hy : y ∈ S
        · rw [indicator_of_notMem (by simpa using hy), mul_zero, add_zero]; exact mul_le_mul_of_nonneg_right (hleft y hy) (sq_nonneg _)
        · rw [indicator_of_mem hy, ← add_mul, show -(ε' / 2) + (chebC + ε' / 2) = chebC by ring]
          exact mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans (psiError_bound _)) (sq_nonneg _)
    rw [integral_add' (hKi.const_mul _) (htailInt.const_mul _), integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc.compl] at hcmp
    have hsmall : (∫ y in Sᶜ, K y) * (chebC + ε' / 2) < ε' * M / 4 := (lt_div_iff₀ (by positivity)).1 htail
    change ∫ y, psiError (t - d / 2 + y / a) * K y ≤ -(ε' / 2) * M + (chebC + ε' / 2) * ∫ y in Sᶜ, K y at hcmp
    nlinarith only [hcmp, hmean, hsmall]
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun x : ℝ ↦ C * (Real.sqrt x / x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' <|
        (eventually_gt_atTop (0 : ℝ)).mono fun x hx => by dsimp only; rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hx.ne', show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    simpa using h1.const_mul C
  filter_upwards [Real.tendsto_log_atTop.eventually (hpsi_ev (ε / 2) (half_pos hε)),
    ht.eventually_lt_const (half_pos hε), eventually_gt_atTop (1 : ℝ)] with x hp hl hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  change -(ε / 2) ≤ psiError (Real.log x) at hp
  rw [psiError, indicator_of_mem (show Real.log x ∈ Ioi (0 : ℝ) from Real.log_pos hx), Real.exp_log hx0] at hp
  have h1 : (1 - ε / 2) * x ≤ ψ x := (le_div_iff₀ hx0).1 (by linarith)
  have h2 : ψ x - θ x ≤ ε / 2 * x := (hC x).trans ((div_lt_iff₀ hx0).1 (by simpa only [mul_div_assoc] using hl)).le
  linarith

end OMA.E200

open OMA.E200 Asymptotics Filter Real Finset

theorem OMA.solution : type_of% @Erdos200.erdos_200.variants.upper := by
  let L := Erdos200.longestPrimeArithmeticProgressions
  have attained {n} (hn : 0 < L n) : ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength (L n) ∧ ∀ m ∈ s, m.Prime := by
    let S := {k : ℕ | ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength k ∧ ∀ m ∈ s, m.Prime}
    exact Nat.sSup_mem (s := S) ⟨0, ∅, Set.empty_subset _, by simp, by simp⟩ (by_contra fun h => by change 0 < sSup S at hn; rw [Nat.sSup_of_not_bddAbove h] at hn; omega)
  have start {s : Set ℕ} {k : ℕ} (hk : 0 < k) (hap : s.IsAPOfLength k) : ∃ a d : ℕ, a ∈ s ∧ (∀ i < k, a + i * d ∈ s) ∧ (2 ≤ k → 0 < d) := by
    obtain ⟨a, d, hc, he⟩ := hap
    have hm (i : ℕ) (hi : i < k) : a + i * d ∈ s := by rw [he]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    refine ⟨a, d, by simpa using hm 0 hk, hm, fun h2 => by
      by_contra! hd
      have hd' := Nat.eq_zero_of_le_zero hd
      have single : s = {a} := Set.ext fun x => ⟨fun hx => by rw [he] at hx; rcases hx with ⟨_, _, rfl⟩; simp [hd'], fun h => by rw [Set.mem_singleton_iff.1 h]; simpa using hm 0 hk⟩
      change s.encard = k at hc; rw [single, Set.encard_singleton] at hc
      have : (1 : ℕ) = k := by exact_mod_cast hc
      omega⟩
  have theta_bound (n : ℕ) (hbig : 2 ≤ L n) : Chebyshev.theta ((L n - 1 : ℕ) : ℝ) ≤ log n := by
    let k := L n; have hk : 2 ≤ k := hbig
    obtain ⟨s, hs, hap, hprime⟩ := attained (by omega : 0 < L n); obtain ⟨a, d, ha, hm, hd⟩ := start (by omega : 0 < k) hap
    have hd0 := hd hbig; have hpa := hprime a ha
    have hka : k ≤ a := by
      by_contra! h; rcases (Nat.dvd_prime (hprime _ (hm a h))).1 (dvd_add dvd_rfl (dvd_mul_right ..)) with h1 | h1
      · exact hpa.ne_one h1
      · nlinarith [Nat.mul_pos hpa.pos hd0]
    have hpdiv : primorial (k - 1) ∣ d := Finset.prod_dvd_of_isRelPrime
      (fun p hp q hq hne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (mem_filter.1 hp).2 (mem_filter.1 hq).2).2 hne))
      fun p hp => by
        obtain ⟨hl, pp⟩ := mem_filter.1 hp; have hlt : p < k := by have := mem_range.1 hl; omega
        by_contra h; let _ : Fact p.Prime := ⟨pp⟩
        have hd' : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).1 h
        let z : ZMod p := -(a : ZMod p) / d
        have hh : p ∣ a + z.val * d := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
          dsimp [z]; rw [div_mul_cancel₀ _ hd', add_neg_cancel]
        rcases (Nat.dvd_prime (hprime _ (hm z.val (z.val_lt.trans hlt)))).1 hh with h1 | h1
        · exact pp.ne_one h1
        · omega
    have H : primorial (k - 1) ≤ n := (Nat.le_of_dvd hd0 hpdiv).trans ((show d ≤ a + 1 * d by omega).trans (hs (hm 1 (by omega))).2)
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    exact Real.log_le_log (by exact_mod_cast primorial_pos (k - 1)) (by exact_mod_cast H)
  let o (n : ℕ) := max 0 ((L n : ℝ) / log n - 1)
  refine ⟨o, IsLittleO.of_bound fun ε hε => ?_, fun n => ?_⟩
  · let δ := ε / (2 * (1 + ε))
    obtain ⟨X, hX⟩ := eventually_atTop.1 (theta_eventually_ge δ (by dsimp [δ]; positivity))
    let Y := max (max X (2 / ε)) 1
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (Y + 2), eventually_ge_atTop 2] with n hn h2
    change Y + 2 ≤ log n at hn
    have hlog : 0 < log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hbound : (L n : ℝ) ≤ (1 + ε) * log n := by
      have hY : 1 ≤ Y := le_max_right ..
      by_cases hlarge : Y + 1 ≤ (L n : ℝ)
      · have hL : 2 ≤ L n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ L n)
        let u := ((L n - 1 : ℕ) : ℝ)
        have hu : u = (L n : ℝ) - 1 := by dsimp [u]; rw [Nat.cast_sub (by omega)]; simp
        have ht := hX u (by linarith [show X ≤ Y from (le_max_left ..).trans (le_max_left ..)])
        have huε : 2 / ε ≤ u := by linarith [show 2 / ε ≤ Y from (le_max_right ..).trans (le_max_left ..)]
        have hl : Chebyshev.theta u ≤ log n := theta_bound n hL
        have hδeq : δ * (1 + ε) = ε / 2 := by dsimp [δ]; field_simp
        have hmul := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ 1 + ε)
        have hh := (div_le_iff₀ hε).1 huε
        nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ 1 + ε), congrArg (· * u) hδeq]
      · nlinarith [mul_nonneg hε.le hlog.le]
    have he : (L n : ℝ) / log n ≤ 1 + ε := (div_le_iff₀ hlog).2 hbound
    simpa [o, Real.norm_eq_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)] using max_le hε.le (by linarith : (L n : ℝ) / log n - 1 ≤ ε)
  · by_cases hn : 2 ≤ n
    · have hlog : 0 < log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hh := le_max_right 0 ((L n : ℝ) / log n - 1)
      exact (div_le_iff₀ hlog).1 (by dsimp [o]; linarith)
    · have hz : L n = 0 := by
        by_contra! h; obtain ⟨s, hs, ha, hp⟩ := attained (Nat.pos_of_ne_zero h)
        obtain ⟨a, _, hmem, _⟩ := start (Nat.pos_of_ne_zero h) ha
        have := (hp a hmem).two_le; have := (hs hmem).2; omega
      interval_cases n <;> simp [L] at hz ⊢ <;> exact hz
