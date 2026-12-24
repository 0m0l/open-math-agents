import FormalConjectures.ErdosProblems.«1204»

open Filter MeasureTheory Set Real FourierTransform Asymptotics
open Complex hiding log exp sqrt
open scoped Topology ContDiff FourierTransform Chebyshev ArithmeticFunction.vonMangoldt
open scoped ComplexConjugate Convolution SchwartzMap

noncomputable section

private def rat (x : ℝ) : ℝ := ψ (exp x) / exp x
private def err : ℝ → ℝ := (Ioi 0).indicator fun x ↦ rat x - 1
private def reg (s : ℂ) : ℂ := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1 s
private def bnd (s : ℂ) : ℂ := (reg (s + 1) - 1) / (s + 1)
private def dmp (σ x : ℝ) : ℂ := (err x : ℂ) * (exp (-σ * x) : ℝ)
private def phs (x y : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * y) * I)

private lemma rat_meas : Measurable rat :=
  (Chebyshev.psi_mono.measurable.comp continuous_exp.measurable).div continuous_exp.measurable

private lemma err_bd (x : ℝ) : ‖err x‖ ≤ log 4 + 5 := by
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  by_cases hx : 0 < x
  · rw [err, indicator_of_mem (show x ∈ Ioi 0 from hx), Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ rat x := by unfold rat; positivity
    have h1 : rat x ≤ log 4 + 4 := (div_le_iff₀ (exp_pos x)).2 (Chebyshev.psi_le_const_mul_self (exp_nonneg x))
    constructor <;> linarith
  · rw [err, indicator_of_notMem (show x ∉ Ioi 0 from hx), norm_zero]; linarith

private lemma lap_eq {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), ((rat t - 1 : ℝ) : ℂ) * Complex.exp (-s * t)) = bnd s := by
  have he := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) 0
  have hr : IntegrableOn (fun t ↦ (rat t : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
    he.bdd_mul (Complex.continuous_ofReal.measurable.comp rat_meas).aestronglyMeasurable
      (.of_forall fun t ↦ by
        have h0 : 0 ≤ rat t := by unfold rat; positivity
        have h1 : rat t ≤ log 4 + 4 := (div_le_iff₀ (exp_pos t)).2 (Chebyshev.psi_le_const_mul_self (exp_nonneg t))
        simpa [Complex.norm_real, abs_of_nonneg h0] using h1)
  have hsm : 1 < (s + 1).re := by simpa [add_re] using hs
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hs1 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hsm)
  have vms (x : ℝ) : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k) = ψ x := rfl
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    simp only [rpow_one]
    refine isBigO_iff.mpr ⟨log 4 + 4, .of_forall fun n ↦ ?_⟩
    have hn : (∑ k ∈ Finset.Icc 1 n, Λ k) = ψ (n : ℝ) := by simpa using vms n
    rw [hn, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg (Chebyshev.psi_nonneg _)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hM : LSeries (fun n ↦ (Λ n : ℂ)) (s + 1) = (s + 1) * ∫ x in Ioi (1 : ℝ), (ψ x : ℂ) * (x : ℂ) ^ (-((s + 1) + 1)) := by
    simpa only [← Complex.ofReal_sum, vms] using
      LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) zero_le_one hsm hO (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi] at hM
  have hrw (t : ℝ) : exp t • ((ψ (exp t) : ℂ) * (exp t : ℂ) ^ (-((s + 1) + 1))) = (rat t : ℂ) * Complex.exp (-s * t) := by
    rw [rat, Complex.ofReal_div, real_smul, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (exp_pos t).ne'),
      ← ofReal_log (exp_nonneg t), Real.log_exp, ofReal_exp,
      show (t : ℂ) * (-((s + 1) + 1)) = -s * t + -(t : ℂ) + -(t : ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  simp only [hrw] at hM
  have hreg : reg (s + 1) = LSeries (fun n ↦ (Λ n : ℂ)) (s + 1) - 1 / s := by
    rw [reg, ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hsm]
    dsimp only; rw [add_sub_cancel_right]
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr; intro n _; simp [Subsingleton.eq_one (n : ZMod 1)]
  push_cast; simp_rw [sub_mul, one_mul]
  rw [integral_sub hr he, integral_exp_mul_complex_Ioi (a := -s) (by simpa), bnd, hreg]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg]
  rw [hM]; field_simp; ring

private lemma sm_decay {φ : ℝ → ℂ} (hφ : Continuous φ) (hcs : HasCompactSupport φ)
    (hft : Integrable (𝓕 φ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ ∫ y, (err y : ℂ) * 𝓕 φ (a * (y - x))) atTop (𝓝 0) := by
  have hbnd : ContinuousOn bnd {s | 0 ≤ s.re} :=
    (((ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux 1).comp
      (continuous_id.add continuous_const).continuousOn fun s hs ↦ by simpa [add_re] using (show 0 ≤ s.re from hs)).sub
      continuousOn_const).div (continuous_id.add continuous_const).continuousOn
      fun s hs ↦ Complex.ne_zero_of_re_pos (by simp only [add_re, one_re]; exact add_pos_of_nonneg_of_pos hs zero_lt_one)
  let G (σ w : ℝ) := bnd ((σ : ℂ) + (2 * π * (a * w) : ℝ) * I)
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ici 0 ×ˢ univ) :=
    hbnd.comp (by fun_prop) fun p hp ↦ by simpa [G, add_re, mul_re] using (mem_prod.mp hp).1
  have htop := (Real.zero_at_infty_fourier fun w ↦ G 0 w * φ w).comp
    ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)).mono_right atBot_le_cocompact)
  have hem : Measurable err := (rat_meas.sub measurable_const).indicator measurableSet_Ioi
  have hdm (σ : ℝ) : Measurable (dmp σ) := (Complex.continuous_ofReal.measurable.comp hem).mul (by fun_prop)
  refine htop.congr fun x ↦ ?_
  have hr : ContinuousOn (fun σ ↦ ∫ w, phs w (-(a * x)) * (G σ w * φ w)) (Ici 0) :=
    continuousOn_integral_of_compact_support hcs.isCompact
      ((by unfold phs; fun_prop : Continuous fun p : ℝ × ℝ ↦ phs p.2 (-(a * x))).continuousOn.mul
        (hG.mul (hφ.comp continuous_snd).continuousOn))
      fun _ _ _ hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw]
  have hi := (hft.comp_mul_left' ha.ne').comp_sub_right x
  have hl : Tendsto (fun σ : ℝ ↦ ∫ y, dmp σ y * 𝓕 φ (a * (y - x))) (𝓝[>] 0)
      (𝓝 (∫ y, (err y : ℂ) * 𝓕 φ (a * (y - x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (log 4 + 5) * ‖𝓕 φ (a * (y - x))‖)
      (.of_forall fun σ ↦ (hdm σ).aestronglyMeasurable.mul hi.1) ?_ (hi.norm.const_mul _)
      (.of_forall fun y ↦ by
        have hc : Continuous (fun σ ↦ dmp σ y * 𝓕 φ (a * (y - x))) := by unfold dmp; fun_prop
        simpa [dmp] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    refine eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ .of_forall fun y ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hy : 0 < y
    · rw [dmp, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) hy.le))).trans (err_bd y)
    · simp [dmp, err, indicator_of_notMem (show y ∉ Ioi 0 from hy)]; positivity
  have heq {σ : ℝ} (hσ : 0 < σ) : (∫ y, dmp σ y * 𝓕 φ (a * (y - x))) = ∫ w, phs w (-(a * x)) * (G σ w * φ w) := by
    have hdi : Integrable (dmp σ) :=
      ((integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_mul_Ioi (a := -σ) (neg_neg_of_pos hσ) 0).const_mul (log 4 + 5))).mono'
        (hdm σ).aestronglyMeasurable (.of_forall fun t ↦ by
          by_cases ht : 0 < t
          · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), dmp, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
            exact mul_le_mul_of_nonneg_right (err_bd t) (exp_nonneg _)
          · simp [dmp, err, indicator_of_notMem (show t ∉ Ioi 0 from ht)])
    have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hcs
    have hF (w : ℝ) : 𝓕 (dmp σ) w = bnd ((σ : ℂ) + (2 * π * w : ℝ) * I) := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← lap_eq (by simp [add_re, mul_re, hσ]), ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : 0 < t
      · simp only [dmp, err, indicator_of_mem (show t ∈ Ioi 0 from ht), smul_eq_mul, ofReal_exp]
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      · simp [dmp, err, indicator_of_notMem (show t ∉ Ioi 0 from ht)]
    calc _ = ∫ y, ∫ w, phs w (a * (y - x)) * (dmp σ y * φ w) := by
          simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← integral_const_mul]
          congr with y; congr with w; unfold phs; ring
      _ = ∫ w, ∫ y, phs w (a * (y - x)) * (dmp σ y * φ w) :=
          integral_integral_swap ((hdi.norm.mul_prod hφi.norm).mono'
            ((by unfold phs; fun_prop : Continuous fun p : ℝ × ℝ ↦ phs p.2 (a * (p.1 - x))).aestronglyMeasurable.mul
              (hdi.1.comp_fst.mul hφi.1.comp_snd))
            (.of_forall fun ⟨_, _⟩ ↦ by simp [phs, Complex.norm_exp, mul_re]))
      _ = _ := by
          congr with w
          dsimp only [G]
          rw [← hF, Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const, ← integral_const_mul]
          congr with y
          have hp : phs w (a * (y - x)) = phs w (-(a * x)) * phs y (a * w) := by
            unfold phs; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hp]; simp only [smul_eq_mul, phs]; ring
  rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  exact (tendsto_nhds_unique_of_eventuallyEq hl
    ((hr 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall fun σ hσ ↦ heq hσ)).symm

set_option maxHeartbeats 800000 in
private lemma sm_kern : ∃ (φ : 𝓢(ℝ, ℂ)) (K : ℝ → ℝ), HasCompactSupport φ ∧ Integrable K ∧
    0 < (∫ u, K u) ∧ (∀ u, 0 ≤ K u) ∧ ∀ u, (𝓕 φ) u = (K u : ℂ) := by
  let bump : ContDiffBump (0 : ℝ) := default
  have hb : HasCompactSupport (ofRealCLM ∘ (bump : ℝ → ℝ)) := bump.hasCompactSupport.comp_left rfl
  let b := hb.toSchwartzMap (ofRealCLM.contDiff.comp bump.contDiff)
  let neg := LinearIsometryEquiv.neg ℝ (E := ℝ)
  let c := SchwartzMap.postcompCLM (conjCLE : ℂ →L[ℝ] ℂ) (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ neg.toContinuousLinearEquiv b)
  have hc : HasCompactSupport (c : ℝ → ℂ) := (hb.comp_homeomorph neg.toHomeomorph).comp_left (g := conjCLE) (by simp)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let φ := SchwartzMap.convolution B b c
  have hcs : HasCompactSupport (φ : ℝ → ℂ) := by
    rw [show (φ : ℝ → ℂ) = (b ⋆[B] c : ℝ → ℂ) from funext (SchwartzMap.convolution_apply B b c)]
    exact hb.convolution B hc
  have hF (u : ℝ) : (𝓕 c) u = conj ((𝓕 b) u) := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    change (∫ w, phs w u * c w) = conj (∫ w, phs w u * b w)
    rw [← integral_conj, ← integral_neg_eq_self fun w ↦ conj (phs w u * b w)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hp : phs w u = conj (phs (-w) u) := by rw [phs, phs, ← Complex.exp_conj]; congr 1; simp [mul_assoc, conj_ofNat]
    change phs w u * conj (b (-w)) = conj (phs (-w) u * b (-w))
    rw [hp, map_mul]
  let K (u : ℝ) := ‖(𝓕 b) u‖ ^ 2
  have hK (u : ℝ) : (𝓕 φ) u = (K u : ℂ) := by
    rw [SchwartzMap.fourier_convolution]; change (𝓕 b) u * (𝓕 c) u = (K u : ℂ); rw [hF, mul_conj, normSq_eq_norm_sq]
  have hi : Integrable K := by
    rw [show K = fun u ↦ ((𝓕 φ) u).re from funext fun u ↦ by rw [hK, ofReal_re]]
    exact reCLM.integrable_comp (𝓕 φ).integrable
  have hb0 : (𝓕 b) 0 ≠ 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    change (∫ w, (bump w : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact ofReal_ne_zero.mpr (bump.integral_pos (μ := volume)).ne'
  exact ⟨φ, K, hcs, hi, integral_pos_of_integrable_nonneg_nonzero ((𝓕 b).continuous.norm.pow 2) hi
    (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.2 hb0)), fun _ ↦ sq_nonneg _, hK⟩

private lemma theta_low {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ θ x := by
  have rlow {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∀ᶠ x : ℝ in atTop, 1 - δ ≤ rat x := by
    obtain ⟨φ, K, hcs, hi, hpos, hnn, hK⟩ := sm_kern
    let M := ∫ u, K u; let C := log 4 + 5; let d := log ((1 - δ / 2) / (1 - δ))
    have hden : 0 < 1 - δ := by linarith
    have hdiv : 1 < (1 - δ / 2) / (1 - δ) := (lt_div_iff₀ hden).2 (by linarith)
    have hd : 0 < d := log_pos hdiv
    have hde : exp d * (1 - δ) = 1 - δ / 2 := by rw [exp_log (zero_lt_one.trans hdiv), div_mul_cancel₀ _ hden.ne']
    have hC : 0 < C + δ / 2 := by dsimp [C]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    let tail (R : ℝ) := (Icc (-R) R)ᶜ
    have htail : Tendsto (fun R ↦ ∫ u in tail R, K u) atTop (𝓝 0) := by
      have himp : (⋂ R, tail R) = ∅ := by
        ext u; simp only [mem_iInter, tail, mem_compl_iff, mem_empty_iff_false]
        exact ⟨fun h ↦ h |u| ⟨neg_abs_le _, le_abs_self _⟩, False.elim⟩
      simpa only [himp, setIntegral_empty] using tendsto_setIntegral_of_antitone (f := K) (s := tail)
        (fun _ ↦ measurableSet_Icc.compl) (fun _ _ h ↦ compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg h) h)) ⟨0, hi.integrableOn⟩
    obtain ⟨R, hR, hsm⟩ := ((eventually_gt_atTop (0 : ℝ)).and (htail.eventually (gt_mem_nhds (show 0 < δ * M / (4 * (C + δ / 2)) by positivity)))).exists
    let a := 2 * R / d; have ha : 0 < a := by positivity
    have hda : d / 2 * a = R := by dsimp [a]; field_simp
    have hres : Tendsto (fun x : ℝ ↦ ∫ u, err (x + u / a) * K u) atTop (𝓝 0) := by
      refine tendsto_ofReal_iff.mp ?_
      simpa only [mul_zero, ofReal_zero] using ((sm_decay φ.continuous hcs (𝓕 φ).integrable ha).const_mul (a : ℂ)).congr fun x ↦ by
        rw [← integral_complex_ofReal]; simp_rw [Complex.ofReal_mul, ← hK]
        let g (y : ℝ) := (err y : ℂ) * (𝓕 φ) (a * (y - x))
        calc (a : ℂ) * ∫ y, g y = ∫ u : ℝ, g (u / a + x) := by
              simpa only [abs_of_pos ha, real_smul, integral_add_right_eq_self] using (Measure.integral_comp_div (fun y ↦ g (y + x)) a).symm
          _ = _ := by
              congr with u; change (err (u / a + x) : ℂ) * (𝓕 φ) (a * (u / a + x - x)) = _
              rw [add_sub_cancel_right, mul_div_cancel₀ _ ha.ne', add_comm (u / a) x]
    have hlim := hres.comp (tendsto_atTop_add_const_right _ (-d / 2) tendsto_id)
    filter_upwards [eventually_gt_atTop d, hlim.eventually (lt_mem_nhds (show -(δ * M / 4) < 0 from neg_neg_of_pos (by positivity)))] with t ht htend
    by_contra! hbad
    let z (u : ℝ) := t - d / 2 + u / a
    have hnear {u : ℝ} (hu : u ∈ Icc (-R) R) : err (z u) ≤ -(δ / 2) := by
      have hL : -(d / 2) ≤ u / a := (le_div_iff₀ ha).2 (by rw [neg_mul, hda]; exact hu.1)
      have hU : u / a ≤ d / 2 := (div_le_iff₀ ha).2 (by rw [hda]; exact hu.2)
      have hle : rat (z u) ≤ 1 - δ / 2 := calc
        _ ≤ ψ (exp t) / exp (z u) := div_le_div_of_nonneg_right (Chebyshev.psi_mono (exp_le_exp.mpr (by dsimp [z]; linarith))) (exp_nonneg _)
        _ = rat t * exp (t - z u) := by rw [rat, Real.exp_sub, div_mul_div_cancel₀ (exp_pos t).ne']
        _ ≤ (1 - δ) * exp d := mul_le_mul hbad.le (exp_le_exp.mpr (by dsimp [z]; linarith)) (exp_nonneg _) hden.le
        _ = _ := (mul_comm _ _).trans hde
      rw [err, indicator_of_mem (show z u ∈ Ioi (0 : ℝ) from show (0 : ℝ) < z u by dsimp [z]; linarith)]; linarith
    have hE : Integrable (fun u ↦ err (z u) * K u) :=
      hi.bdd_mul (((rat_meas.sub measurable_const).indicator measurableSet_Ioi).comp (by dsimp only [z]; fun_prop)).aestronglyMeasurable
        (.of_forall fun u ↦ err_bd (z u))
    have hInt : Integrable (fun u ↦ (err (z u) + δ / 2) * K u) := by
      simp_rw [add_mul]; exact hE.add (hi.const_mul _)
    have hI : Integrable ((tail R).indicator fun u ↦ (C + δ / 2) * K u) :=
      (integrable_indicator_iff measurableSet_Icc.compl).2 (hi.const_mul _).integrableOn
    have hle := integral_mono hInt hI fun u ↦ by
      by_cases hu : u ∈ Icc (-R) R
      · rw [indicator_of_notMem (show u ∉ tail R from not_not_intro hu)]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hnear hu]) (hnn u)
      · rw [indicator_of_mem (show u ∈ tail R from hu)]
        exact mul_le_mul_of_nonneg_right (add_le_add_left ((Real.le_norm_self _).trans (err_bd (z u))) _) (hnn u)
    rw [integral_indicator measurableSet_Icc.compl, integral_const_mul] at hle
    simp_rw [add_mul] at hle; rw [integral_add hE (hi.const_mul _), integral_const_mul, ← add_mul] at hle
    have hsm' := (lt_div_iff₀ (show 0 < 4 * (C + δ / 2) by positivity)).mp hsm
    change -(δ * M / 4) < ∫ u, err (t + -d / 2 + u / a) * K u at htend
    simp only [show t + -d / 2 = t - d / 2 by ring] at htend
    change (∫ u, err (z u) * K u) + δ / 2 * M ≤ (C + δ / 2) * ∫ u in tail R, K u at hle
    nlinarith
  have hs : sqrt =o[atTop] (id : ℝ → ℝ) := by
    rw [isLittleO_iff_tendsto fun x hx ↦ by simp at hx; simp [hx]]
    simpa only [Function.comp_def, id_eq, sqrt_div_self] using tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  filter_upwards [tendsto_log_atTop.eventually (rlow (half_pos hε) (by linarith)),
    (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).bound (half_pos hε), eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx
  have hl : (1 - ε / 2) * x ≤ ψ x := (le_div_iff₀ hx).mp (by simpa [rat, Real.exp_log hx] using h1)
  simp only [Pi.sub_apply, id_eq, Real.norm_of_nonneg hx.le] at h2
  linarith [Real.le_norm_self (ψ x - θ x)]

end

theorem OMA.solution : type_of% @Erdos1204.erdos_1204.variants.B_upper := by
  intro ε hε
  let e : ℝ := min (1 / 10) (ε / 10)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 10 := min_le_left _ _
  have heε : 10 * e ≤ ε := by linarith [min_le_right (1 / 10 : ℝ) (ε / 10)]
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (theta_low he (by linarith))
  have hX : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hX
  let C := Real.log 4 + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Real.log_nonneg (by norm_num)) zero_lt_one
  filter_upwards [hX.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one),
    hlog.eventually_ge_atTop (max (C / e) (max 4 Y)),
    hlog.eventually (Real.isLittleO_log_id_atTop.bound (half_pos he)),
    hX.eventually_ge_atTop (1 / e)] with n hπ hn hlogn hn'
  let L := Real.log (n : ℝ); let m := Nat.primeCounting n
  have hLCe : C / e ≤ L := (le_max_left _ _).trans hn
  have hL4 : 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hL : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := (div_pos zero_lt_one he).trans_le hn'
  have hTiny : 1 ≤ e * n := by simpa [mul_comm] using (div_le_iff₀ he).1 hn'
  have hm : (m : ℝ) ≤ e * n :=
    (show (m : ℝ) ≤ C * n / L by simpa [C, m, L] using hπ).trans ((div_le_iff₀ hL).2
      (by nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).1 hLCe) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  have hCorr : Real.log 4 + Real.log L ≤ e * L := by
    change ‖Real.log L‖ ≤ e / 2 * ‖L‖ at hlogn; rw [Real.norm_of_nonneg hL.le] at hlogn
    linarith [Real.le_norm_self (Real.log L), Real.log_le_log (by norm_num) hL4]
  let p (j : ℕ) := Nat.nth Nat.Prime (m + j)
  let S := (Finset.range n).map ⟨p, fun _ _ h ↦ Nat.add_left_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime h)⟩
  have hcard : S.card = n := by simp [S]
  have hS (q : ℕ) (hq : q ∈ S) : n < q ∧ q.Prime := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨(Nat.le_nth_count Nat.infinite_setOfPred_prime (n + 1)).trans (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right m j)),
      Nat.prime_nth_prime _⟩
  have hadm : Erdos1204.IsAdmissible S := fun q hq ↦ by
    by_cases hqn : q ≤ n
    · refine ⟨0, fun r hr h0 ↦ ?_⟩
      have := (Nat.dvd_prime_two_le (hS r hr).2 hq.two_le).mp ((ZMod.natCast_eq_zero_iff r q).mp h0)
      have := (hS r hr).1; omega
    · let _ : NeZero q := ⟨hq.ne_zero⟩
      have hu : (S.image (Nat.cast : ℕ → ZMod q)).card < (Finset.univ : Finset (ZMod q)).card := by
        rw [Finset.card_univ, ZMod.card]; have := Finset.card_image_le (s := S) (f := (Nat.cast : ℕ → ZMod q)); omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
      exact ⟨r, fun s hs heq ↦ hr (Finset.mem_image.mpr ⟨s, hs, heq⟩)⟩
  have hmin : Erdos1204.minSum n ≤ ∑ q ∈ S, q := Nat.sInf_le ⟨S, hcard, hadm, rfl⟩
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) : (p j : ℝ) ≤ ((1 + 3 * e) * L) * ((m : ℝ) + j + 1) := by
    let d := (m : ℝ) + j + 1; let y := (1 + 3 * e) * L * d
    have hd : 1 ≤ d := le_add_of_nonneg_left (by positivity)
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    have hd' : d ≤ 2 * n := by dsimp [d]; nlinarith [mul_nonneg (show 0 ≤ 1 - e by linarith) hn0.le]
    have hy : L ≤ y := calc L = 1 * L * 1 := by ring
      _ ≤ y := by dsimp [y]; gcongr; linarith
    have hy' : y ≤ 4 * n * L := calc y ≤ 2 * L * (2 * n) := by dsimp [y]; gcongr; linarith
      _ = _ := by ring
    have hl := Real.log_le_log (hL.trans_le hy) hy'
    rw [Real.log_mul (by positivity) hL.ne', Real.log_mul (by norm_num) hn0.ne'] at hl
    have hl' : Real.log y ≤ (1 + e) * L := by linarith
    have hfac : 1 + e ≤ (1 - e) * (1 + 3 * e) := by nlinarith [mul_nonneg he.le (show 0 ≤ 1 - 3 * e by linarith)]
    have hθ : ((m + j : ℕ) + (1 : ℝ)) * Real.log y ≤ Chebyshev.theta y := by
      simpa only [Nat.cast_add, d] using
        (calc d * Real.log y ≤ d * ((1 + e) * L) := by gcongr
          _ = (1 + e) * (L * d) := by ring
          _ ≤ ((1 - e) * (1 + 3 * e)) * (L * d) := by gcongr
          _ = (1 - e) * y := by dsimp [y]; ring
          _ ≤ _ := hY y (((le_max_right _ _).trans ((le_max_right _ _).trans hn)).trans hy))
    have hc := (mul_le_mul_iff_of_pos_right (Real.log_pos (by linarith))).1 (hθ.trans (Chebyshev.theta_le_pi_mul_log' y))
    have hjm : m + j + 1 ≤ Nat.primeCounting ⌊y⌋₊ := by exact_mod_cast hc
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) hjm))).trans (Nat.floor_le (by linarith))
  have hsi (k : ℕ) : (∑ j ∈ Finset.range k, ((m : ℝ) + j + 1)) = k * (m + (k + 1) / 2) := by
    induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have hsum : (∑ q ∈ S, (q : ℝ)) ≤ ((1 + 3 * e) * L) * (n * (m + (n + 1) / 2)) := by
    simp only [S, Finset.sum_map]; rw [← hsi n, Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have havg : (m : ℝ) + (n + 1) / 2 ≤ (1 / 2 + 2 * e) * n := by linarith
  have hcoef : (1 + 3 * e) * (1 / 2 + 2 * e) ≤ 1 / 2 + ε := by nlinarith [mul_nonneg he.le (show 0 ≤ 1 - e by linarith)]
  apply (div_le_iff₀ hn0).2
  calc (Erdos1204.minSum n : ℝ) ≤ ∑ q ∈ S, (q : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hmin
    _ ≤ ((1 + 3 * e) * L) * (n * (m + (n + 1) / 2)) := hsum
    _ ≤ ((1 + 3 * e) * L) * (n * ((1 / 2 + 2 * e) * n)) := by gcongr
    _ = ((1 + 3 * e) * (1 / 2 + 2 * e)) * ((n : ℝ) ^ 2 * L) := by ring
    _ ≤ (1 / 2 + ε) * ((n : ℝ) ^ 2 * L) := by gcongr
    _ = ((1 / 2 + ε) * n * Real.log n) * n := by dsimp [L]; ring
