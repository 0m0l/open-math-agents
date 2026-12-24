import OMAStatements.S_mo_181603
open OMA.S_mo_181603

/- JKO (55) 与 [18] 第 IV 章 §3。
对时空截断 a，弱形式给出 (∂t - Δ)(aρ) = ρLa - ∑ᵢ ∂ᵢ(ρ crossFPᵢ)。
这里 La 包含时间截断的导数。a 在初始面附近恒为零，故 (3.2) 所处理的
初值势消失，不需假定原始初值有迹空间正则性。balance 和 splitHeat
给出对应的 Fourier 恒等式，P = 0 处在 improve 中直接处理。
对两个体源逐分量用 (3.1) 的 p = 2 情形。directEst 证明时间导数和
二阶空间导数的 L² 估计。向量项已带一次空间导数，故只再增一阶。
seed 仅从 L¹ 建立起步所需的 L² 界。nextStage 对内球中的任意截断应用
上层估计，因为 La 与 crossFPᵢ 的支集均不扩大。每轮增加一个抛物阶，
两个抛物阶足以控制一个普通导数。moments 和 quantitativeInv 在有限
步后直接给出任意指定阶的局部 Lᵖ 界，最后才用所有阶的结论得到光滑性。
-/

open MeasureTheory Set Filter FourierTransform
open scoped ContDiff FourierTransform RealInnerProductSpace
noncomputable section
open Real
section Aux
variable {n : ℕ}

lemma cdD (j : Option (Fin n)) {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D j f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma suppD (j : Option (Fin n)) (f : E n → ℂ) : tsupport (D j f) ⊆ tsupport f := by
  apply Subset.trans _ (tsupport_fderiv_subset ℝ)
  apply closure_mono
  intro x hx
  exact fun h => hx (by simp [D, show fderiv ℝ f x = 0 from h])

def wave (w x : E n) : ℂ := 𝐞 (-⟪x, w⟫)

lemma cdWave (w : E n) : ContDiff ℝ ∞ (wave w) := by
  unfold wave
  simp_rw [Real.fourierChar_apply]
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun x : E n => 2 * π * -⟪x, w⟫) from contDiff_const.mul (((innerSL ℝ).flip w).contDiff.neg))

lemma dWave (j : Option (Fin n)) (w x : E n) :
    D j (wave w) x = q (w j) * wave w x := by
  simpa [D, wave, q, innerSL_apply_apply ℝ, EuclideanSpace.inner_single_left] using!
    Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) x
      (EuclideanSpace.single j 1) w

lemma dMul (j : Option (Fin n)) {f g : E n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E n) :
    D j (fun y => f y * g y) x = D j f x * g x + f x * D j g x := by
  simp [D, fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  ring

lemma cdDrift {Ψ : X n → ℝ} (h : ContDiff ℝ ∞ Ψ) (i : Fin n) :
    ContDiff ℝ ∞ (drift Ψ i) := by
  apply cdD
  apply Complex.ofRealCLM.contDiff.comp
  apply h.comp
  exact contDiff_euclidean.mpr fun j => contDiff_euclidean.mp
    (contDiff_id (E := E n) (𝕜 := ℝ)) (some j)
end Aux

section Expansion
variable {n : ℕ} {a : E n → ℂ} {B : Fin n → E n → ℂ}

lemma dTwice (j : Option (Fin n)) (ha : ContDiff ℝ ∞ a) (w x : E n) :
    D j (D j (fun y => a y * wave w y)) x =
    (D j (D j a) x + 2 * q (w j) * D j a x + q (w j)^2 * a x) * wave w x := by
  have hh : D j (fun y => a y * wave w y) =
      fun y => (D j a y + a y * q (w j)) * wave w y := by
    funext y
    rw [dMul j ha (cdWave w), dWave]
    ring
  rw [hh, dMul j ((cdD j ha).add (ha.mul contDiff_const)) (cdWave w), dWave]
  have hh' : D j (fun y => D j a y + a y * q (w j)) x =
      D j (D j a) x + D j a x * q (w j) := by
    have h1 := (cdD j ha).differentiable (by simp) x
    have h2 := ha.differentiable (by simp) x
    unfold D at *
    rw [fderiv_fun_add h1 (h2.mul_const _), fderiv_mul_const h2]
    simp [mul_comm]
  rw [hh']
  ring

lemma expandL (ha : ContDiff ℝ ∞ a) (w x : E n) (r : ℂ) :
    r * L B (fun y => a y * wave w y) x =
    ((q (w none) + ∑ i : Fin n, q (w (some i)) ^ 2) * (wave w x * (r * a x)) +
      wave w x * (r * L B a x)) +
      ∑ i : Fin n, q (w (some i)) * (wave w x * (r * crossFP B a i x)) := by
  unfold L
  rw [mul_add, add_mul, mul_add r (D none a x), mul_add (wave w x),
      add_add_add_comm, add_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · rw [dMul _ ha (cdWave w), dWave]; ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [dTwice _ ha, dMul _ ha (cdWave w), dWave, crossFP]
    ring
end Expansion
section Inv181603

open MeasureTheory Real
open scoped FourierTransform ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem swap181603 {a b : E → ℂ} (ha : Integrable a) (hb : Integrable b) :
    (∫ x, 𝓕 a x • b x) = ∫ x, a x • 𝓕 b x := by
  simpa only [flip_innerₗ] using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ E) Real.continuous_fourierChar continuous_inner ha hb

private theorem swapInv181603 {a b : E → ℂ} (ha : Integrable a) (hb : Integrable b) :
    (∫ x, 𝓕⁻ a x • b x) = ∫ x, a x • 𝓕⁻ b x := by
  have hL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := continuous_inner.neg
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ E) Real.continuous_fourierChar hL ha hb
  rw [hflip] at hs
  exact hs

lemma invertLocal {f : E → ℂ} (hf : Integrable f) (hi : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  have hg : Continuous (𝓕⁻ (𝓕 f)) := by
    rw [show 𝓕⁻ (𝓕 f) = (𝓕 (𝓕 f)) ∘ (fun x : E => -x) from
      funext (Real.fourierInv_eq_fourier_neg _)]
    exact (VectorFourier.fourierIntegral_continuous (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner hi).comp continuous_id.neg
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro φ hφ hK
  have hφc : ContDiff ℝ ∞ (Complex.ofReal ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  let ψ := (hK.comp_left Complex.ofReal_zero).toSchwartzMap hφc
  have hp : Integrable (𝓕⁻ (ψ : E → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ ψ).integrable
  simp_rw [Complex.real_smul]
  change (∫ x, ψ x • f x) = ∫ x, ψ x • 𝓕⁻ (𝓕 f) x
  rw [← swapInv181603 ψ.integrable hi, ← swap181603 hp hf,
    ψ.continuous.fourier_fourierInv_eq ψ.integrable (𝓕 ψ).integrable]

end Inv181603
-- Only the first k moments enter this bound. No smooth representative is assumed.
open VectorFourier in
theorem quantitativeInv {n : ℕ} {f : E n → ℂ} (_hf : Integrable f)
    (hi : Integrable (𝓕 f)) (k : ℕ)
    (hm : ∀ j : ℕ, j ≤ k → Integrable (fun w : E n => ‖w‖ ^ j * ‖𝓕 f w‖))
    (K : Set (E n)) (hk : IsCompact K) (p : ENNReal) :
    MemLp (iteratedFDeriv ℝ k (𝓕⁻ (𝓕 f))) p (volume.restrict K) ∧
    ∀ x, ‖iteratedFDeriv ℝ k (𝓕⁻ (𝓕 f)) x‖ ≤
      (2 * Real.pi) ^ k * ∫ w, ‖w‖ ^ k * ‖𝓕 f w‖ := by
  let A : E n →L[ℝ] E n →L[ℝ] ℝ := -innerSL ℝ
  have hA : ‖A‖ ≤ 1 := by
    unfold A
    exact (norm_neg (innerSL ℝ (E := E n))).le.trans (norm_innerSL_le ℝ)
  have h' : ∀ j : ℕ, (j : ℕ∞) ≤ k →
      Integrable (fun w : E n => ‖w‖ ^ j * ‖𝓕 f w‖) :=
    fun j hj => hm j (by exact_mod_cast hj)
  have hd : ContDiff ℝ k (𝓕⁻ (𝓕 f)) :=
    contDiff_fourierIntegral A h'
  have he : iteratedFDeriv ℝ k (𝓕⁻ (𝓕 f)) =
      VectorFourier.fourierIntegral 𝐞 volume A.toLinearMap₁₂ (fun w => fourierPowSMulRight A (𝓕 f) w k) :=
    iteratedFDeriv_fourierIntegral A h' hi.aestronglyMeasurable (n := k) le_rfl
  suffices hb : ∀ x, ‖iteratedFDeriv ℝ k (𝓕⁻ (𝓕 f)) x‖ ≤
      (2 * Real.pi) ^ k * ∫ w, ‖w‖ ^ k * ‖𝓕 f w‖ by
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
    exact ⟨MemLp.of_bound hd.continuous_iteratedFDeriv'.aestronglyMeasurable _
      (ae_of_all _ hb), hb⟩
  intro x
  rw [he, ← integral_const_mul]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  refine integral_mono (integrable_fourierPowSMulRight A (hm k le_rfl)
    hi.aestronglyMeasurable).norm ((hm k le_rfl).const_mul _) ?_
  intro w
  refine (norm_fourierPowSMulRight_le A (𝓕 f) w k).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (by positivity) hA) k) (by positivity)


section PhysicalPlancherel
variable {n : ℕ}

private theorem identifyL2 {f : E n → ℂ} (hf : LocallyIntegrable f volume)
    (u : Lp ℂ 2 (volume : Measure (E n)))
    (h : ∀ ψ : SchwartzMap (E n) ℂ, (∫ x, ψ x • f x) = Lp.toTemperedDistribution u ψ) :
    MemLp f 2 volume ∧ eLpNorm f 2 volume = ‖u‖ₑ := by
  have he : f =ᵐ[volume] ⇑u := by
    apply ae_eq_of_integral_contDiff_smul_eq hf ((Lp.memLp u).locallyIntegrable (by norm_num))
    intro φ hφ hK
    have hφc : ContDiff ℝ ∞ (Complex.ofReal ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
    let ψ := (hK.comp_left Complex.ofReal_zero).toSchwartzMap hφc
    have hh := h ψ
    rw [Lp.toTemperedDistribution_apply] at hh
    simp_rw [Complex.real_smul]
    exact hh
  exact ⟨(memLp_congr_ae he).mpr (Lp.memLp u), (eLpNorm_congr_ae he).trans (Lp.enorm_def u).symm⟩

theorem physicalL2 {f : E n → ℂ} (hf : Integrable f) (h : MemLp (𝓕 f) 2 volume) :
    MemLp f 2 volume ∧ eLpNorm f 2 volume = eLpNorm (𝓕 f) 2 volume := by
  let u := h.toLp (𝓕 f)
  have hh : ‖𝓕⁻ u‖ₑ = eLpNorm (𝓕 f) 2 volume := by
    have he : ‖𝓕⁻ u‖ = ‖u‖ := (Lp.fourierTransformₗᵢ (E n) ℂ).symm.norm_map u
    rw [← ofReal_norm, he, ofReal_norm]
    exact Lp.enorm_toLp h
  rw [← hh]
  apply identifyL2 hf.locallyIntegrable
  intro ψ
  rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  have hp : Integrable (𝓕⁻ (ψ : E n → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ ψ).integrable
  have he := swap181603 hp hf
  rw [ψ.continuous.fourier_fourierInv_eq ψ.integrable (𝓕 ψ).integrable] at he
  refine he.trans (integral_congr_ae ?_)
  simp_rw [SchwartzMap.fourierInv_coe]
  filter_upwards [h.coeFn_toLp] with x hx
  exact congrArg (fun z : ℂ => (𝓕⁻ (ψ : E n → ℂ)) x • z) hx.symm

end PhysicalPlancherel

noncomputable section
namespace FPSymbol

private lemma qr (x : ℝ) : (q x).re = 0 := by
  simp [q, Complex.mul_re, Complex.mul_im]

private lemma qi (x : ℝ) : x ^ 2 ≤ (q x).im ^ 2 := by
  have h : (q x).im = -(2 * Real.pi) * x := by
    simp [q, Complex.mul_re, Complex.mul_im]
  rw [h, mul_pow, neg_sq]
  have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  exact le_mul_of_one_le_left (sq_nonneg x) hπ

private lemma qn (x : ℝ) : ‖q x‖ ^ 2 = (q x).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, qr, zero_mul, zero_add, sq]

private lemma pSpace {n : ℕ} (w : E n) :
    (∑ i : Fin n, ‖q (w (some i))‖ ^ 2) ≤ ‖P w‖ := by
  have h : (P w).re = -(∑ i : Fin n, ‖q (w (some i))‖ ^ 2) := by
    simp only [qn]
    simp only [P, Complex.add_re, qr, zero_add, Complex.re_sum, sq, Complex.mul_re,
      zero_mul, zero_sub, Finset.sum_neg_distrib]
  linarith only [h, neg_le_abs (P w).re, Complex.abs_re_le_norm (P w)]

private lemma rSq {n : ℕ} (w : E n) : R w ^ 2 = 1 + ‖P w‖ :=
  Real.sq_sqrt (by positivity)

private lemma rOne {n : ℕ} (w : E n) : 1 ≤ R w :=
  le_of_sq_le_sq (by rw [rSq]; linarith [norm_nonneg (P w)]) (Real.sqrt_nonneg _)

private lemma rSpace {n : ℕ} (w : E n) (i : Fin n) :
    ‖q (w (some i))‖ ≤ R w := by
  apply le_of_sq_le_sq _ (zero_le_one.trans (rOne w))
  rw [rSq]
  exact (Finset.single_le_sum (f := fun j : Fin n => ‖q (w (some j))‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans
      ((pSpace w).trans (le_add_of_nonneg_left zero_le_one))

private lemma rNorm {n : ℕ} (w : E n) : ‖w‖ ≤ R w ^ 2 := by
  have h : (P w).im = (q (w none)).im := by
    simp only [P, Complex.add_im, Complex.im_sum, sq, Complex.mul_im, qr,
      zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  have ht : w none ^ 2 ≤ ‖P w‖ ^ 2 := by
    refine (qi _).trans ?_
    rw [← h, Complex.sq_norm, Complex.normSq_apply, sq]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  have hs : (∑ i : Fin n, w (some i) ^ 2) ≤ ‖P w‖ := by
    refine le_trans (Finset.sum_le_sum ?_) (pSpace w)
    intro i _
    rw [qn]
    exact qi _
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_option, rSq]
  nlinarith only [ht, hs, norm_nonneg (P w)]

end FPSymbol
section Est
variable {n : ℕ}

lemma hGain (F : E n → ℂ) (w : E n) : ‖P w‖ * ‖heat F w‖ ≤ ‖F w‖ := by
  by_cases h : P w = 0
  · simp [h]
  simp only [heat, norm_div, norm_neg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h), le_refl]

lemma vGain (i : Fin n) (F : E n → ℂ) (w : E n) :
    Real.sqrt ‖P w‖ * ‖flux i F w‖ ≤ ‖F w‖ := by
  have hs : ‖q (w (some i))‖ ≤ Real.sqrt ‖P w‖ :=
    Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun j : Fin n => ‖q (w (some j))‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (FPSymbol.pSpace w))
  rw [flux, norm_mul, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (norm_nonneg _)) ?_
  rw [Real.mul_self_sqrt (norm_nonneg _)]
  exact hGain F w

-- IV §3 (3.1), p = 2. Identify the actual space-time L² outputs by
-- their Fourier transforms. No L² claim is made for the undifferentiated
-- potential on the whole line at the singular frequency.
lemma directEst {f : E n → ℂ} (hi : Integrable f) (h2 : MemLp (𝓕 f) 2 volume) :
    VolumeEstimates f := by
  have hm : Measurable (𝓕 f) :=
    (VectorFourier.fourierIntegral_continuous
      (L := innerₗ (E n)) Real.continuous_fourierChar continuous_inner hi).measurable
  have mq (i : Option (Fin n)) : Measurable (fun w : E n => q (w i)) := by
    have c : Continuous (fun w : E n => w i) := (EuclideanSpace.proj i).continuous
    unfold q
    fun_prop
  have mh : Measurable (heat (𝓕 f)) := by
    unfold heat P
    fun_prop
  have aux (D : E n → ℂ) (hd : Measurable D) (he : ∀ w, ‖D w‖ ≤ ‖𝓕 f w‖) :
      L2Output f D := by
    have hd2 : MemLp D 2 volume := h2.of_le hd.aestronglyMeasurable (ae_of_all _ he)
    let v := hd2.toLp D
    refine ⟨𝓕⁻ v, ?_, ?_⟩
    · rw [fourier_fourierInv_eq]
      exact hd2.coeFn_toLp
    · have hv : ‖𝓕⁻ v‖ = ‖v‖ := (Lp.fourierTransformₗᵢ (E n) ℂ).symm.norm_map v
      rw [← ofReal_norm, hv, ofReal_norm, (physicalL2 hi h2).2]
      exact (Lp.enorm_toLp hd2).le.trans (eLpNorm_mono he)
  refine ⟨aux _ ((mq none).neg.mul mh) ?_, fun i j =>
    aux _ ((mq (some j)).neg.mul ((mq (some i)).mul mh)) ?_⟩
  · intro w
    simp only [norm_mul, norm_neg]
    have ht : ‖q (w none)‖ ≤ ‖P w‖ := by
      have e : (P w).im = (q (w none)).im := by
        simp only [P, Complex.add_im, Complex.im_sum, sq, Complex.mul_im, FPSymbol.qr,
          zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [FPSymbol.qn, ← e, Complex.sq_norm, Complex.normSq_apply, sq]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (hGain _ _)
  · intro w
    rw [norm_mul, norm_neg]
    have hs : ‖q (w (some j))‖ ≤ Real.sqrt ‖P w‖ :=
      Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun k : Fin n => ‖q (w (some k))‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans (FPSymbol.pSpace w))
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (vGain i _ _)

lemma gains (m : ℕ) (F : E n → ℂ) : Gains m F := by
  have aux (d : E n → ℝ) (G : E n → ℂ) (hd : ∀ w, 0 ≤ d w)
      (he : ∀ w, d w * ‖G w‖ ≤ ‖F w‖) :
      eLpNorm (fun w => d w * weight m G w) 2 volume ≤ eLpNorm (weight m F) 2 volume := by
    apply eLpNorm_mono_real
    intro w
    have hr := hd w
    have ht := Real.sqrt_nonneg (1 + ‖P w‖)
    change 0 ≤ R w at ht
    simp only [weight, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d w * (R w ^ m * ‖G w‖) by positivity)]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he w) (by positivity)
  exact ⟨aux _ _ (fun _ => norm_nonneg _) (hGain F),
    fun i => aux _ _ (fun _ => Real.sqrt_nonneg _) (vGain i F)⟩

def Balance (U F : E n → ℂ) (G : Fin n → E n → ℂ) : Prop :=
  ∀ w, P w * U w + F w + ∑ i, q (w (some i)) * G i w = 0

lemma splitHeat {U F : E n → ℂ} {G : Fin n → E n → ℂ} (h : Balance U F G)
    (w : E n) (hw : P w ≠ 0) :
    U w = heat F w + ∑ i, flux i (G i) w := by
  apply mul_left_cancel₀ hw
  simp only [mul_add, Finset.mul_sum, flux, heat]
  have e (i : Fin n) : P w * (q (w (some i)) * (-G i w / P w)) =
      -(q (w (some i)) * G i w) := by
    rw [mul_left_comm, mul_div_cancel₀ _ hw, mul_neg]
  simp only [e, Finset.sum_neg_distrib, mul_div_cancel₀ _ hw]
  linear_combination h w

lemma improve {U F : E n → ℂ} {G : Fin n → E n → ℂ} (h : Balance U F G)
    (hc : Continuous U) {m : ℕ} (hu : energy m U) (hf : energy m F)
    (hg : ∀ i, energy m (G i)) : energy (m+1) U := by
  have cr : Continuous (@R n) := by
    have cp (i : Option (Fin n)) : Continuous (fun w : E n => w i) :=
      (EuclideanSpace.proj i).continuous
    unfold R P q
    fun_prop
  have meas : AEStronglyMeasurable (weight (m+1) U) volume :=
    ((cr.pow _).mul hc.norm).aestronglyMeasurable
  have aux (p : ENNReal) (u : MemLp (weight m U) p volume) (f : MemLp (weight m F) p volume)
      (g : ∀ i, MemLp (weight m (G i)) p volume) : MemLp (weight (m+1) U) p volume := by
    refine (u.add (f.add (memLp_finsetSum Finset.univ (f := fun i => weight m (G i))
      (fun i _ => g i)))).mono' meas (ae_of_all _ ?_)
    intro w
    have hr := FPSymbol.rOne w
    have hp : 0 < R w := zero_lt_one.trans_le hr
    have est : ‖P w‖ * ‖U w‖ ≤ ‖F w‖ + ∑ i, R w * ‖G i w‖ := by
      by_cases hw : P w = 0
      · rw [hw, norm_zero, zero_mul]
        positivity
      rw [splitHeat h w hw]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) ?_
      rw [mul_add]
      refine add_le_add (hGain F w) ?_
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hs : Real.sqrt ‖P w‖ ≤ R w := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
      calc
        _ = Real.sqrt ‖P w‖ * (Real.sqrt ‖P w‖ * ‖flux i (G i) w‖) := by
          rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
        _ ≤ _ := mul_le_mul hs (vGain i _ _) (by positivity) hp.le
    simp only [Pi.add_apply, weight, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ R w ^ (m+1) * ‖U w‖ by positivity)]
    apply le_of_mul_le_mul_left _ hp
    rw [pow_succ, ← mul_assoc, show R w * (R w ^ m * R w) = R w ^ m * R w ^ 2 by ring,
      FPSymbol.rSq, mul_add, mul_one, add_mul, mul_assoc (R w ^ m) ‖P w‖, mul_add (R w)]
    refine add_le_add (le_mul_of_one_le_left (by positivity) hr)
      ((mul_le_mul_of_nonneg_left est (pow_nonneg hp.le m)).trans ?_)
    rw [mul_add, mul_add (R w), Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (le_mul_of_one_le_left (by positivity) hr) ?_
    exact Finset.sum_le_sum fun i _ => (mul_left_comm _ _ _).le
  exact aux 2 hu hf hg
end Est


open FPSymbol in
theorem decay {n : ℕ} {A : Type} (F : A → E n → ℂ)
    (base : ∀ a, ∃ C : ℝ, ∀ w, ‖F a w‖ ≤ C)
    (step : ∀ a, ∃ b : A, ∃ c : Fin n → A, ∀ w : E n,
      ((q (w none) + ∑ i : Fin n, q (w (some i)) ^ 2) * F a w + F b w +
        ∑ i : Fin n, q (w (some i)) * F (c i) w) = 0)
    (a : A) : ∃ C : ℝ, ∀ w, ‖w‖ ^ (volume : Measure (E n)).integrablePower * ‖F a w‖ ≤ C := by
  classical
  have aux : ∀ m : ℕ, ∀ d : A, ∃ C : ℝ, ∀ w, R w ^ m * ‖F d w‖ ≤ C := by
    intro m
    induction m with
    | zero =>
      intro d
      simpa only [pow_zero, one_mul] using base d
    | succ m ih =>
      intro d
      choose B hB using ih
      obtain ⟨b, c, he⟩ := step d
      refine ⟨B d + (B b + ∑ i, B (c i)), ?_⟩
      intro w
      have hr := rOne w
      have hrp : 0 < R w := zero_lt_one.trans_le hr
      have hb (e : A) : R w ^ m * ‖F e w‖ ≤ R w * B e :=
        (le_mul_of_one_le_left (by positivity) hr).trans
          (mul_le_mul_of_nonneg_left (hB e w) hrp.le)
      have heq : P w * F d w = -(F b w + ∑ i, q (w (some i)) * F (c i) w) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_assoc]
        exact he w
      have hnorm : ‖P w‖ * ‖F d w‖ ≤ ‖F b w‖ +
          ∑ i, ‖q (w (some i))‖ * ‖F (c i) w‖ := by
        rw [← norm_mul, heq, norm_neg]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        simpa only [norm_mul] using
          norm_sum_le Finset.univ (fun i : Fin n => q (w (some i)) * F (c i) w)
      apply le_of_mul_le_mul_left _ hrp
      calc
        _ = R w ^ m * ‖F d w‖ + R w ^ m * (‖P w‖ * ‖F d w‖) := by
          rw [pow_succ]
          calc
            _ = R w ^ m * R w ^ 2 * ‖F d w‖ := by ring
            _ = _ := by rw [rSq]; ring
        _ ≤ R w * B d + R w ^ m * (‖F b w‖ +
            ∑ i, ‖q (w (some i))‖ * ‖F (c i) w‖) :=
          add_le_add (hb d) (mul_le_mul_of_nonneg_left hnorm (by positivity))
        _ ≤ _ := by
          rw [mul_add (R w) (B d), mul_add (R w ^ m), mul_add (R w) (B b),
            Finset.mul_sum, Finset.mul_sum]
          refine add_le_add le_rfl (add_le_add (hb b) (Finset.sum_le_sum ?_))
          intro i _
          rw [mul_left_comm]
          exact mul_le_mul (rSpace w i) (hB (c i) w) (by positivity) hrp.le
  let k := (volume : Measure (E n)).integrablePower
  obtain ⟨C, hC⟩ := aux (2 * k) a
  refine ⟨C, fun w => le_trans ?_ (hC w)⟩
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (rNorm w) k)
    (norm_nonneg _)

end

section FPAdjoint
variable {n : ℕ} {g φ : E n → ℂ}

private lemma fp_compactD (j : Option (Fin n)) (h : HasCompactSupport φ) :
    HasCompactSupport (D j φ) :=
  h.of_isClosed_subset (isClosed_tsupport _) (suppD j φ)

private lemma fp_int (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => g x * φ x) :=
  (hg.continuous.mul hp.continuous).integrable_of_hasCompactSupport
    (show HasCompactSupport (g * φ) from hc.mul_left)

private lemma fp_ibp (j : Option (Fin n)) (hg : ContDiff ℝ ∞ g)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, g x * D j φ x) = - ∫ x, D j g x * φ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := φ) (v := EuclideanSpace.single j 1)
    (fp_int (cdD j hg) hp hc) (fp_int hg (cdD j hp) (fp_compactD j hc))
    (fp_int hg hp hc)
    (fun x _ => (hg.differentiable (by simp)) x)
    (fun x _ => (hp.differentiable (by simp)) x)

private def fpSpace (g b : E n → ℂ) (i : Fin n) (x : E n) :=
  D (some i) (D (some i) g) x + D (some i) (fun y => g y * b y) x

private lemma fp_smooth (i : Fin n) {b : E n → ℂ} (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fpSpace g b i) :=
  (cdD (some i) (cdD (some i) hg)).add (cdD (some i) (hg.mul hb))

private lemma fp_spatial (i : Fin n) {b : E n → ℂ} (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, g x * (D (some i) (D (some i) φ) x - b x * D (some i) φ x)) =
      ∫ x, fpSpace g b i x * φ x := by
  have h₁ := cdD (some i) hp
  have h₂ := fp_compactD (some i) hc
  simp only [mul_sub, ← mul_assoc, fpSpace, add_mul]
  rw [integral_sub (fp_int hg (cdD (some i) h₁) (fp_compactD (some i) h₂))
      (fp_int (hg.mul hb) h₁ h₂),
    integral_add (fp_int (cdD (some i) (cdD (some i) hg)) hp hc)
      (fp_int (cdD (some i) (hg.mul hb)) hp hc),
    fp_ibp (some i) hg h₁ h₂, fp_ibp (some i) (cdD (some i) hg) hp hc,
    fp_ibp (some i) (hg.mul hb) hp hc, neg_neg, sub_neg_eq_add]

private lemma fp_adjoint {B : Fin n → E n → ℂ}
    (hb : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ContDiff ℝ ∞ g)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, g x * L B φ x) =
      ∫ x, ((∑ i : Fin n, fpSpace g (B i) i x) - D none g x) * φ x := by
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun x =>
      g x * (D (some i) (D (some i) φ) x - B i x * D (some i) φ x)) := by
    intro i _
    have h₁ := cdD (some i) hp
    have h₂ := fp_compactD (some i) hc
    simp only [mul_sub, ← mul_assoc]
    exact (fp_int hg (cdD (some i) h₁) (fp_compactD (some i) h₂)).sub
      (fp_int (hg.mul (hb i)) h₁ h₂)
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x => fpSpace g (B i) i x * φ x) :=
    fun i _ => fp_int (fp_smooth i (hb i) hg) hp hc
  simp only [L, mul_add, Finset.mul_sum, sub_mul, Finset.sum_mul]
  rw [integral_add (fp_int hg (cdD none hp) (fp_compactD none hc))
      (integrable_finsetSum _ ha),
    integral_sub (integrable_finsetSum _ hs) (fp_int (cdD none hg) hp hc),
    integral_finsetSum _ ha, integral_finsetSum _ hs, fp_ibp none hg hp hc,
    sub_eq_add_neg, add_comm]
  exact congrArg (fun z : ℂ => z + -(∫ x, D none g x * φ x))
    (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => fp_spatial i (hb i) hg hp hc)

theorem classical_of_weak {U : Set (E n)} {B : Fin n → E n → ℂ}
    (ho : IsOpen U) (hb : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ContDiff ℝ ∞ g)
    (hw : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, g x * L B φ x) = 0) : ∀ x ∈ U, ClassicalFP B g x := by
  let R := fun x => (∑ i : Fin n, fpSpace g (B i) i x) - D none g x
  have hR : Continuous R :=
    (continuous_finsetSum _ fun i _ => (fp_smooth i (hb i) hg).continuous).sub
      (cdD none hg).continuous
  have hz : R =ᵐ[volume.restrict U] (fun _ => 0) := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hR.locallyIntegrable.locallyIntegrableOn U)
    intro ψ hd hc hu
    let p := Complex.ofRealCLM ∘ ψ
    have dp : ContDiff ℝ ∞ p := Complex.ofRealCLM.contDiff.comp hd
    have cp : HasCompactSupport p := hc.comp_left rfl
    have sp : tsupport p ⊆ U := (tsupport_comp_subset rfl _).trans hu
    rw [← hw p dp cp sp, fp_adjoint hb hg dp cp]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm (p x) (R x))
  intro x hx
  have hr : R x = 0 := Measure.eqOn_open_of_ae_eq hz ho hR.continuousOn
    continuous_const.continuousOn hx
  exact (sub_eq_zero.mp hr).symm

end FPAdjoint

section Localize
variable {n : ℕ} {a : E n → ℂ} {B : Fin n → E n → ℂ}

lemma Lzero {x : E n} (h : x ∉ tsupport a) : L B a x = 0 := by
  have h1 (j : Option (Fin n)) : D j a x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@suppD n j a x) h)
  have h2 (j : Option (Fin n)) : D j (D j a) x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun hx => suppD j a (suppD j (D j a) hx)) h)
  simp [L, h1, h2]

abbrev Cut (K : Set (E n)) := {a : E n → ℂ // ContDiff ℝ ∞ a ∧ tsupport a ⊆ K}

variable {K : Set (E n)}

def cutL (hb : ∀ i, ContDiff ℝ ∞ (B i)) (a : Cut K) : Cut K := by
  refine ⟨L B a.val, (cdD none a.property.1).add (ContDiff.sum fun i _ =>
    (cdD (some i) (cdD (some i) a.property.1)).sub ((hb i).mul
      (cdD (some i) a.property.1))), Subset.trans ?_ a.property.2⟩
  apply (isClosed_tsupport _).closure_subset_iff.mpr
  exact fun x hx => Classical.byContradiction fun h => hx (Lzero h)

def cutC (hb : ∀ i, ContDiff ℝ ∞ (B i)) (a : Cut K) (i : Fin n) : Cut K := by
  refine ⟨crossFP B a.val i, (contDiff_const.mul (cdD (some i) a.property.1)).sub
    ((hb i).mul a.property.1), Subset.trans ?_ a.property.2⟩
  apply (isClosed_tsupport _).closure_subset_iff.mpr
  intro x hx
  by_contra h
  apply hx
  simp [crossFP, image_eq_zero_of_notMem_tsupport h,
    image_eq_zero_of_notMem_tsupport (mt (@suppD n (some i) a.val x) h)]

lemma cutCompact (hk : IsCompact K) (a : Cut K) : HasCompactSupport a.val :=
  hk.of_isClosed_subset (isClosed_tsupport _) a.property.2

variable {r : E n → ℂ}
lemma cutInt (hk : IsCompact K) (hr : Integrable r) (a : Cut K) :
    Integrable (fun x => r x * a.val x) := by
  obtain ⟨C,hC⟩ := (cutCompact hk a).exists_bound_of_continuous a.property.1.continuous
  exact hr.mul_bdd a.property.1.continuous.aestronglyMeasurable (ae_of_all _ hC)

lemma balance (hi0 : ∀ a : Cut K, Integrable (fun x => r x * a.val x))
    (hb : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ∀ a : Cut K, (∫ x, r x * L B a.val x) = 0) (d : Cut K) :
    Balance (locF r d.val) (locF r (cutL hb d).val) (fun i => locF r (cutC hb d i).val) := by
  let F := fun d : Cut K => 𝓕 (fun x => r x * d.val x)
  intro w
  change (q (w none) + ∑ i : Fin n, q (w (some i)) ^ 2) * F d w + F (cutL hb d) w +
    ∑ i : Fin n, q (w (some i)) * F (cutC hb d i) w = 0
  let p := q (w none) + ∑ i : Fin n, q (w (some i)) ^ 2
  let J := fun (b : Cut K) (x : E n) => wave w x * (r x * b.val x)
  have hi (b : Cut K) : Integrable (J b) :=
    (Real.fourierIntegral_convergent_iff w).mpr (hi0 b)
  have he (b : Cut K) : F b w = ∫ x, J b x := Real.fourier_eq _ _
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x => q (w (some i)) * J (cutC hb d i) x) :=
    fun i _ => (hi _).const_mul _
  simp_rw [he, ← integral_const_mul]
  rw [← integral_finsetSum _ hs, ← integral_add ((hi d).const_mul p) (hi _),
    ← integral_add (((hi d).const_mul p).fun_add (hi (cutL hb d))) (integrable_finsetSum _ hs)]
  let t : Cut K := ⟨fun x => d.val x * wave w x, d.property.1.mul (cdWave w),
    tsupport_mul_subset_left.trans d.property.2⟩
  refine Eq.trans ?_ (hw t)
  apply integral_congr_ae
  exact ae_of_all _ fun x => (expandL (B := B) d.property.1 w x (r x)).symm
lemma contF (hi : ∀ a : Cut K, Integrable (fun x => r x * a.val x)) (a : Cut K) :
    Continuous (locF r a.val) :=
  VectorFourier.fourierIntegral_continuous
    (L := innerₗ (E n)) Real.continuous_fourierChar continuous_inner (hi a)

-- Only a finite, dimension-dependent number of pointwise steps is used.
lemma seed (hi : ∀ a : Cut K, Integrable (fun x => r x * a.val x))
    (hb : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ∀ a : Cut K, (∫ x, r x * L B a.val x) = 0) (a : Cut K) :
    energy 0 (locF r a.val) := by
  let F := fun d : Cut K => locF r d.val
  have base (d : Cut K) : ∃ C : ℝ, ∀ w, ‖F d w‖ ≤ C :=
    ⟨_, fun w => VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume
      (innerₗ (E n)) (fun x => r x * d.val x) w⟩
  obtain ⟨A,ha⟩ := base a
  obtain ⟨C,hc⟩ := decay F base (fun d => ⟨cutL hb d, cutC hb d, balance hi hb hw d⟩) a
  have hm := (contF hi a).aestronglyMeasurable (μ := volume)
  have h1 : Integrable (fun w => ‖F a w‖) :=
    by simpa using integrable_of_le_of_pow_mul_le (k := 0) (C₂ := C) ha (by simpa using hc) hm
  have h2 : MemLp (fun w => ‖F a w‖) 2 volume := by
    apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
    simp only [sq]
    exact h1.mul_bdd h1.aestronglyMeasurable
      (ae_of_all _ (fun w => by rw [Real.norm_eq_abs, abs_norm]; exact ha w))
  unfold energy weight
  simpa only [pow_zero, one_mul] using h2

lemma nextStage (hi : ∀ a : Cut K, Integrable (fun x => r x * a.val x))
    (hb : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ∀ a : Cut K, (∫ x, r x * L B a.val x) = 0)
    {J : Set (E n)} (hj : J ⊆ K) (hp : K ⊆ posTime n) (m : ℕ)
    (prev : ∀ d : Cut J, energy m (locF r d.val)) : Stage r B J m := by
  intro a ha hs
  let d : Cut J := ⟨a,ha,hs⟩
  let liftCut : Cut J → Cut K := fun b => ⟨b.val,b.property.1,b.property.2.trans hj⟩
  have e := balance hi hb hw (liftCut d)
  have src (b : Cut J) : Integrable (fun x => r x * b.val x) ∧
      MemLp (fun x => r x * b.val x) 2 volume ∧ energy m (locF r b.val) ∧
      Gains m (locF r b.val) ∧ VolumeEstimates (fun x => r x * b.val x) := by
    have h2 : MemLp (locF r b.val) 2 volume := by
      refine (prev b).mono' (contF hi (liftCut b)).aestronglyMeasurable (ae_of_all _ ?_)
      intro w
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (FPSymbol.rOne w))
    exact ⟨hi (liftCut b), (physicalL2 (hi (liftCut b)) h2).1, prev b, gains _ _, directEst (hi (liftCut b)) h2⟩
  refine ⟨?_, splitHeat e, ?_, improve e (contF hi (liftCut d)) (prev d)
    (prev (cutL hb d)) (fun i => prev (cutC hb d i))⟩
  · have hz (y : X n) : a (initial y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl (0 : ℝ)) (hp (hj (hs h))))
    refine ⟨hz,fun φ H => ?_⟩
    funext x
    simp [hz]
  · rintro b (rfl | ⟨i,rfl⟩)
    · exact src (cutL hb d)
    · exact src (cutC hb d i)

-- Cauchy–Schwarz converts the weighted L² estimates into the finitely
-- many L¹ moments needed for inversion at the requested derivative order.
lemma moments {F : E n → ℂ} (hc : Continuous F) {m j : ℕ}
    (he : energy m F) (hj : 2*(j + loss n) ≤ m) :
    Integrable (fun w => ‖w‖ ^ j * ‖F w‖) := by
  let l := loss n
  let b := fun w : E n => (1 + ‖w‖) ^ (-(l : ℝ))
  have hi : Integrable b := Measure.integrable_pow_neg_integrablePower volume
  have hb : MemLp b 2 volume := by
    apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    simp only [sq]
    refine hi.mul_bdd (c := 1) hi.aestronglyMeasurable (ae_of_all _ ?_)
    intro w
    unfold b
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
      (by simp)
  have hm := ((he.add he).const_mul ((2:ℝ)^l)).integrable_mul hb
  refine hm.mono' (((continuous_id.norm.pow _).mul hc.norm).aestronglyMeasurable) (ae_of_all _ ?_)
  intro w
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖w‖ ^ j * ‖F w‖ by positivity)]
  apply pow_mul_le_of_le_of_pow_mul_le (k := j) (l := l) (norm_nonneg _) (norm_nonneg _)
  · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (FPSymbol.rOne w))
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (FPSymbol.rNorm w) _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (FPSymbol.rOne w) hj

end Localize

open Metric
theorem localFP : ∀ (n : ℕ) (Ψ : X n → ℝ) (ρ : E n → ℝ) (ρ₀ : X n → ℝ),
    ContDiff ℝ ∞ Ψ →
    (∀ T : ℝ, 0 < T → IntegrableOn ρ {x | 0 < x none ∧ x none < T}) →
    WeakFP Ψ ρ ρ₀ →
    ∀ z ∈ posTime n, BootstrapAt ρ (drift Ψ) z ∧ ∃ (U : Set (E n)) (g : E n → ℂ),
      IsOpen U ∧ z ∈ U ∧ U ⊆ posTime n ∧ ContDiff ℝ ∞ g ∧
      (∀ᵐ x ∂volume.restrict U, (ρ x : ℂ) = g x) ∧
      (∀ x ∈ U, g x = ↑(g x).re ∧ ClassicalFP (drift Ψ) g x) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C := by

  intro n Ψ ρ ρ₀ hΨ hρ hw z hz
  have hz0 : 0 < z none := hz
  let T := z none + 1
  let S : Set (E n) := {x | 0 < x none ∧ x none < T}
  have ct : Continuous (fun x : E n => x none) := (EuclideanSpace.proj none).continuous
  have os : IsOpen S := (isOpen_lt continuous_const ct).inter (isOpen_lt ct continuous_const)
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (os.mem_nhds (show z ∈ S from ⟨hz0, lt_add_one _⟩))
  let b : ContDiffBump z := ⟨R/2/2,R/2,half_pos (half_pos hR),half_lt_self (half_pos hR)⟩
  let K := closedBall z R
  have hk : IsCompact K := isCompact_closedBall _ _
  have hpos : K ⊆ posTime n := fun _ hx => (hsub hx).1
  let r : E n → ℂ := fun x => ↑(S.indicator ρ x)
  have hr : Integrable r :=
    ((hρ T (by unfold T; linarith)).integrable_indicator os.measurableSet).ofReal
  have hr' (x : E n) (hx : x ∈ K) : r x = ↑(ρ x) := by
    simp [r, indicator_of_mem (hsub hx)]
  have hw' (a : Cut K) : (∫ x, r x * L (drift Ψ) a.val x) = 0 := by
    have he := (hw a.val a.property.1 (cutCompact hk a)).2
    have ini (y : X n) : a.val (initial y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hy
      have h := hpos (a.property.2 hy)
      exact (lt_irrefl (0 : ℝ)) h
    simp only [ini, zero_mul, integral_zero, add_zero] at he
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [Lzero (B := drift Ψ) (a := a.val) (mt (fun h => hpos (a.property.2 h)) hx), mul_zero])] at he
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) he
    dsimp only
    by_cases hx : x ∈ K
    · rw [hr' x hx]
    · rw [Lzero (B := drift Ψ) (a := a.val) (mt (@a.property.2 x) hx), mul_zero, mul_zero]
  let u : E n → ℂ := fun x => ↑(ρ x)
  have hi (a : Cut K) : Integrable (fun x => u x * a.val x) := by
    refine (cutInt hk hr a).congr (ae_of_all _ ?_)
    intro x
    dsimp only
    by_cases hx : x ∈ K
    · rw [hr' x hx]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@a.property.2 x) hx), mul_zero, mul_zero]
  have weak (a : Cut K) : (∫ x, u x * L (drift Ψ) a.val x) = 0 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ ?_)) (hw' a)
    intro x
    dsimp only
    by_cases hx : x ∈ K
    · rw [hr' x hx]
    · rw [Lzero (B := drift Ψ) (a := a.val) (mt (@a.property.2 x) hx), mul_zero, mul_zero]
  let s : ℕ → ℝ := fun m => R/2 + (R/2) / ((m : ℝ) + 1)
  have s0 : s 0 = R := by simp [s]
  have sa : StrictAnti s := by
    apply strictAnti_nat_of_succ_lt
    intro m
    unfold s
    apply add_lt_add_right
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by push_cast; linarith)
  have inner (m : ℕ) : R/2 ≤ s m := le_add_of_nonneg_right (by positivity)
  have sp (m : ℕ) : 0 < s m := (half_pos hR).trans_le (inner m)
  have sk (m : ℕ) : closedBall z (s m) ⊆ K :=
    closedBall_subset_closedBall ((sa.antitone (Nat.zero_le m)).trans_eq s0)
  have stages (m : ℕ) : Stage u (drift Ψ) (closedBall z (s (m+1))) m := by
    induction m with
    | zero =>
      apply nextStage hi (cdDrift hΨ) weak (sk 1) hpos
      intro d
      exact seed hi (cdDrift hΨ) weak ⟨d.val,d.property.1,d.property.2.trans (sk 1)⟩
    | succ m ih =>
      apply nextStage hi (cdDrift hΨ) weak (sk _) hpos
      intro d
      exact (ih d.val d.property.1 (d.property.2.trans
        (closedBall_subset_closedBall (sa (Nat.lt_succ_self _)).le))).2.2.2
  have result : BootstrapAt ρ (drift Ψ) z := by
    refine ⟨s,sa,sp,(sk 0).trans hpos,stages,?_⟩
    intro k
    let c : ContDiffBump z :=
      ⟨s (2*(k + loss n)+2),s (2*(k + loss n)+1),sp _,sa (Nat.lt_succ_self _)⟩
    let a : E n → ℂ := Complex.ofRealCLM ∘ c
    have hd : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp c.contDiff
    have hs : tsupport a ⊆ closedBall z (s (2*(k + loss n)+1)) :=
      (tsupport_comp_subset rfl _).trans (by rw [c.tsupport_eq])
    have hone : EqOn a (fun _ => 1) (ball z (s (2*(k + loss n)+2))) := by
      intro x hx
      change (c x : ℂ) = 1
      rw [c.one_of_mem_closedBall (ball_subset_closedBall hx), Complex.ofReal_one]
    let d : Cut K := ⟨a,hd,hs.trans (sk _)⟩
    have en := (stages (2*(k + loss n)) a hd hs).2.2.2
    have hm (j : ℕ) (hj : j ≤ k) :
        Integrable (fun w => ‖w‖ ^ j * ‖locF u a w‖) :=
      moments (contF hi d) en (by omega)
    have hf : Integrable (locF u a) := by
      apply (integrable_norm_iff (contF hi d).aestronglyMeasurable).mp
      simpa using hm 0 (Nat.zero_le k)
    have est := quantitativeInv (hi d) hf k hm _ (isCompact_closedBall z (s (2*(k + loss n)+2)))
    refine ⟨a,hd,hs,hone,hm k le_rfl,fun p => (est p).1,(est 2).2,?_⟩
    apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
    filter_upwards [invertLocal (hi d) hf] with x hx hy
    change u x * a x = _ at hx
    rw [hone hy, mul_one] at hx
    exact hx
  -- The fixed inner cutoff belongs to every stage. Thus all moments
  -- follow from the finite-order estimates on the shrinking balls.
  let a : Cut K := ⟨Complex.ofRealCLM ∘ b, Complex.ofRealCLM.contDiff.comp b.contDiff,
    (tsupport_comp_subset rfl _).trans (by rw [b.tsupport_eq]; exact closedBall_subset_closedBall (half_lt_self hR).le)⟩
  have hm (j : ℕ) : Integrable (fun w => ‖w‖ ^ j * ‖locF u a.val w‖) := by
    have hs : tsupport a.val ⊆ closedBall z (s (2*(j + loss n)+1)) :=
      by
        have hs0 : tsupport (Complex.ofRealCLM ∘ b) ⊆ tsupport b := tsupport_comp_subset rfl _
        rw [b.tsupport_eq] at hs0
        exact hs0.trans (closedBall_subset_closedBall (inner _))
    exact moments (contF hi a) (stages (2*(j + loss n)) a.val a.property.1 hs).2.2.2 (by omega)
  have hf : Integrable (locF u a.val) := by
    apply (integrable_norm_iff (contF hi a).aestronglyMeasurable).mp
    simpa using hm 0
  let g := 𝓕⁻ (locF u a.val)
  have hg : ContDiff ℝ ∞ g := by
    have hd : ContDiff ℝ ∞ (𝓕 (locF u a.val)) := Real.contDiff_fourier (fun j _ => hm j)
    unfold g
    rw [show 𝓕⁻ (locF u a.val) = (𝓕 (locF u a.val)) ∘ (fun x : E n => -x) from
      funext (Real.fourierInv_eq_fourier_neg _)]
    exact hd.comp contDiff_id.neg
  have he := invertLocal (hi a) hf
  let U := ball z b.rIn
  have hu : IsOpen U := isOpen_ball
  have huk : U ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (b.rIn_lt_rOut.le.trans (half_lt_self hR).le))
  have he' : u =ᵐ[volume.restrict U] g := by
    apply (ae_restrict_iff' hu.measurableSet).mpr
    filter_upwards [he] with x hx hxu
    have ha : a.val x = 1 := by
      change (b x : ℂ) = 1
      rw [b.one_of_mem_closedBall (ball_subset_closedBall hxu), Complex.ofReal_one]
    rw [ha, mul_one] at hx
    exact hx
  have heρ : (fun x => (ρ x : ℂ)) =ᵐ[volume.restrict U] g := by
    exact he'
  have hre : g =ᵐ[volume.restrict U] (fun x => ↑(g x).re) := by
    filter_upwards [heρ] with x hx
    simp [← hx]
  refine ⟨result,U,g,hu,mem_ball_self b.rIn_pos,huk.trans hpos,hg,heρ,fun x hx =>
    ⟨Measure.eqOn_open_of_ae_eq hre hu hg.continuous.continuousOn
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hg.continuous)).continuousOn hx,
      classical_of_weak hu (cdDrift hΨ) hg ?_ x hx⟩,
    fun k => ⟨_, (quantitativeInv (hi a) hf k (fun j _ => hm j) K hk 2).2⟩⟩
  intro φ hd _ hs
  refine Eq.trans (integral_congr_ae ?_) (weak ⟨φ,hd,hs.trans huk⟩)
  filter_upwards [(ae_restrict_iff' hu.measurableSet).mp he'] with y hy
  by_cases h : y ∈ U
  · exact congrArg (fun c => c * L (drift Ψ) φ y) (hy h).symm
  · rw [Lzero (B := drift Ψ) (a := φ) (mt (@hs y) h), mul_zero, mul_zero]

open scoped Topology
lemma classical_congr {n : ℕ} {x : E n} {B : Fin n → E n → ℂ} {f g : E n → ℂ}
    (he : f =ᶠ[𝓝 x] g) (hp : ClassicalFP B g x) : ClassicalFP B f x := by
  have de (j : Option (Fin n)) : D j f =ᶠ[𝓝 x] D j g := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    simp only [D, hy]
  unfold ClassicalFP at *
  rw [(de none).eq_of_nhds, hp]
  apply Finset.sum_congr rfl
  intro i _
  have hm : (fun y => f y * B i y) =ᶠ[𝓝 x] (fun y => g y * B i y) :=
    he.mul (EventuallyEq.refl _ _)
  unfold D at *
  rw [(de (some i)).fderiv_eq, hm.fderiv_eq]

theorem OMA.solution : type_of% @OMA.S_mo_181603.main := by
  classical
  intro n Ψ ρ ρ₀ hΨ hρ hw
  refine ⟨?_, ?_⟩
  · exact fun z hz => (localFP n Ψ ρ ρ₀ hΨ hρ hw z hz).1
  have loc := fun z : posTime n => (localFP n Ψ ρ ρ₀ hΨ hρ hw z z.property).2
  choose U g h using loc
  let f : E n → ℂ := fun x => if hx : x ∈ posTime n then g ⟨x,hx⟩ x else 0
  have ho (z : posTime n) := (h z).1
  have hz (z : posTime n) := (h z).2.1
  have hs (z : posTime n) := (h z).2.2.1
  have hg (z : posTime n) := (h z).2.2.2.1
  have ha (z : posTime n) : (fun x => (ρ x : ℂ)) =ᵐ[volume.restrict (U z)] g z :=
    (h z).2.2.2.2.1
  have eq (z : posTime n) : EqOn f (g z) (U z) := by
    intro y hy
    let w : posTime n := ⟨y, hs z hy⟩
    have he : g w =ᵐ[volume.restrict (U w ∩ U z)] g z :=
      by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (ha w),
          ae_restrict_of_ae_restrict_of_subset inter_subset_right (ha z)] with t hw hz
        exact hw.symm.trans hz
    dsimp only [f]
    rw [dif_pos (hs z hy)]
    exact Measure.eqOn_open_of_ae_eq he ((ho w).inter (ho z)) (hg w).continuous.continuousOn
      (hg z).continuous.continuousOn (show y ∈ U w ∩ U z from ⟨hz w,hy⟩)
  have ev (z : posTime n) : f =ᶠ[𝓝 (z : E n)] g z := mem_of_superset ((ho z).mem_nhds (hz z)) (fun _ hy => eq z hy)
  have hd (x : E n) (hx : x ∈ posTime n) : ContDiffAt ℝ ∞ f x :=
    (hg ⟨x,hx⟩).contDiffAt.congr_of_eventuallyEq (ev ⟨x,hx⟩)
  refine ⟨f, ?_, fun x hx => (hd x hx).contDiffWithinAt, ?_, ?_⟩
  · obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
    have cover : posTime n ⊆ ⋃ z ∈ T, U z := by
      rw [he]
      exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hz ⟨x,hx⟩⟩
    apply ae_restrict_of_ae_restrict_of_subset cover
    apply (ae_restrict_biUnion_iff U ht _).mpr
    intro z _
    filter_upwards [ha z, ae_restrict_mem (ho z).measurableSet] with x hx hy
    exact hx.trans (eq z hy).symm
  · intro x hx
    let z : posTime n := ⟨x,hx⟩
    obtain ⟨hr,hp⟩ := (h z).2.2.2.2.2.1 x (hz z)
    exact ⟨by rw [show f x = g z x from (ev z).eq_of_nhds]; exact hr, classical_congr (ev z) hp⟩
  · intro k p K hk hsub
    have hc : ContinuousOn (iteratedFDeriv ℝ k f) K := fun x hx =>
      ((hd x (hsub hx)).continuousAt_iteratedFDeriv (k := k) (by
        exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))).continuousWithinAt
    -- Patch the actual inversion bounds. Continuity is only needed here
    -- for measurability, not to deduce the estimates by compactness.
    have bounds : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
      refine hk.induction_on (p := fun S => ∃ C : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C)
        ⟨0,by simp⟩ ?_ ?_ ?_
      · rintro S T hST ⟨c,hc'⟩
        exact ⟨c,fun x hx => hc' x (hST hx)⟩
      · rintro S T ⟨a,ha'⟩ ⟨b,hb'⟩
        refine ⟨max a b, ?_⟩
        rintro x (hx | hx)
        · exact (ha' x hx).trans (le_max_left _ _)
        · exact (hb' x hx).trans (le_max_right _ _)
      · intro x hx
        let z : posTime n := ⟨x,hsub hx⟩
        obtain ⟨C,hC⟩ := (h z).2.2.2.2.2.2 k
        refine ⟨U z, mem_nhdsWithin_of_mem_nhds ((ho z).mem_nhds (hz z)), C, ?_⟩
        intro y hy
        have he : f =ᶠ[𝓝 y] g z :=
          mem_of_superset ((ho z).mem_nhds hy) (fun _ ht => eq z ht)
        rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
        exact hC y
    obtain ⟨C,hC⟩ := bounds
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
    exact MemLp.of_bound (hc.aestronglyMeasurable hk.measurableSet) C
      ((ae_restrict_mem hk.measurableSet).mono hC)
