import OMAStatements.S_mo_278987
import Mathlib.Probability.Distributions.Fernique

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ComplexConjugate Topology InnerProductSpace

namespace OMA.S_mo_278987

private instance : IsProbabilityMeasure intervalVolume :=
  ⟨by simp [intervalVolume, Real.volume_Icc]⟩

private theorem gaussianChar {σ : ℝ} {ν : Measure ℂ} (hν : IsCircularGaussian σ ν)
    (a t : ℂ) : charFun (ν.map (a * ·)) t =
      Complex.exp (-((σ * ‖a‖ * ‖t‖ : ℝ) : ℂ) ^ 2 / 2) := by
  have hInner (z : ℂ) : ⟪a * z, t⟫_ℝ = ⟪z, conj a * t⟫_ℝ := by
    simp only [real_inner_eq_re_inner ℂ, RCLike.inner_apply, map_mul]
    congr 1
    ac_rfl
  have hMeas : AEMeasurable (a * ·) ν := (measurable_const_mul a).aemeasurable
  have hCont : Continuous (fun z : ℂ ↦ Complex.exp ((↑⟪z, t⟫_ℝ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  have heq : charFun (ν.map (a * ·)) t = charFun ν (conj a * t) := by
    rw [charFun_apply, charFun_apply, integral_map hMeas hCont.aestronglyMeasurable]
    simp_rw [hInner]
  rw [heq, hν]
  simp [mul_assoc]

private theorem sumLaw
    (σ : ℝ) (g : ℕ → ℝ → ℂ) (hg : ∀ n, AEMeasurable (g n) intervalVolume)
    (hi : iIndepFun g intervalVolume) (hl : ∀ n, IsCircularGaussian σ (intervalVolume.map (g n)))
    (a : ℕ → ℂ) (s : Finset ℕ) :
    intervalVolume.map (fun x ↦ ∑ i ∈ s, a i * g i x) =
      intervalVolume.map (fun x ↦ (√(∑ i ∈ s, ‖a i‖ ^ 2)) • g 0 x) := by
  have ham : ∀ i, AEMeasurable (fun x ↦ a i * g i x) intervalVolume :=
    fun i ↦ (hg i).const_mul _
  have hai : iIndepFun (fun i x ↦ a i * g i x) intervalVolume :=
    hi.comp (fun i z ↦ a i * z) (fun i ↦ measurable_const_mul (a i))
  apply Measure.ext_of_charFun
  ext t
  rw [(hai.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i _ ↦ ham i)]
  have h (i : ℕ) (b : ℂ) (t : ℂ) :
      charFun (intervalVolume.map (fun x ↦ b * g i x)) t =
        Complex.exp (-((σ * ‖b‖ * ‖t‖ : ℝ) : ℂ) ^ 2 / 2) := by
    rw [show (fun x ↦ b * g i x) = (b * ·) ∘ g i from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul b).aemeasurable (hg i)]
    exact gaussianChar (hl i) b t
  rw [show (fun x ↦ (√(∑ i ∈ s, ‖a i‖ ^ 2)) • g 0 x) =
      (fun x ↦ (↑(√(∑ i ∈ s, ‖a i‖ ^ 2)) : ℂ) * g 0 x) from rfl, h]
  simp_rw [Finset.prod_apply, h, ← Complex.exp_sum]
  congr 1
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.ofReal_mul]
  have hn : (↑(√(∑ i ∈ s, ‖a i‖ ^ 2)) : ℂ) ^ 2 =
      ∑ i ∈ s, (↑‖a i‖ : ℂ) ^ 2 := by
    simp_rw [← Complex.ofReal_pow, Real.sq_sqrt
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖a i‖), Complex.ofReal_sum]
  rw [mul_pow, mul_pow, hn]
  simp only [mul_pow, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_div]

private theorem gaussianRotation {σ : ℝ} {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hν : IsCircularGaussian σ ν) (θ : ℝ) :
    (ν.prod ν).map (ContinuousLinearMap.rotation θ) = ν.prod ν := by
  have h (L : StrongDual ℝ ℂ) :
      charFunDual ν L = Complex.exp (-((σ * ‖L‖ : ℝ) : ℂ) ^ 2 / 2) := by
    rw [← charFun_toDual_symm_eq_charFunDual, hν, LinearIsometryEquiv.norm_map]
  apply Measure.ext_of_charFunDual
  ext L
  simp only [charFunDual_map, charFunDual_prod, h, ← Complex.exp_add]
  let A := L.comp (.inl ℝ ℂ ℂ)
  let B := L.comp (.inr ℝ ℂ ℂ)
  have h₁ : (L.comp (.rotation θ)).comp (.inl ℝ ℂ ℂ) =
      Real.cos θ • A - Real.sin θ • B := by
    ext x
    have e₁ : L (Real.cos θ • x, 0) = Real.cos θ * L (x, 0) := by
      simpa only [Prod.smul_mk, smul_zero, smul_eq_mul] using L.map_smul (Real.cos θ) (x, 0)
    have e₂ : L (0, Real.sin θ • x) = Real.sin θ * L (0, x) := by
      simpa only [Prod.smul_mk, smul_zero, smul_eq_mul] using L.map_smul (Real.sin θ) (0, x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.rotation_apply, smul_zero, add_zero, neg_smul, A, B]
    change L (Real.cos θ • x, -(Real.sin θ • x)) = _
    rw [show (Real.cos θ • x, -(Real.sin θ • x)) =
      (Real.cos θ • x, 0) - (0, Real.sin θ • x) by simp, map_sub, e₁, e₂]
    rfl
  have h₂ : (L.comp (.rotation θ)).comp (.inr ℝ ℂ ℂ) =
      Real.sin θ • A + Real.cos θ • B := by
    ext x
    have e₁ : L (Real.sin θ • x, 0) = Real.sin θ * L (x, 0) := by
      simpa only [Prod.smul_mk, smul_zero, smul_eq_mul] using L.map_smul (Real.sin θ) (x, 0)
    have e₂ : L (0, Real.cos θ • x) = Real.cos θ * L (0, x) := by
      simpa only [Prod.smul_mk, smul_zero, smul_eq_mul] using L.map_smul (Real.cos θ) (0, x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.rotation_apply, smul_zero, zero_add, A, B]
    change L (Real.sin θ • x, Real.cos θ • x) = _
    rw [show (Real.sin θ • x, Real.cos θ • x) =
      (Real.sin θ • x, 0) + (0, Real.cos θ • x) by simp, map_add, e₁, e₂]
    rfl
  rw [h₁, h₂]
  have hnorm :
      ‖Real.cos θ • A - Real.sin θ • B‖ ^ 2 + ‖Real.sin θ • A + Real.cos θ • B‖ ^ 2 =
        ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    let F := (InnerProductSpace.toDual ℝ ℂ).symm
    simp_rw [← F.norm_map, F.map_sub, F.map_add, F.map_smul,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linear_combination
      (⟪F A, F A⟫_ℝ + ⟪F B, F B⟫_ℝ) * Real.cos_sq_add_sin_sq θ
  have hscaled :
      - (σ * ‖Real.cos θ • A - Real.sin θ • B‖) ^ 2 / 2 +
        - (σ * ‖Real.sin θ • A + Real.cos θ • B‖) ^ 2 / 2 =
      - (σ * ‖A‖) ^ 2 / 2 + - (σ * ‖B‖) ^ 2 / 2 := by
    linear_combination -(σ ^ 2 / 2) * hnorm
  congr 1
  exact_mod_cast hscaled

private theorem gaussianMemLp {p : ℝ} {σ : ℝ} {g : ℝ → ℂ}
    (hg : AEMeasurable g intervalVolume) (hl : IsCircularGaussian σ (intervalVolume.map g)) :
    MemLp g (ENNReal.ofReal p) intervalVolume := by
  by_cases hp : 0 < p
  swap
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp), memLp_zero_iff_aestronglyMeasurable]
    exact hg.aestronglyMeasurable
  let _ := Measure.isProbabilityMeasure_map hg
  obtain ⟨C, hC, hInt⟩ := exists_integrable_exp_sq_of_map_rotation_eq_self
    (gaussianRotation hl (-(Real.pi / 4)))
  have he : Integrable (fun x ↦ Real.exp (C * ‖g x‖ ^ 2)) intervalVolume :=
    hInt.comp_aemeasurable hg
  obtain ⟨n, hn⟩ := exists_nat_gt p
  let K : ℝ := (n.factorial : ℝ) / C ^ n
  have hK : 0 ≤ K := by positivity
  have hpow (x : ℝ) :
      ‖g x‖ ^ p ≤ 1 + K * Real.exp (C * ‖g x‖ ^ 2) := by
    let t := ‖g x‖
    have ht : 0 ≤ t := norm_nonneg _
    change t ^ p ≤ 1 + K * Real.exp (C * t ^ 2)
    by_cases h : t ≤ 1
    · have hle : t ^ p ≤ 1 := Real.rpow_le_one ht h hp.le
      exact hle.trans (le_add_of_nonneg_right (by positivity))
    · have hle : t ^ p ≤ (t ^ 2) ^ n := by
        rw [← pow_mul, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hexp := Real.pow_div_factorial_le_exp (x := C * t ^ 2) (by positivity) n
      have hle' : (t ^ 2) ^ n ≤ K * Real.exp (C * t ^ 2) := by
        have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
        have hC' : 0 < C ^ n := pow_pos hC _
        rw [mul_pow, div_le_iff₀ hfac] at hexp
        dsimp [K]
        rw [div_mul_eq_mul_div, le_div_iff₀ hC']
        simpa only [mul_comm] using hexp
      exact (hle.trans hle').trans (le_add_of_nonneg_left zero_le_one)
  have hrpow : Integrable (fun x ↦ ‖g x‖ ^ p) intervalVolume :=
    ((integrable_const 1).add (he.const_mul K)).mono
      (hg.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Real.norm_of_nonneg (by positivity)]
        exact hpow x)
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  apply (memLp_norm_rpow_iff (q := ENNReal.ofReal p) hg.aestronglyMeasurable hp'
    ENNReal.ofReal_ne_top).1
  rw [div_eq_mul_inv, ENNReal.mul_inv_cancel hp' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, memLp_one_iff_integrable]
  exact hrpow

private theorem gaussianMomentPos {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) {g : ℝ → ℂ}
    (hg : AEMeasurable g intervalVolume) (hl : IsCircularGaussian σ (intervalVolume.map g)) :
    0 < moment g p := by
  refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm ?_)
  intro hz
  have h : g =ᵐ[intervalVolume] 0 :=
    (lpNorm_eq_zero (gaussianMemLp hg hl) (by simpa using hp)).1 hz
  have hd : intervalVolume.map g = Measure.dirac 0 := by
    rw [Measure.map_congr h]
    change intervalVolume.map (fun _ ↦ (0 : ℂ)) = _
    simp
  have hc := hl 1
  rw [hd] at hc
  have hc' : (1 : ℝ) = Real.exp (-σ ^ 2 / 2) := by
    have he : Complex.exp (- (σ : ℂ) ^ 2 / 2) = (Real.exp (-σ ^ 2 / 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    simp only [norm_one, mul_one, charFun_apply, integral_dirac, inner_zero_left,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hc
    rw [he] at hc
    exact_mod_cast hc
  have hneg : -σ ^ 2 / 2 < 0 := by nlinarith [sq_pos_of_pos hσ]
  exact (ne_of_lt (Real.exp_lt_one_iff.mpr hneg)) hc'.symm

private theorem finiteNorm {p σ : ℝ}
    {g : ℕ → ℝ → ℂ} (hg : ∀ n, AEMeasurable (g n) intervalVolume)
    (hi : iIndepFun g intervalVolume) (hl : ∀ n, IsCircularGaussian σ (intervalVolume.map (g n)))
    (a : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ i ∈ s, a i • (gaussianMemLp (p := p) (hg i) (hl i)).toLp (g i)‖ =
      moment (g 0) p * √(∑ i ∈ s, ‖a i‖ ^ 2) := by
  have ha : AEMeasurable (fun x ↦ ∑ i ∈ s, a i * g i x) intervalVolume :=
    by
      rw [show (fun x ↦ ∑ i ∈ s, a i * g i x) = ∑ i ∈ s, (fun x ↦ a i * g i x) by
        ext x
        rw [Finset.sum_apply]]
      exact Finset.aemeasurable_sum s fun i _ ↦ (hg i).const_mul (a i)
  have hs : AEMeasurable (fun x ↦ (√(∑ i ∈ s, ‖a i‖ ^ 2)) • g 0 x) intervalVolume :=
    (hg 0).const_smul (√(∑ i ∈ s, ‖a i‖ ^ 2))
  have hae : ((∑ i ∈ s, a i • (gaussianMemLp (p := p) (hg i) (hl i)).toLp (g i) :
      GaussianLp p) : ℝ → ℂ) =ᵐ[intervalVolume] fun x ↦ ∑ i ∈ s, a i * g i x := by
    clear ha hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ (ENNReal.ofReal p) intervalVolume
    | insert i s his ih =>
      rw [Finset.sum_insert his]
      filter_upwards [Lp.coeFn_add (a i • (gaussianMemLp (p := p) (hg i) (hl i)).toLp (g i))
        (∑ j ∈ s, a j • (gaussianMemLp (p := p) (hg j) (hl j)).toLp (g j)),
        Lp.coeFn_smul (a i) ((gaussianMemLp (p := p) (hg i) (hl i)).toLp (g i)),
        MemLp.coeFn_toLp (gaussianMemLp (p := p) (hg i) (hl i)), ih] with x h₁ h₂ h₃ h₄
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, Finset.sum_insert his]
      rfl
  have hMap {f : ℝ → ℂ} (hf : AEMeasurable f intervalVolume) :
      eLpNorm (id : ℂ → ℂ) (ENNReal.ofReal p) (intervalVolume.map f) =
        eLpNorm f (ENNReal.ofReal p) intervalVolume :=
    eLpNorm_map_measure aestronglyMeasurable_id hf
  rw [Lp.norm_def, eLpNorm_congr_ae hae, ← hMap ha, sumLaw σ g hg hi hl, hMap hs]
  change (eLpNorm ((√(∑ i ∈ s, ‖a i‖ ^ 2)) • g 0) (ENNReal.ofReal p) intervalVolume).toReal = _
  have hsm : AEStronglyMeasurable ((√(∑ i ∈ s, ‖a i‖ ^ 2)) • g 0) intervalVolume :=
    hs.aestronglyMeasurable
  rw [toReal_eLpNorm hsm, lpNorm_const_smul]
  change ‖√(∑ i ∈ s, ‖a i‖ ^ 2)‖ * moment (g 0) p = _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]

private theorem existsSynthesis
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (v : ℕ → E) (c : ℝ) (hc : 0 < c)
    (hn : ∀ (a : ℕ → ℂ) (s : Finset ℕ),
      ‖∑ i ∈ s, a i • v i‖ = c * √(∑ i ∈ s, ‖a i‖ ^ 2)) :
    ∃ J : Coefficients →L[ℂ] E,
      (∀ n, J (lp.single 2 n 1) = v n) ∧ ∀ a, ‖J a‖ = c * ‖a‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h₂ (a : Coefficients) (s : Finset ℕ) :
      ‖∑ i ∈ s, lp.single 2 i (a i)‖ = √(∑ i ∈ s, ‖a i‖ ^ 2) := by
    have he := lp.norm_sum_single hp (fun i ↦ (a i : ℂ)) s
    have he' : ‖∑ i ∈ s, lp.single 2 i (a i)‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using he
    rw [← he', Real.sqrt_sq (norm_nonneg _)]
  have hS (a : Coefficients) : Summable (fun n ↦ a n • v n) := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp
      (lp.hasSum_single (by norm_num) a).summable (ε / c) (div_pos hε hc)
    refine ⟨s, fun t ht ↦ ?_⟩
    rw [hn, ← h₂, mul_comm, ← lt_div_iff₀ hc]
    exact hs t ht
  let L : Coefficients →ₗ[ℂ] E :=
    { toFun := fun a ↦ ∑' n, a n • v n
      map_add' := fun a b ↦ by
        simpa [lp.coeFn_add, add_smul] using (hS a).tsum_add (hS b)
      map_smul' := fun z a ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simpa only [mul_smul, smul_eq_mul] using (hS a).tsum_const_smul z }
  have hL (a : Coefficients) : ‖L a‖ = c * ‖a‖ := by
    change ‖∑' n, a n • v n‖ = _
    have ht := (lp.hasSum_single (by norm_num) a).tendsto_sum_nat.norm.const_mul c
    have he (s : Finset ℕ) :
        ‖∑ i ∈ s, a i • v i‖ = c * ‖∑ i ∈ s, lp.single 2 i (a i)‖ :=
      (hn a s).trans (congrArg (c * ·) (h₂ a s).symm)
    exact tendsto_nhds_unique ((hS a).hasSum.tendsto_sum_nat.norm)
      (ht.congr fun n ↦ (he (Finset.range n)).symm)
  refine ⟨L.mkContinuous c (fun a ↦ (hL a).le), ?_, hL⟩
  intro n
  change (∑' i, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 i • v i) = v n
  rw [tsum_eq_single n]
  · simp
  · intro i hi
    rw [lp.single_apply_ne _ _ _ hi, zero_smul]

private theorem normLpIntegral {p : ℝ} (hp : 0 < p) (f : GaussianLp p) :
    ‖f‖ = (∫ x, ‖f x‖ ^ p ∂intervalVolume) ^ (1 / p) := by
  rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable f),
    lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp)
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp.le, one_div]

private theorem memLpConj {r : ℝ≥0∞} {f : ℝ → ℂ} (hf : MemLp f r intervalVolume) :
    MemLp (fun x ↦ conj (f x)) r intervalVolume :=
  hf.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
    (Eventually.of_forall fun _ ↦ by simp)

private theorem pairingBound {p q : ℝ} (hpq : p.HolderConjugate q)
    (f : GaussianLp p) (g : GaussianLp q) :
    ‖∫ x, conj (g x) * f x ∂intervalVolume‖ ≤ ‖f‖ * ‖g‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj, mul_comm ‖(g _)‖]
  rw [normLpIntegral hpq.pos f, normLpIntegral hpq.symm.pos g]
  exact integral_mul_norm_le_Lp_mul_Lq hpq (Lp.memLp f) (Lp.memLp g)

private noncomputable def pairing {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hpq : p.HolderConjugate q) :
    GaussianLp p →L[ℂ] GaussianLp q →L⋆[ℂ] ℂ := by
  letI := hpq.symm.ennrealOfReal
  have hint (f : GaussianLp p) (g : GaussianLp q) :
      Integrable (fun x ↦ conj (g x) * f x) intervalVolume :=
    (memLpConj (Lp.memLp g)).integrable_mul (Lp.memLp f)
  let L : GaussianLp p →ₗ[ℂ] GaussianLp q →ₛₗ[starRingEnd ℂ] ℂ := by
    refine LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
      (fun f g ↦ ∫ x, conj (g x) * f x ∂intervalVolume) ?_ ?_ ?_ ?_
    · intro f₁ f₂ g
      rw [← integral_add (hint f₁ g) (hint f₂ g)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
      rw [hx, Pi.add_apply, mul_add]
    · intro z f g
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul z f] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · intro f g₁ g₂
      rw [← integral_add (hint f g₁) (hint f g₂)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
      rw [hx, Pi.add_apply, map_add, add_mul]
    · intro z f g
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul z g] with x hx
      simp [hx, mul_assoc]
  exact L.mkContinuous₂ 1 fun f g ↦ by
    change ‖∫ x, conj (g x) * f x ∂intervalVolume‖ ≤ 1 * ‖f‖ * ‖g‖
    simpa only [one_mul] using pairingBound hpq f g

private theorem existsAnalysis
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hpq : p.HolderConjugate q) (J : Coefficients →L[ℂ] GaussianLp q)
    {g : ℕ → ℝ → ℂ} (hJ : ∀ n, (J (lp.single 2 n 1) : ℝ → ℂ) =ᵐ[intervalVolume] g n)
    {c : ℝ} (hc : 0 ≤ c) (hn : ∀ a, ‖J a‖ = c * ‖a‖) :
    ∃ T : GaussianLp p →L[ℂ] Coefficients, ‖T‖ ≤ c ∧
      ∀ f n, T f n = ∫ x, conj (g n x) * f x ∂intervalVolume := by
  let e (n : ℕ) : Coefficients := lp.single 2 n 1
  let z (f : GaussianLp p) (n : ℕ) := pairing hpq f (J (e n))
  have hsum (f : GaussianLp p) (s : Finset ℕ) :
      ∑ i ∈ s, ‖z f i‖ ^ 2 ≤ (c * ‖f‖) ^ 2 := by
    let a : Coefficients := ∑ i ∈ s, lp.single 2 i (z f i)
    let D : ℝ := √(∑ i ∈ s, ‖z f i‖ ^ 2)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hD2 : D ^ 2 = ∑ i ∈ s, ‖z f i‖ ^ 2 := Real.sq_sqrt (by positivity)
    have ha₂ : ‖a‖ ^ 2 = D ^ 2 := by
      rw [hD2]
      have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) (z f) s
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    have ha : ‖a‖ = D := (sq_eq_sq₀ (norm_nonneg _) hD).mp ha₂
    have hpair : pairing hpq f (J a) = ((D ^ 2 : ℝ) : ℂ) := by
      rw [hD2, Complex.ofReal_sum]
      change pairing hpq f (J (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (z f i))) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hei : (lp.single 2 i (z f i) : Coefficients) = z f i • e i := by
        change lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (z f i) = z f i • lp.single 2 i 1
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hei, map_smul, map_smulₛₗ]
      change conj (z f i) * z f i = _
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hb := pairingBound hpq f (J a)
    change ‖pairing hpq f (J a)‖ ≤ _ at hb
    rw [hpair, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hn, ha] at hb
    have hDc : D ≤ c * ‖f‖ := by
      by_cases hzero : D = 0
      · rw [hzero]; positivity
      · have hD' : 0 < D := lt_of_le_of_ne hD (Ne.symm hzero)
        apply (mul_le_mul_iff_left₀ hD').mp
        calc
          D * D = D ^ 2 := (pow_two D).symm
          _ ≤ ‖f‖ * (c * D) := hb
          _ = _ := by ring
    rw [← hD2]
    exact pow_le_pow_left₀ hD hDc _
  have hs' (f : GaussianLp p) (s : Finset ℕ) :
      ∑ i ∈ s, ‖z f i‖ ^ (2 : ℝ≥0∞).toReal ≤ (c * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum f s
  let U (f : GaussianLp p) : Coefficients := ⟨z f, memℓp_gen' (hs' f)⟩
  have hU (f : GaussianLp p) : ‖U f‖ ≤ c * ‖f‖ :=
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (hs' f)
  let L : GaussianLp p →ₗ[ℂ] Coefficients :=
    { toFun := U
      map_add' := fun f₁ f₂ ↦ by
        ext n
        change pairing hpq (f₁ + f₂) (J (e n)) =
          pairing hpq f₁ (J (e n)) + pairing hpq f₂ (J (e n))
        simp
      map_smul' := fun c f ↦ by
        ext n
        change pairing hpq (c • f) (J (e n)) = c • pairing hpq f (J (e n))
        simp }
  refine ⟨L.mkContinuous c hU, LinearMap.mkContinuous_norm_le _ hc _, ?_⟩
  intro f n
  change (∫ x, conj (J (e n) x) * f x ∂intervalVolume) = _
  apply integral_congr_ae
  filter_upwards [hJ n] with x hx
  rw [show J (e n) x = g n x from hx]

private theorem normingInput {p q : ℝ} (hpq : p.HolderConjugate q)
    {g : ℝ → ℂ} (hg : MemLp g (ENNReal.ofReal q) intervalVolume) :
    ∃ f : GaussianLp p,
      ‖f‖ = (moment g q) ^ (q - 1) ∧
      (∫ x, conj (g x) * f x ∂intervalVolume) = ((moment g q) ^ q : ℝ) := by
  let w : ℝ → ℂ := fun x ↦ (‖g x‖ ^ (q - 2) : ℝ) • g x
  have hnorm (x : ℝ) : ‖w x‖ = ‖g x‖ ^ (q - 1) := by
    by_cases hx : g x = 0
    · simp [w, hx, Real.zero_rpow hpq.symm.sub_one_ne_zero]
    · rw [show ‖w x‖ = ‖(‖g x‖ ^ (q - 2) : ℝ) • g x‖ from rfl,
        norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        _ = ‖g x‖ ^ (q - 2) * ‖g x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (norm_pos_iff.mpr hx)]; congr 1; ring
  have hdiv : ENNReal.ofReal q / ENNReal.ofReal (q - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_div_of_pos hpq.symm.sub_one_pos, ← hpq.symm.conjugate_eq]
  have hrpow : MemLp (fun x ↦ ‖g x‖ ^ (q - 1)) (ENNReal.ofReal p) intervalVolume := by
    simpa only [hdiv, ENNReal.toReal_ofReal hpq.symm.sub_one_pos.le] using
      hg.norm_rpow_div (ENNReal.ofReal (q - 1))
  have hw : MemLp w (ENNReal.ofReal p) intervalVolume :=
    hrpow.of_le ((hg.1.norm.aemeasurable.pow_const (q - 2)).aestronglyMeasurable.smul hg.1)
      (Eventually.of_forall fun x ↦ by rw [hnorm, Real.norm_of_nonneg (by positivity)])
  let f := hw.toLp w
  have hf : f =ᵐ[intervalVolume] w := hw.coeFn_toLp
  let m := ∫ x, ‖g x‖ ^ q ∂intervalVolume
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ by positivity
  have hmoment : moment g q = m ^ (1 / q) := by
    unfold moment
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hpq.symm.pos)
      ENNReal.ofReal_ne_top hg.1, ENNReal.toReal_ofReal hpq.symm.nonneg, one_div]
  have hprod (x : ℝ) : conj (g x) * w x = ((‖g x‖ ^ q : ℝ) : ℂ) := by
    by_cases hx : g x = 0
    · simp [w, hx, Real.zero_rpow hpq.symm.ne_zero]
    · change conj (g x) * ((‖g x‖ ^ (q - 2) : ℝ) * g x) = _
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, ← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx)]
      congr 2
      ring
  refine ⟨f, ?_, ?_⟩
  · rw [normLpIntegral hpq.pos, hmoment, ← Real.rpow_mul hm]
    have hp : (1 / q) * (q - 1) = 1 / p := by
      rw [← hpq.symm.div_conj_eq_sub_one]
      field_simp [hpq.ne_zero, hpq.symm.ne_zero]
    rw [hp]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx, hnorm, ← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj]
  · have he : (∫ x, conj (g x) * f x ∂intervalVolume) =
        ∫ x, ((‖g x‖ ^ q : ℝ) : ℂ) ∂intervalVolume := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx, hprod]
    rw [he, integral_complex_ofReal, hmoment, ← Real.rpow_mul hm,
      one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]

private theorem eqOnSingles {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : Coefficients →L[ℂ] E)
    (h : ∀ n, A (lp.single 2 n 1) = B (lp.single 2 n 1)) :
    A = B := by
  ext a : 1
  have hs := (lp.hasSum_single (by norm_num) a)
  have he (n : ℕ) : (lp.single 2 n (a n) : Coefficients) = a n • lp.single 2 n 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hAB : (fun n ↦ A (lp.single 2 n (a n))) = fun n ↦ B (lp.single 2 n (a n)) := by
    funext n
    simp only [he, map_smul, h n]
  exact (hAB ▸ A.hasSum hs).unique (B.hasSum hs)

private theorem gaussianCenter {σ : ℝ} {g : ℝ → ℂ}
    (hg : AEMeasurable g intervalVolume) (hl : IsCircularGaussian σ (intervalVolume.map g)) :
    ∫ x, g x ∂intervalVolume = 0 := by
  have hneg : intervalVolume.map (fun x ↦ -g x) = intervalVolume.map g := by
    apply Measure.ext_of_charFun
    ext t
    rw [show (fun x ↦ -g x) = ((-1 : ℂ) * ·) ∘ g by ext x; simp,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hg, gaussianChar hl, hl]
    simp
  have he : (∫ x, -g x ∂intervalVolume) = ∫ x, g x ∂intervalVolume := by
    calc
      _ = ∫ z, (id : ℂ → ℂ) z ∂(intervalVolume.map (fun x ↦ -g x)) :=
        (integral_map (hg.neg) aestronglyMeasurable_id).symm
      _ = _ := by rw [hneg, integral_map hg aestronglyMeasurable_id]; rfl
  rw [integral_neg] at he
  linear_combination -(1 / 2 : ℂ) * he

private theorem gaussianCovariance
    {σ : ℝ} {g : ℕ → ℝ → ℂ} (hg : ∀ n, AEMeasurable (g n) intervalVolume)
    (hi : iIndepFun g intervalVolume)
    (hl : ∀ n, IsCircularGaussian σ (intervalVolume.map (g n))) (n m : ℕ) :
    (∫ x, conj (g n x) * g m x ∂intervalVolume) =
      (↑(moment (g 0) 2 ^ 2) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1 n := by
  by_cases h : n = m
  · subst m
    rw [lp.single_apply_self, mul_one]
    have hLaw : intervalVolume.map (g n) = intervalVolume.map (g 0) := by
      apply Measure.ext_of_charFun
      ext t
      rw [hl n, hl 0]
    have hEq : (∫ x, ‖g n x‖ ^ 2 ∂intervalVolume) =
        ∫ x, ‖g 0 x‖ ^ 2 ∂intervalVolume := by
      rw [← integral_map (hg n) (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop),
        hLaw, integral_map (hg 0) (by fun_prop)]
    let M := ∫ x, ‖g 0 x‖ ^ 2 ∂intervalVolume
    have hmoment : moment (g 0) 2 = √M := by
      unfold moment
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofReal_ne_top
        (hg 0).aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
      simp only [Real.rpow_two]
      change M ^ (2 : ℝ)⁻¹ = √M
      rw [Real.sqrt_eq_rpow]
      norm_num [one_div]
    have hreal : M = moment (g 0) 2 ^ 2 := by
      rw [hmoment, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal, hEq]
    exact congrArg Complex.ofReal hreal
  · rw [lp.single_apply_ne _ _ _ h, mul_zero]
    have hi' := (hi.indepFun h).map_prod_eq_prod_map_map (hg n) (hg m)
    calc
      _ = ∫ z : ℂ × ℂ, conj z.1 * z.2 ∂(intervalVolume.map (fun x ↦ (g n x, g m x))) :=
        (integral_map ((hg n).prodMk (hg m)) (by fun_prop)).symm
      _ = _ := by
        rw [hi']
        have hprod := integral_prod_mul
          (μ := intervalVolume.map (g n)) (ν := intervalVolume.map (g m))
          (fun z : ℂ ↦ conj z) (fun z : ℂ ↦ z)
        rw [hprod]
        have hzero : (∫ z, (id : ℂ → ℂ) z ∂(intervalVolume.map (g m))) = 0 := by
          rw [integral_map (hg m) aestronglyMeasurable_id]
          exact gaussianCenter (hg m) (hl m)
        exact mul_eq_zero.mpr (Or.inr hzero)

end OMA.S_mo_278987

open OMA.S_mo_278987

theorem OMA.solution : type_of% @OMA.S_mo_278987.main := by
  intro p q hpq
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  intro σ hσ g hg hi hl
  let c := moment (g 0) p
  let b := moment (g 0) q
  let d := moment (g 0) 2
  have hc : 0 < c := gaussianMomentPos hpq.pos hσ (hg 0) (hl 0)
  have hb : 0 < b := gaussianMomentPos hpq.symm.pos hσ (hg 0) (hl 0)
  have hd : 0 < d := gaussianMomentPos (by norm_num) hσ (hg 0) (hl 0)
  let v (r : ℝ) (n : ℕ) : GaussianLp r := (gaussianMemLp (hg n) (hl n)).toLp (g n)
  have hv (r : ℝ) (n : ℕ) : (v r n : ℝ → ℂ) =ᵐ[intervalVolume] g n :=
    MemLp.coeFn_toLp _
  obtain ⟨Jp, hJp, hNp⟩ := existsSynthesis (v p) c hc (finiteNorm hg hi hl)
  obtain ⟨Jq, hJq, hNq⟩ := existsSynthesis (v q) b hb (finiteNorm hg hi hl)
  let j : Coefficients →ₗᵢ[ℂ] GaussianLp p :=
    { (c⁻¹ • Jp).toLinearMap with
      norm_map' := by
        intro a
        change ‖c⁻¹ • Jp a‖ = ‖a‖
        rw [norm_smul, hNp, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
          ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] }
  have hj (a : Coefficients) : j a = c⁻¹ • Jp a := rfl
  have hj' (n : ℕ) : (j (lp.single 2 n 1) : ℝ → ℂ) =ᵐ[intervalVolume]
      fun x ↦ c⁻¹ • g n x := by
    rw [hj, hJp n]
    filter_upwards [Lp.coeFn_smul c⁻¹ (v p n), hv p n] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂]
  obtain ⟨T, hTBound, hT⟩ := existsAnalysis hpq Jq (g := g)
    (fun n ↦ (show (Jq (lp.single 2 n 1) : ℝ → ℂ) =ᵐ[intervalVolume] g n by
      rw [hJq n]; exact hv q n)) hb.le hNq
  have hTJ : T ∘L Jp = (↑(d ^ 2) : ℂ) • ContinuousLinearMap.id ℂ Coefficients := by
    apply eqOnSingles
    intro m
    ext n
    change T (Jp (lp.single 2 m 1)) n =
      (↑(d ^ 2) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1 n
    rw [hT, hJp m, ← gaussianCovariance hg hi hl]
    apply integral_congr_ae
    filter_upwards [hv p m] with x hx
    rw [hx]
  have hNormT : ‖T‖ = b := by
    refine le_antisymm hTBound ?_
    obtain ⟨f, hf, hif⟩ := normingInput hpq (gaussianMemLp (hg 0) (hl 0))
    have hlow := (lp.norm_apply_le_norm (by norm_num) (T f) 0).trans (T.le_opNorm f)
    rw [hT, hif, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hb.le _), hf] at hlow
    change b ^ q ≤ ‖T‖ * b ^ (q - 1) at hlow
    have he : b ^ q = b * b ^ (q - 1) := by
      calc
        _ = b ^ ((1 : ℝ) + (q - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hb, Real.rpow_one]
    rw [he] at hlow
    exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hb (q - 1))).1 hlow
  let P : GaussianLp p →L[ℂ] Coefficients := (c / d ^ 2 : ℝ) • T
  have hP (a : Coefficients) : P (j a) = a := by
    have h := congrArg (fun S : Coefficients →L[ℂ] Coefficients ↦ S a) hTJ
    change T (Jp a) = (↑(d ^ 2) : ℂ) • a at h
    have h' : T (Jp a) = (d ^ 2 : ℝ) • a := h
    change (c / d ^ 2 : ℝ) • T (j a) = a
    rw [hj, LinearMapClass.map_smul_of_tower T, h', smul_smul, smul_smul]
    have hh : (c / d ^ 2) * c⁻¹ * d ^ 2 = 1 := by
      field_simp [hc.ne', hd.ne']
    rw [hh, one_smul]
  have hPn : ‖P‖ = c * b / d ^ 2 := by
    change ‖(c / d ^ 2 : ℝ) • T‖ = _
    rw [norm_smul, hNormT, Real.norm_of_nonneg (by positivity)]
    ring
  have hPc (f : GaussianLp p) (n : ℕ) : P f n =
      ((c / d ^ 2 : ℝ) : ℂ) * ∫ x, conj (g n x) * f x ∂intervalVolume := by
    change ((c / d ^ 2 : ℝ) : ℂ) * T f n = _
    rw [hT]
  let e : Coefficients := lp.single 2 0 1
  have he : ‖e‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1‖ = 1
    rw [lp.norm_single (by norm_num), norm_one]
  refine ⟨j, hj', ⟨P, hP, hPc, hPn⟩, ?_, ?_⟩
  · intro R hR
    have h := R.le_opNorm (j e)
    simpa [hR, he, j.norm_map] using h
  · intro C
    let onep : GaussianLp p := (memLp_const (1 : ℂ)).toLp (fun _ ↦ 1)
    let oneq : GaussianLp q := (memLp_const (1 : ℂ)).toLp (fun _ ↦ 1)
    have hmean (n : ℕ) : ∫ x, g n x ∂intervalVolume = 0 := gaussianCenter (hg n) (hl n)
    let E' : GaussianLp p →L[ℂ] ℂ := (pairing hpq).flip oneq
    have hE (f : GaussianLp p) : E' f = ∫ x, f x ∂intervalVolume := by
      change (∫ x, conj (oneq x) * f x ∂intervalVolume) = _
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℂ) (p := ENNReal.ofReal q)
        (μ := intervalVolume))] with x hx
      change oneq x = 1 at hx
      rw [hx, map_one, one_mul]
    have hEJ : E' ∘L Jp = 0 := by
      apply eqOnSingles
      intro n
      change E' (Jp (lp.single 2 n 1)) = 0
      rw [hE, hJp n, integral_congr_ae (hv p n), hmean]
    have hEj (a : Coefficients) : E' (j a) = 0 := by
      have hz := congrArg (fun L : Coefficients →L[ℂ] ℂ ↦ L a) hEJ
      change E' (Jp a) = 0 at hz
      rw [hj, LinearMapClass.map_smul_of_tower E', hz, smul_zero]
    have hoe : (onep : ℝ → ℂ) =ᵐ[intervalVolume] fun _ ↦ 1 := MemLp.coeFn_toLp _
    have h1 : E' onep = 1 := by rw [hE, integral_congr_ae hoe]; simp
    have hone : ‖onep‖ = 1 := by
      rw [normLpIntegral hpq.pos]
      have h := integral_congr_ae (hoe.fun_comp (fun z : ℂ ↦ ‖z‖ ^ p))
      change (∫ x, ‖onep x‖ ^ p ∂intervalVolume) = _ at h
      rw [h]
      simp
    have hP1 : P onep = 0 := by
      ext n
      rw [hPc]
      change _ = 0
      have hz : (∫ x, conj (g n x) * onep x ∂intervalVolume) = 0 := by
        rw [integral_congr_ae (g := fun x ↦ conj (g n x)) (by
          filter_upwards [hoe] with x hx
          rw [hx, mul_one])]
        rw [integral_conj, hmean n, map_zero]
      rw [hz, mul_zero]
    let R := P + (|C| + 1 : ℝ) • E'.smulRight e
    refine ⟨R, ?_, ?_⟩
    · intro a
      change P (j a) + (|C| + 1 : ℝ) • (E' (j a) • e) = a
      simp [hP, hEj]
    · have h := R.le_opNorm onep
      have hr : R onep = (|C| + 1 : ℝ) • e := by
        change P onep + (|C| + 1 : ℝ) • (E' onep • e) = _
        simp [hP1, h1]
      rw [hr, hone, norm_smul, he, mul_one, mul_one, Real.norm_of_nonneg (by positivity)] at h
      exact (lt_of_le_of_lt (le_abs_self C) (by linarith)).trans_le h

