import OMAStatements.S_mo_478101

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_478101.Aux

noncomputable section

def ψ1 (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

lemma ψ1_nonneg (t : ℝ) : 0 ≤ ψ1 t := by
  unfold ψ1
  have := Real.smoothTransition.monotone (show t ≤ t + 1 by linarith)
  linarith

lemma ψ1_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ1 := by
  unfold ψ1
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

lemma ψ1_eq_zero {t : ℝ} (h : 1 ≤ |t|) : ψ1 t = 0 := by
  unfold ψ1
  rcases le_abs'.mp h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]; simp

lemma ψ1_zero : ψ1 0 = 1 := by
  unfold ψ1; simp [Real.smoothTransition.one, Real.smoothTransition.zero]

lemma sum_ψ1 (B : ℕ) (t : ℝ) (ht : |t| ≤ B) :
    ∑ j ∈ Finset.range (2 * B + 1), ψ1 (t - ((j : ℤ) - (B : ℤ) : ℤ)) = 1 := by
  have key : ∀ j : ℕ, ψ1 (t - ((j : ℤ) - (B : ℤ) : ℤ)) =
      Real.smoothTransition (t + B + 1 - j) - Real.smoothTransition (t + B + 1 - ((j + 1 : ℕ) : ℝ)) := by
    intro j; unfold ψ1; push_cast; ring_nf
  simp_rw [key]
  rw [Finset.sum_range_sub' (fun j : ℕ => Real.smoothTransition (t + B + 1 - j))]
  have h1 := (abs_le.mp ht)
  rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith),
    Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)]
  simp

variable {n : ℕ}

def Dk (k : ℕ) : ℝ := (dyadicDenominator k : ℝ)

lemma Dk_eq (k : ℕ) : Dk k = 2 ^ (k + 1) := by simp [Dk, dyadicDenominator]

lemma Dk_pos (k : ℕ) : 0 < Dk k := by rw [Dk_eq]; positivity

lemma one_le_Dk (k : ℕ) : 1 ≤ Dk k := by rw [Dk_eq]; exact one_le_pow₀ (by norm_num)

def Ψ (k : ℕ) (y : Domain n) : ℝ := ∏ i, ψ1 (Dk k * y i)

def pt (k : ℕ) (z : Fin n → ℤ) : Domain n := WithLp.toLp 2 (fun i => (z i : ℝ) / Dk k)

@[simp] lemma pt_apply (k : ℕ) (z : Fin n → ℤ) (i : Fin n) : pt k z i = (z i : ℝ) / Dk k := rfl

def box (n k : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ => dyadicIndices k)

lemma mem_lattice_iff (k : ℕ) (x : Domain n) : x ∈ lattice n k ↔ ∃ z ∈ box n k, x = pt k z := by
  constructor
  · intro hx
    choose z hz hxz using hx
    refine ⟨z, Fintype.mem_piFinset.mpr hz, ?_⟩
    ext i; simp [hxz i, Dk]
  · rintro ⟨z, hz, rfl⟩ i
    exact ⟨z i, Fintype.mem_piFinset.mp hz i, by simp [Dk]⟩

lemma sum_dyadic (k : ℕ) (t : ℝ) (ht : |t| ≤ (k + 1) * Dk k) :
    ∑ j ∈ dyadicIndices k, ψ1 (t - j) = 1 := by
  unfold dyadicIndices
  simp only
  rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
  have := sum_ψ1 ((k + 1) * dyadicDenominator k) t (by
    simpa [Dk] using ht)
  simpa using this

lemma Ψ_sub_pt (k : ℕ) (y : Domain n) (z : Fin n → ℤ) :
    Ψ k (y - pt k z) = ∏ i, ψ1 (Dk k * y i - z i) := by
  unfold Ψ
  congr 1; ext i
  simp only [PiLp.sub_apply, pt_apply]
  rw [mul_sub, mul_div_cancel₀ _ (Dk_pos k).ne']

lemma sum_Ψ (k : ℕ) (y : Domain n) (hy : ∀ i, |y i| ≤ k + 1) :
    ∑ z ∈ box n k, Ψ k (y - pt k z) = 1 := by
  simp_rw [Ψ_sub_pt]
  unfold box
  rw [← Finset.prod_univ_sum (fun _ => dyadicIndices k) (fun i j => ψ1 (Dk k * y i - j))]
  apply Finset.prod_eq_one
  intro i _
  apply sum_dyadic
  rw [abs_mul, abs_of_pos (Dk_pos k)]
  have := hy i
  have := Dk_pos k
  nlinarith

lemma Ψ_nonneg (k : ℕ) (y : Domain n) : 0 ≤ Ψ k y :=
  Finset.prod_nonneg (fun i _ => ψ1_nonneg _)

lemma Ψ_eq_zero (k : ℕ) (y : Domain n) (i : Fin n) (hi : 1 / Dk k ≤ |y i|) : Ψ k y = 0 := by
  unfold Ψ
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply ψ1_eq_zero
  rw [abs_mul, abs_of_pos (Dk_pos k)]
  rw [div_le_iff₀ (Dk_pos k)] at hi
  linarith

lemma Ψ_contDiff (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ (n := n) k) := by
  unfold Ψ
  apply contDiff_prod
  intro i _
  exact ψ1_contDiff.comp (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))

lemma Ψ_continuous (k : ℕ) : Continuous (Ψ (n := n) k) :=
  (Ψ_contDiff k).continuous

lemma norm_le_of_coord (y : Domain n) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, |y i| ≤ r) :
    ‖y‖ ≤ n * r := by
  have h2 : ‖y‖ ^ 2 ≤ (n * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := Finset.sum_le_sum (fun i _ => by
          have := h i
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2)
      _ = n * r ^ 2 := by simp
      _ ≤ (n * r) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
          nlinarith [sq_nonneg r]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

lemma Ψ_support (k : ℕ) (y : Domain n) (hy : Ψ k y ≠ 0) : ‖y‖ ≤ n / Dk k := by
  have : ∀ i, |y i| ≤ 1 / Dk k := by
    intro i
    by_contra h
    exact hy (Ψ_eq_zero k y i (le_of_lt (not_le.mp h)))
  have := norm_le_of_coord y (1 / Dk k) (by have := Dk_pos k; positivity) this
  rwa [mul_one_div] at this

lemma Ψ_hasCompactSupport (k : ℕ) : HasCompactSupport (Ψ (n := n) k) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Domain n) (n / Dk k))
  intro y hy
  by_contra h
  exact hy (Metric.mem_closedBall.mpr (by simpa using Ψ_support k y h))

lemma Ψ_zero (k : ℕ) : Ψ (n := n) k 0 = 1 := by
  simp [Ψ, ψ1_zero]

lemma Ψ_integrable (k : ℕ) : Integrable (Ψ (n := n) k) :=
  (Ψ_continuous k).integrable_of_hasCompactSupport (Ψ_hasCompactSupport k)

lemma Ψ_integral_pos (k : ℕ) : 0 < ∫ y, Ψ (n := n) k y :=
  (Ψ_continuous k).integral_pos_of_hasCompactSupport_nonneg_nonzero (Ψ_hasCompactSupport k)
    (fun y => Ψ_nonneg k y) (x := 0) (by rw [Ψ_zero]; norm_num)

def cst (n k : ℕ) : ℝ := (∫ y, Ψ (n := n) k y)⁻¹

def ρf (n k : ℕ) (t : Domain n) : ℝ := cst n k * Ψ k (-t)

lemma ρf_contDiff (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρf n k) :=
  contDiff_const.mul ((Ψ_contDiff k).comp contDiff_neg)

lemma ρf_hasCompactSupport (k : ℕ) : HasCompactSupport (ρf n k) := by
  unfold ρf
  exact ((Ψ_hasCompactSupport k).comp_homeomorph (Homeomorph.neg _)).mul_left

def ρ (n k : ℕ) : SmoothTest n where
  toFun := ρf n k
  contDiff' := ρf_contDiff k
  hasCompactSupport' := ρf_hasCompactSupport k
  tsupport_subset' := by simp

@[simp] lemma ρ_apply (k : ℕ) (t : Domain n) : ρ n k t = cst n k * Ψ k (-t) := rfl

lemma ρf_nonneg (k : ℕ) (t : Domain n) : 0 ≤ ρf n k t :=
  mul_nonneg (inv_nonneg.mpr (Ψ_integral_pos k).le) (Ψ_nonneg _ _)

lemma ρf_integral (k : ℕ) : ∫ t, ρf n k t = 1 := by
  unfold ρf cst
  rw [integral_const_mul, integral_neg_eq_self (fun t => Ψ (n := n) k t)]
  exact inv_mul_cancel₀ (Ψ_integral_pos k).ne'

lemma ρf_integrable (k : ℕ) : Integrable (ρf n k) :=
  (ρf_contDiff k).continuous.integrable_of_hasCompactSupport (ρf_hasCompactSupport k)

lemma ρf_support (k : ℕ) (t : Domain n) (ht : ρf n k t ≠ 0) : ‖t‖ ≤ n / Dk k := by
  unfold ρf at ht
  have : Ψ k (-t) ≠ 0 := fun h => ht (by rw [h, mul_zero])
  simpa using Ψ_support k (-t) this

lemma eventually_small (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, (n : ℝ) / Dk k < δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((n : ℝ) / δ)
  filter_upwards [eventually_ge_atTop K] with k hk
  have hD : (k : ℝ) + 1 ≤ Dk k := by
    rw [Dk_eq]
    have : (k + 1 : ℕ) < 2 ^ (k + 1) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  rw [div_lt_iff₀ (Dk_pos k)]
  rw [div_lt_iff₀ hδ] at hK
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma delta (φ : SmoothTest n) :
    Tendsto (fun k => ∫ x, ρ n k x * φ x ∂volume) atTop (𝓝 (φ 0)) := by
  change Tendsto (fun k => ∫ x, ρf n k x * φ x) atTop (𝓝 (φ 0))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hφ⟩ := Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x := 0)) (ε / 2)
    (by linarith)
  filter_upwards [eventually_small n hδ] with k hk
  have hint : Integrable (fun x => ρf n k x * φ x) :=
    ((ρf_contDiff k).continuous.mul φ.continuous).integrable_of_hasCompactSupport
      (ρf_hasCompactSupport k).mul_right
  have eq : (∫ x, ρf n k x * φ x) - φ 0 = ∫ x, ρf n k x * (φ x - φ 0) := by
    simp_rw [mul_sub]
    rw [integral_sub hint ((ρf_integrable k).mul_const _), integral_mul_const, ρf_integral, one_mul]
  rw [Real.dist_eq, eq]
  have hb : ‖∫ x, ρf n k x * (φ x - φ 0)‖ ≤ ∫ x, ε / 2 * ρf n k x := by
    apply norm_integral_le_of_norm_le ((ρf_integrable k).const_mul _)
    refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hx : ρf n k x = 0
    · simp [hx]
    · have hxn : ‖x‖ < δ := lt_of_le_of_lt (ρf_support k x hx) hk
      have h1 := hφ (x := x) (by simpa using hxn)
      rw [Real.dist_eq] at h1
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ρf_nonneg k x), Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right h1.le (ρf_nonneg k x)
  rw [integral_const_mul, ρf_integral, mul_one] at hb
  rw [← Real.norm_eq_abs]
  linarith

lemma L2_locInt (f : L2 n) : LocallyIntegrable (f : Domain n → ℝ) volume :=
  (Lp.memLp f).locallyIntegrable (by norm_num)

lemma conv_continuous (φ : SmoothTest n) (f : L2 n) :
    Continuous (convolution (φ : Domain n → ℝ) (f : Domain n → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) volume) :=
  HasCompactSupport.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) φ.hasCompactSupport φ.continuous (L2_locInt f)

section Sob
open scoped SchwartzMap FourierTransform
open TemperedDistribution

lemma reflC_hcs (φ : SmoothTest n) : HasCompactSupport (fun t : Domain n => ((φ (-t) : ℝ) : ℂ)) :=
  (φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)).comp_left Complex.ofReal_zero

lemma reflC_cd (φ : SmoothTest n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : Domain n => ((φ (-t) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp contDiff_neg)

def reflC (φ : SmoothTest n) : 𝓢(Domain n, ℂ) :=
  (reflC_hcs φ).toSchwartzMap (reflC_cd φ)

lemma reflC_apply (φ : SmoothTest n) (t : Domain n) : reflC φ t = ((φ (-t) : ℝ) : ℂ) := rfl

def multS (φ : SmoothTest n) : 𝓢(Domain n, ℂ) := 𝓕⁻ (reflC φ)

def mult (φ : SmoothTest n) : Domain n → ℂ := ⇑(multS φ)

lemma mult_growth (φ : SmoothTest n) : (mult φ).HasTemperateGrowth :=
  (multS φ).hasTemperateGrowth

def brk (s : ℝ) : Domain n → ℂ := fun x => (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

lemma brk_growth (s : ℝ) : (brk (n := n) s).HasTemperateGrowth :=
  Function.Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := Domain n) (s / 2))

lemma bracket_le (s : ℝ) (x : Domain n) : (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖x‖) ^ (⌈|s|⌉₊) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  calc (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (|s| / 2) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_abs_self s])
    _ ≤ ((1 + ‖x‖) ^ (2 : ℝ)) ^ (|s| / 2) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        rw [Real.rpow_two]; nlinarith [norm_nonneg x]
    _ = (1 + ‖x‖) ^ |s| := by
        rw [← Real.rpow_mul (by positivity)]; ring_nf
    _ ≤ (1 + ‖x‖) ^ ((⌈|s|⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2 (Nat.le_ceil _)
    _ = (1 + ‖x‖) ^ (⌈|s|⌉₊) := Real.rpow_natCast _ _

lemma brk_mult_bounded (φ : SmoothTest n) (s : ℝ) : ∃ C, ∀ x, ‖((mult φ * brk s : Domain n → ℂ)) x‖ ≤ C := by
  set N := ⌈|s|⌉₊
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) (multS φ),
    fun x => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) (k := N) (n := 0)
    le_rfl le_rfl (multS φ) x
  rw [norm_iteratedFDeriv_zero] at this
  refine le_trans ?_ this
  simp only [Pi.mul_apply, brk, mult, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (bracket_le s x) (norm_nonneg _)

lemma memSobolev_mult (φ : SmoothTest n) (s : ℝ) (F : 𝓢'(Domain n, ℂ))
    (hF : MemSobolev 0 2 F) : MemSobolev s 2 (fourierMultiplierCLM ℂ (mult φ) F) := by
  set T := fourierMultiplierCLM ℂ (mult φ) F
  have hT : T = besselPotential (Domain n) ℂ (-s) (besselPotential (Domain n) ℂ s T) := by
    rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero]; rfl
  rw [hT, memSobolev_besselPotential_iff, neg_add_cancel]
  have : besselPotential (Domain n) ℂ s T = fourierMultiplierCLM ℂ (mult φ * brk s) F := by
    show fourierMultiplierCLM ℂ (brk s) (fourierMultiplierCLM ℂ (mult φ) F) = _
    rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (mult_growth φ) (brk_growth s)]
  rw [this]
  exact hF.fourierMultiplierCLM_of_bounded ((mult_growth φ).mul (brk_growth s))
    (brk_mult_bounded φ s)

end Sob

section Sob2
open scoped SchwartzMap FourierTransform
open TemperedDistribution

lemma fourier_id (c ψ : 𝓢(Domain n, ℂ)) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (⇑(𝓕⁻ c : 𝓢(Domain n, ℂ))) (𝓕⁻ ψ)) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) c ψ := by
  have : SchwartzMap.smulLeftCLM ℂ (⇑(𝓕⁻ c : 𝓢(Domain n, ℂ))) (𝓕⁻ ψ) =
      𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) c ψ) := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (𝓕⁻ c : 𝓢(Domain n, ℂ)).hasTemperateGrowth]
    rw [SchwartzMap.fourierInv_apply_eq, SchwartzMap.fourierInv_apply_eq,
      SchwartzMap.fourierInv_apply_eq]
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    rfl
  rw [this]; simp

lemma key_real (φ ψ : Domain n → ℝ) (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (f : Domain n → ℝ)
    (hf : LocallyIntegrable f volume) :
    ∫ y, ψ y * (∫ t, φ t * f (y - t)) = ∫ x, (∫ t, φ (-t) * ψ (x - t)) * f x := by
  obtain ⟨Rψ, _, hRψ⟩ := hψs.exists_pos_le_norm
  obtain ⟨Rφ, _, hRφ⟩ := hφs.exists_pos_le_norm
  set B := Metric.closedBall (0 : Domain n) (Rψ + Rφ)
  set fB := B.indicator f
  have hfB : Integrable fB :=
    (hf.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  obtain ⟨Cψ, hCψ⟩ := hψs.exists_bound_of_continuous hψc
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
  have hH : (fun p : Domain n × Domain n => ψ p.1 * (φ (p.1 - p.2) * f p.2)) =
      fun p => ψ p.1 * (fB p.2 * φ (p.1 - p.2)) := by
    ext ⟨y, x⟩
    simp only
    by_cases hx : ‖x‖ ≤ Rψ + Rφ
    · rw [show fB x = f x from Set.indicator_of_mem (by simpa [B] using hx) f]; ring
    · by_cases hy : ‖y‖ < Rψ
      · have : Rφ ≤ ‖y - x‖ := by
          have := norm_sub_le (y - x) y
          simp only [sub_sub_cancel_left, norm_neg] at this
          push Not at hx; linarith
        rw [hRφ _ this]; ring
      · rw [hRψ y (not_lt.mp hy)]; ring
  have hint : Integrable (fun p : Domain n × Domain n => ψ p.1 * (φ (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
    rw [hH]
    have h1 := hfB.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hφi (μ := volume) (ν := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    exact h1.bdd_mul (c := Cψ) (hψc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall (fun p => hCψ p.1))
  have e1 : ∀ y, ∫ t, φ t * f (y - t) = ∫ x, φ (y - x) * f x := by
    intro y
    rw [← integral_sub_left_eq_self (fun x => φ (y - x) * f x) volume y]
    simp
  have e2 : ∀ x, ∫ y, ψ y * φ (y - x) = ∫ t, φ (-t) * ψ (x - t) := by
    intro x
    rw [← integral_sub_left_eq_self (fun y => ψ y * φ (y - x)) volume x]
    congr 1; ext t; simp only [sub_sub_cancel_left]; ring
  simp_rw [e1, ← integral_const_mul]
  rw [integral_integral_swap (f := fun y x => ψ y * (φ (y - x) * f x)) hint]
  congr 1; ext x
  rw [← e2, ← integral_mul_const]
  congr 1; ext y; ring

end Sob2

open scoped SchwartzMap FourierTransform in
open TemperedDistribution in
lemma conv_sobolev (s : ℝ) (φ : SmoothTest n) (f : L2 n) :
    ∃ g : Lp ℂ 2 (volume : Measure (Domain n)),
      ((fun x => Complex.ofReal (convolution (φ : Domain n → ℝ) (f : Domain n → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) volume x)) =ᵐ[volume] g) ∧
        TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution g) := by
  have hfC : MemLp (fun x => (((f : Domain n → ℝ) x : ℝ) : ℂ)) 2 volume := (Lp.memLp f).ofReal
  set fC : Lp ℂ 2 (volume : Measure (Domain n)) := hfC.toLp _ with hfCdef
  set F : 𝓢'(Domain n, ℂ) := Lp.toTemperedDistribution fC with hFdef
  have hF0 : MemSobolev 0 2 F := memSobolev_zero_iff.mpr ⟨fC, rfl⟩
  set T := fourierMultiplierCLM ℂ (mult φ) F with hTdef
  obtain ⟨g, hg⟩ := memSobolev_zero_iff.mp (memSobolev_mult φ 0 F hF0)
  refine ⟨g, ?_, ?_⟩
  swap
  · have := memSobolev_mult φ s F hF0
    rw [hg] at this; exact this
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Complex.continuous_ofReal.comp (conv_continuous φ f)).locallyIntegrable
  · exact (Lp.memLp g).locallyIntegrable (by norm_num)
  intro ψ hψd hψs
  have hψS : HasCompactSupport (fun x => (ψ x : ℂ)) := hψs.comp_left Complex.ofReal_zero
  set ψS : 𝓢(Domain n, ℂ) := hψS.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψd) with hψSdef
  have hψSx : ∀ x, ψS x = (ψ x : ℂ) := fun x => rfl
  have h1 : ∫ x, ψ x • g x = T ψS := by
    rw [hTdef, hg, Lp.toTemperedDistribution_apply]
    congr 1
  have h2 : T ψS = ∫ x, (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (reflC φ) ψS) x
      • fC x := by
    rw [hTdef, fourierMultiplierCLM_apply_apply]
    unfold mult multS
    rw [fourier_id, hFdef, Lp.toTemperedDistribution_apply]
  rw [h1, h2]
  have h3 : ∀ x, (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (reflC φ) ψS) x =
      ((∫ t, φ (-t) * ψ (x - t) : ℝ) : ℂ) := by
    intro x
    rw [SchwartzMap.convolution_apply, convolution_def, ← integral_complex_ofReal]
    congr 1; ext t
    simp [reflC_apply, hψSx]
  have h4 : (fun x => (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (reflC φ) ψS) x
      • fC x) =ᵐ[volume] fun x => (((∫ t, φ (-t) * ψ (x - t)) * (f : Domain n → ℝ) x : ℝ) : ℂ) := by
    filter_upwards [MemLp.coeFn_toLp hfC] with x hx
    rw [h3, hx, smul_eq_mul]; push_cast; rfl
  rw [integral_congr_ae h4, integral_complex_ofReal]
  have h5 : (fun x => ψ x • ((convolution (φ : Domain n → ℝ) (f : Domain n → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) volume x : ℝ) : ℂ)) =
      fun x => ((ψ x * ∫ t, φ t * (f : Domain n → ℝ) (x - t) : ℝ) : ℂ) := by
    ext x
    rw [convolution_def, Complex.real_smul]; push_cast; rfl
  rw [h5, integral_complex_ofReal]
  congr 1
  exact key_real (φ : Domain n → ℝ) ψ φ.continuous φ.hasCompactSupport hψd.continuous hψs _
    (L2_locInt f)

def Jmap (s : ℝ) (k : ℕ) (f : L2 n) : Sobolev n s :=
  ⟨⟨_, conv_continuous (ρ n k) f⟩, conv_sobolev s (ρ n k) f⟩

lemma Rv_memLp (k : ℕ) (x : Domain n) : MemLp (fun y => ρf n k (x - y)) 2 volume :=
  ((ρf_contDiff k).continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    ((ρf_hasCompactSupport k).comp_homeomorph ((Homeomorph.neg _).trans (Homeomorph.addLeft x)))

def Rv (k : ℕ) (x : Domain n) : L2 n := (Rv_memLp k x).toLp _

lemma conv_eq_inner (k : ℕ) (f : L2 n) (x : Domain n) :
    convolution (ρ n k : Domain n → ℝ) (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x
      = inner ℝ (Rv k x) f := by
  rw [convolution_def, L2.inner_def]
  have h1 : (fun a => inner ℝ ((Rv k x : L2 n) a) ((f : Domain n → ℝ) a)) =ᵐ[volume]
      (fun a => ρf n k (x - a) * (f : Domain n → ℝ) a) := by
    filter_upwards [MemLp.coeFn_toLp (Rv_memLp k x)] with a ha
    rw [Rv, ha]
    simp [mul_comm]
  rw [integral_congr_ae h1]
  rw [← integral_sub_left_eq_self (fun a => ρf n k (x - a) * (f : Domain n → ℝ) a) volume x]
  congr 1; ext t
  simp only [ContinuousLinearMap.mul_apply', sub_sub_cancel]
  rfl

def Ksub (n k : ℕ) : Submodule ℝ (L2 n) := Submodule.span ℝ (Rv k '' lattice n k)

def Vsub (n k : ℕ) : ClosedSubmodule ℝ (L2 n) :=
  { toSubmodule := (Ksub n k)ᗮ, isClosed' := Submodule.isClosed_orthogonal _ }

lemma coeFn_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → L2 n)
    (G : ι → Domain n → ℝ) (hg : ∀ i, (g i : Domain n → ℝ) =ᵐ[volume] G i) :
    (⇑(∑ i ∈ s, c i • g i) : Domain n → ℝ) =ᵐ[volume] fun y => ∑ i ∈ s, c i * G i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Domain n))] with y hy
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i), Lp.coeFn_smul (c a) (g a),
      hg a, ih] with y h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

lemma approx_pointwise (f₀ : Domain n → ℝ) (R η δ : ℝ) (_hη : 0 ≤ η)
    (hR : ∀ x : Domain n, R ≤ ‖x‖ → f₀ x = 0)
    (hδ : ∀ a b : Domain n, dist a b < δ → dist (f₀ a) (f₀ b) < η) (k : ℕ)
    (hk1 : (n : ℝ) / Dk k < δ) (hk2 : R + n ≤ k + 1) (y : Domain n) :
    |∑ z ∈ box n k, f₀ (pt k z) * Ψ k (y - pt k z) - f₀ y| ≤
      (Metric.closedBall (0 : Domain n) (R + n)).indicator (fun _ => η) y := by
  by_cases hy : ‖y‖ ≤ R + n
  · rw [Set.indicator_of_mem (by simpa using hy)]
    have hsum := sum_Ψ k y (fun i => by
      have := PiLp.norm_apply_le y i
      rw [Real.norm_eq_abs] at this
      linarith)
    have : ∑ z ∈ box n k, f₀ (pt k z) * Ψ k (y - pt k z) - f₀ y =
        ∑ z ∈ box n k, (f₀ (pt k z) - f₀ y) * Ψ k (y - pt k z) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z ∈ box n k, |(f₀ (pt k z) - f₀ y) * Ψ k (y - pt k z)|
        ≤ ∑ z ∈ box n k, η * Ψ k (y - pt k z) := by
          apply Finset.sum_le_sum
          intro z _
          rw [abs_mul, abs_of_nonneg (Ψ_nonneg _ _)]
          by_cases h0 : Ψ k (y - pt k z) = 0
          · simp [h0]
          · apply mul_le_mul_of_nonneg_right _ (Ψ_nonneg _ _)
            have h1 := Ψ_support k _ h0
            have h2 := hδ (pt k z) y (by rw [dist_comm, dist_eq_norm]; linarith)
            rw [Real.dist_eq] at h2
            exact h2.le
      _ = η := by rw [← Finset.mul_sum, hsum, mul_one]
  · rw [Set.indicator_of_notMem (by simpa using hy)]
    rw [not_le] at hy
    have hfy : f₀ y = 0 := hR y (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    rw [hfy, sub_zero]
    rw [Finset.sum_eq_zero]
    · simp
    intro z _
    by_cases h0 : Ψ k (y - pt k z) = 0
    · simp [h0]
    · have h1 := Ψ_support k _ h0
      have h3 : (n : ℝ) / Dk k ≤ n := div_le_self (Nat.cast_nonneg n) (one_le_Dk k)
      have h4 : ‖y‖ ≤ ‖y - pt k z‖ + ‖pt k z‖ := by
        have := norm_sub_le (y - pt k z) (-pt k z)
        simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
        exact this
      rw [hR (pt k z) (by linarith), zero_mul]

lemma approx (f : L2 n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ w ∈ Ksub n k, ‖f - w‖ ≤ ε := by
  obtain ⟨f₀, hf₀c, hf₀n, hf₀cont, _⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (p := 2) (by norm_num : (2:ENNReal) ≠ ⊤) (ε := ENNReal.ofReal (ε / 2)) (by simp; linarith)
  obtain ⟨R, _, hR⟩ := hf₀c.exists_pos_le_norm
  set S := Metric.closedBall (0 : Domain n) (R + n) with hS
  have hSfin : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  set A := (volume S) ^ (1 / (2 : ENNReal).toReal) with hA
  have hAfin : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by simp) hSfin
  set C := A.toReal with hC
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  set η := ε / 2 / (C + 1) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp
    (hf₀c.uniformContinuous_of_continuous hf₀cont) η hηpos
  obtain ⟨K, hK⟩ := exists_nat_ge (R + n)
  filter_upwards [eventually_small n hδ, eventually_ge_atTop K] with k hk1 hk2
  have hk2' : R + n ≤ k + 1 := by
    have : (K : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  refine ⟨∑ z ∈ box n k, (f₀ (pt k z) / cst n k) • Rv k (pt k z), ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun z hz => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨pt k z, (mem_lattice_iff k _).mpr ⟨z, hz, rfl⟩, rfl⟩))
  set W : Domain n → ℝ := fun y => ∑ z ∈ box n k, f₀ (pt k z) * Ψ k (y - pt k z) with hW
  have hcst : cst n k ≠ 0 := inv_ne_zero (Ψ_integral_pos k).ne'
  have hw := coeFn_sum_smul (box n k) (fun z => f₀ (pt k z) / cst n k) (fun z => Rv k (pt k z))
    (fun z y => ρf n k (pt k z - y)) (fun z => MemLp.coeFn_toLp _)
  have hfw : (⇑(f - ∑ z ∈ box n k, (f₀ (pt k z) / cst n k) • Rv k (pt k z)) : Domain n → ℝ)
      =ᵐ[volume] (⇑f - f₀) + (f₀ - W) := by
    filter_upwards [Lp.coeFn_sub f (∑ z ∈ box n k, (f₀ (pt k z) / cst n k) • Rv k (pt k z)), hw]
      with y h1 h2
    rw [h1, Pi.sub_apply, h2]
    simp only [Pi.add_apply, Pi.sub_apply, hW]
    have : ∀ z, f₀ (pt k z) / cst n k * ρf n k (pt k z - y) = f₀ (pt k z) * Ψ k (y - pt k z) := by
      intro z
      simp only [ρf, neg_sub]
      field_simp
    simp_rw [this]
    ring
  have hWcont : Continuous W := by
    apply continuous_finsetSum
    intro z _
    exact continuous_const.mul ((Ψ_continuous k).comp (continuous_id.sub continuous_const))
  rw [Lp.norm_def, eLpNorm_congr_ae hfw]
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  calc eLpNorm ((⇑f - f₀) + (f₀ - W)) 2 volume
      ≤ eLpNorm (⇑f - f₀) 2 volume + eLpNorm (f₀ - W) 2 volume :=
        eLpNorm_add_le ((Lp.aestronglyMeasurable f).sub hf₀cont.aestronglyMeasurable)
          (hf₀cont.sub hWcont).aestronglyMeasurable (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
        calc eLpNorm (f₀ - W) 2 volume ≤ eLpNorm (S.indicator (fun _ => η)) 2 volume := by
              apply eLpNorm_mono
              intro y
              have := approx_pointwise f₀ R η δ hηpos.le hR (fun a b h => hδf h) k hk1 hk2' y
              rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm,
                abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hηpos.le) y)]
              exact this
          _ = ENNReal.ofReal η * A := by
              rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by simp),
                Real.enorm_eq_ofReal hηpos.le]
          _ = ENNReal.ofReal (η * C) := by
              rw [ENNReal.ofReal_mul hηpos.le, hC, ENNReal.ofReal_toReal hAfin]
          _ ≤ ENNReal.ofReal (ε / 2) := by
              apply ENNReal.ofReal_le_ofReal
              rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
              nlinarith
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

end

end OMA.S_mo_478101.Aux

open OMA.S_mo_478101 OMA.S_mo_478101.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_478101.main := by
  intro n s _hs
  refine ⟨Jmap s, ρ n, Vsub n, delta, fun k f x => rfl, ?_, ?_⟩
  · intro k f
    show f ∈ (Ksub n k)ᗮ ↔ ∀ x ∈ lattice n k, _ = 0
    simp only [Jmap, ContinuousMap.coe_mk]
    simp_rw [conv_eq_inner]
    constructor
    · intro hf x hx
      exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · intro h
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨x, hx, rfl⟩ := hu; exact h x hx
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  · intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [approx f (ε / 2) (by linarith)] with k ⟨w, hw, hfw⟩
    rw [dist_zero_right]
    have h0 : (Vsub n k).toSubmodule.starProjection w = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact Submodule.le_orthogonal_orthogonal _ hw
    have : (Vsub n k).toSubmodule.starProjection f =
        (Vsub n k).toSubmodule.starProjection (f - w) := by
      rw [map_sub, h0, sub_zero]
    rw [this]
    exact lt_of_le_of_lt ((Submodule.norm_starProjection_apply_le _ _).trans hfw) (by linarith)
