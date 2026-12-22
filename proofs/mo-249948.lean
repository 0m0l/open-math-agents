import OMAStatements.S_mo_249948
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Filter Topology Real
open scoped BigOperators SchwartzMap Convolution

namespace OMA.P_mo_249948

/-! ### Section 1: Measure-preserving isometry `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ` -/

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def e1 : E1 ≃ₗᵢ[ℝ] ℝ :=
  { toLinearEquiv :=
      { toFun := fun x => x 0
        invFun := fun t => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by ext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    norm_map' := fun x => by
      change |x 0| = ‖x‖
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs] }

private lemma e1_apply (x : E1) : e1 x = x 0 := rfl

private lemma e1_inner (x y : E1) : inner ℝ x y = e1 x * e1 y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, e1_apply, mul_comm]

private lemma e1_measurePreserving : MeasurePreserving e1 volume volume :=
  e1.measurePreserving

private lemma fourier_comp_e1 (g : ℝ → ℂ) (x : E1) :
    FourierTransform.fourier (fun ξ : E1 => g (e1 ξ)) x =
      FourierTransform.fourier g (e1 x) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h1 := MeasurePreserving.integral_comp' (f := e1.toHomeomorph.toMeasurableEquiv)
    e1_measurePreserving (g := fun t : ℝ => Real.fourierChar (-inner ℝ t (e1 x)) • g t)
  rw [← h1]
  congr 1; funext ξ
  rw [e1_inner, RCLike.inner_apply, conj_trivial, mul_comm (e1 x)]
  rfl

private lemma integral_comp_e1 (g : ℝ → ℂ) :
    ∫ x : E1, g (e1 x) = ∫ t : ℝ, g t :=
  MeasurePreserving.integral_comp' (f := e1.toHomeomorph.toMeasurableEquiv) e1_measurePreserving g

/-! ### Section 2: Bump `chi`, self-convolution `eta = chi * chi`, and Fourier properties -/

private noncomputable def chi : ContDiffBump (0 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private lemma chi_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (chi t : ℝ)) :=
  chi.contDiff

private lemma chi_nonneg (t : ℝ) : 0 ≤ chi t := chi.nonneg

private lemma chi_le_one (t : ℝ) : chi t ≤ 1 := chi.le_one

private lemma chi_even (t : ℝ) : chi (-t) = chi t := chi.neg t

private lemma chi_eq_one {t : ℝ} (ht : |t| ≤ 1 / 16) : chi t = 1 := by
  apply chi.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact ht

private lemma chi_eq_zero {t : ℝ} (ht : 1 / 8 ≤ |t|) : chi t = 0 := by
  apply chi.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact ht

private lemma chi_hasCompactSupport : HasCompactSupport (fun t : ℝ => (chi t : ℝ)) :=
  chi.hasCompactSupport

private lemma chi_tsupport_subset : tsupport (fun t : ℝ => (chi t : ℝ)) ⊆ Set.Icc (-1 / 8) (1 / 8) := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  have hge : 1 / 8 ≤ |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (chi_eq_zero hge)

/-- Self-convolution `η(ξ) = (χ * χ)(ξ) = ∫ t, χ(t) χ(ξ - t) dt`. -/
private noncomputable def eta (ξ : ℝ) : ℝ :=
  MeasureTheory.convolution (fun t : ℝ => (chi t : ℝ)) (fun t : ℝ => (chi t : ℝ))
    (ContinuousLinearMap.mul ℝ ℝ) volume ξ

private lemma eta_eq_integral (ξ : ℝ) : eta ξ = ∫ t : ℝ, chi t * chi (ξ - t) := rfl

private lemma eta_contDiff : ContDiff ℝ (⊤ : ℕ∞) eta :=
  chi_hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    chi_contDiff.continuous.locallyIntegrable chi_contDiff

private lemma eta_eq_zero {ξ : ℝ} (hξ : 1 / 4 ≤ |ξ|) : eta ξ = 0 := by
  rw [eta_eq_integral]
  have hzero : (fun t : ℝ => chi t * chi (ξ - t)) = fun _ => 0 := by
    funext t
    by_cases ht : 1 / 8 ≤ |t|
    · rw [chi_eq_zero ht, zero_mul]
    · have ht2 : 1 / 8 ≤ |ξ - t| := by
        have htri : |ξ| ≤ |t| + |ξ - t| := by
          calc |ξ| = |t + (ξ - t)| := by ring_nf
            _ ≤ |t| + |ξ - t| := abs_add_le t (ξ - t)
        linarith [not_le.mp ht]
      rw [chi_eq_zero ht2, mul_zero]
  rw [hzero, integral_zero]

private lemma eta_tsupport_subset : tsupport eta ⊆ Set.Icc (-1 / 4) (1 / 4) := by
  refine closure_minimal ?_ isClosed_Icc
  intro ξ hξ
  rw [Function.mem_support] at hξ
  by_contra hnot
  have hge : 1 / 4 ≤ |ξ| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hξ (eta_eq_zero hge)

private lemma eta_hasCompactSupport : HasCompactSupport eta :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans eta_tsupport_subset)

/-- Real-valued cosine Fourier transform of the even bump `chi`. -/
private noncomputable def hatChiRe (x : ℝ) : ℝ :=
  ∫ t : ℝ, chi t * Real.cos (2 * Real.pi * x * t)

private lemma hatChiRe_continuous : Continuous hatChiRe := by
  have heq : hatChiRe = fun x => ∫ t in (-1 / 4 : ℝ)..(1 / 4), chi t * Real.cos (2 * Real.pi * x * t) := by
    funext x
    symm
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
    have hsupp : Function.support (fun t : ℝ => chi t * Real.cos (2 * Real.pi * x * t)) ⊆
        Set.Ioc (-1 / 4) (1 / 4) := by
      intro t ht
      rw [Function.mem_support] at ht
      have hchi : chi t ≠ 0 := left_ne_zero_of_mul ht
      have hlt : |t| < 1 / 8 := by
        by_contra hge
        exact hchi (chi_eq_zero (not_lt.mp hge))
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      by_contra hne
      exact ht (hsupp hne)
  rw [heq]
  have hunc : Continuous (fun p : ℝ × ℝ => chi p.2 * Real.cos (2 * Real.pi * p.1 * p.2)) :=
    (chi_contDiff.continuous.comp continuous_snd).mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).mul continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc (-1 / 4) (1 / 4)

private lemma fourier_chi_eq_ofReal (x : ℝ) :
    FourierTransform.fourier (fun t : ℝ => (chi t : ℂ)) x = (hatChiRe x : ℂ) := by
  rw [Real.fourier_eq]
  have h1 : ∀ t : ℝ, Real.fourierChar (-inner ℝ t x) • (chi t : ℂ) =
      ((chi t * Real.cos (2 * Real.pi * x * t) : ℝ) : ℂ) -
      ((chi t * Real.sin (2 * Real.pi * x * t) : ℝ) : ℂ) * Complex.I := by
    intro t
    rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    have harg : (↑(2 * Real.pi * -(x * t)) * Complex.I : ℂ) = ↑(-(2 * Real.pi * x * t)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hint_cos : Integrable (fun t : ℝ => ((chi t * Real.cos (2 * Real.pi * x * t) : ℝ) : ℂ)) := by
    have hcs : HasCompactSupport (fun t : ℝ => ((chi t * Real.cos (2 * Real.pi * x * t) : ℝ) : ℂ)) :=
      (chi_hasCompactSupport.mul_right).comp_left Complex.ofReal_zero
    exact (Complex.continuous_ofReal.comp
      (chi_contDiff.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport hcs
  have hint_sin : Integrable (fun t : ℝ => ((chi t * Real.sin (2 * Real.pi * x * t) : ℝ) : ℂ) * Complex.I) := by
    have hcs : HasCompactSupport (fun t : ℝ => ((chi t * Real.sin (2 * Real.pi * x * t) : ℝ) : ℂ) * Complex.I) :=
      ((chi_hasCompactSupport.mul_right).comp_left Complex.ofReal_zero).mul_right
    exact ((Complex.continuous_ofReal.comp
      (chi_contDiff.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
      continuous_const).integrable_of_hasCompactSupport hcs
  have hsin_zero : ∫ t : ℝ, chi t * Real.sin (2 * Real.pi * x * t) = 0 := by
    have hneg := integral_neg_eq_self (fun t : ℝ => chi t * Real.sin (2 * Real.pi * x * t)) volume
    have hodd : (fun t : ℝ => chi (-t) * Real.sin (2 * Real.pi * x * -t)) =
        fun t => -(chi t * Real.sin (2 * Real.pi * x * t)) := by
      funext t; rw [chi_even, mul_neg, Real.sin_neg, mul_neg]
    rw [hodd, integral_neg] at hneg
    linarith
  simp_rw [h1]
  rw [integral_sub hint_cos hint_sin, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, hsin_zero, Complex.ofReal_zero, zero_mul, sub_zero]
  rfl

private lemma fourier_eta_eq_sq (x : ℝ) :
    FourierTransform.fourier (fun ξ : ℝ => (eta ξ : ℂ)) x = ((hatChiRe x ^ 2 : ℝ) : ℂ) := by
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      Real.fourierChar (-inner ℝ p.1 x) • ((chi p.2 : ℂ) * (chi (p.1 - p.2) : ℂ))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Real.fourierChar (-inner ℝ p.1 x) • ((chi p.2 : ℂ) * (chi (p.1 - p.2) : ℂ))) := by
      have hchar : Continuous (fun p : ℝ × ℝ => (Real.fourierChar (-inner ℝ p.1 x) : ℂ)) := by
        have hce : (fun p : ℝ × ℝ => (Real.fourierChar (-inner ℝ p.1 x) : ℂ)) =
            fun p => Complex.exp (↑(2 * Real.pi * -(x * p.1)) * Complex.I) := by
          funext p; rw [Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
        rw [hce]
        fun_prop
      have hc1 : Continuous (fun p : ℝ × ℝ => (chi p.2 : ℂ)) :=
        Complex.continuous_ofReal.comp (chi_contDiff.continuous.comp continuous_snd)
      have hc2 : Continuous (fun p : ℝ × ℝ => (chi (p.1 - p.2) : ℂ)) :=
        Complex.continuous_ofReal.comp (chi_contDiff.continuous.comp (continuous_fst.sub continuous_snd))
      simp_rw [Circle.smul_def, smul_eq_mul]
      exact hchar.mul (hc1.mul hc2)
    have hcs : HasCompactSupport (fun p : ℝ × ℝ =>
        Real.fourierChar (-inner ℝ p.1 x) • ((chi p.2 : ℂ) * (chi (p.1 - p.2) : ℂ))) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 / 8 : ℝ) (1 / 8))) ?_
      intro ⟨ξ, t⟩ hne
      rw [Function.mem_support] at hne
      have h2 : chi t ≠ 0 ∧ chi (ξ - t) ≠ 0 := by
        by_contra hnot
        rw [not_and_or, not_ne_iff, not_ne_iff] at hnot
        rcases hnot with h | h
        · apply hne; simp [h]
        · apply hne; simp [h]
      have ht : |t| < 1 / 8 := by by_contra h; exact h2.1 (chi_eq_zero (not_lt.mp h))
      have hξt : |ξ - t| < 1 / 8 := by by_contra h; exact h2.2 (chi_eq_zero (not_lt.mp h))
      have hξ : |ξ| < 1 / 4 := by
        calc |ξ| = |(ξ - t) + t| := by ring_nf
          _ ≤ |ξ - t| + |t| := abs_add_le _ _
          _ < 1 / 8 + 1 / 8 := add_lt_add hξt ht
          _ = 1 / 4 := by norm_num
      exact ⟨⟨by linarith [(abs_lt.mp hξ).1], (abs_lt.mp hξ).2.le⟩,
        ⟨by linarith [(abs_lt.mp ht).1], (abs_lt.mp ht).2.le⟩⟩
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [Real.fourier_eq]
  have heta_c : ∀ ξ : ℝ, (eta ξ : ℂ) = ∫ t : ℝ, (chi t : ℂ) * (chi (ξ - t) : ℂ) := fun ξ => by
    rw [eta_eq_integral, ← integral_complex_ofReal]
    congr 1; funext t; push_cast; rfl
  have hpull : ∀ ξ : ℝ, Real.fourierChar (-inner ℝ ξ x) • (eta ξ : ℂ) =
      ∫ t : ℝ, Real.fourierChar (-inner ℝ ξ x) • ((chi t : ℂ) * (chi (ξ - t) : ℂ)) := fun ξ => by
    simp only [Circle.smul_def, smul_eq_mul, heta_c, ← integral_const_mul]
  simp_rw [hpull]
  rw [integral_integral_swap hprod_int]
  have hinner : ∀ t : ℝ,
      ∫ ξ : ℝ, Real.fourierChar (-inner ℝ ξ x) • ((chi t : ℂ) * (chi (ξ - t) : ℂ)) =
      (Real.fourierChar (-inner ℝ t x) • (chi t : ℂ)) *
        FourierTransform.fourier (fun u : ℝ => (chi u : ℂ)) x := by
    intro t
    have hadd := integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => Real.fourierChar (-inner ℝ u x) • ((chi t : ℂ) * (chi (u - t) : ℂ))) t
    rw [← hadd]
    have hsplit : ∀ u : ℝ,
        Real.fourierChar (-inner ℝ (u + t) x) • ((chi t : ℂ) * (chi (u + t - t) : ℂ)) =
        (Real.fourierChar (-inner ℝ t x) • (chi t : ℂ)) *
          (Real.fourierChar (-inner ℝ u x) • (chi u : ℂ)) := by
      intro u
      rw [add_sub_cancel_right, Circle.smul_def, Circle.smul_def, Circle.smul_def,
        Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
        RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, conj_trivial]
      have hexp : Complex.exp (↑(2 * Real.pi * -(x * (u + t))) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * -(x * t)) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * -(x * u)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    simp_rw [hsplit]
    rw [integral_const_mul, Real.fourier_eq]
  simp_rw [hinner]
  rw [integral_mul_const, ← Real.fourier_eq, fourier_chi_eq_ofReal]
  push_cast; ring

private lemma hatChiRe_zero_pos : 0 < hatChiRe 0 := by
  dsimp [hatChiRe]
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  have hint : Integrable (fun t : ℝ => (chi t : ℝ)) :=
    chi_contDiff.continuous.integrable_of_hasCompactSupport chi_hasCompactSupport
  have hle : ∫ t in Set.Icc (-1 / 16 : ℝ) (1 / 16), (chi t : ℝ) ≤ ∫ t : ℝ, (chi t : ℝ) :=
    setIntegral_le_integral hint (Eventually.of_forall chi_nonneg)
  have heq : ∫ t in Set.Icc (-1 / 16 : ℝ) (1 / 16), (chi t : ℝ) = 1 / 8 := by
    have hcongr : Set.EqOn (fun t : ℝ => (chi t : ℝ)) (fun _ => (1 : ℝ)) (Set.Icc (-1 / 16) (1 / 16)) :=
      fun t ht => chi_eq_one (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

private lemma c0_pos : 0 < ∫ u : ℝ, chi u * hatChiRe u ^ 2 := by
  have hcont : Continuous (fun u : ℝ => chi u * hatChiRe u ^ 2) :=
    chi_contDiff.continuous.mul (hatChiRe_continuous.pow 2)
  have hint : Integrable (fun u : ℝ => chi u * hatChiRe u ^ 2) :=
    hcont.integrable_of_hasCompactSupport chi_hasCompactSupport.mul_right
  have hnn : ∀ u : ℝ, 0 ≤ chi u * hatChiRe u ^ 2 := fun u =>
    mul_nonneg (chi_nonneg u) (sq_nonneg _)
  have h0_pos : 0 < chi 0 * hatChiRe 0 ^ 2 := by
    rw [chi_eq_one (by norm_num), one_mul]
    exact sq_pos_of_pos hatChiRe_zero_pos
  have hopen : IsOpen {u : ℝ | 0 < chi u * hatChiRe u ^ 2} :=
    isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, _⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0_pos)
  have hle : ∫ u in Set.Icc (-δ / 2) (δ / 2), chi u * hatChiRe u ^ 2 ≤
      ∫ u : ℝ, chi u * hatChiRe u ^ 2 :=
    setIntegral_le_integral hint (Eventually.of_forall hnn)
  have hpos_int : 0 < ∫ u in Set.Icc (-δ / 2) (δ / 2), chi u * hatChiRe u ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -δ / 2 ≤ δ / 2)]
    exact intervalIntegral.integral_pos (by linarith : -δ / 2 < δ / 2)
      hcont.continuousOn (fun u _ => hnn u)
      ⟨0, ⟨by linarith, by linarith⟩, h0_pos⟩
  linarith

/-- Decay bound `hatChiRe x ^ 2 ≤ C_eta / x ^ 2` via one integration by parts on `[-1/4, 1/4]`. -/
private lemma exists_hatEta_decay :
    ∃ C_eta : ℝ, 0 < C_eta ∧ ∀ x : ℝ, x ≠ 0 → hatChiRe x ^ 2 ≤ C_eta / x ^ 2 := by
  have hchi'_cont : Continuous (deriv (fun t : ℝ => (chi t : ℝ))) :=
    (chi_contDiff.fderiv_right (m := (0 : ℕ)) (WithTop.coe_le_coe.mpr le_top) |>.continuous).clm_apply continuous_const
  let I1 : ℝ := ∫ t in (-1 / 4 : ℝ)..(1 / 4), |deriv (fun s : ℝ => (chi s : ℝ)) t|
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg (by norm_num) fun t _ => abs_nonneg _
  let C_eta : ℝ := (I1 / (2 * Real.pi)) ^ 2 + 1
  refine ⟨C_eta, by positivity, fun x hx => ?_⟩
  have hhat_eq : hatChiRe x = ∫ t in (-1 / 4 : ℝ)..(1 / 4), chi t * Real.cos (2 * Real.pi * x * t) := by
    dsimp [hatChiRe]
    symm
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      by_contra hne
      have hchi : chi t ≠ 0 := left_ne_zero_of_mul hne
      have hlt : |t| < 1 / 8 := by by_contra h; exact hchi (chi_eq_zero (not_lt.mp h))
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact ht ⟨by linarith, by linarith⟩
  have h2px_ne : 2 * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => (chi t : ℝ))
    (u' := deriv (fun s : ℝ => (chi s : ℝ)))
    (v := fun t : ℝ => Real.sin (2 * Real.pi * x * t) / (2 * Real.pi * x))
    (v' := fun t : ℝ => Real.cos (2 * Real.pi * x * t))
    (a := -1 / 4) (b := 1 / 4)
    (fun t _ => (chi_contDiff.differentiable (by simp) t).hasDerivAt)
    (fun t _ => by
      have h1 := (Real.hasDerivAt_sin (2 * Real.pi * x * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * x))
      have h2 := h1.div_const (2 * Real.pi * x)
      rw [show Real.cos (2 * Real.pi * x * t) * (2 * Real.pi * x) / (2 * Real.pi * x) =
        Real.cos (2 * Real.pi * x * t) by field_simp [h2px_ne]] at h2
      exact h2)
    (hchi'_cont.intervalIntegrable _ _)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hbc1 : chi (1 / 4 : ℝ) = 0 := chi_eq_zero (by norm_num)
  have hbc2 : chi (-1 / 4 : ℝ) = 0 := chi_eq_zero (by norm_num)
  rw [hbc1, hbc2, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  rw [hhat_eq, hibp]
  have habs_le : |-(∫ t in (-1 / 4 : ℝ)..(1 / 4),
      deriv (fun s : ℝ => (chi s : ℝ)) t * (Real.sin (2 * Real.pi * x * t) / (2 * Real.pi * x)))| ≤
      I1 / (2 * Real.pi * |x|) := by
    rw [abs_neg]
    have hbd : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
        ‖deriv (fun s : ℝ => (chi s : ℝ)) t * (Real.sin (2 * Real.pi * x * t) / (2 * Real.pi * x))‖ ≤
        |deriv (fun s : ℝ => (chi s : ℝ)) t| / (2 * Real.pi * |x|) := fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos]
      have hsin : |Real.sin (2 * Real.pi * x * t)| ≤ 1 := Real.abs_sin_le_one _
      calc |deriv (fun s : ℝ => (chi s : ℝ)) t| * (|Real.sin (2 * Real.pi * x * t)| / (2 * Real.pi * |x|))
          ≤ |deriv (fun s : ℝ => (chi s : ℝ)) t| * (1 / (2 * Real.pi * |x|)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsin (by positivity)) (abs_nonneg _)
        _ = |deriv (fun s : ℝ => (chi s : ℝ)) t| / (2 * Real.pi * |x|) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
      (Eventually.of_forall fun t ht => hbd t (Set.Ioc_subset_Icc_self ht))
      ((hchi'_cont.abs.div_const (2 * Real.pi * |x|)).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_div] at hnorm
    exact hnorm
  have hsq : (-(∫ t in (-1 / 4 : ℝ)..(1 / 4),
      deriv (fun s : ℝ => (chi s : ℝ)) t * (Real.sin (2 * Real.pi * x * t) / (2 * Real.pi * x)))) ^ 2 ≤
      (I1 / (2 * Real.pi * |x|)) ^ 2 := by
    nlinarith [habs_le, sq_abs (-(∫ t in (-1 / 4 : ℝ)..(1 / 4),
      deriv (fun s : ℝ => (chi s : ℝ)) t * (Real.sin (2 * Real.pi * x * t) / (2 * Real.pi * x)))),
      abs_nonneg (-(∫ t in (-1 / 4 : ℝ)..(1 / 4),
      deriv (fun s : ℝ => (chi s : ℝ)) t * (Real.sin (2 * Real.pi * x * t) / (2 * Real.pi * x))))]
  have hrhs : (I1 / (2 * Real.pi * |x|)) ^ 2 = (I1 / (2 * Real.pi)) ^ 2 / x ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]; ring
  rw [hrhs] at hsq
  calc _ ≤ (I1 / (2 * Real.pi)) ^ 2 / x ^ 2 := hsq
    _ ≤ C_eta / x ^ 2 := div_le_div_of_nonneg_right (by dsimp [C_eta]; linarith) (sq_nonneg x)

/-! ### Section 3: Counterexample function `f ∈ ℬ̇(ℝ)` with all derivatives vanishing at `∞` -/

/-- Dyadic-block decaying weight `aCoeff m = 1 / Nat.log 2 m` for `m ≥ 2`. -/
private noncomputable def aCoeff (m : ℕ) : ℝ :=
  if 2 ≤ m then (1 : ℝ) / (Nat.log 2 m : ℝ) else 0

private lemma aCoeff_nonneg (m : ℕ) : 0 ≤ aCoeff m := by
  dsimp [aCoeff]; split_ifs <;> positivity

private lemma aCoeff_le_one (m : ℕ) : aCoeff m ≤ 1 := by
  dsimp [aCoeff]
  split_ifs with hm
  · have hlog : 1 ≤ Nat.log 2 m := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      simpa using hm
    have h1 : (1 : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast hlog
    exact div_le_one_of_le₀ h1 (by positivity)
  · norm_num

private lemma aCoeff_le_of_pow_le {m J : ℕ} (hJ : 1 ≤ J) (hm : 2 ^ J ≤ m) :
    aCoeff m ≤ 1 / (J : ℝ) := by
  have hm2 : 2 ≤ m := le_trans (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ) hm
  simp only [aCoeff, if_pos hm2]
  have hlog : J ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hm
  have hJr : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlogr : (J : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast hlog
  exact one_div_le_one_div_of_le hJr hlogr

/-- Piece-by-piece smooth bump train `f1(x) = ∑_{m ≥ 2} aCoeff m * chi (x - m)`. -/
private noncomputable def f1 (x : ℝ) : ℝ :=
  let n : ℤ := Int.floor (x + 1 / 2)
  if 2 ≤ n then aCoeff n.toNat * chi (x - (n : ℝ)) else 0

private lemma f1_eq_on_nhds_int (n : ℤ) {x : ℝ} (hx : |x - (n : ℝ)| < 1 / 2) :
    f1 x = if 2 ≤ n then aCoeff n.toNat * chi (x - (n : ℝ)) else 0 := by
  rcases abs_lt.mp hx with ⟨h1, h2⟩
  have hfloor : Int.floor (x + 1 / 2) = n := by
    rw [Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩
  simp only [f1, hfloor]

private lemma f1_eq_zero_of_dist_ge {x : ℝ} (hdist : ∀ n : ℤ, 1 / 8 ≤ |x - (n : ℝ)|) :
    f1 x = 0 := by
  dsimp [f1]
  split_ifs
  · rw [chi_eq_zero (hdist _), mul_zero]
  · rfl

private lemma f1_eq_on_open_unit (n : ℤ) :
    ∀ x ∈ Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      f1 x = if 2 ≤ n then aCoeff n.toNat * chi (x - (n : ℝ)) else 0 :=
  fun x hx => f1_eq_on_nhds_int n (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private lemma f1_eq_zero_near_half_int (n : ℤ) :
    ∀ x ∈ Set.Ioo ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4), f1 x = 0 := by
  intro x hx
  apply f1_eq_zero_of_dist_ge
  intro m
  by_cases hle : m ≤ n
  · have hm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
  · have hge : n + 1 ≤ m := by omega
    have hm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
    rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]

private lemma f1_nonneg (x : ℝ) : 0 ≤ f1 x := by
  dsimp [f1]; split_ifs
  · exact mul_nonneg (aCoeff_nonneg _) (chi_nonneg _)
  · exact le_refl _

private lemma f1_le_one (x : ℝ) : f1 x ≤ 1 := by
  dsimp [f1]; split_ifs
  · exact mul_le_one₀ (aCoeff_le_one _) (chi_nonneg _) (chi_le_one _)
  · norm_num

private lemma f1_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : f1 x = 0 := by
  dsimp [f1]
  split_ifs with h2
  · have hn : (2 : ℝ) ≤ (Int.floor (x + 1 / 2) : ℝ) := by exact_mod_cast h2
    have hfl : (Int.floor (x + 1 / 2) : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    linarith
  · rfl

private lemma f1_contDiff : ContDiff ℝ (⊤ : ℕ∞) f1 := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let n : ℤ := Int.floor x
  have hn_lo : (n : ℝ) ≤ x := Int.floor_le x
  have hn_hi : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases h1 : x < (n : ℝ) + 1 / 2
  · have hmem : Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ∈ 𝓝 x :=
      isOpen_Ioo.mem_nhds ⟨by linarith, h1⟩
    have hev : f1 =ᶠ[𝓝 x] fun y => if 2 ≤ n then aCoeff n.toNat * chi (y - (n : ℝ)) else 0 :=
      Filter.mem_of_superset hmem fun y hy => f1_eq_on_open_unit n y hy
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    split_ifs
    · exact contDiffAt_const.mul (chi_contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
    · exact contDiffAt_const
  · by_cases h2 : x < (n : ℝ) + 3 / 4
    · have hmem : Set.Ioo ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4) ∈ 𝓝 x :=
        isOpen_Ioo.mem_nhds ⟨by linarith [not_lt.mp h1], h2⟩
      have hev : f1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.mem_of_superset hmem fun y hy => f1_eq_zero_near_half_int n y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hmem : Set.Ioo (((n + 1 : ℤ) : ℝ) - 1 / 2) (((n + 1 : ℤ) : ℝ) + 1 / 2) ∈ 𝓝 x :=
        isOpen_Ioo.mem_nhds ⟨by push_cast; linarith [not_lt.mp h2], by push_cast; linarith⟩
      have hev : f1 =ᶠ[𝓝 x] fun y =>
          if 2 ≤ n + 1 then aCoeff (n + 1).toNat * chi (y - ((n + 1 : ℤ) : ℝ)) else 0 :=
        Filter.mem_of_superset hmem fun y hy => f1_eq_on_open_unit (n + 1) y hy
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      split_ifs
      · exact contDiffAt_const.mul (chi_contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
      · exact contDiffAt_const

private lemma f1_iteratedFDeriv_tendsto_zero (k : ℕ) :
    Tendsto (iteratedFDeriv ℝ k f1) (cocompact ℝ) (𝓝 0) := by
  have hchi_k_cont : Continuous (fun u : ℝ => ‖iteratedFDeriv ℝ k (fun t : ℝ => (chi t : ℝ)) u‖) :=
    (chi_contDiff.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 / 2 : ℝ) (1 / 2)) hchi_k_cont.continuousOn
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ_gt⟩ := exists_nat_gt (M' / ε)
  let J' : ℕ := max J 1
  have hJ'_pos : 1 ≤ J' := le_max_right J 1
  have hJ'_gt : M' / ε < (J' : ℝ) := lt_of_lt_of_le hJ_gt (by exact_mod_cast le_max_left J 1)
  have hM_div : M' / (J' : ℝ) < ε := by
    have hJ'_r : (0 : ℝ) < (J' : ℝ) := by exact_mod_cast (by omega : 0 < J')
    rw [div_lt_iff₀ hJ'_r]
    have := (div_lt_iff₀ hε).mp hJ'_gt
    linarith
  let R : ℝ := (2 ^ J' : ℕ) + 1
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(Set.Icc (-R) R)ᶜ, isCompact_Icc.compl_mem_cocompact, fun x hx => ?_⟩
  rw [dist_zero_right]
  have hxR : R < |x| := by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by dsimp [R] at h; linarith [show (0 : ℝ) ≤ (2 ^ J' : ℕ) by positivity])]; linarith
    · rw [abs_of_pos (by dsimp [R] at h; linarith [show (0 : ℝ) ≤ (2 ^ J' : ℕ) by positivity])]; linarith
  let n : ℤ := Int.floor (x + 1 / 2)
  have hn_lo : (n : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hn_hi : x + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  by_cases hnear : |x - (n : ℝ)| < 1 / 4
  · have hmem : Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ∈ 𝓝 x :=
      isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp hnear).1], by linarith [(abs_lt.mp hnear).2]⟩
    have hev : f1 =ᶠ[𝓝 x] fun y => if 2 ≤ n then aCoeff n.toNat * chi (y - (n : ℝ)) else 0 :=
      Filter.mem_of_superset hmem fun y hy => f1_eq_on_open_unit n y hy
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    split_ifs with h2
    · have hnorm_eq : ‖iteratedFDeriv ℝ k (fun y => aCoeff n.toNat * chi (y - (n : ℝ))) x‖ =
          aCoeff n.toNat * ‖iteratedFDeriv ℝ k (fun t : ℝ => (chi t : ℝ)) (x - (n : ℝ))‖ := by
        have h1 : (fun y : ℝ => aCoeff n.toNat * chi (y - (n : ℝ))) =
            fun y => aCoeff n.toNat • (fun t : ℝ => (chi t : ℝ)) (y + (-(n : ℝ))) := by
          funext y; simp [smul_eq_mul, sub_eq_add_neg]
        rw [h1]
        have hsm := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (a := aCoeff n.toNat)
          (f := fun y : ℝ => (chi (y + (-(n : ℝ))) : ℝ)) (x := x)
          ((chi_contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        change ‖iteratedFDeriv ℝ k (aCoeff n.toNat • fun y : ℝ => (chi (y + (-(n : ℝ))) : ℝ)) x‖ = _
        rw [hsm, iteratedFDeriv_comp_add_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (aCoeff_nonneg _), ← sub_eq_add_neg]
      rw [hnorm_eq]
      have hx_pos : 0 < x := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith [(abs_lt.mp hnear).1]
      have hx_gt_R : R < x := by rwa [abs_of_pos hx_pos] at hxR
      have hn_ge_pow : 2 ^ J' ≤ n.toNat := by
        have hr : ((2 ^ J' : ℕ) : ℝ) < (n : ℝ) := by
          dsimp [R] at hx_gt_R
          linarith [(abs_lt.mp hnear).2]
        have hz : ((2 ^ J' : ℕ) : ℤ) ≤ n := by
          have : ((2 ^ J' : ℕ) : ℝ) ≤ (n : ℝ) := hr.le
          exact_mod_cast this
        omega
      have ha_le : aCoeff n.toNat ≤ 1 / (J' : ℝ) := aCoeff_le_of_pow_le hJ'_pos hn_ge_pow
      have hchi_le : ‖iteratedFDeriv ℝ k (fun t : ℝ => (chi t : ℝ)) (x - (n : ℝ))‖ ≤ M' := by
        have hmem_Icc : x - (n : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith [(abs_lt.mp hnear).1], by linarith [(abs_lt.mp hnear).2]⟩
        have hb := hM (x - (n : ℝ)) hmem_Icc
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
        exact hb.trans (le_max_left M 1)
      calc aCoeff n.toNat * ‖iteratedFDeriv ℝ k (fun t : ℝ => (chi t : ℝ)) (x - (n : ℝ))‖
          ≤ (1 / (J' : ℝ)) * M' := mul_le_mul ha_le hchi_le (norm_nonneg _) (by positivity)
        _ = M' / (J' : ℝ) := by ring
        _ < ε := hM_div
    · have h0 : iteratedFDeriv ℝ k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
        cases k with
        | zero => ext; simp
        | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      rw [h0, norm_zero]
      exact hε
  · have hge : 1 / 4 ≤ |x - (n : ℝ)| := not_lt.mp hnear
    have hzero : f1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hmem : Set.Ioo (x - 1 / 16) (x + 1 / 16) ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      filter_upwards [hmem] with y hy
      apply f1_eq_zero_of_dist_ge
      intro m
      have hxm : 1 / 4 ≤ |x - (m : ℝ)| := by
        by_cases hmn : m = n
        · subst hmn; exact hge
        · by_cases hlt : m < n
          · have hm : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            rw [abs_of_pos (by linarith)]; linarith
          · have hgt : n + 1 ≤ m := by omega
            have hm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
            rw [abs_of_neg (by linarith)]; linarith
      have hyx : |y - x| < 1 / 16 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have htri : |x - (m : ℝ)| ≤ |y - (m : ℝ)| + |y - x| := by
        calc |x - (m : ℝ)| = |(y - (m : ℝ)) - (y - x)| := by ring_nf
          _ ≤ |y - (m : ℝ)| + |y - x| := abs_sub _ _
      linarith
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
      cases k with
      | zero => ext; simp
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    rw [h0, norm_zero]
    exact hε

/-- Lifted counterexample `fE(x) = (f1 (e1 x) : ℂ)` on `EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def fE (x : E1) : ℂ := (f1 (e1 x) : ℂ)

private lemma fE_contDiff : ContDiff ℝ (⊤ : ℕ∞) fE :=
  (Complex.ofRealCLM.contDiff.comp f1_contDiff).comp e1.toContinuousLinearMap.contDiff

private lemma fE_iteratedFDeriv_tendsto_zero (k : ℕ) :
    Tendsto (iteratedFDeriv ℝ k fE) (cocompact E1) (𝓝 0) := by
  have hcomp_cocompact : Tendsto e1 (cocompact E1) (cocompact ℝ) := by
    rw [Filter.tendsto_def]
    intro s hs
    rw [Filter.mem_cocompact] at hs ⊢
    obtain ⟨t, ht_c, ht_sub⟩ := hs
    refine ⟨e1 ⁻¹' t, e1.toHomeomorph.isCompact_preimage.mpr ht_c, ?_⟩
    intro x hx
    exact ht_sub hx
  have h1 := (f1_iteratedFDeriv_tendsto_zero k).comp hcomp_cocompact
  rw [Metric.tendsto_nhds] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with x hx
  rw [dist_zero_right] at hx ⊢
  have hnorm_le : ‖iteratedFDeriv ℝ k fE x‖ ≤ ‖iteratedFDeriv ℝ k f1 (e1 x)‖ := by
    have hfeq : fE = Complex.ofRealCLM ∘ (f1 ∘ e1.toContinuousLinearMap) := rfl
    rw [hfeq, Complex.ofRealCLM.iteratedFDeriv_comp_left
      (f1_contDiff.comp e1.toContinuousLinearMap.contDiff).contDiffAt (WithTop.coe_le_coe.mpr le_top),
      e1.toContinuousLinearMap.iteratedFDeriv_comp_right f1_contDiff x (WithTop.coe_le_coe.mpr le_top)]
    have hL1 := Complex.ofRealCLM.norm_compContinuousMultilinearMap_le
      ((iteratedFDeriv ℝ k f1 (e1.toContinuousLinearMap x)).compContinuousLinearMap fun _ => e1.toContinuousLinearMap)
    have hL2 := (iteratedFDeriv ℝ k f1 (e1.toContinuousLinearMap x)).norm_compContinuousLinearMap_le
      (fun _ => e1.toContinuousLinearMap)
    have hn1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by simp
    have hn2 : ‖e1.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        rw [one_mul]; exact (e1.norm_map y).le
    have hprod : ∏ _i : Fin k, ‖e1.toContinuousLinearMap‖ ≤ 1 := by
      calc ∏ _i : Fin k, ‖e1.toContinuousLinearMap‖ ≤ ∏ _i : Fin k, (1 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hn2)
        _ = 1 := by simp
    calc _ ≤ ‖Complex.ofRealCLM‖ * (‖iteratedFDeriv ℝ k f1 (e1 x)‖ * ∏ _i : Fin k, ‖e1.toContinuousLinearMap‖) :=
          hL1.trans (mul_le_mul_of_nonneg_left hL2 (norm_nonneg _))
      _ ≤ 1 * (‖iteratedFDeriv ℝ k f1 (e1 x)‖ * 1) :=
          mul_le_mul hn1 (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (by positivity) zero_le_one
      _ = ‖iteratedFDeriv ℝ k f1 (e1 x)‖ := by ring
  exact lt_of_le_of_lt hnorm_le hx

/-! ### Section 4: Uniform Gibbs bound for `∑_{k=2}^N sin(2π k ξ) / k` -/

private lemma dirichlet_sin_sum_bound {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) (k : ℕ) :
    |∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ)| ≤ Real.pi / θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_ge : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
    linarith
  have htel : 2 * Real.sin (θ / 2) * ∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ) =
      Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ) := by
    induction k with
    | zero => simp [div_eq_inv_mul]
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]
      have htrig : 2 * Real.sin (θ / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
          Real.cos (((m : ℝ) + 1 / 2) * θ) - Real.cos ((((m + 1 : ℕ) : ℝ) + 1 / 2) * θ) := by
        have h1 := Real.cos_sub (((m : ℝ) + 1) * θ) (θ / 2)
        have h2 := Real.cos_add (((m : ℝ) + 1) * θ) (θ / 2)
        have ha : ((m : ℝ) + 1) * θ - θ / 2 = ((m : ℝ) + 1 / 2) * θ := by ring
        have hb : ((m : ℝ) + 1) * θ + θ / 2 = (((m + 1 : ℕ) : ℝ) + 1 / 2) * θ := by push_cast; ring
        rw [ha] at h1
        rw [hb] at h2
        push_cast at h2 ⊢; linarith
      rw [htrig]; ring
  have h2_le : 2 * Real.sin (θ / 2) * |∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ)| ≤ 2 := by
    have h1 : |2 * Real.sin (θ / 2) * ∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ)| =
        2 * Real.sin (θ / 2) * |∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ)| := by
      rw [abs_mul, abs_of_pos (by linarith)]
    rw [← h1, htel]
    calc |Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ)|
        ≤ |Real.cos (θ / 2)| + |Real.cos (((k : ℝ) + 1 / 2) * θ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hle1 : |∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ)| ≤ 1 / Real.sin (θ / 2) := by
    rw [le_div_iff₀ hsin_pos]; linarith
  have hle2 : 1 / Real.sin (θ / 2) ≤ Real.pi / θ := by
    have := one_div_le_one_div_of_le (by positivity : 0 < θ / Real.pi) hsin_ge
    rwa [one_div_div] at this
  exact hle1.trans hle2

private lemma sin_harmonic_bound_Ioc {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) (N : ℕ) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 + 2 * Real.pi := by
  let M : ℕ := min N (Nat.floor (1 / θ))
  have hM_le_N : M ≤ N := min_le_left _ _
  have hsplit : ∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ) =
      (∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)) +
      (∑ k ∈ Finset.Icc (M + 1) N, Real.sin ((k : ℝ) * θ) / (k : ℝ)) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit]
  have hlow : |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 := by
    calc |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 M, |Real.sin ((k : ℝ) * θ) / (k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 M, θ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          rw [abs_div, abs_of_pos hkp, div_le_iff₀ hkp]
          calc |Real.sin ((k : ℝ) * θ)| ≤ |(k : ℝ) * θ| := Real.abs_sin_le_abs
            _ = θ * (k : ℝ) := by rw [abs_of_pos (mul_pos hkp hθ0)]; ring
      _ = (M : ℝ) * θ := by simp [Nat.card_Icc]
      _ ≤ (1 / θ) * θ := by
          refine mul_le_mul_of_nonneg_right ?_ hθ0.le
          have h1 : (M : ℝ) ≤ (Nat.floor (1 / θ) : ℝ) := by exact_mod_cast min_le_right N _
          exact h1.trans (Nat.floor_le (by positivity))
      _ = 1 := one_div_mul_cancel hθ0.ne'
  have hhigh : |∑ k ∈ Finset.Icc (M + 1) N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 2 * Real.pi := by
    by_cases hMN : M = N
    · rw [hMN]
      have hempty : Finset.Icc (N + 1) N = ∅ := by ext k; simp
      rw [hempty, Finset.sum_empty, abs_zero]; positivity
    · have hM_lt : M < N := lt_of_le_of_ne hM_le_N hMN
      have hM_fl : (1 / θ) < (M : ℝ) + 1 := by
        have hfl : M = Nat.floor (1 / θ) := by
          by_cases h : N ≤ Nat.floor (1 / θ)
          · exfalso
            have hMN' : M = N := min_eq_left h
            exact hMN hMN'
          · exact min_eq_right (Nat.le_of_not_le h)
        rw [hfl]
        exact Nat.lt_floor_add_one (1 / θ)
      let D : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ)
      have hD_bd : ∀ k : ℕ, |D k| ≤ Real.pi / θ := fun k => dirichlet_sin_sum_bound hθ0 hθpi k
      have hD_step : ∀ k : ℕ, 1 ≤ k → Real.sin ((k : ℝ) * θ) = D k - D (k - 1) := fun k hk => by
        cases k with
        | zero => omega
        | succ m =>
          dsimp [D]
          have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          simp
      have habel : ∑ k ∈ Finset.Icc (M + 1) N, Real.sin ((k : ℝ) * θ) / (k : ℝ) =
          D N / (N : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc (M + 1) (N - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        have hind : ∀ n : ℕ, M + 1 ≤ n →
            ∑ k ∈ Finset.Icc (M + 1) n, Real.sin ((k : ℝ) * θ) / (k : ℝ) =
            D n / (n : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
            ∑ k ∈ Finset.Icc (M + 1) (n - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            by_cases hbase : M + 1 = m + 1
            · have hmM : m = M := by omega
              rw [hmM]
              simp only [Nat.add_sub_cancel]
              have h1 : Finset.Icc (M + 1) (M + 1) = {M + 1} := by ext j; simp
              have h2 : Finset.Icc (M + 1) M = ∅ := by ext j; simp
              rw [h1, Finset.sum_singleton, h2, Finset.sum_empty, add_zero, hD_step (M + 1) (by omega)]
              simp [sub_div]
            · have hm : M + 1 ≤ m := by omega
              have hsp1 : Finset.Icc (M + 1) (m + 1) = insert (m + 1) (Finset.Icc (M + 1) m) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hsp2 : Finset.Icc (M + 1) m = insert m (Finset.Icc (M + 1) (m - 1)) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsp1, Finset.sum_insert (by simp), ih hm, hD_step (m + 1) (by omega)]
              simp only [Nat.add_sub_cancel]
              rw [hsp2, Finset.sum_insert (by simp; omega)]
              ring
        exact hind N (by omega)
      rw [habel]
      have htel_diff : ∑ k ∈ Finset.Icc (M + 1) (N - 1),
          (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ) := by
        have hind : ∀ n : ℕ, M + 1 ≤ n →
            ∑ k ∈ Finset.Icc (M + 1) (n - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
            1 / ((M + 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            by_cases hbase : M + 1 = m + 1
            · have hmM : m = M := by omega
              rw [hmM]
              have h2 : Finset.Icc (M + 1) M = ∅ := by ext j; simp
              simp
            · have hm : M + 1 ≤ m := by omega
              simp only [Nat.add_sub_cancel]
              have hsp : Finset.Icc (M + 1) m = insert m (Finset.Icc (M + 1) (m - 1)) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp; omega), ih hm]
              ring
        exact hind N (by omega)
      have hsum_bd : |∑ k ∈ Finset.Icc (M + 1) (N - 1),
          D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
          (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ)) := by
        calc |∑ k ∈ Finset.Icc (M + 1) (N - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
            ≤ ∑ k ∈ Finset.Icc (M + 1) (N - 1), |D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc (M + 1) (N - 1), (Real.pi / θ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
              have hdiff_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
                have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
                have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                linarith [one_div_le_one_div_of_le hkp hle]
              rw [abs_mul, abs_of_nonneg hdiff_nn]
              exact mul_le_mul_of_nonneg_right (hD_bd k) hdiff_nn
          _ = (Real.pi / θ) * ∑ k ∈ Finset.Icc (M + 1) (N - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum]
          _ = (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ)) := by rw [htel_diff]
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos M)
      have h1 : |D N / (N : ℝ) - D M / ((M + 1 : ℕ) : ℝ)| ≤
          (Real.pi / θ) * (1 / (N : ℝ) + 1 / ((M + 1 : ℕ) : ℝ)) := by
        calc |D N / (N : ℝ) - D M / ((M + 1 : ℕ) : ℝ)|
            ≤ |D N / (N : ℝ)| + |D M / ((M + 1 : ℕ) : ℝ)| := abs_sub _ _
          _ = |D N| / (N : ℝ) + |D M| / ((M + 1 : ℕ) : ℝ) := by
              rw [abs_div, abs_div, abs_of_pos hNp, abs_of_pos hMp]
          _ ≤ (Real.pi / θ) / (N : ℝ) + (Real.pi / θ) / ((M + 1 : ℕ) : ℝ) :=
              add_le_add (div_le_div_of_nonneg_right (hD_bd N) hNp.le)
                (div_le_div_of_nonneg_right (hD_bd M) hMp.le)
          _ = (Real.pi / θ) * (1 / (N : ℝ) + 1 / ((M + 1 : ℕ) : ℝ)) := by ring
      have htot : |D N / (N : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc (M + 1) (N - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
          (Real.pi / θ) * (2 / ((M + 1 : ℕ) : ℝ)) := by
        calc _ ≤ |D N / (N : ℝ) - D M / ((M + 1 : ℕ) : ℝ)| +
              |∑ k ∈ Finset.Icc (M + 1) (N - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
              abs_add_le _ _
          _ ≤ (Real.pi / θ) * (1 / (N : ℝ) + 1 / ((M + 1 : ℕ) : ℝ)) +
              (Real.pi / θ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ)) := add_le_add h1 hsum_bd
          _ = (Real.pi / θ) * (2 / ((M + 1 : ℕ) : ℝ)) := by ring
      have hprod : 1 < θ * ((M + 1 : ℕ) : ℝ) := by
        have h1' : (1 / θ) < ((M + 1 : ℕ) : ℝ) := by push_cast; exact hM_fl
        have := (div_lt_iff₀ hθ0).mp h1'
        linarith
      calc _ ≤ (Real.pi / θ) * (2 / ((M + 1 : ℕ) : ℝ)) := htot
        _ = (2 * Real.pi) / (θ * ((M + 1 : ℕ) : ℝ)) := by ring
        _ ≤ 2 * Real.pi := div_le_self (by positivity) hprod.le
  exact (abs_add_le _ _).trans (add_le_add hlow hhigh)

/-- Uniform bound `|∑_{k=2}^N sin(2π k ξ) / k| ≤ 2 + 2 * π` for all `ξ : ℝ` and `N : ℕ`. -/
private lemma sin_harmonic_bound_all (ξ : ℝ) (N : ℕ) :
    |∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ)| ≤ 2 + 2 * Real.pi := by
  have hall : ∀ θ : ℝ, |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 + 2 * Real.pi := by
    intro θ
    let q : ℤ := Int.floor (θ / (2 * Real.pi))
    let φ : ℝ := θ - (q : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hφ_lo : 0 ≤ φ := by
      have := Int.floor_le (θ / (2 * Real.pi))
      have hmul := (le_div_iff₀ h2pi_pos).mp this
      dsimp [φ]; linarith
    have hφ_hi : φ < 2 * Real.pi := by
      have := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have hmul := (div_lt_iff₀ h2pi_pos).mp this
      dsimp [φ]; linarith
    have hper : ∀ k : ℕ, Real.sin ((k : ℝ) * θ) = Real.sin ((k : ℝ) * φ) := fun k => by
      have heq : (k : ℝ) * θ = (k : ℝ) * φ + ((k * q : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [φ]; push_cast; ring
      rw [heq, Real.sin_add_int_mul_two_pi]
    simp_rw [hper]
    by_cases h0 : φ = 0
    · rw [h0]; simp; positivity
    · have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_lo (Ne.symm h0)
      by_cases hpi : φ ≤ Real.pi
      · exact sin_harmonic_bound_Ioc hφ_pos hpi N
      · let ψ : ℝ := 2 * Real.pi - φ
        have hψ0 : 0 < ψ := by dsimp [ψ]; linarith
        have hψpi : ψ ≤ Real.pi := by dsimp [ψ]; linarith [not_le.mp hpi]
        have hrefl : ∀ k : ℕ, Real.sin ((k : ℝ) * φ) = -Real.sin ((k : ℝ) * ψ) := fun k => by
          have heq : (k : ℝ) * φ = -((k : ℝ) * ψ) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
            dsimp [ψ]; push_cast; ring
          rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        simp_rw [hrefl, neg_div, Finset.sum_neg_distrib, abs_neg]
        exact sin_harmonic_bound_Ioc hψ0 hψpi N
  by_cases hN : N < 2
  · have hempty : Finset.Icc 2 N = ∅ := by ext k; simp; omega
    rw [hempty, Finset.sum_empty, abs_zero]; positivity
  · have h1N : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum1 := hall (2 * Real.pi * ξ)
    have hcongr : (∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * (2 * Real.pi * ξ)) / (k : ℝ)) =
        Real.sin (2 * Real.pi * ξ) +
        ∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ) := by
      rw [h1N, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, one_mul, div_one]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by congr 1; congr 1; ring
    rw [hcongr] at hsum1
    have hsin1 : |Real.sin (2 * Real.pi * ξ)| ≤ 1 := Real.abs_sin_le_one _
    have htri : |∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ)| ≤
        |Real.sin (2 * Real.pi * ξ) +
          ∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ)| +
        |Real.sin (2 * Real.pi * ξ)| := by
      calc |∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ)|
          = |(Real.sin (2 * Real.pi * ξ) +
              ∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ)) -
              Real.sin (2 * Real.pi * ξ)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith

/-! ### Section 5: Test functions `φ_N`, dyadic harmonic divergence, and final disproof -/

private noncomputable def phi1 (N : ℕ) (ξ : ℝ) : ℂ :=
  ((eta ξ * ∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ) : ℝ) : ℂ)

private lemma phi1_contDiff (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phi1 N) := by
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ =>
      ∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * ξ) / (k : ℝ)) := by
    refine ContDiff.sum fun k _ => ?_
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  exact Complex.ofRealCLM.contDiff.comp (eta_contDiff.mul hsum)

private lemma phi1_tsupport_subset (N : ℕ) : tsupport (phi1 N) ⊆ Set.Icc (-1 / 4) (1 / 4) := by
  refine closure_minimal ?_ isClosed_Icc
  intro ξ hξ
  rw [Function.mem_support] at hξ
  have heta_ne : eta ξ ≠ 0 := by
    intro h0; apply hξ; simp [phi1, h0]
  exact eta_tsupport_subset (subset_closure (Function.mem_support.mpr heta_ne))

private noncomputable def phiSchwartz (N : ℕ) : 𝓢(E1, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E1 => phi1 N (e1 ξ))
    (HasCompactSupport.of_support_subset_isCompact
      (e1.toHomeomorph.isCompact_preimage.mpr isCompact_Icc)
      (fun _ξ hξ => phi1_tsupport_subset N (subset_closure hξ)))
    ((phi1_contDiff N).comp e1.toContinuousLinearMap.contDiff)

private lemma fourier_phi1 (N : ℕ) (x : ℝ) :
    FourierTransform.fourier (phi1 N) x =
      (1 / (2 * Complex.I)) *
      ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℂ)) *
        (((hatChiRe (x - (k : ℝ)) ^ 2 : ℝ) : ℂ) - ((hatChiRe (x + (k : ℝ)) ^ 2 : ℝ) : ℂ)) := by
  rw [Real.fourier_eq]
  have hpt : ∀ ξ : ℝ,
      Real.fourierChar (-inner ℝ ξ x) • phi1 N ξ =
      ∑ k ∈ Finset.Icc 2 N,
        (1 / (2 * Complex.I)) * (1 / (k : ℂ)) *
          (Real.fourierChar (-inner ℝ ξ (x - (k : ℝ))) • (eta ξ : ℂ) -
           Real.fourierChar (-inner ℝ ξ (x + (k : ℝ))) • (eta ξ : ℂ)) := by
    intro ξ
    dsimp [phi1]
    push_cast
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, conj_trivial]
    have hsin : Complex.sin (2 * ↑Real.pi * ↑k * ↑ξ) =
        (Complex.exp (↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I) -
         Complex.exp (-(↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I))) / (2 * Complex.I) := by
      rw [Complex.sin, eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      have he_pos : Complex.exp (2 * ↑Real.pi * ↑k * ↑ξ * Complex.I) =
          Complex.exp (↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I) := by congr 1; push_cast; ring
      have he_neg : Complex.exp (-(2 * ↑Real.pi * ↑k * ↑ξ) * Complex.I) =
          Complex.exp (-(↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I)) := by congr 1; push_cast; ring
      rw [he_pos, he_neg]
      calc (Complex.exp (-(↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I)) -
              Complex.exp (↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I)) * Complex.I / 2 * (2 * Complex.I)
          = (Complex.exp (-(↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I)) -
              Complex.exp (↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I)) * Complex.I ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have he1 : Complex.exp (↑(2 * Real.pi * -(x * ξ)) * Complex.I) *
        Complex.exp (↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * -((x - (k : ℝ)) * ξ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (↑(2 * Real.pi * -(x * ξ)) * Complex.I) *
        Complex.exp (-(↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I)) =
        Complex.exp (↑(2 * Real.pi * -((x + (k : ℝ)) * ξ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsin]
    calc Complex.exp (↑(2 * Real.pi * -(x * ξ)) * Complex.I) *
          (↑(eta ξ) * ((Complex.exp (↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I) -
            Complex.exp (-(↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I))) / (2 * Complex.I) / ↑k))
        = (1 / (2 * Complex.I)) * (1 / (k : ℂ)) *
          ((Complex.exp (↑(2 * Real.pi * -(x * ξ)) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I)) * ↑(eta ξ) -
           (Complex.exp (↑(2 * Real.pi * -(x * ξ)) * Complex.I) *
            Complex.exp (-(↑(2 * Real.pi * (k : ℝ) * ξ) * Complex.I))) * ↑(eta ξ)) := by ring
      _ = _ := by rw [he1, he2]
  simp_rw [hpt]
  have hint_eta : ∀ w : ℝ, Integrable (fun ξ : ℝ => Real.fourierChar (-inner ℝ ξ w) • (eta ξ : ℂ)) :=
    fun w => (Real.fourierIntegral_convergent_iff w).mpr
      ((Complex.continuous_ofReal.comp eta_contDiff.continuous).integrable_of_hasCompactSupport
        (eta_hasCompactSupport.comp_left Complex.ofReal_zero))
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_sub (hint_eta _) (hint_eta _),
      ← Real.fourier_eq, ← Real.fourier_eq, fourier_eta_eq_sq, fourier_eta_eq_sq]
    ring
  · intro k _
    exact ((hint_eta _).sub (hint_eta _)).const_mul _

private lemma hatChiRe_sq_integrable : Integrable (fun x : ℝ => hatChiRe x ^ 2) := by
  obtain ⟨C_eta, hC_pos, hdec⟩ := exists_hatEta_decay
  have hcont : Continuous (fun x : ℝ => hatChiRe x ^ 2) := hatChiRe_continuous.pow 2
  have h1 : IntegrableOn (fun x : ℝ => hatChiRe x ^ 2) (Set.Icc (-1) 1) :=
    hcont.integrableOn_Icc
  have h2 : IntegrableOn (fun x : ℝ => hatChiRe x ^ 2) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ => C_eta * (1 / x ^ 2)) (Set.Ioi 1) := by
      have hi : IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Set.Ioi (1 : ℝ)) := by
        refine integrableOn_Ioi_deriv_of_nonneg (g := fun x : ℝ => -x⁻¹)
          (ContinuousAt.continuousWithinAt ((continuousAt_inv₀ one_ne_zero).neg))
          (fun x hx => by
            have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
            have h := (hasDerivAt_inv hx0).fun_neg
            rw [neg_neg, ← one_div] at h
            exact h)
          (fun x _ => by positivity)
          (by simpa using tendsto_inv_atTop_zero.neg)
      exact hi.const_mul C_eta
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one_div]
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    exact hdec x hx0
  have h3 : IntegrableOn (fun x : ℝ => hatChiRe x ^ 2) (Set.Iio (-1)) := by
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi (1 : ℝ))
      (f := fun x : ℝ => hatChiRe x ^ 2)
    have hpre : (Neg.neg ⁻¹' Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre] at hcomp
    have heven : (fun x : ℝ => hatChiRe (-x) ^ 2) = fun x => hatChiRe x ^ 2 := by
      funext x
      have h : hatChiRe (-x) = hatChiRe x := by
        dsimp [hatChiRe]; congr 1; funext t; rw [mul_neg, neg_mul, Real.cos_neg]
      rw [h]
    change IntegrableOn (fun x : ℝ => hatChiRe (-x) ^ 2) (Set.Iio (-1)) volume ↔ _ at hcomp
    rw [heven] at hcomp
    exact hcomp.mpr h2
  have hunion : (Set.univ : Set ℝ) = Set.Iio (-1) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : x < -1
    · exact Or.inl h1
    · by_cases h2 : x ≤ 1
      · exact Or.inr (Or.inl ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (Or.inr (not_le.mp h2))
  rw [← integrableOn_univ, hunion]
  exact h3.union (h1.union h2)

private lemma harmonic_sum_ge (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (j : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsp : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc 1 (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have hp2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤ ∑ j ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (j : ℝ) := by
      have hle : ∑ _j ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := Nat.le_trans (Nat.le_add_left 1 (2 ^ m)) (Finset.mem_Icc.mp hj).1
        have hj2 : j ≤ 2 ^ (m + 1) := (Finset.mem_Icc.mp hj).2
        exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < j))
          (by exact_mod_cast hj2)
      have hcard : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Icc]
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
        rw [h2, Nat.add_assoc, Nat.add_sub_cancel_right]
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
      have hval : (2 ^ m : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast; rw [pow_succ]; field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
      rw [Nat.cast_pow, Nat.cast_ofNat] at hle
      linarith
    push_cast
    linarith

private lemma dyadic_aCoeff_sum_ge (J : ℕ) (hJ : 1 ≤ J) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) J, (1 : ℝ) / (j : ℝ) ≤
      ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ (J + 1) - 1), aCoeff k / (k : ℝ) := by
  induction J with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : Finset.Icc (1 : ℕ) 1 = {1} := by ext j; simp
      have h2 : Finset.Icc (2 : ℕ) 3 = {2, 3} := by ext k; simp; omega
      change (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (j : ℝ) ≤
        ∑ k ∈ Finset.Icc (2 : ℕ) 3, aCoeff k / (k : ℝ)
      rw [h1, h2]
      simp only [Finset.sum_singleton, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3),
        Nat.cast_one, div_one, aCoeff, if_pos (le_refl 2), if_pos (by norm_num : 2 ≤ 3)]
      have hl2 : Nat.log 2 2 = 1 := by decide
      have hl3 : Nat.log 2 3 = 1 := by decide
      rw [hl2, hl3]; norm_num
    · have hm1 : 1 ≤ m := by omega
      have hspJ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hspK : Finset.Icc 2 (2 ^ (m + 2) - 1) =
          Finset.Icc 2 (2 ^ (m + 1) - 1) ∪ Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 2) - 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]
        have hp1 : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hp2 : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      have hdisj : Disjoint (Finset.Icc 2 (2 ^ (m + 1) - 1))
          (Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 2) - 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hspJ, Finset.sum_insert (by simp), mul_add, hspK, Finset.sum_union hdisj]
      have hblock : (1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 2) - 1), aCoeff k / (k : ℝ) := by
        have hle : ∑ _k ∈ Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 2) - 1),
            (1 / ((m + 1 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ) ≤
            ∑ k ∈ Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 2) - 1), aCoeff k / (k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 2 ^ (m + 1) ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2 : k < 2 ^ (m + 2) := by
            have hp : 1 ≤ 2 ^ (m + 2) := Nat.one_le_pow _ 2 (by norm_num)
            have := (Finset.mem_Icc.mp hk).2; omega
          have hk_ge2 : 2 ≤ k := le_trans (by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hk1
          have hlog : Nat.log 2 k = m + 1 := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hk2)
            · exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hk1
          have ha_eq : aCoeff k = 1 / ((m + 1 : ℕ) : ℝ) := by
            simp only [aCoeff, if_pos hk_ge2, hlog]
          rw [ha_eq]
          exact div_le_div_of_nonneg_left (by positivity)
            (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk2.le)
        have hcard : (Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 2) - 1)).card = 2 ^ (m + 1) := by
          rw [Nat.card_Icc]
          have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
          have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
        have hval : ((2 ^ (m + 1) : ℕ) : ℝ) * ((1 / ((m + 1 : ℕ) : ℝ)) / ((2 ^ (m + 2) : ℕ) : ℝ)) =
            (1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; rw [pow_succ 2 (m + 1)]
          field_simp [pow_ne_zero (m + 1) (by norm_num : (2 : ℝ) ≠ 0),
            (Nat.cast_add_one_ne_zero m : ((m : ℝ) + 1) ≠ 0)]
        linarith
      linarith [ih hm1]

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 := by
  have hle : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc 2 N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hkm1]
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkm1p : (0 : ℝ) < (k : ℝ) - 1 := by
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    rw [div_sub_div _ _ hkm1p.ne' hkp.ne', one_mul, mul_one,
      show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring]
    refine one_div_le_one_div_of_le (mul_pos hkm1p hkp) ?_
    nlinarith
  have htel : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1
        have h1 : Finset.Icc (2 : ℕ) 2 = {2} := by ext k; simp
        rw [h1, Finset.sum_singleton]; norm_num
      · have hm2 : 2 ≤ m := by omega
        have hsp : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih hm2]
        simp only [Nat.add_sub_cancel]
        ring
  by_cases hN2 : 2 ≤ N
  · calc _ ≤ _ := hle
      _ = 1 - 1 / (N : ℝ) := htel N hN2
      _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · have he : Finset.Icc 2 N = ∅ := by ext k; simp; omega
    simp [he]

/-- Main disproof of `OMA.S_mo_249948.main`. -/
private lemma not_main : ¬ (type_of% @OMA.S_mo_249948.main) := by
  intro hmain
  let K : Set E1 := e1 ⁻¹' Set.Icc (-1 / 4) (1 / 4)
  have hK_compact : IsCompact K := e1.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  obtain ⟨C, hC⟩ := hmain 1 (le_refl 1) fE fE_contDiff fE_iteratedFDeriv_tendsto_zero K hK_compact 0
  obtain ⟨M_eta, hM_eta⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 / 4 : ℝ) (1 / 4)) eta_contDiff.continuous.continuousOn
  let M_eta' : ℝ := max M_eta 1
  have hM_eta'_pos : 0 < M_eta' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_bd : ∀ ξ : ℝ, |eta ξ| ≤ M_eta' := fun ξ => by
    by_cases hmem : ξ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · have hb := hM_eta ξ hmem
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    · have hge : 1 / 4 ≤ |ξ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [eta_eq_zero hge, abs_zero]; exact hM_eta'_pos.le
  obtain ⟨C_eta, hC_eta_pos, hC_eta⟩ := exists_hatEta_decay
  let c0 : ℝ := ∫ u : ℝ, chi u * hatChiRe u ^ 2
  have hc0_pos : 0 < c0 := c0_pos
  let Bsin : ℝ := 2 + 2 * Real.pi
  have hBsin_pos : 0 < Bsin := by dsimp [Bsin]; positivity
  have hbound_N : ∀ N : ℕ,
      (1 / 2 : ℝ) * (c0 * (∑ k ∈ Finset.Icc 2 N, aCoeff k / (k : ℝ)) - C_eta) ≤
        max C 0 * (Bsin * M_eta') := by
    intro N
    have hsupp : tsupport (phiSchwartz N : E1 → ℂ) ⊆ K := by
      refine closure_minimal ?_ hK_compact.isClosed
      intro ξ hξ
      rw [Function.mem_support] at hξ
      exact phi1_tsupport_subset N (subset_closure (Function.mem_support.mpr hξ))
    have hspec := hC 0 (phiSchwartz N) hsupp
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, neg_zero, Real.rpow_zero, mul_one] at hspec
    have hsup_le : (⨆ ξ : E1, ‖phiSchwartz N ξ‖) ≤ Bsin * M_eta' := by
      refine ciSup_le fun ξ => ?_
      change ‖phi1 N (e1 ξ)‖ ≤ Bsin * M_eta'
      dsimp [phi1]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |eta (e1 ξ)| * |∑ k ∈ Finset.Icc 2 N, Real.sin (2 * Real.pi * (k : ℝ) * e1 ξ) / (k : ℝ)|
          ≤ M_eta' * Bsin := mul_le_mul (hη_bd _) (sin_harmonic_bound_all _ N) (abs_nonneg _) hM_eta'_pos.le
        _ = Bsin * M_eta' := mul_comm _ _
    have hrhs_le : C * (⨆ ξ : E1, ‖phiSchwartz N ξ‖) ≤ max C 0 * (Bsin * M_eta') := by
      have hsup_nn : 0 ≤ ⨆ ξ : E1, ‖phiSchwartz N ξ‖ :=
        le_ciSup_of_le (⟨Bsin * M_eta', fun r ⟨ξ, hξ⟩ => by
          rw [← hξ]; change ‖phi1 N (e1 ξ)‖ ≤ Bsin * M_eta'; dsimp [phi1]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          linarith [mul_le_mul (hη_bd (e1 ξ)) (sin_harmonic_bound_all (e1 ξ) N)
            (abs_nonneg _) hM_eta'_pos.le]⟩) 0 (norm_nonneg _)
      exact mul_le_mul (le_max_left C 0) hsup_le hsup_nn (le_max_right C 0)
    have hlhs_eq :
        ∫ x : E1, fE x * FourierTransform.fourier (fun ξ : E1 => phiSchwartz N ξ) x =
        (1 / (2 * Complex.I)) *
          ((∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) *
            ((∫ x : ℝ, f1 x * hatChiRe (x - (k : ℝ)) ^ 2) -
             (∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2)) : ℝ) : ℂ) := by
      have hf_eq : (fun x : E1 => fE x * FourierTransform.fourier (fun ξ : E1 => phiSchwartz N ξ) x) =
          fun x : E1 => (f1 (e1 x) : ℂ) * FourierTransform.fourier (phi1 N) (e1 x) := by
        funext x
        change (f1 (e1 x) : ℂ) * FourierTransform.fourier (fun ξ : E1 => phi1 N (e1 ξ)) x = _
        rw [fourier_comp_e1]
      rw [hf_eq, integral_comp_e1 (fun t : ℝ => (f1 t : ℂ) * FourierTransform.fourier (phi1 N) t)]
      simp_rw [fourier_phi1 N]
      have hint_term : ∀ w : ℝ, Integrable (fun x : ℝ => (f1 x : ℂ) * ((hatChiRe (x + w) ^ 2 : ℝ) : ℂ)) := by
        intro w
        have hshift : Integrable (fun x : ℝ => hatChiRe (x + w) ^ 2) :=
          hatChiRe_sq_integrable.comp_add_right w
        refine hshift.mono'
          ((Complex.continuous_ofReal.comp f1_contDiff.continuous).mul
            (Complex.continuous_ofReal.comp ((hatChiRe_continuous.comp (continuous_id.add continuous_const)).pow 2))).aestronglyMeasurable ?_
        filter_upwards with x
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (f1_nonneg x), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (f1_le_one x)
      have hpull : ∀ x : ℝ, (f1 x : ℂ) * ((1 / (2 * Complex.I)) *
            ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℂ)) *
              (((hatChiRe (x - (k : ℝ)) ^ 2 : ℝ) : ℂ) - ((hatChiRe (x + (k : ℝ)) ^ 2 : ℝ) : ℂ))) =
          (1 / (2 * Complex.I)) *
            ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℂ)) *
              ((f1 x : ℂ) * ((hatChiRe (x - (k : ℝ)) ^ 2 : ℝ) : ℂ) -
               (f1 x : ℂ) * ((hatChiRe (x + (k : ℝ)) ^ 2 : ℝ) : ℂ)) := by
        intro x
        rw [← mul_assoc, mul_comm (f1 x : ℂ) (1 / (2 * Complex.I)), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hpull]
      rw [integral_const_mul, integral_finsetSum]
      · congr 1
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
        have hsub1 : (fun x : ℝ => (f1 x : ℂ) * ((hatChiRe (x - (k : ℝ)) ^ 2 : ℝ) : ℂ)) =
            fun x => (f1 x : ℂ) * ((hatChiRe (x + (-(k : ℝ))) ^ 2 : ℝ) : ℂ) := by
          funext x; rw [sub_eq_add_neg]
        rw [integral_sub (hsub1 ▸ hint_term (-(k : ℝ))) (hint_term (k : ℝ))]
        have hr1 : ∫ x : ℝ, (f1 x : ℂ) * ((hatChiRe (x - (k : ℝ)) ^ 2 : ℝ) : ℂ) =
            ((∫ x : ℝ, f1 x * hatChiRe (x - (k : ℝ)) ^ 2 : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]; congr 1; funext x; push_cast; rfl
        have hr2 : ∫ x : ℝ, (f1 x : ℂ) * ((hatChiRe (x + (k : ℝ)) ^ 2 : ℝ) : ℂ) =
            ((∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2 : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]; congr 1; funext x; push_cast; rfl
        rw [hr1, hr2]; push_cast; ring
      · intro k _
        have hsub1 : (fun x : ℝ => (f1 x : ℂ) * ((hatChiRe (x - (k : ℝ)) ^ 2 : ℝ) : ℂ)) =
            fun x => (f1 x : ℂ) * ((hatChiRe (x + (-(k : ℝ))) ^ 2 : ℝ) : ℂ) := by
          funext x; rw [sub_eq_add_neg]
        exact ((hsub1 ▸ hint_term (-(k : ℝ))).sub (hint_term (k : ℝ))).const_mul _
    have hpos_int : ∀ k ∈ Finset.Icc 2 N,
        aCoeff k * c0 ≤ ∫ x : ℝ, f1 x * hatChiRe (x - (k : ℝ)) ^ 2 := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hint_r : Integrable (fun x : ℝ => f1 x * hatChiRe (x - (k : ℝ)) ^ 2) := by
        have hshift : Integrable (fun x : ℝ => hatChiRe (x + (-(k : ℝ))) ^ 2) :=
          hatChiRe_sq_integrable.comp_add_right (-(k : ℝ))
        refine hshift.mono'
          (f1_contDiff.continuous.mul ((hatChiRe_continuous.comp (continuous_id.sub continuous_const)).pow 2)).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f1_nonneg x) (sq_nonneg _)), sub_eq_add_neg]
        exact mul_le_of_le_one_left (sq_nonneg _) (f1_le_one x)
      have hle := setIntegral_le_integral (s := Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4))
        hint_r (Eventually.of_forall fun x => mul_nonneg (f1_nonneg x) (sq_nonneg _))
      have hcongr : ∫ x in Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4),
            f1 x * hatChiRe (x - (k : ℝ)) ^ 2 =
          aCoeff k * ∫ u in Set.Ioo (-1 / 4 : ℝ) (1 / 4), chi u * hatChiRe u ^ 2 := by
        have h1 : Set.EqOn (fun x : ℝ => f1 x * hatChiRe (x - (k : ℝ)) ^ 2)
            (fun x => aCoeff k * (chi (x - (k : ℝ)) * hatChiRe (x - (k : ℝ)) ^ 2))
            (Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4)) := by
          intro x hx
          have hf := f1_eq_on_nhds_int (k : ℤ) (x := x)
            (abs_lt.mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩)
          have hkz : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
          rw [if_pos hkz, Int.toNat_natCast, Int.cast_natCast] at hf
          dsimp only
          rw [hf]; ring
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul]
        congr 1
        have hshift := integral_sub_right_eq_self (μ := volume)
          (fun x : ℝ => Set.indicator (Set.Ioo (-1 / 4 : ℝ) (1 / 4))
            (fun u => chi u * hatChiRe u ^ 2) x) (k : ℝ)
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        rw [← hshift]
        congr 1; funext x
        by_cases hx : x ∈ Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4)
        · have hx' : x - (k : ℝ) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) :=
            ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : x - (k : ℝ) ∉ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := fun h =>
            hx ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      have hc0_eq : ∫ u in Set.Ioo (-1 / 4 : ℝ) (1 / 4), chi u * hatChiRe u ^ 2 = c0 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
          by_contra hne
          have hchi : chi u ≠ 0 := left_ne_zero_of_mul hne
          have hlt : |u| < 1 / 8 := by by_contra h; exact hchi (chi_eq_zero (not_lt.mp h))
          rcases abs_lt.mp hlt with ⟨h1, h2⟩
          exact hu ⟨by linarith, by linarith⟩
      rw [hcongr, hc0_eq] at hle
      exact hle
    have hneg_int : ∀ k ∈ Finset.Icc 2 N,
        ∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2 ≤ C_eta / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have heq_Ioi : ∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2 =
          ∫ x in Set.Ioi (1 : ℝ), f1 x * hatChiRe (x + (k : ℝ)) ^ 2 :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          have hle1 : x ≤ 1 := by simpa [Set.mem_Ioi] using hx
          rw [f1_eq_zero_of_le_one hle1, zero_mul]).symm
      rw [heq_Ioi]
      have hdom_d : ∀ x ∈ Set.Ioi (1 : ℝ),
          HasDerivAt (fun u : ℝ => -(C_eta / (u + (k : ℝ)))) (C_eta / (x + (k : ℝ)) ^ 2) x := by
        intro x hx
        have hx1 : 1 < x := Set.mem_Ioi.mp hx
        have hxk : x + (k : ℝ) ≠ 0 := by linarith
        have ha := ((hasDerivAt_id' x).add_const (k : ℝ)).inv hxk
        have hb := (ha.const_mul C_eta).fun_neg
        have hfeq : (fun i : ℝ => -(C_eta * (fun u : ℝ => u + (k : ℝ))⁻¹ i)) =
            fun u => -(C_eta / (u + (k : ℝ))) := funext fun u => by simp [div_eq_mul_inv]
        have hdeq : -(C_eta * (-(1 : ℝ) / (x + (k : ℝ)) ^ 2)) = C_eta / (x + (k : ℝ)) ^ 2 := by ring
        rw [hfeq, hdeq] at hb
        exact hb
      have hdom_tend : Tendsto (fun x : ℝ => -(C_eta / (x + (k : ℝ)))) atTop (𝓝 0) := by
        have ht : Tendsto (fun x : ℝ => x + (k : ℝ)) atTop atTop :=
          tendsto_id.atTop_add tendsto_const_nhds
        have ht2 := ((tendsto_inv_atTop_zero.comp ht).const_mul C_eta).neg
        simpa [div_eq_mul_inv, Function.comp_def] using ht2
      have hdom_cwa : ContinuousWithinAt (fun x : ℝ => -(C_eta / (x + (k : ℝ)))) (Set.Ici 1) 1 :=
        ContinuousAt.continuousWithinAt ((continuousAt_const.div
          (continuousAt_id.add continuousAt_const) (show (1 : ℝ) + (k : ℝ) ≠ 0 by linarith)).neg)
      have hdom_int : IntegrableOn (fun x : ℝ => C_eta / (x + (k : ℝ)) ^ 2) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_deriv_of_nonneg hdom_cwa hdom_d (fun x _ => by positivity) hdom_tend
      have hdom_val : ∫ x in Set.Ioi (1 : ℝ), C_eta / (x + (k : ℝ)) ^ 2 = C_eta / (1 + (k : ℝ)) := by
        have h := integral_Ioi_of_hasDerivAt_of_nonneg hdom_cwa hdom_d (fun x _ => by positivity) hdom_tend
        linarith
      have hint_f : IntegrableOn (fun x : ℝ => f1 x * hatChiRe (x + (k : ℝ)) ^ 2) (Set.Ioi (1 : ℝ)) := by
        refine hdom_int.mono'
          (f1_contDiff.continuous.mul ((hatChiRe_continuous.comp (continuous_id.add continuous_const)).pow 2)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f1_nonneg x) (sq_nonneg _))]
        have hxk : x + (k : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
        exact (mul_le_of_le_one_left (sq_nonneg _) (f1_le_one x)).trans (hC_eta _ hxk)
      have hle_int : ∫ x in Set.Ioi (1 : ℝ), f1 x * hatChiRe (x + (k : ℝ)) ^ 2 ≤
          ∫ x in Set.Ioi (1 : ℝ), C_eta / (x + (k : ℝ)) ^ 2 := by
        refine setIntegral_mono_on hint_f hdom_int measurableSet_Ioi fun x hx => ?_
        have hxk : x + (k : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
        exact (mul_le_of_le_one_left (sq_nonneg _) (f1_le_one x)).trans (hC_eta _ hxk)
      rw [hdom_val] at hle_int
      exact hle_int.trans (div_le_div_of_nonneg_left hC_eta_pos.le hkp (by linarith))
    have hsum_lo : c0 * (∑ k ∈ Finset.Icc 2 N, aCoeff k / (k : ℝ)) - C_eta ≤
        ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) *
          ((∫ x : ℝ, f1 x * hatChiRe (x - (k : ℝ)) ^ 2) -
           (∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2)) := by
      have hterm : ∀ k ∈ Finset.Icc 2 N,
          c0 * (aCoeff k / (k : ℝ)) - C_eta * (1 / (k : ℝ) ^ 2) ≤
          (1 / (k : ℝ)) *
            ((∫ x : ℝ, f1 x * hatChiRe (x - (k : ℝ)) ^ 2) -
             (∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2)) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have h1 := hpos_int k hk
        have h2 := hneg_int k hk
        have hdiff : aCoeff k * c0 - C_eta / (k : ℝ) ≤
            (∫ x : ℝ, f1 x * hatChiRe (x - (k : ℝ)) ^ 2) -
            (∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1 / (k : ℝ))
        calc c0 * (aCoeff k / (k : ℝ)) - C_eta * (1 / (k : ℝ) ^ 2)
            = (1 / (k : ℝ)) * (aCoeff k * c0 - C_eta / (k : ℝ)) := by ring
          _ ≤ _ := hmul
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hsq_le : C_eta * ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ C_eta := by
        calc C_eta * ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2
            ≤ C_eta * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) hC_eta_pos.le
          _ = C_eta := mul_one _
      linarith
    have hnorm_lhs :
        ‖∫ x : E1, fE x * FourierTransform.fourier (fun ξ : E1 => phiSchwartz N ξ) x‖ =
        (1 / 2 : ℝ) * |∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) *
          ((∫ x : ℝ, f1 x * hatChiRe (x - (k : ℝ)) ^ 2) -
           (∫ x : ℝ, f1 x * hatChiRe (x + (k : ℝ)) ^ 2))| := by
      rw [hlhs_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hfinal := le_trans (le_trans (mul_le_mul_of_nonneg_left (hsum_lo.trans (le_abs_self _)) (by norm_num))
      (hnorm_lhs.symm.le)) (hspec.trans hrhs_le)
    exact hfinal
  -- Choose `m` large enough so `(1/2) * (c0 * (1/2) * (1 + m/2) - C_eta) > max C 0 * (Bsin * M_eta')`
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (max C 0 * (Bsin * M_eta')) + C_eta) * 4 / c0)
  let J : ℕ := 2 ^ m
  have hJ1 : 1 ≤ J := Nat.one_le_pow m 2 (by norm_num)
  let N : ℕ := 2 ^ (J + 1) - 1
  have hbN := hbound_N N
  have hdyad := dyadic_aCoeff_sum_ge J hJ1
  have hharm := harmonic_sum_ge m
  have hsum_big : (1 / 2 : ℝ) * (1 + (m : ℝ) / 2) ≤ ∑ k ∈ Finset.Icc 2 N, aCoeff k / (k : ℝ) :=
    (mul_le_mul_of_nonneg_left hharm (by norm_num)).trans hdyad
  have hbig : max C 0 * (Bsin * M_eta') <
      (1 / 2 : ℝ) * (c0 * ((1 / 2 : ℝ) * (1 + (m : ℝ) / 2)) - C_eta) := by
    have hm' := (div_lt_iff₀ hc0_pos).mp hm
    linarith
  have hle_big : (1 / 2 : ℝ) * (c0 * ((1 / 2 : ℝ) * (1 + (m : ℝ) / 2)) - C_eta) ≤
      max C 0 * (Bsin * M_eta') := by
    have h1 := mul_le_mul_of_nonneg_left hsum_big hc0_pos.le
    linarith
  linarith

end OMA.P_mo_249948

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249948.main) :=
  OMA.P_mo_249948.not_main
