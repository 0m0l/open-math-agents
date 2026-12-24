import OMAStatements.S_mo_483867
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open OMA.S_mo_483867

namespace OMA.P_mo_483867

open MeasureTheory Complex
open scoped BigOperators ENNReal NNReal SchwartzMap RealInnerProductSpace InnerProductSpace FourierTransform Topology

noncomputable section

private lemma integrable_rexp_neg_mul_sq_norm {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point d => Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Point d)
    (b := (b : ℂ)) (by simpa) 0 0).norm
  convert h using 1
  ext x
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

/-! ### 1. Gaussian Schwartz function via `IsPolyGauss` -/

private lemma norm_pow_mul_exp_neg_pi_sq_bounded (c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-c * t ^ 2) ≤ C := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-c * t ^ 2) ≤
      (t ^ (2 * k) + 1) * Real.exp (-c * t ^ 2) := by
    intro t ht
    gcongr
    by_cases h : t ≤ 1
    · exact le_trans (pow_le_one₀ ht h) (le_add_of_nonneg_left (pow_nonneg ht _))
    · push Not at h
      calc t ^ k ≤ t ^ (2 * k) := pow_le_pow_right₀ h.le (by omega)
        _ ≤ t ^ (2 * k) + 1 := by linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → t ^ (2 * k) * Real.exp (-c * t ^ 2) ≤
      (k.factorial : ℝ) / c ^ k := by
    intro t ht
    have hpow : (c * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * t ^ 2) :=
      Real.pow_div_factorial_le_exp (c * t ^ 2) (by positivity) k
    have hexp : Real.exp (-c * t ^ 2) = (Real.exp (c * t ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hexp, mul_inv_le_iff₀ (Real.exp_pos _)]
    have hmul : c ^ k * t ^ (2 * k) = (c * t ^ 2) ^ k := by
      rw [mul_pow, ← pow_mul]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc k)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).mp hpow
    linarith
  refine ⟨(k.factorial : ℝ) / c ^ k + 1, fun t ht => ?_⟩
  calc t ^ k * Real.exp (-c * t ^ 2)
      ≤ (t ^ (2 * k) + 1) * Real.exp (-c * t ^ 2) := h1 t ht
    _ = t ^ (2 * k) * Real.exp (-c * t ^ 2) + 1 * Real.exp (-c * t ^ 2) := add_mul _ _ _
    _ ≤ (k.factorial : ℝ) / c ^ k + 1 := by
        gcongr
        · exact h2 t ht
        · rw [one_mul, Real.exp_le_one_iff]; nlinarith [sq_nonneg t]

private lemma norm_sq_point {d : ℕ} (x : Point d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma hasFDerivAt_gauss_real {d : ℕ} (x : Point d) :
    HasFDerivAt (fun y : Point d => Real.exp (-Real.pi * ‖y‖ ^ 2))
      ((-2 * Real.pi * Real.exp (-Real.pi * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : Point d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x))
    have h0' : HasFDerivAt (fun y : Point d => ‖y‖ ^ 2)
        (fderivInnerCLM ℝ (x, x) ∘SL (ContinuousLinearMap.id ℝ (Point d)).prod (ContinuousLinearMap.id ℝ (Point d))) x := by
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (real_inner_self_eq_norm_sq y).symm)
    refine h0'.congr_fderiv ?_
    ext v
    simp [real_inner_comm]
    ring
  have h2 : HasFDerivAt (fun y : Point d => -Real.pi * ‖y‖ ^ 2)
      ((-2 * Real.pi) • innerSL ℝ x) x :=
    (h1.const_mul (-Real.pi)).congr_fderiv (by ext v; simp; ring)
  exact h2.exp.congr_fderiv (by ext v; simp; ring)

private lemma hasFDerivAt_gauss_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : Point d) :
    HasFDerivAt (fun y : Point d => Real.exp (-Real.pi * ‖y‖ ^ 2) • c)
      (∑ i : Fin d, x i • (Real.exp (-Real.pi * ‖x‖ ^ 2) •
        ((-2 * Real.pi) • (EuclideanSpace.proj i : Point d →L[ℝ] ℝ).smulRight c))) x := by
  refine ((hasFDerivAt_gauss_real x).smul_const c).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Finset.sum_smul, smul_assoc]
  have hinner : ⟪x, v⟫ = ∑ i : Fin d, x i * v i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner, smul_smul, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul]
  rw [show (EuclideanSpace.proj i : Point d →L[ℝ] ℝ) v = v i from rfl]
  congr 1; ring

private inductive IsPolyGauss {d : ℕ} :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], (Point d → F) → Prop
  | zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
      IsPolyGauss (0 : Point d → F)
  | gauss {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
      IsPolyGauss (fun x : Point d => Real.exp (-Real.pi * ‖x‖ ^ 2) • c)
  | add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Point d → F} :
      IsPolyGauss f → IsPolyGauss g → IsPolyGauss (f + g)
  | coord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d) {f : Point d → F} :
      IsPolyGauss f → IsPolyGauss (fun x : Point d => x i • f x)
  | clm {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (L : G →L[ℝ] F) {f : Point d → G} :
      IsPolyGauss f → IsPolyGauss (fun x : Point d => L (f x))

private lemma IsPolyGauss.sum {d : ℕ} {ι : Type*} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → Point d → F} (h : ∀ i ∈ s, IsPolyGauss (f i)) :
    IsPolyGauss (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x : Point d => ∑ i ∈ (∅ : Finset ι), f i x) = 0 from by ext x; simp]
    exact IsPolyGauss.zero
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hadd := IsPolyGauss.add h1 h2
    rwa [show (fun x : Point d => ∑ i ∈ insert a s, f i x) =
        f a + fun x => ∑ i ∈ s, f i x from by ext x; simp [Finset.sum_insert ha]]

private lemma IsPolyGauss.contDiff {d : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d → F} (hf : IsPolyGauss f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
  induction hf with
  | zero => exact contDiff_const
  | gauss c =>
    refine (ContDiff.exp ?_).smul contDiff_const
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | coord i _ ih => exact (EuclideanSpace.proj i : Point d →L[ℝ] ℝ).contDiff.smul ih
  | clm L _ ih => exact L.contDiff.comp ih

private lemma IsPolyGauss.decay_zero {d : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d → F} (hf : IsPolyGauss f) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ x : Point d, ‖x‖ ^ k * ‖f x‖ ≤ C := by
  induction hf with
  | zero => exact fun k => ⟨0, fun x => by simp⟩
  | gauss c =>
    intro k
    obtain ⟨C, hC⟩ := norm_pow_mul_exp_neg_pi_sq_bounded Real.pi Real.pi_pos k
    refine ⟨C * ‖c‖, fun x => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC ‖x‖ (norm_nonneg x)) (norm_nonneg c)
  | @add G _ _ f g _ _ ih1 ih2 =>
    intro k
    obtain ⟨C1, hC1⟩ := ih1 k
    obtain ⟨C2, hC2⟩ := ih2 k
    refine ⟨C1 + C2, fun x => ?_⟩
    calc ‖x‖ ^ k * ‖f x + g x‖ ≤ ‖x‖ ^ k * (‖f x‖ + ‖g x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖x‖ ^ k * ‖f x‖ + ‖x‖ ^ k * ‖g x‖ := mul_add _ _ _
      _ ≤ C1 + C2 := add_le_add (hC1 x) (hC2 x)
  | @coord G _ _ i f _ ih =>
    intro k
    obtain ⟨C, hC⟩ := ih (k + 1)
    refine ⟨C, fun x => ?_⟩
    calc ‖x‖ ^ k * ‖x i • f x‖
        = ‖x‖ ^ k * (‖x i‖ * ‖f x‖) := by rw [norm_smul]
      _ ≤ ‖x‖ ^ k * (‖x‖ * ‖f x‖) := by
          gcongr
          exact PiLp.norm_apply_le x i
      _ = ‖x‖ ^ (k + 1) * ‖f x‖ := by rw [pow_succ]; ring
      _ ≤ C := hC x
  | @clm G H _ _ _ _ L f _ ih =>
    intro k
    obtain ⟨C, hC⟩ := ih k
    refine ⟨‖L‖ * C, fun x => ?_⟩
    calc ‖x‖ ^ k * ‖L (f x)‖ ≤ ‖x‖ ^ k * (‖L‖ * ‖f x‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)
      _ = ‖L‖ * (‖x‖ ^ k * ‖f x‖) := by ring
      _ ≤ ‖L‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L)

private lemma IsPolyGauss.fderiv {d : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d → F} (hf : IsPolyGauss f) :
    IsPolyGauss (fun x : Point d => _root_.fderiv ℝ f x) := by
  induction hf with
  | @zero G _ _ =>
    have : (fun x : Point d => _root_.fderiv ℝ (0 : Point d → G) x) = 0 := by
      ext x v; simp
    rw [this]; exact IsPolyGauss.zero
  | gauss c =>
    have hfun : (fun x : Point d =>
        _root_.fderiv ℝ (fun y : Point d => Real.exp (-Real.pi * ‖y‖ ^ 2) • c) x) =
        fun x => ∑ i : Fin d, x i • (Real.exp (-Real.pi * ‖x‖ ^ 2) •
          ((-2 * Real.pi) • (EuclideanSpace.proj i : Point d →L[ℝ] ℝ).smulRight c)) := by
      ext x v
      rw [(hasFDerivAt_gauss_smul c x).fderiv]
    rw [hfun]
    exact IsPolyGauss.sum Finset.univ fun i _ => IsPolyGauss.coord i (IsPolyGauss.gauss _)
  | @add G _ _ f1 f2 hf1 hf2 ih1 ih2 =>
    have hfun : (fun x : Point d => _root_.fderiv ℝ (f1 + f2) x) =
        (fun x => _root_.fderiv ℝ f1 x) + (fun x => _root_.fderiv ℝ f2 x) := by
      ext x v
      have d1 : DifferentiableAt ℝ f1 x := hf1.contDiff.differentiable (by simp) x
      have d2 : DifferentiableAt ℝ f2 x := hf2.contDiff.differentiable (by simp) x
      rw [fderiv_add d1 d2]
      rfl
    rw [hfun]; exact IsPolyGauss.add ih1 ih2
  | @coord G _ _ i f1 hf ih =>
    let smulL : G →L[ℝ] (Point d →L[ℝ] G) :=
      ContinuousLinearMap.smulRightL ℝ (Point d) G (EuclideanSpace.proj i : Point d →L[ℝ] ℝ)
    have hfun : (fun x : Point d => _root_.fderiv ℝ (fun y : Point d => y i • f1 y) x) =
        (fun x => smulL (f1 x)) + (fun x => x i • _root_.fderiv ℝ f1 x) := by
      ext x v
      have hd1 : HasFDerivAt (fun y : Point d => y i)
          (EuclideanSpace.proj i : Point d →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : Point d →L[ℝ] ℝ).hasFDerivAt
      have hd2 : DifferentiableAt ℝ f1 x :=
        hf.contDiff.differentiable (by simp) x
      have hdsmul := hd1.smul hd2.hasFDerivAt
      have heq_f : (fun y : Point d => y i • f1 y) = (fun y : Point d => y i) • f1 := rfl
      rw [heq_f, hdsmul.fderiv]
      simp [smulL, add_comm]
    rw [hfun]
    exact IsPolyGauss.add (IsPolyGauss.clm smulL hf) (IsPolyGauss.coord i ih)
  | @clm G H _ _ _ _ L f1 hf ih =>
    let postL : (Point d →L[ℝ] G) →L[ℝ] (Point d →L[ℝ] H) :=
      ContinuousLinearMap.compL ℝ (Point d) G H L
    have hfun : (fun x : Point d => _root_.fderiv ℝ (fun y : Point d => L (f1 y)) x) =
        fun x => postL (_root_.fderiv ℝ f1 x) := by
      ext x v
      have hd : DifferentiableAt ℝ f1 x :=
        hf.contDiff.differentiable (by simp) x
      have hcomp : (fun y : Point d => L (f1 y)) = ⇑L ∘ f1 := rfl
      rw [hcomp, (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
      rfl
    rw [hfun]
    exact IsPolyGauss.clm postL ih

private lemma IsPolyGauss.iteratedFDeriv {d : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d → F} (hf : IsPolyGauss f) (n : ℕ) :
    IsPolyGauss (fun x : Point d => _root_.iteratedFDeriv ℝ n f x) := by
  induction n with
  | zero =>
    let e : F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Point d) F :=
      (continuousMultilinearCurryFin0 ℝ (Point d) F).symm.toLinearIsometry.toContinuousLinearMap
    have hfun : (fun x : Point d => _root_.iteratedFDeriv ℝ 0 f x) = fun x => e (f x) := by
      ext x m; simp [e]
    rw [hfun]; exact IsPolyGauss.clm e hf
  | succ n ih =>
    let e : (Point d →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d) F) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Point d) F :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => Point d) F).symm.toLinearIsometry.toContinuousLinearMap
    have hfun : (fun x : Point d => _root_.iteratedFDeriv ℝ (n + 1) f x) =
        fun x => e (_root_.fderiv ℝ (fun y => _root_.iteratedFDeriv ℝ n f y) x) := by
      ext x m
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl
    rw [hfun]
    exact IsPolyGauss.clm e ih.fderiv

private def gauss0 (d : ℕ) : 𝓢(Point d, ℂ) where
  toFun x := (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ)
  smooth' := by
    have hpg : IsPolyGauss (fun x : Point d => Real.exp (-Real.pi * ‖x‖ ^ 2) • (1 : ℂ)) :=
      IsPolyGauss.gauss (1 : ℂ)
    simpa [Complex.real_smul] using hpg.contDiff
  decay' k n := by
    have hpg : IsPolyGauss (fun x : Point d => (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ)) := by
      simpa [Complex.real_smul] using (IsPolyGauss.gauss (1 : ℂ) :
        IsPolyGauss (fun x : Point d => Real.exp (-Real.pi * ‖x‖ ^ 2) • (1 : ℂ)))
    exact (hpg.iteratedFDeriv n).decay_zero k

@[simp]
private lemma gauss0_apply {d : ℕ} (x : Point d) :
    gauss0 d x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) := rfl

/-! ### 2. Ladder operators on `𝓢(Point d, ℂ)` -/

private def coordFun {d : ℕ} (j : Fin d) : Point d → ℂ :=
  fun x => (x j : ℂ)

private lemma coordFun_hasTemperateGrowth {d : ℕ} (j : Fin d) :
    (coordFun j).HasTemperateGrowth := by
  exact (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Point d →L[ℝ] ℝ)).hasTemperateGrowth

private def coordOp {d : ℕ} (j : Fin d) : 𝓢(Point d, ℂ) →L[ℂ] 𝓢(Point d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (coordFun j)

@[simp]
private lemma coordOp_apply {d : ℕ} (j : Fin d) (φ : 𝓢(Point d, ℂ)) (x : Point d) :
    coordOp j φ x = (x j : ℂ) * φ x := by
  change SchwartzMap.smulLeftCLM ℂ (coordFun j) φ x = _
  rw [SchwartzMap.smulLeftCLM_apply (coordFun_hasTemperateGrowth j)]
  rfl

private def basisVec {d : ℕ} (j : Fin d) : Point d :=
  EuclideanSpace.basisFun (Fin d) ℝ j

private lemma basisVec_apply {d : ℕ} (j i : Fin d) :
    basisVec j i = if i = j then 1 else 0 := by
  simp [basisVec, EuclideanSpace.basisFun_apply]

private def derivOp {d : ℕ} (j : Fin d) : 𝓢(Point d, ℂ) →L[ℂ] 𝓢(Point d, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(Point d, ℂ) (basisVec j)

private lemma derivOp_apply {d : ℕ} (j : Fin d) (φ : 𝓢(Point d, ℂ)) (x : Point d) :
    derivOp j φ x = fderiv ℝ (⇑φ) x (basisVec j) := by
  change LineDeriv.lineDerivOp (basisVec j) φ x = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma derivOp_coordOp {d : ℕ} (j k : Fin d) (φ : 𝓢(Point d, ℂ)) :
    derivOp j (coordOp k φ) =
      (if j = k then φ else 0) + coordOp k (derivOp j φ) := by
  ext x
  rw [derivOp_apply, add_apply, coordOp_apply, derivOp_apply]
  have hd1 : HasFDerivAt (fun y : Point d => (y k : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj k : Point d →L[ℝ] ℝ)) x :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj k : Point d →L[ℝ] ℝ)).hasFDerivAt
  have hd2 : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) x) x := φ.hasFDerivAt x
  have hmul := hd1.mul hd2
  have heq : ⇑(coordOp k φ) = (fun y => (y k : ℂ)) * ⇑φ := funext (coordOp_apply k φ)
  rw [heq, hmul.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  change _ + φ x * ((basisVec j k : ℝ) : ℂ) = _
  rw [basisVec_apply]
  by_cases h : j = k
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

private lemma derivOp_comm {d : ℕ} (j k : Fin d) (φ : 𝓢(Point d, ℂ)) :
    derivOp j (derivOp k φ) = derivOp k (derivOp j φ) := by
  ext x
  rw [derivOp_apply, derivOp_apply]
  have h1 : fderiv ℝ (⇑(derivOp k φ)) x (basisVec j) =
      fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (basisVec k)) x (basisVec j) := by
    congr 2
  have h2 : fderiv ℝ (⇑(derivOp j φ)) x (basisVec k) =
      fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (basisVec j)) x (basisVec k) := by
    congr 2
  rw [h1, h2]
  have hd : DifferentiableAt ℝ (fderiv ℝ (⇑φ)) x :=
    ((φ.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have hev : ∀ v : Point d,
      fderiv ℝ (fun y => fderiv ℝ (⇑φ) y v) x =
        (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ (⇑φ)) x) := fun v =>
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hev (basisVec k), hev (basisVec j)]
  exact second_derivative_symmetric (fun y => (φ.smooth 1).differentiable (by simp) y |>.hasFDerivAt)
    hd.hasFDerivAt (basisVec j) (basisVec k)

private def raiseCoeff : ℂ := ((Real.sqrt Real.pi : ℝ) : ℂ)
private def derivCoeff : ℂ := ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ)

private lemma raiseCoeff_mul_derivCoeff : raiseCoeff * derivCoeff = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [raiseCoeff, derivCoeff]
  rw [← Complex.ofReal_mul, show Real.sqrt Real.pi * (1 / (2 * Real.sqrt Real.pi)) = (1 / 2 : ℝ) by
    field_simp [hs]]
  push_cast; rfl

private lemma sq_raiseCoeff : raiseCoeff ^ 2 = (Real.pi : ℂ) := by
  simp only [raiseCoeff]
  rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]

private lemma sq_derivCoeff : derivCoeff ^ 2 = (1 / (4 * Real.pi) : ℂ) := by
  simp only [derivCoeff]
  have hs : (Real.sqrt Real.pi : ℝ) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [← Complex.ofReal_pow, show (1 / (2 * Real.sqrt Real.pi)) ^ 2 = (1 / (4 * Real.pi) : ℝ) by
    field_simp [hp]; nlinarith [hs]]
  push_cast; rfl

private def raiseOp {d : ℕ} (j : Fin d) : 𝓢(Point d, ℂ) →L[ℂ] 𝓢(Point d, ℂ) :=
  raiseCoeff • coordOp j - derivCoeff • derivOp j

private def lowerOp {d : ℕ} (j : Fin d) : 𝓢(Point d, ℂ) →L[ℂ] 𝓢(Point d, ℂ) :=
  raiseCoeff • coordOp j + derivCoeff • derivOp j

private lemma coordOp_comm {d : ℕ} (j k : Fin d) (φ : 𝓢(Point d, ℂ)) :
    coordOp j (coordOp k φ) = coordOp k (coordOp j φ) := by
  ext x; simp [mul_left_comm]

private lemma raiseOp_comm {d : ℕ} (j k : Fin d) (φ : 𝓢(Point d, ℂ)) :
    raiseOp j (raiseOp k φ) = raiseOp k (raiseOp j φ) := by
  ext x
  simp only [raiseOp, ContinuousLinearMap.sub_apply, smul_apply,
    map_sub, map_smul, smul_eq_mul,
    derivOp_coordOp, derivOp_comm j k, coordOp_comm j k]
  by_cases h : j = k
  · subst h; rfl
  · have h' : k ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte, SchwartzMap.zero_apply, zero_add]
    ring

private lemma lowerOp_raiseOp_eq {d : ℕ} (j k : Fin d) (φ : 𝓢(Point d, ℂ)) :
    lowerOp j (raiseOp k φ) =
      raiseOp k (lowerOp j φ) + if j = k then φ else 0 := by
  ext x
  simp only [lowerOp, raiseOp, add_apply, sub_apply,
    smul_apply, map_add, map_sub, map_smul, smul_eq_mul,
    derivOp_coordOp, derivOp_comm j k, coordOp_comm j k]
  have hrc := raiseCoeff_mul_derivCoeff
  by_cases h : j = k
  · subst h
    simp only [↓reduceIte, add_apply, smul_eq_mul]
    linear_combination (2 * φ x) * hrc
  · have h' : k ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte, zero_apply, zero_add, add_zero]
    ring

private lemma derivOp_gauss0 {d : ℕ} (j : Fin d) :
    derivOp j (gauss0 d) = ((-2 * Real.pi : ℂ)) • coordOp j (gauss0 d) := by
  ext x
  rw [derivOp_apply, SchwartzMap.smul_apply, coordOp_apply, smul_eq_mul]
  have hd : HasFDerivAt (⇑(gauss0 d)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_gauss_real x)
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, gauss0_apply]
  have hinner : ⟪x, basisVec j⟫ = x j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, basisVec_apply]
  rw [hinner]
  push_cast
  ring

private lemma lowerOp_gauss0 {d : ℕ} (j : Fin d) : lowerOp j (gauss0 d) = 0 := by
  ext x
  simp only [lowerOp, add_apply, smul_apply, zero_apply,
    derivOp_gauss0, coordOp_apply, smul_eq_mul]
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hkey : raiseCoeff + derivCoeff * (-2 * (Real.pi : ℂ)) = 0 := by
    simp only [raiseCoeff, derivCoeff]
    exact_mod_cast (by field_simp [hs]; nlinarith [hsq] :
      Real.sqrt Real.pi + 1 / (2 * Real.sqrt Real.pi) * (-2 * Real.pi) = 0)
  linear_combination ((x j : ℂ) * gauss0 d x) * hkey

private lemma coordOp_eq_add_ladder {d : ℕ} (j : Fin d) (φ : 𝓢(Point d, ℂ)) :
    coordOp j φ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) • (raiseOp j φ + lowerOp j φ) := by
  ext x
  simp only [raiseOp, lowerOp, add_apply, sub_apply,
    smul_apply, smul_eq_mul, coordOp_apply]
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hkey : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * (2 * raiseCoeff) = 1 := by
    simp only [raiseCoeff]
    exact_mod_cast (by field_simp [hs] : 1 / (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) = 1)
  linear_combination -((x j : ℂ) * φ x) * hkey

private lemma hamiltonian_eq_ladder {d : ℕ} (φ : 𝓢(Point d, ℂ)) (x : Point d) :
    -Laplacian.laplacian (⇑φ) x + (((2 * Real.pi) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) * φ x =
      (2 * Real.pi : ℂ) * (2 * (∑ j : Fin d, raiseOp j (lowerOp j φ) x) + (d : ℂ) * φ x) := by
  have hlap : Laplacian.laplacian (⇑φ) x = ∑ j : Fin d, derivOp j (derivOp j φ) x := by
    rw [← SchwartzMap.laplacian_apply,
      SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ), sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : (EuclideanSpace.basisFun (Fin d) ℝ j : Point d) = basisVec j := by
      ext i; simp [EuclideanSpace.basisFun_apply, basisVec_apply]
    rw [hbj]
    rfl
  rw [hlap, norm_sq_point]
  have hterm : ∀ j : Fin d,
      -derivOp j (derivOp j φ) x + (((2 * Real.pi) ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x =
        (2 * Real.pi : ℂ) * (2 * raiseOp j (lowerOp j φ) x + φ x) := by
    intro j
    have hrc := raiseCoeff_mul_derivCoeff
    have hsr := sq_raiseCoeff
    have hsd := sq_derivCoeff
    simp only [raiseOp, lowerOp, add_apply, sub_apply,
      smul_apply, map_add, map_smul, smul_eq_mul,
      derivOp_coordOp, ↓reduceIte, coordOp_apply]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have h1 : (4 * (Real.pi : ℂ)) * derivCoeff ^ 2 = 1 := by
      rw [hsd]; field_simp [hpi]
    linear_combination
      -(4 * (Real.pi : ℂ) * (x j : ℂ) ^ 2 * φ x) * hsr +
      (derivOp j (derivOp j φ) x) * h1 +
      (4 * (Real.pi : ℂ) * φ x) * hrc
  calc -(∑ j : Fin d, derivOp j (derivOp j φ) x) +
        (((2 * Real.pi) ^ 2 * ∑ j : Fin d, (x j) ^ 2 : ℝ) : ℂ) * φ x
      = ∑ j : Fin d, (-derivOp j (derivOp j φ) x +
          (((2 * Real.pi) ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) := by
          push_cast
          rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    _ = ∑ j : Fin d, (2 * Real.pi : ℂ) * (2 * raiseOp j (lowerOp j φ) x + φ x) :=
          Finset.sum_congr rfl fun j _ => hterm j
    _ = (2 * Real.pi : ℂ) * (2 * (∑ j : Fin d, raiseOp j (lowerOp j φ) x) + (d : ℂ) * φ x) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma star_derivOp {d : ℕ} (j : Fin d) (φ : 𝓢(Point d, ℂ)) (x : Point d) :
    star (derivOp j φ x) = fderiv ℝ (fun y => star (φ y)) x (basisVec j) := by
  have hd : HasFDerivAt (fun y => star (φ y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (⇑φ) x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (φ.hasFDerivAt x)
  rw [hd.fderiv, derivOp_apply]
  rfl

private def conjSchwartz {d : ℕ} (φ : 𝓢(Point d, ℂ)) : 𝓢(Point d, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ

@[simp]
private lemma conjSchwartz_apply {d : ℕ} (φ : 𝓢(Point d, ℂ)) (x : Point d) :
    conjSchwartz φ x = star (φ x) := rfl

private lemma derivOp_conjSchwartz {d : ℕ} (j : Fin d) (φ : 𝓢(Point d, ℂ)) :
    derivOp j (conjSchwartz φ) = conjSchwartz (derivOp j φ) := by
  ext x
  rw [derivOp_apply, conjSchwartz_apply, star_derivOp]
  rfl

private lemma integral_inner_raiseOp {d : ℕ} (j : Fin d) (f g : 𝓢(Point d, ℂ)) :
    ∫ x : Point d, ⟪raiseOp j f x, g x⟫_ℂ = ∫ x : Point d, ⟪f x, lowerOp j g x⟫_ℂ := by
  have h1 : ∀ φ ψ : 𝓢(Point d, ℂ),
      ∫ x : Point d, ⟪φ x, ψ x⟫_ℂ = ∫ x : Point d, conjSchwartz φ x * ψ x := by
    intro φ ψ; congr with x; simp [mul_comm]
  rw [h1, h1]
  have hmul : ∀ φ ψ : 𝓢(Point d, ℂ),
      Integrable (fun x : Point d => φ x * ψ x) volume := fun φ ψ =>
    (φ.memLp 2 volume).integrable_mul (ψ.memLp 2 volume)
  have hcoord : ∫ x : Point d, conjSchwartz (coordOp j f) x * g x =
      ∫ x : Point d, conjSchwartz f x * coordOp j g x := by
    congr with x; simp [coordOp_apply, mul_left_comm, mul_comm]
  have hderiv : ∫ x : Point d, conjSchwartz (derivOp j f) x * g x =
      -∫ x : Point d, conjSchwartz f x * derivOp j g x := by
    rw [← derivOp_conjSchwartz]
    change ∫ x : Point d, LineDeriv.lineDerivOp (basisVec j) (conjSchwartz f) x * g x =
      -∫ x : Point d, conjSchwartz f x * LineDeriv.lineDerivOp (basisVec j) g x
    rw [SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left, neg_neg]
  have hL : (fun x : Point d => conjSchwartz (raiseOp j f) x * g x) =
      fun x => raiseCoeff * (conjSchwartz (coordOp j f) x * g x) -
        derivCoeff * (conjSchwartz (derivOp j f) x * g x) := by
    ext x
    simp only [raiseOp, sub_apply, smul_apply,
      conjSchwartz_apply, smul_eq_mul,
      map_sub, map_mul, raiseCoeff, derivCoeff, star_def, Complex.conj_ofReal]
    ring
  have hR : (fun x : Point d => conjSchwartz f x * lowerOp j g x) =
      fun x => raiseCoeff * (conjSchwartz f x * coordOp j g x) +
        derivCoeff * (conjSchwartz f x * derivOp j g x) := by
    ext x
    simp only [lowerOp, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hL, hR,
    integral_sub ((hmul _ _).const_mul _) ((hmul _ _).const_mul _),
    integral_add ((hmul _ _).const_mul _) ((hmul _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hcoord, hderiv]
  ring

/-! ### 3. Unnormalized and normalized Hermite functions -/

private def applyFrom {d : ℕ} : ℕ → MultiIndex d → 𝓢(Point d, ℂ) → 𝓢(Point d, ℂ)
  | 0, _, φ => φ
  | k + 1, m, φ =>
      if hk : k < d then applyFrom k m ((raiseOp ⟨k, hk⟩)^[m ⟨k, hk⟩] φ)
      else applyFrom k m φ

private lemma raiseOp_applyFrom {d : ℕ} (j : Fin d) :
    ∀ (k : ℕ) (m : MultiIndex d) (φ : 𝓢(Point d, ℂ)),
      raiseOp j (applyFrom k m φ) = applyFrom k m (raiseOp j φ)
  | 0, _, _ => rfl
  | k + 1, m, φ => by
    simp only [applyFrom]
    split_ifs with hk
    · rw [raiseOp_applyFrom j k m]
      congr 1
      induction m ⟨k, hk⟩ generalizing φ with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, raiseOp_comm]
    · exact raiseOp_applyFrom j k m φ

private lemma applyFrom_update_succ {d : ℕ} (j : Fin d) :
    ∀ (k : ℕ) (m : MultiIndex d) (φ : 𝓢(Point d, ℂ)),
      applyFrom k (Function.update m j (m j + 1)) φ =
        if j.val < k then raiseOp j (applyFrom k m φ) else applyFrom k m φ
  | 0, _, _ => by simp [applyFrom]
  | k + 1, m, φ => by
    simp only [applyFrom]
    split_ifs with hk hlt
    · by_cases hjk : j.val = k
      · have hj : (⟨k, hk⟩ : Fin d) = j := Fin.ext hjk.symm
        rw [hj]
        simp only [Function.update_self, Function.iterate_succ_apply']
        have hlt' : ¬ j.val < k := by omega
        have h1 := applyFrom_update_succ j k m (raiseOp j ((raiseOp j)^[m j] φ))
        simp only [hlt', ↓reduceIte] at h1
        rw [h1, ← raiseOp_applyFrom]
      · have hne : (⟨k, hk⟩ : Fin d) ≠ j := fun heq => hjk (congrArg Fin.val heq).symm
        rw [Function.update_of_ne hne, applyFrom_update_succ j k m]
        have : j.val < k := by omega
        simp [this]
    · have : ¬ j.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin d) ≠ j := fun heq => hlt (by rw [← heq]; exact Nat.lt_succ_self k)
      rw [Function.update_of_ne hne, applyFrom_update_succ j k m]
      simp [this]
    · rw [applyFrom_update_succ j k m, if_pos (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hk))]
    · exfalso; have := j.isLt; omega

private def unnorm {d : ℕ} (m : MultiIndex d) : 𝓢(Point d, ℂ) :=
  applyFrom d m (gauss0 d)

private lemma unnorm_zero {d : ℕ} : unnorm (0 : MultiIndex d) = gauss0 d := by
  unfold unnorm
  have : ∀ k : ℕ, applyFrom k (0 : MultiIndex d) (gauss0 d) = gauss0 d := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [applyFrom]
      split_ifs <;> simp [ih]
  exact this d

private lemma unnorm_update_succ {d : ℕ} (m : MultiIndex d) (j : Fin d) :
    unnorm (Function.update m j (m j + 1)) = raiseOp j (unnorm m) := by
  unfold unnorm
  rw [applyFrom_update_succ, if_pos j.isLt]

private lemma lowerOp_iter_raiseOp {d : ℕ} (j k : Fin d) (n : ℕ) (φ : 𝓢(Point d, ℂ)) :
    lowerOp j ((raiseOp k)^[n] φ) =
      (raiseOp k)^[n] (lowerOp j φ) +
        if j = k then (n : ℂ) • (raiseOp k)^[n - 1] φ else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', lowerOp_raiseOp_eq, ih, map_add]
    by_cases h : j = k
    · subst h
      simp only [↓reduceIte, Nat.add_sub_cancel, map_smul, Function.iterate_succ_apply']
      cases n with
      | zero => simp
      | succ n =>
        ext x; simp [Function.iterate_succ_apply']; ring
    · simp [h, Function.iterate_succ_apply']

private lemma lowerOp_applyFrom {d : ℕ} (j : Fin d) :
    ∀ (k : ℕ) (m : MultiIndex d) (φ : 𝓢(Point d, ℂ)),
      lowerOp j (applyFrom k m φ) =
        applyFrom k m (lowerOp j φ) +
          if j.val < k then
            (m j : ℂ) • applyFrom k (Function.update m j (m j - 1)) φ
          else 0
  | 0, _, _ => by simp [applyFrom]
  | k + 1, m, φ => by
    simp only [applyFrom]
    split_ifs with hk hlt
    · by_cases hjk : j.val = k
      · have hj : (⟨k, hk⟩ : Fin d) = j := Fin.ext hjk.symm
        rw [hj, lowerOp_applyFrom j k m]
        have hlt' : ¬ j.val < k := by omega
        simp only [hlt', ↓reduceIte, add_zero, lowerOp_iter_raiseOp]
        rw [Function.update_self]
        have hupd : ∀ ψ : 𝓢(Point d, ℂ),
            applyFrom k (Function.update m j (m j - 1)) ψ = applyFrom k m ψ := by
          intro ψ
          have hgen : ∀ l : ℕ, l ≤ k → ∀ ψ : 𝓢(Point d, ℂ),
              applyFrom l (Function.update m j (m j - 1)) ψ = applyFrom l m ψ := by
            intro l; induction l with
            | zero => intro _ _; rfl
            | succ l ih =>
              intro hl ψ
              have hld : l < d := lt_of_lt_of_le hl (le_of_lt hk)
              have hne : (⟨l, hld⟩ : Fin d) ≠ j := fun h => by
                have hv : l = j.val := congrArg Fin.val h
                omega
              simp only [applyFrom, hld, ↓reduceDIte, Function.update_of_ne hne]
              exact ih (Nat.le_of_succ_le hl) _
          exact hgen k le_rfl ψ
        rw [hupd]
        have hlin : ∀ (l : ℕ) (m' : MultiIndex d) (ψ₁ ψ₂ : 𝓢(Point d, ℂ)),
            applyFrom l m' (ψ₁ + ψ₂) = applyFrom l m' ψ₁ + applyFrom l m' ψ₂ := by
          intro l m'; induction l with
          | zero => intro ψ₁ ψ₂; rfl
          | succ l ih =>
            intro ψ₁ ψ₂; simp only [applyFrom]
            split_ifs with hld
            · rw [show (raiseOp ⟨l, hld⟩)^[m' ⟨l, hld⟩] (ψ₁ + ψ₂) =
                  (raiseOp ⟨l, hld⟩)^[m' ⟨l, hld⟩] ψ₁ + (raiseOp ⟨l, hld⟩)^[m' ⟨l, hld⟩] ψ₂ by
                induction m' ⟨l, hld⟩ generalizing ψ₁ ψ₂ with
                | zero => rfl
                | succ r ihr => simp [Function.iterate_succ_apply', ihr, map_add]]
              exact ih _ _
            · exact ih _ _
        have hsm : ∀ (l : ℕ) (m' : MultiIndex d) (c : ℂ) (ψ : 𝓢(Point d, ℂ)),
            applyFrom l m' (c • ψ) = c • applyFrom l m' ψ := by
          intro l m' c; induction l with
          | zero => intro ψ; rfl
          | succ l ih =>
            intro ψ; simp only [applyFrom]
            split_ifs with hld
            · rw [show (raiseOp ⟨l, hld⟩)^[m' ⟨l, hld⟩] (c • ψ) =
                  c • (raiseOp ⟨l, hld⟩)^[m' ⟨l, hld⟩] ψ by
                induction m' ⟨l, hld⟩ generalizing ψ with
                | zero => rfl
                | succ r ihr => simp [Function.iterate_succ_apply', ihr, map_smul]]
              exact ih _
            · exact ih _
        rw [hlin, hsm]
      · have hne : (⟨k, hk⟩ : Fin d) ≠ j := fun heq => hjk (congrArg Fin.val heq).symm
        rw [lowerOp_applyFrom j k m, Function.update_of_ne hne]
        have hlt' : j.val < k := by omega
        simp only [hlt', ↓reduceIte, lowerOp_iter_raiseOp, hne.symm, add_zero]
    · have hlt' : ¬ j.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin d) ≠ j := fun heq => hlt (by rw [← heq]; exact Nat.lt_succ_self k)
      rw [lowerOp_applyFrom j k m]
      simp only [hlt', ↓reduceIte, add_zero, lowerOp_iter_raiseOp, hne.symm]
    · rw [lowerOp_applyFrom j k m, if_pos (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hk))]
    · exfalso; have := j.isLt; omega

private lemma lowerOp_unnorm {d : ℕ} (m : MultiIndex d) (j : Fin d) :
    lowerOp j (unnorm m) = (m j : ℂ) • unnorm (Function.update m j (m j - 1)) := by
  unfold unnorm
  rw [lowerOp_applyFrom, lowerOp_gauss0, if_pos j.isLt]
  have hzero : ∀ l : ℕ, applyFrom l m 0 = 0 := by
    intro l; induction l with
    | zero => rfl
    | succ l ih =>
      simp only [applyFrom]
      split_ifs with hld
      · rw [show (raiseOp ⟨l, hld⟩)^[m ⟨l, hld⟩] (0 : 𝓢(Point d, ℂ)) = 0 by
          induction m ⟨l, hld⟩ with
          | zero => rfl
          | succ r ihr => simp [Function.iterate_succ_apply', ihr]]
        exact ih
      · exact ih
  rw [hzero, zero_add]

private lemma number_op_unnorm {d : ℕ} (m : MultiIndex d) (j : Fin d) :
    raiseOp j (lowerOp j (unnorm m)) = (m j : ℂ) • unnorm m := by
  rw [lowerOp_unnorm, map_smul]
  cases hm : m j with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, ← unnorm_update_succ]
    congr 2
    ext i
    by_cases h : i = j
    · subst h; simp [hm]
    · simp [Function.update_of_ne h]

private lemma eigen_unnorm {d : ℕ} (m : MultiIndex d) (x : Point d) :
    -Laplacian.laplacian (⇑(unnorm m)) x +
        (((2 * Real.pi) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) * unnorm m x =
      (oscillatorEnergy m : ℂ) * unnorm m x := by
  rw [hamiltonian_eq_ladder]
  have hsum : ∑ j : Fin d, raiseOp j (lowerOp j (unnorm m)) x =
      ((∑ j : Fin d, m j : ℕ) : ℂ) * unnorm m x := by
    calc ∑ j : Fin d, raiseOp j (lowerOp j (unnorm m)) x
        = ∑ j : Fin d, (m j : ℂ) * unnorm m x := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [number_op_unnorm, smul_apply, smul_eq_mul]
      _ = (∑ j : Fin d, (m j : ℂ)) * unnorm m x := (Finset.sum_mul ..).symm
      _ = ((∑ j : Fin d, m j : ℕ) : ℂ) * unnorm m x := by push_cast; rfl
  rw [hsum]
  simp only [oscillatorEnergy]
  push_cast
  ring

private lemma gauss0_norm_sq (d : ℕ) :
    ∫ x : Point d, ⟪gauss0 d x, gauss0 d x⟫_ℂ = (((2 : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
  have heq : (fun x : Point d => ⟪gauss0 d x, gauss0 d x⟫_ℂ) =
      fun x => ((Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    ext x
    rw [gauss0_apply, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  have hint_eq : ∫ x : Point d, ((Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) : ℝ) : ℂ) =
      ((∫ x : Point d, Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealLI.integral_comp_comm _
  rw [hint_eq]
  congr 1
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < 2 * Real.pi)]
  have hfin : Module.finrank ℝ (Point d) = d := finrank_euclideanSpace_fin
  rw [hfin]
  have hpi : Real.pi / (2 * Real.pi) = (2 : ℝ)⁻¹ := by
    field_simp [Real.pi_pos.ne']
  rw [hpi, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

private lemma inner_unnorm {d : ℕ} (m n : MultiIndex d) :
    ∫ x : Point d, ⟪unnorm m x, unnorm n x⟫_ℂ =
      if m = n then ((((∏ j : Fin d, (m j).factorial : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
      else 0 := by
  have hkey : ∀ (k : ℕ) (m n : MultiIndex d), ∑ j : Fin d, m j = k →
      ∫ x : Point d, ⟪unnorm m x, unnorm n x⟫_ℂ =
        if m = n then ((((∏ j : Fin d, (m j).factorial : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro m n hm
      have hm0 : m = 0 := by
        ext j
        have := Finset.sum_eq_zero_iff.mp hm j (Finset.mem_univ j)
        exact this
      subst hm0
      by_cases hn : (0 : MultiIndex d) = n
      · subst hn
        rw [if_pos rfl, unnorm_zero, gauss0_norm_sq]
        simp
      · obtain ⟨j, hj⟩ : ∃ j : Fin d, n j ≠ 0 := by
          by_contra hall; push Not at hall; exact hn (funext fun j => (hall j).symm)
        have hns : n = Function.update (Function.update n j (n j - 1)) j
            ((Function.update n j (n j - 1)) j + 1) := by
          ext i; by_cases h : i = j
          · subst h; simp; omega
          · simp [Function.update_of_ne h]
        rw [if_neg hn, unnorm_zero, hns, unnorm_update_succ]
        have hsym : ∫ x : Point d, ⟪gauss0 d x, raiseOp j (unnorm (Function.update n j (n j - 1))) x⟫_ℂ =
            star (∫ x : Point d, ⟪raiseOp j (unnorm (Function.update n j (n j - 1))) x, gauss0 d x⟫_ℂ) := by
          rw [show star (∫ x : Point d, ⟪raiseOp j (unnorm (Function.update n j (n j - 1))) x, gauss0 d x⟫_ℂ) =
              starRingEnd ℂ (∫ x : Point d, ⟪raiseOp j (unnorm (Function.update n j (n j - 1))) x, gauss0 d x⟫_ℂ) from rfl,
            ← integral_conj]
          congr with x
          exact (inner_conj_symm _ _).symm
        rw [hsym, integral_inner_raiseOp, lowerOp_gauss0]
        simp
    | succ k ih =>
      intro m n hm
      obtain ⟨j, hj⟩ : ∃ j : Fin d, 0 < m j := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin d, m j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
        omega
      let m' := Function.update m j (m j - 1)
      have hms : m = Function.update m' j (m' j + 1) := by
        ext i; by_cases h : i = j
        · subst h; simp [m']; omega
        · simp [m', Function.update_of_ne h]
      have hsum' : ∑ i : Fin d, m' i = k := by
        rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ j),
          show ∑ i ∈ Finset.univ.erase j, m' i = ∑ i ∈ Finset.univ.erase j, m i from
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
        have h2 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
        simp only [m', Function.update_self]
        omega
      rw [hms, unnorm_update_succ, integral_inner_raiseOp, lowerOp_unnorm]
      simp_rw [smul_apply, inner_smul_right, integral_const_mul]
      rw [ih m' (Function.update n j (n j - 1)) hsum']
      by_cases hmn : m = n
      · subst hmn
        rw [if_pos rfl, ← hms, if_pos rfl]
        have hprod : ∏ i : Fin d, (m i).factorial = m j * ∏ i : Fin d, (m' i).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => (m' i).factorial) (Finset.mem_univ j)]
          have her : ∏ i ∈ Finset.univ.erase j, (m i).factorial =
              ∏ i ∈ Finset.univ.erase j, (m' i).factorial :=
            Finset.prod_congr rfl fun i hi => by
              rw [show m' i = m i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
          rw [her]
          simp only [m', Function.update_self]
          rw [← mul_assoc]
          congr 1
          cases hm' : m j with
          | zero => omega
          | succ r => simp [Nat.factorial_succ]
        rw [hprod]
        push_cast; ring
      · rw [← hms, if_neg hmn]
        by_cases hnj : n j = 0
        · simp [hnj]
        · have hne' : m' ≠ Function.update n j (n j - 1) := by
            intro heq
            apply hmn
            ext i
            by_cases h : i = j
            · rw [h]
              have := congrFun heq j
              simp only [m', Function.update_self] at this
              omega
            · have := congrFun heq i
              simpa [m', Function.update_of_ne h] using this
          rw [if_neg hne', mul_zero]
  exact hkey _ m n rfl

/-! ### 4. Normalized eigenfunctions and completeness -/

private def normFactor {d : ℕ} (m : MultiIndex d) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 4) / Real.sqrt (((∏ j : Fin d, (m j).factorial : ℕ) : ℝ))

private def psi {d : ℕ} (m : MultiIndex d) : 𝓢(Point d, ℂ) :=
  (normFactor m : ℂ) • unnorm m

private lemma psi_eigen {d : ℕ} (m : MultiIndex d) (x : Point d) :
    -Laplacian.laplacian (⇑(psi m)) x +
        (((2 * Real.pi) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) * psi m x =
      (oscillatorEnergy m : ℂ) * psi m x := by
  have hlap : Laplacian.laplacian (⇑(psi m)) x =
      (normFactor m : ℂ) * Laplacian.laplacian (⇑(unnorm m)) x := by
    rw [← SchwartzMap.laplacian_apply, ← SchwartzMap.laplacian_apply,
      SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ (Point d)),
      SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ (Point d)),
      sum_apply, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [psi, LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_smul,
      smul_apply, smul_eq_mul]
  rw [hlap]
  have hψ : psi m x = (normFactor m : ℂ) * unnorm m x := by
    simp [psi]
  rw [hψ]
  have he := eigen_unnorm m x
  linear_combination (normFactor m : ℂ) * he

private lemma inner_psi {d : ℕ} (m n : MultiIndex d) :
    ⟪(psi m).toLp 2 volume, (psi n).toLp 2 volume⟫_ℂ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x : Point d => ⟪(psi m).toLp 2 volume x, (psi n).toLp 2 volume x⟫_ℂ) =ᵐ[volume]
      fun x => ⟪psi m x, psi n x⟫_ℂ := by
    filter_upwards [(psi m).coeFn_toLp 2 volume, (psi n).coeFn_toLp 2 volume] with x hx hy
    rw [hx, hy]
  rw [integral_congr_ae hae]
  have hpull : (fun x : Point d => ⟪psi m x, psi n x⟫_ℂ) =
      fun x => ((normFactor m : ℂ) * (normFactor n : ℂ)) * ⟪unnorm m x, unnorm n x⟫_ℂ := by
    ext x
    simp only [psi, smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    ring
  rw [hpull, integral_const_mul, inner_unnorm]
  by_cases h : m = n
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hprod_pos : (0 : ℝ) < ((∏ j : Fin d, (m j).factorial : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun j _ => Nat.factorial_pos (m j)
    have hsq : Real.sqrt (((∏ j : Fin d, (m j).factorial : ℕ) : ℝ)) ^ 2 =
        ((∏ j : Fin d, (m j).factorial : ℕ) : ℝ) := Real.sq_sqrt hprod_pos.le
    have h2 : (2 : ℝ) ^ ((d : ℝ) / 4) * (2 : ℝ) ^ ((d : ℝ) / 4) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : (d : ℝ) / 4 + (d : ℝ) / 4 + -(d : ℝ) / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    simp only [normFactor]
    have hr : ((2 : ℝ) ^ ((d : ℝ) / 4) / Real.sqrt ↑(∏ j : Fin d, (m j).factorial)) *
        ((2 : ℝ) ^ ((d : ℝ) / 4) / Real.sqrt ↑(∏ j : Fin d, (m j).factorial)) *
        ((↑(∏ j : Fin d, (m j).factorial) : ℝ) * (2 : ℝ) ^ (-(d : ℝ) / 2)) = 1 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hprod_pos.le]
      field_simp [hprod_pos.ne']
      rw [sq, ← neg_div]
      exact h2
    exact_mod_cast hr
  · simp [h]

private lemma orthonormal_psi (d : ℕ) :
    Orthonormal ℂ (fun m : MultiIndex d => (psi m).toLp 2 volume) := by
  rw [orthonormal_iff_ite]
  exact inner_psi

private lemma integral_monomial_gauss_eq_zero {d : ℕ} (f : State d)
    (hf : ∀ m : MultiIndex d, ⟪(psi m).toLp 2 volume, f⟫_ℂ = 0) :
    ∀ m : MultiIndex d,
      ∫ x : Point d, (∏ j : Fin d, (x j : ℂ) ^ (m j)) * (gauss0 d x * f x) = 0 := by
  let S : Submodule ℂ (𝓢(Point d, ℂ)) := Submodule.span ℂ (Set.range (unnorm (d := d)))
  have hS_ortho : ∀ φ ∈ S, ∫ x : Point d, star (φ x) * f x = 0 := by
    intro φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨m, rfl⟩
      have hpos : normFactor m ≠ 0 := by
        unfold normFactor
        apply div_ne_zero
        · exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
        · exact (Real.sqrt_pos.mpr (by
            exact_mod_cast Finset.prod_pos fun j _ => Nat.factorial_pos (m j))).ne'
      have hm := hf m
      rw [L2.inner_def] at hm
      have hae : (fun x : Point d => ⟪(psi m).toLp 2 volume x, f x⟫_ℂ) =ᵐ[volume]
          fun x => (normFactor m : ℂ) * (star (unnorm m x) * f x) := by
        filter_upwards [(psi m).coeFn_toLp 2 volume] with x hx
        rw [hx]
        simp [psi, mul_comm, mul_left_comm]
      rw [integral_congr_ae hae, integral_const_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr hpos)
    · simp
    · intro u v _ _ hu hv
      have hi : ∀ w : 𝓢(Point d, ℂ), Integrable (fun x : Point d => star (w x) * f x) volume :=
        fun w => ((conjSchwartz w).memLp 2 volume).integrable_mul (Lp.memLp f)
      have hadd : (fun x : Point d => star ((u + v) x) * f x) =
          fun x => star (u x) * f x + star (v x) * f x := by
        ext x; simp [add_mul]
      rw [hadd, integral_add (hi u) (hi v), hu, hv, add_zero]
    · intro c u _ hu
      have hsm : (fun x : Point d => star ((c • u) x) * f x) =
          fun x => star c * (star (u x) * f x) := by
        ext x; simp [mul_assoc]
      rw [hsm, integral_const_mul, hu, mul_zero]
  have hS_coord : ∀ (j : Fin d) (φ : 𝓢(Point d, ℂ)), φ ∈ S → coordOp j φ ∈ S := by
    intro j φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨m, rfl⟩
      rw [coordOp_eq_add_ladder, ← unnorm_update_succ, lowerOp_unnorm]
      refine S.smul_mem _ (S.add_mem ?_ ?_)
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact S.smul_mem c hu
  have hmono_mem : ∀ m : MultiIndex d,
      (applyFrom d m (gauss0 d) |> fun _ =>
        ∃ φ ∈ S, ∀ x : Point d, φ x = (∏ j : Fin d, (x j : ℂ) ^ (m j)) * gauss0 d x) := by
    intro m
    suffices h : ∀ (k : ℕ) (m : MultiIndex d),
        ∃ φ ∈ S, ∀ x : Point d, φ x = (∏ j : Fin d, (x j : ℂ) ^ (m j)) * gauss0 d x from
      h 0 m
    intro _ m
    have hind : ∀ k : ℕ, ∀ m : MultiIndex d, ∑ j : Fin d, m j = k →
        ∃ φ ∈ S, ∀ x : Point d, φ x = (∏ j : Fin d, (x j : ℂ) ^ (m j)) * gauss0 d x := by
      intro k
      induction k with
      | zero =>
        intro m hm
        have hm0 : m = 0 := by
          ext j; exact Finset.sum_eq_zero_iff.mp hm j (Finset.mem_univ j)
        subst hm0
        refine ⟨unnorm 0, Submodule.subset_span ⟨0, rfl⟩, fun x => ?_⟩
        simp [unnorm_zero]
      | succ k ih =>
        intro m hm
        obtain ⟨j, hj⟩ : ∃ j : Fin d, 0 < m j := by
          by_contra hall; push Not at hall
          have : ∑ j : Fin d, m j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
          omega
        let m' := Function.update m j (m j - 1)
        have hsum' : ∑ i : Fin d, m' i = k := by
          rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ j),
            show ∑ i ∈ Finset.univ.erase j, m' i = ∑ i ∈ Finset.univ.erase j, m i from
              Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
          have h2 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
          simp only [m', Function.update_self]
          omega
        obtain ⟨φ, hφS, hφeq⟩ := ih m' hsum'
        refine ⟨coordOp j φ, hS_coord j φ hφS, fun x => ?_⟩
        rw [coordOp_apply, hφeq, ← mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (x i : ℂ) ^ (m' i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => (x i : ℂ) ^ (m i)) (Finset.mem_univ j)]
        have her : ∏ i ∈ Finset.univ.erase j, (x i : ℂ) ^ (m' i) =
            ∏ i ∈ Finset.univ.erase j, (x i : ℂ) ^ (m i) :=
          Finset.prod_congr rfl fun i hi => by
            rw [show m' i = m i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
        rw [her, ← mul_assoc]
        congr 1
        simp only [m', Function.update_self]
        cases hm' : m j with
        | zero => omega
        | succ r => simp [pow_succ']
    exact hind _ m rfl
  intro m
  obtain ⟨φ, hφS, hφeq⟩ := hmono_mem m
  have h0 := hS_ortho φ hφS
  rw [← h0]
  congr with x
  rw [hφeq]
  simp only [star_mul, star_prod, star_pow, gauss0_apply, star_def, Complex.conj_ofReal]
  ring

private lemma integrable_exp_mul_gauss0_mul {d : ℕ} (f : State d) (a : ℝ) :
    Integrable (fun x : Point d => Real.exp (a * ‖x‖ - Real.pi * ‖x‖ ^ 2) * ‖f x‖) volume := by
  have hbound : ∀ x : Point d,
      Real.exp (a * ‖x‖ - Real.pi * ‖x‖ ^ 2) ≤
        Real.exp (a ^ 2 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
    intro x
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (Real.pi / 2) * (‖x‖ - a / Real.pi) ^ 2 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hid : a ^ 2 / (2 * Real.pi) + -(Real.pi / 2) * ‖x‖ ^ 2 -
        (a * ‖x‖ - Real.pi * ‖x‖ ^ 2) = (Real.pi / 2) * (‖x‖ - a / Real.pi) ^ 2 := by
      field_simp [hpi]; ring
    linarith
  have hgauss_l2 : MemLp (fun x : Point d => Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have heq : (fun x : Point d => (Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) ^ 2) =
        fun x => Real.exp (-Real.pi * ‖x‖ ^ 2) := by
      ext x; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq]
    exact integrable_rexp_neg_mul_sq_norm Real.pi_pos
  have hint_dom : Integrable (fun x : Point d =>
      Real.exp (a ^ 2 / (2 * Real.pi)) * (Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) * ‖f x‖)) volume :=
    (hgauss_l2.integrable_mul (Lp.memLp f).norm).const_mul _
  refine hint_dom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f).norm
  · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

private lemma fourier_gauss0_mul_eq_zero {d : ℕ} (f : State d)
    (hf : ∀ m : MultiIndex d, ⟪(psi m).toLp 2 volume, f⟫_ℂ = 0) (ξ : Point d) :
    𝓕 (fun x : Point d => gauss0 d x * f x) ξ = 0 := by
  have hmono := integral_monomial_gauss_eq_zero f hf
  let g : Point d → ℂ := fun x => gauss0 d x * f x
  have hpow : ∀ k : ℕ, ∫ x : Point d, (⟪x, ξ⟫ : ℂ) ^ k * g x = 0 := by
    let M : Submodule ℂ (Point d → ℂ) :=
      Submodule.span ℂ (Set.range (fun m : MultiIndex d => fun x : Point d =>
        ∏ j : Fin d, (x j : ℂ) ^ (m j)))
    have hM_zero : ∀ p ∈ M, ∫ x : Point d, p x * g x = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨m, rfl⟩; exact hmono m
      · simp
      · intro u v _ _ hu hv
        have hint : ∀ w ∈ M, Integrable (fun x : Point d => w x * g x) volume := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨m, rfl⟩
            have hbound : ∃ C : ℝ, ∀ x : Point d,
                (∏ j : Fin d, ‖x j‖ ^ (m j)) * Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
                  C * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
              obtain ⟨C, hC⟩ := norm_pow_mul_exp_neg_pi_sq_bounded (Real.pi / 2)
                (by positivity) (∑ j : Fin d, m j)
              refine ⟨C, fun x => ?_⟩
              have hprod : ∏ j : Fin d, ‖x j‖ ^ (m j) ≤ ‖x‖ ^ (∑ j : Fin d, m j) := by
                calc ∏ j : Fin d, ‖x j‖ ^ (m j)
                    ≤ ∏ j : Fin d, ‖x‖ ^ (m j) :=
                      Finset.prod_le_prod (fun j _ => by positivity) fun j _ =>
                        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x j) _
                  _ = ‖x‖ ^ (∑ j : Fin d, m j) := Finset.prod_pow_eq_pow_sum _ _ _
              have hexp : Real.exp (-Real.pi * ‖x‖ ^ 2) =
                  Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hexp, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le).trans (hC ‖x‖ (norm_nonneg x)))
                (Real.exp_pos _).le
            obtain ⟨C, hC⟩ := hbound
            have hdom : Integrable (fun x : Point d =>
                C * (Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) * ‖f x‖)) volume := by
              have hgl2 : MemLp (fun x : Point d => Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) 2 volume := by
                rw [memLp_two_iff_integrable_sq (by fun_prop)]
                have heq : (fun x : Point d => (Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) ^ 2) =
                    fun x => Real.exp (-Real.pi * ‖x‖ ^ 2) := by
                  ext x; rw [sq, ← Real.exp_add]; congr 1; ring
                rw [heq]
                exact integrable_rexp_neg_mul_sq_norm Real.pi_pos
              exact (hgl2.integrable_mul (Lp.memLp f).norm).const_mul C
            refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
            · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
                ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f))
            · simp only [g, gauss0_apply, norm_mul, norm_prod, norm_pow, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              calc (∏ j : Fin d, |x j| ^ (m j)) * (Real.exp (-Real.pi * ‖x‖ ^ 2) * ‖f x‖)
                  = ((∏ j : Fin d, ‖x j‖ ^ (m j)) * Real.exp (-Real.pi * ‖x‖ ^ 2)) * ‖f x‖ := by
                      simp [Real.norm_eq_abs, mul_assoc]
                _ ≤ (C * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) * ‖f x‖ :=
                      mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
                _ = C * (Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) * ‖f x‖) := by ring
          · simp
          · intro a b _ _ ha hb
            exact (ha.add hb).congr (Filter.Eventually.of_forall fun x => by simp [add_mul])
          · intro c a _ ha
            exact (ha.const_mul c).congr (Filter.Eventually.of_forall fun x => by simp [mul_assoc])
        have hadd : (fun x : Point d => (u + v) x * g x) = fun x => u x * g x + v x * g x := by
          ext x; simp [add_mul]
        rw [hadd, integral_add (hint u (by assumption)) (hint v (by assumption)), hu, hv, add_zero]
      · intro c u _ hu
        have hsm : (fun x : Point d => (c • u) x * g x) = fun x => c * (u x * g x) := by
          ext x; simp [mul_assoc]
        rw [hsm, integral_const_mul, hu, mul_zero]
    have hM_mul_coord : ∀ (j : Fin d) (p : Point d → ℂ), p ∈ M →
        (fun x : Point d => (x j : ℂ) * p x) ∈ M := by
      intro j p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨m, rfl⟩
        have heq : (fun x : Point d => (x j : ℂ) * ∏ i : Fin d, (x i : ℂ) ^ (m i)) =
            fun x => ∏ i : Fin d, (x i : ℂ) ^ (Function.update m j (m j + 1) i) := by
          ext x
          rw [← Finset.mul_prod_erase Finset.univ (fun i => (x i : ℂ) ^ (m i)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ
              (fun i => (x i : ℂ) ^ (Function.update m j (m j + 1) i)) (Finset.mem_univ j)]
          have her : ∏ i ∈ Finset.univ.erase j, (x i : ℂ) ^ (Function.update m j (m j + 1) i) =
              ∏ i ∈ Finset.univ.erase j, (x i : ℂ) ^ (m i) :=
            Finset.prod_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [her, Function.update_self, pow_succ', mul_assoc]
        rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
      · have h0 : (fun x : Point d => (x j : ℂ) * (0 : Point d → ℂ) x) = 0 := by ext x; simp
        rw [h0]; exact M.zero_mem
      · intro u v _ _ hu hv
        convert M.add_mem hu hv using 1; ext x; simp [mul_add]
      · intro c u _ hu
        convert M.smul_mem c hu using 1; ext x; simp [mul_left_comm]
    have hM_pow : ∀ k : ℕ, (fun x : Point d => (⟪x, ξ⟫ : ℂ) ^ k) ∈ M := by
      intro k; induction k with
      | zero =>
        have : (fun x : Point d => (⟪x, ξ⟫ : ℂ) ^ 0) =
            fun x : Point d => ∏ j : Fin d, (x j : ℂ) ^ ((0 : MultiIndex d) j) := by
          ext x; simp
        rw [this]
        exact Submodule.subset_span ⟨0, rfl⟩
      | succ k ih =>
        have hinner : ∀ x : Point d, (⟪x, ξ⟫ : ℂ) = ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ) := by
          intro x
          have : ⟪x, ξ⟫ = ∑ j : Fin d, ξ j * x j := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          exact_mod_cast this
        have heq : (fun x : Point d => (⟪x, ξ⟫ : ℂ) ^ (k + 1)) =
            ∑ j : Fin d, (ξ j : ℂ) • (fun x : Point d => (x j : ℂ) * (⟪x, ξ⟫ : ℂ) ^ k) := by
          ext x
          rw [pow_succ']
          have h1 : (⟪x, ξ⟫ : ℂ) * (⟪x, ξ⟫ : ℂ) ^ k =
              (∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * (⟪x, ξ⟫ : ℂ) ^ k :=
            congrArg (· * _) (hinner x)
          rw [h1, Finset.sum_mul]
          simp [Finset.sum_apply, mul_assoc]
        rw [heq]
        exact M.sum_mem fun j _ => M.smul_mem _ (hM_mul_coord j _ ih)
    intro k
    exact hM_zero _ (hM_pow k)
  rw [Real.fourier_eq]
  have hterm : ∀ k : ℕ,
      ∫ x : Point d, ((-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) ^ k / (k.factorial : ℂ)) * g x = 0 := by
    intro k
    rw [show (fun x : Point d =>
        ((-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) ^ k / (k.factorial : ℂ)) * g x) =
        fun x => ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * ((⟪x, ξ⟫ : ℂ) ^ k * g x) by
      ext x; rw [mul_pow]; ring]
    rw [integral_const_mul, hpow k, mul_zero]
  have hsum_int : HasSum
      (fun k : ℕ => ∫ x : Point d,
        ((-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) ^ k / (k.factorial : ℂ)) * g x)
      (∫ x : Point d, ∑' k : ℕ,
        ((-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) ^ k / (k.factorial : ℂ)) * g x) := by
    refine hasSum_integral_of_dominated_convergence
      (bound := fun k x => ((2 * Real.pi * ‖ξ‖ * ‖x‖) ^ k / (k.factorial : ℝ)) * (Real.exp (-Real.pi * ‖x‖ ^ 2) * ‖f x‖))
      ?_ ?_ ?_ ?_ ?_
    · intro k
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f))
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [g, gauss0_apply, norm_mul, norm_div, norm_pow, norm_neg,
        Complex.norm_ofNat, Complex.norm_I, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        abs_of_pos (Real.exp_pos _), mul_one]
      have hle : 2 * Real.pi * |⟪x, ξ⟫| ≤ 2 * Real.pi * ‖ξ‖ * ‖x‖ := by
        calc 2 * Real.pi * |⟪x, ξ⟫| ≤ 2 * Real.pi * (‖x‖ * ‖ξ‖) := by
              gcongr; exact abs_real_inner_le_norm x ξ
          _ = 2 * Real.pi * ‖ξ‖ * ‖x‖ := by ring
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k) (by positivity))
        (by positivity)
    · refine Filter.Eventually.of_forall fun x => ?_
      have hs := (NormedSpace.expSeries_div_hasSum_exp (2 * Real.pi * ‖ξ‖ * ‖x‖)).summable
      exact hs.mul_right _
    · have hheq : (fun x : Point d => ∑' k : ℕ,
          ((2 * Real.pi * ‖ξ‖ * ‖x‖) ^ k / (k.factorial : ℝ)) *
            (Real.exp (-Real.pi * ‖x‖ ^ 2) * ‖f x‖)) =
          fun x => Real.exp (2 * Real.pi * ‖ξ‖ * ‖x‖ - Real.pi * ‖x‖ ^ 2) * ‖f x‖ := by
        ext x
        rw [tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
          ← congrFun Real.exp_eq_exp_ℝ _, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hheq]
      exact integrable_exp_mul_gauss0_mul f (2 * Real.pi * ‖ξ‖)
    · refine Filter.Eventually.of_forall fun x => ?_
      have hce := (NormedSpace.expSeries_div_hasSum_exp
        (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ))).mul_right (g x)
      exact hce.summable.hasSum
  have htsum_eq : (fun x : Point d => ∑' k : ℕ,
        ((-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) ^ k / (k.factorial : ℂ)) * g x) =
      fun x => Real.fourierChar (-⟪x, ξ⟫) • g x := by
    ext x
    rw [tsum_mul_right]
    have hce := (NormedSpace.expSeries_div_hasSum_exp
      (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ))).tsum_eq
    rw [hce, ← Complex.exp_eq_exp_ℂ]
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    push_cast; ring
  rw [htsum_eq] at hsum_int
  have hzero : HasSum
      (fun k : ℕ => ∫ x : Point d,
        ((-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)) ^ k / (k.factorial : ℂ)) * g x) 0 :=
    hasSum_zero.congr_fun fun k => hterm k
  exact hsum_int.unique hzero

private lemma ae_eq_zero_of_fourier_eq_zero {d : ℕ} {g : Point d → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) (hF : ∀ ξ : Point d, 𝓕 g ξ = 0) :
    g =ᵐ[volume] 0 := by
  let K : ℝ → Point d → ℂ := fun c u =>
    ((Real.pi * c : ℂ) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * c * (‖u‖ : ℂ) ^ 2))
  have hconv_zero : ∀ c : ℝ, 0 < c → ∀ v : Point d, ∫ w : Point d, K c (v - w) * g w = 0 := by
    intro c hc v
    have hJ : Integrable (fun w : Point d =>
        Complex.exp (-c⁻¹ * (‖w‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, w⟫ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Point d))
      Real.continuous_fourierChar continuous_inner hJ hg1
    have hker : ∀ w : Point d,
        𝓕 (fun u : Point d =>
          Complex.exp (-c⁻¹ * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w =
          K c (v - w) := by
      intro w
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      simp only [K, ofReal_inv, neg_mul]
      congr 2
      · simp
      · simp; ring
    have hleft : ∫ w : Point d, K c (v - w) * g w =
        ∫ w : Point d,
          Complex.exp (-c⁻¹ * (‖w‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, w⟫ : ℂ)) * 𝓕 g w := by
      have h1 : (∫ w : Point d, K c (v - w) * g w) =
          ∫ w : Point d, 𝓕 (fun u : Point d =>
            Complex.exp (-c⁻¹ * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w • g w := by
        congr with w; rw [hker, smul_eq_mul]
      rw [h1]
      have hflip_sym : (innerₗ (Point d)).flip = innerₗ (Point d) := by
        ext x y; exact real_inner_comm x y
      rw [hflip_sym] at hflip
      exact hflip
    rw [hleft]
    simp [hF]
  have hK_real : ∀ c : ℝ, 0 < c → ∀ u : Point d,
      K c u = ((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
        Real.exp (-Real.pi ^ 2 * c * ‖u‖ ^ 2) : ℝ) := by
    intro c hc u
    simp only [K]
    rw [show (Real.pi * c : ℂ) = ((Real.pi * c : ℝ) : ℂ) by push_cast; rfl,
      show (Module.finrank ℝ (Point d) / 2 : ℂ) = ((Module.finrank ℝ (Point d) / 2 : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi * c)]
    push_cast
    rfl
  have hK_int : ∀ c : ℝ, 0 < c →
      ∫ u : Point d, (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
        Real.exp (-Real.pi ^ 2 * c * ‖u‖ ^ 2) = 1 := by
    intro c hc
    rw [integral_const_mul,
      show (fun u : Point d => Real.exp (-Real.pi ^ 2 * c * ‖u‖ ^ 2)) =
        fun u => Real.exp (-(Real.pi ^ 2 * c) * ‖u‖ ^ 2) by ext u; congr 1; ring,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
    have hpi : Real.pi / (Real.pi ^ 2 * c) = (Real.pi * c)⁻¹ := by
      field_simp [Real.pi_pos.ne', hc.ne']
    rw [hpi, Real.inv_rpow (by positivity), mul_inv_cancel₀ (by positivity)]
  have hortho_schwartz : ∀ φ : 𝓢(Point d, ℂ),
      ⟪φ.toLp 2 volume, hg2.toLp g⟫_ℂ = 0 := by
    intro φ
    obtain ⟨M, hM⟩ := φ.decay' 0 0
    have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
    have hφ_bd : ∀ v : Point d, ‖φ v‖ ≤ M := fun v => by
      change ‖φ.toFun v‖ ≤ M
      simpa using hM v
    have hswap : ∀ c : ℝ, 0 < c →
        ∫ w : Point d, g w * (∫ v : Point d, K c (w - v) * star (φ v)) = 0 := by
      intro c hc
      have hsub : ∀ v w : Point d, K c (v - w) = K c (w - v) := fun v w => by
        simp only [K, norm_sub_rev]
      have hFub : Integrable (fun p : Point d × Point d =>
          star (φ p.2) * (K c (p.2 - p.1) * g p.1)) (volume.prod volume) := by
        have hFub_meas : AEStronglyMeasurable (fun p : Point d × Point d =>
            star (φ p.2) * (K c (p.2 - p.1) * g p.1)) (volume.prod volume) := by
          have hm1 : AEStronglyMeasurable (fun p : Point d × Point d =>
              star (φ p.2) * K c (p.2 - p.1)) (volume.prod volume) :=
            Continuous.aestronglyMeasurable (by fun_prop)
          exact (hm1.mul hg1.1.comp_fst).congr
            (Filter.Eventually.of_forall fun p => by simp [mul_assoc])
        rw [integrable_prod_iff hFub_meas]
        constructor
        · filter_upwards with w
          have : Integrable (fun v : Point d =>
              (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) volume := by
            have := (integrable_rexp_neg_mul_sq_norm
              (d := d) (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w
            convert this.const_mul ((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ)) using 1
            ext v; congr 2; ring
          refine (this.const_mul (M * ‖g w‖)).mono' (by fun_prop)
            (Filter.Eventually.of_forall fun v => ?_)
          rw [norm_mul, norm_mul, norm_star, hK_real c hc, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          calc ‖φ v‖ * (((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) * ‖g w‖)
              ≤ M * (((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) * ‖g w‖) := by gcongr; exact hφ_bd v
            _ = M * ‖g w‖ * ((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) := by ring
        · have heq : (fun w : Point d => ∫ v : Point d, ‖star (φ v) * (K c (v - w) * g w)‖) ≤
              fun w => M * ‖g w‖ := by
            intro w
            calc ∫ v : Point d, ‖star (φ v) * (K c (v - w) * g w)‖
                ≤ ∫ v : Point d, M * ‖g w‖ * ((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                    Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) := by
                  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                    ((show Integrable (fun v : Point d =>
                        Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) volume by
                      convert (integrable_rexp_neg_mul_sq_norm (d := d)
                        (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w using 1
                      ext v; congr 1; ring).const_mul _ |>.const_mul _)
                    (Filter.Eventually.of_forall fun v => ?_)
                  dsimp only
                  rw [norm_mul, norm_mul, norm_star, hK_real c hc, Complex.norm_real,
                    Real.norm_of_nonneg (by positivity)]
                  calc ‖φ v‖ * (((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                        Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) * ‖g w‖)
                      ≤ M * (((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                        Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) * ‖g w‖) := by gcongr; exact hφ_bd v
                    _ = M * ‖g w‖ * ((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                        Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) := by ring
              _ = M * ‖g w‖ * ∫ v : Point d, (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                    Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2) := integral_const_mul _ _
              _ = M * ‖g w‖ * 1 := by
                    rw [integral_sub_right_eq_self
                      (fun u : Point d => (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                        Real.exp (-Real.pi ^ 2 * c * ‖u‖ ^ 2)) w, hK_int c hc]
              _ = M * ‖g w‖ := mul_one _
          refine (hg1.norm.const_mul M).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
          · exact (AEStronglyMeasurable.integral_prod_right'
              (((Continuous.aestronglyMeasurable (by fun_prop :
                Continuous (fun p : Point d × Point d => star (φ p.2) * K c (p.2 - p.1)))).mul
                (hg1.1.comp_fst)).norm)).congr (Filter.Eventually.of_forall fun w => by
                  dsimp only; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
                  simp [mul_assoc])
          · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            exact heq w
      have h0 : ∫ v : Point d, star (φ v) * (∫ w : Point d, K c (v - w) * g w) = 0 := by
        simp [hconv_zero c hc]
      rw [← h0]
      calc ∫ w : Point d, g w * ∫ v : Point d, K c (w - v) * star (φ v)
          = ∫ w : Point d, ∫ v : Point d, star (φ v) * (K c (v - w) * g w) := by
              congr with w
              rw [← integral_const_mul]
              congr with v
              rw [hsub v w]; ring
        _ = ∫ v : Point d, ∫ w : Point d, star (φ v) * (K c (v - w) * g w) :=
              integral_integral_swap hFub
        _ = ∫ v : Point d, star (φ v) * ∫ w : Point d, K c (v - w) * g w := by
              congr with v; rw [integral_const_mul]
    have htend : Filter.Tendsto
        (fun c : ℝ => ∫ w : Point d, g w * (∫ v : Point d, K c (w - v) * star (φ v)))
        Filter.atTop (𝓝 (∫ w : Point d, g w * star (φ w))) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun w => ‖g w‖ * M)
        ?_ ?_ (hg1.norm.mul_const M) ?_
      · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with c hc
        exact hg1.1.mul (AEStronglyMeasurable.integral_prod_right'
          (Continuous.aestronglyMeasurable (by fun_prop :
            Continuous (fun p : Point d × Point d => K c (p.1 - p.2) * star (φ p.2)))))
      · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with c (hc : 0 < c)
        filter_upwards with w
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖∫ v : Point d, K c (w - v) * star (φ v)‖
            ≤ ∫ v : Point d, ‖K c (w - v) * star (φ v)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ v : Point d, ((Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                Real.exp (-Real.pi ^ 2 * c * ‖w - v‖ ^ 2)) * M := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                ((show Integrable (fun v : Point d =>
                    Real.exp (-Real.pi ^ 2 * c * ‖w - v‖ ^ 2)) volume by
                  convert (integrable_rexp_neg_mul_sq_norm (d := d)
                    (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_left w using 1
                  ext v; congr 1; ring).const_mul _ |>.mul_const M)
                (Filter.Eventually.of_forall fun v => ?_)
              dsimp only
              rw [norm_mul, hK_real c hc, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), norm_star]
              gcongr; exact hφ_bd v
          _ = (∫ v : Point d, (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                Real.exp (-Real.pi ^ 2 * c * ‖w - v‖ ^ 2)) * M := integral_mul_const _ _
          _ = 1 * M := by
              have hsub_eq : ∫ v : Point d, (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                  Real.exp (-Real.pi ^ 2 * c * ‖w - v‖ ^ 2) =
                  ∫ v : Point d, (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                  Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2) := by
                congr with v; rw [norm_sub_rev]
              rw [hsub_eq, integral_sub_right_eq_self
                (fun u : Point d => (Real.pi * c) ^ (Module.finrank ℝ (Point d) / 2 : ℝ) *
                  Real.exp (-Real.pi ^ 2 * c * ‖u‖ ^ 2)) w, hK_int c hc]
          _ = M := one_mul M
      · filter_upwards with w
        refine Filter.Tendsto.const_mul (g w) ?_
        have h := Real.tendsto_integral_gaussian_smul' (f := fun v => star (φ v)) (v := w)
          (conjSchwartz φ).integrable (conjSchwartz φ).continuous.continuousAt
        exact h
    have hzero_lim : ∫ w : Point d, g w * star (φ w) = 0 := by
      have h0 : Filter.Tendsto
          (fun c : ℝ => ∫ w : Point d, g w * (∫ v : Point d, K c (w - v) * star (φ v)))
          Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with c hc
          exact (hswap c hc).symm)
      exact tendsto_nhds_unique htend h0
    rw [L2.inner_def]
    have hae : (fun w : Point d => ⟪φ.toLp 2 volume w, hg2.toLp g w⟫_ℂ) =ᵐ[volume]
        fun w => g w * star (φ w) := by
      filter_upwards [φ.coeFn_toLp 2 volume, hg2.coeFn_toLp] with w hw1 hw2
      rw [hw1, hw2]
      simp
    rw [integral_congr_ae hae, hzero_lim]
  have hdense := SchwartzMap.denseRange_toLpCLM (E := Point d) (F := ℂ) (p := 2) (by norm_num)
    (μ := volume)
  have hmem_zero : ∀ y : State d, ⟪y, hg2.toLp g⟫_ℂ = 0 := by
    have hclosed : IsClosed {y : State d | ⟪y, hg2.toLp g⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    intro y
    exact hdense.induction_on y hclosed (fun φ => hortho_schwartz φ)
  have hg_zero : hg2.toLp g = 0 := inner_self_eq_zero.mp (hmem_zero (hg2.toLp g))
  have hae := hg2.coeFn_toLp
  rw [hg_zero] at hae
  exact hae.symm.trans (Lp.coeFn_zero ℂ 2 volume)

private lemma orthogonal_eq_bot_psi (d : ℕ) :
    (Submodule.span ℂ (Set.range (fun m : MultiIndex d => (psi m).toLp 2 volume)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hfo : ∀ m : MultiIndex d, ⟪(psi m).toLp 2 volume, f⟫_ℂ = 0 := fun m =>
    hf _ (Submodule.subset_span ⟨m, rfl⟩)
  let g : Point d → ℂ := fun x => gauss0 d x * f x
  have hg1 : Integrable g volume := by
    have h := integrable_exp_mul_gauss0_mul f 0
    refine h.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, gauss0_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), zero_mul, zero_sub, neg_mul, le_refl]
  have hg2 : MemLp g 2 volume := by
    refine (Lp.memLp f).mono
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, gauss0_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-Real.pi * ‖x‖ ^ 2) * ‖f x‖ ≤ 1 * ‖f x‖ := by
          gcongr; rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg ‖x‖]
      _ = ‖f x‖ := one_mul _
  have hgae : g =ᵐ[volume] 0 :=
    ae_eq_zero_of_fourier_eq_zero hg1 hg2 (fourier_gauss0_mul_eq_zero f hfo)
  have hfae : (f : Point d → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hgae] with x hx
    have hne : gauss0 d x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp hx).resolve_left hne
  exact Lp.ext_iff.mpr (hfae.trans (Lp.coeFn_zero ℂ 2 volume).symm)

/-! ### 5. Time-one identity and failure of off-diagonal `Lp` bounds -/

private lemma timeOne_eq_self {d : ℕ} (B : HilbertBasis (MultiIndex d) ℂ (State d))
    (f : State d) : timeOne B f = f := by
  unfold timeOne
  have hphase : ∀ m : MultiIndex d,
      Complex.exp (Complex.I * (oscillatorEnergy m : ℂ)) = 1 := by
    intro m
    simp only [oscillatorEnergy]
    have : Complex.I * ((2 * Real.pi * (2 * ((∑ j, m j : ℕ) : ℝ) + (d : ℝ)) : ℝ) : ℂ) =
        (((2 * (∑ j, m j) + d : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  simp_rw [hphase, one_mul]
  exact (B.hasSum_repr f).tsum_eq

private lemma eLpNorm_gauss_scale {d : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (r : ℝ≥0∞) (hr1 : 1 ≤ r) (hr2 : r < ⊤) :
    eLpNorm (fun x : Point d => gauss0 d (lam • x)) r volume =
      ENNReal.ofReal (lam ^ (-(d : ℝ) / r.toReal)) * eLpNorm (⇑(gauss0 d)) r volume := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (by positivity) hr2.ne
  have hr_ne0 : r ≠ 0 := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne0 hr2.ne,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne0 hr2.ne]
  have hmeas : ∫⁻ x : Point d, ‖gauss0 d (lam • x)‖ₑ ^ r.toReal =
      ENNReal.ofReal |(lam ^ Module.finrank ℝ (Point d))⁻¹| *
        ∫⁻ x : Point d, ‖gauss0 d x‖ₑ ^ r.toReal := by
    calc ∫⁻ x : Point d, ‖gauss0 d (lam • x)‖ₑ ^ r.toReal
        = ∫⁻ y : Point d, ‖gauss0 d y‖ₑ ^ r.toReal ∂Measure.map (fun x : Point d => lam • x) volume :=
            (lintegral_map_equiv (fun y : Point d => ‖gauss0 d y‖ₑ ^ r.toReal)
              (Homeomorph.smul (isUnit_iff_ne_zero.2 hlam.ne').unit).toMeasurableEquiv).symm
      _ = ENNReal.ofReal |(lam ^ Module.finrank ℝ (Point d))⁻¹| *
            ∫⁻ x : Point d, ‖gauss0 d x‖ₑ ^ r.toReal := by
            simp only [Measure.map_addHaar_smul volume hlam.ne', lintegral_smul_measure]
            rfl
  rw [hmeas, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hlam d)),
    ENNReal.ofReal_rpow_of_nonneg (inv_pos.mpr (pow_pos hlam d)).le (by positivity)]
  congr 1
  rw [← Real.rpow_natCast lam d, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le]
  congr 1; ring

private lemma not_hasBound_of_timeOne_eq_self {d : ℕ} (hd : 0 < d)
    (B : HilbertBasis (MultiIndex d) ℂ (State d))
    (hT : ∀ f : State d, timeOne B f = f)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < ⊤) (hq1 : 1 ≤ q) (hq2 : q < ⊤) (hpq : p ≠ q) :
    ¬ hasBound B p q := by
  rintro ⟨C, hC⟩
  have hgauss_ne0 : ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ → 0 < eLpNorm (⇑(gauss0 d)) r volume := by
    intro r hr1 hr2
    rw [pos_iff_ne_zero, ne_eq, eLpNorm_eq_zero_iff (gauss0 d).continuous.aestronglyMeasurable
      (by positivity)]
    intro hae
    have := Measure.eq_of_ae_eq hae (gauss0 d).continuous continuous_const
    have h0 := congrFun this 0
    simp [gauss0_apply] at h0
  have hgauss_lt_top : ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ → eLpNorm (⇑(gauss0 d)) r volume < ⊤ :=
    fun r _ _ => ((gauss0 d).memLp r volume).eLpNorm_lt_top
  have hscale_bound : ∀ lam : ℝ, 0 < lam →
      lam ^ ((d : ℝ) * (1 / p.toReal - 1 / q.toReal)) ≤
        (C : ℝ) * (eLpNorm (⇑(gauss0 d)) p volume).toReal /
          (eLpNorm (⇑(gauss0 d)) q volume).toReal := by
    intro lam hlam
    let e : Point d ≃L[ℝ] Point d := ContinuousLinearEquiv.smulLeft (Units.mk0 lam hlam.ne')
    let φ : 𝓢(Point d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (gauss0 d)
    have hφ_eq : ⇑φ = fun x : Point d => gauss0 d (lam • x) := rfl
    have hb := hC φ
    rw [hT] at hb
    rw [eLpNorm_congr_ae (φ.coeFn_toLp 2 volume), hφ_eq,
      eLpNorm_gauss_scale lam hlam q hq1 hq2,
      eLpNorm_gauss_scale lam hlam p hp1 hp2] at hb
    have hnp_pos : 0 < (eLpNorm (⇑(gauss0 d)) p volume).toReal :=
      ENNReal.toReal_pos (hgauss_ne0 p hp1 hp2).ne' (hgauss_lt_top p hp1 hp2).ne
    have hnq_pos : 0 < (eLpNorm (⇑(gauss0 d)) q volume).toReal :=
      ENNReal.toReal_pos (hgauss_ne0 q hq1 hq2).ne' (hgauss_lt_top q hq1 hq2).ne
    have hb_real := ENNReal.toReal_mono (by
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgauss_lt_top p hp1 hp2).ne)) hb
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _),
      ENNReal.coe_toReal] at hb_real
    have hmul : lam ^ (-(d : ℝ) / q.toReal) / lam ^ (-(d : ℝ) / p.toReal) ≤
        (C : ℝ) * (eLpNorm (⇑(gauss0 d)) p volume).toReal /
          (eLpNorm (⇑(gauss0 d)) q volume).toReal := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlam _) hnq_pos]
      linarith
    have hdiv : lam ^ (-(d : ℝ) / q.toReal) / lam ^ (-(d : ℝ) / p.toReal) =
        lam ^ ((d : ℝ) * (1 / p.toReal - 1 / q.toReal)) := by
      rw [← Real.rpow_sub hlam]
      congr 1; ring
    linarith [hdiv ▸ hmul]
  let α : ℝ := (d : ℝ) * (1 / p.toReal - 1 / q.toReal)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp2.ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (by positivity) hq2.ne
  have hα_ne : α ≠ 0 := by
    apply mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
    intro h0
    have heq : p.toReal = q.toReal := by
      field_simp [hp_pos.ne', hq_pos.ne'] at h0
      linarith
    exact hpq ((ENNReal.toReal_eq_toReal_iff' hp2.ne hq2.ne).mp heq)
  let K : ℝ := (C : ℝ) * (eLpNorm (⇑(gauss0 d)) p volume).toReal /
    (eLpNorm (⇑(gauss0 d)) q volume).toReal
  let lam : ℝ := (max K 1 + 1) ^ α⁻¹
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
  have hval : lam ^ α = max K 1 + 1 := by
    simp only [lam]
    rw [← Real.rpow_mul (by positivity : 0 ≤ max K 1 + 1), inv_mul_cancel₀ hα_ne, Real.rpow_one]
  have hcontra := hscale_bound lam hlam_pos
  linarith [le_max_left K 1, hval]

end

end OMA.P_mo_483867

theorem OMA.solution : type_of% @OMA.S_mo_483867.main := by
  intro d hd
  let B : HilbertBasis (MultiIndex d) ℂ (State d) :=
    HilbertBasis.mkOfOrthogonalEqBot (OMA.P_mo_483867.orthonormal_psi d)
      (OMA.P_mo_483867.orthogonal_eq_bot_psi d)
  have hB : ∀ m : MultiIndex d, (OMA.P_mo_483867.psi m).toLp 2 MeasureTheory.volume = B m := by
    intro m
    exact (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
      (OMA.P_mo_483867.orthonormal_psi d)
      (OMA.P_mo_483867.orthogonal_eq_bot_psi d)) m).symm
  have hT : ∀ f : State d, timeOne B f = f := OMA.P_mo_483867.timeOne_eq_self B
  refine ⟨B, OMA.P_mo_483867.psi, hB, OMA.P_mo_483867.psi_eigen, hT, ?_⟩
  intro p q hp1 hp2 hq1 hq2 hpq
  exact OMA.P_mo_483867.not_hasBound_of_timeOne_eq_self hd B hT hp1 hp2 hq1 hq2 hpq
