-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_227611
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open OMA.S_mo_227611 MeasureTheory Filter Topology Set Metric Complex Real
open scoped ContDiff InnerProductSpace FourierTransform Classical SchwartzMap

noncomputable section

namespace MO227611

/-! ### Part 0: Generic Normed-Space Helpers (Avoiding `WithLp` Diamonds) -/

lemma hasCompactSupport_smul_normed {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space d → ℂ} {T : Space d → E} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x • T x) :=
  hf.smul_right

lemma continuous_smul_normed {X : Type*} [TopologicalSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X → ℂ} {T : X → E}
    (hf : Continuous f) (hT : Continuous T) : Continuous (fun x => f x • T x) :=
  hf.smul hT

lemma continuous_const_smul_normed {X : Type*} [TopologicalSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℝ) {T : X → E} (hT : Continuous T) :
    Continuous (fun x => c • T x) :=
  hT.const_smul c

lemma continuous_comp_prodMk_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} (hf : Continuous (Function.uncurry f)) (y : Y) :
    Continuous (fun x => f x y) :=
  hf.comp (continuous_id.prodMk continuous_const)

lemma integrable_of_continuous_norm_le_normed {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space d → E} {g : Space d → ℝ}
    (hf : Continuous f) (hg : Integrable g volume) (hle : ∀ x, ‖f x‖ ≤ g x) :
    Integrable f volume :=
  hg.mono' hf.aestronglyMeasurable (Eventually.of_forall hle)

lemma integral_comp_comm_of_norm_eq {d : ℕ} {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (f : G →ₗ[ℝ] H) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (g : Space d → G) :
    f (∫ ξ : Space d, g ξ) = ∫ ξ : Space d, f (g ξ) := by
  let L : G →ₗᵢ[ℝ] H := ⟨f, hnorm⟩
  exact (L.integral_comp_comm g).symm

lemma integrable_smul_normed {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space d → ℂ} {T : Space d → E}
    (hf : Continuous f) (hT : Continuous T) (hsupp : HasCompactSupport f) :
    Integrable (fun x => f x • T x) volume :=
  (hf.smul hT).integrable_of_hasCompactSupport hsupp.smul_right

lemma integrable_smul_left_normed {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space d → ℂ} {T : Space d → E}
    (hf : Continuous f) (hT : Continuous T) (hsupp : HasCompactSupport T) :
    Integrable (fun x => f x • T x) volume :=
  (hf.smul hT).integrable_of_hasCompactSupport hsupp.smul_left

lemma integral_apply_normed {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : Space d → (E →L[ℂ] F)} (hT : Integrable T volume) (v : E) :
    (∫ x : Space d, T x) v = ∫ x : Space d, T x v := by
  let appL : (E →L[ℂ] F) →L[ℝ] F := (ContinuousLinearMap.apply ℂ F v).restrictScalars ℝ
  exact (appL.integral_comp_comm hT).symm

lemma continuous_clm_apply {r : ℕ} :
    Continuous (fun z : (Fiber r →L[ℂ] Fiber r) × Fiber r => z.1 z.2) :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Fiber r) (F := Fiber r)).continuous

lemma euclideanSpace_basis_decomp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : EuclideanSpace 𝕜 (Fin n)) :
    v = ∑ i : Fin n, (⟪EuclideanSpace.single i (1 : 𝕜), v⟫_𝕜) •
      EuclideanSpace.single i (1 : 𝕜) := by
  have h := ((EuclideanSpace.basisFun (Fin n) 𝕜).sum_repr' v).symm
  simpa [EuclideanSpace.basisFun_apply] using h

/-! ### Part 1: Elementary Inequalities, Weight & Sobolev Helpers -/

lemma one_add_norm_pos {d : ℕ} (x : Space d) : 0 < 1 + ‖x‖ := by
  positivity

lemma one_le_one_add_norm {d : ℕ} (x : Space d) : (1 : ℝ) ≤ 1 + ‖x‖ := by
  linarith [norm_nonneg x]

lemma continuous_one_add_norm_rpow {d : ℕ} (r : ℝ) :
    Continuous (fun ξ : Space d => (1 + ‖ξ‖) ^ r) :=
  (continuous_const.add continuous_norm).rpow_const fun ξ => Or.inl (one_add_norm_pos ξ).ne'

lemma peetre_le {d : ℕ} (x y : Space d) :
    1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
  have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    simpa [add_sub_cancel] using norm_add_le y (x - y)
  have h2 : 0 ≤ ‖y‖ * ‖x - y‖ := by positivity
  nlinarith

lemma peetre_sub_le {d : ℕ} (x y : Space d) :
    1 + ‖x - y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h2 : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  nlinarith

lemma one_add_norm_sub_rpow_le {d : ℕ} (m : ℝ) (ξ τ : Space d) :
    (1 + ‖ξ - τ‖) ^ m ≤ (1 + ‖ξ‖) ^ |m| * (1 + ‖τ‖) ^ |m| := by
  by_cases hm : 0 ≤ m
  · rw [abs_of_nonneg hm]
    calc (1 + ‖ξ - τ‖) ^ m
        ≤ ((1 + ‖ξ‖) * (1 + ‖τ‖)) ^ m :=
          Real.rpow_le_rpow (one_add_norm_pos _).le (peetre_sub_le ξ τ) hm
      _ = (1 + ‖ξ‖) ^ m * (1 + ‖τ‖) ^ m :=
          Real.mul_rpow (one_add_norm_pos _).le (one_add_norm_pos _).le
  · have hm' : m < 0 := lt_of_not_ge hm
    rw [abs_of_neg hm']
    have h1 : (1 + ‖ξ - τ‖) ^ m ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_norm _) hm'.le
    have h2 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (-m) :=
      Real.one_le_rpow (one_le_one_add_norm _) (by linarith)
    have h3 : (1 : ℝ) ≤ (1 + ‖τ‖) ^ (-m) :=
      Real.one_le_rpow (one_le_one_add_norm _) (by linarith)
    nlinarith

lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (1 + a) ^ N ≤ 2 ^ N * (1 + a ^ N) := by
  have h1 : 1 + a ≤ 2 * max 1 a := by
    rcases le_total 1 a with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (1 + a) ^ N
      ≤ (2 * max 1 a) ^ N := pow_le_pow_left₀ (by positivity) h1 N
    _ = 2 ^ N * (max 1 a) ^ N := mul_pow 2 (max 1 a) N
    _ ≤ 2 ^ N * (1 + a ^ N) := by
        gcongr
        rcases le_total 1 a with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ha N]

lemma integrable_one_add_norm_neg (d : ℕ) {r : ℝ} (hr : (d : ℝ) < r) :
    Integrable (fun ξ : Space d => (1 + ‖ξ‖) ^ (-r)) volume := by
  apply integrable_one_add_norm
  simpa [finrank_euclideanSpace_fin] using hr

lemma memLp_one_add_norm_neg_two (d : ℕ) :
    MemLp (fun ξ : Space d => (1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : Space d => (1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) volume :=
    (continuous_one_add_norm_rpow _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hint : Integrable (fun ξ : Space d => (1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) volume :=
    integrable_one_add_norm_neg d (by linarith)
  refine hint.mono' (hmeas.pow 2) (Eventually.of_forall fun ξ => ?_)
  have hpos : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← Real.rpow_add hpos]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (by linarith)

lemma aestronglyMeasurable_of_weighted {d r : ℕ} {s : ℝ} {uHat : Space d → Fiber r}
    (hu : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume) :
    AEStronglyMeasurable uHat volume := by
  have h1 : AEStronglyMeasurable
      (fun ξ : Space d => ((1 + ‖ξ‖) ^ (-s)) • (((1 + ‖ξ‖) ^ s) • uHat ξ)) volume :=
    (continuous_one_add_norm_rpow (-s)).aestronglyMeasurable.smul hu.aestronglyMeasurable
  refine h1.congr (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_smul, ← Real.rpow_add (one_add_norm_pos ξ), neg_add_cancel, Real.rpow_zero, one_smul]

lemma integrable_of_le_rpow_mul_uHat {d r : ℕ} {E : Type*} [NormedAddCommGroup E]
    {s α : ℝ} {uHat : Space d → Fiber r}
    (hu : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume)
    {f : Space d → E} (hfm : AEStronglyMeasurable f volume)
    (hα : α ≤ s - (d + 1 : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ξ, ‖f ξ‖ ≤ C * (1 + ‖ξ‖) ^ α * ‖uHat ξ‖) :
    Integrable f volume := by
  have hg1 : MemLp (fun ξ : Space d => (1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) 2 volume :=
    memLp_one_add_norm_neg_two d
  have hg2 : MemLp (fun ξ : Space d => ‖((1 + ‖ξ‖) ^ s) • uHat ξ‖) 2 volume := hu.norm
  have hprod : Integrable
      (fun ξ : Space d => C * ((1 + ‖ξ‖) ^ (-(d + 1 : ℝ)) * ‖((1 + ‖ξ‖) ^ s) • uHat ξ‖)) volume := by
    have hsq : Integrable
        (fun ξ : Space d => C * (((1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) ^ 2 +
          ‖((1 + ‖ξ‖) ^ s) • uHat ξ‖ ^ 2)) volume :=
      (hg1.integrable_sq.add hg2.integrable_sq).const_mul C
    refine hsq.mono' ((hg1.aestronglyMeasurable.mul hg2.aestronglyMeasurable).const_mul C)
      (Eventually.of_forall fun ξ => ?_)
    have hpos1 : 0 ≤ (1 + ‖ξ‖) ^ (-(d + 1 : ℝ)) := Real.rpow_nonneg (one_add_norm_pos ξ).le _
    have hpos2 : 0 ≤ ‖((1 + ‖ξ‖) ^ s) • uHat ξ‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (1 + ‖ξ‖) ^ (-(d + 1 : ℝ)) * ‖((1 + ‖ξ‖) ^ s) • uHat ξ‖ ≤
        ((1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) ^ 2 + ‖((1 + ‖ξ‖) ^ s) • uHat ξ‖ ^ 2 := by
      nlinarith [sq_nonneg ((1 + ‖ξ‖) ^ (-(d + 1 : ℝ)) - ‖((1 + ‖ξ‖) ^ s) • uHat ξ‖)]
    exact mul_le_mul_of_nonneg_left hle hC
  refine hprod.mono' hfm (Eventually.of_forall fun ξ => ?_)
  refine (hbound ξ).trans ?_
  have hpos : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le s)]
  have hmul : (1 + ‖ξ‖) ^ (-(d + 1 : ℝ)) * ((1 + ‖ξ‖) ^ s * ‖uHat ξ‖) =
      (1 + ‖ξ‖) ^ (s - (d + 1 : ℝ)) * ‖uHat ξ‖ := by
    rw [← mul_assoc, ← Real.rpow_add hpos]
    congr 2; ring
  rw [hmul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) hα) (norm_nonneg _)) hC

lemma memLp_weighted_of_rapid_decay {d r : ℕ} {f : Space d → Fiber r} (s : ℝ)
    (hfm : AEStronglyMeasurable f volume)
    (hdec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖f ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(N : ℝ))) :
    MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • f ξ) 2 volume := by
  obtain ⟨N, hN⟩ := exists_nat_gt (s + (d + 1 : ℝ))
  obtain ⟨C, hC0, hC⟩ := hdec N
  have hdom : MemLp (fun ξ : Space d => C * (1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) 2 volume :=
    (memLp_one_add_norm_neg_two d).const_mul C
  refine hdom.mono' ((continuous_one_add_norm_rpow s).aestronglyMeasurable.smul hfm)
    (Eventually.of_forall fun ξ => ?_)
  have hpos : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le s)]
  calc (1 + ‖ξ‖) ^ s * ‖f ξ‖
      ≤ (1 + ‖ξ‖) ^ s * (C * (1 + ‖ξ‖) ^ (-(N : ℝ))) := by gcongr; exact hC ξ
    _ = C * (1 + ‖ξ‖) ^ (s - (N : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hpos, sub_eq_add_neg]
    _ ≤ C * (1 + ‖ξ‖) ^ (-(d + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (by linarith)) hC0

/-! ### Part 2: Smoothness & Differentiation Under the Integral Sign -/

lemma contDiff_cexp_I_inner {d : ℕ} (ξ : Space d) :
    ContDiff ℝ ∞ (fun x : Space d => Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) := by
  have hL : ContDiff ℝ ∞ (fun x : Space d => Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((innerSL ℝ).flip ξ).contDiff)
  exact Complex.contDiff_exp.comp hL

lemma iteratedFDeriv_cexp_I_inner_apply {d : ℕ} (ξ : Space d) :
    ∀ (k : ℕ) (x : Space d) (v : Fin k → Space d),
      iteratedFDeriv ℝ k (fun y : Space d => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x v =
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * ∏ j : Fin k, (Complex.I * (⟪v j, ξ⟫_ℝ : ℂ)) := by
  intro k
  induction k with
  | zero =>
    intro x v
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro x v
    rw [iteratedFDeriv_succ_apply_left]
    let Lr : Space d →L[ℝ] ℝ := (innerSL ℝ).flip ξ
    have hLr : ∀ w : Space d, Lr w = ⟪w, ξ⟫_ℝ := fun w => by
      rw [ContinuousLinearMap.flip_apply, innerSL_apply_apply]
    let Lc : Space d →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp Lr)
    have hLc : ∀ w : Space d, Lc w = Complex.I * (⟪w, ξ⟫_ℝ : ℂ) := fun w => by
      simp [Lc, hLr]
    let M : Space d [×k]→L[ℝ] ℂ :=
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (Complex.I ^ k)).compContinuousLinearMap
        (fun _ => Lr)
    have hfun : iteratedFDeriv ℝ k (fun y : Space d => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) =
        fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • M := by
      ext y w
      simp only [ih y w, M, smul_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, hLr]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Complex.real_smul]
      push_cast
      ring
    rw [hfun]
    have hderiv : HasFDerivAt (fun y : Space d => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)))
        ((Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • Lc) x := by
      have h1 : HasFDerivAt (fun y : Space d => Lc y) Lc x := Lc.hasFDerivAt
      have h2 : HasFDerivAt Complex.exp
          ((Complex.exp (Lc x)) • ContinuousLinearMap.id ℝ ℂ) (Lc x) := by
        have hexp := (Complex.hasDerivAt_exp (Lc x)).hasFDerivAt.restrictScalars ℝ
        have heq_clm : ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (Lc x))) =
            (Complex.exp (Lc x)) • ContinuousLinearMap.id ℝ ℂ := by
          ext z
          simp [smul_eq_mul, mul_comm]
        rwa [heq_clm] at hexp
      have h3 := h2.comp x h1
      have hfun_eq : Complex.exp ∘ (fun y : Space d => Lc y) =
          fun y : Space d => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) :=
        funext fun y => by simp [hLc]
      have hclm_eq : ((Complex.exp (Lc x)) • ContinuousLinearMap.id ℝ ℂ).comp Lc =
          (Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • Lc := by
        ext w
        simp [hLc]
      rwa [hfun_eq, hclm_eq] at h3
    have hsmul := hderiv.smul_const M
    rw [hsmul.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, M,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, hLc, hLr, Fin.prod_univ_succ,
      Fin.tail_def, Complex.real_smul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring

lemma norm_iteratedFDeriv_cexp_I_inner_le {d : ℕ} (ξ : Space d) (k : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ k (fun y : Space d => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖ ≤
      ‖ξ‖ ^ k := by
  refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (norm_nonneg ξ) k) fun v => ?_
  rw [iteratedFDeriv_cexp_I_inner_apply]
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_prod]
  calc ∏ j : Fin k, ‖Complex.I * (⟪v j, ξ⟫_ℝ : ℂ)‖
      = ∏ j : Fin k, ‖⟪v j, ξ⟫_ℝ‖ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    _ ≤ ∏ j : Fin k, (‖v j‖ * ‖ξ‖) := by
        refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
        exact norm_inner_le_norm (v j) ξ
    _ = ‖ξ‖ ^ k * ∏ j : Fin k, ‖v j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

lemma iteratedFDeriv_fst_eq_comp_inl {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space d → Space d → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a : ℕ) (x ξ : Space d) :
    iteratedFDeriv ℝ a (fun y => f y ξ) x =
      (iteratedFDeriv ℝ a (Function.uncurry f) (x, ξ)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ (Space d) (Space d)) := by
  have heq : (fun y : Space d => f y ξ) =
      (fun z : Space d × Space d => Function.uncurry f (z + (0, ξ))) ∘
        (ContinuousLinearMap.inl ℝ (Space d) (Space d)) := by
    ext y; simp
  rw [heq]
  have h1 : ContDiff ℝ ∞ (fun z : Space d × Space d => Function.uncurry f (z + (0, ξ))) :=
    hf.comp (contDiff_id.add contDiff_const)
  have h2 := (ContinuousLinearMap.inl ℝ (Space d) (Space d)).iteratedFDerivWithin_comp_right
    (f := fun z : Space d × Space d => Function.uncurry f (z + (0, ξ)))
    (s := Set.univ) (x := x) (i := a) (n := ∞)
    h1.contDiffOn uniqueDiffOn_univ (by simp [uniqueDiffOn_univ]) (Set.mem_univ _)
    (WithTop.coe_le_coe.mpr le_top)
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ, ContinuousLinearMap.inl_apply] at h2
  rw [h2, iteratedFDeriv_comp_add_right]
  simp

lemma contDiff_uncurry_iteratedFDeriv_fst {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space d → Space d → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a : ℕ) :
    ContDiff ℝ ∞ (fun p : Space d × Space d => iteratedFDeriv ℝ a (fun y => f y p.2) p.1) := by
  have hinl_norm : ‖ContinuousLinearMap.inl ℝ (Space d) (Space d)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [Prod.norm_def]
  let compL : (Space d × Space d [×a]→L[ℝ] E) →L[ℝ] (Space d [×a]→L[ℝ] E) :=
    LinearMap.mkContinuous
      { toFun := fun M => M.compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ (Space d) (Space d))
        map_add' := fun M₁ M₂ => by ext v; simp
        map_smul' := fun c M => by ext v; simp }
      1
      (fun M => by
        rw [one_mul]
        refine (M.norm_compContinuousLinearMap_le _).trans ?_
        have hle : ∏ _ : Fin a, ‖ContinuousLinearMap.inl ℝ (Space d) (Space d)‖ ≤ 1 :=
          Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hinl_norm)
        nlinarith [norm_nonneg M])
  have heq : (fun p : Space d × Space d => iteratedFDeriv ℝ a (fun y => f y p.2) p.1) =
      compL ∘ (iteratedFDeriv ℝ a (Function.uncurry f)) := by
    ext ⟨x, ξ⟩ v
    simp [compL, iteratedFDeriv_fst_eq_comp_inl hf a x ξ]
  rw [heq]
  have hmn : (∞ : WithTop ℕ∞) + (a : ℕ) ≤ ∞ := by
    rw [← WithTop.coe_natCast, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by simp)
  exact compL.contDiff.comp (hf.iteratedFDeriv_right hmn)

lemma aestronglyMeasurable_fderiv_of_differentiable {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Space d → Space d → E}
    (hG_diff : ∀ ξ x, DifferentiableAt ℝ (fun y => G y ξ) x)
    (hG_meas : ∀ x, AEStronglyMeasurable (fun ξ => G x ξ) volume) (x : Space d) :
    AEStronglyMeasurable (fun ξ => fderiv ℝ (fun y => G y ξ) x) volume := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i (1 : ℝ)
  have hrecon : ∀ L : Space d →L[ℝ] E,
      L = ∑ i : Fin d, ((innerSL ℝ (e i)).smulRight (L (e i))) := by
    intro L
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    have hv : v = ∑ i : Fin d, (⟪e i, v⟫_ℝ) • e i := euclideanSpace_basis_decomp v
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  have hdir : ∀ i : Fin d,
      AEStronglyMeasurable (fun ξ => fderiv ℝ (fun y => G y ξ) x (e i)) volume := by
    intro i
    let seq : ℕ → Space d → E := fun n ξ =>
      ((n + 1 : ℝ)) • (G (x + ((n + 1 : ℝ)⁻¹) • e i) ξ - G x ξ)
    have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) volume := fun n =>
      ((hG_meas (x + ((n + 1 : ℝ)⁻¹) • e i)).sub (hG_meas x)).const_smul _
    have hlim : ∀ ξ, Tendsto (fun n => seq n ξ) atTop (𝓝 (fderiv ℝ (fun y => G y ξ) x (e i))) := by
      intro ξ
      have hfd : HasFDerivAt (fun y => G y ξ) (fderiv ℝ (fun y => G y ξ) x) (x + (0 : ℝ) • e i) := by
        simpa using (hG_diff ξ x).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => G (x + t • e i) ξ)
          (fderiv ℝ (fun y => G y ξ) x (e i)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
        exact hfd.comp_hasDerivAt (0 : ℝ) h1
      have hsl := hline.tendsto_slope_zero_right
      have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => Set.mem_Ioi.mpr (inv_pos.mpr (Nat.cast_add_one_pos n)))
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := hsl.comp hinv
      refine hcomp.congr fun n => ?_
      simp [seq, inv_inv]
    exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Eventually.of_forall hlim)
  have heq : (fun ξ => fderiv ℝ (fun y => G y ξ) x) =
      fun ξ => ∑ i : Fin d, ((innerSL ℝ (e i)).smulRight (fderiv ℝ (fun y => G y ξ) x (e i))) :=
    funext fun ξ => hrecon _
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
  let sr : E →L[ℝ] (Space d →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ (Space d) E (innerSL ℝ (e i))
  exact sr.continuous.comp_aestronglyMeasurable (hdir i)

lemma aestronglyMeasurable_iteratedFDeriv_of_contDiff {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space d → Space d → E}
    (hF_smooth : ∀ ξ, ContDiff ℝ ∞ (fun x => F x ξ))
    (hF_meas : ∀ x, AEStronglyMeasurable (fun ξ => F x ξ) volume) :
    ∀ k x, AEStronglyMeasurable (fun ξ => iteratedFDeriv ℝ k (fun y => F y ξ) x) volume := by
  intro k
  induction k with
  | zero =>
    intro x
    let e0 := (continuousMultilinearCurryFin0 ℝ (Space d) E).symm
    have heq : (fun ξ => iteratedFDeriv ℝ 0 (fun y => F y ξ) x) = fun ξ => e0 (F x ξ) := by
      ext ξ v; simp [e0, iteratedFDeriv_zero_apply]
    rw [heq]
    exact e0.continuous.comp_aestronglyMeasurable (hF_meas x)
  | succ k ih =>
    intro x
    let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Space d) E).symm
    have heq : (fun ξ => iteratedFDeriv ℝ (k + 1) (fun y => F y ξ) x) =
        fun ξ => eL (fderiv ℝ (fun z => iteratedFDeriv ℝ k (fun y => F y ξ) z) x) := by
      ext ξ v
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp [eL]
    rw [heq]
    have hdiff : ∀ ξ y, DifferentiableAt ℝ (fun z => iteratedFDeriv ℝ k (fun w => F w ξ) z) y :=
      fun ξ y => (hF_smooth ξ).differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y
    exact eL.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_of_differentiable hdiff ih x)

lemma contDiff_integral_of_dominated {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Space d → Space d → E}
    (hF_smooth : ∀ ξ, ContDiff ℝ ∞ (fun x => F x ξ))
    (hF_meas0 : ∀ x, AEStronglyMeasurable (fun ξ => F x ξ) volume)
    (hF_bound : ∀ k, ∃ g : Space d → ℝ, Integrable g volume ∧
      ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y => F y ξ) x‖ ≤ g ξ) :
    ContDiff ℝ ∞ (fun x => ∫ ξ, F x ξ) ∧
      ∀ k x, iteratedFDeriv ℝ k (fun y => ∫ ξ, F y ξ) x =
        ∫ ξ, iteratedFDeriv ℝ k (fun y => F y ξ) x := by
  have hF_meas := aestronglyMeasurable_iteratedFDeriv_of_contDiff hF_smooth hF_meas0
  have hiter : ∀ k : ℕ,
      (∀ x, iteratedFDeriv ℝ k (fun y => ∫ ξ, F y ξ) x =
        ∫ ξ, iteratedFDeriv ℝ k (fun y => F y ξ) x) ∧
      Differentiable ℝ (iteratedFDeriv ℝ k (fun y => ∫ ξ, F y ξ)) ∧
      Continuous (iteratedFDeriv ℝ k (fun y => ∫ ξ, F y ξ)) := by
    intro k
    induction k with
    | zero =>
      have h0 : ∀ x, iteratedFDeriv ℝ 0 (fun y => ∫ ξ, F y ξ) x =
          ∫ ξ, iteratedFDeriv ℝ 0 (fun y => F y ξ) x := by
        intro x
        let e0 := continuousMultilinearCurryFin0 ℝ (Space d) E
        have heq : ∀ (g : Space d → E), iteratedFDeriv ℝ 0 g x = e0.symm (g x) := fun g => by
          ext v; simp [e0, iteratedFDeriv_zero_apply]
        rw [heq]
        simp_rw [heq]
        exact (e0.symm.toLinearIsometry.integral_comp_comm (fun ξ => F x ξ)).symm
      have hdiff0 : Differentiable ℝ (iteratedFDeriv ℝ 0 (fun y => ∫ ξ, F y ξ)) := by
        intro x
        obtain ⟨g₀, hg₀_int, hg₀_bound⟩ := hF_bound 0
        obtain ⟨g₁, hg₁_int, hg₁_bound⟩ := hF_bound 1
        let eL' := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Space d) E
        have hF'_eq : ∀ y ξ, fderiv ℝ (fun z => iteratedFDeriv ℝ 0 (fun w => F w ξ) z) y =
            eL' (iteratedFDeriv ℝ 1 (fun w => F w ξ) y) := fun y ξ => by
          rw [iteratedFDeriv_succ_eq_comp_left]
          simp [eL']
        have hhas : HasFDerivAt (fun y => ∫ ξ, iteratedFDeriv ℝ 0 (fun w => F w ξ) y)
            (∫ ξ, eL' (iteratedFDeriv ℝ 1 (fun w => F w ξ) x)) x := by
          refine hasFDerivAt_integral_of_dominated_of_fderiv_le
            (F' := fun y ξ => eL' (iteratedFDeriv ℝ 1 (fun w => F w ξ) y))
            (s := Set.univ) Filter.univ_mem
            (Eventually.of_forall fun y => hF_meas 0 y)
            (hg₀_int.mono' (hF_meas 0 x) (Eventually.of_forall fun ξ => hg₀_bound x ξ))
            (eL'.continuous.comp_aestronglyMeasurable (hF_meas 1 x))
            (Eventually.of_forall fun ξ y _ => ?_) hg₁_int
            (Eventually.of_forall fun ξ y _ => ?_)
          · rw [eL'.norm_map]; exact hg₁_bound y ξ
          · rw [← hF'_eq y ξ]
            exact ((hF_smooth ξ).differentiable_iteratedFDeriv
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 0)) y).hasFDerivAt
        have heqfun : iteratedFDeriv ℝ 0 (fun y => ∫ ξ, F y ξ) =
            fun y => ∫ ξ, iteratedFDeriv ℝ 0 (fun w => F w ξ) y := funext h0
        rw [heqfun]
        exact hhas.differentiableAt
      exact ⟨h0, hdiff0, hdiff0.continuous⟩
    | succ k ih =>
      obtain ⟨h_eq_k, _, _⟩ := ih
      let eL' := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Space d) E
      have hF'_eq : ∀ y ξ, fderiv ℝ (fun z => iteratedFDeriv ℝ k (fun w => F w ξ) z) y =
          eL' (iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) y) := fun y ξ => by
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp [eL']
      obtain ⟨gk, hgk_int, hgk_bound⟩ := hF_bound k
      obtain ⟨gk1, hgk1_int, hgk1_bound⟩ := hF_bound (k + 1)
      obtain ⟨gk2, hgk2_int, hgk2_bound⟩ := hF_bound (k + 2)
      have h_eq_succ : ∀ x, iteratedFDeriv ℝ (k + 1) (fun y => ∫ ξ, F y ξ) x =
          ∫ ξ, iteratedFDeriv ℝ (k + 1) (fun y => F y ξ) x := by
        intro x
        have hhas : HasFDerivAt (fun y => ∫ ξ, iteratedFDeriv ℝ k (fun w => F w ξ) y)
            (∫ ξ, eL' (iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) x)) x := by
          refine hasFDerivAt_integral_of_dominated_of_fderiv_le
            (F' := fun y ξ => eL' (iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) y))
            (s := Set.univ) Filter.univ_mem
            (Eventually.of_forall fun y => hF_meas k y)
            (hgk_int.mono' (hF_meas k x) (Eventually.of_forall fun ξ => hgk_bound x ξ))
            (eL'.continuous.comp_aestronglyMeasurable (hF_meas (k + 1) x))
            (Eventually.of_forall fun ξ y _ => ?_) hgk1_int
            (Eventually.of_forall fun ξ y _ => ?_)
          · rw [eL'.norm_map]; exact hgk1_bound y ξ
          · rw [← hF'_eq y ξ]
            exact ((hF_smooth ξ).differentiable_iteratedFDeriv
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y).hasFDerivAt
        have heqfun : iteratedFDeriv ℝ k (fun y => ∫ ξ, F y ξ) =
            fun y => ∫ ξ, iteratedFDeriv ℝ k (fun w => F w ξ) y := funext h_eq_k
        have hfderiv_eq : fderiv ℝ (iteratedFDeriv ℝ k (fun y => ∫ ξ, F y ξ)) x =
            ∫ ξ, eL' (iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) x) := by
          rw [heqfun]; exact hhas.fderiv
        have hcomm : eL' (∫ ξ, iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) x) =
            ∫ ξ, eL' (iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) x) :=
          integral_comp_comm_of_norm_eq
            { toFun := fun M => eL' M
              map_add' := fun M₁ M₂ => by ext v w; simp [eL']
              map_smul' := fun c M => by ext v w; simp [eL'] }
            (fun M => eL'.norm_map M)
            (fun ξ => iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) x)
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfderiv_eq]
        change eL'.symm (∫ ξ, eL' (iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) x)) = _
        rw [← hcomm, eL'.symm_apply_apply]
      have h_diff_succ : Differentiable ℝ (iteratedFDeriv ℝ (k + 1) (fun y => ∫ ξ, F y ξ)) := by
        intro x
        let eL2 := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => Space d) E
        have hF''_eq : ∀ y ξ, fderiv ℝ (fun z => iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) z) y =
            eL2 (iteratedFDeriv ℝ (k + 2) (fun w => F w ξ) y) := fun y ξ => by
          rw [iteratedFDeriv_succ_eq_comp_left (n := k + 1)]
          simp [eL2]
        have hhas : HasFDerivAt (fun y => ∫ ξ, iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) y)
            (∫ ξ, eL2 (iteratedFDeriv ℝ (k + 2) (fun w => F w ξ) x)) x := by
          refine hasFDerivAt_integral_of_dominated_of_fderiv_le
            (F' := fun y ξ => eL2 (iteratedFDeriv ℝ (k + 2) (fun w => F w ξ) y))
            (s := Set.univ) Filter.univ_mem
            (Eventually.of_forall fun y => hF_meas (k + 1) y)
            (hgk1_int.mono' (hF_meas (k + 1) x) (Eventually.of_forall fun ξ => hgk1_bound x ξ))
            (eL2.continuous.comp_aestronglyMeasurable (hF_meas (k + 2) x))
            (Eventually.of_forall fun ξ y _ => ?_) hgk2_int
            (Eventually.of_forall fun ξ y _ => ?_)
          · rw [eL2.norm_map]; exact hgk2_bound y ξ
          · rw [← hF''_eq y ξ]
            exact ((hF_smooth ξ).differentiable_iteratedFDeriv
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k + 1))) y).hasFDerivAt
        have heqfun : iteratedFDeriv ℝ (k + 1) (fun y => ∫ ξ, F y ξ) =
            fun y => ∫ ξ, iteratedFDeriv ℝ (k + 1) (fun w => F w ξ) y := funext h_eq_succ
        rw [heqfun]
        exact hhas.differentiableAt
      exact ⟨h_eq_succ, h_diff_succ, h_diff_succ.continuous⟩
  refine ⟨?_, fun k x => (hiter k).1 x⟩
  rw [contDiff_iff_continuous_differentiable]
  exact ⟨fun m _ => (hiter m).2.2, fun m _ => (hiter m).2.1⟩

/-! ### Part 3: Rescaled Fourier Transform, Decay, Inversion, and Vanishing Moments -/

def stdFourier {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Space d → E) (ξ : Space d) : E :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2)) • 𝓕 f ((2 * Real.pi)⁻¹ • ξ)

lemma fourier_inv_two_pi_smul_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Space d → E) (ξ : Space d) :
    𝓕 f ((2 * Real.pi)⁻¹ • ξ) =
      ∫ y : Space d, Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • f y := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  congr 2
  rw [inner_smul_right]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hr : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪y, ξ⟫_ℝ) = -⟪y, ξ⟫_ℝ := by
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, neg_mul, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hr]
  push_cast
  ring

lemma fourierInv_inv_two_pi_smul_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Space d → E) (ξ : Space d) :
    𝓕⁻ f ((2 * Real.pi)⁻¹ • ξ) =
      ∫ y : Space d, Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • f y := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  congr 2
  rw [inner_smul_right]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hr : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪y, ξ⟫_ℝ) = ⟪y, ξ⟫_ℝ := by
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hr]
  ring

lemma integral_comp_inv_two_pi_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space d → E) :
    ∫ ξ : Space d, f ((2 * Real.pi)⁻¹ • ξ) = ((2 * Real.pi) ^ d) • ∫ η : Space d, f η := by
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume) f (2 * Real.pi)⁻¹ (hR := hpi)]
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv]

lemma stdFourierInv_stdFourier {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : Space d → E} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (x : Space d) :
    ((2 * Real.pi) ^ (-(d : ℝ) / 2)) •
      ∫ ξ : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • stdFourier f ξ = f x := by
  let fS : 𝓢(Space d, E) := hf_supp.toSchwartzMap hf_smooth
  have hinv : 𝓕⁻ (𝓕 f) x = f x :=
    hf_smooth.continuous.fourierInv_fourier_eq fS.integrable (𝓕 fS).integrable |> fun h =>
      congr_fun h x
  have h1 : ∀ ξ : Space d,
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • stdFourier f ξ =
        ((2 * Real.pi) ^ (-(d : ℝ) / 2)) •
          (Complex.exp ((↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • ξ, x⟫_ℝ)) * Complex.I) •
            𝓕 f ((2 * Real.pi)⁻¹ • ξ)) := by
    intro ξ
    simp only [stdFourier, smul_comm (Complex.exp _) ((2 * Real.pi) ^ (-(d : ℝ) / 2))]
    congr 2
    rw [inner_smul_left, conj_trivial]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hr : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ξ, x⟫_ℝ) = ⟪ξ, x⟫_ℝ := by
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    rw [hr, real_inner_comm]
    rw [mul_comm]
  simp_rw [h1, integral_smul]
  rw [integral_comp_inv_two_pi_smul
    (fun η : Space d => Complex.exp ((↑(2 * Real.pi * ⟪η, x⟫_ℝ)) * Complex.I) • 𝓕 f η)]
  rw [smul_smul, smul_smul]
  have hcoeff : (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ d = 1 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add hpi, ← Real.rpow_add hpi]
    have hexp : -(d : ℝ) / 2 + -(d : ℝ) / 2 + (d : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hcoeff, one_smul, ← Real.fourierInv_eq' (𝓕 f) x, hinv]

lemma norm_integral_cexp_I_inner_smul_le {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : Space d → E} (hF_smooth : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (N : ℕ) (ξ : Space d) :
    (1 + ‖ξ‖) ^ N * ‖∫ x : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • F x‖ ≤
      2 ^ (N + 1) * (4 * Real.pi) ^ N *
        ∑ j ∈ Finset.range (N + 1), ∫ x : Space d, ‖iteratedFDeriv ℝ j F x‖ := by
  have heq : ∫ x : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • F x =
      𝓕 F (-(2 * Real.pi)⁻¹ • ξ) := by
    rw [← fourierInv_inv_two_pi_smul_eq, Real.fourierInv_eq_fourier_neg, neg_smul]
  rw [heq]
  have h'f : ∀ (k n : ℕ), k ≤ (0 : ℕ∞) → n ≤ (⊤ : ℕ∞) →
      Integrable (fun v : Space d => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖) volume := by
    intro k n _ _
    have hcont : Continuous (fun v : Space d => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖) :=
      (continuous_norm.pow k).mul
        ((hF_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm)
    have hsupp : HasCompactSupport (fun v : Space d => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖) :=
      (hF_supp.iteratedFDeriv _).norm.mul_left
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hpow := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (0 : ℕ∞)) (N := (⊤ : ℕ∞))
    (hF_smooth.of_le (by simp)) h'f (k := 0) (n := N) le_rfl le_top (-(2 * Real.pi)⁻¹ • ξ)
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, norm_iteratedFDeriv_zero,
    Finset.range_one, Finset.singleton_product, Finset.sum_map, Function.Embedding.coeFn_mk] at hpow
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_w : ‖-(2 * Real.pi)⁻¹ • ξ‖ = (2 * Real.pi)⁻¹ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hpi_pos)]
  rw [hnorm_w, mul_pow, inv_pow] at hpow
  have hξN : ‖ξ‖ ^ N * ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖ ≤
      (4 * Real.pi) ^ N * ∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖ := by
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hpi_pos.le N)
    have hcancel : (2 * Real.pi) ^ N * (((2 * Real.pi) ^ N)⁻¹ * ‖ξ‖ ^ N *
        ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖) = ‖ξ‖ ^ N * ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖ := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hpi_pos.ne'), one_mul]
    rw [hcancel] at hmul
    refine hmul.trans_eq ?_
    rw [← mul_assoc, ← mul_pow]
    congr 2; ring
  have h0 : ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖ ≤
      ∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖ := by
    have hle0 : ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖ ≤ ∫ v : Space d, ‖iteratedFDeriv ℝ 0 F v‖ := by
      rw [Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [norm_iteratedFDeriv_zero]
    have hmem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    exact hle0.trans (Finset.single_le_sum (f := fun j => ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖)
      (fun j _ => integral_nonneg fun _ => norm_nonneg _) hmem)
  have h1le : (1 : ℝ) ≤ (4 * Real.pi) ^ N := by
    apply one_le_pow₀
    linarith [Real.one_le_pi_div_two]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖ :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun _ => norm_nonneg _
  calc (1 + ‖ξ‖) ^ N * ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖
      ≤ (2 ^ N * (1 + ‖ξ‖ ^ N)) * ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖ :=
        mul_le_mul_of_nonneg_right (one_add_pow_le (norm_nonneg ξ) N) (norm_nonneg _)
    _ = 2 ^ N * (‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖ + ‖ξ‖ ^ N * ‖𝓕 F (-(2 * Real.pi)⁻¹ • ξ)‖) := by ring
    _ ≤ 2 ^ N * ((∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖) +
          (4 * Real.pi) ^ N * ∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖) := by
        gcongr
    _ ≤ 2 ^ N * ((4 * Real.pi) ^ N * (∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖) +
          (4 * Real.pi) ^ N * ∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖) := by
        gcongr
        exact le_mul_of_one_le_left hsum_nonneg h1le
    _ = 2 ^ (N + 1) * (4 * Real.pi) ^ N *
          ∑ j ∈ Finset.range (N + 1), ∫ v : Space d, ‖iteratedFDeriv ℝ j F v‖ := by
        rw [pow_succ]; ring

lemma stdFourier_rapid_decay {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : Space d → E} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space d, ‖stdFourier f ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(N : ℝ)) := by
  let C0 := (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    (2 ^ (N + 1) * (4 * Real.pi) ^ N *
      ∑ j ∈ Finset.range (N + 1), ∫ x : Space d, ‖iteratedFDeriv ℝ j f x‖)
  refine ⟨C0, by
    refine mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun _ => norm_nonneg _, fun ξ => ?_⟩
  have hbound := norm_integral_cexp_I_inner_smul_le hf_smooth hf_supp N (-ξ)
  have hneg : ∫ x : Space d, Complex.exp (Complex.I * (⟪x, -ξ⟫_ℝ : ℂ)) • f x =
      𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
    rw [fourier_inv_two_pi_smul_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    congr 2
    rw [inner_neg_right]
    push_cast; ring
  rw [hneg, norm_neg] at hbound
  have hnorm_std : ‖stdFourier f ξ‖ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖𝓕 f ((2 * Real.pi)⁻¹ • ξ)‖ := by
    rw [stdFourier, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [hnorm_std]
  have hpos : 0 < (1 + ‖ξ‖) ^ N := pow_pos (one_add_norm_pos ξ) N
  rw [Real.rpow_neg (one_add_norm_pos ξ).le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ hpos, mul_comm, ← mul_assoc]
  have hmul := mul_le_mul_of_nonneg_left hbound
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (-(d : ℝ) / 2))
  simpa only [C0, mul_assoc, mul_left_comm] using hmul

/-! ### Part 3b: Bump Kernel and Vanishing Moments -/

def bumpChi {d : ℕ} (R : ℝ) (hR : 0 < R) : Space d → ℂ :=
  let b : ContDiffBump (0 : Space d) := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  fun z => (b z : ℂ)

def bumpKernel {d : ℕ} (R : ℝ) (hR : 0 < R) (τ : Space d) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℝ))) • 𝓕 (bumpChi R hR) ((2 * Real.pi)⁻¹ • τ)

lemma bumpChi_smooth {d : ℕ} (R : ℝ) (hR : 0 < R) : ContDiff ℝ ∞ (bumpChi (d := d) R hR) := by
  let b : ContDiffBump (0 : Space d) := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  exact Complex.ofRealCLM.contDiff.comp b.contDiff

lemma bumpChi_hasCompactSupport {d : ℕ} (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (bumpChi (d := d) R hR) := by
  let b : ContDiffBump (0 : Space d) := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  exact b.hasCompactSupport.comp_left Complex.ofReal_zero

lemma bumpChi_tsupport_subset {d : ℕ} (R : ℝ) (hR : 0 < R) :
    tsupport (bumpChi (d := d) R hR) ⊆ ball (0 : Space d) R := by
  let b : ContDiffBump (0 : Space d) := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  have h1 : tsupport (bumpChi (d := d) R hR) ⊆ tsupport b :=
    tsupport_comp_subset Complex.ofReal_zero b
  refine h1.trans ?_
  rw [b.tsupport_eq]
  exact Metric.closedBall_subset_ball (by change 3 * R / 4 < R; linarith)

lemma bumpChi_eventuallyEq_one {d : ℕ} (R : ℝ) (hR : 0 < R) :
    bumpChi (d := d) R hR =ᶠ[𝓝 (0 : Space d)] 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  filter_upwards [b.eventuallyEq_one] with z hz
  simp [bumpChi, b, hz]

lemma bumpKernel_continuous {d : ℕ} (R : ℝ) (hR : 0 < R) :
    Continuous (bumpKernel (d := d) R hR) := by
  let χS : 𝓢(Space d, ℂ) := (bumpChi_hasCompactSupport R hR).toSchwartzMap (bumpChi_smooth R hR)
  have hcont : Continuous (𝓕 (bumpChi (d := d) R hR)) := (𝓕 χS).continuous
  exact (hcont.comp (continuous_const_smul (2 * Real.pi)⁻¹)).const_smul ((2 * Real.pi) ^ (-(d : ℝ)))

lemma bumpKernel_rapid_decay {d : ℕ} (R : ℝ) (hR : 0 < R) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : Space d, ‖bumpKernel (d := d) R hR τ‖ ≤ C * (1 + ‖τ‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := stdFourier_rapid_decay (bumpChi_smooth (d := d) R hR)
    (bumpChi_hasCompactSupport (d := d) R hR) N
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * C, by positivity, fun τ => ?_⟩
  have heq : bumpKernel (d := d) R hR τ =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2)) • stdFourier (bumpChi R hR) τ := by
    simp only [bumpKernel, stdFourier, smul_smul]
    congr 1
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [← Real.rpow_add hpi]
    congr 1; ring
  rw [heq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC τ) (Real.rpow_nonneg (by positivity) _)

lemma bumpKernel_integral_eq_one {d : ℕ} (R : ℝ) (hR : 0 < R) :
    ∫ τ : Space d, bumpKernel (d := d) R hR τ = 1 := by
  simp only [bumpKernel, integral_smul]
  rw [integral_comp_inv_two_pi_smul (𝓕 (bumpChi (d := d) R hR)), smul_smul]
  have hcoeff : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add hpi, neg_add_cancel, Real.rpow_zero]
  rw [hcoeff, one_smul]
  let χS : 𝓢(Space d, ℂ) := (bumpChi_hasCompactSupport R hR).toSchwartzMap (bumpChi_smooth R hR)
  have hinv := congr_fun ((bumpChi_smooth (d := d) R hR).continuous.fourierInv_fourier_eq
    χS.integrable (𝓕 χS).integrable) 0
  have h0 : ∫ η : Space d, 𝓕 (bumpChi (d := d) R hR) η = 𝓕⁻ (𝓕 (bumpChi (d := d) R hR)) 0 := by
    simp [Real.fourierInv_eq']
  rw [h0, hinv]
  exact (bumpChi_eventuallyEq_one R hR).eq_of_nhds

lemma bumpKernel_moment_scalar_eq_zero {d : ℕ} (R : ℝ) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Space d) :
    ∫ τ : Space d, (∏ j : Fin n, (⟪v j, τ⟫_ℝ : ℂ)) * bumpKernel (d := d) R hR τ = 0 := by
  let χS : 𝓢(Space d, ℂ) := (bumpChi_hasCompactSupport R hR).toSchwartzMap (bumpChi_smooth R hR)
  let gS : 𝓢(Space d, ℂ) := 𝓕 χS
  have hg_fourier : ∀ z : Space d, 𝓕 (gS : Space d → ℂ) z = bumpChi R hR (-z) := by
    intro z
    have hneg_eq : 𝓕 (gS : Space d → ℂ) z = 𝓕⁻ (gS : Space d → ℂ) (-z) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hneg_eq]
    exact congr_fun ((bumpChi_smooth (d := d) R hR).continuous.fourierInv_fourier_eq
      χS.integrable gS.integrable) (-z)
  have hev : 𝓕 (gS : Space d → ℂ) =ᶠ[𝓝 (0 : Space d)] fun _ => (1 : ℂ) := by
    have hcont : Tendsto (fun z : Space d => -z) (𝓝 (0 : Space d)) (𝓝 (0 : Space d)) := by
      simpa [neg_zero] using ((continuous_neg (G := Space d)).continuousAt (x := (0 : Space d))).tendsto
    have h1 := (bumpChi_eventuallyEq_one (d := d) R hR).comp_tendsto hcont
    filter_upwards [h1] with z hz
    simpa [hg_fourier z] using hz
  have hderiv0 : iteratedFDeriv ℝ n (𝓕 (gS : Space d → ℂ)) 0 = 0 := by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds]
    rw [iteratedFDeriv_const_of_ne (by omega : n ≠ 0) (1 : ℂ)]
    rfl
  have hiter := Real.iteratedFDeriv_fourier (f := (gS : Space d → ℂ)) (N := (⊤ : ℕ∞)) (n := n)
    (fun k _ => gS.integrable_pow_mul volume k) gS.continuous.aestronglyMeasurable le_top
  have h0_eval : (𝓕 (fun η : Space d =>
      VectorFourier.fourierPowSMulRight (innerSL ℝ) (gS : Space d → ℂ) η n) 0) v = 0 := by
    have := congr_arg (fun M : Space d [×n]→L[ℝ] ℂ => M v) (congr_fun hiter 0)
    rw [hderiv0] at this
    simpa using this.symm
  rw [Real.fourier_eq] at h0_eval
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h0_eval
  have hint_pow : Integrable (fun η : Space d =>
      VectorFourier.fourierPowSMulRight (innerSL ℝ) (gS : Space d → ℂ) η n) volume := by
    exact VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ)
      (gS.integrable_pow_mul volume n) gS.continuous.aestronglyMeasurable
  rw [ContinuousMultilinearMap.integral_apply hint_pow v] at h0_eval
  have hgS_eq : ∀ η : Space d, (gS : Space d → ℂ) η = 𝓕 (bumpChi (d := d) R hR) η := fun _ => rfl
  have hsimp : ∀ η : Space d,
      (VectorFourier.fourierPowSMulRight (innerSL ℝ) (gS : Space d → ℂ) η n) v =
        (-(2 * Real.pi * Complex.I)) ^ n *
          ((∏ j : Fin n, (⟪v j, η⟫_ℝ : ℂ)) * 𝓕 (bumpChi (d := d) R hR) η) := by
    intro η
    simp only [VectorFourier.fourierPowSMulRight_apply, smul_eq_mul, Complex.real_smul]
    have hprod : ((∏ i : Fin n, (innerSL ℝ η) (v i) : ℝ) : ℂ) = ∏ j : Fin n, (⟪v j, η⟫_ℝ : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      change (⟪η, v j⟫_ℝ : ℂ) = (⟪v j, η⟫_ℝ : ℂ)
      rw [real_inner_comm]
    rw [hprod, hgS_eq η]
  simp_rw [hsimp, integral_const_mul] at h0_eval
  have hnz : (-(2 * Real.pi * Complex.I)) ^ n ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eta : ∫ η : Space d,
      (∏ j : Fin n, (⟪v j, η⟫_ℝ : ℂ)) * 𝓕 (bumpChi (d := d) R hR) η = 0 :=
    (mul_eq_zero.mp h0_eval).resolve_left hnz
  have hscale : ∀ τ : Space d,
      (∏ j : Fin n, (⟪v j, τ⟫_ℝ : ℂ)) * bumpKernel (d := d) R hR τ =
        ((2 * Real.pi) ^ (n - (d : ℝ))) •
          ((∏ j : Fin n, (⟪v j, (2 * Real.pi)⁻¹ • τ⟫_ℝ : ℂ)) *
            𝓕 (bumpChi (d := d) R hR) ((2 * Real.pi)⁻¹ • τ)) := by
    intro τ
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hprod : ∏ j : Fin n, (⟪v j, τ⟫_ℝ : ℂ) =
        ((2 * Real.pi : ℝ) ^ n : ℝ) • ∏ j : Fin n, (⟪v j, (2 * Real.pi)⁻¹ • τ⟫_ℝ : ℂ) := by
      simp_rw [inner_smul_right, Complex.ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Complex.real_smul]
      push_cast
      have hpiC : ((2 : ℂ) * (Real.pi : ℂ)) ^ n ≠ 0 :=
        pow_ne_zero n (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ hpiC, one_mul]
    rw [hprod, bumpKernel, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_add (by positivity), sub_eq_add_neg]
  simp_rw [hscale, integral_smul]
  rw [integral_comp_inv_two_pi_smul
    (fun η : Space d => (∏ j : Fin n, (⟪v j, η⟫_ℝ : ℂ)) * 𝓕 (bumpChi (d := d) R hR) η),
    hint_eta, smul_zero, smul_zero]

lemma bumpKernel_moment_multilinear_eq_zero {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : ℝ) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n)
    (L : Space d [×n]→L[ℝ] E) :
    ∫ τ : Space d, bumpKernel (d := d) R hR τ • L (fun _ => -τ) = 0 := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i (1 : ℝ)
  have hdecomp : ∀ τ : Space d, -τ = ∑ i : Fin d, (-⟪e i, τ⟫_ℝ) • e i := by
    intro τ
    have h := euclideanSpace_basis_decomp (-τ)
    simpa [e, inner_neg_right] using h
  have hexpand : ∀ τ : Space d,
      bumpKernel (d := d) R hR τ • L (fun _ => -τ) =
        ∑ f : Fin n → Fin d,
          (((-1 : ℂ) ^ n * (∏ j : Fin n, (⟪e (f j), τ⟫_ℝ : ℂ)) *
            bumpKernel (d := d) R hR τ) • L (fun j => e (f j))) := by
    intro τ
    have hL : L (fun _ => -τ) =
        ∑ f : Fin n → Fin d, (∏ j : Fin n, (-⟪e (f j), τ⟫_ℝ)) • L (fun j => e (f j)) := by
      have h1 : (fun _ : Fin n => -τ) = fun _ => ∑ i ∈ (Finset.univ : Finset (Fin d)),
          (-⟪e i, τ⟫_ℝ) • e i :=
        funext fun _ => hdecomp τ
      rw [h1]
      change L.toMultilinearMap (fun _ => ∑ i ∈ (Finset.univ : Finset (Fin d)),
          (-⟪e i, τ⟫_ℝ) • e i) = _
      rw [L.toMultilinearMap.map_sum_finset]
      have hpi : Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin d))) = Finset.univ := by
        ext f; simp
      rw [hpi]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact L.map_smul_univ (fun j => -⟪e (f j), τ⟫_ℝ) (fun j => e (f j))
    rw [hL, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Complex.coe_smul (∏ j : Fin n, (-⟪e (f j), τ⟫_ℝ)), smul_smul]
    congr 1
    have hprod_c : ((∏ j : Fin n, (-⟪e (f j), τ⟫_ℝ) : ℝ) : ℂ) =
        (-1 : ℂ) ^ n * ∏ j : Fin n, (⟪e (f j), τ⟫_ℝ : ℂ) := by
      rw [Complex.ofReal_prod]
      have hneg1 : ∀ j : Fin n, ((-⟪e (f j), τ⟫_ℝ : ℝ) : ℂ) = (-1 : ℂ) * (⟪e (f j), τ⟫_ℝ : ℂ) :=
        fun j => by rw [Complex.ofReal_neg, neg_one_mul]
      simp_rw [hneg1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_c]
    ring
  simp_rw [hexpand]
  have hint_term : ∀ f : Fin n → Fin d,
      Integrable (fun τ : Space d =>
        ((-1 : ℂ) ^ n * (∏ j : Fin n, (⟪e (f j), τ⟫_ℝ : ℂ)) *
          bumpKernel (d := d) R hR τ) • L (fun j => e (f j))) volume := by
    intro f
    obtain ⟨C, hC0, hC⟩ := bumpKernel_rapid_decay (d := d) R hR (n + d + 1)
    have hcont : Continuous (fun τ : Space d =>
        ((-1 : ℂ) ^ n * (∏ j : Fin n, (⟪e (f j), τ⟫_ℝ : ℂ)) *
          bumpKernel (d := d) R hR τ) • L (fun j => e (f j))) := by
      refine Continuous.smul ?_ continuous_const
      refine (continuous_const.mul ?_).mul (bumpKernel_continuous R hR)
      exact continuous_finsetProd _ fun j _ =>
        Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    have hdom : Integrable (fun τ : Space d =>
        (C * ‖L (fun j => e (f j))‖) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ))) volume :=
      (integrable_one_add_norm_neg d (by linarith)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    have hprod_le : ∏ j : Fin n, ‖(⟪e (f j), τ⟫_ℝ : ℂ)‖ ≤ (1 + ‖τ‖) ^ n := by
      calc ∏ j : Fin n, ‖(⟪e (f j), τ⟫_ℝ : ℂ)‖
          ≤ ∏ _j : Fin n, (1 + ‖τ‖) := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
            rw [Complex.norm_real]
            have he1 : ‖e (f j)‖ = 1 := by simp [e]
            calc ‖⟪e (f j), τ⟫_ℝ‖ ≤ ‖e (f j)‖ * ‖τ‖ := norm_inner_le_norm _ _
              _ = ‖τ‖ := by rw [he1, one_mul]
              _ ≤ 1 + ‖τ‖ := by linarith
        _ = (1 + ‖τ‖) ^ n := by simp
    have hpos : 0 < 1 + ‖τ‖ := one_add_norm_pos τ
    calc (∏ j : Fin n, ‖(⟪e (f j), τ⟫_ℝ : ℂ)‖) * ‖bumpKernel R hR τ‖ * ‖L (fun j => e (f j))‖
        ≤ (1 + ‖τ‖) ^ n * (C * (1 + ‖τ‖) ^ (-((n + d + 1 : ℕ) : ℝ))) * ‖L (fun j => e (f j))‖ := by
          gcongr; exact hC τ
      _ = (C * ‖L (fun j => e (f j))‖) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) := by
          have hexp : (1 + ‖τ‖) ^ n * (1 + ‖τ‖) ^ (-((n + d + 1 : ℕ) : ℝ)) =
              (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) := by
            rw [← Real.rpow_natCast (1 + ‖τ‖) n, ← Real.rpow_add hpos]
            congr 1; push_cast; ring
          calc (1 + ‖τ‖) ^ n * (C * (1 + ‖τ‖) ^ (-((n + d + 1 : ℕ) : ℝ))) * ‖L (fun j => e (f j))‖
              = (C * ‖L (fun j => e (f j))‖) * ((1 + ‖τ‖) ^ n * (1 + ‖τ‖) ^ (-((n + d + 1 : ℕ) : ℝ))) := by ring
            _ = _ := by rw [hexp]
  rw [integral_finsetSum _ (fun f _ => hint_term f)]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [integral_smul_const]
  have h0 : ∫ τ : Space d, (-1 : ℂ) ^ n * (∏ j : Fin n, (⟪e (f j), τ⟫_ℝ : ℂ)) *
      bumpKernel (d := d) R hR τ = 0 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, bumpKernel_moment_scalar_eq_zero R hR hn (fun j => e (f j)), mul_zero]
  rw [h0, zero_smul]

/-! ### Part 4: Taylor Remainder and Rapid Decay of `p - q` -/

lemma iteratedDeriv_comp_sub_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space d → E} (hf : ContDiff ℝ ∞ f) (ξ τ : Space d) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s : ℝ => f (ξ - s • τ)) t =
        iteratedFDeriv ℝ k f (ξ - t • τ) (fun _ => -τ) := by
  intro k
  induction k with
  | zero =>
    intro t
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ => f (ξ - s • τ)) =
        fun s : ℝ => iteratedFDeriv ℝ k f (ξ - s • τ) (fun _ => -τ) := funext ih
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => ξ - s • τ) (-τ) t := by
      simpa using ((hasDerivAt_id t).smul_const τ).const_sub ξ
    have hfd : HasFDerivAt (iteratedFDeriv ℝ k f) (fderiv ℝ (iteratedFDeriv ℝ k f) (ξ - t • τ))
        (ξ - t • τ) :=
      (hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) _).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k f (ξ - s • τ))
        (fderiv ℝ (iteratedFDeriv ℝ k f) (ξ - t • τ) (-τ)) t :=
      hfd.comp_hasDerivAt t hlin
    let evL : (Space d [×k]→L[ℝ] E) →L[ℝ] E :=
      LinearMap.mkContinuous
        { toFun := fun M => M (fun _ => -τ)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (‖τ‖ ^ k)
        (fun M => by
          have h := M.le_opNorm (fun _ : Fin k => -τ)
          simp only [norm_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
          simpa [mul_comm] using h)
    have hev : HasDerivAt (fun s : ℝ => evL (iteratedFDeriv ℝ k f (ξ - s • τ)))
        (evL (fderiv ℝ (iteratedFDeriv ℝ k f) (ξ - t • τ) (-τ))) t :=
      evL.hasFDerivAt.comp_hasDerivAt t hcomp
    change deriv (fun s : ℝ => evL (iteratedFDeriv ℝ k f (ξ - s • τ))) t = _
    rw [hev.deriv]
    simp only [evL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

lemma taylor_sub_remainder_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space d → E} (hf : ContDiff ℝ ∞ f) (ξ τ : Space d) {N : ℕ} (hN : 1 ≤ N) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ N f (ξ - t • τ)‖ ≤ C) :
    ‖f (ξ - τ) - ∑ j ∈ Finset.range N, ((Nat.factorial j : ℝ)⁻¹) •
        iteratedFDeriv ℝ j f ξ (fun _ => -τ)‖ ≤
      C * ‖τ‖ ^ N / (Nat.factorial (N - 1) : ℝ) := by
  let h : ℝ → E := fun s => f (ξ - s • τ)
  have hh_smooth : ContDiff ℝ ∞ h :=
    hf.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have htaylor_eq : ∀ k : ℕ, taylorWithinEval h k (Icc 0 1) 0 1 =
      ∑ j ∈ Finset.range (k + 1), ((Nat.factorial j : ℝ)⁻¹) •
        iteratedFDeriv ℝ j f ξ (fun _ => -τ) := by
    intro k
    induction k with
    | zero =>
      simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, iteratedDerivWithin_zero, h,
        iteratedFDeriv_zero_apply]
    | succ k ihk =>
      rw [taylorWithinEval_succ, ihk]
      rw [Finset.sum_range_succ (n := k + 1)]
      congr 1
      have hderiv : iteratedDerivWithin (k + 1) h (Icc 0 1) 0 =
          iteratedFDeriv ℝ (k + 1) f ξ (fun _ => -τ) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hh_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (left_mem_Icc.mpr zero_le_one)]
        simpa using iteratedDeriv_comp_sub_smul hf ξ τ (k + 1) 0
      rw [hderiv, sub_zero, one_pow, mul_one, ← Nat.cast_add_one, ← Nat.cast_mul,
        ← Nat.factorial_succ]
  have hbound := taylor_mean_remainder_bound (f := h) (a := 0) (b := 1) (x := 1) (n := n)
    (C := C * ‖τ‖ ^ (n + 1)) zero_le_one
    (hh_smooth.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    (right_mem_Icc.mpr zero_le_one)
    (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hh_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hy]
      rw [iteratedDeriv_comp_sub_smul hf ξ τ (n + 1) y]
      calc ‖iteratedFDeriv ℝ (n + 1) f (ξ - y • τ) (fun _ => -τ)‖
          ≤ ‖iteratedFDeriv ℝ (n + 1) f (ξ - y • τ)‖ * ∏ _ : Fin (n + 1), ‖-τ‖ :=
            (iteratedFDeriv ℝ (n + 1) f (ξ - y • τ)).le_opNorm _
        _ = ‖iteratedFDeriv ℝ (n + 1) f (ξ - y • τ)‖ * ‖τ‖ ^ (n + 1) := by simp
        _ ≤ C * ‖τ‖ ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (hC y hy) (pow_nonneg (norm_nonneg τ) _))
  rw [htaylor_eq n] at hbound
  simpa [h] using hbound

def qSym {d r : ℕ} (R : ℝ) (hR : 0 < R) (p : Symbol d r) (x ξ : Space d) :
    Fiber r →L[ℂ] Fiber r :=
  ∫ τ : Space d, bumpKernel (d := d) R hR τ • p x (ξ - τ)

def rSym {d r : ℕ} (R : ℝ) (hR : 0 < R) (p : Symbol d r) (x ξ : Space d) :
    Fiber r →L[ℂ] Fiber r :=
  p x ξ - qSym R hR p x ξ

lemma qSym_smooth_and_iteratedFDeriv {d r : ℕ} {m : ℝ} (R : ℝ) (hR : 0 < R)
    {p : Symbol d r} (hp : IsSymbol m p) (ξ : Space d) :
    ContDiff ℝ ∞ (fun x => qSym R hR p x ξ) ∧
      ∀ a x, iteratedFDeriv ℝ a (fun y => qSym R hR p y ξ) x =
        ∫ τ : Space d, bumpKernel (d := d) R hR τ • iteratedFDeriv ℝ a (fun y => p y (ξ - τ)) x := by
  let F : Space d → Space d → (Fiber r →L[ℂ] Fiber r) :=
    fun x τ => bumpKernel (d := d) R hR τ • p x (ξ - τ)
  have hF_smooth : ∀ τ, ContDiff ℝ ∞ (fun x => F x τ) := fun τ =>
    (hp.1.comp (contDiff_id.prodMk contDiff_const)).const_smul (bumpKernel (d := d) R hR τ)
  have hF_deriv : ∀ a x τ, iteratedFDeriv ℝ a (fun y => F y τ) x =
      bumpKernel (d := d) R hR τ • iteratedFDeriv ℝ a (fun y => p y (ξ - τ)) x := by
    intro a x τ
    exact iteratedFDeriv_const_smul_apply (a := bumpKernel (d := d) R hR τ)
      ((hp.1.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hF_meas0 : ∀ x, AEStronglyMeasurable (fun τ => F x τ) volume := fun x =>
    ((bumpKernel_continuous R hR).smul
      (hp.1.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
  have hF_bound : ∀ a, ∃ g : Space d → ℝ, Integrable g volume ∧
      ∀ x τ, ‖iteratedFDeriv ℝ a (fun y => F y τ) x‖ ≤ g τ := by
    intro a
    obtain ⟨Cp, hCp0, hCp⟩ := hp.2 a 0
    obtain ⟨N, hN⟩ := exists_nat_gt (|m| + (d + 1 : ℝ))
    obtain ⟨Ck, hCk0, hCk⟩ := bumpKernel_rapid_decay (d := d) R hR N
    refine ⟨fun τ => (Ck * Cp * (1 + ‖ξ‖) ^ |m|) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)),
      (integrable_one_add_norm_neg d (by linarith)).const_mul _, fun x τ => ?_⟩
    rw [hF_deriv a x τ, norm_smul]
    have hp0 : ‖iteratedFDeriv ℝ a (fun y => p y (ξ - τ)) x‖ ≤ Cp * (1 + ‖ξ - τ‖) ^ m := by
      simpa [norm_iteratedFDeriv_zero] using hCp x (ξ - τ)
    have hpos_τ : 0 < 1 + ‖τ‖ := one_add_norm_pos τ
    calc ‖bumpKernel R hR τ‖ * ‖iteratedFDeriv ℝ a (fun y => p y (ξ - τ)) x‖
        ≤ (Ck * (1 + ‖τ‖) ^ (-(N : ℝ))) * (Cp * (1 + ‖ξ - τ‖) ^ m) :=
          mul_le_mul (hCk τ) hp0 (norm_nonneg _) (by positivity)
      _ ≤ (Ck * (1 + ‖τ‖) ^ (-(N : ℝ))) * (Cp * ((1 + ‖ξ‖) ^ |m| * (1 + ‖τ‖) ^ |m|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (one_add_norm_sub_rpow_le m ξ τ) hCp0) (by positivity)
      _ = (Ck * Cp * (1 + ‖ξ‖) ^ |m|) * ((1 + ‖τ‖) ^ (|m| - (N : ℝ))) := by
          have hexp : (1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ‖) ^ |m| = (1 + ‖τ‖) ^ (|m| - (N : ℝ)) := by
            rw [← Real.rpow_add hpos_τ]; congr 1; ring
          calc (Ck * (1 + ‖τ‖) ^ (-(N : ℝ))) * (Cp * ((1 + ‖ξ‖) ^ |m| * (1 + ‖τ‖) ^ |m|))
              = (Ck * Cp * (1 + ‖ξ‖) ^ |m|) * ((1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ‖) ^ |m|) := by ring
            _ = _ := by rw [hexp]
      _ ≤ (Ck * Cp * (1 + ‖ξ‖) ^ |m|) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) (by linarith))
            (by positivity)
  have hmain := contDiff_integral_of_dominated hF_smooth hF_meas0 hF_bound
  refine ⟨hmain.1, fun a x => ?_⟩
  change iteratedFDeriv ℝ a (fun y => ∫ τ, F y τ) x = _
  rw [hmain.2 a x]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  exact hF_deriv a x τ

lemma rSym_smooth_and_iteratedFDeriv {d r : ℕ} {m : ℝ} (R : ℝ) (hR : 0 < R)
    {p : Symbol d r} (hp : IsSymbol m p) (ξ : Space d) :
    ContDiff ℝ ∞ (fun x => rSym R hR p x ξ) ∧
      ∀ a x, iteratedFDeriv ℝ a (fun y => rSym R hR p y ξ) x =
        iteratedFDeriv ℝ a (fun y => p y ξ) x -
          ∫ τ : Space d, bumpKernel (d := d) R hR τ •
            iteratedFDeriv ℝ a (fun y => p y (ξ - τ)) x := by
  have hq := qSym_smooth_and_iteratedFDeriv R hR hp ξ
  have hp_x : ContDiff ℝ ∞ (fun x => p x ξ) := hp.1.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hp_x.sub hq.1, fun a x => ?_⟩
  change iteratedFDeriv ℝ a ((fun y => p y ξ) - (fun y => qSym R hR p y ξ)) x = _
  rw [iteratedFDeriv_sub (hp_x.of_le (WithTop.coe_le_coe.mpr le_top))
    (hq.1.of_le (WithTop.coe_le_coe.mpr le_top)), Pi.sub_apply, hq.2 a x]

lemma rSym_decay_gen {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : ℝ} (R : ℝ) (hR : 0 < R) {f : Space d → Space d → E}
    (hf_smooth : ∀ x, ContDiff ℝ ∞ (f x))
    (hsym : ∀ b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Space d,
      ‖iteratedFDeriv ℝ b (f x) ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - (b : ℝ)))
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Space d,
      ‖f x ξ - ∫ τ : Space d, bumpKernel (d := d) R hR τ • f x (ξ - τ)‖ ≤
        C * (1 + ‖ξ‖) ^ (-(M : ℝ)) := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 : ℝ) (m + (M : ℝ)))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hmN : m - (N : ℝ) ≤ -(M : ℝ) := by
    have : m + (M : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    linarith
  have hmN_nonpos : m - (N : ℝ) ≤ 0 := by linarith
  choose Csym hCsym0 hCsym using hsym
  obtain ⟨K1, hK1⟩ := exists_nat_gt ((N : ℝ) + (d + 1 : ℝ))
  obtain ⟨Ck1, hCk1_0, hCk1⟩ := bumpKernel_rapid_decay (d := d) R hR K1
  obtain ⟨K2, hK2⟩ := exists_nat_gt ((M : ℝ) + |m| + (N : ℝ) + (d + 1 : ℝ))
  obtain ⟨Ck2, hCk2_0, hCk2⟩ := bumpKernel_rapid_decay (d := d) R hR K2
  let C_near : ℝ := Ck1 * (Csym N * 2 ^ ((N : ℝ) - m) / (Nat.factorial (N - 1) : ℝ))
  let C_far_sum : ℝ := ∑ j ∈ Finset.range N, ((Nat.factorial j : ℝ)⁻¹ * Csym j * 2 ^ |m|)
  let C_far : ℝ := Ck2 * 2 ^ M * (Csym 0 * 3 ^ |m| + C_far_sum)
  let I_d : ℝ := ∫ τ : Space d, (1 + ‖τ‖) ^ (-(d + 1 : ℝ))
  have hId_nonneg : 0 ≤ I_d := integral_nonneg fun τ => Real.rpow_nonneg (one_add_norm_pos τ).le _
  have hCnear_nonneg : 0 ≤ C_near := by
    dsimp only [C_near]
    refine mul_nonneg hCk1_0 (div_nonneg (mul_nonneg (hCsym0 N) (Real.rpow_nonneg zero_le_two _)) ?_)
    positivity
  have hCfar_sum_nonneg : 0 ≤ C_far_sum :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (hCsym0 j))
      (Real.rpow_nonneg zero_le_two _)
  have hCfar_nonneg : 0 ≤ C_far :=
    mul_nonneg (mul_nonneg hCk2_0 (by positivity))
      (add_nonneg (mul_nonneg (hCsym0 0) (Real.rpow_nonneg (by norm_num) _)) hCfar_sum_nonneg)
  refine ⟨(C_near + C_far) * I_d, by positivity, fun x ξ => ?_⟩
  let fx : Space d → E := f x
  have hfx_smooth : ContDiff ℝ ∞ fx := hf_smooth x
  let rem : Space d → E := fun τ =>
    fx (ξ - τ) - ∑ j ∈ Finset.range N, ((Nat.factorial j : ℝ)⁻¹) •
      iteratedFDeriv ℝ j fx ξ (fun _ => -τ)
  have hrem_int : fx ξ - ∫ τ : Space d, bumpKernel (d := d) R hR τ • fx (ξ - τ) =
      - ∫ τ : Space d, bumpKernel (d := d) R hR τ • rem τ := by
    have hsum_int : ∀ j ∈ Finset.range N,
        Integrable (fun τ : Space d =>
          bumpKernel (d := d) R hR τ • (((Nat.factorial j : ℝ)⁻¹) •
            iteratedFDeriv ℝ j fx ξ (fun _ => -τ))) volume := by
      intro j _
      obtain ⟨Kj, hKj⟩ := exists_nat_gt ((j : ℝ) + (d + 1 : ℝ))
      obtain ⟨Ckj, hCkj0, hCkj⟩ := bumpKernel_rapid_decay (d := d) R hR Kj
      have hcont : Continuous (fun τ : Space d =>
          bumpKernel (d := d) R hR τ • (((Nat.factorial j : ℝ)⁻¹) •
            iteratedFDeriv ℝ j fx ξ (fun _ => -τ))) :=
        (bumpKernel_continuous R hR).smul
          (((iteratedFDeriv ℝ j fx ξ).cont.comp (continuous_pi fun _ => continuous_neg)).const_smul _)
      have hdom : Integrable (fun τ : Space d =>
          (Ckj * ((Nat.factorial j : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j fx ξ‖)) *
            (1 + ‖τ‖) ^ (-(d + 1 : ℝ))) volume :=
        (integrable_one_add_norm_neg d (by linarith)).const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hL : ‖iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖ ≤ ‖iteratedFDeriv ℝ j fx ξ‖ * (1 + ‖τ‖) ^ j := by
        calc ‖iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖
            ≤ ‖iteratedFDeriv ℝ j fx ξ‖ * ∏ _ : Fin j, ‖-τ‖ :=
              (iteratedFDeriv ℝ j fx ξ).le_opNorm _
          _ = ‖iteratedFDeriv ℝ j fx ξ‖ * ‖τ‖ ^ j := by simp
          _ ≤ ‖iteratedFDeriv ℝ j fx ξ‖ * (1 + ‖τ‖) ^ j := by
              gcongr; linarith
      have hpos_τ : 0 < 1 + ‖τ‖ := one_add_norm_pos τ
      calc ‖bumpKernel R hR τ‖ * ((Nat.factorial j : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖)
          ≤ (Ckj * (1 + ‖τ‖) ^ (-(Kj : ℝ))) *
              ((Nat.factorial j : ℝ)⁻¹ * (‖iteratedFDeriv ℝ j fx ξ‖ * (1 + ‖τ‖) ^ j)) := by
            gcongr; exact hCkj τ
        _ = (Ckj * ((Nat.factorial j : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j fx ξ‖)) *
              (1 + ‖τ‖) ^ ((j : ℝ) - (Kj : ℝ)) := by
            have hexp : (1 + ‖τ‖) ^ (-(Kj : ℝ)) * (1 + ‖τ‖) ^ j =
                (1 + ‖τ‖) ^ ((j : ℝ) - (Kj : ℝ)) := by
              rw [← Real.rpow_natCast (1 + ‖τ‖) j, ← Real.rpow_add hpos_τ]; congr 1; ring
            calc (Ckj * (1 + ‖τ‖) ^ (-(Kj : ℝ))) *
                    ((Nat.factorial j : ℝ)⁻¹ * (‖iteratedFDeriv ℝ j fx ξ‖ * (1 + ‖τ‖) ^ j))
                = (Ckj * ((Nat.factorial j : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j fx ξ‖)) *
                    ((1 + ‖τ‖) ^ (-(Kj : ℝ)) * (1 + ‖τ‖) ^ j) := by ring
              _ = _ := by rw [hexp]
        _ ≤ (Ckj * ((Nat.factorial j : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j fx ξ‖)) *
              (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) (by linarith))
              (by positivity)
    have hf_sub_int : Integrable (fun τ : Space d => bumpKernel (d := d) R hR τ • fx (ξ - τ)) volume := by
      obtain ⟨Kf, hKf⟩ := exists_nat_gt (|m| + (d + 1 : ℝ))
      obtain ⟨Ckf, hCkf0, hCkf⟩ := bumpKernel_rapid_decay (d := d) R hR Kf
      have hcont : Continuous (fun τ : Space d => bumpKernel (d := d) R hR τ • fx (ξ - τ)) :=
        (bumpKernel_continuous R hR).smul (hfx_smooth.continuous.comp (continuous_const.sub continuous_id))
      have hdom : Integrable (fun τ : Space d =>
          (Ckf * Csym 0 * (1 + ‖ξ‖) ^ |m|) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ))) volume :=
        (integrable_one_add_norm_neg d (by linarith)).const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
      rw [norm_smul]
      have h0 : ‖fx (ξ - τ)‖ ≤ Csym 0 * (1 + ‖ξ - τ‖) ^ m := by
        simpa [fx, norm_iteratedFDeriv_zero] using hCsym 0 x (ξ - τ)
      have hpos_τ : 0 < 1 + ‖τ‖ := one_add_norm_pos τ
      calc ‖bumpKernel R hR τ‖ * ‖fx (ξ - τ)‖
          ≤ (Ckf * (1 + ‖τ‖) ^ (-(Kf : ℝ))) * (Csym 0 * ((1 + ‖ξ‖) ^ |m| * (1 + ‖τ‖) ^ |m|)) := by
            gcongr
            · exact hCkf τ
            · exact h0.trans (mul_le_mul_of_nonneg_left (one_add_norm_sub_rpow_le m ξ τ) (hCsym0 0))
        _ = (Ckf * Csym 0 * (1 + ‖ξ‖) ^ |m|) * (1 + ‖τ‖) ^ (|m| - (Kf : ℝ)) := by
            have hexp : (1 + ‖τ‖) ^ (-(Kf : ℝ)) * (1 + ‖τ‖) ^ |m| =
                (1 + ‖τ‖) ^ (|m| - (Kf : ℝ)) := by
              rw [← Real.rpow_add hpos_τ]; congr 1; ring
            calc (Ckf * (1 + ‖τ‖) ^ (-(Kf : ℝ))) * (Csym 0 * ((1 + ‖ξ‖) ^ |m| * (1 + ‖τ‖) ^ |m|))
                = (Ckf * Csym 0 * (1 + ‖ξ‖) ^ |m|) *
                    ((1 + ‖τ‖) ^ (-(Kf : ℝ)) * (1 + ‖τ‖) ^ |m|) := by ring
              _ = _ := by rw [hexp]
        _ ≤ (Ckf * Csym 0 * (1 + ‖ξ‖) ^ |m|) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) (by linarith))
              (mul_nonneg (mul_nonneg hCkf0 (hCsym0 0)) (Real.rpow_nonneg (one_add_norm_pos ξ).le _))
    have hsum_eq : ∫ τ : Space d,
        ∑ j ∈ Finset.range N,
          bumpKernel (d := d) R hR τ • (((Nat.factorial j : ℝ)⁻¹) •
            iteratedFDeriv ℝ j fx ξ (fun _ => -τ)) =
        fx ξ := by
      rw [integral_finsetSum _ hsum_int]
      have hsplit : Finset.range N = insert 0 ((Finset.range N).erase 0) :=
        (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
      rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
      have hrest : ∑ j ∈ (Finset.range N).erase 0,
          ∫ τ : Space d, bumpKernel (d := d) R hR τ •
            (((Nat.factorial j : ℝ)⁻¹) • iteratedFDeriv ℝ j fx ξ (fun _ => -τ)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
        simp_rw [smul_comm (bumpKernel (d := d) R hR _) ((Nat.factorial j : ℝ)⁻¹)]
        rw [integral_smul, bumpKernel_moment_multilinear_eq_zero R hR hj1 (iteratedFDeriv ℝ j fx ξ),
          smul_zero]
      rw [hrest, add_zero]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply]
      rw [integral_smul_const, bumpKernel_integral_eq_one R hR, one_smul]
    have hsub : ∫ τ : Space d, bumpKernel (d := d) R hR τ • rem τ =
        (∫ τ : Space d, bumpKernel (d := d) R hR τ • fx (ξ - τ)) - fx ξ := by
      have hrew : ∀ τ, bumpKernel (d := d) R hR τ • rem τ =
          bumpKernel (d := d) R hR τ • fx (ξ - τ) -
            ∑ j ∈ Finset.range N,
              bumpKernel (d := d) R hR τ • (((Nat.factorial j : ℝ)⁻¹) •
                iteratedFDeriv ℝ j fx ξ (fun _ => -τ)) := by
        intro τ
        dsimp only [rem]
        rw [smul_sub, Finset.smul_sum]
      simp_rw [hrew]
      rw [integral_sub hf_sub_int (integrable_finsetSum _ hsum_int), hsum_eq]
    rw [hsub, neg_sub]
  change ‖fx ξ - ∫ τ : Space d, bumpKernel (d := d) R hR τ • fx (ξ - τ)‖ ≤ _
  rw [hrem_int, norm_neg]
  have hpoint : ∀ τ : Space d,
      ‖bumpKernel (d := d) R hR τ • rem τ‖ ≤
        ((C_near + C_far) * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) := by
    intro τ
    have hpos_ξ : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
    have hpos_τ : 0 < 1 + ‖τ‖ := one_add_norm_pos τ
    by_cases hτ : ‖τ‖ ≤ ‖ξ‖ / 2
    · have hrem_le : ‖rem τ‖ ≤
          (Csym N * 2 ^ ((N : ℝ) - m) / (Nat.factorial (N - 1) : ℝ)) *
            (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖τ‖ ^ N := by
        have htay := taylor_sub_remainder_bound hfx_smooth ξ τ hN1
          (C := Csym N * 2 ^ ((N : ℝ) - m) * (1 + ‖ξ‖) ^ (-(M : ℝ)))
          (fun t ht => by
            have h1 : ‖ξ‖ / 2 ≤ ‖ξ - t • τ‖ := by
              have htri : ‖ξ‖ - ‖t • τ‖ ≤ ‖ξ - t • τ‖ := norm_sub_norm_le ξ (t • τ)
              have ht_le : ‖t • τ‖ ≤ ‖ξ‖ / 2 := by
                rw [norm_smul, Real.norm_of_nonneg ht.1]
                calc t * ‖τ‖ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg τ)
                  _ = ‖τ‖ := one_mul _
                  _ ≤ ‖ξ‖ / 2 := hτ
              linarith
            have h2 : (1 + ‖ξ‖) / 2 ≤ 1 + ‖ξ - t • τ‖ := by linarith
            have hrpow : (1 + ‖ξ - t • τ‖) ^ (m - (N : ℝ)) ≤
                2 ^ ((N : ℝ) - m) * (1 + ‖ξ‖) ^ (-(M : ℝ)) := by
              calc (1 + ‖ξ - t • τ‖) ^ (m - (N : ℝ))
                  ≤ ((1 + ‖ξ‖) / 2) ^ (m - (N : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (by positivity) h2 hmN_nonpos
                _ = (1 + ‖ξ‖) ^ (m - (N : ℝ)) / 2 ^ (m - (N : ℝ)) :=
                    Real.div_rpow hpos_ξ.le zero_le_two _
                _ = 2 ^ ((N : ℝ) - m) * (1 + ‖ξ‖) ^ (m - (N : ℝ)) := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_sub, mul_comm]
                _ ≤ 2 ^ ((N : ℝ) - m) * (1 + ‖ξ‖) ^ (-(M : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) hmN)
                      (Real.rpow_nonneg zero_le_two _)
            exact (hCsym N x (ξ - t • τ)).trans
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow (hCsym0 N)))
        refine htay.trans_eq ?_
        ring
      rw [norm_smul]
      have hτN_le : ‖τ‖ ^ N ≤ (1 + ‖τ‖) ^ N := pow_le_pow_left₀ (norm_nonneg τ) (by linarith) N
      calc ‖bumpKernel R hR τ‖ * ‖rem τ‖
          ≤ (Ck1 * (1 + ‖τ‖) ^ (-(K1 : ℝ))) *
              ((Csym N * 2 ^ ((N : ℝ) - m) / (Nat.factorial (N - 1) : ℝ)) *
                (1 + ‖ξ‖) ^ (-(M : ℝ)) * (1 + ‖τ‖) ^ N) := by
            gcongr
            · exact hCk1 τ
            · exact hrem_le.trans (mul_le_mul_of_nonneg_left hτN_le
                (mul_nonneg (div_nonneg (mul_nonneg (hCsym0 N) (Real.rpow_nonneg zero_le_two _))
                  (by positivity)) (Real.rpow_nonneg hpos_ξ.le _)))
        _ = (C_near * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ ((N : ℝ) - (K1 : ℝ)) := by
            have hexp : (1 + ‖τ‖) ^ (-(K1 : ℝ)) * (1 + ‖τ‖) ^ N =
                (1 + ‖τ‖) ^ ((N : ℝ) - (K1 : ℝ)) := by
              rw [← Real.rpow_natCast (1 + ‖τ‖) N, ← Real.rpow_add hpos_τ]; congr 1; ring
            dsimp only [C_near]
            calc (Ck1 * (1 + ‖τ‖) ^ (-(K1 : ℝ))) *
                    ((Csym N * 2 ^ ((N : ℝ) - m) / (Nat.factorial (N - 1) : ℝ)) *
                      (1 + ‖ξ‖) ^ (-(M : ℝ)) * (1 + ‖τ‖) ^ N)
                = (Ck1 * (Csym N * 2 ^ ((N : ℝ) - m) / (Nat.factorial (N - 1) : ℝ)) *
                    (1 + ‖ξ‖) ^ (-(M : ℝ))) *
                    ((1 + ‖τ‖) ^ (-(K1 : ℝ)) * (1 + ‖τ‖) ^ N) := by ring
              _ = _ := by rw [hexp]
        _ ≤ (C_near * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) (by linarith))
              (mul_nonneg hCnear_nonneg (Real.rpow_nonneg hpos_ξ.le _))
        _ ≤ ((C_near + C_far) * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) := by
            gcongr; linarith
    · have hτ_gt : ‖ξ‖ / 2 < ‖τ‖ := lt_of_not_ge hτ
      have hξ_le_2τ : 1 + ‖ξ‖ ≤ 2 * (1 + ‖τ‖) := by linarith
      have hξ_sub_le : 1 + ‖ξ - τ‖ ≤ 3 * (1 + ‖τ‖) := by
        have := norm_sub_le ξ τ; linarith
      have hrpow_ξ_le : (1 + ‖τ‖) ^ (-(M : ℝ)) ≤ 2 ^ M * (1 + ‖ξ‖) ^ (-(M : ℝ)) := by
        calc (1 + ‖τ‖) ^ (-(M : ℝ))
            ≤ ((1 + ‖ξ‖) / 2) ^ (-(M : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)
          _ = (1 + ‖ξ‖) ^ (-(M : ℝ)) / 2 ^ (-(M : ℝ)) :=
              Real.div_rpow hpos_ξ.le zero_le_two _
          _ = 2 ^ M * (1 + ‖ξ‖) ^ (-(M : ℝ)) := by
              rw [div_eq_mul_inv, Real.rpow_neg zero_le_two, inv_inv, Real.rpow_natCast, mul_comm]
      have hf_far : ‖fx (ξ - τ)‖ ≤ Csym 0 * 3 ^ |m| * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) := by
        have h0 : ‖fx (ξ - τ)‖ ≤ Csym 0 * (1 + ‖ξ - τ‖) ^ m := by
          simpa [fx, norm_iteratedFDeriv_zero] using hCsym 0 x (ξ - τ)
        have h1 : (1 + ‖ξ - τ‖) ^ m ≤ (1 + ‖ξ - τ‖) ^ |m| :=
          Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm _) (le_abs_self m)
        have h2 : (1 + ‖ξ - τ‖) ^ |m| ≤ 3 ^ |m| * (1 + ‖τ‖) ^ |m| := by
          calc (1 + ‖ξ - τ‖) ^ |m|
              ≤ (3 * (1 + ‖τ‖)) ^ |m| :=
                Real.rpow_le_rpow (one_add_norm_pos _).le hξ_sub_le (abs_nonneg m)
            _ = 3 ^ |m| * (1 + ‖τ‖) ^ |m| :=
                Real.mul_rpow (by norm_num) hpos_τ.le
        have h3 : (1 + ‖τ‖) ^ |m| ≤ (1 + ‖τ‖) ^ (|m| + (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) (by linarith)
        calc ‖fx (ξ - τ)‖ ≤ Csym 0 * (3 ^ |m| * (1 + ‖τ‖) ^ |m|) :=
              h0.trans (mul_le_mul_of_nonneg_left (h1.trans h2) (hCsym0 0))
          _ ≤ Csym 0 * (3 ^ |m| * (1 + ‖τ‖) ^ (|m| + (N : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _)) (hCsym0 0)
          _ = Csym 0 * 3 ^ |m| * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) := by ring
      have hsum_far : ‖∑ j ∈ Finset.range N,
          ((Nat.factorial j : ℝ)⁻¹) • iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖ ≤
          C_far_sum * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : (j : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hj).le
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hL : ‖iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖ ≤
            Csym j * (1 + ‖ξ‖) ^ (m - (j : ℝ)) * ‖τ‖ ^ j := by
          calc ‖iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖
              ≤ ‖iteratedFDeriv ℝ j fx ξ‖ * ∏ _ : Fin j, ‖-τ‖ :=
                (iteratedFDeriv ℝ j fx ξ).le_opNorm _
            _ = ‖iteratedFDeriv ℝ j fx ξ‖ * ‖τ‖ ^ j := by simp
            _ ≤ Csym j * (1 + ‖ξ‖) ^ (m - (j : ℝ)) * ‖τ‖ ^ j :=
                mul_le_mul_of_nonneg_right (hCsym j x ξ) (pow_nonneg (norm_nonneg τ) j)
        have hr1 : (1 + ‖ξ‖) ^ (m - (j : ℝ)) ≤ 2 ^ |m| * (1 + ‖τ‖) ^ |m| := by
          calc (1 + ‖ξ‖) ^ (m - (j : ℝ))
              ≤ (1 + ‖ξ‖) ^ |m| :=
                Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ)
                  (by linarith [le_abs_self m, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
            _ ≤ (2 * (1 + ‖τ‖)) ^ |m| :=
                Real.rpow_le_rpow hpos_ξ.le hξ_le_2τ (abs_nonneg m)
            _ = 2 ^ |m| * (1 + ‖τ‖) ^ |m| := Real.mul_rpow zero_le_two hpos_τ.le
        have hr2 : ‖τ‖ ^ j ≤ (1 + ‖τ‖) ^ (N : ℝ) := by
          calc ‖τ‖ ^ j ≤ (1 + ‖τ‖) ^ j := pow_le_pow_left₀ (norm_nonneg τ) (by linarith) j
            _ = (1 + ‖τ‖) ^ (j : ℝ) := (Real.rpow_natCast _ j).symm
            _ ≤ (1 + ‖τ‖) ^ (N : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) hjN
        calc (Nat.factorial j : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖
            ≤ (Nat.factorial j : ℝ)⁻¹ *
                (Csym j * (2 ^ |m| * (1 + ‖τ‖) ^ |m|) * (1 + ‖τ‖) ^ (N : ℝ)) := by
              gcongr
              exact hL.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr1 (hCsym0 j)) hr2
                (pow_nonneg (norm_nonneg τ) j)
                (mul_nonneg (hCsym0 j) (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                  (Real.rpow_nonneg hpos_τ.le _))))
          _ = (Nat.factorial j : ℝ)⁻¹ * Csym j * 2 ^ |m| * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) := by
              rw [Real.rpow_add hpos_τ]; ring
      have hrem_far : ‖rem τ‖ ≤ (Csym 0 * 3 ^ |m| + C_far_sum) * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) := by
        calc ‖rem τ‖
            ≤ ‖fx (ξ - τ)‖ + ‖∑ j ∈ Finset.range N,
                ((Nat.factorial j : ℝ)⁻¹) • iteratedFDeriv ℝ j fx ξ (fun _ => -τ)‖ :=
              norm_sub_le _ _
          _ ≤ Csym 0 * 3 ^ |m| * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) +
                C_far_sum * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) := add_le_add hf_far hsum_far
          _ = (Csym 0 * 3 ^ |m| + C_far_sum) * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) := by ring
      rw [norm_smul]
      calc ‖bumpKernel R hR τ‖ * ‖rem τ‖
          ≤ (Ck2 * (1 + ‖τ‖) ^ (-(K2 : ℝ))) *
              ((Csym 0 * 3 ^ |m| + C_far_sum) * (1 + ‖τ‖) ^ (|m| + (N : ℝ))) := by
            gcongr; exact hCk2 τ
        _ = (Ck2 * (Csym 0 * 3 ^ |m| + C_far_sum)) *
              ((1 + ‖τ‖) ^ (-(M : ℝ)) * (1 + ‖τ‖) ^ ((M : ℝ) + |m| + (N : ℝ) - (K2 : ℝ))) := by
            have hexp : (1 + ‖τ‖) ^ (-(K2 : ℝ)) * (1 + ‖τ‖) ^ (|m| + (N : ℝ)) =
                (1 + ‖τ‖) ^ (-(M : ℝ)) * (1 + ‖τ‖) ^ ((M : ℝ) + |m| + (N : ℝ) - (K2 : ℝ)) := by
              rw [← Real.rpow_add hpos_τ, ← Real.rpow_add hpos_τ]; congr 1; ring
            calc (Ck2 * (1 + ‖τ‖) ^ (-(K2 : ℝ))) *
                    ((Csym 0 * 3 ^ |m| + C_far_sum) * (1 + ‖τ‖) ^ (|m| + (N : ℝ)))
                = (Ck2 * (Csym 0 * 3 ^ |m| + C_far_sum)) *
                    ((1 + ‖τ‖) ^ (-(K2 : ℝ)) * (1 + ‖τ‖) ^ (|m| + (N : ℝ))) := by ring
              _ = _ := by rw [hexp]
        _ ≤ (Ck2 * (Csym 0 * 3 ^ |m| + C_far_sum)) *
              ((2 ^ M * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hrpow_ξ_le
                (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) (by linarith))
                (Real.rpow_nonneg hpos_τ.le _) (by positivity))
              (mul_nonneg hCk2_0
                (add_nonneg (mul_nonneg (hCsym0 0) (Real.rpow_nonneg (by norm_num) _))
                  hCfar_sum_nonneg))
        _ = (C_far * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) := by
            dsimp only [C_far]; ring
        _ ≤ ((C_near + C_far) * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) := by
            gcongr; linarith
  calc ‖∫ τ : Space d, bumpKernel (d := d) R hR τ • rem τ‖
      ≤ ∫ τ : Space d, ‖bumpKernel (d := d) R hR τ • rem τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ : Space d, ((C_near + C_far) * (1 + ‖ξ‖) ^ (-(M : ℝ))) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_one_add_norm_neg d (by linarith)).const_mul _)
          (Eventually.of_forall hpoint)
    _ = ((C_near + C_far) * I_d) * (1 + ‖ξ‖) ^ (-(M : ℝ)) := by
        rw [integral_const_mul]; dsimp only [I_d]; ring

lemma rSym_iteratedFDeriv_rapid_decay {d r : ℕ} {m : ℝ} (R : ℝ) (hR : 0 < R)
    {p : Symbol d r} (hp : IsSymbol m p) (a M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Space d,
      ‖iteratedFDeriv ℝ a (fun y => rSym R hR p y ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ (-(M : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := rSym_decay_gen (m := m) R hR
    (f := fun x η => iteratedFDeriv ℝ a (fun y => p y η) x)
    (fun x => (contDiff_uncurry_iteratedFDeriv_fst hp.1 a).comp (contDiff_const.prodMk contDiff_id))
    (fun b => hp.2 a b) M
  refine ⟨C, hC0, fun x ξ => ?_⟩
  rw [(rSym_smooth_and_iteratedFDeriv R hR hp ξ).2 a x]
  exact hC x ξ

lemma rSym_continuous_uncurry {d r : ℕ} {m : ℝ} (R : ℝ) (hR : 0 < R)
    {p : Symbol d r} (hp : IsSymbol m p) :
    Continuous (Function.uncurry (rSym R hR p)) := by
  have heq : Function.uncurry (rSym R hR p) =
      fun z : Space d × Space d =>
        Function.uncurry p z - ∫ τ : Space d, bumpKernel (d := d) R hR τ • p z.1 (z.2 - τ) := by
    ext ⟨x, ξ⟩; rfl
  rw [heq]
  refine hp.1.continuous.sub ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, ξ₀⟩
  obtain ⟨Cp, hCp0, hCp⟩ := hp.2 0 0
  obtain ⟨N, hN⟩ := exists_nat_gt (|m| + (d + 1 : ℝ))
  obtain ⟨Ck, hCk0, hCk⟩ := bumpKernel_rapid_decay (d := d) R hR N
  let bound : Space d → ℝ := fun τ =>
    (Ck * Cp * (2 + ‖ξ₀‖) ^ |m|) * (1 + ‖τ‖) ^ (-(d + 1 : ℝ))
  refine continuousAt_of_dominated (bound := bound)
    (Eventually.of_forall fun z =>
      ((bumpKernel_continuous R hR).smul
        (hp.1.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    (by
      filter_upwards [Metric.ball_mem_nhds (x₀, ξ₀) zero_lt_one] with z hz
      refine Eventually.of_forall fun τ => ?_
      rw [norm_smul]
      have h0 : ‖p z.1 (z.2 - τ)‖ ≤ Cp * (1 + ‖z.2 - τ‖) ^ m := by
        simpa [norm_iteratedFDeriv_zero] using hCp z.1 (z.2 - τ)
      have hξ_le : 1 + ‖z.2‖ ≤ 2 + ‖ξ₀‖ := by
        have hdist : ‖z.2 - ξ₀‖ < 1 := by
          have hz' : dist z (x₀, ξ₀) < 1 := hz
          rw [Prod.dist_eq, max_lt_iff] at hz'
          simpa [dist_eq_norm] using hz'.2
        have htri : ‖z.2‖ ≤ ‖z.2 - ξ₀‖ + ‖ξ₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (z.2 - ξ₀) ξ₀
        linarith
      have hpos_τ : 0 < 1 + ‖τ‖ := one_add_norm_pos τ
      calc ‖bumpKernel R hR τ‖ * ‖p z.1 (z.2 - τ)‖
          ≤ (Ck * (1 + ‖τ‖) ^ (-(N : ℝ))) *
              (Cp * ((2 + ‖ξ₀‖) ^ |m| * (1 + ‖τ‖) ^ |m|)) := by
            gcongr
            · exact hCk τ
            · refine h0.trans (mul_le_mul_of_nonneg_left ?_ hCp0)
              refine (one_add_norm_sub_rpow_le m z.2 τ).trans ?_
              gcongr
        _ = (Ck * Cp * (2 + ‖ξ₀‖) ^ |m|) * (1 + ‖τ‖) ^ (|m| - (N : ℝ)) := by
            have hexp : (1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ‖) ^ |m| =
                (1 + ‖τ‖) ^ (|m| - (N : ℝ)) := by
              rw [← Real.rpow_add hpos_τ]; congr 1; ring
            calc (Ck * (1 + ‖τ‖) ^ (-(N : ℝ))) * (Cp * ((2 + ‖ξ₀‖) ^ |m| * (1 + ‖τ‖) ^ |m|))
                = (Ck * Cp * (2 + ‖ξ₀‖) ^ |m|) *
                    ((1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ‖) ^ |m|) := by ring
              _ = _ := by rw [hexp]
        _ ≤ bound τ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm τ) (by linarith))
              (by positivity))
    ((integrable_one_add_norm_neg d (by linarith)).const_mul _)
    (Eventually.of_forall fun τ =>
      (hp.1.continuous.continuousAt.comp
        (continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.sub continuousAt_const))).const_smul
        (bumpKernel (d := d) R hR τ))

/-! ### Part 5: Smoothness of Smoothing Operators & Rapidly Decaying Inputs -/

lemma smooth_operator_repr {d r : ℕ} {s : ℝ} {aSym : Symbol d r} {uHat : Space d → Fiber r}
    (hu : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume)
    (ha_cont : Continuous (Function.uncurry aSym))
    (ha_smooth : ∀ ξ, ContDiff ℝ ∞ (fun x => aSym x ξ))
    (ha_dec : ∀ k M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Space d,
      ‖iteratedFDeriv ℝ k (fun y => aSym y ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ (-(M : ℝ))) :
    ∃ g : Space d → Fiber r, ContDiff ℝ ∞ g ∧
      ∀ φ : Space d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        pairing aSym uHat φ = ∫ x, φ x • g x := by
  let F : Space d → Space d → Fiber r :=
    fun x ξ => Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (aSym x ξ (uHat ξ))
  let g : Space d → Fiber r := fun x => ((2 * Real.pi) ^ (-(d : ℝ) / 2)) • ∫ ξ, F x ξ
  have hu_meas : AEStronglyMeasurable uHat volume := aestronglyMeasurable_of_weighted hu
  have hF_smooth : ∀ ξ, ContDiff ℝ ∞ (fun x => F x ξ) := fun ξ =>
    (contDiff_cexp_I_inner ξ).smul
      (((ContinuousLinearMap.apply ℂ (Fiber r) (uHat ξ)).restrictScalars ℝ).contDiff.comp (ha_smooth ξ))
  have hF_meas0 : ∀ x, AEStronglyMeasurable (fun ξ => F x ξ) volume := by
    intro x
    have hcont_e : Continuous (fun ξ : Space d => Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have ha_x : Continuous (fun ξ : Space d => aSym x ξ) :=
      ha_cont.comp (continuous_const.prodMk continuous_id)
    have happ : AEStronglyMeasurable (fun ξ => aSym x ξ (uHat ξ)) volume :=
      continuous_clm_apply.comp_aestronglyMeasurable
        (ha_x.aestronglyMeasurable.prodMk hu_meas)
    exact hcont_e.aestronglyMeasurable.smul happ
  have hF_bound : ∀ k, ∃ bound : Space d → ℝ, Integrable bound volume ∧
      ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y => F y ξ) x‖ ≤ bound ξ := by
    intro k
    obtain ⟨M, hM⟩ := exists_nat_gt ((k : ℝ) - s + (d + 1 : ℝ))
    have hdec_i : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Space d,
        ‖iteratedFDeriv ℝ i (fun y => aSym y ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ (-(M : ℝ)) :=
      fun i => ha_dec i M
    choose Ca hCa0 hCa using hdec_i
    let Ctot : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ca (k - i)
    have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hCa0 _)
    let bound : Space d → ℝ := fun ξ => Ctot * (1 + ‖ξ‖) ^ ((k : ℝ) - (M : ℝ)) * ‖uHat ξ‖
    have hbound_int : Integrable bound volume := by
      refine integrable_of_le_rpow_mul_uHat hu (α := (k : ℝ) - (M : ℝ)) ?_ (by linarith) hCtot0
        (fun ξ => ?_)
      · exact ((continuous_const.mul (continuous_one_add_norm_rpow _)).aestronglyMeasurable).mul
          hu_meas.norm
      · rw [Real.norm_of_nonneg (by positivity)]
    refine ⟨bound, hbound_int, fun x ξ => ?_⟩
    have hsmul := norm_iteratedFDeriv_smul_le (contDiff_cexp_I_inner ξ)
      (((ContinuousLinearMap.apply ℂ (Fiber r) (uHat ξ)).restrictScalars ℝ).contDiff.comp (ha_smooth ξ))
      x (n := k) (by exact_mod_cast le_top)
    refine hsmul.trans ?_
    have hpos_ξ : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun y => aSym y ξ (uHat ξ)) x‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((1 + ‖ξ‖) ^ (k : ℝ)) * (Ca (k - i) * (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖uHat ξ‖) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : (i : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have he_le : ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖ ≤
              (1 + ‖ξ‖) ^ (k : ℝ) := by
            calc ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖
                ≤ ‖ξ‖ ^ i := norm_iteratedFDeriv_cexp_I_inner_le ξ i x
              _ ≤ (1 + ‖ξ‖) ^ i := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) i
              _ = (1 + ‖ξ‖) ^ (i : ℝ) := (Real.rpow_natCast _ i).symm
              _ ≤ (1 + ‖ξ‖) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) hik
          have ha_le : ‖iteratedFDeriv ℝ (k - i) (fun y => aSym y ξ (uHat ξ)) x‖ ≤
              Ca (k - i) * (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖uHat ξ‖ := by
            let appL : (Fiber r →L[ℂ] Fiber r) →L[ℝ] Fiber r :=
              (ContinuousLinearMap.apply ℂ (Fiber r) (uHat ξ)).restrictScalars ℝ
            have happ_norm : ‖appL‖ ≤ ‖uHat ξ‖ := by
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => ?_
              simpa [appL, mul_comm] using T.le_opNorm (uHat ξ)
            have hcomp := appL.norm_iteratedFDeriv_comp_left (x := x) (ha_smooth ξ).contDiffAt
              (n := k - i) (WithTop.coe_le_coe.mpr le_top)
            calc ‖iteratedFDeriv ℝ (k - i) (fun y => aSym y ξ (uHat ξ)) x‖
                ≤ ‖appL‖ * ‖iteratedFDeriv ℝ (k - i) (fun y => aSym y ξ) x‖ := hcomp
              _ ≤ ‖uHat ξ‖ * (Ca (k - i) * (1 + ‖ξ‖) ^ (-(M : ℝ))) :=
                  mul_le_mul happ_norm (hCa (k - i) x ξ) (norm_nonneg _) (norm_nonneg _)
              _ = Ca (k - i) * (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖uHat ξ‖ := by ring
          have h1 : (k.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖ ≤
              (k.choose i : ℝ) * (1 + ‖ξ‖) ^ (k : ℝ) :=
            mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg _)
          exact mul_le_mul h1 ha_le (norm_nonneg _) (by positivity)
      _ = bound ξ := by
          dsimp only [bound, Ctot]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hexp : (1 + ‖ξ‖) ^ (k : ℝ) * (1 + ‖ξ‖) ^ (-(M : ℝ)) =
              (1 + ‖ξ‖) ^ ((k : ℝ) - (M : ℝ)) := by
            rw [← Real.rpow_add hpos_ξ, sub_eq_add_neg]
          calc (k.choose i : ℝ) * (1 + ‖ξ‖) ^ (k : ℝ) * (Ca (k - i) * (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖uHat ξ‖)
              = (k.choose i : ℝ) * Ca (k - i) * ((1 + ‖ξ‖) ^ (k : ℝ) * (1 + ‖ξ‖) ^ (-(M : ℝ))) * ‖uHat ξ‖ := by ring
            _ = _ := by rw [hexp]
  have hg_smooth : ContDiff ℝ ∞ g :=
    (contDiff_integral_of_dominated hF_smooth hF_meas0 hF_bound).1.const_smul _
  refine ⟨g, hg_smooth, fun φ hφ_smooth hφ_supp => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (-s + (d + 1 : ℝ))
  obtain ⟨C0, hC0, hdec0⟩ := ha_dec 0 M
  have hdec0' : ∀ x ξ : Space d, ‖aSym x ξ‖ ≤ C0 * (1 + ‖ξ‖) ^ (-(M : ℝ)) := fun x ξ => by
    simpa [norm_iteratedFDeriv_zero] using hdec0 x ξ
  let H : Space d × Space d → Fiber r :=
    fun z => (φ z.2 * Complex.exp (Complex.I * (⟪z.2, z.1⟫_ℝ : ℂ))) • (aSym z.2 z.1 (uHat z.1))
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
    have h1 : Continuous (fun z : Space d × Space d =>
        φ z.2 * Complex.exp (Complex.I * (⟪z.2, z.1⟫_ℝ : ℂ))) :=
      (hφ_smooth.continuous.comp continuous_snd).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst))))
    have h2 : Continuous (fun z : Space d × Space d => aSym z.2 z.1) :=
      ha_cont.comp (continuous_snd.prodMk continuous_fst)
    have h3 : AEStronglyMeasurable (fun z : Space d × Space d => uHat z.1) (volume.prod volume) :=
      hu_meas.comp_fst
    have h4 : AEStronglyMeasurable (fun z : Space d × Space d => aSym z.2 z.1 (uHat z.1))
        (volume.prod volume) :=
      continuous_clm_apply.comp_aestronglyMeasurable
        (h2.aestronglyMeasurable.prodMk h3)
    exact h1.aestronglyMeasurable.smul h4
  have hφ_int : Integrable (fun x : Space d => ‖φ x‖) volume :=
    (hφ_smooth.continuous.integrable_of_hasCompactSupport hφ_supp).norm
  have hξ_int : Integrable (fun ξ : Space d => C0 * (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖uHat ξ‖) volume := by
    refine integrable_of_le_rpow_mul_uHat hu (α := -(M : ℝ)) ?_ (by linarith) hC0 (fun ξ => ?_)
    · exact ((continuous_const.mul (continuous_one_add_norm_rpow _)).aestronglyMeasurable).mul
        hu_meas.norm
    · rw [Real.norm_of_nonneg (by positivity)]
  have hH_int : Integrable H (volume.prod volume) := by
    refine (hξ_int.mul_prod hφ_int).mono' hH_meas (Eventually.of_forall fun ⟨ξ, x⟩ => ?_)
    dsimp only [H]
    rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    calc ‖φ x‖ * ‖aSym x ξ (uHat ξ)‖
        ≤ ‖φ x‖ * (‖aSym x ξ‖ * ‖uHat ξ‖) := by gcongr; exact (aSym x ξ).le_opNorm _
      _ ≤ ‖φ x‖ * (C0 * (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖uHat ξ‖) := by gcongr; exact hdec0' x ξ
      _ = (C0 * (1 + ‖ξ‖) ^ (-(M : ℝ)) * ‖uHat ξ‖) * ‖φ x‖ := by ring
  have hswap := integral_integral_swap (f := fun ξ x => H (ξ, x)) hH_int
  have hstep1 : ∀ ξ : Space d,
      (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • aSym x ξ) (uHat ξ) =
        ∫ x : Space d, H (ξ, x) := by
    intro ξ
    have hint_x : Integrable
        (fun x : Space d => (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • aSym x ξ) volume :=
      integrable_smul_normed (hφ_smooth.continuous.mul (contDiff_cexp_I_inner ξ).continuous)
        (ha_smooth ξ).continuous hφ_supp.mul_right
    exact integral_apply_normed hint_x (uHat ξ)
  dsimp only [pairing, g]
  simp_rw [hstep1]
  rw [hswap]
  have hstep2 : ∀ x : Space d, ∫ ξ : Space d, H (ξ, x) = φ x • ∫ ξ : Space d, F x ξ := by
    intro x
    have heq : ∀ ξ, H (ξ, x) = φ x • F x ξ := fun ξ => by
      simp [H, F, smul_smul]
    simp_rw [heq, integral_smul]
  simp_rw [hstep2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_comm]

lemma smooth_rapid_uHat_repr {d r : ℕ} {m : ℝ} {p : Symbol d r} (hp : IsSymbol m p)
    {wHat : Space d → Fiber r} (hw_cont : Continuous wHat)
    (hw_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space d, ‖wHat ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(N : ℝ))) :
    ContDiff ℝ ∞ (fun x : Space d =>
      ((2 * Real.pi) ^ (-(d : ℝ) / 2)) •
        ∫ ξ : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (p x ξ (wHat ξ))) ∧
    ∀ φ : Space d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      pairing p wHat φ = ∫ x : Space d, φ x • (((2 * Real.pi) ^ (-(d : ℝ) / 2)) •
        ∫ ξ : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (p x ξ (wHat ξ))) := by
  let F : Space d → Space d → Fiber r :=
    fun x ξ => Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (p x ξ (wHat ξ))
  have hF_smooth : ∀ ξ, ContDiff ℝ ∞ (fun x => F x ξ) := fun ξ =>
    (contDiff_cexp_I_inner ξ).smul
      (((ContinuousLinearMap.apply ℂ (Fiber r) (wHat ξ)).restrictScalars ℝ).contDiff.comp
        (hp.1.comp (contDiff_id.prodMk contDiff_const)))
  have hF_meas0 : ∀ x, AEStronglyMeasurable (fun ξ => F x ξ) volume := by
    intro x
    have hcont : Continuous (fun ξ : Space d => F x ξ) := by
      refine (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).smul ?_
      exact continuous_clm_apply.comp
        ((hp.1.continuous.comp (continuous_const.prodMk continuous_id)).prodMk hw_cont)
    exact hcont.aestronglyMeasurable
  have hF_bound : ∀ k, ∃ bound : Space d → ℝ, Integrable bound volume ∧
      ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y => F y ξ) x‖ ≤ bound ξ := by
    intro k
    obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) + m + (d + 1 : ℝ))
    obtain ⟨Cw, hCw0, hCw⟩ := hw_dec N
    have hp_i : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Space d,
        ‖iteratedFDeriv ℝ i (fun y => p y ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ m := by
      intro i
      obtain ⟨C, hC0, hC⟩ := hp.2 i 0
      exact ⟨C, hC0, fun x ξ => by simpa [norm_iteratedFDeriv_zero] using hC x ξ⟩
    choose Cp hCp0 hCp using hp_i
    let Ctot : ℝ := (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cp (k - i)) * Cw
    have hCtot0 : 0 ≤ Ctot := mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hCp0 _)) hCw0
    refine ⟨fun ξ => Ctot * (1 + ‖ξ‖) ^ (-(d + 1 : ℝ)),
      (integrable_one_add_norm_neg d (by linarith)).const_mul Ctot, fun x ξ => ?_⟩
    have hp_x : ContDiff ℝ ∞ (fun y => p y ξ) := hp.1.comp (contDiff_id.prodMk contDiff_const)
    have hsmul := norm_iteratedFDeriv_smul_le (contDiff_cexp_I_inner ξ)
      (((ContinuousLinearMap.apply ℂ (Fiber r) (wHat ξ)).restrictScalars ℝ).contDiff.comp hp_x)
      x (n := k) (by exact_mod_cast le_top)
    refine hsmul.trans ?_
    have hpos_ξ : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun y => p y ξ (wHat ξ)) x‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((1 + ‖ξ‖) ^ (k : ℝ)) * (Cp (k - i) * (1 + ‖ξ‖) ^ m * (Cw * (1 + ‖ξ‖) ^ (-(N : ℝ)))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : (i : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have he_le : ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖ ≤
              (1 + ‖ξ‖) ^ (k : ℝ) := by
            calc ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x‖
                ≤ ‖ξ‖ ^ i := norm_iteratedFDeriv_cexp_I_inner_le ξ i x
              _ ≤ (1 + ‖ξ‖) ^ i := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) i
              _ = (1 + ‖ξ‖) ^ (i : ℝ) := (Real.rpow_natCast _ i).symm
              _ ≤ (1 + ‖ξ‖) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) hik
          have hp_le : ‖iteratedFDeriv ℝ (k - i) (fun y => p y ξ (wHat ξ)) x‖ ≤
              Cp (k - i) * (1 + ‖ξ‖) ^ m * (Cw * (1 + ‖ξ‖) ^ (-(N : ℝ))) := by
            let appL : (Fiber r →L[ℂ] Fiber r) →L[ℝ] Fiber r :=
              (ContinuousLinearMap.apply ℂ (Fiber r) (wHat ξ)).restrictScalars ℝ
            have happ_norm : ‖appL‖ ≤ ‖wHat ξ‖ := by
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => ?_
              simpa [appL, mul_comm] using T.le_opNorm (wHat ξ)
            have hcomp := appL.norm_iteratedFDeriv_comp_left (x := x) hp_x.contDiffAt
              (n := k - i) (WithTop.coe_le_coe.mpr le_top)
            calc ‖iteratedFDeriv ℝ (k - i) (fun y => p y ξ (wHat ξ)) x‖
                ≤ ‖appL‖ * ‖iteratedFDeriv ℝ (k - i) (fun y => p y ξ) x‖ := hcomp
              _ ≤ (Cw * (1 + ‖ξ‖) ^ (-(N : ℝ))) * (Cp (k - i) * (1 + ‖ξ‖) ^ m) :=
                  mul_le_mul (happ_norm.trans (hCw ξ)) (hCp (k - i) x ξ) (norm_nonneg _) (by positivity)
              _ = Cp (k - i) * (1 + ‖ξ‖) ^ m * (Cw * (1 + ‖ξ‖) ^ (-(N : ℝ))) := by ring
          exact mul_le_mul (mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg _)) hp_le
            (norm_nonneg _) (by positivity)
      _ = Ctot * (1 + ‖ξ‖) ^ ((k : ℝ) + m - (N : ℝ)) := by
          dsimp only [Ctot]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hexp : (1 + ‖ξ‖) ^ (k : ℝ) * (1 + ‖ξ‖) ^ m * (1 + ‖ξ‖) ^ (-(N : ℝ)) =
              (1 + ‖ξ‖) ^ ((k : ℝ) + m - (N : ℝ)) := by
            rw [← Real.rpow_add hpos_ξ, ← Real.rpow_add hpos_ξ, sub_eq_add_neg]
          calc (k.choose i : ℝ) * (1 + ‖ξ‖) ^ (k : ℝ) *
                  (Cp (k - i) * (1 + ‖ξ‖) ^ m * (Cw * (1 + ‖ξ‖) ^ (-(N : ℝ))))
              = (k.choose i : ℝ) * Cp (k - i) * Cw *
                  ((1 + ‖ξ‖) ^ (k : ℝ) * (1 + ‖ξ‖) ^ m * (1 + ‖ξ‖) ^ (-(N : ℝ))) := by ring
            _ = _ := by rw [hexp]
      _ ≤ Ctot * (1 + ‖ξ‖) ^ (-(d + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (by linarith)) hCtot0
  refine ⟨(contDiff_integral_of_dominated hF_smooth hF_meas0 hF_bound).1.const_smul _,
    fun φ hφ_smooth hφ_supp => ?_⟩
  obtain ⟨Cp0, hCp0, hp0⟩ := hp.2 0 0
  obtain ⟨N, hN⟩ := exists_nat_gt (m + (d + 1 : ℝ))
  obtain ⟨Cw, hCw0, hCw⟩ := hw_dec N
  let H : Space d × Space d → Fiber r :=
    fun z => (φ z.2 * Complex.exp (Complex.I * (⟪z.2, z.1⟫_ℝ : ℂ))) • (p z.2 z.1 (wHat z.1))
  have hH_cont : Continuous H := by
    refine ((hφ_smooth.continuous.comp continuous_snd).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_snd.inner continuous_fst))))).smul ?_
    exact continuous_clm_apply.comp
      ((hp.1.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
        (hw_cont.comp continuous_fst))
  have hφ_int : Integrable (fun x : Space d => ‖φ x‖) volume :=
    (hφ_smooth.continuous.integrable_of_hasCompactSupport hφ_supp).norm
  have hξ_int : Integrable (fun ξ : Space d => (Cp0 * Cw) * (1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) volume :=
    (integrable_one_add_norm_neg d (by linarith)).const_mul _
  have hH_int : Integrable H (volume.prod volume) := by
    refine (hξ_int.mul_prod hφ_int).mono' hH_cont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨ξ, x⟩ => ?_)
    dsimp only [H]
    rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have h0 : ‖p x ξ‖ ≤ Cp0 * (1 + ‖ξ‖) ^ m := by
      simpa [norm_iteratedFDeriv_zero] using hp0 x ξ
    have hpos_ξ : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
    calc ‖φ x‖ * ‖p x ξ (wHat ξ)‖
        ≤ ‖φ x‖ * (‖p x ξ‖ * ‖wHat ξ‖) := by gcongr; exact (p x ξ).le_opNorm _
      _ ≤ ‖φ x‖ * ((Cp0 * (1 + ‖ξ‖) ^ m) * (Cw * (1 + ‖ξ‖) ^ (-(N : ℝ)))) := by
          gcongr; exact hCw ξ
      _ = ((Cp0 * Cw) * (1 + ‖ξ‖) ^ (m - (N : ℝ))) * ‖φ x‖ := by
          have hexp : (1 + ‖ξ‖) ^ m * (1 + ‖ξ‖) ^ (-(N : ℝ)) = (1 + ‖ξ‖) ^ (m - (N : ℝ)) := by
            rw [← Real.rpow_add hpos_ξ, sub_eq_add_neg]
          calc ‖φ x‖ * ((Cp0 * (1 + ‖ξ‖) ^ m) * (Cw * (1 + ‖ξ‖) ^ (-(N : ℝ))))
              = ((Cp0 * Cw) * ((1 + ‖ξ‖) ^ m * (1 + ‖ξ‖) ^ (-(N : ℝ)))) * ‖φ x‖ := by ring
            _ = _ := by rw [hexp]
      _ ≤ ((Cp0 * Cw) * (1 + ‖ξ‖) ^ (-(d + 1 : ℝ))) * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (by linarith))
              (mul_nonneg hCp0 hCw0))
            (norm_nonneg _)
  have hswap := integral_integral_swap (f := fun ξ x => H (ξ, x)) hH_int
  have hstep1 : ∀ ξ : Space d,
      (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (wHat ξ) =
        ∫ x : Space d, H (ξ, x) := by
    intro ξ
    have hint_x : Integrable
        (fun x : Space d => (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) volume :=
      integrable_smul_normed (hφ_smooth.continuous.mul (contDiff_cexp_I_inner ξ).continuous)
        (hp.1.continuous.comp (continuous_id.prodMk continuous_const)) hφ_supp.mul_right
    exact integral_apply_normed hint_x (wHat ξ)
  dsimp only [pairing]
  simp_rw [hstep1]
  rw [hswap]
  have hstep2 : ∀ x : Space d, ∫ ξ : Space d, H (ξ, x) = φ x • ∫ ξ : Space d, F x ξ := fun x => by
    have heq : ∀ ξ, H (ξ, x) = φ x • F x ξ := fun ξ => by simp [H, F, smul_smul]
    simp_rw [heq, integral_smul]
  simp_rw [hstep2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [F]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_comm]

lemma isSymbol_id (d r : ℕ) :
    IsSymbol (0 : ℝ) (fun (_ _ : Space d) => ContinuousLinearMap.id ℂ (Fiber r)) := by
  refine ⟨contDiff_const, fun a b => ?_⟩
  cases a with
  | zero =>
    cases b with
    | zero =>
      refine ⟨‖ContinuousLinearMap.id ℂ (Fiber r)‖, norm_nonneg _, fun x ξ => ?_⟩
      simp [norm_iteratedFDeriv_zero]
    | succ b =>
      refine ⟨0, le_rfl, fun x ξ => ?_⟩
      have hconst : (fun η : Space d =>
          iteratedFDeriv ℝ 0 (fun _ : Space d => ContinuousLinearMap.id ℂ (Fiber r)) x) =
          fun _ => iteratedFDeriv ℝ 0 (fun _ : Space d => ContinuousLinearMap.id ℂ (Fiber r)) x := rfl
      rw [hconst, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b)]
      simp
  | succ a =>
    refine ⟨0, le_rfl, fun x ξ => ?_⟩
    have hzero : (fun η : Space d =>
        iteratedFDeriv ℝ (a + 1) (fun _ : Space d => ContinuousLinearMap.id ℂ (Fiber r)) x) =
        fun _ => 0 := by
      ext η v
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero a)]
      simp
    rw [hzero, iteratedFDeriv_fun_zero]
    simp

lemma norm_integral_symbol_le_gen {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : ℝ} {p : Space d → Space d → E}
    (hp_smooth : ∀ η, ContDiff ℝ ∞ (fun x => p x η))
    (hp_bound : ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x η : Space d,
      ‖iteratedFDeriv ℝ a (fun y => p y η) x‖ ≤ C * (1 + ‖η‖) ^ m)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ξ : Space d,
      ‖∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x η‖ ≤
        C * (1 + ‖ξ‖) ^ (-(N : ℝ)) * (1 + ‖η‖) ^ m := by
  choose Cp hCp0 hCp using hp_bound
  let Csum : ℝ := ∑ j ∈ Finset.range (N + 1),
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cp (j - i) *
      ∫ x : Space d, ‖iteratedFDeriv ℝ i φ x‖
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp0 _))
      (integral_nonneg fun _ => norm_nonneg _)
  let C : ℝ := 2 ^ (N + 1) * (4 * Real.pi) ^ N * Csum
  refine ⟨C, by positivity, fun η ξ => ?_⟩
  let F : Space d → E := fun x => φ x • p x η
  have hF_smooth : ContDiff ℝ ∞ F := hφ_smooth.smul (hp_smooth η)
  have hF_supp : HasCompactSupport F := hφ_supp.smul_right
  have heq : ∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x η =
      ∫ x : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • F x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F, mul_comm, smul_smul]
  rw [heq]
  have hbound := norm_integral_cexp_I_inner_smul_le hF_smooth hF_supp N ξ
  have hsum_le : ∑ j ∈ Finset.range (N + 1), ∫ x : Space d, ‖iteratedFDeriv ℝ j F x‖ ≤
      Csum * (1 + ‖η‖) ^ m := by
    dsimp only [Csum]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hint_j : ∀ i ∈ Finset.range (j + 1),
        Integrable (fun x : Space d =>
          ((j.choose i : ℝ) * Cp (j - i) * (1 + ‖η‖) ^ m) * ‖iteratedFDeriv ℝ i φ x‖) volume := by
      intro i _
      have hcont : Continuous (fun x : Space d => ‖iteratedFDeriv ℝ i φ x‖) :=
        (hφ_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
      exact (hcont.integrable_of_hasCompactSupport (hφ_supp.iteratedFDeriv _).norm).const_mul _
    have hpt : ∀ x : Space d, ‖iteratedFDeriv ℝ j F x‖ ≤
        ∑ i ∈ Finset.range (j + 1),
          ((j.choose i : ℝ) * Cp (j - i) * (1 + ‖η‖) ^ m) * ‖iteratedFDeriv ℝ i φ x‖ := by
      intro x
      have hsm := norm_iteratedFDeriv_smul_le hφ_smooth (hp_smooth η) x (n := j)
        (WithTop.coe_le_coe.mpr le_top)
      refine hsm.trans (Finset.sum_le_sum fun i _ => ?_)
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ x‖ * ‖iteratedFDeriv ℝ (j - i) (fun y => p y η) x‖
          ≤ (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ x‖ * (Cp (j - i) * (1 + ‖η‖) ^ m) := by
            gcongr; exact hCp (j - i) x η
        _ = ((j.choose i : ℝ) * Cp (j - i) * (1 + ‖η‖) ^ m) * ‖iteratedFDeriv ℝ i φ x‖ := by ring
    calc ∫ x : Space d, ‖iteratedFDeriv ℝ j F x‖
        ≤ ∫ x : Space d, ∑ i ∈ Finset.range (j + 1),
            ((j.choose i : ℝ) * Cp (j - i) * (1 + ‖η‖) ^ m) * ‖iteratedFDeriv ℝ i φ x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_finsetSum _ hint_j) (Eventually.of_forall hpt)
      _ = ∑ i ∈ Finset.range (j + 1),
            ∫ x : Space d, ((j.choose i : ℝ) * Cp (j - i) * (1 + ‖η‖) ^ m) *
              ‖iteratedFDeriv ℝ i φ x‖ := integral_finsetSum _ hint_j
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cp (j - i) *
            ∫ x : Space d, ‖iteratedFDeriv ℝ i φ x‖) * (1 + ‖η‖) ^ m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]; ring
  have hpos_ξ : 0 < (1 + ‖ξ‖) ^ N := pow_pos (one_add_norm_pos ξ) N
  rw [Real.rpow_neg (one_add_norm_pos ξ).le, Real.rpow_natCast, mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ hpos_ξ, mul_comm]
  refine hbound.trans ?_
  calc 2 ^ (N + 1) * (4 * Real.pi) ^ N *
          ∑ j ∈ Finset.range (N + 1), ∫ x : Space d, ‖iteratedFDeriv ℝ j F x‖
      ≤ 2 ^ (N + 1) * (4 * Real.pi) ^ N * (Csum * (1 + ‖η‖) ^ m) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C * (1 + ‖η‖) ^ m := by dsimp only [C]; ring

lemma norm_integral_symbol_le {d r : ℕ} {m : ℝ} {p : Symbol d r} (hp : IsSymbol m p)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ξ : Space d,
      ‖∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x η‖ ≤
        C * (1 + ‖ξ‖) ^ (-(N : ℝ)) * (1 + ‖η‖) ^ m :=
  norm_integral_symbol_le_gen
    (fun η => hp.1.comp (contDiff_id.prodMk contDiff_const))
    (fun a => by
      obtain ⟨C, hC0, hC⟩ := hp.2 a 0
      exact ⟨C, hC0, fun x η => by simpa [norm_iteratedFDeriv_zero] using hC x η⟩)
    hφ_smooth hφ_supp N

lemma integrable_pairing_integrand {d r : ℕ} {m s : ℝ} {p : Symbol d r} (hp : IsSymbol m p)
    {uHat : Space d → Fiber r} (hu : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun ξ : Space d =>
      (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (uHat ξ)) volume := by
  obtain ⟨N, hN⟩ := exists_nat_gt (m - s + (d + 1 : ℝ))
  obtain ⟨C, hC0, hC⟩ := norm_integral_symbol_le hp hφ_smooth hφ_supp N
  have hA_cont : Continuous (fun ξ : Space d =>
      ∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    obtain ⟨Cp0, hCp0, hp0⟩ := hp.2 0 0
    let bound : Space d → ℝ := fun x => ‖φ x‖ * (Cp0 * (2 + ‖ξ₀‖) ^ |m|)
    refine continuousAt_of_dominated (bound := bound)
      (Eventually.of_forall fun ξ =>
        ((hφ_smooth.continuous.mul (contDiff_cexp_I_inner ξ).continuous).smul
          (hp.1.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (by
        filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
        refine Eventually.of_forall fun x => ?_
        rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
        have h0 : ‖p x ξ‖ ≤ Cp0 * (1 + ‖ξ‖) ^ m := by
          simpa [norm_iteratedFDeriv_zero] using hp0 x ξ
        have hξ_le : 1 + ‖ξ‖ ≤ 2 + ‖ξ₀‖ := by
          have hdist : ‖ξ - ξ₀‖ < 1 := by simpa [dist_eq_norm] using hξ
          have htri : ‖ξ‖ ≤ ‖ξ - ξ₀‖ + ‖ξ₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (ξ - ξ₀) ξ₀
          linarith
        have hrpow : (1 + ‖ξ‖) ^ m ≤ (2 + ‖ξ₀‖) ^ |m| := by
          calc (1 + ‖ξ‖) ^ m ≤ (1 + ‖ξ‖) ^ |m| :=
                Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (le_abs_self m)
            _ ≤ (2 + ‖ξ₀‖) ^ |m| :=
                Real.rpow_le_rpow (one_add_norm_pos ξ).le hξ_le (abs_nonneg m)
        exact mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left hrpow hCp0))
          (norm_nonneg _))
      ((hφ_smooth.continuous.integrable_of_hasCompactSupport hφ_supp).norm.mul_const _)
      (Eventually.of_forall fun x =>
        (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.inner continuousAt_id))))).smul
          (hp.1.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)))
  have hmeas : AEStronglyMeasurable (fun ξ : Space d =>
      (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (uHat ξ)) volume :=
    continuous_clm_apply.comp_aestronglyMeasurable
      (hA_cont.aestronglyMeasurable.prodMk (aestronglyMeasurable_of_weighted hu))
  refine integrable_of_le_rpow_mul_uHat hu (α := m - (N : ℝ)) hmeas (by linarith) hC0 (fun ξ => ?_)
  have hpos_ξ : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
  calc ‖(∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (uHat ξ)‖
      ≤ ‖∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ‖ * ‖uHat ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * (1 + ‖ξ‖) ^ (-(N : ℝ)) * (1 + ‖ξ‖) ^ m) * ‖uHat ξ‖ :=
        mul_le_mul_of_nonneg_right (hC ξ ξ) (norm_nonneg _)
    _ = C * (1 + ‖ξ‖) ^ (m - (N : ℝ)) * ‖uHat ξ‖ := by
        have hexp : (1 + ‖ξ‖) ^ (-(N : ℝ)) * (1 + ‖ξ‖) ^ m = (1 + ‖ξ‖) ^ (m - (N : ℝ)) := by
          rw [← Real.rpow_add hpos_ξ]; congr 1; ring
        rw [mul_assoc C, hexp]

lemma pairing_sub_uHat {d r : ℕ} {m s : ℝ} {p : Symbol d r} (hp : IsSymbol m p)
    {uHat wHat : Space d → Fiber r}
    (hu : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume)
    (hw : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • wHat ξ) 2 volume)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    pairing p (fun ξ => uHat ξ - wHat ξ) φ = pairing p uHat φ - pairing p wHat φ := by
  dsimp only [pairing]
  rw [← smul_sub]
  congr 1
  simp_rw [map_sub]
  exact integral_sub (integrable_pairing_integrand hp hu hφ_smooth hφ_supp)
    (integrable_pairing_integrand hp hw hφ_smooth hφ_supp)

lemma pairing_finset_sum_phi {d r : ℕ} {m s : ℝ} {ι : Type*} {p : Symbol d r} (hp : IsSymbol m p)
    {uHat : Space d → Fiber r} (hu : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume)
    (t : Finset ι) (φ : ι → Space d → ℂ)
    (hφ_smooth : ∀ i ∈ t, ContDiff ℝ ∞ (φ i))
    (hφ_supp : ∀ i ∈ t, HasCompactSupport (φ i)) :
    pairing p uHat (fun x => ∑ i ∈ t, φ i x) = ∑ i ∈ t, pairing p uHat (φ i) := by
  dsimp only [pairing]
  rw [← Finset.smul_sum]
  congr 1
  have hinner : ∀ ξ : Space d,
      (∫ x : Space d, ((∑ i ∈ t, φ i x) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (uHat ξ) =
        ∑ i ∈ t, (∫ x : Space d, (φ i x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (uHat ξ) := by
    intro ξ
    have hrew : ∀ x : Space d,
        ((∑ i ∈ t, φ i x) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ =
          ∑ i ∈ t, (φ i x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ := fun x => by
      ext v
      simp [Finset.sum_mul, Finset.sum_smul]
    simp_rw [hrew]
    have hint_i : ∀ i ∈ t, Integrable
        (fun x : Space d => (φ i x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) volume :=
      fun i hi => integrable_smul_normed
        ((hφ_smooth i hi).continuous.mul (contDiff_cexp_I_inner ξ).continuous)
        (hp.1.continuous.comp (continuous_id.prodMk continuous_const))
        (hφ_supp i hi).mul_right
    rw [integral_finsetSum t hint_i]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [hinner]
  exact integral_finsetSum t fun i hi =>
    integrable_pairing_integrand hp hu (hφ_smooth i hi) (hφ_supp i hi)

/-! ### Part 6: Vanishing of `pairing (qSym R hR p) uHat₂ φ` on `ball x₀ R` -/

def psiKer {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (hR : 0 < R) (p : Space d → Space d → E) (φ : Space d → ℂ) (η y : Space d) : E :=
  ∫ x : Space d,
    (φ x * bumpChi R hR (x - y) * Complex.exp (Complex.I * (⟪x - y, η⟫_ℝ : ℂ))) • p x η

def phiKer {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (hR : 0 < R) (p : Space d → Space d → E) (φ : Space d → ℂ) (η ξ : Space d) : E :=
  ∫ y : Space d, Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • psiKer R hR p φ η y

lemma psiKer_supp_and_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (hR : 0 < R) (p : Space d → Space d → E) {x₀ : Space d}
    {φ : Space d → ℂ} (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ ball x₀ R)
    (η : Space d) :
    HasCompactSupport (psiKer R hR p φ η) ∧ tsupport (psiKer R hR p φ η) ⊆ ball x₀ (2 * R) := by
  let χ₀ := bumpChi (d := d) R hR
  let K : Set (Space d) :=
    (fun z : Space d × Space d => z.1 - z.2) '' (tsupport φ ×ˢ tsupport χ₀)
  have hK_compact : IsCompact K :=
    (hφ_supp.prod (bumpChi_hasCompactSupport R hR)).image (continuous_fst.sub continuous_snd)
  have hsupp_sub : Function.support (psiKer R hR p φ η) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    dsimp only [psiKer]
    have hzero : ∀ x : Space d,
        (φ x * χ₀ (x - y) * Complex.exp (Complex.I * (⟪x - y, η⟫_ℝ : ℂ))) • p x η = 0 := by
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hxy : x - y ∉ tsupport χ₀ := fun hmem => hyK ⟨(x, x - y), ⟨hx, hmem⟩, by simp⟩
        have hχ0 : χ₀ (x - y) = 0 := image_eq_zero_of_notMem_tsupport hxy
        simp [hχ0]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hφ0]
    simp [χ₀, hzero]
  have htsupp_sub_K : tsupport (psiKer R hR p φ η) ⊆ K :=
    closure_minimal hsupp_sub hK_compact.isClosed
  have hK_sub : K ⊆ ball x₀ (2 * R) := by
    rintro y ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hφ_sub hx
    have hz' : ‖z‖ < R := by simpa [mem_ball, dist_eq_norm] using bumpChi_tsupport_subset R hR hz
    rw [mem_ball, dist_eq_norm]
    have heq : x - z - x₀ = (x - x₀) - z := by abel
    rw [heq]
    calc ‖(x - x₀) - z‖ ≤ ‖x - x₀‖ + ‖z‖ := norm_sub_le _ _
      _ < R + R := add_lt_add hx' hz'
      _ = 2 * R := by ring
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK_compact hsupp_sub,
    htsupp_sub_K.trans hK_sub⟩

lemma psiKer_smooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : ℝ) (hR : 0 < R) {p : Space d → Space d → E} (hp_cont : Continuous (Function.uncurry p))
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (η : Space d) :
    ContDiff ℝ ∞ (psiKer R hR p φ η) := by
  let χ₀ := bumpChi (d := d) R hR
  let hη : Space d → ℂ := fun z => χ₀ z * Complex.exp (Complex.I * (⟪z, η⟫_ℝ : ℂ))
  have hhη_smooth : ContDiff ℝ ∞ hη := (bumpChi_smooth R hR).mul (contDiff_cexp_I_inner η)
  have hhη_supp : HasCompactSupport hη := (bumpChi_hasCompactSupport R hR).mul_right
  let G : Space d → Space d → E := fun y x => hη (x - y) • (φ x • p x η)
  have hΨ_eq : psiKer R hR p φ η = fun y => ∫ x : Space d, G y x := by
    funext y
    dsimp only [psiKer, G, hη, χ₀]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_smul]; congr 1; ring
  rw [hΨ_eq]
  have hG_smooth : ∀ x, ContDiff ℝ ∞ (fun y => G y x) := fun x =>
    (hhη_smooth.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hp_x_cont : Continuous (fun x : Space d => p x η) :=
    hp_cont.comp (continuous_id.prodMk continuous_const)
  have hG_meas0 : ∀ y, AEStronglyMeasurable (fun x => G y x) volume := fun y =>
    ((hhη_smooth.continuous.comp (continuous_id.sub continuous_const)).smul
      (hφ_smooth.continuous.smul hp_x_cont)).aestronglyMeasurable
  have hG_bound : ∀ l, ∃ g : Space d → ℝ, Integrable g volume ∧
      ∀ y x, ‖iteratedFDeriv ℝ l (fun z => G z x) y‖ ≤ g x := by
    intro l
    have hcont_l : Continuous (fun z : Space d => ‖iteratedFDeriv ℝ l hη z‖) :=
      (hhη_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨z₀, hz₀⟩ := hcont_l.exists_forall_ge_of_hasCompactSupport (hhη_supp.iteratedFDeriv l).norm
    let M_l : ℝ := ‖iteratedFDeriv ℝ l hη z₀‖
    have hint_x : Integrable (fun x : Space d => M_l * ‖φ x • p x η‖) volume :=
      ((hφ_smooth.continuous.smul hp_x_cont).norm.integrable_of_hasCompactSupport
        hφ_supp.smul_right.norm).const_mul M_l
    refine ⟨fun x => M_l * ‖φ x • p x η‖, hint_x, fun y x => ?_⟩
    have hsm := iteratedFDeriv_smul_const_apply
      (f := fun z : Space d => hη (x - z))
      (v := φ x • p x η) (i := l) (x := y)
      ((hhη_smooth.comp (contDiff_const.sub contDiff_id)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    have hnorm_sm : ‖iteratedFDeriv ℝ l (fun z => G z x) y‖ ≤
        ‖iteratedFDeriv ℝ l (fun z => hη (x - z)) y‖ * ‖φ x • p x η‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      have happ : iteratedFDeriv ℝ l (fun z => G z x) y v =
          (iteratedFDeriv ℝ l (fun z => hη (x - z)) y v) • (φ x • p x η) := by
        have h1 := congr_arg (fun M : Space d [×l]→L[ℝ] E => M v) hsm
        simpa [G] using h1
      rw [happ, norm_smul]
      calc ‖iteratedFDeriv ℝ l (fun z => hη (x - z)) y v‖ * ‖φ x • p x η‖
          ≤ (‖iteratedFDeriv ℝ l (fun z => hη (x - z)) y‖ * ∏ j, ‖v j‖) * ‖φ x • p x η‖ :=
            mul_le_mul_of_nonneg_right ((iteratedFDeriv ℝ l (fun z => hη (x - z)) y).le_opNorm v)
              (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ l (fun z => hη (x - z)) y‖ * ‖φ x • p x η‖ * ∏ j, ‖v j‖ := by ring
    have hcomp_neg : ‖iteratedFDeriv ℝ l (fun z => hη (x - z)) y‖ =
        ‖iteratedFDeriv ℝ l hη (x - y)‖ := by
      have hsub_eq : (fun z : Space d => hη (x - z)) =
          (fun w : Space d => hη (w + x)) ∘ (LinearIsometryEquiv.neg ℝ (E := Space d)) := by
        ext z; simp [sub_eq_add_neg, add_comm]
      rw [hsub_eq]
      have hneg := (LinearIsometryEquiv.neg ℝ (E := Space d)).norm_iteratedFDerivWithin_comp_right
        (f := fun w : Space d => hη (w + x)) (s := Set.univ) (i := l) uniqueDiffOn_univ
        (x := y) (Set.mem_univ _)
      simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hneg
      rw [hneg]
      simp only [LinearIsometryEquiv.coe_neg, iteratedFDeriv_comp_add_right]
      simp [sub_eq_add_neg, add_comm]
    rw [hcomp_neg] at hnorm_sm
    exact hnorm_sm.trans (mul_le_mul_of_nonneg_right (hz₀ (x - y)) (norm_nonneg _))
  exact (contDiff_integral_of_dominated hG_smooth hG_meas0 hG_bound).1

lemma phiKer_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : ℝ) (hR : 0 < R) {p : Space d → Space d → E} (hp_cont : Continuous (Function.uncurry p))
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (η ξ : Space d) :
    phiKer R hR p φ η ξ =
      ((2 * Real.pi) ^ (d : ℝ)) • (bumpKernel (d := d) R hR (ξ - η) •
        ∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x η) := by
  let χ₀ := bumpChi (d := d) R hR
  let k := bumpKernel (d := d) R hR
  let Hxy : Space d × Space d → E := fun z =>
    (φ z.2 * χ₀ (z.2 - z.1) * Complex.exp (Complex.I * (⟪z.1, ξ⟫_ℝ : ℂ)) *
      Complex.exp (Complex.I * (⟪z.2 - z.1, η⟫_ℝ : ℂ))) • p z.2 η
  have hHxy_cont : Continuous Hxy := by
    refine ((((hφ_smooth.continuous.comp continuous_snd).mul
      ((bumpChi_smooth R hR).continuous.comp (continuous_snd.sub continuous_fst))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_fst.inner continuous_const))))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_snd.sub continuous_fst).inner continuous_const))))).smul
      (hp_cont.comp (continuous_snd.prodMk continuous_const))
  have hHxy_supp : HasCompactSupport Hxy := by
    let K2 : Set (Space d × Space d) :=
      (fun w : Space d × Space d => (w.1 - w.2, w.1)) '' (tsupport φ ×ˢ tsupport χ₀)
    have hK2 : IsCompact K2 :=
      (hφ_supp.prod (bumpChi_hasCompactSupport R hR)).image
        ((continuous_fst.sub continuous_snd).prodMk continuous_fst)
    refine HasCompactSupport.of_support_subset_isCompact hK2 ?_
    rintro ⟨y, x⟩ hne
    by_contra hnot
    apply hne
    by_cases hx : x ∈ tsupport φ
    · have hxy : x - y ∉ tsupport χ₀ := fun hmem => hnot ⟨(x, x - y), ⟨hx, hmem⟩, by simp⟩
      simp [Hxy, image_eq_zero_of_notMem_tsupport hxy]
    · simp [Hxy, image_eq_zero_of_notMem_tsupport hx]
  have hHxy_int : Integrable Hxy (volume.prod volume) :=
    hHxy_cont.integrable_of_hasCompactSupport hHxy_supp
  have hΦ_lhs : phiKer R hR p φ η ξ = ∫ y : Space d, ∫ x : Space d, Hxy (y, x) := by
    dsimp only [phiKer, psiKer]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Hxy, χ₀, smul_smul]; congr 1; ring
  rw [hΦ_lhs, integral_integral_swap hHxy_int]
  have hinner_y : ∀ x : Space d,
      ∫ y : Space d, Hxy (y, x) =
        (((2 * Real.pi) ^ (d : ℝ)) • k (ξ - η) *
          (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)))) • p x η := by
    intro x
    have hrew : ∀ y : Space d, Hxy (y, x) =
        (φ x * Complex.exp (Complex.I * (⟪x, η⟫_ℝ : ℂ)) *
          (χ₀ (x - y) * Complex.exp (Complex.I * (⟪y, ξ - η⟫_ℝ : ℂ)))) • p x η := by
      intro y
      dsimp only [Hxy]
      congr 1
      have hexp : Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * (⟪x - y, η⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * (⟪x, η⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * (⟪y, ξ - η⟫_ℝ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [inner_sub_left, inner_sub_right]
        push_cast; ring
      calc φ x * χ₀ (x - y) * Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) *
              Complex.exp (Complex.I * (⟪x - y, η⟫_ℝ : ℂ))
          = φ x * χ₀ (x - y) * (Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) *
              Complex.exp (Complex.I * (⟪x - y, η⟫_ℝ : ℂ))) := by ring
        _ = φ x * χ₀ (x - y) * (Complex.exp (Complex.I * (⟪x, η⟫_ℝ : ℂ)) *
              Complex.exp (Complex.I * (⟪y, ξ - η⟫_ℝ : ℂ))) := by rw [hexp]
        _ = _ := by ring
    simp_rw [hrew, integral_smul_const, integral_const_mul]
    congr 1
    have hsub_y : ∫ y : Space d, χ₀ (x - y) * Complex.exp (Complex.I * (⟪y, ξ - η⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪x, ξ - η⟫_ℝ : ℂ)) *
          ∫ z : Space d, Complex.exp (-Complex.I * (⟪z, ξ - η⟫_ℝ : ℂ)) * χ₀ z := by
      rw [← integral_const_mul]
      have hch := integral_sub_left_eq_self
        (fun z : Space d => χ₀ z * Complex.exp (Complex.I * (⟪x - z, ξ - η⟫_ℝ : ℂ))) volume x
      have hch' : ∫ y : Space d, χ₀ (x - y) * Complex.exp (Complex.I * (⟪y, ξ - η⟫_ℝ : ℂ)) =
          ∫ z : Space d, χ₀ z * Complex.exp (Complex.I * (⟪x - z, ξ - η⟫_ℝ : ℂ)) := by
        simpa [sub_sub_cancel] using hch
      rw [hch']
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [inner_sub_left]
      have hexp : Complex.exp (Complex.I * ((⟪x, ξ - η⟫_ℝ - ⟪z, ξ - η⟫_ℝ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (⟪x, ξ - η⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪z, ξ - η⟫_ℝ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hsub_y]
    have hfour : ∫ z : Space d, Complex.exp (-Complex.I * (⟪z, ξ - η⟫_ℝ : ℂ)) * χ₀ z =
        ((2 * Real.pi) ^ (d : ℝ)) • k (ξ - η) := by
      have h1 : 𝓕 χ₀ ((2 * Real.pi)⁻¹ • (ξ - η)) =
          ∫ z : Space d, Complex.exp (-Complex.I * (⟪z, ξ - η⟫_ℝ : ℂ)) * χ₀ z := by
        simpa [smul_eq_mul] using fourier_inv_two_pi_smul_eq χ₀ (ξ - η)
      rw [← h1]
      dsimp only [k, bumpKernel, χ₀]
      rw [smul_smul, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_smul]
    rw [hfour]
    have hexp2 : Complex.exp (Complex.I * (⟪x, η⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * (⟪x, ξ - η⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      rw [inner_sub_right]; push_cast; ring
    calc φ x * Complex.exp (Complex.I * (⟪x, η⟫_ℝ : ℂ)) *
            (Complex.exp (Complex.I * (⟪x, ξ - η⟫_ℝ : ℂ)) *
              ((2 * Real.pi) ^ (d : ℝ) • k (ξ - η)))
        = ((2 * Real.pi) ^ (d : ℝ) • k (ξ - η)) *
            (φ x * (Complex.exp (Complex.I * (⟪x, η⟫_ℝ : ℂ)) *
              Complex.exp (Complex.I * (⟪x, ξ - η⟫_ℝ : ℂ)))) := by ring
      _ = _ := by rw [hexp2]
  simp_rw [hinner_y]
  have hsmul_out : ∀ x : Space d,
      (((2 * Real.pi) ^ (d : ℝ)) • k (ξ - η) *
        (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)))) • p x η =
      ((2 * Real.pi) ^ (d : ℝ)) • (k (ξ - η) •
        ((φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x η)) := fun x => by
    rw [smul_mul_assoc, smul_assoc, mul_smul]
  simp_rw [hsmul_out, integral_smul]
  rfl

lemma phiKer_decay {d r : ℕ} {m : ℝ} (R : ℝ) (hR : 0 < R) {p : Symbol d r} (hp : IsSymbol m p)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (L M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ξ : Space d,
      ‖phiKer R hR p φ η ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(L : ℝ)) * (1 + ‖η‖) ^ (-(M : ℝ)) := by
  obtain ⟨K1, hK1⟩ := exists_nat_gt (m + (M : ℝ))
  obtain ⟨Ck, hCk0, hCk⟩ := bumpKernel_rapid_decay (d := d) R hR K1
  let K2 : ℕ := K1 + L
  obtain ⟨Cs, hCs0, hCs⟩ := norm_integral_symbol_le hp hφ_smooth hφ_supp K2
  refine ⟨(2 * Real.pi) ^ (d : ℝ) * Ck * Cs, by positivity, fun η ξ => ?_⟩
  rw [phiKer_eq R hR hp.1.continuous hφ_smooth hφ_supp η ξ, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hpos_ξ : 0 < 1 + ‖ξ‖ := one_add_norm_pos ξ
  have hpos_η : 0 < 1 + ‖η‖ := one_add_norm_pos η
  have hpeetre : (1 + ‖ξ - η‖) ^ (-(K1 : ℝ)) ≤
      (1 + ‖ξ‖) ^ (K1 : ℝ) * (1 + ‖η‖) ^ (-(K1 : ℝ)) := by
    have hp1 : 1 + ‖η‖ ≤ (1 + ‖ξ‖) * (1 + ‖ξ - η‖) := by
      simpa [norm_sub_rev] using peetre_le η ξ
    have hp2 : (1 + ‖η‖) / (1 + ‖ξ‖) ≤ 1 + ‖ξ - η‖ := (div_le_iff₀ hpos_ξ).mpr (by linarith)
    calc (1 + ‖ξ - η‖) ^ (-(K1 : ℝ))
        ≤ ((1 + ‖η‖) / (1 + ‖ξ‖)) ^ (-(K1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by simp)
      _ = (1 + ‖η‖) ^ (-(K1 : ℝ)) / (1 + ‖ξ‖) ^ (-(K1 : ℝ)) :=
          Real.div_rpow hpos_η.le hpos_ξ.le _
      _ = (1 + ‖ξ‖) ^ (K1 : ℝ) * (1 + ‖η‖) ^ (-(K1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg hpos_ξ.le, inv_inv, mul_comm]
  calc (2 * Real.pi) ^ (d : ℝ) * (‖bumpKernel R hR (ξ - η)‖ *
          ‖∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x η‖)
      ≤ (2 * Real.pi) ^ (d : ℝ) * ((Ck * ((1 + ‖ξ‖) ^ (K1 : ℝ) * (1 + ‖η‖) ^ (-(K1 : ℝ)))) *
          (Cs * (1 + ‖ξ‖) ^ (-(K2 : ℝ)) * (1 + ‖η‖) ^ m)) := by
        gcongr
        · exact (hCk (ξ - η)).trans (mul_le_mul_of_nonneg_left hpeetre hCk0)
        · exact hCs η ξ
    _ = ((2 * Real.pi) ^ (d : ℝ) * Ck * Cs) *
          ((1 + ‖ξ‖) ^ ((K1 : ℝ) - (K2 : ℝ)) * (1 + ‖η‖) ^ (m - (K1 : ℝ))) := by
        have hexp1 : (1 + ‖ξ‖) ^ (K1 : ℝ) * (1 + ‖ξ‖) ^ (-(K2 : ℝ)) =
            (1 + ‖ξ‖) ^ ((K1 : ℝ) - (K2 : ℝ)) := by
          rw [← Real.rpow_add hpos_ξ, sub_eq_add_neg]
        have hexp2 : (1 + ‖η‖) ^ (-(K1 : ℝ)) * (1 + ‖η‖) ^ m =
            (1 + ‖η‖) ^ (m - (K1 : ℝ)) := by
          rw [← Real.rpow_add hpos_η]; congr 1; ring
        calc (2 * Real.pi) ^ (d : ℝ) * ((Ck * ((1 + ‖ξ‖) ^ (K1 : ℝ) * (1 + ‖η‖) ^ (-(K1 : ℝ)))) *
                (Cs * (1 + ‖ξ‖) ^ (-(K2 : ℝ)) * (1 + ‖η‖) ^ m))
            = ((2 * Real.pi) ^ (d : ℝ) * Ck * Cs) *
                (((1 + ‖ξ‖) ^ (K1 : ℝ) * (1 + ‖ξ‖) ^ (-(K2 : ℝ))) *
                  ((1 + ‖η‖) ^ (-(K1 : ℝ)) * (1 + ‖η‖) ^ m)) := by ring
          _ = _ := by rw [hexp1, hexp2]
    _ ≤ ((2 * Real.pi) ^ (d : ℝ) * Ck * Cs) *
          ((1 + ‖ξ‖) ^ (-(L : ℝ)) * (1 + ‖η‖) ^ (-(M : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ)
              (by dsimp only [K2]; push_cast; linarith))
            (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm η) (by linarith))
            (Real.rpow_nonneg hpos_η.le _) (Real.rpow_nonneg hpos_ξ.le _))
          (by positivity)
    _ = ((2 * Real.pi) ^ (d : ℝ) * Ck * Cs) * (1 + ‖ξ‖) ^ (-(L : ℝ)) * (1 + ‖η‖) ^ (-(M : ℝ)) := by
        ring

lemma qSym_eq_phiKer {d r : ℕ} {m : ℝ} (R : ℝ) (hR : 0 < R) {p : Symbol d r} (hp : IsSymbol m p)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (ξ : Space d) :
    ∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ =
      ((2 * Real.pi) ^ (-(d : ℝ))) • ∫ η : Space d, phiKer R hR p φ η ξ := by
  let k := bumpKernel (d := d) R hR
  have hq_sub : ∀ x : Space d, qSym R hR p x ξ = ∫ η : Space d, k (ξ - η) • p x η := fun x => by
    dsimp only [qSym, k]
    exact (integral_sub_left_eq_self (fun τ => bumpKernel R hR τ • p x (ξ - τ)) volume ξ).symm |> fun h =>
      by simpa [sub_sub_cancel] using h
  let Hxη : Space d × Space d → (Fiber r →L[ℂ] Fiber r) := fun z =>
    (φ z.1 * Complex.exp (Complex.I * (⟪z.1, ξ⟫_ℝ : ℂ)) * k (ξ - z.2)) • p z.1 z.2
  have hHxη_cont : Continuous Hxη := by
    refine (((hφ_smooth.continuous.comp continuous_fst).mul
      ((contDiff_cexp_I_inner ξ).continuous.comp continuous_fst)).mul
      ((bumpKernel_continuous R hR).comp (continuous_const.sub continuous_snd))).smul
      hp.1.continuous
  obtain ⟨Cp0, hCp0, hp0⟩ := hp.2 0 0
  obtain ⟨K0, hK0⟩ := exists_nat_gt (|m| + (d + 1 : ℝ))
  obtain ⟨Ck0, hCk0, hCk⟩ := bumpKernel_rapid_decay (d := d) R hR K0
  have hφ_int : Integrable (fun x : Space d => ‖φ x‖) volume :=
    (hφ_smooth.continuous.integrable_of_hasCompactSupport hφ_supp).norm
  have hη_int : Integrable
      (fun η : Space d => (Ck0 * Cp0 * (1 + ‖ξ‖) ^ |m|) * (1 + ‖ξ - η‖) ^ (-(d + 1 : ℝ))) volume := by
    have h1 : Integrable (fun τ : Space d => (1 + ‖τ‖) ^ (-(d + 1 : ℝ))) volume :=
      integrable_one_add_norm_neg d (by linarith)
    exact (h1.comp_sub_left ξ).const_mul _
  have hHxη_int : Integrable Hxη (volume.prod volume) := by
    refine (hφ_int.mul_prod hη_int).mono' hHxη_cont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨x, η⟩ => ?_)
    dsimp only [Hxη]
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have h0 : ‖p x η‖ ≤ Cp0 * (1 + ‖η‖) ^ m := by
      simpa [norm_iteratedFDeriv_zero] using hp0 x η
    have hη_sub : (1 + ‖η‖) ^ m ≤ (1 + ‖ξ‖) ^ |m| * (1 + ‖ξ - η‖) ^ |m| := by
      simpa [sub_sub_cancel] using one_add_norm_sub_rpow_le m ξ (ξ - η)
    have hpos_d : 0 < 1 + ‖ξ - η‖ := one_add_norm_pos (ξ - η)
    calc ‖φ x‖ * ‖k (ξ - η)‖ * ‖p x η‖
        ≤ ‖φ x‖ * (Ck0 * (1 + ‖ξ - η‖) ^ (-(K0 : ℝ))) *
            (Cp0 * ((1 + ‖ξ‖) ^ |m| * (1 + ‖ξ - η‖) ^ |m|)) := by
          gcongr
          · exact hCk (ξ - η)
          · exact h0.trans (mul_le_mul_of_nonneg_left hη_sub hCp0)
      _ = ‖φ x‖ * ((Ck0 * Cp0 * (1 + ‖ξ‖) ^ |m|) * (1 + ‖ξ - η‖) ^ (|m| - (K0 : ℝ))) := by
          have hexp : (1 + ‖ξ - η‖) ^ (-(K0 : ℝ)) * (1 + ‖ξ - η‖) ^ |m| =
              (1 + ‖ξ - η‖) ^ (|m| - (K0 : ℝ)) := by
            rw [← Real.rpow_add hpos_d]; congr 1; ring
          calc ‖φ x‖ * (Ck0 * (1 + ‖ξ - η‖) ^ (-(K0 : ℝ))) *
                  (Cp0 * ((1 + ‖ξ‖) ^ |m| * (1 + ‖ξ - η‖) ^ |m|))
              = ‖φ x‖ * ((Ck0 * Cp0 * (1 + ‖ξ‖) ^ |m|) *
                  ((1 + ‖ξ - η‖) ^ (-(K0 : ℝ)) * (1 + ‖ξ - η‖) ^ |m|)) := by ring
            _ = _ := by rw [hexp]
      _ ≤ ‖φ x‖ * ((Ck0 * Cp0 * (1 + ‖ξ‖) ^ |m|) * (1 + ‖ξ - η‖) ^ (-(d + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm _) (by linarith))
              (by positivity))
            (norm_nonneg _)
  have hlhs : ∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ =
      ∫ x : Space d, ∫ η : Space d, Hxη (x, η) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hq_sub x, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp [Hxη, smul_smul]
  rw [hlhs, integral_integral_swap hHxη_int, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [phiKer_eq R hR hp.1.continuous hφ_smooth hφ_supp η ξ, smul_smul,
    ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Hxη, k, smul_smul, mul_comm]

lemma phiKer_continuous_uncurry {d r : ℕ} {m : ℝ} (R : ℝ) (hR : 0 < R)
    {p : Symbol d r} (hp : IsSymbol m p)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Continuous (Function.uncurry (phiKer R hR p φ)) := by
  have heq : Function.uncurry (phiKer R hR p φ) = fun z : Space d × Space d =>
      ((2 * Real.pi) ^ (d : ℝ)) • (bumpKernel (d := d) R hR (z.2 - z.1) •
        ∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, z.2⟫_ℝ : ℂ))) • p x z.1) :=
    funext fun ⟨η, ξ⟩ => phiKer_eq R hR hp.1.continuous hφ_smooth hφ_supp η ξ
  rw [heq]
  refine continuous_const_smul_normed (E := Fiber r →L[ℂ] Fiber r) ((2 * Real.pi) ^ (d : ℝ))
    (continuous_smul_normed (E := Fiber r →L[ℂ] Fiber r) ((bumpKernel_continuous (d := d) R hR).comp
      ((continuous_snd (X := Space d) (Y := Space d)).sub continuous_fst)) ?_)
  rw [continuous_iff_continuousAt]
  rintro ⟨η₀, ξ₀⟩
  obtain ⟨Cp0, hCp0, hp0⟩ := hp.2 0 0
  let bound : Space d → ℝ := fun x => ‖φ x‖ * (Cp0 * (2 + ‖η₀‖) ^ |m|)
  refine continuousAt_of_dominated (bound := bound)
    (Eventually.of_forall fun z =>
      ((hφ_smooth.continuous.mul (contDiff_cexp_I_inner z.2).continuous).smul
        (hp.1.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (by
      filter_upwards [Metric.ball_mem_nhds (η₀, ξ₀) zero_lt_one] with z hz
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      have h0 : ‖p x z.1‖ ≤ Cp0 * (1 + ‖z.1‖) ^ m := by
        simpa [norm_iteratedFDeriv_zero] using hp0 x z.1
      have hη_le : 1 + ‖z.1‖ ≤ 2 + ‖η₀‖ := by
        have hz' : dist z (η₀, ξ₀) < 1 := hz
        rw [Prod.dist_eq, max_lt_iff] at hz'
        have hdist : ‖z.1 - η₀‖ < 1 := by simpa [dist_eq_norm] using hz'.1
        have htri : ‖z.1‖ ≤ ‖z.1 - η₀‖ + ‖η₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (z.1 - η₀) η₀
        linarith
      have hrpow : (1 + ‖z.1‖) ^ m ≤ (2 + ‖η₀‖) ^ |m| := by
        calc (1 + ‖z.1‖) ^ m ≤ (1 + ‖z.1‖) ^ |m| :=
              Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm _) (le_abs_self m)
          _ ≤ (2 + ‖η₀‖) ^ |m| :=
              Real.rpow_le_rpow (one_add_norm_pos _).le hη_le (abs_nonneg m)
      exact mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left hrpow hCp0))
        (norm_nonneg _))
    ((hφ_smooth.continuous.integrable_of_hasCompactSupport hφ_supp).norm.mul_const _)
    (Eventually.of_forall fun x =>
      ((Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.inner continuous_snd.continuousAt)).const_mul Complex.I)).const_mul
        (φ x)).smul
        (hp.1.continuous.continuousAt.comp (continuousAt_const.prodMk continuous_fst.continuousAt)))

lemma phiKer_zero_eta {d r : ℕ} {m s : ℝ} {p : Symbol d r} (hp : IsSymbol m p)
    {uHat₂ : Space d → Fiber r}
    (hu₂ : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat₂ ξ) 2 volume)
    {x₀ : Space d} {R : ℝ} (hR : 0 < R)
    (hvanish : ∀ ψ : Space d → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball x₀ (2 * R) →
      pairing (fun _ _ => ContinuousLinearMap.id ℂ (Fiber r)) uHat₂ ψ = 0)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ ball x₀ R) (η : Space d) :
    ∫ ξ : Space d, phiKer R hR p φ η ξ (uHat₂ ξ) = 0 := by
  let fB : Fin r → Fiber r := fun j => EuclideanSpace.single j (1 : ℂ)
  have hdecomp : ∀ w : Fiber r, w = ∑ j : Fin r, (⟪fB j, w⟫_ℂ) • fB j :=
    fun w => euclideanSpace_basis_decomp w
  obtain ⟨L0, hL0⟩ := exists_nat_gt (-s + (d + 1 : ℝ))
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := phiKer_decay R hR hp hφ_smooth hφ_supp L0 (d + 1)
  have hu₂_meas : AEStronglyMeasurable uHat₂ volume := aestronglyMeasurable_of_weighted hu₂
  have hΦ_cont := phiKer_continuous_uncurry R hR hp hφ_smooth hφ_supp
  have hint_ξ : Integrable (fun ξ : Space d => phiKer R hR p φ η ξ (uHat₂ ξ)) volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : Space d => phiKer R hR p φ η ξ (uHat₂ ξ)) volume :=
      continuous_clm_apply.comp_aestronglyMeasurable
        ((hΦ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk hu₂_meas)
    refine integrable_of_le_rpow_mul_uHat hu₂ (α := -(L0 : ℝ)) hmeas (by linarith)
      (mul_nonneg hCΦ0 (Real.rpow_nonneg (one_add_norm_pos η).le (-((d + 1 : ℕ) : ℝ)))) (fun ξ => ?_)
    calc ‖phiKer R hR p φ η ξ (uHat₂ ξ)‖
        ≤ ‖phiKer R hR p φ η ξ‖ * ‖uHat₂ ξ‖ := (phiKer R hR p φ η ξ).le_opNorm _
      _ ≤ (CΦ * (1 + ‖ξ‖) ^ (-(L0 : ℝ)) * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) * ‖uHat₂ ξ‖ :=
          mul_le_mul_of_nonneg_right (hCΦ η ξ) (norm_nonneg _)
      _ = CΦ * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + ‖ξ‖) ^ (-(L0 : ℝ)) * ‖uHat₂ ξ‖ := by ring
  rw [hdecomp (∫ ξ : Space d, phiKer R hR p φ η ξ (uHat₂ ξ))]
  refine Finset.sum_eq_zero fun j _ => ?_
  suffices hcoord : ⟪fB j, ∫ ξ : Space d, phiKer R hR p φ η ξ (uHat₂ ξ)⟫_ℂ = 0 by
    rw [hcoord, zero_smul]
  rw [← integral_inner hint_ξ (fB j)]
  let entryCLM : Fin r → (Fiber r →L[ℂ] Fiber r) →L[ℂ] ℂ := fun l =>
    (innerSL ℂ (fB j)).comp (ContinuousLinearMap.apply ℂ (Fiber r) (fB l))
  let ψ : Fin r → Space d → ℂ := fun l y => entryCLM l (psiKer R hR p φ η y)
  have hΨ_smooth : ContDiff ℝ ∞ (psiKer R hR p φ η) :=
    psiKer_smooth R hR hp.1.continuous hφ_smooth hφ_supp η
  have hΨ_supp := psiKer_supp_and_sub R hR p hφ_supp hφ_sub η
  have hψ_smooth : ∀ l, ContDiff ℝ ∞ (ψ l) := fun l =>
    ((entryCLM l).restrictScalars ℝ).contDiff.comp hΨ_smooth
  have hψ_supp : ∀ l, HasCompactSupport (ψ l) := fun l =>
    hΨ_supp.1.comp_left (map_zero (entryCLM l))
  have hψ_sub : ∀ l, tsupport (ψ l) ⊆ ball x₀ (2 * R) := fun l =>
    (tsupport_comp_subset (map_zero (entryCLM l)) (psiKer R hR p φ η)).trans hΨ_supp.2
  have hentry_Φ : ∀ l ξ, entryCLM l (phiKer R hR p φ η ξ) =
      ∫ y : Space d, ψ l y * Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) := by
    intro l ξ
    have hint_y : Integrable
        (fun y : Space d => Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • psiKer R hR p φ η y) volume :=
      integrable_smul_left_normed (contDiff_cexp_I_inner ξ).continuous hΨ_smooth.continuous hΨ_supp.1
    have hcomm : ∫ y : Space d, entryCLM l (Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • psiKer R hR p φ η y) =
        entryCLM l (∫ y : Space d, Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • psiKer R hR p φ η y) :=
      ((entryCLM l).restrictScalars ℝ).integral_comp_comm hint_y
    dsimp only [phiKer]
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [ψ, mul_comm]
  have hmat : ∀ ξ : Space d, ⟪fB j, phiKer R hR p φ η ξ (uHat₂ ξ)⟫_ℂ =
      ∑ l : Fin r, (∫ y : Space d, ψ l y * Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) *
        ⟪fB l, uHat₂ ξ⟫_ℂ := by
    intro ξ
    conv_lhs => rw [hdecomp (uHat₂ ξ)]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, inner_smul_right, ← hentry_Φ l ξ, mul_comm]
    rfl
  simp_rw [hmat]
  have hint_term : ∀ l : Fin r, Integrable (fun ξ : Space d =>
      (∫ y : Space d, ψ l y * Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) *
        ⟪fB l, uHat₂ ξ⟫_ℂ) volume := by
    intro l
    have h1 := integrable_pairing_integrand (isSymbol_id d r) hu₂ (hψ_smooth l) (hψ_supp l)
    have h2 : Integrable (fun ξ : Space d =>
        ⟪fB l, (∫ y : Space d, (ψ l y * Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) •
          ContinuousLinearMap.id ℂ (Fiber r)) (uHat₂ ξ)⟫_ℂ) volume :=
      ((innerSL ℂ (fB l)).restrictScalars ℝ).integrable_comp h1
    refine h2.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [integral_smul_const, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
  rw [integral_finsetSum _ fun l _ => hint_term l]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hvan := hvanish (ψ l) (hψ_smooth l) (hψ_supp l) (hψ_sub l)
  dsimp only [pairing] at hvan
  have hcoeff_ne : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hint0 : ∫ ξ : Space d,
      (∫ y : Space d, (ψ l y * Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) •
        ContinuousLinearMap.id ℂ (Fiber r)) (uHat₂ ξ) = 0 :=
    (smul_eq_zero.mp hvan).resolve_left hcoeff_ne
  have hinner0 : ⟪fB l, ∫ ξ : Space d,
      (∫ y : Space d, (ψ l y * Complex.exp (Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) •
        ContinuousLinearMap.id ℂ (Fiber r)) (uHat₂ ξ)⟫_ℂ = 0 := by
    rw [hint0, inner_zero_right]
  rw [← integral_inner (integrable_pairing_integrand (isSymbol_id d r) hu₂ (hψ_smooth l)
    (hψ_supp l)) (fB l)] at hinner0
  refine (integral_congr_ae (Eventually.of_forall fun ξ => ?_)).trans hinner0
  rw [integral_smul_const, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]

lemma pairing_qSym_eq_zero {d r : ℕ} {m s : ℝ} {p : Symbol d r} (hp : IsSymbol m p)
    {uHat₂ : Space d → Fiber r}
    (hu₂ : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat₂ ξ) 2 volume)
    {x₀ : Space d} {R : ℝ} (hR : 0 < R)
    (hvanish : ∀ ψ : Space d → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball x₀ (2 * R) →
      pairing (fun _ _ => ContinuousLinearMap.id ℂ (Fiber r)) uHat₂ ψ = 0)
    {φ : Space d → ℂ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ ball x₀ R) :
    pairing (qSym R hR p) uHat₂ φ = 0 ∧
      Integrable (fun ξ : Space d =>
        (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ)
          (uHat₂ ξ)) volume := by
  obtain ⟨L0, hL0⟩ := exists_nat_gt (-s + (d + 1 : ℝ))
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := phiKer_decay R hR hp hφ_smooth hφ_supp L0 (d + 1)
  have hΦ_cont := phiKer_continuous_uncurry R hR hp hφ_smooth hφ_supp
  have hu₂_meas : AEStronglyMeasurable uHat₂ volume := aestronglyMeasurable_of_weighted hu₂
  let Hηξ : Space d × Space d → Fiber r := fun z => phiKer R hR p φ z.1 z.2 (uHat₂ z.2)
  have hHηξ_meas : AEStronglyMeasurable Hηξ (volume.prod volume) :=
    continuous_clm_apply.comp_aestronglyMeasurable
      (hΦ_cont.aestronglyMeasurable.prodMk hu₂_meas.comp_snd)
  have hη_dom : Integrable (fun η : Space d => (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) volume := by
    simpa [Nat.cast_add, Nat.cast_one] using integrable_one_add_norm_neg d (r := (d + 1 : ℝ)) (by linarith)
  have hξ_dom : Integrable (fun ξ : Space d => CΦ * (1 + ‖ξ‖) ^ (-(L0 : ℝ)) * ‖uHat₂ ξ‖) volume := by
    refine integrable_of_le_rpow_mul_uHat hu₂ (α := -(L0 : ℝ)) ?_ (by linarith) hCΦ0 (fun ξ => ?_)
    · exact ((continuous_const.mul (continuous_one_add_norm_rpow _)).aestronglyMeasurable).mul
        hu₂_meas.norm
    · rw [Real.norm_of_nonneg (by positivity)]
  have hHηξ_int : Integrable Hηξ (volume.prod volume) := by
    refine (hη_dom.mul_prod hξ_dom).mono' hHηξ_meas (Eventually.of_forall fun ⟨η, ξ⟩ => ?_)
    dsimp only [Hηξ]
    calc ‖phiKer R hR p φ η ξ (uHat₂ ξ)‖
        ≤ ‖phiKer R hR p φ η ξ‖ * ‖uHat₂ ξ‖ := (phiKer R hR p φ η ξ).le_opNorm _
      _ ≤ (CΦ * (1 + ‖ξ‖) ^ (-(L0 : ℝ)) * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) * ‖uHat₂ ξ‖ :=
          mul_le_mul_of_nonneg_right (hCΦ η ξ) (norm_nonneg _)
      _ = (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) * (CΦ * (1 + ‖ξ‖) ^ (-(L0 : ℝ)) * ‖uHat₂ ξ‖) := by ring
  have hq_apply : ∀ ξ : Space d,
      (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ)
        (uHat₂ ξ) =
      ((2 * Real.pi) ^ (-(d : ℝ))) • ∫ η : Space d, Hηξ (η, ξ) := by
    intro ξ
    rw [qSym_eq_phiKer R hR hp hφ_smooth hφ_supp ξ, smul_apply]
    congr 1
    have hint_η : Integrable (fun η : Space d => phiKer R hR p φ η ξ) volume := by
      have hcont : Continuous (fun η : Space d => phiKer R hR p φ η ξ) :=
        continuous_comp_prodMk_right hΦ_cont ξ
      exact integrable_of_continuous_norm_le_normed hcont
        (hη_dom.const_mul (CΦ * (1 + ‖ξ‖) ^ (-(L0 : ℝ))))
        (fun η => (hCΦ η ξ).trans_eq (by ring))
    exact integral_apply_normed hint_η (uHat₂ ξ)
  have hint_q : Integrable (fun ξ : Space d =>
      (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ)
        (uHat₂ ξ)) volume := by
    simp_rw [hq_apply]
    exact hHηξ_int.integral_prod_right.smul ((2 * Real.pi) ^ (-(d : ℝ)))
  refine ⟨?_, hint_q⟩
  dsimp only [pairing]
  simp_rw [hq_apply]
  have hswap_int : Integrable (Function.uncurry (fun ξ η => Hηξ (η, ξ))) (volume.prod volume) :=
    hHηξ_int.swap
  rw [integral_smul, integral_integral_swap hswap_int]
  have h0 : ∫ η : Space d, ∫ ξ : Space d, Hηξ (η, ξ) = 0 := by
    simp_rw [Hηξ, phiKer_zero_eta hp hu₂ hR hvanish hφ_smooth hφ_supp hφ_sub, integral_zero]
  rw [h0, smul_zero, smul_zero]

/-! ### Part 7: Local Smoothness, Uniqueness on Overlaps, and Global Patching -/

lemma local_smooth_on_ball {d r : ℕ} {m s : ℝ} {p : Symbol d r} {uHat : Space d → Fiber r}
    {U : Set (Space d)} (hU : IsOpen U) (hp : IsSymbol m p)
    (hu : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume)
    (hsmooth : SmoothOn U (pairing (fun _ _ => ContinuousLinearMap.id ℂ (Fiber r)) uHat))
    {x₀ : Space d} {R : ℝ} (hR : 0 < R) (hball : closedBall x₀ (3 * R) ⊆ U) :
    ∃ g : Space d → Fiber r, ContDiff ℝ ∞ g ∧
      ∀ φ : Space d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball x₀ R → pairing p uHat φ = ∫ x, φ x • g x := by
  obtain ⟨v, hv_smooth, hv_repr⟩ := hsmooth
  let b : ContDiffBump x₀ := ⟨2 * R, 3 * R, by linarith, by linarith⟩
  let w : Space d → Fiber r := fun x => (b x : ℝ) • v x
  have hw_supp : HasCompactSupport w := b.hasCompactSupport.smul_right
  have hw_smooth : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact b.contDiff.contDiffAt.smul (hv_smooth.contDiffAt (hU.mem_nhds hx))
    · have hnot : x ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun hmem => hx (hball hmem)
      have hopen : (tsupport b)ᶜ ∈ 𝓝 x := (isClosed_tsupport b).isOpen_compl.mem_nhds hnot
      have hev : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen] with y hy
        simp [w, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let wHat : Space d → Fiber r := stdFourier w
  have hwHat_cont : Continuous wHat := by
    let wS : 𝓢(Space d, Fiber r) := hw_supp.toSchwartzMap hw_smooth
    have hcont : Continuous (𝓕 w) := (𝓕 wS).continuous
    exact (hcont.comp (continuous_const_smul (2 * Real.pi)⁻¹)).const_smul _
  have hwHat_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space d,
      ‖wHat ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(N : ℝ)) :=
    fun N => stdFourier_rapid_decay hw_smooth hw_supp N
  have hwHat_memLp : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • wHat ξ) 2 volume :=
    memLp_weighted_of_rapid_decay s hwHat_cont.aestronglyMeasurable hwHat_dec
  let uHat₂ : Space d → Fiber r := fun ξ => uHat ξ - wHat ξ
  have hu₂ : MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat₂ ξ) 2 volume := by
    have heq : (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat₂ ξ) =
        (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) - (fun ξ => ((1 + ‖ξ‖) ^ s) • wHat ξ) := by
      ext ξ; simp [uHat₂, smul_sub]
    rw [heq]
    exact hu.sub hwHat_memLp
  -- Representation of pairing p wHat
  have hg1_all := smooth_rapid_uHat_repr hp hwHat_cont hwHat_dec
  let g₁ : Space d → Fiber r := fun x =>
    ((2 * Real.pi) ^ (-(d : ℝ) / 2)) •
      ∫ ξ : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (p x ξ (wHat ξ))
  have hg1_smooth : ContDiff ℝ ∞ g₁ := hg1_all.1
  have hg1_repr : ∀ φ : Space d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      pairing p wHat φ = ∫ x, φ x • g₁ x := hg1_all.2
  -- Vanishing of uHat₂ on ball x₀ (2 * R)
  have hvanish : ∀ ψ : Space d → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball x₀ (2 * R) →
      pairing (fun _ _ => ContinuousLinearMap.id ℂ (Fiber r)) uHat₂ ψ = 0 := by
    intro ψ hψ_smooth hψ_supp hψ_sub
    have hψ_U : tsupport ψ ⊆ U :=
      hψ_sub.trans ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hball)
    rw [pairing_sub_uHat (isSymbol_id d r) hu hwHat_memLp hψ_smooth hψ_supp]
    rw [hv_repr ψ hψ_smooth hψ_supp hψ_U]
    have hw_repr := (smooth_rapid_uHat_repr (isSymbol_id d r) hwHat_cont hwHat_dec).2 ψ hψ_smooth hψ_supp
    have hw_inv : ∀ x : Space d,
        ((2 * Real.pi) ^ (-(d : ℝ) / 2)) •
          ∫ ξ : Space d, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
            ((ContinuousLinearMap.id ℂ (Fiber r)) (wHat ξ)) = w x := fun x =>
      stdFourierInv_stdFourier hw_smooth hw_supp x
    simp_rw [hw_inv] at hw_repr
    rw [hw_repr, sub_eq_zero]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport ψ
    · have hxb : x ∈ closedBall x₀ (2 * R) := Metric.ball_subset_closedBall (hψ_sub hx)
      have hb1 : b x = 1 := b.one_of_mem_closedBall hxb
      simp [w, hb1]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- Smoothing operator representation for rSym R hR p
  obtain ⟨g₂, hg2_smooth, hg2_repr⟩ := smooth_operator_repr hu₂
    (rSym_continuous_uncurry R hR hp)
    (fun ξ => (rSym_smooth_and_iteratedFDeriv R hR hp ξ).1)
    (fun k M => rSym_iteratedFDeriv_rapid_decay R hR hp k M)
  refine ⟨fun x => g₁ x + g₂ x, hg1_smooth.add hg2_smooth, fun φ hφ_smooth hφ_supp hφ_sub => ?_⟩
  have hq := pairing_qSym_eq_zero hp hu₂ hR hvanish hφ_smooth hφ_supp hφ_sub
  -- Split pairing p uHat φ = pairing p wHat φ + pairing p uHat₂ φ
  have hsplit_u : pairing p uHat φ = pairing p wHat φ + pairing p uHat₂ φ := by
    have := pairing_sub_uHat hp hu hwHat_memLp hφ_smooth hφ_supp
    change pairing p uHat₂ φ = pairing p uHat φ - pairing p wHat φ at this
    rw [this]; abel
  -- Split pairing p uHat₂ φ = pairing (rSym R hR p) uHat₂ φ + pairing (qSym R hR p) uHat₂ φ
  have hsplit_p : pairing p uHat₂ φ =
      pairing (rSym R hR p) uHat₂ φ + pairing (qSym R hR p) uHat₂ φ := by
    dsimp only [pairing]
    rw [← smul_add]
    congr 1
    have hinner : ∀ ξ : Space d,
        (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (uHat₂ ξ) =
          (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • rSym R hR p x ξ) (uHat₂ ξ) +
          (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ) (uHat₂ ξ) := by
      intro ξ
      have hrew : ∀ x : Space d,
          (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ =
            (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • rSym R hR p x ξ +
            (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ := fun x => by
        have hpq : p x ξ = rSym R hR p x ξ + qSym R hR p x ξ := by simp [rSym]
        rw [hpq]
        ext v
        simp [smul_add]
      simp_rw [hrew]
      have hint_r : Integrable
          (fun x : Space d => (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • rSym R hR p x ξ) volume :=
        integrable_smul_normed (hφ_smooth.continuous.mul (contDiff_cexp_I_inner ξ).continuous)
          (rSym_smooth_and_iteratedFDeriv R hR hp ξ).1.continuous hφ_supp.mul_right
      have hint_q_x : Integrable
          (fun x : Space d => (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • qSym R hR p x ξ) volume :=
        integrable_smul_normed (hφ_smooth.continuous.mul (contDiff_cexp_I_inner ξ).continuous)
          (qSym_smooth_and_iteratedFDeriv R hR hp ξ).1.continuous hφ_supp.mul_right
      rw [integral_add hint_r hint_q_x, add_apply]
    have hint_r_ξ : Integrable (fun ξ : Space d =>
        (∫ x : Space d, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • rSym R hR p x ξ)
          (uHat₂ ξ)) volume := by
      have hp_int := integrable_pairing_integrand hp hu₂ hφ_smooth hφ_supp
      have hsub := hp_int.sub hq.2
      refine hsub.congr (Eventually.of_forall fun ξ => ?_)
      simp only [Pi.sub_apply]
      rw [hinner ξ]
      abel
    simp_rw [hinner]
    exact integral_add hint_r_ξ hq.2
  rw [hsplit_u, hsplit_p, hq.1, add_zero, hg1_repr φ hφ_smooth hφ_supp,
    hg2_repr φ hφ_smooth hφ_supp]
  have hint1 : Integrable (fun x : Space d => φ x • g₁ x) volume :=
    (hφ_smooth.continuous.smul hg1_smooth.continuous).integrable_of_hasCompactSupport
      hφ_supp.smul_right
  have hint2 : Integrable (fun x : Space d => φ x • g₂ x) volume :=
    (hφ_smooth.continuous.smul hg2_smooth.continuous).integrable_of_hasCompactSupport
      hφ_supp.smul_right
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_add]

lemma eqOn_of_integral_smul_eq {d r : ℕ} {W : Set (Space d)} (hW : IsOpen W)
    {g₁ g₂ : Space d → Fiber r} (hg₁ : ContinuousOn g₁ W) (hg₂ : ContinuousOn g₂ W)
    (heq : ∀ φ : Space d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ x, φ x • g₁ x = ∫ x, φ x • g₂ x) :
    EqOn g₁ g₂ W := by
  let h : Space d → Fiber r := fun x => g₁ x - g₂ x
  have hh_cont : ContinuousOn h W := hg₁.sub hg₂
  have hh_loc : LocallyIntegrableOn h W volume := hh_cont.locallyIntegrableOn hW.measurableSet
  have hae : ∀ᵐ x ∂volume, x ∈ W → h x = 0 := by
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_loc fun ψ hψ_smooth hψ_supp hψ_sub => ?_
    let φ : Space d → ℂ := fun x => (ψ x : ℂ)
    have hφ_smooth : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hψ_smooth
    have hφ_supp : HasCompactSupport φ := hψ_supp.comp_left Complex.ofReal_zero
    have hφ_sub : tsupport φ ⊆ W := (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψ_sub
    have h1 : ∫ x, φ x • g₁ x = ∫ x, φ x • g₂ x := heq φ hφ_smooth hφ_supp hφ_sub
    have hint_g : ∀ g : Space d → Fiber r, ContinuousOn g W →
        Integrable (fun x => (ψ x : ℝ) • g x) volume := by
      intro g hg
      have hcont_g : Continuous (fun x => (ψ x : ℝ) • g x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ W
        · exact hψ_smooth.continuous.continuousAt.smul (hg.continuousAt (hW.mem_nhds hx))
        · have hnot : x ∉ tsupport ψ := fun hmem => hx (hψ_sub hmem)
          have hopen : (tsupport ψ)ᶜ ∈ 𝓝 x := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot
          have hev : (fun y => (ψ y : ℝ) • g y) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hopen] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hcont_g.integrable_of_hasCompactSupport hψ_supp.smul_right
    have hrew : ∀ x, (ψ x : ℝ) • h x = (ψ x : ℝ) • g₁ x - (ψ x : ℝ) • g₂ x := fun x => by
      simp [h, smul_sub]
    simp_rw [hrew]
    rw [integral_sub (hint_g g₁ hg₁) (hint_g g₂ hg₂), sub_eq_zero]
    simpa [φ, Complex.coe_smul] using h1
  intro x hx
  by_contra hne
  let S : Set (Space d) := {y ∈ W | h y ≠ 0}
  have hS_open : IsOpen S := hh_cont.isOpen_inter_preimage hW isOpen_compl_singleton
  have hS_ne : S.Nonempty := ⟨x, hx, sub_ne_zero.mpr hne⟩
  have hS_pos : 0 < volume S := hS_open.measure_pos volume hS_ne
  have hS_zero : volume S = 0 := by
    have hsub : S ⊆ {y : Space d | ¬ (y ∈ W → h y = 0)} := fun y hyS hy => hyS.2 (hy hyS.1)
    exact measure_mono_null hsub (ae_iff.mp hae)
  exact hS_pos.ne' hS_zero

end MO227611

theorem OMA.solution : type_of% @OMA.S_mo_227611.main := by
  intro d r m s p uHat U hU hp hu hsmooth
  have hloc : ∀ x : U, ∃ R : ℝ, 0 < R ∧ closedBall x.1 (3 * R) ⊆ U ∧
      ∃ g : Space d → Fiber r, ContDiff ℝ ∞ g ∧
        ∀ φ : Space d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ ball x.1 R → pairing p uHat φ = ∫ y, φ y • g y := by
    rintro ⟨x, hx⟩
    obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hU x hx
    have hR : 0 < ε / 4 := by linarith
    have hcb : closedBall x (3 * (ε / 4)) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball_ε
    obtain ⟨g, hg_smooth, hg_repr⟩ := MO227611.local_smooth_on_ball hU hp hu hsmooth hR hcb
    exact ⟨ε / 4, hR, hcb, g, hg_smooth, hg_repr⟩
  choose R hR hcb gLoc hgLoc_smooth hgLoc_repr using hloc
  let g : Space d → Fiber r := fun x => if hx : x ∈ U then gLoc ⟨x, hx⟩ x else 0
  have hg_agree : ∀ (x₀ : U) (y : Space d), y ∈ ball x₀.1 (R x₀) → g y = gLoc x₀ y := by
    intro x₀ y hy
    have hyU : y ∈ U := hcb x₀ (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [hR x₀]) hy))
    have hW_open : IsOpen (ball x₀.1 (R x₀) ∩ ball y (R ⟨y, hyU⟩)) :=
      isOpen_ball.inter isOpen_ball
    have hyW : y ∈ ball x₀.1 (R x₀) ∩ ball y (R ⟨y, hyU⟩) :=
      ⟨hy, Metric.mem_ball_self (hR ⟨y, hyU⟩)⟩
    have heqW := MO227611.eqOn_of_integral_smul_eq hW_open
      (hgLoc_smooth ⟨y, hyU⟩).continuous.continuousOn
      (hgLoc_smooth x₀).continuous.continuousOn
      (fun φ hφ_smooth hφ_supp hφ_sub => by
        rw [← hgLoc_repr ⟨y, hyU⟩ φ hφ_smooth hφ_supp (hφ_sub.trans Set.inter_subset_right),
          hgLoc_repr x₀ φ hφ_smooth hφ_supp (hφ_sub.trans Set.inter_subset_left)])
    simpa [g, hyU] using heqW hyW
  have hg_smooth : ContDiffOn ℝ ∞ g U := by
    intro x hx
    have hev : g =ᶠ[𝓝 x] gLoc ⟨x, hx⟩ := by
      filter_upwards [Metric.ball_mem_nhds x (hR ⟨x, hx⟩)] with y hy
      exact hg_agree ⟨x, hx⟩ y hy
    exact ((hgLoc_smooth ⟨x, hx⟩).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨g, hg_smooth, fun φ hφ_smooth hφ_supp hφ_sub => ?_⟩
  let K : Set (Space d) := tsupport φ
  have hK_compact : IsCompact K := hφ_supp
  have hcover : K ⊆ ⋃ x : U, ball x.1 (R x / 2) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hφ_sub hx⟩, Metric.mem_ball_self (by linarith [hR ⟨x, hφ_sub hx⟩])⟩
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover (fun x : U => ball x.1 (R x / 2))
    (fun _ => isOpen_ball) hcover
  let b : (i : U) → ContDiffBump (c := i.1) := fun i =>
    ⟨R i / 2, 3 * R i / 4, by linarith [hR i], by linarith [hR i]⟩
  let S : Space d → ℝ := fun x => ∑ i ∈ t, b i x
  have hS_smooth : ContDiff ℝ ∞ S := ContDiff.sum fun i _ => (b i).contDiff
  have hS_pos_on_K : ∀ x ∈ K, 0 < S x := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hbi : b i x = 1 := (b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hxi)
    have hle : b i x ≤ S x :=
      Finset.single_le_sum (fun j _ => (b j).nonneg) hi
    linarith
  let W : Set (Space d) := {x : Space d | 0 < S x}
  have hW_open : IsOpen W := isOpen_lt continuous_const hS_smooth.continuous
  let ψ : U → Space d → ℂ := fun i x =>
    if S x = 0 then 0 else (((b i x / S x : ℝ) : ℂ) * φ x)
  have hψ_smooth : ∀ i ∈ t, ContDiff ℝ ∞ (ψ i) := by
    intro i _
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · have hS_ne : S x ≠ 0 := ne_of_gt (show 0 < S x from hx)
      have hratio : ContDiffAt ℝ ∞ (fun y => (((b i y / S y : ℝ) : ℂ) * φ y)) x :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x
          ((b i).contDiff.contDiffAt.div hS_smooth.contDiffAt hS_ne)).mul hφ_smooth.contDiffAt
      have hev : ψ i =ᶠ[𝓝 x] fun y => (((b i y / S y : ℝ) : ℂ) * φ y) := by
        filter_upwards [hW_open.mem_nhds hx] with y hy
        simp [ψ, ne_of_gt (show 0 < S y from hy)]
      exact hratio.congr_of_eventuallyEq hev
    · have hnotK : x ∉ K := fun hxK => hx (hS_pos_on_K x hxK)
      have hev : ψ i =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnotK] with y hy
        simp [ψ, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψ_tsupp : ∀ i ∈ t, tsupport (ψ i) ⊆ ball i.1 (R i) := by
    intro i _
    have hsupp : Function.support (ψ i) ⊆ closedBall i.1 (3 * R i / 4) := by
      intro x hx
      by_contra hnot
      apply hx
      have hbi0 : b i x = 0 := by
        have : x ∉ tsupport (b i) := by simpa [(b i).tsupport_eq] using hnot
        exact image_eq_zero_of_notMem_tsupport this
      simp [ψ, hbi0]
    exact (closure_minimal hsupp isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith [hR i]))
  have hψ_supp : ∀ i ∈ t, HasCompactSupport (ψ i) := by
    intro i hi
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall i.1 (R i)) ?_
    exact (subset_closure.trans (hψ_tsupp i hi)).trans Metric.ball_subset_closedBall
  have hφ_eq_sum : φ = fun x => ∑ i ∈ t, ψ i x := by
    ext x
    by_cases hx : x ∈ K
    · have hSx : S x ≠ 0 := ne_of_gt (hS_pos_on_K x hx)
      simp only [ψ, if_neg hSx]
      rw [← Finset.sum_mul]
      have hsum1 : ∑ i ∈ t, (((b i x / S x : ℝ) : ℂ)) = 1 := by
        have hreal : ∑ i ∈ t, (b i x / S x : ℝ) = 1 := by
          rw [← Finset.sum_div]
          exact div_self hSx
        exact_mod_cast hreal
      rw [hsum1, one_mul]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [ψ, hφ0]
  rw [hφ_eq_sum, MO227611.pairing_finset_sum_phi hp hu t ψ hψ_smooth hψ_supp]
  have hterm : ∀ i ∈ t, pairing p uHat (ψ i) = ∫ x, ψ i x • g x := by
    intro i hi
    rw [hgLoc_repr i (ψ i) (hψ_smooth i hi) (hψ_supp i hi) (hψ_tsupp i hi)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (ψ i)
    · rw [hg_agree i x (hψ_tsupp i hi hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [Finset.sum_congr rfl hterm]
  have hint_term : ∀ i ∈ t, Integrable (fun x : Space d => ψ i x • g x) volume := by
    intro i hi
    have heq_g : (fun x : Space d => ψ i x • g x) = fun x => ψ i x • gLoc i x := by
      ext x
      by_cases hx : x ∈ tsupport (ψ i)
      · rw [hg_agree i x (hψ_tsupp i hi hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [heq_g]
    exact ((hψ_smooth i hi).continuous.smul (hgLoc_smooth i).continuous).integrable_of_hasCompactSupport
      (hψ_supp i hi).smul_right
  rw [← integral_finsetSum t hint_term]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_smul]
