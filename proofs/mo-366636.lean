import OMAStatements.S_mo_366636
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open OMA.S_mo_366636

namespace OMA.P_mo_366636

open Bundle Manifold Filter Set MeasureTheory
open scoped BigOperators ContDiff Manifold Topology ENNReal

universe u

noncomputable section

/-! Part 1: Explicit formulas for `potentialMetric` and its derivatives -/

def e0 : Coordinates := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
def e1 : Coordinates := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

lemma e0_apply (i : Fin 2) : e0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [e0]

lemma e1_apply (i : Fin 2) : e1 i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [e1]

lemma coord_decomp (a : Coordinates) :
    a = (a 0).re • e0 + (a 0).im • (Complex.I • e0) +
        (a 1).re • e1 + (a 1).im • (Complex.I • e1) := by
  ext i
  fin_cases i <;>
    simp [e0, e1, Complex.ext_iff, Complex.add_re, Complex.add_im]

lemma hasFDerivAt_coord (i : Fin 2) (z : Coordinates) :
    HasFDerivAt (fun x : Coordinates => x i)
      ((EuclideanSpace.proj i).restrictScalars ℝ) z := by
  have h := ((EuclideanSpace.proj (𝕜 := ℂ) i : Coordinates →L[ℂ] ℂ).hasFDerivAt (x := z)).restrictScalars ℝ
  exact h

lemma hasFDerivAt_norm_sq_coord (i : Fin 2) (z : Coordinates) :
    HasFDerivAt (fun x : Coordinates => ‖x i‖ ^ 2)
      (2 • (innerSL ℝ (z i)).comp ((EuclideanSpace.proj i).restrictScalars ℝ)) z :=
  (hasFDerivAt_coord i z).norm_sq

lemma rpow_eq_pow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

lemma potential_denom_pos {μ : ℝ} (x : Coordinates) :
    0 < Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2 := by
  have h1 : 0 < 1 + ‖x 0‖ ^ 2 := by positivity
  have h2 : 0 < Real.rpow (1 + ‖x 0‖ ^ 2) μ := Real.rpow_pos_of_pos h1 μ
  linarith [sq_nonneg ‖x 1‖]

lemma hasFDerivAt_potential (μ : ℝ) (z : Coordinates) :
    HasFDerivAt (potential μ)
      (((Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2)⁻¹) •
        ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) •
          (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) +
          (2 • (innerSL ℝ (z 1)).comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)))) z := by
  have hpos1 : 0 < 1 + ‖z 0‖ ^ 2 := by positivity
  have hposF : 0 < Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2 := potential_denom_pos z
  have hu : HasFDerivAt (fun x : Coordinates => 1 + ‖x 0‖ ^ 2)
      (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) z :=
    (hasFDerivAt_norm_sq_coord 0 z).const_add 1
  have hrpow : HasFDerivAt (fun x : Coordinates => Real.rpow (1 + ‖x 0‖ ^ 2) μ)
      ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) •
        (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ))) z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hpos1.ne')).hasFDerivAt
    have hcomp := hr.comp z hu
    have heq1 : (ContinuousLinearMap.toSpanSingleton ℝ
        (μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1))).comp
        (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) =
        (μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) •
        (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) := by
      ext v; simp; ring
    simp only [← rpow_eq_pow] at hcomp
    rwa [heq1] at hcomp
  have hF := hrpow.add (hasFDerivAt_norm_sq_coord 1 z)
  have hlog := (Real.hasDerivAt_log hposF.ne').hasFDerivAt.comp z hF
  have heq2 : (ContinuousLinearMap.toSpanSingleton ℝ
      ((Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2)⁻¹)).comp
      ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) •
        (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) +
        (2 • (innerSL ℝ (z 1)).comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ))) =
      ((Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2)⁻¹) •
      ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) •
        (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) +
        (2 • (innerSL ℝ (z 1)).comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ))) := by
    ext v; simp; ring
  rwa [heq2] at hlog

lemma antihol_potential_0 (μ : ℝ) (z : Coordinates) :
    antiholomorphicDerivative 0 (fun x => (potential μ x : ℂ)) z =
      ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1) /
        (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) : ℝ) : ℂ) * z 0 := by
  have hof : HasFDerivAt (fun x => (potential μ x : ℂ))
      (Complex.ofRealCLM.comp
        (((Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2)⁻¹) •
          ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) •
            (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) +
            (2 • (innerSL ℝ (z 1)).comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ))))) z := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_potential μ z)
    exact h
  simp only [antiholomorphicDerivative, hof.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    add_apply, ContinuousLinearMap.coe_restrictScalars',
    (EuclideanSpace.coe_proj ℂ), PiLp.single_apply, innerSL_apply_apply,
    Complex.inner, Complex.ofRealCLM_apply, div_eq_mul_inv]
  apply Complex.ext <;> simp <;> ring

lemma antihol_potential_1 (μ : ℝ) (z : Coordinates) :
    antiholomorphicDerivative 1 (fun x => (potential μ x : ℂ)) z =
      (((Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * z 1 := by
  have hof : HasFDerivAt (fun x => (potential μ x : ℂ))
      (Complex.ofRealCLM.comp
        (((Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2)⁻¹) •
          ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) •
            (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) +
            (2 • (innerSL ℝ (z 1)).comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ))))) z := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_potential μ z)
    exact h
  simp only [antiholomorphicDerivative, hof.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    add_apply, ContinuousLinearMap.coe_restrictScalars',
    (EuclideanSpace.coe_proj ℂ), PiLp.single_apply, innerSL_apply_apply,
    Complex.inner, Complex.ofRealCLM_apply, div_eq_mul_inv]
  apply Complex.ext <;> simp <;> ring

/-! Part 2: Wirtinger derivative rules for general functions -/

lemma holomorphicDerivative_congr {i : Fin 2} {f g : Coordinates → ℂ} {z : Coordinates}
    (h : f =ᶠ[𝓝 z] g) :
    holomorphicDerivative i f z = holomorphicDerivative i g z := by
  simp only [holomorphicDerivative, h.fderiv_eq]

lemma antiholomorphicDerivative_congr {i : Fin 2} {f g : Coordinates → ℂ} {z : Coordinates}
    (h : f =ᶠ[𝓝 z] g) :
    antiholomorphicDerivative i f z = antiholomorphicDerivative i g z := by
  simp only [antiholomorphicDerivative, h.fderiv_eq]

lemma holomorphicDerivative_add {i : Fin 2} {f g : Coordinates → ℂ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    holomorphicDerivative i (fun x => f x + g x) z =
      holomorphicDerivative i f z + holomorphicDerivative i g z := by
  simp only [holomorphicDerivative, fderiv_fun_add hf hg, add_apply]
  ring

lemma antiholomorphicDerivative_add {i : Fin 2} {f g : Coordinates → ℂ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    antiholomorphicDerivative i (fun x => f x + g x) z =
      antiholomorphicDerivative i f z + antiholomorphicDerivative i g z := by
  simp only [antiholomorphicDerivative, fderiv_fun_add hf hg, add_apply]
  ring

lemma holomorphicDerivative_sub {i : Fin 2} {f g : Coordinates → ℂ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    holomorphicDerivative i (fun x => f x - g x) z =
      holomorphicDerivative i f z - holomorphicDerivative i g z := by
  simp only [holomorphicDerivative, fderiv_fun_sub hf hg, sub_apply]
  ring

lemma antiholomorphicDerivative_sub {i : Fin 2} {f g : Coordinates → ℂ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    antiholomorphicDerivative i (fun x => f x - g x) z =
      antiholomorphicDerivative i f z - antiholomorphicDerivative i g z := by
  simp only [antiholomorphicDerivative, fderiv_fun_sub hf hg, sub_apply]
  ring

lemma holomorphicDerivative_const_mul {i : Fin 2} (c : ℂ) {f : Coordinates → ℂ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) :
    holomorphicDerivative i (fun x => c * f x) z = c * holomorphicDerivative i f z := by
  have h : HasFDerivAt (fun x => c * f x) ((ContinuousLinearMap.mul ℝ ℂ c).comp (fderiv ℝ f z)) z :=
    (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp z hf.hasFDerivAt
  simp only [holomorphicDerivative, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply']
  ring

lemma antiholomorphicDerivative_const_mul {i : Fin 2} (c : ℂ) {f : Coordinates → ℂ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) :
    antiholomorphicDerivative i (fun x => c * f x) z = c * antiholomorphicDerivative i f z := by
  have h : HasFDerivAt (fun x => c * f x) ((ContinuousLinearMap.mul ℝ ℂ c).comp (fderiv ℝ f z)) z :=
    (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp z hf.hasFDerivAt
  simp only [antiholomorphicDerivative, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply']
  ring

lemma holomorphicDerivative_const {i : Fin 2} (c : ℂ) (z : Coordinates) :
    holomorphicDerivative i (fun _ => c) z = 0 := by
  simp [holomorphicDerivative]

lemma antiholomorphicDerivative_const {i : Fin 2} (c : ℂ) (z : Coordinates) :
    antiholomorphicDerivative i (fun _ => c) z = 0 := by
  simp [antiholomorphicDerivative]

lemma holomorphicDerivative_mul {i : Fin 2} {f g : Coordinates → ℂ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    holomorphicDerivative i (fun x => f x * g x) z =
      holomorphicDerivative i f z * g z + f z * holomorphicDerivative i g z := by
  have h : fderiv ℝ (fun x => f x * g x) z =
      f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [holomorphicDerivative, h, add_apply,
    smul_apply, smul_eq_mul]
  ring

lemma holomorphicDerivative_ofReal_mul {i : Fin 2} {f : Coordinates → ℝ} {g : Coordinates → ℂ}
    {z : Coordinates} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    holomorphicDerivative i (fun x => (f x : ℂ) * g x) z =
      holomorphicDerivative i (fun x => (f x : ℂ)) z * g z +
      (f z : ℂ) * holomorphicDerivative i g z :=
  holomorphicDerivative_mul (Complex.ofRealCLM.differentiableAt.comp z hf) hg

lemma holomorphicDerivative_coord (i j : Fin 2) (z : Coordinates) :
    holomorphicDerivative i (fun x => x j) z = if i = j then 1 else 0 := by
  simp only [holomorphicDerivative, (hasFDerivAt_coord j z).fderiv,
    ContinuousLinearMap.coe_restrictScalars', (EuclideanSpace.coe_proj ℂ),
    PiLp.single_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Complex.I_mul_I]
    norm_num
  · simp [h, Ne.symm h]

lemma holomorphicDerivative_star_of_differentiableAt_C {i : Fin 2} {f : Coordinates → ℂ}
    {z : Coordinates} (hf : DifferentiableAt ℂ f z) :
    holomorphicDerivative i (fun x => star (f x)) z = 0 := by
  have h1 : HasFDerivAt (fun x => star (f x))
      (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ f z).restrictScalars ℝ)) z := by
    have h := Complex.conjCLE.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
    exact h
  simp only [holomorphicDerivative, h1.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    ContinuousLinearMap.coe_restrictScalars']
  have hI : EuclideanSpace.single i Complex.I = Complex.I • EuclideanSpace.single i (1 : ℂ) := by
    ext k
    fin_cases k <;> fin_cases i <;> simp
  rw [hI, map_smul, smul_eq_mul, map_mul, Complex.conj_I]
  set w := (starRingEnd ℂ) ((fderiv ℂ f z) (EuclideanSpace.single i 1))
  have hII : Complex.I * (-Complex.I * w) = w := by
    calc Complex.I * (-Complex.I * w) = -(Complex.I * Complex.I) * w := by ring
      _ = w := by rw [Complex.I_mul_I]; ring
  rw [hII]
  ring

lemma holomorphicDerivative_ofReal_norm_sq_coord (i j : Fin 2) (z : Coordinates) :
    holomorphicDerivative i (fun x => (‖x j‖ ^ 2 : ℂ)) z =
      if i = j then star (z j) else 0 := by
  have hof : HasFDerivAt (fun x => ((‖x j‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        (2 • (innerSL ℝ (z j)).comp ((EuclideanSpace.proj j).restrictScalars ℝ))) z := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_norm_sq_coord j z)
    exact h
  have heq : (fun x : Coordinates => (‖x j‖ ^ 2 : ℂ)) = (fun x => ((‖x j‖ ^ 2 : ℝ) : ℂ)) := by
    ext x; simp
  rw [heq]
  simp only [holomorphicDerivative, hof.fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.coe_restrictScalars',
    (EuclideanSpace.coe_proj ℂ), PiLp.single_apply, innerSL_apply_apply,
    Complex.inner, Complex.ofRealCLM_apply]
  by_cases h : i = j
  · subst h
    apply Complex.ext <;> simp <;> ring
  · simp [h, Ne.symm h]

lemma holomorphicDerivative_comp_real {i : Fin 2} {g : ℝ → ℝ} {f : Coordinates → ℝ}
    {z : Coordinates} {g' : ℝ} (hg : HasDerivAt g g' (f z)) (hf : DifferentiableAt ℝ f z) :
    holomorphicDerivative i (fun x => (g (f x) : ℂ)) z =
      (g' : ℂ) * holomorphicDerivative i (fun x => (f x : ℂ)) z := by
  have hcomp : HasFDerivAt (fun x => (g (f x) : ℂ))
      (Complex.ofRealCLM.comp (g' • fderiv ℝ f z)) z := by
    have h1 := hg.hasFDerivAt.comp z hf.hasFDerivAt
    have h2 : (ContinuousLinearMap.toSpanSingleton ℝ g').comp (fderiv ℝ f z) =
        g' • fderiv ℝ f z := by
      ext v; simp; ring
    rw [h2] at h1
    exact Complex.ofRealCLM.hasFDerivAt.comp z h1
  have hfC : HasFDerivAt (fun x => (f x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  simp only [holomorphicDerivative, hcomp.fderiv, hfC.fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma holomorphicDerivative_ofReal_one_add_norm_sq_zero (i : Fin 2) (z : Coordinates) :
    holomorphicDerivative i (fun x : Coordinates => ((1 + ‖x 0‖ ^ 2 : ℝ) : ℂ)) z =
      if i = 0 then star (z 0) else 0 := by
  have hd_nsq : DifferentiableAt ℝ (fun x : Coordinates => ((‖x 0‖ ^ 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hasFDerivAt_norm_sq_coord 0 z).differentiableAt
  have heq1 : (fun x : Coordinates => ((1 + ‖x 0‖ ^ 2 : ℝ) : ℂ)) =
      fun x => (1 : ℂ) + ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    ext x; exact Complex.ofReal_add 1 (‖x 0‖ ^ 2)
  have heq2 : (fun x : Coordinates => ((‖x 0‖ ^ 2 : ℝ) : ℂ)) =
      fun x => (‖x 0‖ ^ 2 : ℂ) := by
    ext x; exact Complex.ofReal_pow ‖x 0‖ 2
  rw [heq1, holomorphicDerivative_add (differentiableAt_const (1 : ℂ)) hd_nsq,
    holomorphicDerivative_const, zero_add, heq2, holomorphicDerivative_ofReal_norm_sq_coord]

lemma holomorphicDerivative_ofReal_den (i : Fin 2) (μ : ℝ) (z : Coordinates) :
    holomorphicDerivative i
      (fun x : Coordinates => ((Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2 : ℝ) : ℂ)) z =
      if i = 0 then ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1) : ℝ) : ℂ) * star (z 0)
      else star (z 1) := by
  have h1u : 0 < 1 + ‖z 0‖ ^ 2 := by positivity
  have hdu : DifferentiableAt ℝ (fun x : Coordinates => 1 + ‖x 0‖ ^ 2) z :=
    ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
  have hr1 : DifferentiableAt ℝ (fun x : Coordinates => Real.rpow (1 + ‖x 0‖ ^ 2) μ) z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1u.ne')).differentiableAt
    have hc := hr.comp z hdu
    exact hc
  have hc1 : DifferentiableAt ℝ (fun x : Coordinates => ((Real.rpow (1 + ‖x 0‖ ^ 2) μ : ℝ) : ℂ)) z := by
    have h := Complex.ofRealCLM.differentiableAt.comp z hr1
    exact h
  have hc2 : DifferentiableAt ℝ (fun x : Coordinates => ((‖x 1‖ ^ 2 : ℝ) : ℂ)) z := by
    have h := Complex.ofRealCLM.differentiableAt.comp z (hasFDerivAt_norm_sq_coord 1 z).differentiableAt
    exact h
  have heq1 : (fun x : Coordinates => ((Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2 : ℝ) : ℂ)) =
      fun x => ((Real.rpow (1 + ‖x 0‖ ^ 2) μ : ℝ) : ℂ) + ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    ext x; exact Complex.ofReal_add _ _
  have heq2 : (fun x : Coordinates => ((‖x 1‖ ^ 2 : ℝ) : ℂ)) = fun x => (‖x 1‖ ^ 2 : ℂ) := by
    ext x; exact Complex.ofReal_pow ‖x 1‖ 2
  rw [heq1, holomorphicDerivative_add hc1 hc2, heq2, holomorphicDerivative_ofReal_norm_sq_coord i 1 z]
  have hg : HasDerivAt (fun t : ℝ => Real.rpow t μ)
      (μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1)) (1 + ‖z 0‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1u.ne')
  rw [holomorphicDerivative_comp_real (i := i) hg hdu, holomorphicDerivative_ofReal_one_add_norm_sq_zero]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-! Part 3: Exact Hermitian matrix `H_μ` of `potentialMetric μ` -/

def potH (μ : ℝ) (z : Coordinates) (i j : Fin 2) : ℂ :=
  holomorphicDerivative i (antiholomorphicDerivative j (fun x => (potential μ x : ℂ))) z

lemma potH_00 (μ : ℝ) (z : Coordinates) :
    potH μ z 0 0 =
      ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 2) *
        ((1 + μ * ‖z 0‖ ^ 2) * ‖z 1‖ ^ 2 + Real.rpow (1 + ‖z 0‖ ^ 2) μ) /
        (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  unfold potH
  have hfun : antiholomorphicDerivative 0 (fun x => (potential μ x : ℂ)) =
      fun x => ((μ * Real.rpow (1 + ‖x 0‖ ^ 2) (μ - 1) /
        (Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2) : ℝ) : ℂ) * x 0 := by
    ext x; exact antihol_potential_0 μ x
  rw [hfun]
  set u := ‖z 0‖ ^ 2
  set v := ‖z 1‖ ^ 2
  set A := Real.rpow (1 + u) μ
  set F := A + v
  have h1u : 0 < 1 + u := by positivity
  have hF : 0 < F := potential_denom_pos z
  let num : Coordinates → ℝ := fun x => μ * Real.rpow (1 + ‖x 0‖ ^ 2) (μ - 1)
  let den : Coordinates → ℝ := fun x => Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2
  have hdu : DifferentiableAt ℝ (fun x : Coordinates => 1 + ‖x 0‖ ^ 2) z :=
    ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
  have hdv : DifferentiableAt ℝ (fun x : Coordinates => ‖x 1‖ ^ 2) z :=
    (hasFDerivAt_norm_sq_coord 1 z).differentiableAt
  have hnum : DifferentiableAt ℝ num z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl h1u.ne')).differentiableAt
    exact (hr.comp z hdu).const_mul μ
  have hden : DifferentiableAt ℝ den z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1u.ne')).differentiableAt
    exact (hr.comp z hdu).add hdv
  have hinv : DifferentiableAt ℝ (fun x => (den x)⁻¹) z := hden.inv hF.ne'
  have hquot : DifferentiableAt ℝ (fun x => num x / den x) z := by
    have h1 : (fun x => num x / den x) = fun x => num x * (den x)⁻¹ := by
      ext x; exact div_eq_mul_inv _ _
    rw [h1]; exact hnum.mul hinv
  rw [holomorphicDerivative_ofReal_mul hquot (hasFDerivAt_coord 0 z).differentiableAt]
  rw [holomorphicDerivative_coord 0 0 z]
  simp only [↓reduceIte, mul_one]
  have hdiv_eq : (fun x => ((num x / den x : ℝ) : ℂ)) =
      fun x => (num x : ℂ) * ((den x)⁻¹ : ℂ) := by
    ext x; simp [div_eq_mul_inv]
  have hc_num : DifferentiableAt ℝ (fun x => (num x : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hnum
  have hc_inv : DifferentiableAt ℝ (fun x => ((den x)⁻¹ : ℂ)) z := by
    have h1 : (fun x => ((den x)⁻¹ : ℂ)) = fun x => (((den x)⁻¹ : ℝ) : ℂ) := by ext x; simp
    rw [h1]
    exact Complex.ofRealCLM.differentiableAt.comp z hinv
  rw [hdiv_eq, holomorphicDerivative_mul hc_num hc_inv]
  have h_num_d : holomorphicDerivative 0 (fun x => (num x : ℂ)) z =
      ((μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) : ℝ) : ℂ) * star (z 0) := by
    have hg : HasDerivAt (fun t : ℝ => μ * Real.rpow t (μ - 1))
        (μ * ((μ - 1) * Real.rpow (1 + u) (μ - 1 - 1))) (1 + u) :=
      (Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl h1u.ne')).const_mul μ
    rw [holomorphicDerivative_comp_real hg hdu, holomorphicDerivative_ofReal_one_add_norm_sq_zero]
    simp only [↓reduceIte]
    have hexp : μ - 1 - 1 = μ - 2 := by ring
    rw [hexp]
    push_cast; ring
  have h_den_d : holomorphicDerivative 0 (fun x => (den x : ℂ)) z =
      ((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) * star (z 0) := by
    simpa [den] using holomorphicDerivative_ofReal_den 0 μ z
  have h_inv_d : holomorphicDerivative 0 (fun x => ((den x)⁻¹ : ℂ)) z =
      ((-(F ^ 2)⁻¹ : ℝ) : ℂ) * (((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) * star (z 0)) := by
    have hg : HasDerivAt (fun t : ℝ => t⁻¹) (-(F ^ 2)⁻¹) F := hasDerivAt_inv hF.ne'
    have heq : (fun x => ((den x)⁻¹ : ℂ)) = fun x => (((den x)⁻¹ : ℝ) : ℂ) := by ext x; simp
    rw [heq, holomorphicDerivative_comp_real (i := 0) hg hden, h_den_d]
  rw [h_num_d, h_inv_d]
  have hzz : star (z 0) * z 0 = (u : ℂ) := by
    simp [u, Complex.normSq_eq_norm_sq, Complex.mul_conj', mul_comm]
  have hpow1 : Real.rpow (1 + u) (μ - 1) = Real.rpow (1 + u) (μ - 2) * (1 + u) := by
    simp only [rpow_eq_pow]
    rw [← Real.rpow_add_one h1u.ne']
    congr 1; ring
  have hpow2 : A = Real.rpow (1 + u) (μ - 2) * (1 + u) ^ 2 := by
    have : A = Real.rpow (1 + u) (μ - 1) * (1 + u) := by
      simp only [A, rpow_eq_pow]
      rw [← Real.rpow_add_one h1u.ne']
      congr 1; ring
    rw [this, hpow1]; ring
  simp only [num, den]
  change (((μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) : ℝ) : ℂ) * star (z 0) * (F : ℂ)⁻¹ +
      ((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) *
        (((-(F ^ 2)⁻¹ : ℝ) : ℂ) * (((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) * star (z 0)))) *
      z 0 + ((μ * Real.rpow (1 + u) (μ - 1) / F : ℝ) : ℂ) =
    ((μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) / F ^ 2 : ℝ) : ℂ)
  have hLHS :
      (((μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) : ℝ) : ℂ) * star (z 0) * (F : ℂ)⁻¹ +
        ((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) *
          (((-(F ^ 2)⁻¹ : ℝ) : ℂ) * (((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) * star (z 0)))) *
        z 0 =
      ((μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) * u / F -
        (μ * Real.rpow (1 + u) (μ - 1)) ^ 2 * u / F ^ 2 : ℝ) : ℂ) := by
    have hfactor : ((((μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) : ℝ) : ℂ) * star (z 0) * (F : ℂ)⁻¹ +
        ((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) *
          (((-(F ^ 2)⁻¹ : ℝ) : ℂ) * (((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) * star (z 0)))) *
        z 0) =
      (((μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) : ℝ) : ℂ) * (F : ℂ)⁻¹ +
        ((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) *
          (((-(F ^ 2)⁻¹ : ℝ) : ℂ) * ((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ))) *
        (star (z 0) * z 0) := by ring
    rw [hfactor, hzz]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [hLHS]
  rw [← Complex.ofReal_add]
  congr 1
  have hFneR : F ≠ 0 := hF.ne'
  have hF2neR : F ^ 2 ≠ 0 := pow_ne_zero 2 hFneR
  apply mul_right_cancel₀ hF2neR
  have h1 : (μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) * u / F -
      (μ * Real.rpow (1 + u) (μ - 1)) ^ 2 * u / F ^ 2 +
      μ * Real.rpow (1 + u) (μ - 1) / F) * F ^ 2 =
      μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) * u * F -
      (μ * Real.rpow (1 + u) (μ - 1)) ^ 2 * u +
      μ * Real.rpow (1 + u) (μ - 1) * F := by
    calc (μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) * u / F -
          (μ * Real.rpow (1 + u) (μ - 1)) ^ 2 * u / F ^ 2 +
          μ * Real.rpow (1 + u) (μ - 1) / F) * F ^ 2
        = (μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) * u / F) * (F * F) -
          ((μ * Real.rpow (1 + u) (μ - 1)) ^ 2 * u / F ^ 2) * F ^ 2 +
          (μ * Real.rpow (1 + u) (μ - 1) / F) * (F * F) := by ring
      _ = (μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) * u / F * F) * F -
          (μ * Real.rpow (1 + u) (μ - 1)) ^ 2 * u +
          (μ * Real.rpow (1 + u) (μ - 1) / F * F) * F := by
            rw [div_mul_cancel₀ _ hF2neR]; ring
      _ = μ * (μ - 1) * Real.rpow (1 + u) (μ - 2) * u * F -
          (μ * Real.rpow (1 + u) (μ - 1)) ^ 2 * u +
          μ * Real.rpow (1 + u) (μ - 1) * F := by
            rw [div_mul_cancel₀ _ hFneR, div_mul_cancel₀ _ hFneR]
  rw [h1, div_mul_cancel₀ _ hF2neR, hpow1]
  have hAeq : F = Real.rpow (1 + u) (μ - 2) * (1 + u) ^ 2 + v := by
    dsimp only [F]; rw [hpow2]
  rw [hAeq, hpow2]
  ring

lemma potH_01 (μ : ℝ) (z : Coordinates) :
    potH μ z 0 1 =
      ((-μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1) /
        (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 2 : ℝ) : ℂ) * (star (z 0) * z 1) := by
  unfold potH
  have hfun : antiholomorphicDerivative 1 (fun x => (potential μ x : ℂ)) =
      fun x => (((Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * x 1 := by
    ext x; exact antihol_potential_1 μ x
  rw [hfun]
  set u := ‖z 0‖ ^ 2
  set v := ‖z 1‖ ^ 2
  set F := Real.rpow (1 + u) μ + v
  have h1u : 0 < 1 + u := by positivity
  have hF : 0 < F := potential_denom_pos z
  let den : Coordinates → ℝ := fun x => Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2
  have hdu : DifferentiableAt ℝ (fun x : Coordinates => 1 + ‖x 0‖ ^ 2) z :=
    ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
  have hdv : DifferentiableAt ℝ (fun x : Coordinates => ‖x 1‖ ^ 2) z :=
    (hasFDerivAt_norm_sq_coord 1 z).differentiableAt
  have hden : DifferentiableAt ℝ den z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1u.ne')).differentiableAt
    exact (hr.comp z hdu).add hdv
  have hinv : DifferentiableAt ℝ (fun x => (den x)⁻¹) z := hden.inv hF.ne'
  rw [holomorphicDerivative_ofReal_mul hinv (hasFDerivAt_coord 1 z).differentiableAt]
  rw [holomorphicDerivative_coord 0 1 z]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
  have hg : HasDerivAt (fun t : ℝ => t⁻¹) (-(F ^ 2)⁻¹) F := hasDerivAt_inv hF.ne'
  rw [holomorphicDerivative_comp_real hg hden]
  have h_den_d : holomorphicDerivative 0 (fun x => (den x : ℂ)) z =
      ((μ * Real.rpow (1 + u) (μ - 1) : ℝ) : ℂ) * star (z 0) := by
    simpa [den] using holomorphicDerivative_ofReal_den 0 μ z
  rw [h_den_d]
  push_cast; ring

lemma potH_10 (μ : ℝ) (z : Coordinates) :
    potH μ z 1 0 =
      ((-μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1) /
        (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 2 : ℝ) : ℂ) * (star (z 1) * z 0) := by
  unfold potH
  have hfun : antiholomorphicDerivative 0 (fun x => (potential μ x : ℂ)) =
      fun x => ((μ * Real.rpow (1 + ‖x 0‖ ^ 2) (μ - 1) /
        (Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2) : ℝ) : ℂ) * x 0 := by
    ext x; exact antihol_potential_0 μ x
  rw [hfun]
  set u := ‖z 0‖ ^ 2
  set v := ‖z 1‖ ^ 2
  set F := Real.rpow (1 + u) μ + v
  have h1u : 0 < 1 + u := by positivity
  have hF : 0 < F := potential_denom_pos z
  let num : Coordinates → ℝ := fun x => μ * Real.rpow (1 + ‖x 0‖ ^ 2) (μ - 1)
  let den : Coordinates → ℝ := fun x => Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2
  have hdu : DifferentiableAt ℝ (fun x : Coordinates => 1 + ‖x 0‖ ^ 2) z :=
    ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
  have hdv : DifferentiableAt ℝ (fun x : Coordinates => ‖x 1‖ ^ 2) z :=
    (hasFDerivAt_norm_sq_coord 1 z).differentiableAt
  have hnum : DifferentiableAt ℝ num z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl h1u.ne')).differentiableAt
    exact (hr.comp z hdu).const_mul μ
  have hden : DifferentiableAt ℝ den z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1u.ne')).differentiableAt
    exact (hr.comp z hdu).add hdv
  have hinv : DifferentiableAt ℝ (fun x => (den x)⁻¹) z := hden.inv hF.ne'
  have hquot : DifferentiableAt ℝ (fun x => num x / den x) z := by
    have h1 : (fun x => num x / den x) = fun x => num x * (den x)⁻¹ := by
      ext x; exact div_eq_mul_inv _ _
    rw [h1]; exact hnum.mul hinv
  rw [holomorphicDerivative_ofReal_mul hquot (hasFDerivAt_coord 0 z).differentiableAt]
  rw [holomorphicDerivative_coord 1 0 z]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero]
  have hdiv_eq : (fun x => ((num x / den x : ℝ) : ℂ)) =
      fun x => (num x : ℂ) * ((den x)⁻¹ : ℂ) := by ext x; simp [div_eq_mul_inv]
  have hc_num : DifferentiableAt ℝ (fun x => (num x : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hnum
  have hc_inv : DifferentiableAt ℝ (fun x => ((den x)⁻¹ : ℂ)) z := by
    have h1 : (fun x => ((den x)⁻¹ : ℂ)) = fun x => (((den x)⁻¹ : ℝ) : ℂ) := by ext x; simp
    rw [h1]
    exact Complex.ofRealCLM.differentiableAt.comp z hinv
  rw [hdiv_eq, holomorphicDerivative_mul hc_num hc_inv]
  have h_num_d : holomorphicDerivative 1 (fun x => (num x : ℂ)) z = 0 := by
    have hg : HasDerivAt (fun t : ℝ => μ * Real.rpow t (μ - 1))
        (μ * ((μ - 1) * Real.rpow (1 + u) (μ - 1 - 1))) (1 + u) :=
      (Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl h1u.ne')).const_mul μ
    rw [holomorphicDerivative_comp_real hg hdu, holomorphicDerivative_ofReal_one_add_norm_sq_zero]
    simp
  have h_den_d : holomorphicDerivative 1 (fun x => (den x : ℂ)) z = star (z 1) := by
    simpa [den] using holomorphicDerivative_ofReal_den 1 μ z
  have h_inv_d : holomorphicDerivative 1 (fun x => ((den x)⁻¹ : ℂ)) z =
      ((-(F ^ 2)⁻¹ : ℝ) : ℂ) * star (z 1) := by
    have hg : HasDerivAt (fun t : ℝ => t⁻¹) (-(F ^ 2)⁻¹) F := hasDerivAt_inv hF.ne'
    have heq : (fun x => ((den x)⁻¹ : ℂ)) = fun x => (((den x)⁻¹ : ℝ) : ℂ) := by ext x; simp
    rw [heq, holomorphicDerivative_comp_real (i := 1) hg hden, h_den_d]
  rw [h_num_d, h_inv_d]
  simp only [zero_mul, zero_add]
  dsimp only [num, F, u, v]
  push_cast
  simp only [div_eq_mul_inv]
  ring

lemma potH_11 (μ : ℝ) (z : Coordinates) :
    potH μ z 1 1 =
      ((Real.rpow (1 + ‖z 0‖ ^ 2) μ /
        (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  unfold potH
  have hfun : antiholomorphicDerivative 1 (fun x => (potential μ x : ℂ)) =
      fun x => (((Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * x 1 := by
    ext x; exact antihol_potential_1 μ x
  rw [hfun]
  set u := ‖z 0‖ ^ 2
  set v := ‖z 1‖ ^ 2
  set A := Real.rpow (1 + u) μ
  set F := A + v
  have h1u : 0 < 1 + u := by positivity
  have hF : 0 < F := potential_denom_pos z
  let den : Coordinates → ℝ := fun x => Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2
  have hdu : DifferentiableAt ℝ (fun x : Coordinates => 1 + ‖x 0‖ ^ 2) z :=
    ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
  have hdv : DifferentiableAt ℝ (fun x : Coordinates => ‖x 1‖ ^ 2) z :=
    (hasFDerivAt_norm_sq_coord 1 z).differentiableAt
  have hden : DifferentiableAt ℝ den z := by
    have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1u.ne')).differentiableAt
    exact (hr.comp z hdu).add hdv
  have hinv : DifferentiableAt ℝ (fun x => (den x)⁻¹) z := hden.inv hF.ne'
  rw [holomorphicDerivative_ofReal_mul hinv (hasFDerivAt_coord 1 z).differentiableAt]
  rw [holomorphicDerivative_coord 1 1 z]
  simp only [↓reduceIte, mul_one]
  have hg : HasDerivAt (fun t : ℝ => t⁻¹) (-(F ^ 2)⁻¹) F := hasDerivAt_inv hF.ne'
  rw [holomorphicDerivative_comp_real hg hden]
  have h_den_d : holomorphicDerivative 1 (fun x => (den x : ℂ)) z = star (z 1) := by
    simpa [den] using holomorphicDerivative_ofReal_den 1 μ z
  rw [h_den_d]
  have hzz : star (z 1) * z 1 = (v : ℂ) := by
    simp [v, Complex.normSq_eq_norm_sq, Complex.mul_conj', mul_comm]
  have hFne : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.ne'
  calc (((-(F ^ 2)⁻¹ : ℝ) : ℂ) * star (z 1)) * z 1 + ((F⁻¹ : ℝ) : ℂ)
      = ((-(F ^ 2)⁻¹ : ℝ) : ℂ) * (star (z 1) * z 1) + ((F⁻¹ : ℝ) : ℂ) := by ring
    _ = ((-(F ^ 2)⁻¹ : ℝ) : ℂ) * (v : ℂ) + ((F⁻¹ : ℝ) : ℂ) := by rw [hzz]
    _ = ((A / F ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hFne]; simp [F]

lemma det_potH (μ : ℝ) (z : Coordinates) :
    potH μ z 0 0 * potH μ z 1 1 - potH μ z 0 1 * potH μ z 1 0 =
      ((μ * Real.rpow (1 + ‖z 0‖ ^ 2) (2 * μ - 2) /
        (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 3 : ℝ) : ℂ) := by
  rw [potH_00, potH_11, potH_01, potH_10]
  set u := ‖z 0‖ ^ 2
  set v := ‖z 1‖ ^ 2
  set A := Real.rpow (1 + u) μ
  set F := A + v
  have h1u : 0 < 1 + u := by positivity
  have hF : 0 < F := potential_denom_pos z
  have hzz0 : star (z 0) * z 0 = (u : ℂ) := by
    simp [u, Complex.normSq_eq_norm_sq, Complex.mul_conj', mul_comm]
  have hzz1 : star (z 1) * z 1 = (v : ℂ) := by
    simp [v, Complex.normSq_eq_norm_sq, Complex.mul_conj', mul_comm]
  have hprod : (star (z 0) * z 1) * (star (z 1) * z 0) = (u : ℂ) * (v : ℂ) := by
    calc (star (z 0) * z 1) * (star (z 1) * z 0)
        = (star (z 0) * z 0) * (star (z 1) * z 1) := by ring
      _ = (u : ℂ) * (v : ℂ) := by rw [hzz0, hzz1]
  have h1 : Real.rpow (1 + u) (μ - 2) * A = Real.rpow (1 + u) (2 * μ - 2) := by
    simp only [A, rpow_eq_pow]
    rw [← Real.rpow_add h1u]
    congr 1; ring
  have h2 : Real.rpow (1 + u) (μ - 1) * Real.rpow (1 + u) (μ - 1) =
      Real.rpow (1 + u) (2 * μ - 2) := by
    simp only [rpow_eq_pow]
    rw [← Real.rpow_add h1u]
    congr 1; ring
  have hstep :
      ((μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) / F ^ 2 : ℝ) : ℂ) *
          ((A / F ^ 2 : ℝ) : ℂ) -
        (((-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2 : ℝ) : ℂ) * (star (z 0) * z 1)) *
          (((-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2 : ℝ) : ℂ) * (star (z 1) * z 0)) =
      ((μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) / F ^ 2 * (A / F ^ 2) : ℝ) : ℂ) -
        (((-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2) * (-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2) : ℝ) : ℂ) *
          ((star (z 0) * z 1) * (star (z 1) * z 0)) := by
    push_cast; ring
  change ((μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) / F ^ 2 : ℝ) : ℂ) *
      ((A / F ^ 2 : ℝ) : ℂ) -
    (((-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2 : ℝ) : ℂ) * (star (z 0) * z 1)) *
      (((-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2 : ℝ) : ℂ) * (star (z 1) * z 0)) =
    ((μ * Real.rpow (1 + u) (2 * μ - 2) / F ^ 3 : ℝ) : ℂ)
  rw [hstep, hprod]
  have hFneR : F ≠ 0 := hF.ne'
  have huv_cast : (u : ℂ) * (v : ℂ) = ((u * v : ℝ) : ℂ) := (Complex.ofReal_mul u v).symm
  rw [huv_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  have hnum_eq :
      μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) * A -
        (-μ * Real.rpow (1 + u) (μ - 1)) * (-μ * Real.rpow (1 + u) (μ - 1)) * (u * v) =
      μ * Real.rpow (1 + u) (2 * μ - 2) * F := by
    calc μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) * A -
          (-μ * Real.rpow (1 + u) (μ - 1)) * (-μ * Real.rpow (1 + u) (μ - 1)) * (u * v)
        = μ * (Real.rpow (1 + u) (μ - 2) * A) * ((1 + μ * u) * v + A) -
          μ ^ 2 * (Real.rpow (1 + u) (μ - 1) * Real.rpow (1 + u) (μ - 1)) * (u * v) := by ring
      _ = μ * Real.rpow (1 + u) (2 * μ - 2) * (A + v) := by rw [h1, h2]; ring
      _ = μ * Real.rpow (1 + u) (2 * μ - 2) * F := rfl
  calc μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) / F ^ 2 * (A / F ^ 2) -
        (-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2 * (-μ * Real.rpow (1 + u) (μ - 1) / F ^ 2)) * (u * v)
      = (μ * Real.rpow (1 + u) (μ - 2) * ((1 + μ * u) * v + A) * A -
          (-μ * Real.rpow (1 + u) (μ - 1)) * (-μ * Real.rpow (1 + u) (μ - 1)) * (u * v)) / F ^ 4 := by
        field_simp [hFneR]
    _ = (μ * Real.rpow (1 + u) (2 * μ - 2) * F) / F ^ 4 := by rw [hnum_eq]
    _ = μ * Real.rpow (1 + u) (2 * μ - 2) / F ^ 3 := by
        field_simp [hFneR]

lemma potentialMetric_pos {μ : ℝ} (hμ : 0 < μ) (z a : Coordinates) (ha : a ≠ 0) :
    0 < potentialMetric μ z a a := by
  unfold potentialMetric
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, potH μ z i j * a i * star (a j)).re =
      (potH μ z 0 0).re * ‖a 0‖ ^ 2 + (potH μ z 1 1).re * ‖a 1‖ ^ 2 +
        2 * (potH μ z 0 1 * a 0 * star (a 1)).re := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : (potH μ z 0 0 * a 0 * star (a 0)).re = (potH μ z 0 0).re * ‖a 0‖ ^ 2 := by
      rw [potH_00]
      simp only [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h11 : (potH μ z 1 1 * a 1 * star (a 1)).re = (potH μ z 1 1).re * ‖a 1‖ ^ 2 := by
      rw [potH_11]
      simp only [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h10 : (potH μ z 1 0 * a 1 * star (a 0)).re = (potH μ z 0 1 * a 0 * star (a 1)).re := by
      rw [potH_10, potH_01]
      have hconj : star (((-μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1) /
          (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 2 : ℝ) : ℂ) * (star (z 1) * z 0) * a 1 * star (a 0)) =
          ((-μ * Real.rpow (1 + ‖z 0‖ ^ 2) (μ - 1) /
          (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 2 : ℝ) : ℂ) * (star (z 0) * z 1) * a 0 * star (a 1) := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        ring
      rw [← Complex.conj_re]
      exact congrArg Complex.re hconj
    simp only [Complex.add_re, h00, h11, h10]
    ring
  change 0 < (∑ i : Fin 2, ∑ j : Fin 2, potH μ z i j * a i * star (a j)).re
  rw [hsum]
  set p00 := (potH μ z 0 0).re
  set p11 := (potH μ z 1 1).re
  set w := potH μ z 0 1 * a 0 * star (a 1)
  have hp11 : 0 < p11 := by
    simp only [p11, potH_11, Complex.ofReal_re]
    have h1 : 0 < Real.rpow (1 + ‖z 0‖ ^ 2) μ := Real.rpow_pos_of_pos (by positivity) μ
    have h2 : 0 < (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 2 := sq_pos_of_pos (potential_denom_pos z)
    positivity
  have hdet : 0 < p00 * p11 - ‖potH μ z 0 1‖ ^ 2 := by
    have hd := congrArg Complex.re (det_potH μ z)
    have h00r : potH μ z 0 0 = (p00 : ℂ) := by simp only [p00, potH_00, Complex.ofReal_re]
    have h11r : potH μ z 1 1 = (p11 : ℂ) := by simp only [p11, potH_11, Complex.ofReal_re]
    have h01_10 : potH μ z 0 1 * potH μ z 1 0 = ((‖potH μ z 0 1‖ ^ 2 : ℝ) : ℂ) := by
      have hc : potH μ z 1 0 = star (potH μ z 0 1) := by
        rw [potH_10, potH_01]
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        ring
      rw [hc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h00r, h11r, h01_10] at hd
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hd
    rw [hd]
    have h1 : 0 < Real.rpow (1 + ‖z 0‖ ^ 2) (2 * μ - 2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 3 := pow_pos (potential_denom_pos z) 3
    positivity
  have hre : -‖potH μ z 0 1‖ * ‖a 0‖ * ‖a 1‖ ≤ w.re := by
    have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h2 : ‖w‖ = ‖potH μ z 0 1‖ * ‖a 0‖ * ‖a 1‖ := by
      simp [w]
    linarith [neg_abs_le w.re]
  have hquad : p00 * ‖a 0‖ ^ 2 + p11 * ‖a 1‖ ^ 2 + 2 * w.re ≥
      (p00 - ‖potH μ z 0 1‖ ^ 2 / p11) * ‖a 0‖ ^ 2 +
      p11 * (‖a 1‖ - (‖potH μ z 0 1‖ / p11) * ‖a 0‖) ^ 2 := by
    have : p00 * ‖a 0‖ ^ 2 + p11 * ‖a 1‖ ^ 2 - 2 * (‖potH μ z 0 1‖ * ‖a 0‖ * ‖a 1‖) =
        (p00 - ‖potH μ z 0 1‖ ^ 2 / p11) * ‖a 0‖ ^ 2 +
        p11 * (‖a 1‖ - (‖potH μ z 0 1‖ / p11) * ‖a 0‖) ^ 2 := by
      field_simp [hp11.ne']; ring
    linarith
  have hcoeff : 0 < p00 - ‖potH μ z 0 1‖ ^ 2 / p11 := by
    rw [sub_pos, div_lt_iff₀ hp11]; linarith
  by_cases ha0 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := by
      intro h1; apply ha; ext i; fin_cases i <;> assumption
    have h1 : 0 < ‖a 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha1)
    have h2 : ‖a 0‖ = 0 := by simp [ha0]
    have hw0 : w = 0 := by simp [w, ha0]
    rw [h2, hw0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, Complex.zero_re, add_zero]
    positivity
  · have h0 : 0 < ‖a 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
    have hsq : 0 ≤ p11 * (‖a 1‖ - (‖potH μ z 0 1‖ / p11) * ‖a 0‖) ^ 2 := by positivity
    nlinarith

/-! Part 4: Direction `→` (`AdmitsCompleteExtension μ → μ = 1`) -/

def hermMat (m : Coordinates → Coordinates → Coordinates → ℝ) (z : Coordinates) (i j : Fin 2) : ℂ :=
  let ei := if i = 0 then e0 else e1
  let ej := if j = 0 then e0 else e1
  (m z ei ej : ℂ) - Complex.I * (m z (Complex.I • ei) ej : ℂ)

def det2 (M : Fin 2 → Fin 2 → ℂ) : ℂ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

def ricciMat (m : Coordinates → Coordinates → Coordinates → ℝ) (z : Coordinates) (i j : Fin 2) : ℂ :=
  - holomorphicDerivative i (antiholomorphicDerivative j
      (fun w => (Real.log (det2 (hermMat m w)).re : ℂ))) z

def scalarCurv2 (H R : Fin 2 → Fin 2 → ℂ) : ℝ :=
  ((H 1 1 * R 0 0 - H 0 1 * R 1 0 - H 1 0 * R 0 1 + H 0 0 * R 1 1) / det2 H).re

lemma hermMat_potentialMetric (μ : ℝ) (z : Coordinates) (i j : Fin 2) :
    hermMat (potentialMetric μ) z i j = potH μ z i j := by
  unfold hermMat potentialMetric potH
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [e0, e1])

lemma scalarCurv2_mul_conj_inv (H R J : Fin 2 → Fin 2 → ℂ)
    (hH : det2 H ≠ 0) (hJ : det2 J ≠ 0) :
    let H' : Fin 2 → Fin 2 → ℂ := fun i j =>
      ∑ k : Fin 2, ∑ l : Fin 2, J k i * H k l * star (J l j)
    let R' : Fin 2 → Fin 2 → ℂ := fun i j =>
      ∑ k : Fin 2, ∑ l : Fin 2, J k i * R k l * star (J l j)
    scalarCurv2 H' R' = scalarCurv2 H R := by
  intro H' R'
  unfold scalarCurv2
  congr 1
  have hJstar : det2 (fun i j => star (J i j)) ≠ 0 := by
    have : det2 (fun i j => star (J i j)) = star (det2 J) := by simp [det2]
    rw [this, ne_eq, star_eq_zero]
    exact hJ
  have hdetH' : det2 H' = det2 J * det2 (fun i j => star (J i j)) * det2 H := by
    simp only [det2, H', Fin.sum_univ_two]
    ring
  have hdetH'_ne : det2 H' ≠ 0 := by
    rw [hdetH']; exact mul_ne_zero (mul_ne_zero hJ hJstar) hH
  rw [div_eq_div_iff hdetH'_ne hH, hdetH']
  simp only [det2, H', R', Fin.sum_univ_two]
  ring

lemma det2_mul_conj (H J : Fin 2 → Fin 2 → ℂ) :
    det2 (fun i j => ∑ k : Fin 2, ∑ l : Fin 2, J k i * H k l * star (J l j)) =
      (‖det2 J‖ ^ 2 : ℂ) * det2 H := by
  have hJstar : det2 J * star (det2 J) = (‖det2 J‖ ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']
  rw [← hJstar]
  simp only [det2, Fin.sum_univ_two, star_sub, star_mul]
  ring

lemma holomorphicDerivative_comp_C {i : Fin 2} {φ : Coordinates → Coordinates}
    {f : Coordinates → ℂ} {z : Coordinates}
    (hφ : DifferentiableAt ℂ φ z) (hf : DifferentiableAt ℝ f (φ z)) :
    holomorphicDerivative i (f ∘ φ) z =
      ∑ k : Fin 2, (fderiv ℂ φ z (EuclideanSpace.single i 1) k) *
        holomorphicDerivative k f (φ z) := by
  have hcomp : HasFDerivAt (f ∘ φ) ((fderiv ℝ f (φ z)).comp ((fderiv ℂ φ z).restrictScalars ℝ)) z :=
    hf.hasFDerivAt.comp z (hφ.hasFDerivAt.restrictScalars ℝ)
  set D := fderiv ℝ f (φ z)
  set J := fderiv ℂ φ z
  set v := J (EuclideanSpace.single i 1)
  have hI : J (EuclideanSpace.single i Complex.I) = Complex.I • v := by
    have : EuclideanSpace.single i Complex.I = Complex.I • EuclideanSpace.single i (1 : ℂ) := by
      ext k; fin_cases k <;> fin_cases i <;> simp
    rw [this, map_smul]
  have hv : v = (v 0).re • e0 + (v 0).im • (Complex.I • e0) +
      (v 1).re • e1 + (v 1).im • (Complex.I • e1) := coord_decomp v
  have hIv : Complex.I • v = (-(v 0).im) • e0 + (v 0).re • (Complex.I • e0) +
      (-(v 1).im) • e1 + (v 1).re • (Complex.I • e1) := by
    ext k; fin_cases k <;> simp [e0, e1, Complex.ext_iff]
  simp only [holomorphicDerivative, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Fin.sum_univ_two]
  change (D v - Complex.I * D (J (EuclideanSpace.single i Complex.I))) / 2 =
    v 0 * ((D e0 - Complex.I * D (EuclideanSpace.single 0 Complex.I)) / 2) +
    v 1 * ((D e1 - Complex.I * D (EuclideanSpace.single 1 Complex.I)) / 2)
  have hIe0 : EuclideanSpace.single (0 : Fin 2) Complex.I = Complex.I • e0 := by
    ext k; fin_cases k <;> simp [e0]
  have hIe1 : EuclideanSpace.single (1 : Fin 2) Complex.I = Complex.I • e1 := by
    ext k; fin_cases k <;> simp [e1]
  rw [hI, hIe0, hIe1]
  rw [congrArg D hv, congrArg D hIv]
  simp only [map_add, map_smul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

lemma antiholomorphicDerivative_comp_C {j : Fin 2} {φ : Coordinates → Coordinates}
    {f : Coordinates → ℂ} {z : Coordinates}
    (hφ : DifferentiableAt ℂ φ z) (hf : DifferentiableAt ℝ f (φ z)) :
    antiholomorphicDerivative j (f ∘ φ) z =
      ∑ l : Fin 2, star (fderiv ℂ φ z (EuclideanSpace.single j 1) l) *
        antiholomorphicDerivative l f (φ z) := by
  have hcomp : HasFDerivAt (f ∘ φ) ((fderiv ℝ f (φ z)).comp ((fderiv ℂ φ z).restrictScalars ℝ)) z :=
    hf.hasFDerivAt.comp z (hφ.hasFDerivAt.restrictScalars ℝ)
  set D := fderiv ℝ f (φ z)
  set J := fderiv ℂ φ z
  set v := J (EuclideanSpace.single j 1)
  have hI : J (EuclideanSpace.single j Complex.I) = Complex.I • v := by
    have : EuclideanSpace.single j Complex.I = Complex.I • EuclideanSpace.single j (1 : ℂ) := by
      ext k; fin_cases k <;> fin_cases j <;> simp
    rw [this, map_smul]
  have hv : v = (v 0).re • e0 + (v 0).im • (Complex.I • e0) +
      (v 1).re • e1 + (v 1).im • (Complex.I • e1) := coord_decomp v
  have hIv : Complex.I • v = (-(v 0).im) • e0 + (v 0).re • (Complex.I • e0) +
      (-(v 1).im) • e1 + (v 1).re • (Complex.I • e1) := by
    ext k; fin_cases k <;> simp [e0, e1, Complex.ext_iff]
  simp only [antiholomorphicDerivative, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Fin.sum_univ_two]
  change (D v + Complex.I * D (J (EuclideanSpace.single j Complex.I))) / 2 =
    star (v 0) * ((D e0 + Complex.I * D (EuclideanSpace.single 0 Complex.I)) / 2) +
    star (v 1) * ((D e1 + Complex.I * D (EuclideanSpace.single 1 Complex.I)) / 2)
  have hIe0 : EuclideanSpace.single (0 : Fin 2) Complex.I = Complex.I • e0 := by
    ext k; fin_cases k <;> simp [e0]
  have hIe1 : EuclideanSpace.single (1 : Fin 2) Complex.I = Complex.I • e1 := by
    ext k; fin_cases k <;> simp [e1]
  rw [hI, hIe0, hIe1]
  rw [congrArg D hv, congrArg D hIv]
  simp only [map_add, map_smul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

lemma hol_antihol_comp_C {i j : Fin 2} {φ : Coordinates → Coordinates}
    {f : Coordinates → ℂ} {z : Coordinates}
    (hφ : ContDiffAt ℂ 2 φ z) (hf : ContDiffAt ℝ 2 f (φ z)) :
    holomorphicDerivative i (antiholomorphicDerivative j (f ∘ φ)) z =
      ∑ k : Fin 2, ∑ l : Fin 2,
        (fderiv ℂ φ z (EuclideanSpace.single i 1) k) *
        holomorphicDerivative k (antiholomorphicDerivative l f) (φ z) *
        star (fderiv ℂ φ z (EuclideanSpace.single j 1) l) := by
  have hφ_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w :=
    (hφ.eventually (by decide)).mono fun w hw => hw.differentiableAt (by decide)
  have hf_ev : ∀ᶠ u in 𝓝 (φ z), DifferentiableAt ℝ f u :=
    (hf.eventually (by decide)).mono fun u hu => hu.differentiableAt (by decide)
  have h_ev : antiholomorphicDerivative j (f ∘ φ) =ᶠ[𝓝 z]
      fun w => ∑ l : Fin 2, star (fderiv ℂ φ w (EuclideanSpace.single j 1) l) *
        antiholomorphicDerivative l f (φ w) := by
    filter_upwards [hφ_ev, hφ.continuousAt.eventually hf_ev] with w hwφ hwf
    exact antiholomorphicDerivative_comp_C hwφ hwf
  rw [holomorphicDerivative_congr h_ev]
  have hJdiff : ∀ l : Fin 2, DifferentiableAt ℂ
      (fun w => fderiv ℂ φ w (EuclideanSpace.single j 1) l) z := by
    intro l
    have h1 : ContDiffAt ℂ 1 (fderiv ℂ φ) z := hφ.fderiv_right (by norm_num)
    have h2 : DifferentiableAt ℂ (fderiv ℂ φ) z := h1.differentiableAt (by norm_num)
    exact (EuclideanSpace.proj l).differentiableAt.comp z
      ((ContinuousLinearMap.apply ℂ Coordinates (EuclideanSpace.single j 1)).differentiableAt.comp z h2)
  have hAdiff : ∀ l : Fin 2, DifferentiableAt ℝ (antiholomorphicDerivative l f) (φ z) := by
    intro l
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (φ z) := hf.fderiv_right (by norm_num)
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) (φ z) := h1.differentiableAt (by simp)
    have ha := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single l 1)).differentiableAt.comp (φ z) h2
    have hb := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single l Complex.I)).differentiableAt.comp (φ z) h2
    have hdiv : antiholomorphicDerivative l f =
        fun y => (fderiv ℝ f y (EuclideanSpace.single l 1) +
          Complex.I * fderiv ℝ f y (EuclideanSpace.single l Complex.I)) * (2 : ℂ)⁻¹ := by
      ext y; simp [antiholomorphicDerivative, div_eq_mul_inv]
    rw [hdiv]
    exact (ha.add (hb.const_mul Complex.I)).mul_const ((2 : ℂ)⁻¹)
  have hφR : DifferentiableAt ℝ φ z := (hφ.differentiableAt (by norm_num)).restrictScalars ℝ
  simp only [Fin.sum_univ_two]
  have hterm : ∀ l : Fin 2,
      DifferentiableAt ℝ (fun w => star (fderiv ℂ φ w (EuclideanSpace.single j 1) l) *
        antiholomorphicDerivative l f (φ w)) z := by
    intro l
    exact (Complex.conjCLE.differentiableAt.comp z ((hJdiff l).restrictScalars ℝ)).mul
      ((hAdiff l).comp z hφR)
  rw [holomorphicDerivative_add (hterm 0) (hterm 1)]
  have hcalc : ∀ l : Fin 2,
      holomorphicDerivative i (fun w => star (fderiv ℂ φ w (EuclideanSpace.single j 1) l) *
        antiholomorphicDerivative l f (φ w)) z =
      star (fderiv ℂ φ z (EuclideanSpace.single j 1) l) *
        ∑ k : Fin 2, (fderiv ℂ φ z (EuclideanSpace.single i 1) k) *
          holomorphicDerivative k (antiholomorphicDerivative l f) (φ z) := by
    intro l
    have hf1 : DifferentiableAt ℝ (fun w => star (fderiv ℂ φ w (EuclideanSpace.single j 1) l)) z :=
      Complex.conjCLE.differentiableAt.comp z ((hJdiff l).restrictScalars ℝ)
    have hf2 : DifferentiableAt ℝ (fun w => antiholomorphicDerivative l f (φ w)) z :=
      (hAdiff l).comp z hφR
    rw [holomorphicDerivative_mul hf1 hf2]
    rw [holomorphicDerivative_star_of_differentiableAt_C (hJdiff l), zero_mul, zero_add]
    congr 1
    exact holomorphicDerivative_comp_C (hφ.differentiableAt (by norm_num)) (hAdiff l)
  rw [hcalc 0, hcalc 1]
  simp only [Fin.sum_univ_two]
  ring

lemma hol_antihol_log_norm_sq_eq_zero {i j : Fin 2} {h : Coordinates → ℂ} {z : Coordinates}
    (hh : ContDiffAt ℂ 2 h z) (hne : h z ≠ 0) :
    holomorphicDerivative i (antiholomorphicDerivative j (fun w => (Real.log (‖h w‖ ^ 2) : ℂ))) z = 0 := by
  have h_ev : ∀ᶠ w in 𝓝 z, h w ≠ 0 ∧ DifferentiableAt ℂ h w := by
    filter_upwards [hh.continuousAt.eventually_ne hne,
      (hh.eventually (by decide)).mono fun w hw => hw.differentiableAt (by decide)] with w h1 h2
    exact ⟨h1, h2⟩
  have h_antihol : antiholomorphicDerivative j (fun w => (Real.log (‖h w‖ ^ 2) : ℂ)) =ᶠ[𝓝 z]
      fun w => star (fderiv ℂ h w (EuclideanSpace.single j 1) / h w) := by
    filter_upwards [h_ev] with w ⟨hwne, hwd⟩
    have hnorm : HasFDerivAt (fun x => ‖h x‖ ^ 2)
        ((2 • innerSL ℝ (h w)).comp ((fderiv ℂ h w).restrictScalars ℝ)) w :=
      (hasStrictFDerivAt_norm_sq (h w)).hasFDerivAt.comp w (hwd.hasFDerivAt.restrictScalars ℝ)
    have hpos : 0 < ‖h w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwne)
    have hlog : HasFDerivAt (fun x => (Real.log (‖h x‖ ^ 2) : ℂ))
        (Complex.ofRealCLM.comp
          ((‖h w‖ ^ 2)⁻¹ • ((2 • innerSL ℝ (h w)).comp ((fderiv ℂ h w).restrictScalars ℝ)))) w := by
      have h1 := (Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp w hnorm
      have h2 : (ContinuousLinearMap.toSpanSingleton ℝ (‖h w‖ ^ 2)⁻¹).comp
          ((2 • innerSL ℝ (h w)).comp ((fderiv ℂ h w).restrictScalars ℝ)) =
          (‖h w‖ ^ 2)⁻¹ • ((2 • innerSL ℝ (h w)).comp ((fderiv ℂ h w).restrictScalars ℝ)) := by
        ext v; simp; ring
      rw [h2] at h1
      exact Complex.ofRealCLM.hasFDerivAt.comp w h1
    simp only [antiholomorphicDerivative, hlog.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.coe_restrictScalars',
      innerSL_apply_apply, Complex.inner, Complex.ofRealCLM_apply, smul_eq_mul]
    have hI : EuclideanSpace.single j Complex.I = Complex.I • EuclideanSpace.single j (1 : ℂ) := by
      ext k; fin_cases k <;> fin_cases j <;> simp
    rw [hI, map_smul]
    set a := fderiv ℂ h w (EuclideanSpace.single j 1)
    set b := h w
    have hnormsq : ‖b‖ ^ 2 = b.re * b.re + b.im * b.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hbne : b.re * b.re + b.im * b.im ≠ 0 := by rw [← hnormsq]; exact hpos.ne'
    apply Complex.ext
    · simp [Complex.div_re, Complex.normSq_apply, hnormsq]
      field_simp [hbne]
    · simp [Complex.div_im, Complex.normSq_apply, hnormsq]
      field_simp [hbne]
      ring
  rw [holomorphicDerivative_congr h_antihol]
  have h1 : ContDiffAt ℂ 1 (fderiv ℂ h) z := hh.fderiv_right (by norm_num)
  have hd1 : DifferentiableAt ℂ (fderiv ℂ h) z := h1.differentiableAt (by simp)
  let evCLM : (Coordinates →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (EuclideanSpace.single j 1)
  have h2 : DifferentiableAt ℂ (fun w => fderiv ℂ h w (EuclideanSpace.single j 1)) z :=
    evCLM.differentiableAt.comp z hd1
  have h3 : DifferentiableAt ℂ (fun w => fderiv ℂ h w (EuclideanSpace.single j 1) / h w) z := by
    have hh_inv : DifferentiableAt ℂ (fun w => (h w)⁻¹) z :=
      (hh.differentiableAt (by norm_num)).inv hne
    have hdiv : (fun w => fderiv ℂ h w (EuclideanSpace.single j 1) / h w) =
        fun w => fderiv ℂ h w (EuclideanSpace.single j 1) * (h w)⁻¹ := by
      ext w; exact div_eq_mul_inv _ _
    rw [hdiv]; exact h2.mul hh_inv
  exact holomorphicDerivative_star_of_differentiableAt_C h3

lemma hol_antihol_log_one_add_u (i j : Fin 2) (z : Coordinates) :
    holomorphicDerivative i (antiholomorphicDerivative j (fun x => (Real.log (1 + ‖x 0‖ ^ 2) : ℂ))) z =
      if i = 0 ∧ j = 0 then (((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹ : ℝ) else 0 := by
  have hanti : ∀ x : Coordinates,
      antiholomorphicDerivative j (fun y => (Real.log (1 + ‖y 0‖ ^ 2) : ℂ)) x =
        if j = 0 then (((1 + ‖x 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * x 0 else 0 := by
    intro x
    have hpos : 0 < 1 + ‖x 0‖ ^ 2 := by positivity
    have hu : HasFDerivAt (fun y : Coordinates => 1 + ‖y 0‖ ^ 2)
        (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) x :=
      (hasFDerivAt_norm_sq_coord 0 x).const_add 1
    have hlog : HasFDerivAt (fun y => (Real.log (1 + ‖y 0‖ ^ 2) : ℂ))
        (Complex.ofRealCLM.comp
          ((1 + ‖x 0‖ ^ 2)⁻¹ •
            (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)))) x := by
      have h1 := (Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp x hu
      have h2 : (ContinuousLinearMap.toSpanSingleton ℝ (1 + ‖x 0‖ ^ 2)⁻¹).comp
          (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) =
          (1 + ‖x 0‖ ^ 2)⁻¹ •
            (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) := by
        ext v; simp; ring
      rw [h2] at h1
      exact Complex.ofRealCLM.hasFDerivAt.comp x h1
    simp only [antiholomorphicDerivative, hlog.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.coe_restrictScalars',
      (EuclideanSpace.coe_proj ℂ), PiLp.single_apply, innerSL_apply_apply,
      Complex.inner, Complex.ofRealCLM_apply]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [↓reduceIte]
      apply Complex.ext <;> simp <;> ring
    · simp
  have hfun : antiholomorphicDerivative j (fun y => (Real.log (1 + ‖y 0‖ ^ 2) : ℂ)) =
      fun x => if j = 0 then (((1 + ‖x 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * x 0 else 0 := by
    ext x; exact hanti x
  rw [hfun]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [↓reduceIte, and_true]
    let u1 : Coordinates → ℝ := fun x => 1 + ‖x 0‖ ^ 2
    have hpos : 0 < u1 z := by positivity
    have hdu : DifferentiableAt ℝ u1 z :=
      ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
    have hinv : DifferentiableAt ℝ (fun x : Coordinates => (u1 x)⁻¹) z :=
      hdu.inv hpos.ne'
    rw [holomorphicDerivative_ofReal_mul hinv (hasFDerivAt_coord 0 z).differentiableAt]
    rw [holomorphicDerivative_coord i 0 z]
    have hg : HasDerivAt (fun t : ℝ => t⁻¹) (-((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹) (u1 z) :=
      hasDerivAt_inv hpos.ne'
    rw [holomorphicDerivative_comp_real hg hdu]
    have h1 : holomorphicDerivative i (fun x : Coordinates => ((u1 x : ℝ) : ℂ)) z =
        if i = 0 then star (z 0) else 0 :=
      holomorphicDerivative_ofReal_one_add_norm_sq_zero i z
    rw [h1]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [↓reduceIte, mul_one]
      have hzz : star (z 0) * z 0 = (‖z 0‖ ^ 2 : ℂ) := by
        simp [Complex.mul_conj', mul_comm]
      have hne : ((1 + ‖z 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      calc (((-((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) * star (z 0)) * z 0 +
            (((1 + ‖z 0‖ ^ 2)⁻¹ : ℝ) : ℂ)
          = (((-((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) * (star (z 0) * z 0)) +
            (((1 + ‖z 0‖ ^ 2)⁻¹ : ℝ) : ℂ) := by ring
        _ = (((((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)) := by
          rw [hzz]; push_cast; field_simp [hne]; ring
    · simp
  · simp [holomorphicDerivative_const]

lemma ricciMat_potentialMetric {μ : ℝ} (hμ : 0 < μ) (z : Coordinates) (i j : Fin 2) :
    ricciMat (potentialMetric μ) z i j =
      3 * potH μ z i j -
        ((2 * μ - 2 : ℝ) : ℂ) *
          (if i = 0 ∧ j = 0 then ((((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) else 0) := by
  unfold ricciMat
  have hlog_eq : (fun w => (Real.log (det2 (hermMat (potentialMetric μ) w)).re : ℂ)) =
      fun w => ((Real.log μ : ℝ) : ℂ) +
        ((2 * μ - 2 : ℝ) : ℂ) * (Real.log (1 + ‖w 0‖ ^ 2) : ℂ) -
        (3 : ℂ) * (potential μ w : ℂ) := by
    ext w
    have hdet : (det2 (hermMat (potentialMetric μ) w)).re =
        μ * Real.rpow (1 + ‖w 0‖ ^ 2) (2 * μ - 2) /
          (Real.rpow (1 + ‖w 0‖ ^ 2) μ + ‖w 1‖ ^ 2) ^ 3 := by
      have : det2 (hermMat (potentialMetric μ) w) =
          potH μ w 0 0 * potH μ w 1 1 - potH μ w 0 1 * potH μ w 1 0 := by
        simp [det2, hermMat_potentialMetric]
      rw [this, det_potH, Complex.ofReal_re]
    rw [hdet]
    have h1u : 0 < 1 + ‖w 0‖ ^ 2 := by positivity
    have hF : 0 < Real.rpow (1 + ‖w 0‖ ^ 2) μ + ‖w 1‖ ^ 2 := potential_denom_pos w
    have hrpow : 0 < Real.rpow (1 + ‖w 0‖ ^ 2) (2 * μ - 2) := Real.rpow_pos_of_pos h1u _
    rw [Real.log_div (mul_pos hμ hrpow).ne' (pow_pos hF 3).ne',
      Real.log_mul hμ.ne' hrpow.ne',
      show Real.rpow (1 + ‖w 0‖ ^ 2) (2 * μ - 2) = (1 + ‖w 0‖ ^ 2) ^ (2 * μ - 2) from rfl,
      Real.log_rpow h1u, Real.log_pow]
    simp only [potential, Nat.cast_ofNat]
    push_cast; ring
  rw [hlog_eq]
  have hanti : antiholomorphicDerivative j
      (fun w => ((Real.log μ : ℝ) : ℂ) +
        ((2 * μ - 2 : ℝ) : ℂ) * (Real.log (1 + ‖w 0‖ ^ 2) : ℂ) -
        (3 : ℂ) * (potential μ w : ℂ)) =
      fun w => ((2 * μ - 2 : ℝ) : ℂ) *
          antiholomorphicDerivative j (fun x => (Real.log (1 + ‖x 0‖ ^ 2) : ℂ)) w -
        (3 : ℂ) * antiholomorphicDerivative j (fun x => (potential μ x : ℂ)) w := by
    ext w
    have h1u : 0 < 1 + ‖w 0‖ ^ 2 := by positivity
    have hdu_w : DifferentiableAt ℝ (fun x : Coordinates => 1 + ‖x 0‖ ^ 2) w :=
      ((hasFDerivAt_norm_sq_coord 0 w).const_add 1).differentiableAt
    have hlog_w : DifferentiableAt ℝ (fun x : Coordinates => Real.log (1 + ‖x 0‖ ^ 2)) w :=
      hdu_w.log h1u.ne'
    have hd1 : DifferentiableAt ℝ (fun x : Coordinates => (Real.log (1 + ‖x 0‖ ^ 2) : ℂ)) w :=
      Complex.ofRealCLM.differentiableAt.comp w hlog_w
    have hd2 : DifferentiableAt ℝ (fun x : Coordinates => (potential μ x : ℂ)) w :=
      Complex.ofRealCLM.differentiableAt.comp w (hasFDerivAt_potential μ w).differentiableAt
    have hd1_mul : DifferentiableAt ℝ
        (fun x : Coordinates => ((2 * μ - 2 : ℝ) : ℂ) * (Real.log (1 + ‖x 0‖ ^ 2) : ℂ)) w :=
      hd1.const_mul ((2 * μ - 2 : ℝ) : ℂ)
    have hd1_add : DifferentiableAt ℝ
        (fun x : Coordinates => ((Real.log μ : ℝ) : ℂ) +
          ((2 * μ - 2 : ℝ) : ℂ) * (Real.log (1 + ‖x 0‖ ^ 2) : ℂ)) w :=
      (differentiableAt_const ((Real.log μ : ℝ) : ℂ)).add hd1_mul
    have hd2_mul : DifferentiableAt ℝ
        (fun x : Coordinates => (3 : ℂ) * (potential μ x : ℂ)) w :=
      hd2.const_mul (3 : ℂ)
    rw [antiholomorphicDerivative_sub hd1_add hd2_mul]
    rw [antiholomorphicDerivative_add (differentiableAt_const ((Real.log μ : ℝ) : ℂ)) hd1_mul]
    rw [antiholomorphicDerivative_const, zero_add,
      antiholomorphicDerivative_const_mul _ hd1,
      antiholomorphicDerivative_const_mul _ hd2]
  rw [hanti]
  have hd_a1 : DifferentiableAt ℝ
      (antiholomorphicDerivative j (fun x => (Real.log (1 + ‖x 0‖ ^ 2) : ℂ))) z := by
    have hfun : antiholomorphicDerivative j (fun y => (Real.log (1 + ‖y 0‖ ^ 2) : ℂ)) =
        fun x => if j = 0 then (((1 + ‖x 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * x 0 else 0 := by
      ext x
      have hpos : 0 < 1 + ‖x 0‖ ^ 2 := by positivity
      have hu : HasFDerivAt (fun y : Coordinates => 1 + ‖y 0‖ ^ 2)
          (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) x :=
        (hasFDerivAt_norm_sq_coord 0 x).const_add 1
      have hlog : HasFDerivAt (fun y => (Real.log (1 + ‖y 0‖ ^ 2) : ℂ))
          (Complex.ofRealCLM.comp
            ((1 + ‖x 0‖ ^ 2)⁻¹ •
              (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)))) x := by
        have h1 := (Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp x hu
        have h2 : (ContinuousLinearMap.toSpanSingleton ℝ (1 + ‖x 0‖ ^ 2)⁻¹).comp
            (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) =
            (1 + ‖x 0‖ ^ 2)⁻¹ •
              (2 • (innerSL ℝ (x 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)) := by
          ext v; simp; ring
        rw [h2] at h1
        exact Complex.ofRealCLM.hasFDerivAt.comp x h1
      simp only [antiholomorphicDerivative, hlog.fderiv, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.coe_restrictScalars',
        (EuclideanSpace.coe_proj ℂ), PiLp.single_apply, innerSL_apply_apply,
        Complex.inner, Complex.ofRealCLM_apply]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [↓reduceIte]
        apply Complex.ext <;> simp <;> ring
      · simp
    rw [hfun]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [↓reduceIte]
      let u1 : Coordinates → ℝ := fun x => 1 + ‖x 0‖ ^ 2
      have hpos : 0 < u1 z := by positivity
      have hdu : DifferentiableAt ℝ u1 z :=
        ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
      have hinv_u : DifferentiableAt ℝ (fun x => (u1 x)⁻¹) z := hdu.inv hpos.ne'
      exact (Complex.ofRealCLM.differentiableAt.comp z hinv_u).mul
        (hasFDerivAt_coord 0 z).differentiableAt
    · simp
  have hd_a2 : DifferentiableAt ℝ
      (antiholomorphicDerivative j (fun x => (potential μ x : ℂ))) z := by
    have h1u : 0 < 1 + ‖z 0‖ ^ 2 := by positivity
    let num : Coordinates → ℝ := fun x => μ * Real.rpow (1 + ‖x 0‖ ^ 2) (μ - 1)
    let den : Coordinates → ℝ := fun x => Real.rpow (1 + ‖x 0‖ ^ 2) μ + ‖x 1‖ ^ 2
    have hF : 0 < den z := potential_denom_pos z
    have hdu : DifferentiableAt ℝ (fun x : Coordinates => 1 + ‖x 0‖ ^ 2) z :=
      ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).differentiableAt
    have hdv : DifferentiableAt ℝ (fun x : Coordinates => ‖x 1‖ ^ 2) z :=
      (hasFDerivAt_norm_sq_coord 1 z).differentiableAt
    have hden : DifferentiableAt ℝ den z := by
      have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1u.ne')).differentiableAt
      exact (hr.comp z hdu).add hdv
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · have hfun : antiholomorphicDerivative 0 (fun x => (potential μ x : ℂ)) =
          fun x => ((num x / den x : ℝ) : ℂ) * x 0 := by
        ext x; exact antihol_potential_0 μ x
      rw [hfun]
      have hnum : DifferentiableAt ℝ num z := by
        have hr := (Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl h1u.ne')).differentiableAt
        exact (hr.comp z hdu).const_mul μ
      have hinv : DifferentiableAt ℝ (fun x : Coordinates => (den x)⁻¹) z :=
        hden.inv hF.ne'
      have hquot : DifferentiableAt ℝ (fun x : Coordinates => num x / den x) z := by
        have h1 : (fun x : Coordinates => num x / den x) = fun x => num x * (den x)⁻¹ := by
          ext x; exact div_eq_mul_inv _ _
        rw [h1]; exact hnum.mul hinv
      exact (Complex.ofRealCLM.differentiableAt.comp z hquot).mul
        (hasFDerivAt_coord 0 z).differentiableAt
    · have hfun : antiholomorphicDerivative 1 (fun x => (potential μ x : ℂ)) =
          fun x => (((den x)⁻¹ : ℝ) : ℂ) * x 1 := by
        ext x; exact antihol_potential_1 μ x
      rw [hfun]
      have hinv : DifferentiableAt ℝ (fun x : Coordinates => (den x)⁻¹) z :=
        hden.inv hF.ne'
      exact (Complex.ofRealCLM.differentiableAt.comp z hinv).mul
        (hasFDerivAt_coord 1 z).differentiableAt
  rw [holomorphicDerivative_sub (hd_a1.const_mul _) (hd_a2.const_mul _)]
  rw [holomorphicDerivative_const_mul _ hd_a1, holomorphicDerivative_const_mul _ hd_a2]
  rw [hol_antihol_log_one_add_u]
  unfold potH
  by_cases hij : i = 0 ∧ j = 0
  · simp [hij]
  · simp [hij]

lemma scalarCurv2_potentialMetric_at_axis {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    scalarCurv2 (hermMat (potentialMetric μ) (EuclideanSpace.single 1 (t : ℂ)))
      (ricciMat (potentialMetric μ) (EuclideanSpace.single 1 (t : ℂ))) =
      6 + 2 * (1 - μ) / μ * (1 + t ^ 2) := by
  let z : Coordinates := EuclideanSpace.single 1 (t : ℂ)
  change scalarCurv2 (hermMat (potentialMetric μ) z) (ricciMat (potentialMetric μ) z) = _
  unfold scalarCurv2 det2
  simp only [hermMat_potentialMetric, ricciMat_potentialMetric hμ]
  have hz0 : z 0 = 0 := by simp [z]
  have hz1 : ‖z 1‖ ^ 2 = t ^ 2 := by simp [z]
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have h00 : potH μ z 0 0 = ((μ / (1 + t ^ 2) : ℝ) : ℂ) := by
    rw [potH_00, hz0, hz1]
    simp only [rpow_eq_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.one_rpow, mul_zero, mul_one, one_mul]
    congr 1; field_simp [ht]; ring
  have h11 : potH μ z 1 1 = ((((1 + t ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [potH_11, hz0, hz1]
    simp [div_eq_mul_inv]
  have h01 : potH μ z 0 1 = 0 := by rw [potH_01, hz0]; simp
  have h10 : potH μ z 1 0 = 0 := by rw [potH_10, hz0]; simp
  rw [h00, h11, h01, h10, hz0]
  have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  simp only [one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    one_pow, inv_one, Complex.ofReal_one, mul_one, mul_zero, sub_zero]
  rw [h3]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
    Complex.ofReal_re]
  have hμne : μ ≠ 0 := hμ.ne'
  field_simp [hμne, ht]
  ring
lemma hermMat_pullback {m1 m2 : Coordinates → Coordinates → Coordinates → ℝ}
    {z w : Coordinates} (J : Coordinates →L[ℂ] Coordinates)
    (hm2_lin : ∀ a b, m2 w (Complex.I • a) (Complex.I • b) = m2 w a b)
    (hm2_bilin1 : ∀ c : ℝ, ∀ a1 a2 b, m2 w (c • a1 + a2) b = c * m2 w a1 b + m2 w a2 b)
    (hm2_bilin2 : ∀ c : ℝ, ∀ a b1 b2, m2 w a (c • b1 + b2) = c * m2 w a b1 + m2 w a b2)
    (hpull : ∀ a b, m1 z a b = m2 w (J a) (J b)) (i j : Fin 2) :
    hermMat m1 z i j =
      ∑ k : Fin 2, ∑ l : Fin 2,
        (J (if i = 0 then e0 else e1) k) * hermMat m2 w k l *
          star (J (if j = 0 then e0 else e1) l) := by
  have hm2_add1 : ∀ a1 a2 b, m2 w (a1 + a2) b = m2 w a1 b + m2 w a2 b := fun a1 a2 b => by
    simpa using hm2_bilin1 1 a1 a2 b
  have hm2_smul1 : ∀ c : ℝ, ∀ a b, m2 w (c • a) b = c * m2 w a b := fun c a b => by
    have h0 : m2 w 0 b = 0 := by
      have h := hm2_bilin1 1 0 0 b
      simp only [one_smul, add_zero, one_mul] at h
      linarith
    simpa [h0] using hm2_bilin1 c a 0 b
  have hm2_add2 : ∀ a b1 b2, m2 w a (b1 + b2) = m2 w a b1 + m2 w a b2 := fun a b1 b2 => by
    simpa using hm2_bilin2 1 a b1 b2
  have hm2_smul2 : ∀ c : ℝ, ∀ a b, m2 w a (c • b) = c * m2 w a b := fun c a b => by
    have h0 : m2 w a 0 = 0 := by
      have h := hm2_bilin2 1 a 0 0
      simp only [one_smul, add_zero, one_mul] at h
      linarith
    simpa [h0] using hm2_bilin2 c a b 0
  have hm2_I2 : ∀ a b, m2 w a (Complex.I • b) = - m2 w (Complex.I • a) b := fun a b => by
    have h := hm2_lin (Complex.I • a) b
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h
    have hneg : m2 w (-a) (Complex.I • b) = - m2 w a (Complex.I • b) := by
      simpa using hm2_smul1 (-1) a (Complex.I • b)
    rw [hneg] at h
    linarith
  unfold hermMat
  simp only [hpull, map_smul, Fin.sum_univ_two]
  set u := J (if i = 0 then e0 else e1)
  set v := J (if j = 0 then e0 else e1)
  have hu := coord_decomp u
  have hv := coord_decomp v
  have hIu_d : Complex.I • u = (-(u 0).im) • e0 + (u 0).re • (Complex.I • e0) +
      (-(u 1).im) • e1 + (u 1).re • (Complex.I • e1) := by
    ext k; fin_cases k <;> simp [e0, e1, Complex.ext_iff]
  have h1 : m2 w u v =
      m2 w ((u 0).re • e0 + (u 0).im • (Complex.I • e0) +
            (u 1).re • e1 + (u 1).im • (Complex.I • e1))
           ((v 0).re • e0 + (v 0).im • (Complex.I • e0) +
            (v 1).re • e1 + (v 1).im • (Complex.I • e1)) :=
    congrArg₂ (m2 w) hu hv
  have h2 : m2 w (Complex.I • u) v =
      m2 w ((-(u 0).im) • e0 + (u 0).re • (Complex.I • e0) +
            (-(u 1).im) • e1 + (u 1).re • (Complex.I • e1))
           ((v 0).re • e0 + (v 0).im • (Complex.I • e0) +
            (v 1).re • e1 + (v 1).im • (Complex.I • e1)) :=
    congrArg₂ (m2 w) hIu_d hv
  rw [h1, h2]
  simp only [hm2_add1, hm2_smul1, hm2_add2, hm2_smul2, hm2_lin]
  simp only [hm2_I2]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
  apply Complex.ext <;> simp <;> ring

lemma hermMat_det_pos_of_posDef {m : Coordinates → Coordinates → Coordinates → ℝ} {w : Coordinates}
    (h_symm : ∀ a b, m w a b = m w b a)
    (h_I : ∀ a b, m w (Complex.I • a) (Complex.I • b) = m w a b)
    (h_bilin1 : ∀ c : ℝ, ∀ a1 a2 b, m w (c • a1 + a2) b = c * m w a1 b + m w a2 b)
    (h_pos : ∀ a, a ≠ 0 → 0 < m w a a) :
    0 < (det2 (hermMat m w)).re ∧ (det2 (hermMat m w)).im = 0 := by
  have h_add1 : ∀ a1 a2 b, m w (a1 + a2) b = m w a1 b + m w a2 b := fun a1 a2 b => by
    simpa using h_bilin1 1 a1 a2 b
  have h_smul1 : ∀ c : ℝ, ∀ a b, m w (c • a) b = c * m w a b := fun c a b => by
    have h0 : m w 0 b = 0 := by
      have h := h_bilin1 1 0 0 b
      simp only [one_smul, add_zero, one_mul] at h
      linarith
    simpa [h0] using h_bilin1 c a 0 b
  have h_add2 : ∀ a b1 b2, m w a (b1 + b2) = m w a b1 + m w a b2 := fun a b1 b2 => by
    rw [h_symm, h_add1, h_symm b1, h_symm b2]
  have h_smul2 : ∀ c : ℝ, ∀ a b, m w a (c • b) = c * m w a b := fun c a b => by
    rw [h_symm, h_smul1, h_symm]
  have h_I0 : ∀ a, m w (Complex.I • a) a = 0 := fun a => by
    have h1 := h_I (Complex.I • a) a
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h1
    have h2 : m w (-a) (Complex.I • a) = -m w a (Complex.I • a) := by
      simpa using h_smul1 (-1) a (Complex.I • a)
    rw [h2, h_symm a] at h1
    linarith
  have h_I10 : m w (Complex.I • e1) e0 = -m w (Complex.I • e0) e1 := by
    have h1 := h_I (Complex.I • e0) e1
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h1
    have h2 : m w (-e0) (Complex.I • e1) = -m w e0 (Complex.I • e1) := by
      simpa using h_smul1 (-1) e0 (Complex.I • e1)
    rw [h2, h_symm e0] at h1
    linarith
  have hdet_eq : det2 (hermMat m w) =
      ((m w e0 e0 * m w e1 e1 - (m w e0 e1) ^ 2 - (m w (Complex.I • e0) e1) ^ 2 : ℝ) : ℂ) := by
    unfold det2 hermMat
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, h_I0, h_symm e1 e0, h_I10]
    apply Complex.ext <;> simp [sq] <;> ring
  rw [hdet_eq]
  refine ⟨?_, Complex.ofReal_im _⟩
  simp only [Complex.ofReal_re]
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h1 : e0 0 = (0 : Coordinates) 0 := congrArg (fun x : Coordinates => x 0) h
    simp [e0] at h1
  have he1_ne : e1 ≠ 0 := by
    intro h
    have h1 : e1 1 = (0 : Coordinates) 1 := congrArg (fun x : Coordinates => x 1) h
    simp [e1] at h1
  have hm00 : 0 < m w e0 e0 := h_pos e0 he0_ne
  -- Consider v = m(e0,e0) • e1 - m(e0,e1) • e0 - m(I•e0,e1) • (I•e0) ≠ 0
  set a := m w e0 e0
  set b := m w e0 e1
  set c := m w (Complex.I • e0) e1
  let v : Coordinates := a • e1 + (-b) • e0 + (-c) • (Complex.I • e0)
  have hv_ne : v ≠ 0 := by
    intro hv
    have h1 : v 1 = (0 : Coordinates) 1 := congrArg (fun x : Coordinates => x 1) hv
    simp [v, e0, e1] at h1
    linarith
  have hv_pos : 0 < m w v v := h_pos v hv_ne
  have hv_val : m w v v = a * (a * m w e1 e1 - b ^ 2 - c ^ 2) := by
    simp only [v, h_add1, h_add2, h_smul1, h_smul2, h_I, h_I0, h_symm e1 e0,
      h_symm e0 (Complex.I • e0), h_symm e1 (Complex.I • e0)]
    simp only [a, b, c]
    ring
  rw [hv_val] at hv_pos
  nlinarith

lemma contDiffAt_metricInChart_apply {M : Type u} [TopologicalSpace M] [T3Space M]
    [ChartedSpace Coordinates M] [IsManifold realModel ∞ M]
    (g : SmoothMetric (M := M)) (p : M) (a b : Coordinates) :
    ContDiffAt ℝ ∞ (fun w : Coordinates => metricInChart g p w a b) (chartAt Coordinates p p) := by
  let : RiemannianBundle (TangentSpace realModel (M := M)) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle realModel ∞ Coordinates (TangentSpace realModel (M := M)) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let c := chartAt Coordinates p
  have hw0 : c p ∈ c.target := c.map_source (mem_chart_source _ _)
  have hc_symm : ContMDiffOn realModel realModel ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas _ p))
  have htm : ContMDiffOn realModel.tangent realModel.tangent ∞
      (tangentMapWithin realModel realModel c.symm c.target)
      (π Coordinates (TangentSpace realModel (M := Coordinates)) ⁻¹' c.target) :=
    hc_symm.contMDiffOn_tangentMapWithin (by simp) c.open_target.uniqueMDiffOn
  have hsec : ∀ v : Coordinates,
      ContMDiffAt realModel realModel.tangent ∞
        (fun w : Coordinates =>
          (TotalSpace.mk' Coordinates (c.symm w) (mfderiv realModel realModel c.symm w v) :
            TangentBundle realModel M)) (c p) := by
    intro v
    have hconst : ContMDiffAt realModel realModel.tangent ∞
        (fun w : Coordinates => (TotalSpace.mk' Coordinates w v : TangentBundle realModel Coordinates))
        (c p) := by
      rw [contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, by simpa [tangentBundleCore] using contMDiffAt_const⟩
    have hcomp : ContMDiffAt realModel realModel.tangent ∞
        (fun w : Coordinates =>
          tangentMapWithin realModel realModel c.symm c.target
            (TotalSpace.mk' Coordinates w v)) (c p) := by
      have hopen : IsOpen (π Coordinates (TangentSpace realModel (M := Coordinates)) ⁻¹' c.target) :=
        c.open_target.preimage (FiberBundle.continuous_proj _ _)
      have hmem : (TotalSpace.mk' Coordinates (c p) v : TangentBundle realModel Coordinates) ∈
          π Coordinates (TangentSpace realModel (M := Coordinates)) ⁻¹' c.target := hw0
      exact (htm.contMDiffAt (hopen.mem_nhds hmem)).comp (c p) hconst
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hw0] with w hw
    simp only [tangentMapWithin, TotalSpace.mk']
    congr 1
    exact (congrFun (congrArg DFunLike.coe
      (mfderivWithin_of_mem_nhds (c.open_target.mem_nhds hw))) v).symm
  have hinner : ContMDiffAt realModel 𝓘(ℝ, ℝ) ∞
      (fun w : Coordinates =>
        @inner ℝ _ _ (mfderiv realModel realModel c.symm w a) (mfderiv realModel realModel c.symm w b))
      (c p) :=
    ContMDiffAt.inner_bundle (hsec a) (hsec b)
  exact contMDiffAt_iff_contDiffAt.mp hinner

lemma direction_mp {μ : ℝ} (hμ : 0 < μ) (h : AdmitsCompleteExtension.{u} μ) : μ = 1 := by
  rcases h with ⟨M, _, _, _, _, _, _, g, e, hK, hComp, hEmb, hOpen, _, hPull⟩
  let : RiemannianBundle (TangentSpace realModel (M := M)) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle Coordinates (TangentSpace realModel (M := M)) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric realModel M
  -- Step 1: Ray γ(t) = e(0, t) has finite Riemannian length, so (γ n) converges to p_inf
  let ray : ℝ → Coordinates := fun t => EuclideanSpace.single 1 (t : ℂ)
  let γ : ℝ → M := fun t => e (ray t)
  have hray_contDiff : ContDiff ℝ ∞ ray := by
    have h2 : ContDiff ℝ ∞ (fun t : ℝ => t • e1) := contDiff_id.smul contDiff_const
    have heq : ray = fun t : ℝ => t • e1 := by
      ext t i; fin_cases i <;> simp [ray, e1]
    rwa [← heq] at h2
  have he_contMDiff_C : ContMDiff complexModel complexModel ω e := hEmb.contMDiff
  have he_contMDiff_R : ContMDiff realModel realModel ∞ e := by
    intro z
    rw [contMDiffAt_iff]
    have hC := contMDiffAt_iff.mp (he_contMDiff_C z)
    exact ⟨hC.1, (hC.2.restrict_scalars ℝ).of_le le_top⟩
  have hγ_contMDiff : ContMDiff 𝓘(ℝ, ℝ) realModel ∞ γ :=
    he_contMDiff_R.comp (contMDiff_iff_contDiff.mpr hray_contDiff)
  have hγ_speed : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) realModel γ t 1‖ₑ =
      ENNReal.ofReal ((1 + t ^ 2)⁻¹) := by
    intro t
    have hray_deriv : mfderiv 𝓘(ℝ, ℝ) realModel ray t 1 = e1 := by
      rw [mfderiv_eq_fderiv]
      have hlin : ray = fun s : ℝ => s • e1 := by
        ext s i; fin_cases i <;> simp [ray, e1]
      rw [hlin]
      have hd : HasFDerivAt (fun s : ℝ => s • e1)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e1) t :=
        (hasFDerivAt_id t).smul_const e1
      rw [hd.fderiv]
      change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e1) (1 : ℝ) = e1
      simp
    have hcomp : mfderiv 𝓘(ℝ, ℝ) realModel γ t =
        (mfderiv realModel realModel e (ray t)).comp (mfderiv 𝓘(ℝ, ℝ) realModel ray t) :=
      mfderiv_comp t (he_contMDiff_R.mdifferentiable (by norm_num) (ray t))
        ((contMDiff_iff_contDiff.mpr hray_contDiff).mdifferentiable (by norm_num) t)
    have hnorm : ‖mfderiv 𝓘(ℝ, ℝ) realModel γ t 1‖ = (1 + t ^ 2)⁻¹ := by
      rw [norm_eq_sqrt_real_inner]
      have hinner : @inner ℝ _ _ (mfderiv 𝓘(ℝ, ℝ) realModel γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) realModel γ t 1) =
          g.inner (e (ray t)) (mfderiv realModel realModel e (ray t) e1)
            (mfderiv realModel realModel e (ray t) e1) := by
        rw [hcomp, ContinuousLinearMap.comp_apply, hray_deriv]; rfl
      rw [hinner, hPull (ray t) e1 e1]
      have hpot : potentialMetric μ (ray t) e1 e1 = ((1 + t ^ 2) ^ 2)⁻¹ := by
        unfold potentialMetric
        have : (∑ i : Fin 2, ∑ j : Fin 2, potH μ (ray t) i j * e1 i * star (e1 j)).re =
            (potH μ (ray t) 1 1).re := by
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [e1]
        change (∑ i : Fin 2, ∑ j : Fin 2, potH μ (ray t) i j * e1 i * star (e1 j)).re = _
        rw [this, potH_11, Complex.ofReal_re]
        simp [ray, div_eq_mul_inv]
      rw [hpot, Real.sqrt_inv, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
    rw [← ofReal_norm, hnorm]
  have hdist_le : ∀ a b : ℝ, a ≤ b →
      edist (γ a) (γ b) ≤ ENNReal.ofReal (Real.arctan b - Real.arctan a) := by
    intro a b hab
    have h1 : edist (γ a) (γ b) ≤ pathELength realModel γ a b := by
      change riemannianEDist realModel (γ a) (γ b) ≤ _
      exact riemannianEDist_le_pathELength
        ((hγ_contMDiff.of_le (by norm_num)).contMDiffOn) rfl rfl hab
    refine h1.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    simp_rw [hγ_speed]
    have hcont : ContinuousOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Icc a b) :=
      (continuous_const.add (continuous_pow 2)).continuousOn.inv₀
        fun t _ => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    have hint : IntervalIntegrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume a b :=
      ((continuous_const.add (continuous_pow 2)).continuousOn.inv₀
        fun t _ => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne').intervalIntegrable
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc]
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have hftc : ∫ t in a..b, (1 + t ^ 2)⁻¹ = Real.arctan b - Real.arctan a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => by simpa [one_div] using Real.hasDerivAt_arctan t) hint
      rw [hftc]
    · exact Filter.Eventually.of_forall fun t => by positivity
  have hCauchy : CauchySeq (fun n : ℕ => γ (n : ℝ)) := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => Real.arctan (n : ℝ)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop
    have hC := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hC
    obtain ⟨δ, hδpos, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      rcases ENNReal.lt_iff_exists_real_btwn.mp hε with ⟨δ, _, hlt1, hlt2⟩
      exact ⟨δ, ENNReal.ofReal_pos.mp hlt1, hlt2⟩
    rcases hC δ hδpos with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · refine (hdist_le m n (Nat.cast_le.mpr hmn)).trans_lt ?_
      have hdiff : Real.arctan n - Real.arctan m < δ := by
        have := hN n hn m hm
        rw [Real.dist_eq] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      exact (ENNReal.ofReal_le_ofReal hdiff.le).trans_lt hδlt
    · rw [edist_comm]
      refine (hdist_le n m (Nat.cast_le.mpr hnm)).trans_lt ?_
      have hdiff : Real.arctan m - Real.arctan n < δ := by
        have := hN m hm n hn
        rw [Real.dist_eq] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      exact (ENNReal.ofReal_le_ofReal hdiff.le).trans_lt hδlt
  rcases hComp.complete hCauchy with ⟨p_inf, hp_inf⟩
  -- Step 2: Chart c around p_inf and smoothness of metricInChart g p_inf near w_inf = c p_inf
  let c := chartAt Coordinates p_inf
  let w_inf : Coordinates := c p_inf
  let φ : Coordinates → Coordinates := fun z => c (e z)
  let m_g : Coordinates → Coordinates → Coordinates → ℝ := metricInChart g p_inf
  have hmg_entry_contDiff : ∀ a b : Coordinates, ContDiffAt ℝ ∞ (fun w => m_g w a b) w_inf :=
    fun a b => contDiffAt_metricInChart_apply g p_inf a b
  have hherm_contDiff : ∀ i j : Fin 2, ContDiffAt ℝ ∞ (fun w => hermMat m_g w i j) w_inf := by
    intro i j
    unfold hermMat
    set ei := if i = 0 then e0 else e1
    set ej := if j = 0 then e0 else e1
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w_inf (hmg_entry_contDiff ei ej)).sub
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp w_inf
        (hmg_entry_contDiff (Complex.I • ei) ej)).const_smul Complex.I)
  have hdet_contDiff : ContDiffAt ℝ ∞ (fun w => det2 (hermMat m_g w)) w_inf :=
    ((hherm_contDiff 0 0).mul (hherm_contDiff 1 1)).sub ((hherm_contDiff 0 1).mul (hherm_contDiff 1 0))
  have hdet_pos_at : ∀ w ∈ c.target, 0 < (det2 (hermMat m_g w)).re ∧ (det2 (hermMat m_g w)).im = 0 := by
    intro w hw
    have hmem : c.symm w ∈ c.source := c.map_target hw
    let D : Coordinates →L[ℝ] TangentSpace realModel (c.symm w) :=
      mfderiv realModel realModel c.symm w
    have hD_inj : Function.Injective D := by
      have hinv : (mfderiv realModel realModel c (c.symm w)).comp
          (mfderiv realModel realModel c.symm w) = ContinuousLinearMap.id ℝ Coordinates := by
        have h1 := mfderiv_comp w
          (mdifferentiableAt_atlas (I := realModel) (chart_mem_atlas Coordinates p_inf) hmem)
          (mdifferentiableAt_atlas_symm (I := realModel) (chart_mem_atlas Coordinates p_inf) hw)
        have hev : (c ∘ c.symm) =ᶠ[𝓝 w] id := by
          filter_upwards [c.open_target.mem_nhds hw] with y hy
          exact c.right_inv hy
        rw [← h1, hev.mfderiv_eq, mfderiv_id]; rfl
      intro a b hab
      have ha : (mfderiv realModel realModel c (c.symm w)) (D a) = a :=
        congrFun (congrArg DFunLike.coe hinv) a
      have hb : (mfderiv realModel realModel c (c.symm w)) (D b) = b :=
        congrFun (congrArg DFunLike.coe hinv) b
      rw [← ha, hab, hb]
    exact hermMat_det_pos_of_posDef
      (fun a b => g.symm _ _ _)
      (fun a b => (hK p_inf w hw a b 0).1)
      (fun r a1 a2 b => by
        change g.inner (c.symm w) (D (r • a1 + a2)) (D b) =
          r * g.inner (c.symm w) (D a1) (D b) + g.inner (c.symm w) (D a2) (D b)
        rw [map_add, map_smul, map_add, map_smul, add_apply,
          smul_apply, smul_eq_mul])
      (fun a ha => g.pos _ _ (fun h0 => ha (hD_inj (by rw [map_zero]; exact h0))))
  have hdet_re_contDiff : ContDiffAt ℝ ∞ (fun w => (det2 (hermMat m_g w)).re) w_inf :=
    Complex.reCLM.contDiff.contDiffAt.comp w_inf hdet_contDiff
  have hdet_pos_winf : 0 < (det2 (hermMat m_g w_inf)).re :=
    (hdet_pos_at w_inf (c.map_source (mem_chart_source _ _))).1
  have hlog_contDiff : ContDiffAt ℝ ∞
      (fun w => (Real.log (det2 (hermMat m_g w)).re : ℂ)) w_inf := by
    have h1 : ContDiffAt ℝ ∞ (fun w => Real.log (det2 (hermMat m_g w)).re) w_inf :=
      hdet_re_contDiff.log hdet_pos_winf.ne'
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp w_inf h1
  have hricci_cont : ∀ i j : Fin 2, ContinuousAt (fun w => ricciMat m_g w i j) w_inf := by
    intro i j
    have h1 : ContDiffAt ℝ 2 (fun w => (Real.log (det2 (hermMat m_g w)).re : ℂ)) w_inf :=
      hlog_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fun w => (Real.log (det2 (hermMat m_g w)).re : ℂ))) w_inf :=
      h1.fderiv_right (by norm_cast)
    have h3 : ContDiffAt ℝ 1 (antiholomorphicDerivative j (fun w => (Real.log (det2 (hermMat m_g w)).re : ℂ))) w_inf := by
      have ha := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp w_inf h2
      have hb := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)).contDiff.contDiffAt.comp w_inf h2
      exact (ha.add (hb.const_smul Complex.I)).div_const 2
    have h4 : ContinuousAt (fderiv ℝ (antiholomorphicDerivative j
        (fun w => (Real.log (det2 (hermMat m_g w)).re : ℂ)))) w_inf :=
      (h3.fderiv_right (m := 0) (by norm_cast)).continuousAt
    have ha := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp h4
    have hb := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i Complex.I)).continuous.continuousAt.comp h4
    exact ((ha.sub (hb.const_smul Complex.I)).div_const 2).neg
  have hS_cont : ContinuousAt (fun w => scalarCurv2 (hermMat m_g w) (ricciMat m_g w)) w_inf := by
    have hdet_ne : det2 (hermMat m_g w_inf) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hnum : ContinuousAt (fun w =>
        hermMat m_g w 1 1 * ricciMat m_g w 0 0 - hermMat m_g w 0 1 * ricciMat m_g w 1 0 -
        hermMat m_g w 1 0 * ricciMat m_g w 0 1 + hermMat m_g w 0 0 * ricciMat m_g w 1 1) w_inf := by
      exact ((((hherm_contDiff 1 1).continuousAt.mul (hricci_cont 0 0)).sub
        ((hherm_contDiff 0 1).continuousAt.mul (hricci_cont 1 0))).sub
        ((hherm_contDiff 1 0).continuousAt.mul (hricci_cont 0 1))).add
        ((hherm_contDiff 0 0).continuousAt.mul (hricci_cont 1 1))
    exact Complex.continuous_re.continuousAt.comp (hnum.div hdet_contDiff.continuousAt hdet_ne)
  -- Step 3: For large n, γ n ∈ c.source and scalarCurv2 (m_g) (φ (ray n)) = scalarCurv2 (potentialMetric μ) (ray n)
  have hlog_ev_contDiff : ∀ᶠ w in 𝓝 w_inf,
      ContDiffAt ℝ 2 (fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) w :=
    (hlog_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by decide)
  have hS_tendsto : Tendsto (fun n : ℕ => scalarCurv2 (hermMat m_g (φ (ray (n : ℝ))))
      (ricciMat m_g (φ (ray (n : ℝ))))) atTop
      (𝓝 (scalarCurv2 (hermMat m_g w_inf) (ricciMat m_g w_inf))) := by
    have hφ_tendsto : Tendsto (fun n : ℕ => φ (ray (n : ℝ))) atTop (𝓝 w_inf) := by
      have hc_cont : ContinuousAt c p_inf := c.continuousAt (mem_chart_source _ _)
      exact hc_cont.tendsto.comp hp_inf
    exact hS_cont.tendsto.comp hφ_tendsto
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      scalarCurv2 (hermMat (potentialMetric μ) (ray (n : ℝ)))
        (ricciMat (potentialMetric μ) (ray (n : ℝ))) =
      scalarCurv2 (hermMat m_g (φ (ray (n : ℝ)))) (ricciMat m_g (φ (ray (n : ℝ)))) := by
    have hmem_ev : ∀ᶠ n : ℕ in atTop, e (ray (n : ℝ)) ∈ c.source :=
      Tendsto.eventually hp_inf (c.open_source.mem_nhds (mem_chart_source _ _))
    have hφ_tendsto : Tendsto (fun n : ℕ => φ (ray (n : ℝ))) atTop (𝓝 w_inf) :=
      (c.continuousAt (mem_chart_source _ _)).tendsto.comp hp_inf
    filter_upwards [hmem_ev, hφ_tendsto.eventually hlog_ev_contDiff] with n hmem hlog2
    set z := ray (n : ℝ)
    -- φ is ContDiffAt ℂ ω at z
    have hφ_C : ContDiffAt ℂ ω φ z := by
      have hc_C : ContMDiffAt complexModel complexModel ω c (e z) :=
        contMDiffAt_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas _ p_inf)) hmem
      have hcomp := hc_C.comp z (he_contMDiff_C z)
      exact contMDiffAt_iff_contDiffAt.mp hcomp
    have hφ_ev_mem : ∀ᶠ x in 𝓝 z, e x ∈ c.source :=
      he_contMDiff_R.continuous.continuousAt.eventually (c.open_source.mem_nhds hmem)
    -- Pullback identity near z
    have hpull_ev : ∀ᶠ x in 𝓝 z, ∀ a b : Coordinates,
        potentialMetric μ x a b = m_g (φ x) (fderiv ℂ φ x a) (fderiv ℂ φ x b) := by
      filter_upwards [hφ_ev_mem, (hφ_C.eventually (by decide)).mono fun x hx =>
          hx.differentiableAt (by decide)] with x hxmem hxC a b
      have he_eq : c.symm (φ x) = e x := c.left_inv hxmem
      have hfe : e =ᶠ[𝓝 x] c.symm ∘ φ := by
        filter_upwards [he_contMDiff_R.continuous.continuousAt.eventually
          (c.open_source.mem_nhds hxmem)] with y hy
        exact (c.left_inv hy).symm
      have hcomp_deriv : HasMFDerivAt realModel realModel (c.symm ∘ φ) x
          ((mfderiv realModel realModel c.symm (φ x)).comp (fderiv ℝ φ x)) := by
        have h1 := (mdifferentiableAt_atlas_symm (I := realModel) (chart_mem_atlas Coordinates p_inf)
          (c.map_source hxmem)).hasMFDerivAt
        have h2 : HasMFDerivAt realModel realModel φ x (fderiv ℝ φ x) := by
          rw [hasMFDerivAt_iff_hasFDerivAt]
          exact (hxC.restrictScalars ℝ).hasFDerivAt
        exact h1.comp x h2
      have hinv_comp : mfderiv realModel realModel (c.symm ∘ φ) x =
          (mfderiv realModel realModel c.symm (φ x)).comp (fderiv ℝ φ x) :=
        hcomp_deriv.mfderiv
      have hfderiv_eq : fderiv ℝ φ x = (fderiv ℂ φ x).restrictScalars ℝ :=
        (hxC.hasFDerivAt.restrictScalars ℝ).fderiv
      have hpull_lhs : g.inner (e x) (mfderiv realModel realModel e x a)
          (mfderiv realModel realModel e x b) =
          g.inner (c.symm (φ x)) (mfderiv realModel realModel (c.symm ∘ φ) x a)
            (mfderiv realModel realModel (c.symm ∘ φ) x b) := by
        have h_inner_congr : ∀ {p q : M} (_ : p = q)
            (L₁ : TangentSpace realModel x →L[ℝ] TangentSpace realModel p)
            (L₂ : TangentSpace realModel x →L[ℝ] TangentSpace realModel q),
            (L₁ : Coordinates →L[ℝ] Coordinates) = (L₂ : Coordinates →L[ℝ] Coordinates) →
            g.inner p (L₁ a) (L₁ b) = g.inner q (L₂ a) (L₂ b) := by
          rintro p _ rfl L₁ L₂ hL
          have : L₁ = L₂ := hL
          rw [this]
        exact h_inner_congr he_eq.symm _ _
          (Filter.EventuallyEq.mfderiv_eq (I := realModel) (I' := realModel) hfe)
      rw [← hPull x a b, hpull_lhs, hinv_comp]
      have ha : fderiv ℝ φ x a = fderiv ℂ φ x a :=
        congrFun (congrArg DFunLike.coe hfderiv_eq) a
      have hb : fderiv ℝ φ x b = fderiv ℂ φ x b :=
        congrFun (congrArg DFunLike.coe hfderiv_eq) b
      let L_inv : Coordinates →L[ℝ] TangentSpace realModel (c.symm (φ x)) :=
        mfderiv realModel realModel c.symm (φ x)
      exact congrArg₂ (fun u v : TangentSpace realModel (c.symm (φ x)) => g.inner (c.symm (φ x)) u v)
        (congrArg L_inv ha) (congrArg L_inv hb)
    let Jmat : Coordinates → Fin 2 → Fin 2 → ℂ := fun x k i =>
      fderiv ℂ φ x (if i = 0 then e0 else e1) k
    have hH_ev : ∀ᶠ x in 𝓝 z, ∀ i j : Fin 2,
        hermMat (potentialMetric μ) x i j =
          ∑ k : Fin 2, ∑ l : Fin 2,
            Jmat x k i * hermMat m_g (φ x) k l * star (Jmat x l j) := by
      filter_upwards [hpull_ev, hφ_ev_mem] with x hxpull hxmem i j
      let Dx : Coordinates →L[ℝ] TangentSpace realModel (c.symm (φ x)) :=
        mfderiv realModel realModel c.symm (φ x)
      exact hermMat_pullback (fderiv ℂ φ x)
        (fun a b => (hK p_inf (φ x) (c.map_source hxmem) a b 0).1)
        (fun r a1 a2 b => by
          change g.inner (c.symm (φ x)) (Dx (r • a1 + a2)) (Dx b) =
            r * g.inner (c.symm (φ x)) (Dx a1) (Dx b) + g.inner (c.symm (φ x)) (Dx a2) (Dx b)
          rw [map_add, map_smul, map_add, map_smul, add_apply,
            smul_apply, smul_eq_mul])
        (fun r a b1 b2 => by
          change g.inner (c.symm (φ x)) (Dx a) (Dx (r • b1 + b2)) =
            r * g.inner (c.symm (φ x)) (Dx a) (Dx b1) + g.inner (c.symm (φ x)) (Dx a) (Dx b2)
          rw [map_add, map_smul, map_add, map_smul, smul_eq_mul])
        hxpull i j
    have hdetJ_ne : det2 (Jmat z) ≠ 0 := by
      have hdet_eq : det2 (hermMat (potentialMetric μ) z) =
          (‖det2 (Jmat z)‖ ^ 2 : ℂ) * det2 (hermMat m_g (φ z)) := by
        have hHz := hH_ev.self_of_nhds
        calc det2 (hermMat (potentialMetric μ) z)
            = det2 (fun i j => ∑ k : Fin 2, ∑ l : Fin 2,
                Jmat z k i * hermMat m_g (φ z) k l * star (Jmat z l j)) := by
              congr 1; ext i j; exact hHz i j
          _ = (‖det2 (Jmat z)‖ ^ 2 : ℂ) * det2 (hermMat m_g (φ z)) := det2_mul_conj _ _
      intro h0
      simp [h0] at hdet_eq
      have hpos : 0 < (det2 (hermMat (potentialMetric μ) z)).re := by
        have : det2 (hermMat (potentialMetric μ) z) =
            potH μ z 0 0 * potH μ z 1 1 - potH μ z 0 1 * potH μ z 1 0 := by
          simp [det2, hermMat_potentialMetric]
        rw [this, det_potH, Complex.ofReal_re]
        have h1 : 0 < Real.rpow (1 + ‖z 0‖ ^ 2) (2 * μ - 2) := Real.rpow_pos_of_pos (by positivity) _
        have h2 : 0 < (Real.rpow (1 + ‖z 0‖ ^ 2) μ + ‖z 1‖ ^ 2) ^ 3 := pow_pos (potential_denom_pos z) 3
        positivity
      rw [hdet_eq, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    have hdetH_ne : det2 (hermMat m_g (φ z)) ≠ 0 := by
      have hpos := (hdet_pos_at (φ z) (c.map_source hmem)).1
      intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    have hdetJ_C : ContDiffAt ℂ 2 (fun x => det2 (Jmat x)) z := by
      have hJ : ∀ k i : Fin 2, ContDiffAt ℂ 2 (fun x => Jmat x k i) z := by
        intro k i
        have h1 : ContDiffAt ℂ 2 (fderiv ℂ φ) z :=
          (hφ_C.of_le (le_top : (3 : ℕ∞ω) ≤ ω)).fderiv_right (by norm_cast)
        exact (EuclideanSpace.proj k).contDiff.contDiffAt.comp z
          ((ContinuousLinearMap.apply ℂ Coordinates (if i = 0 then e0 else e1)).contDiff.contDiffAt.comp z h1)
      exact ((hJ 0 0).mul (hJ 1 1)).sub ((hJ 0 1).mul (hJ 1 0))
    -- Relate ricciMat (potentialMetric μ) z to ricciMat m_g (φ z)
    have hRic_eq : ∀ i j : Fin 2,
        ricciMat (potentialMetric μ) z i j =
          ∑ k : Fin 2, ∑ l : Fin 2,
            Jmat z k i * ricciMat m_g (φ z) k l * star (Jmat z l j) := by
      intro i j
      unfold ricciMat
      have hlog_ev : (fun x => (Real.log (det2 (hermMat (potentialMetric μ) x)).re : ℂ)) =ᶠ[𝓝 z]
          fun x => (Real.log (‖det2 (Jmat x)‖ ^ 2) : ℂ) +
            (Real.log (det2 (hermMat m_g (φ x))).re : ℂ) := by
        filter_upwards [hH_ev, hφ_ev_mem, hdetJ_C.continuousAt.eventually_ne hdetJ_ne] with x hxH hxmem hxJ
        have hdet_eq : det2 (hermMat (potentialMetric μ) x) =
            (‖det2 (Jmat x)‖ ^ 2 : ℂ) * det2 (hermMat m_g (φ x)) := by
          calc det2 (hermMat (potentialMetric μ) x)
              = det2 (fun a b => ∑ k : Fin 2, ∑ l : Fin 2,
                  Jmat x k a * hermMat m_g (φ x) k l * star (Jmat x l b)) := by
                congr 1; ext a b; exact hxH a b
            _ = (‖det2 (Jmat x)‖ ^ 2 : ℂ) * det2 (hermMat m_g (φ x)) := det2_mul_conj _ _
        have hre_eq : (det2 (hermMat (potentialMetric μ) x)).re =
            ‖det2 (Jmat x)‖ ^ 2 * (det2 (hermMat m_g (φ x))).re := by
          rw [hdet_eq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        rw [hre_eq, Real.log_mul (sq_pos_of_pos (norm_pos_iff.mpr hxJ)).ne'
          (hdet_pos_at (φ x) (c.map_source hxmem)).1.ne']
        push_cast; rfl
      have hanti_ev : antiholomorphicDerivative j
            (fun x => (Real.log (det2 (hermMat (potentialMetric μ) x)).re : ℂ)) =ᶠ[𝓝 z]
          fun x => antiholomorphicDerivative j (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ)) x +
            antiholomorphicDerivative j ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ) x := by
        have h1 : ∀ᶠ x in 𝓝 z,
            (fun y => (Real.log (det2 (hermMat (potentialMetric μ) y)).re : ℂ)) =ᶠ[𝓝 x]
            fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ) +
              ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ) y :=
          hlog_ev.eventually_nhds
        have hd1_ev : ∀ᶠ x in 𝓝 z,
            DifferentiableAt ℝ (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ)) x := by
          filter_upwards [hdetJ_C.continuousAt.eventually_ne hdetJ_ne,
            (hdetJ_C.eventually (by decide)).mono fun x hx =>
              (hx.differentiableAt (by decide)).restrictScalars ℝ] with x hxne hxd
          have hnorm : DifferentiableAt ℝ (fun y => ‖det2 (Jmat y)‖ ^ 2) x :=
            ((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp)).differentiableAt.comp x hxd
          exact Complex.ofRealCLM.differentiableAt.comp x
            (hnorm.log (sq_pos_of_pos (norm_pos_iff.mpr hxne)).ne')
        have hd2_ev : ∀ᶠ x in 𝓝 z,
            DifferentiableAt ℝ ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ) x := by
          filter_upwards [(hφ_C.eventually (by decide)).mono fun x hx =>
              (hx.differentiableAt (by decide)).restrictScalars ℝ,
            hφ_C.continuousAt.eventually ((hlog2.eventually (by decide)).mono fun u hu =>
              hu.differentiableAt (by decide))] with x hxφ hxu
          exact hxu.comp x hxφ
        filter_upwards [h1, hd1_ev, hd2_ev] with x hxeq hxd1 hxd2
        rw [antiholomorphicDerivative_congr hxeq]
        exact antiholomorphicDerivative_add hxd1 hxd2
      rw [holomorphicDerivative_congr hanti_ev]
      have hda1 : DifferentiableAt ℝ
          (antiholomorphicDerivative j (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ))) z := by
        have h1 : ContDiffAt ℝ 2 (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ)) z := by
          have hnorm : ContDiffAt ℝ 2 (fun y => ‖det2 (Jmat y)‖ ^ 2) z := by
            have h2 : ContDiffAt ℝ 2 (fun y => det2 (Jmat y)) z := hdetJ_C.restrict_scalars ℝ
            exact (contDiff_norm_sq ℝ (n := 2)).contDiffAt.comp z h2
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
            (hnorm.log (sq_pos_of_pos (norm_pos_iff.mpr hdetJ_ne)).ne')
        have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ))) z :=
          h1.fderiv_right (by norm_cast)
        have ha := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).differentiableAt.comp z
          (h2.differentiableAt (by simp))
        have hb := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)).differentiableAt.comp z
          (h2.differentiableAt (by simp))
        have hdiv : antiholomorphicDerivative j (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ)) =
            fun y => (fderiv ℝ (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ)) y
              (EuclideanSpace.single j 1) +
              Complex.I * fderiv ℝ (fun y => (Real.log (‖det2 (Jmat y)‖ ^ 2) : ℂ)) y
                (EuclideanSpace.single j Complex.I)) * (2 : ℂ)⁻¹ := by
          ext y; simp [antiholomorphicDerivative, div_eq_mul_inv]
        rw [hdiv]
        exact (ha.add (hb.const_mul Complex.I)).mul_const ((2 : ℂ)⁻¹)
      have hda2 : DifferentiableAt ℝ
          (antiholomorphicDerivative j ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ)) z := by
        have hcomp : ContDiffAt ℝ 2 ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ) z :=
          hlog2.comp z ((hφ_C.of_le (le_top : (2 : ℕ∞ω) ≤ ω)).restrict_scalars ℝ)
        have h2 : ContDiffAt ℝ 1 (fderiv ℝ ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ)) z :=
          hcomp.fderiv_right (by norm_cast)
        have ha := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).differentiableAt.comp z
          (h2.differentiableAt (by simp))
        have hb := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)).differentiableAt.comp z
          (h2.differentiableAt (by simp))
        have hdiv : antiholomorphicDerivative j ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ) =
            fun y => (fderiv ℝ ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ) y
              (EuclideanSpace.single j 1) +
              Complex.I * fderiv ℝ ((fun u => (Real.log (det2 (hermMat m_g u)).re : ℂ)) ∘ φ) y
                (EuclideanSpace.single j Complex.I)) * (2 : ℂ)⁻¹ := by
          ext y; simp [antiholomorphicDerivative, div_eq_mul_inv]
        rw [hdiv]
        exact (ha.add (hb.const_mul Complex.I)).mul_const ((2 : ℂ)⁻¹)
      rw [holomorphicDerivative_add hda1 hda2,
        hol_antihol_log_norm_sq_eq_zero hdetJ_C hdetJ_ne, zero_add]
      rw [hol_antihol_comp_C (hφ_C.of_le (le_top : (2 : ℕ∞ω) ≤ ω)) hlog2]
      have hsingle : ∀ a : Fin 2, EuclideanSpace.single a (1 : ℂ) = if a = 0 then e0 else e1 := by
        intro a; fin_cases a <;> rfl
      simp only [Jmat, hsingle, Fin.sum_univ_two]
      ring
    have hHz := hH_ev.self_of_nhds
    have hinv := scalarCurv2_mul_conj_inv (hermMat m_g (φ z)) (ricciMat m_g (φ z)) (Jmat z)
      hdetH_ne hdetJ_ne
    convert hinv using 1
    congr 1 <;> ext a b
    · exact hHz a b
    · exact hRic_eq a b
  -- Step 4: Boundedness of 6 + 2 * (1 - μ) / μ * (1 + n^2) forces μ = 1
  have hlim_poly : Tendsto (fun n : ℕ => (6 : ℝ) + 2 * (1 - μ) / μ * (1 + (n : ℝ) ^ 2)) atTop
      (𝓝 (scalarCurv2 (hermMat m_g w_inf) (ricciMat m_g w_inf))) := by
    refine hS_tendsto.congr' ?_
    filter_upwards [hev_eq] with n hn
    rw [← hn]
    exact scalarCurv2_potentialMetric_at_axis hμ (n : ℝ)
  set L := scalarCurv2 (hermMat m_g w_inf) (ricciMat m_g w_inf)
  have h_zero : 2 * (1 - μ) / μ = 0 := by
    by_contra hne
    have hlim_sub : Tendsto (fun n : ℕ => 2 * (1 - μ) / μ * (1 + (n : ℝ) ^ 2)) atTop (𝓝 (L - 6)) := by
      simpa using hlim_poly.sub_const 6
    have hlim_sq : Tendsto (fun n : ℕ => 1 + (n : ℝ) ^ 2) atTop (𝓝 ((2 * (1 - μ) / μ)⁻¹ * (L - 6))) := by
      have := hlim_sub.const_mul (2 * (1 - μ) / μ)⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using this
    have h_atTop : Tendsto (fun n : ℕ => 1 + (n : ℝ) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
        simpa [sq] using h1.atTop_mul_atTop₀ h1
      exact tendsto_atTop_add_const_left atTop 1 h2
    exact not_tendsto_nhds_of_tendsto_atTop h_atTop _ hlim_sq
  have : 1 - μ = 0 := by
    have h1 : 2 * (1 - μ) = 0 := (div_eq_zero_iff.mp h_zero).resolve_right hμ.ne'
    linarith
  linarith

/-! Part 5: Direction `←` (`μ = 1 → AdmitsCompleteExtension.{u} 1`) -/

abbrev Mat3 := Fin 3 → Fin 3 → ℂ

def cp2Set : Set Mat3 :=
  {P | ∃ v : Fin 3 → ℂ, (∑ i : Fin 3, ‖v i‖ ^ 2) = 1 ∧ ∀ i j, P i j = v i * star (v j)}

def CP2 : Type u := ULift.{u} {P : Mat3 // P ∈ cp2Set}

instance : TopologicalSpace CP2.{u} := inferInstanceAs (TopologicalSpace (ULift.{u} {P : Mat3 // P ∈ cp2Set}))
instance : T3Space CP2.{u} := inferInstanceAs (T3Space (ULift.{u} {P : Mat3 // P ∈ cp2Set}))
instance : SecondCountableTopology CP2.{u} := by
  let h : CP2.{u} ≃ₜ {P : Mat3 // P ∈ cp2Set} := Homeomorph.ulift
  exact h.isInducing.secondCountableTopology

lemma isCompact_cp2Set : IsCompact cp2Set := by
  let S : Set (Fin 3 → ℂ) := {v | (∑ i : Fin 3, ‖v i‖ ^ 2) = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
      (continuous_const : Continuous (fun _ : Fin 3 → ℂ => (1 : ℝ)))
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖v i‖ ^ 2 ≤ ∑ j : Fin 3, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    rw [hv] at hle
    nlinarith [norm_nonneg (v i)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  let f : (Fin 3 → ℂ) → Mat3 := fun v i j => v i * star (v j)
  have hf_cont : Continuous f :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
  have himg : cp2Set = f '' S := by
    ext P
    constructor
    · rintro ⟨v, hv, hP⟩
      exact ⟨v, hv, funext fun i => funext fun j => (hP i j).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, fun _ _ => rfl⟩
  rw [himg]
  exact hS_compact.image hf_cont

instance : CompactSpace CP2.{u} := by
  have : CompactSpace {P : Mat3 // P ∈ cp2Set} := isCompact_iff_compactSpace.mp isCompact_cp2Set
  exact Homeomorph.ulift.symm.compactSpace

def idx3 (k : Fin 3) (j : Fin 2) : Fin 3 :=
  match k, j with
  | 0, 0 => 1
  | 0, 1 => 2
  | 1, 0 => 0
  | 1, 1 => 2
  | 2, 0 => 0
  | 2, 1 => 1

def liftVec (k : Fin 3) (z : Coordinates) (i : Fin 3) : ℂ :=
  match k, i with
  | 0, 0 => 1
  | 0, 1 => z 0
  | 0, 2 => z 1
  | 1, 0 => z 0
  | 1, 1 => 1
  | 1, 2 => z 1
  | 2, 0 => z 0
  | 2, 1 => z 1
  | 2, 2 => 1

def denom1 (z : Coordinates) : ℝ := 1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2

lemma denom1_pos (z : Coordinates) : 0 < denom1 z := by
  unfold denom1; positivity

lemma sum_norm_sq_liftVec (k : Fin 3) (z : Coordinates) :
    (∑ i : Fin 3, ‖liftVec k z i‖ ^ 2) = denom1 z := by
  fin_cases k <;> simp [liftVec, denom1, Fin.sum_univ_three] <;> ring

lemma liftVec_self (k : Fin 3) (z : Coordinates) : liftVec k z k = 1 := by
  fin_cases k <;> rfl

lemma liftVec_idx3 (k : Fin 3) (z : Coordinates) (j : Fin 2) :
    liftVec k z (idx3 k j) = z j := by
  fin_cases k <;> fin_cases j <;> rfl

def chartInvMat (k : Fin 3) (z : Coordinates) : Mat3 :=
  fun i j => ((denom1 z : ℂ)⁻¹) * (liftVec k z i * star (liftVec k z j))

lemma chartInvMat_mem (k : Fin 3) (z : Coordinates) : chartInvMat k z ∈ cp2Set := by
  let s : ℝ := Real.sqrt (denom1 z)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (denom1_pos z)
  have hs_sq : s ^ 2 = denom1 z := Real.sq_sqrt (denom1_pos z).le
  refine ⟨fun i => ((s : ℂ)⁻¹) * liftVec k z i, ?_, ?_⟩
  · have hsum : (∑ i : Fin 3, ‖((s : ℂ)⁻¹) * liftVec k z i‖ ^ 2) =
        (s ^ 2)⁻¹ * ∑ i : Fin 3, ‖liftVec k z i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_pow]
    rw [hsum, hs_sq, sum_norm_sq_liftVec, inv_mul_cancel₀ (denom1_pos z).ne']
  · intro i j
    simp only [chartInvMat, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hmul : ((s : ℂ)⁻¹) * ((s : ℂ)⁻¹) = ((denom1 z : ℂ)⁻¹) := by
      rw [← mul_inv, ← sq, ← Complex.ofReal_pow, hs_sq]
    symm
    calc ((s : ℂ)⁻¹) * liftVec k z i * (star (liftVec k z j) * ((s : ℂ)⁻¹))
        = (((s : ℂ)⁻¹) * ((s : ℂ)⁻¹)) * (liftVec k z i * star (liftVec k z j)) := by ring
      _ = ((denom1 z : ℂ)⁻¹) * (liftVec k z i * star (liftVec k z j)) := by rw [hmul]

lemma continuous_liftVec (k : Fin 3) (i : Fin 3) : Continuous (fun z : Coordinates => liftVec k z i) := by
  fin_cases k <;> fin_cases i <;>
    simp only [liftVec] <;>
    first
    | exact continuous_const
    | exact (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : Coordinates →L[ℂ] ℂ).continuous
    | exact (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2) : Coordinates →L[ℂ] ℂ).continuous

lemma contDiff_liftVec_C (k : Fin 3) (i : Fin 3) :
    ContDiff ℂ ω (fun z : Coordinates => liftVec k z i) := by
  fin_cases k <;> fin_cases i <;>
    simp only [liftVec] <;>
    first
    | exact contDiff_const
    | exact (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : Coordinates →L[ℂ] ℂ).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2) : Coordinates →L[ℂ] ℂ).contDiff

lemma contDiff_denom1 : ContDiff ℝ ∞ denom1 := by
  unfold denom1
  have h0 : ContDiff ℝ ∞ (fun z : Coordinates => ‖z 0‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := ∞)).comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : Coordinates →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun z : Coordinates => ‖z 1‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := ∞)).comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2) : Coordinates →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : Coordinates => (1 : ℝ))).add h0).add h1

lemma contDiff_chartInvMat (k : Fin 3) : ContDiff ℝ ∞ (chartInvMat k) := by
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  have hd : ContDiff ℝ ∞ (fun z : Coordinates => ((denom1 z : ℂ)⁻¹)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_denom1).inv fun z =>
      Complex.ofReal_ne_zero.mpr (denom1_pos z).ne'
  have hi : ContDiff ℝ ∞ (fun z : Coordinates => liftVec k z i) :=
    ((contDiff_liftVec_C k i).restrict_scalars ℝ).of_le le_top
  have hj : ContDiff ℝ ∞ (fun z : Coordinates => star (liftVec k z j)) :=
    Complex.conjCLE.contDiff.comp (((contDiff_liftVec_C k j).restrict_scalars ℝ).of_le le_top)
  exact hd.mul (hi.mul hj)

def cp2Chart (k : Fin 3) : OpenPartialHomeomorph CP2.{u} Coordinates where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun j => p.down.val (idx3 k j) k / p.down.val k k)
  invFun z := ULift.up ⟨chartInvMat k z, chartInvMat_mem k z⟩
  source := {p : CP2.{u} | p.down.val k k ≠ 0}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := by
    show chartInvMat k z k k ≠ 0
    simp only [chartInvMat, liftVec_self, star_one, mul_one, ne_eq,
      inv_eq_zero, Complex.ofReal_eq_zero]
    exact (denom1_pos z).ne'
  left_inv' p hp := by
    let P : Mat3 := p.down.val
    rcases p.down.property with ⟨v, hv_sum, hP⟩
    change P k k ≠ 0 at hp
    change ∀ i j, P i j = v i * star (v j) at hP
    have hvk_ne : v k ≠ 0 := by
      intro h0
      apply hp
      rw [hP k k, h0, zero_mul]
    apply ULift.ext
    apply Subtype.ext
    change chartInvMat k ((EuclideanSpace.equiv (Fin 2) ℂ).symm (fun j => P (idx3 k j) k / P k k)) = P
    ext i j
    have hratio : ∀ m : Fin 2, P (idx3 k m) k / P k k = v (idx3 k m) / v k := by
      intro m
      rw [hP (idx3 k m) k, hP k k]
      have hs : star (v k) ≠ 0 := star_ne_zero.mpr hvk_ne
      exact mul_div_mul_right _ _ hs
    have hlift : ∀ r : Fin 3,
        liftVec k ((EuclideanSpace.equiv (Fin 2) ℂ).symm (fun m => P (idx3 k m) k / P k k)) r =
          v r / v k := by
      intro r
      fin_cases k <;> fin_cases r <;>
        dsimp only [liftVec, idx3, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply] at hvk_ne hratio ⊢ <;>
        first | exact (div_self hvk_ne).symm | exact hratio 0 | exact hratio 1
    have hdenom : denom1 ((EuclideanSpace.equiv (Fin 2) ℂ).symm (fun m => P (idx3 k m) k / P k k)) =
        (‖v k‖ ^ 2)⁻¹ := by
      rw [← sum_norm_sq_liftVec k]
      simp_rw [hlift, norm_div, div_pow, ← Finset.sum_div, hv_sum, one_div]
    simp only [chartInvMat, hdenom, hlift, Complex.ofReal_inv, inv_inv]
    rw [hP i j]
    have hvv : ((‖v k‖ ^ 2 : ℝ) : ℂ) = v k * star (v k) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hs : star (v k) ≠ 0 := star_ne_zero.mpr hvk_ne
    rw [hvv]
    simp only [star_div₀]
    field_simp [hvk_ne, hs]
  right_inv' z _ := by
    ext j
    have hd : ((denom1 z : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (denom1_pos z).ne')
    change chartInvMat k z (idx3 k j) k / chartInvMat k z k k = z j
    simp only [chartInvMat, liftVec_self, liftVec_idx3, star_one, mul_one]
    exact mul_div_cancel_left₀ (z j) hd
  open_source := by
    have hcont : Continuous (fun p : CP2.{u} => p.down.val k k) :=
      (continuous_apply k).comp ((continuous_apply k).comp
        (continuous_subtype_val.comp continuous_uliftDown))
    exact isOpen_ne.preimage hcont
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hcont_entry : ∀ i : Fin 3, Continuous (fun p : CP2.{u} => p.down.val i k) := fun i =>
      (continuous_apply k).comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_uliftDown))
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]
    intro j
    exact (hcont_entry (idx3 k j)).continuousOn.div (hcont_entry k).continuousOn fun p hp => hp
  continuousOn_invFun := by
    refine (continuous_uliftUp.comp ((contDiff_chartInvMat k).continuous.subtype_mk _)).continuousOn

instance : ChartedSpace Coordinates CP2.{u} where
  atlas := {cp2Chart 0, cp2Chart 1, cp2Chart 2}
  chartAt p :=
    if p.down.val 0 0 ≠ 0 then cp2Chart 0
    else if p.down.val 1 1 ≠ 0 then cp2Chart 1
    else cp2Chart 2
  mem_chart_source p := by
    rcases p.down.property with ⟨v, hv_sum, hP⟩
    by_cases h0 : p.down.val 0 0 ≠ 0
    · simp [h0, cp2Chart]
    · by_cases h1 : p.down.val 1 1 ≠ 0
      · simp [h0, h1, cp2Chart]
      · simp only [h0, ↓reduceIte, h1, cp2Chart, Set.mem_ofPred_eq, ne_eq]
        intro h2
        have hv0 : v 0 = 0 := by
          have := not_not.mp h0; rw [hP 0 0, mul_eq_zero] at this
          rcases this with h | h; exact h; exact star_eq_zero.mp h
        have hv1 : v 1 = 0 := by
          have := not_not.mp h1; rw [hP 1 1, mul_eq_zero] at this
          rcases this with h | h; exact h; exact star_eq_zero.mp h
        have hv2 : v 2 = 0 := by
          rw [hP 2 2, mul_eq_zero] at h2
          rcases h2 with h | h; exact h; exact star_eq_zero.mp h
        simp [Fin.sum_univ_three, hv0, hv1, hv2] at hv_sum
  chart_mem_atlas p := by
    by_cases h0 : p.down.val 0 0 ≠ 0
    · simp [h0]
    · by_cases h1 : p.down.val 1 1 ≠ 0
      · simp [h0, h1]
      · simp [h0, h1]

lemma cp2_trans_contDiffOn (k l : Fin 3) :
    ContDiffOn ℂ ω ((cp2Chart l) ∘ (cp2Chart k).symm)
      ((cp2Chart k).symm ≫ₕ (cp2Chart l)).source := by
  have h_eq : EqOn ((cp2Chart l) ∘ (cp2Chart k).symm)
      (fun z => (EuclideanSpace.equiv (Fin 2) ℂ).symm
        (fun j => liftVec k z (idx3 l j) / liftVec k z l))
      ((cp2Chart k).symm ≫ₕ (cp2Chart l)).source := by
    intro z hz
    have hne : chartInvMat k z l l ≠ 0 := hz.2
    have hlv_ne : liftVec k z l ≠ 0 := by
      intro h0; apply hne; simp [chartInvMat, h0]
    have hd0 : (denom1 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denom1_pos z).ne'
    have hs_ne : star (liftVec k z l) ≠ 0 := star_ne_zero.mpr hlv_ne
    ext j
    change chartInvMat k z (idx3 l j) l / chartInvMat k z l l = liftVec k z (idx3 l j) / liftVec k z l
    simp only [chartInvMat]
    field_simp [hd0, hlv_ne, hs_ne]
  refine (ContDiffOn.congr ?_ h_eq)
  have hcomp : ContDiffOn ℂ ω
      (fun z : Coordinates => fun j : Fin 2 => liftVec k z (idx3 l j) / liftVec k z l)
      ((cp2Chart k).symm ≫ₕ (cp2Chart l)).source := by
    rw [contDiffOn_pi]
    intro j
    refine (contDiff_liftVec_C k (idx3 l j)).contDiffOn.div
      (contDiff_liftVec_C k l).contDiffOn ?_
    intro z hz h0
    exact hz.2 (by change chartInvMat k z l l = 0; simp [chartInvMat, h0])
  exact (EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.contDiffOn.comp
    hcomp (Set.mapsTo_univ _ _)

instance : HasGroupoid CP2.{u} (contDiffGroupoid ω complexModel) where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    have hmem : ∀ e ∈ atlas Coordinates CP2.{u}, ∃ k : Fin 3, e = cp2Chart k := by
      intro e he
      rcases he with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rcases hmem e₁ he₁ with ⟨k, rfl⟩
    rcases hmem e₂ he₂ with ⟨l, rfl⟩
    exact ⟨by simpa [complexModel] using cp2_trans_contDiffOn k l,
      by simpa [complexModel] using cp2_trans_contDiffOn l k⟩

instance : IsManifold complexModel ω CP2.{u} := ⟨⟩

instance : HasGroupoid CP2.{u} (contDiffGroupoid ∞ realModel) where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    have hmem : ∀ e ∈ atlas Coordinates CP2.{u}, ∃ k : Fin 3, e = cp2Chart k := by
      intro e he
      rcases he with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rcases hmem e₁ he₁ with ⟨k, rfl⟩
    rcases hmem e₂ he₂ with ⟨l, rfl⟩
    exact ⟨by simpa [realModel] using ((cp2_trans_contDiffOn k l).restrict_scalars ℝ).of_le le_top,
      by simpa [realModel] using ((cp2_trans_contDiffOn l k).restrict_scalars ℝ).of_le le_top⟩

instance : IsManifold realModel ∞ CP2.{u} := ⟨⟩

/-! Fubini-Study metric on `CP2` via Frobenius inner product on `Mat3` -/

lemma cp2_chartAt_exists (p : CP2.{u}) : ∃ k : Fin 3, chartAt Coordinates p = cp2Chart k := by
  change ∃ k : Fin 3,
    (if p.down.val 0 0 ≠ 0 then cp2Chart 0
     else if p.down.val 1 1 ≠ 0 then cp2Chart 1
     else cp2Chart 2) = cp2Chart k
  by_cases h0 : p.down.val 0 0 ≠ 0
  · exact ⟨0, by simp [h0]⟩
  · by_cases h1 : p.down.val 1 1 ≠ 0
    · exact ⟨1, by simp [h0, h1]⟩
    · exact ⟨2, by simp [h0, h1]⟩

def cp2Embed : CP2.{u} → Mat3 := fun p => p.down.val

lemma contMDiff_cp2Embed : ContMDiff realModel 𝓘(ℝ, Mat3) ∞ cp2Embed := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.comp continuous_uliftDown |>.continuousAt, ?_⟩
  rcases cp2_chartAt_exists p with ⟨k, hk⟩
  have heq : (extChartAt 𝓘(ℝ, Mat3) (cp2Embed p) ∘ cp2Embed ∘ (extChartAt realModel p).symm) =
      chartInvMat k := by
    ext z i j
    simp [extChartAt, chartAt_self_eq, realModel, hk]
    rfl
  rw [heq]
  exact (contDiff_chartInvMat k).contDiffWithinAt

lemma mfderiv_cp2Embed_apply (p : CP2.{u}) (k : Fin 3) (hk : chartAt Coordinates p = cp2Chart k)
    (v : Coordinates) :
    (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed p v : Mat3) =
      fderiv ℝ (chartInvMat k) (chartAt Coordinates p p) v := by
  have h1 : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed p v : Mat3) =
      fderivWithin ℝ (writtenInExtChartAt realModel 𝓘(ℝ, Mat3) p cp2Embed)
        (Set.range realModel) (extChartAt realModel p p) v :=
    congrFun (congrArg DFunLike.coe (contMDiff_cp2Embed.mdifferentiable (by simp) p).mfderiv) v
  have heq : writtenInExtChartAt realModel 𝓘(ℝ, Mat3) p cp2Embed = chartInvMat k := by
    ext z i j
    simp [writtenInExtChartAt, extChartAt, chartAt_self_eq, realModel, hk]
    rfl
  have hrng : Set.range (realModel : Coordinates → Coordinates) = Set.univ := by
    simp [realModel]
  have hpt : extChartAt realModel p p = chartAt Coordinates p p := by
    simp [extChartAt, realModel]
  rw [h1, heq, hrng, hpt, fderivWithin_univ]

def frobBilin : Mat3 →L[ℝ] Mat3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A =>
        { toFun := fun B => (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (A i j * star (B i j)).re
          map_add' := fun B₁ B₂ => by
            simp only [Pi.add_apply, star_add, mul_add, Complex.add_re, Finset.sum_add_distrib, mul_add]
          map_smul' := fun r B => by
            simp only [Pi.smul_apply, Complex.real_smul, star_mul, Complex.star_def,
              Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul]
            have h1 : ∀ i j : Fin 3, (A i j * ((starRingEnd ℂ) (B i j) * (r : ℂ))).re =
                r * (A i j * (starRingEnd ℂ) (B i j)).re := fun i j => by
              rw [show A i j * ((starRingEnd ℂ) (B i j) * (r : ℂ)) =
                (r : ℂ) * (A i j * (starRingEnd ℂ) (B i j)) by ring, Complex.re_ofReal_mul]
            simp_rw [h1, ← Finset.mul_sum]
            ring }
      map_add' := fun A₁ A₂ => by
        apply LinearMap.ext; intro B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Complex.add_re, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r A => by
        apply LinearMap.ext; intro B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        have h1 : ∀ i j : Fin 3, ((r : ℂ) * A i j * star (B i j)).re =
            r * (A i j * star (B i j)).re := fun i j => by
          rw [mul_assoc, Complex.re_ofReal_mul]
        simp_rw [h1, ← Finset.mul_sum]
        ring }
    (9 / 2)
    (fun A B => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hsum : |∑ i : Fin 3, ∑ j : Fin 3, (A i j * star (B i j)).re| ≤
          9 * ‖A‖ * ‖B‖ := by
        calc |∑ i : Fin 3, ∑ j : Fin 3, (A i j * star (B i j)).re|
            ≤ ∑ i : Fin 3, |∑ j : Fin 3, (A i j * star (B i j)).re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(A i j * star (B i j)).re| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A‖ * ‖B‖ := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              calc |(A i j * star (B i j)).re|
                  ≤ ‖A i j * star (B i j)‖ := Complex.abs_re_le_norm _
                _ = ‖A i j‖ * ‖B i j‖ := by simp
                _ ≤ ‖A‖ * ‖B‖ := by
                    gcongr
                    · exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
                    · exact (norm_le_pi_norm (B i) j).trans (norm_le_pi_norm B i)
          _ = 9 * ‖A‖ * ‖B‖ := by simp; ring
      linarith)

lemma frobBilin_symm (A B : Mat3) : frobBilin A B = frobBilin B A := by
  simp only [frobBilin, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.conj_re]
  simp [mul_comm]

lemma potentialMetric_one_explicit (z a b : Coordinates) :
    potentialMetric 1 z a b =
      (((denom1 z - ‖z 0‖ ^ 2) * (a 0 * star (b 0)) +
        (denom1 z - ‖z 1‖ ^ 2) * (a 1 * star (b 1)) -
        (star (z 0) * z 1) * (a 0 * star (b 1)) -
        (star (z 1) * z 0) * (a 1 * star (b 0))) / ((denom1 z : ℂ) ^ 2)).re := by
  unfold potentialMetric
  have hD : Real.rpow (1 + ‖z 0‖ ^ 2) 1 + ‖z 1‖ ^ 2 = denom1 z := by
    simp [denom1]
  have h00 : potH 1 z 0 0 = (((denom1 z - ‖z 0‖ ^ 2) / denom1 z ^ 2 : ℝ) : ℂ) := by
    rw [potH_00, hD]
    have h1u : 0 < 1 + ‖z 0‖ ^ 2 := by positivity
    have hpow : Real.rpow (1 + ‖z 0‖ ^ 2) (1 - 2) = (1 + ‖z 0‖ ^ 2)⁻¹ := by
      rw [rpow_eq_pow, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
    rw [hpow, rpow_eq_pow, Real.rpow_one]
    congr 1
    field_simp [h1u.ne']
    simp [denom1]; ring
  have h11 : potH 1 z 1 1 = (((denom1 z - ‖z 1‖ ^ 2) / denom1 z ^ 2 : ℝ) : ℂ) := by
    rw [potH_11, hD, rpow_eq_pow, Real.rpow_one]
    congr 1; simp [denom1]
  have h01 : potH 1 z 0 1 = ((-1 / denom1 z ^ 2 : ℝ) : ℂ) * (star (z 0) * z 1) := by
    rw [potH_01, hD]
    simp
  have h10 : potH 1 z 1 0 = ((-1 / denom1 z ^ 2 : ℝ) : ℂ) * (star (z 1) * z 0) := by
    rw [potH_10, hD]
    simp
  change (∑ i : Fin 2, ∑ j : Fin 2, potH 1 z i j * a i * star (b j)).re = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h00, h11, h01, h10]
  congr 1
  have hd_ne : (denom1 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denom1_pos z).ne'
  push_cast; field_simp [hd_ne]; ring

lemma frobBilin_fderiv_chartInvMat (k : Fin 3) (z a b : Coordinates) :
    frobBilin (fderiv ℝ (chartInvMat k) z a) (fderiv ℝ (chartInvMat k) z b) =
      potentialMetric 1 z a b := by
  -- First reduce general k to k = 0 by permuting Fin 3
  let σ : Fin 3 ≃ Fin 3 :=
    match k with
    | 0 => { toFun := ![0, 1, 2], invFun := ![0, 1, 2],
             left_inv := fun i => by fin_cases i <;> simp,
             right_inv := fun i => by fin_cases i <;> simp }
    | 1 => { toFun := ![1, 0, 2], invFun := ![1, 0, 2],
             left_inv := fun i => by fin_cases i <;> simp,
             right_inv := fun i => by fin_cases i <;> simp }
    | 2 => { toFun := ![2, 0, 1], invFun := ![1, 2, 0],
             left_inv := fun i => by fin_cases i <;> simp,
             right_inv := fun i => by fin_cases i <;> simp }
  have hperm_lift : ∀ x : Coordinates, ∀ i : Fin 3, liftVec k x (σ i) = liftVec 0 x i := by
    intro x i
    fin_cases k <;> fin_cases i <;> simp [σ, liftVec]
  have hperm : ∀ x : Coordinates, ∀ i j : Fin 3,
      chartInvMat k x (σ i) (σ j) = chartInvMat 0 x i j := by
    intro x i j
    simp only [chartInvMat, hperm_lift]
  have hfderiv_perm : ∀ v : Coordinates, ∀ i j : Fin 3,
      fderiv ℝ (chartInvMat k) z v (σ i) (σ j) = fderiv ℝ (chartInvMat 0) z v i j := by
    intro v i j
    have hdiff : ∀ m : Fin 3, DifferentiableAt ℝ (chartInvMat m) z :=
      fun m => (contDiff_chartInvMat m).contDiffAt.differentiableAt (by simp)
    have h1 : fderiv ℝ (fun x => chartInvMat k x (σ i) (σ j)) z v =
        fderiv ℝ (chartInvMat k) z v (σ i) (σ j) := by
      have heval : (fun x => chartInvMat k x (σ i) (σ j)) =
          ((ContinuousLinearMap.proj (σ j) : (Fin 3 → ℂ) →L[ℝ] ℂ).comp
            (ContinuousLinearMap.proj (σ i) : Mat3 →L[ℝ] (Fin 3 → ℂ))) ∘ chartInvMat k := rfl
      rw [heval, fderiv_comp z (ContinuousLinearMap.differentiableAt _) (hdiff k)]
      simp
    have h2 : fderiv ℝ (fun x => chartInvMat 0 x i j) z v =
        fderiv ℝ (chartInvMat 0) z v i j := by
      have heval : (fun x => chartInvMat 0 x i j) =
          ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℝ] ℂ).comp
            (ContinuousLinearMap.proj i : Mat3 →L[ℝ] (Fin 3 → ℂ))) ∘ chartInvMat 0 := rfl
      rw [heval, fderiv_comp z (ContinuousLinearMap.differentiableAt _) (hdiff 0)]
      simp
    rw [← h1, ← h2]
    congr 2; ext x; exact hperm x i j
  have hred : frobBilin (fderiv ℝ (chartInvMat k) z a) (fderiv ℝ (chartInvMat k) z b) =
      frobBilin (fderiv ℝ (chartInvMat 0) z a) (fderiv ℝ (chartInvMat 0) z b) := by
    simp only [frobBilin, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfderiv_perm a i j, hfderiv_perm b i j]
  rw [hred]
  -- Now compute fderiv ℝ (chartInvMat 0) z v i j explicitly
  have hderiv_entry : ∀ (v : Coordinates) (i j : Fin 3),
      fderiv ℝ (chartInvMat 0) z v i j =
        let w : Fin 3 → ℂ := ![1, z 0, z 1]
        let dw : Fin 3 → ℂ := ![0, v 0, v 1]
        let D : ℝ := denom1 z
        let dD : ℝ := 2 * (v 0 * star (z 0)).re + 2 * (v 1 * star (z 1)).re
        (dw i * star (w j) + w i * star (dw j)) / (D : ℂ) -
          (dD : ℂ) * (w i * star (w j)) / ((D : ℂ) ^ 2) := by
    intro v i j
    have hdiff := (contDiff_chartInvMat 0).contDiffAt.differentiableAt (by simp) (x := z)
    have heval : fderiv ℝ (chartInvMat 0) z v i j =
        fderiv ℝ (fun x => chartInvMat 0 x i j) z v := by
      have h1 : (fun x => chartInvMat 0 x i j) =
          ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℝ] ℂ).comp
            (ContinuousLinearMap.proj i : Mat3 →L[ℝ] (Fin 3 → ℂ))) ∘ chartInvMat 0 := rfl
      rw [h1, fderiv_comp z (ContinuousLinearMap.differentiableAt _) hdiff]; simp
    rw [heval]
    have hDw_diff : ∀ r : Fin 3, DifferentiableAt ℝ (fun x : Coordinates => liftVec 0 x r) z := by
      intro r; fin_cases r
      · exact differentiableAt_const _
      · exact (hasFDerivAt_coord 0 z).differentiableAt
      · exact (hasFDerivAt_coord 1 z).differentiableAt
    have hDw_val : ∀ r : Fin 3,
        fderiv ℝ (fun x : Coordinates => liftVec 0 x r) z v =
          (![0, v 0, v 1] : Fin 3 → ℂ) r := by
      intro r; fin_cases r
      · simp [liftVec]
      · simp [liftVec, (hasFDerivAt_coord 0 z).fderiv]
      · simp [liftVec, (hasFDerivAt_coord 1 z).fderiv]
    have hDstar : ∀ r : Fin 3,
        fderiv ℝ (fun x : Coordinates => star (liftVec 0 x r)) z v =
          star ((![0, v 0, v 1] : Fin 3 → ℂ) r) := by
      intro r
      have h1 : HasFDerivAt (fun x : Coordinates => star (liftVec 0 x r))
          (Complex.conjCLE.toContinuousLinearMap.comp
            (fderiv ℝ (fun x : Coordinates => liftVec 0 x r) z)) z :=
        Complex.conjCLE.hasFDerivAt.comp z (hDw_diff r).hasFDerivAt
      rw [h1.fderiv]
      simp [ContinuousLinearMap.comp_apply, hDw_val r]
    have hDdenom : fderiv ℝ denom1 z v =
        2 * (v 0 * star (z 0)).re + 2 * (v 1 * star (z 1)).re := by
      have h1 : HasFDerivAt denom1
          (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ) +
            2 • (innerSL ℝ (z 1)).comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)) z :=
        ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).add (hasFDerivAt_norm_sq_coord 1 z)
      rw [h1.fderiv]
      simp [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
        Complex.inner, nsmul_eq_mul]; ring
    have hdi : DifferentiableAt ℝ (fun x => liftVec 0 x i) z := hDw_diff i
    have hdj : DifferentiableAt ℝ (fun x => star (liftVec 0 x j)) z :=
      Complex.conjCLE.differentiableAt.comp z (hDw_diff j)
    have hdden : DifferentiableAt ℝ denom1 z :=
      (((hasFDerivAt_norm_sq_coord 0 z).const_add 1).add (hasFDerivAt_norm_sq_coord 1 z)).differentiableAt
    have hdinv : HasFDerivAt (fun x => ((denom1 x : ℂ)⁻¹))
        (Complex.ofRealCLM.comp ((-(denom1 z ^ 2)⁻¹) • fderiv ℝ denom1 z)) z := by
      have h1 := (hasDerivAt_inv (denom1_pos z).ne').hasFDerivAt.comp z hdden.hasFDerivAt
      have h2 : (ContinuousLinearMap.toSpanSingleton ℝ (-(denom1 z ^ 2)⁻¹)).comp
          (fderiv ℝ denom1 z) = (-(denom1 z ^ 2)⁻¹) • fderiv ℝ denom1 z := by
        ext u; simp; ring
      rw [h2] at h1
      have h3 := Complex.ofRealCLM.hasFDerivAt.comp z h1
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using h3
    have hprod : HasFDerivAt (fun x => liftVec 0 x i * star (liftVec 0 x j))
        (liftVec 0 z i • fderiv ℝ (fun x => star (liftVec 0 x j)) z +
          star (liftVec 0 z j) • fderiv ℝ (fun x => liftVec 0 x i) z) z :=
      hdi.hasFDerivAt.mul hdj.hasFDerivAt
    have hfull : HasFDerivAt (fun x => chartInvMat 0 x i j)
        (((denom1 z : ℂ)⁻¹) •
            (liftVec 0 z i • fderiv ℝ (fun x => star (liftVec 0 x j)) z +
              star (liftVec 0 z j) • fderiv ℝ (fun x => liftVec 0 x i) z) +
          (liftVec 0 z i * star (liftVec 0 z j)) •
            (Complex.ofRealCLM.comp ((-(denom1 z ^ 2)⁻¹) • fderiv ℝ denom1 z))) z :=
      hdinv.mul hprod
    rw [hfull.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      hDw_val, hDstar, hDdenom]
    have hw : ∀ r : Fin 3, liftVec 0 z r = (![1, z 0, z 1] : Fin 3 → ℂ) r := by
      intro r; fin_cases r <;> simp [liftVec]
    rw [hw i, hw j]
    have hd_ne : (denom1 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denom1_pos z).ne'
    push_cast; field_simp [hd_ne]; ring
  rw [potentialMetric_one_explicit]
  simp only [frobBilin, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    hderiv_entry, Fin.sum_univ_three]
  -- Pure polynomial identity in the real & imaginary parts of z 0, z 1, a 0, a 1, b 0, b 1
  have hDneR : denom1 z ≠ 0 := (denom1_pos z).ne'
  have hnorm0 : ‖z 0‖ ^ 2 = (z 0).re ^ 2 + (z 0).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnorm1 : ‖z 1‖ ^ 2 = (z 1).re ^ 2 + (z 1).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hDval : denom1 z = 1 + (z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 := by
    simp only [denom1, hnorm0, hnorm1]; ring
  rw [← Complex.ofReal_pow (denom1 z) 2,
      ← Complex.ofReal_pow ‖z 0‖ 2,
      ← Complex.ofReal_pow ‖z 1‖ 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    star_zero, star_one, mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero,
    star_sub, star_div₀, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im]
  field_simp [hDneR]
  rw [hDval, hnorm0, hnorm1]
  ring

def realBasis (r : Fin 4) : Coordinates :=
  match r with
  | 0 => e0
  | 1 => Complex.I • e0
  | 2 => e1
  | 3 => Complex.I • e1

def realCoordCLM (r : Fin 4) : Coordinates →L[ℝ] ℝ :=
  match r with
  | 0 => Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)
  | 1 => Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)
  | 2 => Complex.reCLM.comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)
  | 3 => Complex.imCLM.comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)

lemma coord_eq_sum_realBasis (a : Coordinates) :
    a = ∑ r : Fin 4, (realCoordCLM r a) • realBasis r := by
  rw [Fin.sum_univ_four]
  simp only [realCoordCLM, realBasis, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', (EuclideanSpace.coe_proj ℂ),
    Complex.reCLM_apply, Complex.imCLM_apply]
  have h := coord_decomp a
  simpa only [add_assoc] using h

lemma bilin_eq_sum_realBasis (B : Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) :
    B = ∑ r : Fin 4, ∑ s : Fin 4,
      (B (realBasis r) (realBasis s)) • ((realCoordCLM r).smulRight (realCoordCLM s)) := by
  ext a b
  conv_lhs => rw [coord_eq_sum_realBasis a, coord_eq_sum_realBasis b]
  simp only [Fin.sum_univ_four, map_add, map_smul,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

lemma contDiff_potentialMetric_one_apply (u v : Coordinates) :
    ContDiff ℝ ∞ (fun z : Coordinates => potentialMetric 1 z u v) := by
  have heq : (fun z : Coordinates => potentialMetric 1 z u v) =
      fun z =>
        ((denom1 z - ‖z 0‖ ^ 2) * (u 0 * star (v 0)).re +
         (denom1 z - ‖z 1‖ ^ 2) * (u 1 * star (v 1)).re -
         (star (z 0) * z 1 * (u 0 * star (v 1))).re -
         (star (z 1) * z 0 * (u 1 * star (v 0))).re) / (denom1 z) ^ 2 := by
    ext z
    rw [potentialMetric_one_explicit, ← Complex.ofReal_pow (denom1 z) 2, Complex.div_ofReal_re]
    congr 1
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.sub_re, Complex.add_re,
      Complex.re_ofReal_mul, mul_assoc]
  rw [heq]
  have hc0 : ContDiff ℝ ∞ (fun z : Coordinates => z 0) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : Coordinates →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hc1 : ContDiff ℝ ∞ (fun z : Coordinates => z 1) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2) : Coordinates →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hn0 : ContDiff ℝ ∞ (fun z : Coordinates => ‖z 0‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := ∞)).comp hc0
  have hn1 : ContDiff ℝ ∞ (fun z : Coordinates => ‖z 1‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := ∞)).comp hc1
  have hs0 : ContDiff ℝ ∞ (fun z : Coordinates => star (z 0)) :=
    Complex.conjCLE.contDiff.comp hc0
  have hs1 : ContDiff ℝ ∞ (fun z : Coordinates => star (z 1)) :=
    Complex.conjCLE.contDiff.comp hc1
  have ht1 : ContDiff ℝ ∞ (fun z : Coordinates => (denom1 z - ‖z 0‖ ^ 2) * (u 0 * star (v 0)).re) :=
    (contDiff_denom1.sub hn0).mul (contDiff_const : ContDiff ℝ ∞ (fun _ : Coordinates => (u 0 * star (v 0)).re))
  have ht2 : ContDiff ℝ ∞ (fun z : Coordinates => (denom1 z - ‖z 1‖ ^ 2) * (u 1 * star (v 1)).re) :=
    (contDiff_denom1.sub hn1).mul (contDiff_const : ContDiff ℝ ∞ (fun _ : Coordinates => (u 1 * star (v 1)).re))
  have ht3 : ContDiff ℝ ∞ (fun z : Coordinates => (star (z 0) * z 1 * (u 0 * star (v 1))).re) :=
    Complex.reCLM.contDiff.comp
      ((hs0.mul hc1).mul (contDiff_const : ContDiff ℝ ∞ (fun _ : Coordinates => u 0 * star (v 1))))
  have ht4 : ContDiff ℝ ∞ (fun z : Coordinates => (star (z 1) * z 0 * (u 1 * star (v 0))).re) :=
    Complex.reCLM.contDiff.comp
      ((hs1.mul hc0).mul (contDiff_const : ContDiff ℝ ∞ (fun _ : Coordinates => u 1 * star (v 0))))
  exact (((ht1.add ht2).sub ht3).sub ht4).div (contDiff_denom1.pow 2)
    fun z => (sq_pos_of_pos (denom1_pos z)).ne'

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
lemma contDiff_scaleBilin (V : Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun c : ℝ => c • V) := by
  have hlin : IsBoundedLinearMap ℝ (fun c : ℝ => c • V) :=
    IsLinearMap.with_bound
      ⟨fun a b => add_smul a b V, fun a b => mul_smul a b V⟩
      ‖V‖
      (fun c =>
        (c • V).opNorm_le_bound (mul_nonneg (norm_nonneg V) (norm_nonneg c)) fun x =>
          (c • V x).opNorm_le_bound
            (mul_nonneg (mul_nonneg (norm_nonneg V) (norm_nonneg c)) (norm_nonneg x)) fun y => by
            simp only [smul_apply, smul_eq_mul, norm_mul]
            calc ‖c‖ * ‖V x y‖
                ≤ ‖c‖ * (‖V‖ * ‖x‖ * ‖y‖) := by
                  gcongr; exact V.le_opNorm₂ x y
              _ = ‖V‖ * ‖c‖ * ‖x‖ * ‖y‖ := by ring)
  exact hlin.contDiff

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
def fsInner (p : CP2.{u}) :
    TangentSpace realModel p →L[ℝ] TangentSpace realModel p →L[ℝ] ℝ :=
  let L : Coordinates →L[ℝ] Mat3 := mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed p
  (frobBilin.bilinearComp L L :
    TangentSpace realModel p →L[ℝ] TangentSpace realModel p →L[ℝ] ℝ)

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
def fsMetric : SmoothMetric (M := CP2.{u}) where
  inner := fsInner
  symm p v w := frobBilin_symm _ _
  pos p v hv := by
    rcases cp2_chartAt_exists p with ⟨k, hk⟩
    have hmf_v : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed p v : Mat3) =
        fderiv ℝ (chartInvMat k) (chartAt Coordinates p p) v :=
      mfderiv_cp2Embed_apply p k hk v
    have heq : fsInner p v v = potentialMetric 1 (chartAt Coordinates p p) v v :=
      (congrArg₂ (fun x y : Mat3 => frobBilin x y) hmf_v hmf_v).trans
        (frobBilin_fderiv_chartInvMat k (chartAt Coordinates p p) v v)
    rw [heq]
    exact potentialMetric_pos zero_lt_one _ v hv
  isVonNBounded p := by
    rcases cp2_chartAt_exists p with ⟨k, hk⟩
    set z := chartAt Coordinates p p
    refine (NormedSpace.isVonNBounded_ball ℝ Coordinates (denom1 z)).subset ?_
    intro v hv
    have hmf_v : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed p v : Mat3) =
        fderiv ℝ (chartInvMat k) z v :=
      mfderiv_cp2Embed_apply p k hk v
    have heq : fsInner p v v = potentialMetric 1 z v v :=
      (congrArg₂ (fun x y : Mat3 => frobBilin x y) hmf_v hmf_v).trans
        (frobBilin_fderiv_chartInvMat k z v v)
    change fsInner p v v < 1 at hv
    rw [heq, potentialMetric_one_explicit] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have hlow : ‖v‖ ^ 2 / (denom1 z) ^ 2 ≤
        (((denom1 z - ‖z 0‖ ^ 2) * (v 0 * star (v 0)) +
          (denom1 z - ‖z 1‖ ^ 2) * (v 1 * star (v 1)) -
          (star (z 0) * z 1) * (v 0 * star (v 1)) -
          (star (z 1) * z 0) * (v 1 * star (v 0))) / ((denom1 z : ℂ) ^ 2)).re := by
      have hv_norm : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      have hnum : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤
          ((denom1 z - ‖z 0‖ ^ 2) * (v 0 * star (v 0)) +
            (denom1 z - ‖z 1‖ ^ 2) * (v 1 * star (v 1)) -
            (star (z 0) * z 1) * (v 0 * star (v 1)) -
            (star (z 1) * z 0) * (v 1 * star (v 0))).re := by
        have hcross : 0 ≤ ‖z 1 * v 0 - z 0 * v 1‖ ^ 2 := sq_nonneg _
        have hexp : ‖z 1 * v 0 - z 0 * v 1‖ ^ 2 =
            ‖z 1‖ ^ 2 * ‖v 0‖ ^ 2 + ‖z 0‖ ^ 2 * ‖v 1‖ ^ 2 -
              2 * ((star (z 0) * z 1) * (v 0 * star (v 1))).re := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        have hr : ((denom1 z - ‖z 0‖ ^ 2) * (v 0 * star (v 0)) +
            (denom1 z - ‖z 1‖ ^ 2) * (v 1 * star (v 1)) -
            (star (z 0) * z 1) * (v 0 * star (v 1)) -
            (star (z 1) * z 0) * (v 1 * star (v 0))).re =
            (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) + ‖z 1 * v 0 - z 0 * v 1‖ ^ 2 := by
          rw [hexp]
          simp only [← Complex.ofReal_pow, ← Complex.ofReal_sub,
            denom1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.sub_re, Complex.add_re,
            Complex.mul_re, Complex.mul_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        linarith
      rw [hv_norm, ← Complex.ofReal_pow (denom1 z) 2, Complex.div_ofReal_re]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg (denom1 z))
    have hlt : ‖v‖ ^ 2 < (denom1 z) ^ 2 := by
      have h1 : ‖v‖ ^ 2 / (denom1 z) ^ 2 < 1 := lt_of_le_of_lt hlow hv
      rwa [div_lt_one (sq_pos_of_pos (denom1_pos z))] at h1
    nlinarith [norm_nonneg v, denom1_pos z]
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    rcases cp2_chartAt_exists p with ⟨k, hk⟩
    let c := chartAt Coordinates p
    have hsmooth_chart : ContDiff ℝ ∞
        (fun z : Coordinates =>
          frobBilin.bilinearComp (fderiv ℝ (chartInvMat k) z) (fderiv ℝ (chartInvMat k) z)) := by
      have hfun : (fun z : Coordinates =>
          frobBilin.bilinearComp (fderiv ℝ (chartInvMat k) z) (fderiv ℝ (chartInvMat k) z)) =
          fun z => ∑ r : Fin 4, ∑ s : Fin 4,
            (potentialMetric 1 z (realBasis r) (realBasis s)) •
              ((realCoordCLM r).smulRight (realCoordCLM s)) := by
        funext z
        rw [bilin_eq_sum_realBasis (frobBilin.bilinearComp (fderiv ℝ (chartInvMat k) z)
          (fderiv ℝ (chartInvMat k) z))]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [ContinuousLinearMap.bilinearComp_apply, frobBilin_fderiv_chartInvMat]
      rw [hfun]
      exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
        (contDiff_scaleBilin ((realCoordCLM r).smulRight (realCoordCLM s))).comp
          (contDiff_potentialMetric_one_apply (realBasis r) (realBasis s))
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hcont_c : ContinuousAt c p := c.continuousAt (mem_chart_source _ _)
      have hcont_f : ContinuousAt (fun b : CP2.{u} =>
          frobBilin.bilinearComp (fderiv ℝ (chartInvMat k) (c b))
            (fderiv ℝ (chartInvMat k) (c b))) p :=
        hsmooth_chart.continuous.continuousAt.comp hcont_c
      refine hcont_f.congr ?_
      filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _)] with b hb
      have hw : c b ∈ c.target := c.map_source hb
      have hbeq : b = c.symm (c b) := (c.left_inv hb).symm
      generalize c b = w at hw hbeq ⊢
      rw [hbeq]
      clear hbeq hb b
      have hb : c.symm w ∈ c.source := c.map_target hw
      let e := trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p
      have hD : ∀ u : Coordinates,
          (trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ (c.symm w) u =
            mfderiv realModel realModel c.symm w u := by
        intro u
        have hbase : c.symm w ∈ e.baseSet := by
          change c.symm w ∈ (chartAt Coordinates p).source
          exact hb
        have hinv : (mfderiv realModel realModel c (c.symm w)).comp
            (mfderiv realModel realModel c.symm w) = ContinuousLinearMap.id ℝ Coordinates := by
          have h1 := mfderiv_comp w
            (mdifferentiableAt_atlas (I := realModel) (chart_mem_atlas Coordinates p) hb)
            (mdifferentiableAt_atlas_symm (I := realModel) (chart_mem_atlas Coordinates p) hw)
          have hev : (c ∘ c.symm) =ᶠ[𝓝 w] id := by
            filter_upwards [c.open_target.mem_nhds hw] with y hy
            exact c.right_inv hy
          rw [← h1, hev.mfderiv_eq, mfderiv_id]; rfl
        have hinv_u : mfderiv realModel realModel c (c.symm w)
            (mfderiv realModel realModel c.symm w u) = u :=
          congrFun (congrArg DFunLike.coe hinv) u
        have hclm : e.continuousLinearMapAt ℝ (c.symm w)
            (mfderiv realModel realModel c.symm w u) =
            mfderiv realModel realModel c (c.symm w)
              (mfderiv realModel realModel c.symm w u) := by
          rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hbase]
          have htc := mfderiv_chartAt_eq_tangentCoordChange (I := realModel) hb
          simp [e, TangentBundle.trivializationAt_apply, realModel, htc, c]; rfl
        have hsymm := e.symmL_continuousLinearMapAt (R := ℝ) hbase
          (mfderiv realModel realModel c.symm w u)
        change e.symmL ℝ (c.symm w) u = _
        rwa [hclm, hinv_u] at hsymm
      have hcomp : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed (c.symm w)).comp
          (mfderiv realModel realModel c.symm w) = fderiv ℝ (chartInvMat k) w := by
        have h1 := mfderiv_comp w
          (contMDiff_cp2Embed.mdifferentiable (by simp) (c.symm w))
          (mdifferentiableAt_atlas_symm (I := realModel) (chart_mem_atlas Coordinates p) hw)
        have heq : cp2Embed ∘ c.symm = chartInvMat k := by simp [c, hk]; rfl
        rw [heq, mfderiv_eq_fderiv] at h1
        exact h1.symm
      ext a d
      have hbase_dual : c.symm w ∈
          (trivializationAt (Coordinates →L[ℝ] ℝ)
            (fun x : CP2.{u} => TangentSpace realModel x →L[ℝ] ℝ) p).baseSet :=
        ⟨by change c.symm w ∈ (chartAt Coordinates p).source; exact hb, Set.mem_univ _⟩
      have hbase_triv : c.symm w ∈
          (trivializationAt ℝ (fun _ : CP2.{u} => ℝ) p).baseSet :=
        Set.mem_univ _
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply,
        Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase_dual,
        Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase_triv]
      let L_emb : Coordinates →L[ℝ] Mat3 := mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed (c.symm w)
      let L_symm : Coordinates →L[ℝ] Coordinates := mfderiv realModel realModel c.symm w
      have h1 : L_emb ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ
          (c.symm w) a) = fderiv ℝ (chartInvMat k) w a :=
        (congrArg L_emb (hD a : (_ : Coordinates) = L_symm a)).trans
          (congrFun (congrArg DFunLike.coe hcomp) a)
      have h2 : L_emb ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ
          (c.symm w) d) = fderiv ℝ (chartInvMat k) w d :=
        (congrArg L_emb (hD d : (_ : Coordinates) = L_symm d)).trans
          (congrFun (congrArg DFunLike.coe hcomp) d)
      have hval : fsInner (c.symm w)
          ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ (c.symm w) a)
          ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ (c.symm w) d) =
          frobBilin (fderiv ℝ (chartInvMat k) w a) (fderiv ℝ (chartInvMat k) w d) :=
        congrArg₂ (fun x y : Mat3 => frobBilin x y) h1 h2
      exact hval.symm
    · refine (hsmooth_chart.contDiffWithinAt (s := Set.range realModel)).congr_of_eventuallyEq_of_mem ?_
        (Set.mem_range_self _)
      filter_upwards [nhdsWithin_le_nhds
        (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))] with w hw
      have hb : c.symm w ∈ c.source := c.map_target hw
      let e := trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p
      have hD : ∀ u : Coordinates,
          (trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ (c.symm w) u =
            mfderiv realModel realModel c.symm w u := by
        intro u
        have hbase : c.symm w ∈ e.baseSet := by
          change c.symm w ∈ (chartAt Coordinates p).source
          exact hb
        have hinv : (mfderiv realModel realModel c (c.symm w)).comp
            (mfderiv realModel realModel c.symm w) = ContinuousLinearMap.id ℝ Coordinates := by
          have h1 := mfderiv_comp w
            (mdifferentiableAt_atlas (I := realModel) (chart_mem_atlas Coordinates p) hb)
            (mdifferentiableAt_atlas_symm (I := realModel) (chart_mem_atlas Coordinates p) hw)
          have hev : (c ∘ c.symm) =ᶠ[𝓝 w] id := by
            filter_upwards [c.open_target.mem_nhds hw] with y hy
            exact c.right_inv hy
          rw [← h1, hev.mfderiv_eq, mfderiv_id]; rfl
        have hinv_u : mfderiv realModel realModel c (c.symm w)
            (mfderiv realModel realModel c.symm w u) = u :=
          congrFun (congrArg DFunLike.coe hinv) u
        have hclm : e.continuousLinearMapAt ℝ (c.symm w)
            (mfderiv realModel realModel c.symm w u) =
            mfderiv realModel realModel c (c.symm w)
              (mfderiv realModel realModel c.symm w u) := by
          rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hbase]
          have htc := mfderiv_chartAt_eq_tangentCoordChange (I := realModel) hb
          simp [e, TangentBundle.trivializationAt_apply, realModel, htc, c]; rfl
        have hsymm := e.symmL_continuousLinearMapAt (R := ℝ) hbase
          (mfderiv realModel realModel c.symm w u)
        change e.symmL ℝ (c.symm w) u = _
        rwa [hclm, hinv_u] at hsymm
      have hcomp : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed (c.symm w)).comp
          (mfderiv realModel realModel c.symm w) = fderiv ℝ (chartInvMat k) w := by
        have h1 := mfderiv_comp w
          (contMDiff_cp2Embed.mdifferentiable (by simp) (c.symm w))
          (mdifferentiableAt_atlas_symm (I := realModel) (chart_mem_atlas Coordinates p) hw)
        have heq : cp2Embed ∘ c.symm = chartInvMat k := by simp [c, hk]; rfl
        rw [heq, mfderiv_eq_fderiv] at h1
        exact h1.symm
      ext a d
      have hbase_dual : c.symm w ∈
          (trivializationAt (Coordinates →L[ℝ] ℝ)
            (fun x : CP2.{u} => TangentSpace realModel x →L[ℝ] ℝ) p).baseSet :=
        ⟨by change c.symm w ∈ (chartAt Coordinates p).source; exact hb, Set.mem_univ _⟩
      have hbase_triv : c.symm w ∈
          (trivializationAt ℝ (fun _ : CP2.{u} => ℝ) p).baseSet :=
        Set.mem_univ _
      simp only [Function.comp_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        realModel, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
      change ((trivializationAt (Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)
        (fun x : CP2.{u} => TangentSpace realModel x →L[ℝ] TangentSpace realModel x →L[ℝ] ℝ) p)
        ⟨c.symm w, fsInner (c.symm w)⟩).2 a d =
        frobBilin (fderiv ℝ (chartInvMat k) w a) (fderiv ℝ (chartInvMat k) w d)
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply,
        Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase_dual,
        Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase_triv]
      let L_emb : Coordinates →L[ℝ] Mat3 := mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed (c.symm w)
      let L_symm : Coordinates →L[ℝ] Coordinates := mfderiv realModel realModel c.symm w
      have h1 : L_emb ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ
          (c.symm w) a) = fderiv ℝ (chartInvMat k) w a :=
        (congrArg L_emb (hD a : (_ : Coordinates) = L_symm a)).trans
          (congrFun (congrArg DFunLike.coe hcomp) a)
      have h2 : L_emb ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ
          (c.symm w) d) = fderiv ℝ (chartInvMat k) w d :=
        (congrArg L_emb (hD d : (_ : Coordinates) = L_symm d)).trans
          (congrFun (congrArg DFunLike.coe hcomp) d)
      have hval : fsInner (c.symm w)
          ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ (c.symm w) a)
          ((trivializationAt Coordinates (TangentSpace realModel (M := CP2.{u})) p).symmL ℝ (c.symm w) d) =
          frobBilin (fderiv ℝ (chartInvMat k) w a) (fderiv ℝ (chartInvMat k) w d) :=
        congrArg₂ (fun x y : Mat3 => frobBilin x y) h1 h2
      exact hval
  
lemma metricInChart_fsMetric (p : CP2.{u}) (z a b : Coordinates) :
    metricInChart fsMetric p z a b = potentialMetric 1 z a b := by
  rcases cp2_chartAt_exists p with ⟨k, hk⟩
  have hcomp : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed ((chartAt Coordinates p).symm z)).comp
      (mfderiv realModel realModel (chartAt Coordinates p).symm z) =
      fderiv ℝ (chartInvMat k) z := by
    have h1 := mfderiv_comp z
      (contMDiff_cp2Embed.mdifferentiable (by simp) ((chartAt Coordinates p).symm z))
      (mdifferentiableAt_atlas_symm (I := realModel) (chart_mem_atlas Coordinates p) (by rw [hk]; exact Set.mem_univ z))
    have heq : cp2Embed ∘ (chartAt Coordinates p).symm = chartInvMat k := by rw [hk]; rfl
    rw [heq, mfderiv_eq_fderiv] at h1
    exact h1.symm
  have hca : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed ((chartAt Coordinates p).symm z)
      (mfderiv realModel realModel (chartAt Coordinates p).symm z a) : Mat3) =
      fderiv ℝ (chartInvMat k) z a :=
    congrFun (congrArg DFunLike.coe hcomp) a
  have hcb : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed ((chartAt Coordinates p).symm z)
      (mfderiv realModel realModel (chartAt Coordinates p).symm z b) : Mat3) =
      fderiv ℝ (chartInvMat k) z b :=
    congrFun (congrArg DFunLike.coe hcomp) b
  exact (congrArg₂ (fun x y : Mat3 => frobBilin x y) hca hcb).trans
    (frobBilin_fderiv_chartInvMat k z a b)

lemma isKahler_fsMetric : IsKahler fsMetric := by
  intro p z _ a b c
  constructor
  · rw [metricInChart_fsMetric, metricInChart_fsMetric]
    unfold potentialMetric
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  · -- dω = 0 for Fubini-Study metric
    have hkf : ∀ u v : Coordinates,
        (fun t => kahlerForm fsMetric p t u v) =
          fun t => potentialMetric 1 t (Complex.I • u) v := by
      intro u v; ext t; exact metricInChart_fsMetric p t (Complex.I • u) v
    rw [hkf b c, hkf c a, hkf a b]
    -- Compute fderiv of potentialMetric 1 t (I • u) v along w using explicit formula
    have hderiv_kf : ∀ u v w : Coordinates,
        fderiv ℝ (fun t => potentialMetric 1 t (Complex.I • u) v) z w =
          let D := denom1 z
          let dD := 2 * (w 0 * star (z 0)).re + 2 * (w 1 * star (z 1)).re
          let num (t : Coordinates) : ℂ :=
            (denom1 t - ‖t 0‖ ^ 2) * (Complex.I * u 0 * star (v 0)) +
            (denom1 t - ‖t 1‖ ^ 2) * (Complex.I * u 1 * star (v 1)) -
            (star (t 0) * t 1) * (Complex.I * u 0 * star (v 1)) -
            (star (t 1) * t 0) * (Complex.I * u 1 * star (v 0))
          let dnum : ℂ :=
            (2 * (w 1 * star (z 1)).re : ℝ) * (Complex.I * u 0 * star (v 0)) +
            (2 * (w 0 * star (z 0)).re : ℝ) * (Complex.I * u 1 * star (v 1)) -
            (star (w 0) * z 1 + star (z 0) * w 1) * (Complex.I * u 0 * star (v 1)) -
            (star (w 1) * z 0 + star (z 1) * w 0) * (Complex.I * u 1 * star (v 0))
          (dnum.re * D - 2 * dD * (num z).re) / D ^ 3 := by
      intro u v w
      have hfun : (fun t => potentialMetric 1 t (Complex.I • u) v) =
          fun t =>
            (((1 + ‖t 1‖ ^ 2 : ℝ) : ℂ) * (Complex.I * u 0 * star (v 0)) +
             ((1 + ‖t 0‖ ^ 2 : ℝ) : ℂ) * (Complex.I * u 1 * star (v 1)) -
             (star (t 0) * t 1) * (Complex.I * u 0 * star (v 1)) -
             (star (t 1) * t 0) * (Complex.I * u 1 * star (v 0))).re / (denom1 t) ^ 2 := by
        ext t
        rw [potentialMetric_one_explicit, ← Complex.ofReal_pow (denom1 t) 2, Complex.div_ofReal_re]
        congr 2
        have h1 : (denom1 t : ℂ) - (‖t 0‖ : ℂ) ^ 2 = ((1 + ‖t 1‖ ^ 2 : ℝ) : ℂ) := by
          simp [denom1]; ring
        have h2 : (denom1 t : ℂ) - (‖t 1‖ : ℂ) ^ 2 = ((1 + ‖t 0‖ ^ 2 : ℝ) : ℂ) := by
          simp [denom1]
        rw [h1, h2]
        simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
      rw [hfun]
      set c00 := Complex.I * u 0 * star (v 0)
      set c11 := Complex.I * u 1 * star (v 1)
      set c01 := Complex.I * u 0 * star (v 1)
      set c10 := Complex.I * u 1 * star (v 0)
      let N : Coordinates → ℝ := fun t =>
        (((1 + ‖t 1‖ ^ 2 : ℝ) : ℂ) * c00 +
         ((1 + ‖t 0‖ ^ 2 : ℝ) : ℂ) * c11 -
         (star (t 0) * t 1) * c01 -
         (star (t 1) * t 0) * c10).re
      have hN_deriv : fderiv ℝ N z w =
          (((2 * (w 1 * star (z 1)).re : ℝ) : ℂ) * c00 +
           ((2 * (w 0 * star (z 0)).re : ℝ) : ℂ) * c11 -
           (star (w 0) * z 1 + star (z 0) * w 1) * c01 -
           (star (w 1) * z 0 + star (z 1) * w 0) * c10).re := by
        have hN_eq : N = fun t =>
            (1 + ‖t 1‖ ^ 2) * c00.re + (1 + ‖t 0‖ ^ 2) * c11.re -
              (star (t 0) * t 1 * c01).re - (star (t 1) * t 0 * c10).re := by
          ext t; simp only [N, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
        have hd0 := hasFDerivAt_norm_sq_coord 0 z
        have hd1 := hasFDerivAt_norm_sq_coord 1 z
        have hc0 := hasFDerivAt_coord 0 z
        have hc1 := hasFDerivAt_coord 1 z
        have hs0 := Complex.conjCLE.hasFDerivAt.comp z hc0
        have hs1 := Complex.conjCLE.hasFDerivAt.comp z hc1
        have ht1 := ((hd1.const_add 1).mul_const c00.re)
        have ht2 := ((hd0.const_add 1).mul_const c11.re)
        have ht3 := Complex.reCLM.hasFDerivAt.comp z ((hs0.mul hc1).mul_const c01)
        have ht4 := Complex.reCLM.hasFDerivAt.comp z ((hs1.mul hc0).mul_const c10)
        have hN_fd : HasFDerivAt
            (fun t => (1 + ‖t 1‖ ^ 2) * c00.re + (1 + ‖t 0‖ ^ 2) * c11.re -
              (star (t 0) * t 1 * c01).re - (star (t 1) * t 0 * c10).re) _ z :=
          ((ht1.add ht2).sub ht3).sub ht4
        rw [hN_eq, hN_fd.fderiv]
        simp [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
          Complex.inner, nsmul_eq_mul, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.sub_re]
        ring
      have hN_diff : DifferentiableAt ℝ N z := by
        have hN_eq : N = fun t =>
            (1 + ‖t 1‖ ^ 2) * c00.re + (1 + ‖t 0‖ ^ 2) * c11.re -
              (star (t 0) * t 1 * c01).re - (star (t 1) * t 0 * c10).re := by
          ext t; simp only [N, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
        rw [hN_eq]
        have hd0 := (hasFDerivAt_norm_sq_coord 0 z).differentiableAt
        have hd1 := (hasFDerivAt_norm_sq_coord 1 z).differentiableAt
        have hc0 := (hasFDerivAt_coord 0 z).differentiableAt
        have hc1 := (hasFDerivAt_coord 1 z).differentiableAt
        have hs0 := Complex.conjCLE.differentiableAt.comp z hc0
        have hs1 := Complex.conjCLE.differentiableAt.comp z hc1
        exact (((((differentiableAt_const 1).add hd1).mul_const c00.re).add
          (((differentiableAt_const 1).add hd0).mul_const c11.re)).sub
          (Complex.reCLM.differentiableAt.comp z ((hs0.mul hc1).mul_const c01))).sub
          (Complex.reCLM.differentiableAt.comp z ((hs1.mul hc0).mul_const c10))
      have hD_diff : DifferentiableAt ℝ denom1 z :=
        (((hasFDerivAt_norm_sq_coord 0 z).const_add 1).add (hasFDerivAt_norm_sq_coord 1 z)).differentiableAt
      have hD_deriv : fderiv ℝ denom1 z w =
          2 * (w 0 * star (z 0)).re + 2 * (w 1 * star (z 1)).re := by
        have h1 : HasFDerivAt denom1
            (2 • (innerSL ℝ (z 0)).comp ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ) +
              2 • (innerSL ℝ (z 1)).comp ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)) z :=
          ((hasFDerivAt_norm_sq_coord 0 z).const_add 1).add (hasFDerivAt_norm_sq_coord 1 z)
        rw [h1.fderiv]
        simp [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
          Complex.inner, nsmul_eq_mul]; ring
      have hD2_deriv : HasFDerivAt (fun t => (denom1 t) ^ 2)
          ((2 * denom1 z) • fderiv ℝ denom1 z) z := by
        have h1 := (hasDerivAt_pow 2 (denom1 z)).hasFDerivAt.comp z hD_diff.hasFDerivAt
        have heq1 : (ContinuousLinearMap.toSpanSingleton ℝ (((2 : ℕ) : ℝ) * denom1 z ^ (2 - 1))).comp
            (fderiv ℝ denom1 z) = (2 * denom1 z) • fderiv ℝ denom1 z := by
          ext u; simp; ring
        rwa [heq1] at h1
      have hD2_inv : HasFDerivAt (fun t => ((denom1 t) ^ 2)⁻¹)
          ((-((denom1 z ^ 2) ^ 2)⁻¹) • ((2 * denom1 z) • fderiv ℝ denom1 z)) z := by
        have h1 := (hasDerivAt_inv (sq_pos_of_pos (denom1_pos z)).ne').hasFDerivAt.comp z hD2_deriv
        have heq2 : (ContinuousLinearMap.toSpanSingleton ℝ (-((denom1 z ^ 2) ^ 2)⁻¹)).comp
            ((2 * denom1 z) • fderiv ℝ denom1 z) =
            (-((denom1 z ^ 2) ^ 2)⁻¹) • ((2 * denom1 z) • fderiv ℝ denom1 z) := by
          ext u; simp; ring
        rwa [heq2] at h1
      have hdiv : HasFDerivAt (fun t => N t * ((denom1 t) ^ 2)⁻¹)
          (N z • ((-((denom1 z ^ 2) ^ 2)⁻¹) • ((2 * denom1 z) • fderiv ℝ denom1 z)) +
            ((denom1 z) ^ 2)⁻¹ • fderiv ℝ N z) z :=
        hN_diff.hasFDerivAt.mul hD2_inv
      have hdiv_eq : (fun t => N t / (denom1 t) ^ 2) = fun t => N t * ((denom1 t) ^ 2)⁻¹ := by
        ext t; exact div_eq_mul_inv _ _
      change fderiv ℝ (fun t => N t / (denom1 t) ^ 2) z w = _
      rw [hdiv_eq, hdiv.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        hN_deriv, hD_deriv]
      have hDne : denom1 z ≠ 0 := (denom1_pos z).ne'
      have hNz : N z =
          ((denom1 z - ‖z 0‖ ^ 2) * c00 + (denom1 z - ‖z 1‖ ^ 2) * c11 -
            star (z 0) * z 1 * c01 - star (z 1) * z 0 * c10).re := by
        have h11 : ((1 + ‖z 1‖ ^ 2 : ℝ) : ℂ) = (denom1 z : ℂ) - (‖z 0‖ : ℂ) ^ 2 := by
          simp [denom1]; ring
        have h00 : ((1 + ‖z 0‖ ^ 2 : ℝ) : ℂ) = (denom1 z : ℂ) - (‖z 1‖ : ℂ) ^ 2 := by
          simp [denom1]
        simp only [N, h11, h00]
      rw [hNz]
      field_simp [hDne]; ring
    rw [hderiv_kf b c a, hderiv_kf c a b, hderiv_kf a b c]
    have hDne : denom1 z ≠ 0 := (denom1_pos z).ne'
    have hnorm0 : ‖z 0‖ ^ 2 = (z 0).re ^ 2 + (z 0).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm1 : ‖z 1‖ ^ 2 = (z 1).re ^ 2 + (z 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hDval : denom1 z = 1 + (z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 := by
      simp only [denom1, hnorm0, hnorm1]; ring
    field_simp [hDne]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [hDval, hnorm0, hnorm1]
    ring

lemma fsMetric_isComplete : IsComplete fsMetric.{u} := by
  let : RiemannianBundle (TangentSpace realModel (M := CP2.{u})) := ⟨fsMetric.{u}.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle Coordinates (TangentSpace realModel (M := CP2.{u})) :=
    ⟨fsMetric.{u}.inner, fsMetric.{u}.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace CP2.{u} := EMetricSpace.ofRiemannianMetric realModel CP2.{u}
  exact complete_of_compact

lemma cp2Chart0_symm_isSmoothEmbedding :
    IsSmoothEmbedding complexModel complexModel ω (cp2Chart.{u} 0).symm := by
  refine ⟨?_, ((cp2Chart.{u} 0).symm.isOpenEmbedding rfl).isEmbedding⟩
  refine ⟨PUnit.{1}, inferInstance, inferInstance, fun z => ?_⟩
  refine IsImmersionAtOfComplement.mk_of_charts (.prodUnique ℂ Coordinates PUnit.{1})
    (OpenPartialHomeomorph.refl Coordinates) (cp2Chart.{u} 0)
    (Set.mem_univ z) ((cp2Chart.{u} 0).map_target (Set.mem_univ z))
    (StructureGroupoid.id_mem_maximalAtlas _)
    (StructureGroupoid.subset_maximalAtlas _
      (by change cp2Chart.{u} 0 ∈ ({cp2Chart.{u} 0, cp2Chart.{u} 1, cp2Chart.{u} 2} : Set _); simp))
    (fun y _ => (cp2Chart.{u} 0).map_target (Set.mem_univ y)) ?_
  intro x _
  change (cp2Chart.{u} 0) ((cp2Chart.{u} 0).symm x) = x
  exact (cp2Chart.{u} 0).right_inv (Set.mem_univ x)

lemma cp2Chart0_symm_isOpen_range : IsOpen (Set.range (cp2Chart.{u} 0).symm) := by
  have hrange : Set.range (cp2Chart.{u} 0).symm = (cp2Chart.{u} 0).source := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩; exact (cp2Chart.{u} 0).map_target (Set.mem_univ z)
    · intro hp; exact ⟨cp2Chart.{u} 0 p, (cp2Chart.{u} 0).left_inv hp⟩
  rw [hrange]
  exact (cp2Chart.{u} 0).open_source

lemma cp2Chart0_symm_denseRange : DenseRange (cp2Chart.{u} 0).symm := by
  have hrange : Set.range (cp2Chart.{u} 0).symm = (cp2Chart.{u} 0).source := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩; exact (cp2Chart.{u} 0).map_target (Set.mem_univ z)
    · intro hp; exact ⟨cp2Chart.{u} 0 p, (cp2Chart.{u} 0).left_inv hp⟩
  rw [DenseRange, hrange]
  intro p
  let P : Mat3 := p.down.val
  rcases p.down.property with ⟨v, hv_sum, hP⟩
  by_cases hv0 : v 0 ≠ 0
  · exact subset_closure (by simp [cp2Chart, hP 0 0, hv0])
  · rw [not_not] at hv0
    let eps : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let s : ℕ → ℝ := fun n => Real.sqrt (1 + (eps n) ^ 2)
    let wn : ℕ → Fin 3 → ℂ := fun n i =>
      ((s n : ℂ)⁻¹) * (if i = 0 then (eps n : ℂ) else v i)
    have hs_pos : ∀ n, 0 < s n := fun n => Real.sqrt_pos.mpr (by positivity)
    have hs_sq : ∀ n, (s n) ^ 2 = 1 + (eps n) ^ 2 := fun n => Real.sq_sqrt (by positivity)
    have hwn_sum : ∀ n, (∑ i : Fin 3, ‖wn n i‖ ^ 2) = 1 := by
      intro n
      have hv12 : ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 = 1 := by
        simpa [Fin.sum_univ_three, hv0] using hv_sum
      have h1 : (∑ i : Fin 3, ‖wn n i‖ ^ 2) =
          (s n ^ 2)⁻¹ * ((eps n) ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
        simp only [Fin.sum_univ_three, wn, ↓reduceIte, Fin.isValue, one_ne_zero,
          show (2 : Fin 3) ≠ 0 by decide, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hs_pos n).le, Real.norm_of_nonneg (by positivity : 0 ≤ eps n),
          mul_pow, inv_pow]
        ring
      rw [h1, show (eps n) ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 = 1 + (eps n) ^ 2 by linarith [hv12], ← hs_sq n]
      exact inv_mul_cancel₀ (sq_pos_of_pos (hs_pos n)).ne'
    let pn : ℕ → CP2.{u} := fun n =>
      ULift.up.{u} ⟨fun i j => wn n i * star (wn n j), ⟨wn n, hwn_sum n, fun _ _ => rfl⟩⟩
    have hpn_mem : ∀ n, pn n ∈ (cp2Chart.{u} 0).source := by
      intro n
      change wn n 0 * star (wn n 0) ≠ 0
      have heps_ne : (eps n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hs_ne : ((s n : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos n).ne')
      have hw0 : wn n 0 ≠ 0 := by simp [wn, hs_ne, heps_ne]
      exact mul_ne_zero hw0 (star_ne_zero.mpr hw0)
    have heps_lim : Tendsto eps atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hs_lim : Tendsto s atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => 1 + (eps n) ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
          (heps_lim.pow 2)
      have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
      rw [Real.sqrt_one] at h2
      exact h2
    have hwn_lim : ∀ i : Fin 3, Tendsto (fun n => wn n i) atTop (𝓝 (v i)) := by
      intro i
      have hinv_s : Tendsto (fun n => ((s n : ℂ)⁻¹)) atTop (𝓝 1) := by
        have h1 := (Complex.continuous_ofReal.tendsto 1).comp hs_lim
        simpa using h1.inv₀ one_ne_zero
      by_cases hi0 : i = 0
      · subst hi0
        simp only [wn, ↓reduceIte, hv0]
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp heps_lim
        simpa using hinv_s.mul h2
      · simp only [wn, hi0, ↓reduceIte]
        simpa using hinv_s.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => v i) atTop (𝓝 (v i)))
    have hpn_lim : Tendsto pn atTop (𝓝 p) := by
      have hp_eq : p = ULift.up.{u} ⟨P, ⟨v, hv_sum, hP⟩⟩ := by
        apply ULift.ext; apply Subtype.ext; rfl
      rw [hp_eq]
      have hmat : Tendsto (fun n => (pn n).down.val) atTop (𝓝 P) := by
        rw [tendsto_pi_nhds]; intro i
        rw [tendsto_pi_nhds]; intro j
        rw [show P i j = v i * star (v j) from hP i j]
        simpa [pn] using (hwn_lim i).mul ((continuous_star.tendsto _).comp (hwn_lim j))
      have hsub : Tendsto (fun n => (pn n).down) atTop (𝓝 ⟨P, ⟨v, hv_sum, hP⟩⟩) :=
        tendsto_subtype_rng.mpr hmat
      exact (continuous_uliftUp : Continuous (ULift.up.{u} : {Q : Mat3 // Q ∈ cp2Set} → CP2.{u})).continuousAt.tendsto.comp hsub
    exact mem_closure_of_tendsto hpn_lim (Filter.Eventually.of_forall hpn_mem)

lemma cp2Chart0_symm_pullback (z a b : Coordinates) :
    let D := mfderiv realModel realModel (cp2Chart.{u} 0).symm z
    fsMetric.{u}.inner ((cp2Chart.{u} 0).symm z) (D a) (D b) = potentialMetric 1 z a b := by
  have hcomp : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed.{u} ((cp2Chart.{u} 0).symm z)).comp
      (mfderiv realModel realModel (cp2Chart.{u} 0).symm z) =
      fderiv ℝ (chartInvMat 0) z := by
    have h1 := mfderiv_comp z
      (contMDiff_cp2Embed.{u}.mdifferentiable (by simp) ((cp2Chart.{u} 0).symm z))
      (mdifferentiableAt_atlas_symm (I := realModel)
        (by change cp2Chart.{u} 0 ∈ ({cp2Chart.{u} 0, cp2Chart.{u} 1, cp2Chart.{u} 2} : Set _); simp)
        (Set.mem_univ z))
    have heq : cp2Embed.{u} ∘ (cp2Chart.{u} 0).symm = chartInvMat 0 := rfl
    rw [heq, mfderiv_eq_fderiv] at h1
    exact h1.symm
  have hca : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed.{u} ((cp2Chart.{u} 0).symm z)
      (mfderiv realModel realModel (cp2Chart.{u} 0).symm z a) : Mat3) =
      fderiv ℝ (chartInvMat 0) z a :=
    congrFun (congrArg DFunLike.coe hcomp) a
  have hcb : (mfderiv realModel 𝓘(ℝ, Mat3) cp2Embed.{u} ((cp2Chart.{u} 0).symm z)
      (mfderiv realModel realModel (cp2Chart.{u} 0).symm z b) : Mat3) =
      fderiv ℝ (chartInvMat 0) z b :=
    congrFun (congrArg DFunLike.coe hcomp) b
  exact (congrArg₂ (fun x y : Mat3 => frobBilin x y) hca hcb).trans
    (frobBilin_fderiv_chartInvMat 0 z a b)

lemma direction_mpr : AdmitsCompleteExtension.{u} 1 :=
  ⟨CP2.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fsMetric.{u}, (cp2Chart.{u} 0).symm,
    isKahler_fsMetric.{u}, fsMetric_isComplete.{u},
    cp2Chart0_symm_isSmoothEmbedding.{u}, cp2Chart0_symm_isOpen_range.{u},
    cp2Chart0_symm_denseRange.{u}, cp2Chart0_symm_pullback.{u}⟩

end

end OMA.P_mo_366636

theorem OMA.solution : type_of% @OMA.S_mo_366636.main := by
  intro μ hμ
  constructor
  · exact OMA.P_mo_366636.direction_mp hμ
  · rintro rfl
    exact OMA.P_mo_366636.direction_mpr
