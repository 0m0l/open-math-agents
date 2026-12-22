import OMAReductions.R_wp_selberg_s_1_4_conjecture_R2
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

namespace RoelckeProof

open MeasureTheory Filter Topology Complex
open scoped ContDiff MatrixGroups UpperHalfPlane Pointwise

/-! ### Section 1: Partial derivatives, Laplacian, and conformal invariance -/

noncomputable def px (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z 1
noncomputable def py (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z Complex.I
noncomputable def pxx (u : ℂ → ℝ) (z : ℂ) : ℝ := iteratedFDeriv ℝ 2 u z ![1, 1]
noncomputable def pyy (u : ℂ → ℝ) (z : ℂ) : ℝ := iteratedFDeriv ℝ 2 u z ![Complex.I, Complex.I]
noncomputable def hypGradSq (u : ℂ → ℝ) (z : ℂ) : ℝ := z.im ^ 2 * (px u z ^ 2 + py u z ^ 2)
noncomputable def hypLap (u : ℂ → ℝ) (z : ℂ) : ℝ := z.im ^ 2 * Laplacian.laplacian u z

lemma laplacian_eq_pxx_add_pyy (u : ℂ → ℝ) (z : ℂ) :
    Laplacian.laplacian u z = pxx u z + pyy u z :=
  congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane u) z

lemma clm_comp_iteratedFDeriv_two {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) (v₁ v₂ : E) :
    iteratedFDeriv ℝ 2 (L ∘ f) z ![v₁, v₂] = L (iteratedFDeriv ℝ 2 f z ![v₁, v₂]) := by
  have hdiff_ev : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ f ζ := by
    have h1 : ContDiffAt ℝ 1 f z := hf.of_le (by norm_num)
    exact (h1.eventually (by norm_num)).mono fun ζ hζ => hζ.differentiableAt (by norm_num)
  have hfd_ev : ∀ᶠ ζ in 𝓝 z, fderiv ℝ (L ∘ f) ζ = L.comp (fderiv ℝ f ζ) :=
    hdiff_ev.mono fun ζ hζ => (L.hasFDerivAt.comp ζ hζ.hasFDerivAt).fderiv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  have hpost : HasFDerivAt (fun ζ => L.comp (fderiv ℝ f ζ))
      ((ContinuousLinearMap.compL ℝ E F G L).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp z hfd_diff.hasFDerivAt
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    Filter.EventuallyEq.fderiv_eq hfd_ev, hpost.fderiv]
  simp

lemma re_laplacian_eq {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian (fun w => (f w).re) z = (Laplacian.laplacian f z).re := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane (fun w => (f w).re)) z,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) z, Complex.add_re]
  change iteratedFDeriv ℝ 2 (Complex.reCLM ∘ f) z ![1, 1] +
      iteratedFDeriv ℝ 2 (Complex.reCLM ∘ f) z ![Complex.I, Complex.I] = _
  rw [clm_comp_iteratedFDeriv_two Complex.reCLM hf 1 1,
    clm_comp_iteratedFDeriv_two Complex.reCLM hf Complex.I Complex.I]
  rfl

lemma im_laplacian_eq {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian (fun w => (f w).im) z = (Laplacian.laplacian f z).im := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane (fun w => (f w).im)) z,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) z, Complex.add_im]
  change iteratedFDeriv ℝ 2 (Complex.imCLM ∘ f) z ![1, 1] +
      iteratedFDeriv ℝ 2 (Complex.imCLM ∘ f) z ![Complex.I, Complex.I] = _
  rw [clm_comp_iteratedFDeriv_two Complex.imCLM hf 1 1,
    clm_comp_iteratedFDeriv_two Complex.imCLM hf Complex.I Complex.I]
  rfl

lemma hasDerivAt_re_slice {u : ℂ → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ => u ((t : ℂ) + (y : ℂ) * Complex.I))
      (px u ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  exact hu.hasFDerivAt.comp_hasDerivAt x hpath

lemma hasDerivAt_im_slice {u : ℂ → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ => u ((x : ℂ) + (t : ℂ) * Complex.I))
      (py u ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
  have hpath : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  exact hu.hasFDerivAt.comp_hasDerivAt y hpath

lemma hasDerivAt_px_re_slice {u : ℂ → ℝ} {x y : ℝ}
    (hu : ContDiffAt ℝ 2 u ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ => px u ((t : ℂ) + (y : ℂ) * Complex.I))
      (pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (hu.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  have hpx_fd : HasFDerivAt (px u)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp
        (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * Complex.I)))
      ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp _ hfd.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  have hcomp := hpx_fd.comp_hasDerivAt x hpath
  have heq : ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp
      (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * Complex.I))) 1 =
      pxx u ((x : ℂ) + (y : ℂ) * Complex.I) := by
    rw [pxx, iteratedFDeriv_two_apply]
    rfl
  rw [heq] at hcomp
  exact hcomp

lemma hasDerivAt_py_im_slice {u : ℂ → ℝ} {x y : ℝ}
    (hu : ContDiffAt ℝ 2 u ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ => py u ((x : ℂ) + (t : ℂ) * Complex.I))
      (pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (hu.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  have hpy_fd : HasFDerivAt (py u)
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp
        (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * Complex.I)))
      ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp _ hfd.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  have hcomp := hpy_fd.comp_hasDerivAt y hpath
  have heq : ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp
      (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * Complex.I))) Complex.I =
      pyy u ((x : ℂ) + (y : ℂ) * Complex.I) := by
    rw [pyy, iteratedFDeriv_two_apply]
    rfl
  rw [heq] at hcomp
  exact hcomp

/-- Conformal invariance of gradient squared under holomorphic map `φ : ℂ → ℂ`. -/
lemma gradSq_comp_holomorphic {h : ℂ → ℝ} {φ : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℝ h (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    px (h ∘ φ) z ^ 2 + py (h ∘ φ) z ^ 2 =
      ‖deriv φ z‖ ^ 2 * (px h (φ z) ^ 2 + py h (φ z) ^ 2) := by
  have hφR : HasFDerivAt φ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ z)).restrictScalars ℝ) z :=
    hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp : fderiv ℝ (h ∘ φ) z =
      (fderiv ℝ h (φ z)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ z)).restrictScalars ℝ) :=
    (hh.hasFDerivAt.comp z hφR).fderiv
  set w : ℂ := deriv φ z
  have hw_decomp : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  have hiw_decomp : Complex.I * w = (-w.im) • (1 : ℂ) + w.re • Complex.I := by
    apply Complex.ext <;> simp
  have h1 : px (h ∘ φ) z = w.re * px h (φ z) + w.im * py h (φ z) := by
    have hev : px (h ∘ φ) z = fderiv ℝ h (φ z) w := by
      simp [px, hcomp]
    rw [hev]
    conv_lhs => rw [hw_decomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have h2 : py (h ∘ φ) z = -w.im * px h (φ z) + w.re * py h (φ z) := by
    have hev : py (h ∘ φ) z = fderiv ℝ h (φ z) (Complex.I * w) := by
      simp [py, hcomp]
    rw [hev]
    conv_lhs => rw [hiw_decomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Conformal invariance of Laplacian under holomorphic map `φ : ℂ → ℂ`. -/
lemma laplacian_comp_holomorphic {h : ℂ → ℝ} {φ : ℂ → ℂ} {z : ℂ}
    (hh : ContDiffAt ℝ 2 h (φ z)) (hφ : ContDiffAt ℂ 2 φ z) :
    Laplacian.laplacian (h ∘ φ) z = ‖deriv φ z‖ ^ 2 * Laplacian.laplacian h (φ z) := by
  have hφ_diff : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℂ φ ζ := by
    have h1 : ContDiffAt ℂ 1 φ z := hφ.of_le (by norm_num)
    exact (h1.eventually (by norm_num)).mono fun ζ hζ => hζ.differentiableAt (by norm_num)
  have hh_diff : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ h (φ ζ) := by
    have h1 : ContDiffAt ℝ 1 h (φ z) := hh.of_le (by norm_num)
    exact (hφ.continuousAt.eventually (h1.eventually (by norm_num))).mono fun ζ hζ =>
      hζ.differentiableAt (by norm_num)
  have hφ_deriv_diff : DifferentiableAt ℂ (deriv φ) z := by
    have hfd : DifferentiableAt ℂ (fderiv ℂ φ) z :=
      (hφ.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt.comp z hfd
  have hev : ∀ v : ℂ, ∀ᶠ ζ in 𝓝 z,
      fderiv ℝ (h ∘ φ) ζ v = fderiv ℝ h (φ ζ) (deriv φ ζ * v) := by
    intro v
    filter_upwards [hφ_diff, hh_diff] with ζ hφζ hhζ
    have hφR : HasFDerivAt φ
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ ζ)).restrictScalars ℝ) ζ :=
      hφζ.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hc := (hhζ.hasFDerivAt.comp ζ hφR).fderiv
    simp [hc, mul_comm]
  have hsecond : ∀ v : ℂ,
      iteratedFDeriv ℝ 2 (h ∘ φ) z ![v, v] =
        iteratedFDeriv ℝ 2 h (φ z) ![deriv φ z * v, deriv φ z * v] +
          fderiv ℝ h (φ z) (deriv (deriv φ) z * (v * v)) := by
    intro v
    have hφR : HasFDerivAt φ
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ z)).restrictScalars ℝ) z :=
      (hφ.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hfd_h : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (φ z)) (φ z) :=
      ((hh.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hA : HasFDerivAt (fun ζ => fderiv ℝ h (φ ζ))
        ((fderiv ℝ (fderiv ℝ h) (φ z)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ z)).restrictScalars ℝ)) z :=
      hfd_h.comp z hφR
    have hB : HasFDerivAt (fun ζ => deriv φ ζ * v)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv (deriv φ) z * v)).restrictScalars ℝ) z :=
      (hφ_deriv_diff.hasDerivAt.mul_const v).hasFDerivAt.restrictScalars ℝ
    have hprod := hA.clm_apply hB
    have hcomp_eq : fderiv ℝ (fun ζ => fderiv ℝ (h ∘ φ) ζ v) z =
        fderiv ℝ (fun ζ => fderiv ℝ h (φ ζ) (deriv φ ζ * v)) z :=
      Filter.EventuallyEq.fderiv_eq (hev v)
    have h2_eq : iteratedFDeriv ℝ 2 (h ∘ φ) z ![v, v] =
        fderiv ℝ (fun ζ => fderiv ℝ (h ∘ φ) ζ v) z v := by
      have hfd_comp : DifferentiableAt ℝ (fderiv ℝ (h ∘ φ)) z := by
        have hcc : ContDiffAt ℝ 2 (h ∘ φ) z := hh.comp z (hφ.restrict_scalars ℝ)
        exact (hcc.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
      have happ := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hfd_comp.hasFDerivAt).fderiv
      rw [iteratedFDeriv_two_apply]
      change fderiv ℝ (fderiv ℝ (h ∘ φ)) z v v = _
      have hval := congrArg (fun L => L v) happ
      exact hval.symm
    rw [h2_eq, hcomp_eq, hprod.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm1 : v * deriv φ z = deriv φ z * v := mul_comm _ _
    have hm2 : v * (deriv (deriv φ) z * v) = deriv (deriv φ) z * (v * v) := by ring
    rw [hm1, hm2, add_comm]
  rw [laplacian_eq_pxx_add_pyy, pxx, pyy, hsecond 1, hsecond Complex.I]
  have hcancel : fderiv ℝ h (φ z) (deriv (deriv φ) z * (1 * 1)) +
      fderiv ℝ h (φ z) (deriv (deriv φ) z * (Complex.I * Complex.I)) = 0 := by
    rw [← map_add]
    have : deriv (deriv φ) z * (1 * 1) + deriv (deriv φ) z * (Complex.I * Complex.I) = 0 := by
      rw [Complex.I_mul_I]; ring
    rw [this, map_zero]
  have hsum : iteratedFDeriv ℝ 2 h (φ z) ![deriv φ z * 1, deriv φ z * 1] +
      iteratedFDeriv ℝ 2 h (φ z) ![deriv φ z * Complex.I, deriv φ z * Complex.I] =
      ‖deriv φ z‖ ^ 2 * Laplacian.laplacian h (φ z) := by
    set w : ℂ := deriv φ z
    set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) (φ z)
    have hB_eq : ∀ u₁ u₂ : ℂ, iteratedFDeriv ℝ 2 h (φ z) ![u₁, u₂] = B u₁ u₂ := by
      intro u₁ u₂; exact iteratedFDeriv_two_apply h (φ z) ![u₁, u₂]
    rw [hB_eq, hB_eq, laplacian_eq_pxx_add_pyy, pxx, pyy, hB_eq, hB_eq]
    have hw1 : w * 1 = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    have hwI : w * Complex.I = (-w.im) • (1 : ℂ) + w.re • Complex.I := by
      apply Complex.ext <;> simp
    rw [hw1, hwI]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, Complex.sq_norm, Complex.normSq_apply]
    ring
  linarith

/-- Conformal invariance of `hypGradSq` under `SL(2, ℤ)` action. -/
lemma hypGradSq_smul {h : ℂ → ℝ} (hh : ContDiffOn ℝ ∞ h {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) (τ : ℍ) :
    hypGradSq (fun z => h ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (τ : ℂ) =
      hypGradSq h ((g • τ : ℍ) : ℂ) := by
  let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
  let gR : GL (Fin 2) ℝ := gSL.toGL
  have hdet1 : gR.val.det = 1 := gSL.det_coe
  have hgdet : 0 < gR.val.det := by linarith
  have hφ_deriv : HasStrictDerivAt (fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ))
      (gR.val.det / UpperHalfPlane.denom gR τ ^ 2) (τ : ℂ) :=
    UpperHalfPlane.hasStrictDerivAt_smul hgdet τ
  have hh_at : DifferentiableAt ℝ h ((gR • τ : ℍ) : ℂ) := by
    have hmem : ((gR • τ : ℍ) : ℂ) ∈ {z : ℂ | 0 < z.im} := (gR • τ).im_pos
    exact (hh.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hmem)).differentiableAt (by simp)
  have hgs := gradSq_comp_holomorphic
    (h := h) (φ := fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (z := (τ : ℂ))
    (by simpa [UpperHalfPlane.ofComplex_apply] using hh_at)
    hφ_deriv.hasDerivAt.differentiableAt
  rw [hφ_deriv.hasDerivAt.deriv] at hgs
  have hcomp_eq : (fun z => h ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) =
      h ∘ (fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) := by
    ext z; rfl
  rw [hypGradSq, hypGradSq, hcomp_eq, hgs, UpperHalfPlane.ofComplex_apply]
  have him : (g • τ).im = τ.im / Complex.normSq (UpperHalfPlane.denom gR τ) := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq gR τ
    simpa [hdet1] using h1
  have hns : Complex.normSq (UpperHalfPlane.denom gR τ) ≠ 0 :=
    (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero gR τ)).ne'
  have hnorm : ‖((gR.val.det : ℂ) / UpperHalfPlane.denom gR τ ^ 2)‖ ^ 2 =
      (Complex.normSq (UpperHalfPlane.denom gR τ))⁻¹ ^ 2 := by
    rw [hdet1, Complex.ofReal_one, norm_div, norm_one, norm_pow, one_div, inv_pow,
      Complex.normSq_eq_norm_sq]
    ring
  change (τ.im) ^ 2 * (‖((gR.val.det : ℂ) / UpperHalfPlane.denom gR τ ^ 2)‖ ^ 2 * _) =
    ((g • τ).im) ^ 2 * _
  rw [hnorm, him]
  have htau : (gR • τ : ℍ) = g • τ := rfl
  rw [htau]
  field_simp [hns]

/-- Conformal invariance of `hypLap` under `SL(2, ℤ)` action. -/
lemma hypLap_smul {h : ℂ → ℝ} (hh : ContDiffOn ℝ ∞ h {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) (τ : ℍ) :
    hypLap (fun z => h ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (τ : ℂ) =
      hypLap h ((g • τ : ℍ) : ℂ) := by
  let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
  let gR : GL (Fin 2) ℝ := gSL.toGL
  have hdet1 : gR.val.det = 1 := gSL.det_coe
  have hgdet : 0 < gR.val.det := by linarith
  have hφ_an : AnalyticAt ℂ (fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (τ : ℂ) :=
    UpperHalfPlane.analyticAt_smul hgdet τ
  have hφ_deriv : HasStrictDerivAt (fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ))
      (gR.val.det / UpperHalfPlane.denom gR τ ^ 2) (τ : ℂ) :=
    UpperHalfPlane.hasStrictDerivAt_smul hgdet τ
  have hh_at : ContDiffAt ℝ 2 h ((gR • τ : ℍ) : ℂ) := by
    have hmem : ((gR • τ : ℍ) : ℂ) ∈ {z : ℂ | 0 < z.im} := (gR • τ).im_pos
    exact (hh.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hmem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hlap := laplacian_comp_holomorphic
    (h := h) (φ := fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (z := (τ : ℂ))
    (by simpa [UpperHalfPlane.ofComplex_apply] using hh_at)
    (hφ_an.contDiffAt.of_le (by exact le_top))
  rw [hφ_deriv.hasDerivAt.deriv] at hlap
  have hcomp_eq : (fun z => h ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) =
      h ∘ (fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) := by
    ext z; rfl
  rw [hypLap, hypLap, hcomp_eq, hlap, UpperHalfPlane.ofComplex_apply]
  have him : (g • τ).im = τ.im / Complex.normSq (UpperHalfPlane.denom gR τ) := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq gR τ
    simpa [hdet1] using h1
  have hns : Complex.normSq (UpperHalfPlane.denom gR τ) ≠ 0 :=
    (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero gR τ)).ne'
  have hnorm : ‖((gR.val.det : ℂ) / UpperHalfPlane.denom gR τ ^ 2)‖ ^ 2 =
      (Complex.normSq (UpperHalfPlane.denom gR τ))⁻¹ ^ 2 := by
    rw [hdet1, Complex.ofReal_one, norm_div, norm_one, norm_pow, one_div, inv_pow,
      Complex.normSq_eq_norm_sq]
    ring
  change (τ.im) ^ 2 * (‖((gR.val.det : ℂ) / UpperHalfPlane.denom gR τ ^ 2)‖ ^ 2 * _) =
    ((g • τ).im) ^ 2 * _
  rw [hnorm, him]
  have htau : (gR • τ : ℍ) = g • τ := rfl
  rw [htau]
  field_simp [hns]

/-! ### Section 2: Measure conversion between `ℍ` and `ℝ × ℝ` -/

def toProd (z : ℍ) : ℝ × ℝ := (z.re, z.im)

lemma toProd_eq : toProd = Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe := by
  ext z <;> rfl

lemma measurableEmbedding_toProd : MeasurableEmbedding toProd := by
  rw [toProd_eq]
  exact Complex.measurableEquivRealProd.measurableEmbedding.comp
    UpperHalfPlane.measurableEmbedding_coe

lemma range_toProd : Set.range toProd = {p : ℝ × ℝ | 0 < p.2} := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq, toProd, Prod.mk.injEq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact z.im_pos
  · intro hy
    refine ⟨⟨⟨x, y⟩, hy⟩, rfl, rfl⟩

lemma measurePreserving_toProd :
    MeasurePreserving toProd (volume.comap UpperHalfPlane.coe)
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
  have h1 : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have h2 : MeasurePreserving Complex.measurableEquivRealProd
      (volume.restrict (Set.range UpperHalfPlane.coe))
      (volume.restrict (Complex.measurableEquivRealProd '' Set.range UpperHalfPlane.coe)) := by
    have hm := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (Complex.measurableEquivRealProd '' Set.range UpperHalfPlane.coe)
    simpa [Set.preimage_image_eq _ Complex.measurableEquivRealProd.injective] using hm
  have himg : Complex.measurableEquivRealProd '' Set.range UpperHalfPlane.coe =
      {p : ℝ × ℝ | 0 < p.2} := by
    rw [← Set.range_comp, ← toProd_eq, range_toProd]
  rw [himg] at h2
  rw [toProd_eq]
  exact h2.comp h1

lemma volume_uhp_eq_withDensity_ofReal :
    (volume : Measure ℍ) =
      (volume.comap UpperHalfPlane.coe).withDensity (fun z : ℍ => ENNReal.ofReal ((z.im ^ 2)⁻¹)) := by
  rw [UpperHalfPlane.volume_def]
  congr 1
  ext z
  have hz : 0 ≤ z.im := z.im_pos.le
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
  congr 1
  ext
  simp [NNReal.coe_pow, div_eq_mul_inv, inv_pow]

lemma setIntegral_uhp_eq_prod {s : Set ℍ} (hs : MeasurableSet s) (F : ℂ → ℝ) :
    ∫ z in s, F (z : ℂ) =
      ∫ p in toProd '' s, (p.2 ^ 2)⁻¹ * F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  rw [volume_uhp_eq_withDensity_ofReal]
  have hmeas_w : Measurable (fun z : ℍ => (z.im ^ 2)⁻¹) := by fun_prop
  have hwd : ∫ z in s, F (z : ℂ) ∂((volume.comap UpperHalfPlane.coe).withDensity
      (fun z : ℍ => ENNReal.ofReal ((z.im ^ 2)⁻¹))) =
      ∫ z in s, (z.im ^ 2)⁻¹ * F (z : ℂ) ∂(volume.comap UpperHalfPlane.coe) := by
    rw [restrict_withDensity hs,
      integral_withDensity_eq_integral_toReal_smul (hmeas_w.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hwd]
  have hsub : toProd '' s ⊆ {p : ℝ × ℝ | 0 < p.2} := by
    rintro _ ⟨z, -, rfl⟩; exact z.im_pos
  have hrestr : (volume.restrict {p : ℝ × ℝ | 0 < p.2}).restrict (toProd '' s) =
      volume.restrict (toProd '' s) := by
    rw [Measure.restrict_restrict (measurableEmbedding_toProd.measurableSet_image.mpr hs),
      Set.inter_eq_left.mpr hsub]
  rw [← hrestr]
  have hmp_s : MeasurePreserving toProd ((volume.comap UpperHalfPlane.coe).restrict s)
      ((volume.restrict {p : ℝ × ℝ | 0 < p.2}).restrict (toProd '' s)) := by
    have h1 := measurePreserving_toProd.restrict_preimage_emb measurableEmbedding_toProd (toProd '' s)
    rwa [Set.preimage_image_eq _ measurableEmbedding_toProd.injective] at h1
  rw [← hmp_s.integral_comp measurableEmbedding_toProd
    (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ * F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))]
  refine setIntegral_congr_fun hs fun z _ => ?_
  have hcz : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = (z : ℂ) := Complex.re_add_im (z : ℂ)
  simp [toProd, hcz]

lemma integrableOn_uhp_iff_prod {s : Set ℍ} (hs : MeasurableSet s) (F : ℂ → ℝ) :
    IntegrableOn (fun z : ℍ => F (z : ℂ)) s ↔
      IntegrableOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ * F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        (toProd '' s) := by
  let w : ℍ → NNReal := fun z => ⟨(z.im ^ 2)⁻¹, by positivity⟩
  have hmeas_w : Measurable w := Measurable.subtype_mk (by fun_prop)
  have hvol : (volume : Measure ℍ) =
      (volume.comap UpperHalfPlane.coe).withDensity (fun z : ℍ => (w z : ENNReal)) := by
    rw [volume_uhp_eq_withDensity_ofReal]
    congr 1; ext z
    exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
  rw [IntegrableOn, hvol, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul₀ hmeas_w.aemeasurable]
  have hcongr : (fun z : ℍ => (w z : NNReal) • F (z : ℂ)) =
      (fun z : ℍ => (z.im ^ 2)⁻¹ * F (z : ℂ)) := by
    ext z; rfl
  rw [hcongr]
  have hsub : toProd '' s ⊆ {p : ℝ × ℝ | 0 < p.2} := by
    rintro _ ⟨z, -, rfl⟩; exact z.im_pos
  have hrestr : (volume.restrict {p : ℝ × ℝ | 0 < p.2}).restrict (toProd '' s) =
      volume.restrict (toProd '' s) := by
    rw [Measure.restrict_restrict (measurableEmbedding_toProd.measurableSet_image.mpr hs),
      Set.inter_eq_left.mpr hsub]
  rw [IntegrableOn, ← hrestr]
  have hmp_s : MeasurePreserving toProd ((volume.comap UpperHalfPlane.coe).restrict s)
      ((volume.restrict {p : ℝ × ℝ | 0 < p.2}).restrict (toProd '' s)) := by
    have h1 := measurePreserving_toProd.restrict_preimage_emb measurableEmbedding_toProd (toProd '' s)
    rwa [Set.preimage_image_eq _ measurableEmbedding_toProd.injective] at h1
  rw [← hmp_s.integrable_comp_emb measurableEmbedding_toProd]
  refine integrable_congr (ae_restrict_of_forall_mem hs fun z _ => ?_)
  have hcz : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = (z : ℂ) := Complex.re_add_im (z : ℂ)
  simp [toProd, hcz]

lemma volume_uhp_eq_prod_lintegral {s : Set ℍ} (hs : MeasurableSet s) :
    volume s = ∫⁻ p in toProd '' s, ENNReal.ofReal ((p.2 ^ 2)⁻¹) := by
  rw [volume_uhp_eq_withDensity_ofReal, withDensity_apply _ hs]
  have hsub : toProd '' s ⊆ {p : ℝ × ℝ | 0 < p.2} := by
    rintro _ ⟨z, -, rfl⟩; exact z.im_pos
  have hrestr : (volume.restrict {p : ℝ × ℝ | 0 < p.2}).restrict (toProd '' s) =
      volume.restrict (toProd '' s) := by
    rw [Measure.restrict_restrict (measurableEmbedding_toProd.measurableSet_image.mpr hs),
      Set.inter_eq_left.mpr hsub]
  rw [← hrestr]
  have hmp := measurePreserving_toProd.setLIntegral_comp_emb measurableEmbedding_toProd
    (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) s
  exact hmp

lemma volume_uhp_eq_zero_of_prod {s : Set ℍ} (hs : MeasurableSet s)
    (h0 : volume (toProd '' s) = 0) : volume s = 0 := by
  rw [volume_uhp_eq_prod_lintegral hs, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]

lemma volume_fd_diff_fdo : volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  have hs : MeasurableSet (ModularGroup.fd \ ModularGroup.fdo) :=
    ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet
  apply volume_uhp_eq_zero_of_prod hs
  have hsub : toProd '' (ModularGroup.fd \ ModularGroup.fdo) ⊆
      ({p : ℝ × ℝ | p.1 = 1 / 2} ∪ {p : ℝ × ℝ | p.1 = -(1 / 2)}) ∪
        {p : ℝ × ℝ | p.2 = Real.sqrt (1 - p.1 ^ 2)} := by
    rintro _ ⟨z, ⟨⟨hns, hre⟩, hnot⟩, rfl⟩
    simp only [ModularGroup.fdo, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot
    simp only [toProd, Set.mem_union, Set.mem_ofPred_eq]
    rcases hnot with hle | hre_ge
    · right
      have h1 : Complex.normSq (z : ℂ) = 1 := le_antisymm hle hns
      rw [Complex.normSq_apply] at h1
      have hre_eq : (z : ℂ).re = z.re := rfl
      have him_eq : (z : ℂ).im = z.im := rfl
      have hy : z.im ^ 2 = 1 - z.re ^ 2 := by rw [hre_eq, him_eq] at h1; nlinarith
      rw [← hy, Real.sqrt_sq z.im_pos.le]
    · left
      have habs : |z.re| = 1 / 2 := le_antisymm hre hre_ge
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2) |>.mp habs with h | h
      · exact Or.inl h
      · exact Or.inr h
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = (1 / 2 : ℝ)} :=
      (isClosed_eq continuous_fst continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas)).mpr (ae_of_all _ fun y => ?_)
    dsimp only [Pi.zero_apply]
    have : (fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} := by
      ext x; simp
    rw [this, Real.volume_singleton]
  · have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = -(1 / 2 : ℝ)} :=
      (isClosed_eq continuous_fst continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas)).mpr (ae_of_all _ fun y => ?_)
    dsimp only [Pi.zero_apply]
    have : (fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = -(1 / 2 : ℝ)} = {-(1 / 2 : ℝ)} := by
      ext x; simp
    rw [this, Real.volume_singleton]
  · have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = Real.sqrt (1 - p.1 ^ 2)} :=
      (isClosed_eq continuous_snd (by fun_prop)).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)).mpr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.zero_apply]
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = Real.sqrt (1 - p.1 ^ 2)} = {Real.sqrt (1 - x ^ 2)} := by
      ext y; simp
    rw [this, Real.volume_singleton]

lemma volume_strip_eq (a b c : ℝ) (hc : 0 < c) :
    volume {z : ℍ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Ici c} =
      ENNReal.ofReal ((b - a) / c) := by
  set s : Set ℍ := {z : ℍ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Ici c}
  have hs : MeasurableSet s :=
    (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
      (measurableSet_Ici.preimage UpperHalfPlane.continuous_im.measurable)
  have himg : toProd '' s = Set.Icc a b ×ˢ Set.Ici c := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, s, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact hz
    · rintro ⟨hx, hy⟩
      have hypos : 0 < y := lt_of_lt_of_le hc hy
      exact ⟨⟨⟨x, y⟩, hypos⟩, ⟨hx, hy⟩, rfl, rfl⟩
  rw [volume_uhp_eq_prod_lintegral hs, himg, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod]
  swap
  · exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹).aemeasurable
  have hinner : ∫⁻ y in Set.Ici c, ENNReal.ofReal ((y ^ 2)⁻¹) = ENNReal.ofReal (c⁻¹) := by
    have hcongr : Set.EqOn (fun y : ℝ => y ^ (-2 : ℝ)) (fun y : ℝ => (y ^ 2)⁻¹) (Set.Ioi c) := by
      intro y hy
      dsimp only
      rw [Real.rpow_neg (lt_trans hc hy).le]
      norm_cast
    have hint : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Ici c) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).congr_fun hcongr measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity)]
    congr 1
    rw [integral_Ici_eq_integral_Ioi, ← setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_rpow_of_lt (by norm_num) hc]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    ring
  dsimp only
  simp_rw [hinner]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma volume_fd_lt_top : volume ModularGroup.fd < ⊤ := by
  have hsub : ModularGroup.fd ⊆
      {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ici (Real.sqrt 3 / 2)} := by
    intro z hz
    have habs := abs_le.mp hz.2
    refine ⟨⟨by linarith, habs.2⟩, ?_⟩
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have h0 : 0 ≤ z.im - Real.sqrt 3 / 2 := by
      nlinarith [Real.sqrt_nonneg 3, z.im_pos]
    exact sub_nonneg.mp h0
  calc volume ModularGroup.fd
      ≤ volume {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ici (Real.sqrt 3 / 2)} :=
        measure_mono hsub
    _ = ENNReal.ofReal ((1 / 2 - (-1 / 2)) / (Real.sqrt 3 / 2)) :=
        volume_strip_eq (-1 / 2) (1 / 2) (Real.sqrt 3 / 2) (by positivity)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### Section 3: Elementary 1D inequalities, Poincare, Euler ODE, and 0-th Fourier mode -/

lemma sq_integral_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ^ 2 ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) +
      (∫ x, g x ^ 2 ∂μ) := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
      ext x; ring
    have hint1 : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [hexp, integral_add hint1 hg,
      integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * B + C := by
      intro t; have := hquad t; rw [hA0] at this; linarith
    by_contra hlt
    push Not at hlt
    rw [hA0, zero_mul] at hlt
    have hBne : B ≠ 0 := by intro hB0; rw [hB0] at hlt; norm_num at hlt
    have := hlin ((C + 1) / (2 * B))
    have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
    have hcalc : -2 * ((C + 1) / (2 * B)) * B + C = -1 := by field_simp [h2B]; ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at hmin
    have := (div_nonneg_iff.mp hmin).resolve_right (by push Not; intro h; linarith)
    linarith

lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ) ^ 2) (volume.restrict (Set.Ioc a b)) := by
    simp
  have h2 : Integrable (fun x : ℝ => f x ^ 2) (volume.restrict (Set.Ioc a b)) :=
    (hf.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h12 : Integrable (fun x : ℝ => (1 : ℝ) * f x) (volume.restrict (Set.Ioc a b)) := by
    have h : Integrable f (volume.restrict (Set.Ioc a b)) :=
      hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    simpa only [one_mul] using h
  have hcs := sq_integral_le_mul h1 h2 h12
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
  have hvol : (volume.restrict (Set.Ioc a b)).real Set.univ = b - a := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hvol] at hcs
  exact hcs

/-- Elementary 1D Poincare inequality (`C = 8`) for 1-periodic `C^1` functions with mean 0. -/
lemma poincare_periodic {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : Function.Periodic h 1) (hmean : ∫ x in (-1 / 2 : ℝ)..(1 / 2), h x = 0) :
    8 * ∫ x in (-1 / 2 : ℝ)..(1 / 2), h x ^ 2 ≤
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), deriv h x ^ 2 := by
  have hcont : Continuous h := hh.continuous
  have hdcont : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hdiff : ∀ x, HasDerivAt h (deriv h x) x := fun x =>
    (hh.differentiable one_ne_zero x).hasDerivAt
  -- Find a zero x₀ ∈ [-1/2, 1/2] of h by IVT
  have hex0 : ∃ x₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), h x₀ = 0 := by
    by_contra hno
    push Not at hno
    have hsign : (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < h x) ∨
        (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), h x < 0) := by
      by_cases h0 : 0 < h 0
      · left
        intro x hx
        by_contra hle
        push Not at hle
        have hlt : h x < 0 := lt_of_le_of_ne hle (hno x hx)
        have h0mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
        have hivt : (0 : ℝ) ∈ h '' Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          isPreconnected_Icc.intermediate_value hx h0mem hcont.continuousOn ⟨hlt.le, h0.le⟩
        rcases hivt with ⟨y, hy, hy0⟩
        exact hno y hy hy0
      · right
        have h0lt : h 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hno 0 (by constructor <;> norm_num))
        intro x hx
        by_contra hge
        push Not at hge
        have hgt : 0 < h x := lt_of_le_of_ne hge (Ne.symm (hno x hx))
        have h0mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
        have hivt : (0 : ℝ) ∈ h '' Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          isPreconnected_Icc.intermediate_value h0mem hx hcont.continuousOn ⟨h0lt.le, hgt.le⟩
        rcases hivt with ⟨y, hy, hy0⟩
        exact hno y hy hy0
    rcases hsign with hpos | hneg
    · have hint_pos : 0 < ∫ x in (-1 / 2 : ℝ)..(1 / 2), h x :=
        intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
          (fun x hx => (hpos x (Set.Ioc_subset_Icc_self hx)).le)
          ⟨0, by constructor <;> norm_num, hpos 0 (by constructor <;> norm_num)⟩
      linarith
    · have hint_neg : 0 < ∫ x in (-1 / 2 : ℝ)..(1 / 2), (-h x) :=
        intervalIntegral.integral_pos (by norm_num) hcont.neg.continuousOn
          (fun x hx => by linarith [hneg x (Set.Ioc_subset_Icc_self hx)])
          ⟨0, by constructor <;> norm_num, by linarith [hneg 0 (by constructor <;> norm_num)]⟩
      rw [intervalIntegral.integral_neg] at hint_neg
      linarith
  rcases hex0 with ⟨x₀, _, hx₀⟩
  -- Bound on [x₀, x₀ + 1/2]
  have hright : ∫ t in x₀..(x₀ + 1 / 2), h t ^ 2 ≤
      (1 / 8 : ℝ) * ∫ t in x₀..(x₀ + 1 / 2), deriv h t ^ 2 := by
    have hpt : ∀ t ∈ Set.Icc x₀ (x₀ + 1 / 2),
        h t ^ 2 ≤ (t - x₀) * ∫ s in x₀..(x₀ + 1 / 2), deriv h s ^ 2 := by
      intro t ht
      have hftc : ∫ s in x₀..t, deriv h s = h t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdiff s)
          (hdcont.intervalIntegrable _ _), hx₀, sub_zero]
      rw [← hftc]
      calc (∫ s in x₀..t, deriv h s) ^ 2
          ≤ (t - x₀) * ∫ s in x₀..t, deriv h s ^ 2 := sq_intervalIntegral_le ht.1 hdcont.continuousOn
        _ ≤ (t - x₀) * ∫ s in x₀..(x₀ + 1 / 2), deriv h s ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.1)
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (μ := volume) (a := x₀) (b := t) (c := x₀ + 1 / 2)
              (f := fun s => deriv h s ^ 2)
              ((hdcont.pow 2).intervalIntegrable _ _) ((hdcont.pow 2).intervalIntegrable _ _)
            have hnn : 0 ≤ ∫ s in t..(x₀ + 1 / 2), deriv h s ^ 2 :=
              intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _
            linarith
    have hint_le : ∫ t in x₀..(x₀ + 1 / 2), h t ^ 2 ≤
        ∫ t in x₀..(x₀ + 1 / 2), (t - x₀) * ∫ s in x₀..(x₀ + 1 / 2), deriv h s ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) ((hcont.pow 2).intervalIntegrable _ _)
        ((continuous_id.sub continuous_const |>.mul continuous_const).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_mul_const] at hint_le
    have hlin : ∫ t in x₀..(x₀ + 1 / 2), (t - x₀) = 1 / 8 := by
      have hd : ∀ t ∈ Set.uIcc x₀ (x₀ + 1 / 2),
          HasDerivAt (fun u => (u - x₀) ^ 2 / 2) (t - x₀) t := by
        intro t _
        have := ((hasDerivAt_id t).sub_const x₀).pow 2 |>.div_const 2
        refine this.congr_deriv ?_; simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
      ring
    rw [hlin] at hint_le
    exact hint_le
  -- Bound on [x₀ - 1/2, x₀]
  have hleft : ∫ t in (x₀ - 1 / 2)..x₀, h t ^ 2 ≤
      (1 / 8 : ℝ) * ∫ t in (x₀ - 1 / 2)..x₀, deriv h t ^ 2 := by
    have hpt : ∀ t ∈ Set.Icc (x₀ - 1 / 2) x₀,
        h t ^ 2 ≤ (x₀ - t) * ∫ s in (x₀ - 1 / 2)..x₀, deriv h s ^ 2 := by
      intro t ht
      have hftc : ∫ s in t..x₀, deriv h s = -h t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdiff s)
          (hdcont.intervalIntegrable _ _), hx₀, zero_sub]
      have hsq : h t ^ 2 = (∫ s in t..x₀, deriv h s) ^ 2 := by rw [hftc]; ring
      rw [hsq]
      calc (∫ s in t..x₀, deriv h s) ^ 2
          ≤ (x₀ - t) * ∫ s in t..x₀, deriv h s ^ 2 := sq_intervalIntegral_le ht.2 hdcont.continuousOn
        _ ≤ (x₀ - t) * ∫ s in (x₀ - 1 / 2)..x₀, deriv h s ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (μ := volume) (a := x₀ - 1 / 2) (b := t) (c := x₀)
              (f := fun s => deriv h s ^ 2)
              ((hdcont.pow 2).intervalIntegrable _ _) ((hdcont.pow 2).intervalIntegrable _ _)
            have hnn : 0 ≤ ∫ s in (x₀ - 1 / 2)..t, deriv h s ^ 2 :=
              intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
            linarith
    have hint_le : ∫ t in (x₀ - 1 / 2)..x₀, h t ^ 2 ≤
        ∫ t in (x₀ - 1 / 2)..x₀, (x₀ - t) * ∫ s in (x₀ - 1 / 2)..x₀, deriv h s ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) ((hcont.pow 2).intervalIntegrable _ _)
        ((continuous_const.sub continuous_id |>.mul continuous_const).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_mul_const] at hint_le
    have hlin : ∫ t in (x₀ - 1 / 2)..x₀, (x₀ - t) = 1 / 8 := by
      have hd : ∀ t ∈ Set.uIcc (x₀ - 1 / 2) x₀,
          HasDerivAt (fun u => -(x₀ - u) ^ 2 / 2) (x₀ - t) t := by
        intro t _
        have h1 : HasDerivAt (fun u => x₀ - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x₀
        have h2 := (h1.pow 2).neg.div_const 2
        refine h2.congr_deriv ?_; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
      ring
    rw [hlin] at hint_le
    exact hint_le
  -- Combine both halves and shift using 1-periodicity
  have hsum_h : ∫ t in (x₀ - 1 / 2)..(x₀ + 1 / 2), h t ^ 2 =
      (∫ t in (x₀ - 1 / 2)..x₀, h t ^ 2) + ∫ t in x₀..(x₀ + 1 / 2), h t ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont.pow 2).intervalIntegrable _ _) ((hcont.pow 2).intervalIntegrable _ _)).symm
  have hsum_dh : ∫ t in (x₀ - 1 / 2)..(x₀ + 1 / 2), deriv h t ^ 2 =
      (∫ t in (x₀ - 1 / 2)..x₀, deriv h t ^ 2) + ∫ t in x₀..(x₀ + 1 / 2), deriv h t ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hdcont.pow 2).intervalIntegrable _ _) ((hdcont.pow 2).intervalIntegrable _ _)).symm
  have hper_h2 : Function.Periodic (fun t => h t ^ 2) 1 := fun t => by simp [hper t]
  have hper_dh : Function.Periodic (deriv h) 1 := by
    intro t
    have h1 : HasDerivAt (fun s => h (s + 1)) (deriv h (t + 1) * 1) t :=
      (hdiff (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
    rw [mul_one] at h1
    have h2 : (fun s => h (s + 1)) = h := funext hper
    rw [h2] at h1
    exact h1.unique (hdiff t)
  have hper_dh2 : Function.Periodic (fun t => deriv h t ^ 2) 1 := fun t => by simp [hper_dh t]
  have hshift_h : ∫ t in (x₀ - 1 / 2)..(x₀ + 1 / 2), h t ^ 2 =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), h t ^ 2 := by
    have h1 := hper_h2.intervalIntegral_add_eq (x₀ - 1 / 2) (-1 / 2)
    have he1 : x₀ - 1 / 2 + 1 = x₀ + 1 / 2 := by ring
    have he2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    rwa [he1, he2] at h1
  have hshift_dh : ∫ t in (x₀ - 1 / 2)..(x₀ + 1 / 2), deriv h t ^ 2 =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), deriv h t ^ 2 := by
    have h1 := hper_dh2.intervalIntegral_add_eq (x₀ - 1 / 2) (-1 / 2)
    have he1 : x₀ - 1 / 2 + 1 = x₀ + 1 / 2 := by ring
    have he2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    rwa [he1, he2] at h1
  linarith

/-- Exact general solution of the Euler ODE `y^2 a''(y) + s(1 - s) a(y) = 0` on `(0, ∞)`. -/
lemma euler_ode_solution {a : ℝ → ℝ} {s : ℝ} (hs : 1 / 2 < s)
    (ha1_diff : ∀ y > 0, DifferentiableAt ℝ a y)
    (ha2_diff : ∀ y > 0, DifferentiableAt ℝ (deriv a) y)
    (hode : ∀ y > 0, y ^ 2 * deriv (deriv a) y + s * (1 - s) * a y = 0) :
    ∃ c₁ c₂ : ℝ, ∀ y > 0, a y = c₁ * y ^ s + c₂ * y ^ (1 - s) := by
  have ha1 : ∀ y > 0, HasDerivAt a (deriv a y) y := fun y hy => (ha1_diff y hy).hasDerivAt
  have ha2 : ∀ y > 0, HasDerivAt (deriv a) (deriv (deriv a) y) y := fun y hy =>
    (ha2_diff y hy).hasDerivAt
  let W₁ : ℝ → ℝ := fun y => y ^ (1 - s) * deriv a y - (1 - s) * y ^ (-s) * a y
  let W₂ : ℝ → ℝ := fun y => y ^ s * deriv a y - s * y ^ (s - 1) * a y
  have hW₁_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt W₁ 0 y := by
    intro y hy
    have hypos : 0 < y := hy
    have hr1 : HasDerivAt (fun t => t ^ (1 - s)) ((1 - s) * y ^ (1 - s - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hypos.ne')
    have hr2 : HasDerivAt (fun t => t ^ (-s)) ((-s) * y ^ (-s - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hypos.ne')
    have hW := (hr1.mul (ha2 y hypos)).sub (((hr2.const_mul (1 - s)).mul (ha1 y hypos)))
    refine hW.congr_deriv ?_
    have hp1 : y ^ (1 - s - 1) = y ^ (-s) := by congr 1; ring
    have hp2 : y ^ (1 - s) = y ^ (-s - 1) * y ^ 2 := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]
      congr 1; ring
    rw [hp1, hp2]
    have ho := hode y hypos
    have hfactor : y ^ (-s - 1) * (y ^ 2 * deriv (deriv a) y + s * (1 - s) * a y) = 0 := by
      rw [ho, mul_zero]
    linarith
  have hW₂_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt W₂ 0 y := by
    intro y hy
    have hypos : 0 < y := hy
    have hr1 : HasDerivAt (fun t => t ^ s) (s * y ^ (s - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hypos.ne')
    have hr2 : HasDerivAt (fun t => t ^ (s - 1)) ((s - 1) * y ^ (s - 1 - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hypos.ne')
    have hW := (hr1.mul (ha2 y hypos)).sub (((hr2.const_mul s).mul (ha1 y hypos)))
    refine hW.congr_deriv ?_
    have hp2 : y ^ s = y ^ (s - 1 - 1) * y ^ 2 := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]
      congr 1; ring
    rw [hp2]
    have ho := hode y hypos
    have hfactor : y ^ (s - 1 - 1) * (y ^ 2 * deriv (deriv a) y + s * (1 - s) * a y) = 0 := by
      rw [ho, mul_zero]
    linarith
  have hW₁_const : ∀ y > 0, W₁ y = W₁ 1 := fun y hy =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hW₁_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hx, (hW₁_deriv x hx).hasFDerivAt.fderiv]
        ext; simp)
      hy (by norm_num)
  have hW₂_const : ∀ y > 0, W₂ y = W₂ 1 := fun y hy =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hW₂_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hx, (hW₂_deriv x hx).hasFDerivAt.fderiv]
        ext; simp)
      hy (by norm_num)
  refine ⟨W₁ 1 / (2 * s - 1), -(W₂ 1 / (2 * s - 1)), fun y hy => ?_⟩
  have h2s : 2 * s - 1 ≠ 0 := by linarith
  have hcomb : y ^ s * W₁ y - y ^ (1 - s) * W₂ y = (2 * s - 1) * a y := by
    simp only [W₁, W₂]
    have hp1 : y ^ s * y ^ (1 - s) = y := by
      rw [← Real.rpow_add hy]; norm_num
    have hp2 : y ^ s * y ^ (-s) = 1 := by
      rw [← Real.rpow_add hy]; simp
    have hp3 : y ^ (1 - s) * y ^ (s - 1) = 1 := by
      rw [← Real.rpow_add hy]; norm_num
    have hp4 : y ^ (1 - s) * y ^ s = y := by
      rw [← Real.rpow_add hy]; norm_num
    calc y ^ s * (y ^ (1 - s) * deriv a y - (1 - s) * y ^ (-s) * a y) -
            y ^ (1 - s) * (y ^ s * deriv a y - s * y ^ (s - 1) * a y)
        = (y ^ s * y ^ (1 - s)) * deriv a y - (1 - s) * (y ^ s * y ^ (-s)) * a y -
            ((y ^ (1 - s) * y ^ s) * deriv a y - s * (y ^ (1 - s) * y ^ (s - 1)) * a y) := by ring
      _ = y * deriv a y - (1 - s) * 1 * a y - (y * deriv a y - s * 1 * a y) := by
            rw [hp1, hp2, hp3, hp4]
      _ = (2 * s - 1) * a y := by ring
  rw [hW₁_const y hy, hW₂_const y hy] at hcomb
  field_simp [h2s]
  linarith

/-- Differentiation under the integral sign along `y > 0` for `x ∈ [-1/2, 1/2]`. -/
lemma hasDerivAt_integral_im_slice {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ 1 F {z : ℂ | 0 < z.im}) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ => ∫ x in (-1 / 2 : ℝ)..(1 / 2), F ((x : ℂ) + (y : ℂ) * Complex.I))
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), py F ((x : ℂ) + (y₀ : ℂ) * Complex.I)) y₀ := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let ε : ℝ := y₀ / 2
  have hε : 0 < ε := by positivity
  -- Compact box [-1/2, 1/2] × [y₀ - ε, y₀ + ε] inside {z | 0 < z.im}
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (y₀ - ε) (y₀ + ε))
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hK_sub : K ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, zero_add]
    have hy1 : y₀ - ε ≤ y := hy.1
    dsimp only [ε] at hy1
    linarith
  have hpy_cont : ContinuousOn (py F) {z : ℂ | 0 < z.im} := by
    have hfd : ContinuousOn (fderiv ℝ F) {z : ℂ | 0 < z.im} := by
      intro z hz
      exact ((hF.contDiffAt (hopen.mem_nhds hz)).continuousAt_fderiv (by norm_num)).continuousWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd
  have hK_bdd : ∃ M : ℝ, ∀ z ∈ K, ‖py F z‖ ≤ M := by
    rcases hK_comp.exists_bound_of_continuousOn (hpy_cont.mono hK_sub) with ⟨M, hM⟩
    exact ⟨M, hM⟩
  rcases hK_bdd with ⟨M, hM⟩
  have hball_sub : Metric.ball y₀ ε ⊆ Set.Icc (y₀ - ε) (y₀ + ε) := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    exact ⟨by linarith, by linarith⟩
  have hmem_K : ∀ y ∈ Metric.ball y₀ ε, ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ K := by
    intro y hy x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact ⟨(x, y), ⟨Set.Ioc_subset_Icc_self hx, hball_sub hy⟩, rfl⟩
  have hF_cont : ContinuousOn F {z : ℂ | 0 < z.im} := hF.continuousOn
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (s := Metric.ball y₀ ε)
    (F := fun (y : ℝ) (x : ℝ) => F ((x : ℂ) + (y : ℂ) * Complex.I))
    (F' := fun (y : ℝ) (x : ℝ) => py F ((x : ℂ) + (y : ℂ) * Complex.I))
    (bound := fun _ => max M 0)
    (a := -1 / 2) (b := 1 / 2) (x₀ := y₀)
    (Metric.ball_mem_nhds y₀ hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ hε) fun y hy =>
      (hF_cont.comp (by fun_prop) fun x hx => hK_sub (hmem_K y hy x hx)).aestronglyMeasurable
        measurableSet_uIoc)
    ((hF_cont.comp (by fun_prop) fun x _ => by
      simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add]
      exact hy₀).intervalIntegrable)
    ((hpy_cont.comp (by fun_prop) fun x hx =>
      hK_sub (hmem_K y₀ (Metric.mem_ball_self hε) x hx)).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun x hx y hy => le_trans (hM _ (hmem_K y hy x hx)) (le_max_left _ _))
    (intervalIntegrable_const)
    (ae_of_all _ fun x hx y hy => by
      have hz_open : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} :=
        hK_sub (hmem_K y hy x hx)
      exact hasDerivAt_im_slice ((hF.contDiffAt (hopen.mem_nhds hz_open)).differentiableAt one_ne_zero))
  exact hderiv.2

/-- The 0-th Fourier mode `a₀(y) = ∫_{-1/2}^{1/2} u(x + i y) dx` satisfies `a₀(y) = c₂ y^(1 - s)`
for every `y > 0` when `0 < λ < 1/4`, `s = 1/2 + √(1/4 - λ)`, and `u ∈ L²(fd)`. -/
lemma a0_eq_c2_rpow {u : ℂ → ℝ} {ev : ℝ}
    (hev_pos : 0 < ev) (hev_lt : ev < 1 / 4)
    (hsm : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im})
    (hper : ∀ z : ℍ, u ((z : ℂ) + 1) = u (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => u (z : ℂ) ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, -(z.im ^ 2) * Laplacian.laplacian u (z : ℂ) = ev * u (z : ℂ)) :
    let s := 1 / 2 + Real.sqrt (1 / 4 - ev)
    ∃ c₂ : ℝ, ∀ y : ℝ, 0 < y →
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) = c₂ * y ^ (1 - s) := by
  intro s
  have hs_gt : 1 / 2 < s := by
    dsimp [s]
    have hsq : 0 < Real.sqrt (1 / 4 - ev) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hs_lt : s < 1 := by
    dsimp [s]
    have hsq : Real.sqrt (1 / 4 - ev) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  have hs_prod : s * (1 - s) = ev := by
    dsimp [s]
    have hsq : Real.sqrt (1 / 4 - ev) ^ 2 = 1 / 4 - ev := Real.sq_sqrt (by linarith)
    nlinarith
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let a₀ : ℝ → ℝ := fun y => ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I)
  have hu1 : ContDiffOn ℝ 1 u {z : ℂ | 0 < z.im} := hsm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hpy_sm : ContDiffOn ℝ 1 (py u) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hca : ContDiffAt ℝ 2 u z :=
      (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) z := hca.fderiv_right (m := (1 : ℕ)) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z hfd).contDiffWithinAt
  have ha1 : ∀ y : ℝ, 0 < y → HasDerivAt a₀
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), py u ((x : ℂ) + (y : ℂ) * Complex.I)) y :=
    fun y hy => hasDerivAt_integral_im_slice hu1 hy
  have hderiv_a0 : ∀ y : ℝ, 0 < y → deriv a₀ y =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), py u ((x : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => (ha1 y hy).deriv
  have hpy_py : ∀ z ∈ {z : ℂ | 0 < z.im}, py (py u) z = pyy u z := by
    intro z hz
    have hca : ContDiffAt ℝ 2 u z :=
      (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hfd : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hca.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
    have hpy_fd : HasFDerivAt (py u)
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hfd.hasFDerivAt
    rw [py, hpy_fd.fderiv, pyy, iteratedFDeriv_two_apply]
    rfl
  have ha2 : ∀ y : ℝ, 0 < y → HasDerivAt (deriv a₀)
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
    intro y hy
    have hraw := hasDerivAt_integral_im_slice hpy_sm hy
    have hev : deriv a₀ =ᶠ[𝓝 y] fun t : ℝ => ∫ x in (-1 / 2 : ℝ)..(1 / 2), py u ((x : ℂ) + (t : ℂ) * Complex.I) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun t ht => hderiv_a0 t ht
    have hraw' := hraw.congr_of_eventuallyEq hev
    refine hraw'.congr_deriv ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hz : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
      simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add]
      exact hy
    exact hpy_py _ hz
  have hderiv2_a0 : ∀ y : ℝ, 0 < y → deriv (deriv a₀) y =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), pyy u ((x : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => (ha2 y hy).deriv
  -- Show Euler ODE y^2 a₀''(y) + s(1 - s) a₀(y) = 0
  have hode : ∀ y > 0, y ^ 2 * deriv (deriv a₀) y + s * (1 - s) * a₀ y = 0 := by
    intro y hy
    rw [hderiv2_a0 y hy, hs_prod]
    have hpxx_zero : ∫ x in (-1 / 2 : ℝ)..(1 / 2), pxx u ((x : ℂ) + (y : ℂ) * Complex.I) = 0 := by
      have hderiv_x : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ => px u ((t : ℂ) + (y : ℂ) * Complex.I))
            (pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
        intro x _
        have hz : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
          simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add]; exact hy
        exact hasDerivAt_px_re_slice ((hsm.contDiffAt (hopen.mem_nhds hz)).of_le
          (WithTop.coe_le_coe.mpr le_top))
      have hcont_pxx : ContinuousOn (fun x : ℝ => pxx u ((x : ℂ) + (y : ℂ) * Complex.I))
          (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
        intro x _
        have hz : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
          simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add]; exact hy
        have hca : ContDiffAt ℝ 2 u ((x : ℂ) + (y : ℂ) * Complex.I) :=
          (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hc2 : ContinuousAt (iteratedFDeriv ℝ 2 u) ((x : ℂ) + (y : ℂ) * Complex.I) :=
          hca.continuousAt_iteratedFDeriv le_rfl
        have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ => L ![1, 1]) :=
          continuous_eval_const ![1, 1]
        have hpxx_c : ContinuousAt (pxx u) ((x : ℂ) + (y : ℂ) * Complex.I) :=
          heval.continuousAt.comp hc2
        have hpath : Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        exact (ContinuousAt.comp (g := pxx u) (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I)
          hpxx_c hpath.continuousAt).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x hcont_pxx.intervalIntegrable]
      -- px is 1-periodic in x because u is 1-periodic in x
      have hper_x : ∀ t : ℝ, u (((t + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          u ((t : ℂ) + (y : ℂ) * Complex.I) := by
        intro t
        let τ : ℍ := ⟨(t : ℂ) + (y : ℂ) * Complex.I, by
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; exact hy⟩
        have h1 := hper τ
        convert h1 using 2
        push_cast; ring
      have hpx_eq : px u (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          px u (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        have hz1 : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
          simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add]; exact hy
        have hz2 : (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
          simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add]; exact hy
        have hd1 := hasDerivAt_re_slice ((hu1.contDiffAt (hopen.mem_nhds hz1)).differentiableAt one_ne_zero)
        have hd2 := hasDerivAt_re_slice ((hu1.contDiffAt (hopen.mem_nhds hz2)).differentiableAt one_ne_zero)
        have hshift : HasDerivAt (fun t : ℝ => u (((t + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
            (px u (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (-1 / 2) := by
          have hadd : HasDerivAt (fun t : ℝ => t + 1) (1 : ℝ) (-1 / 2 : ℝ) := by
            simpa using (hasDerivAt_id (-1 / 2 : ℝ)).add_const (1 : ℝ)
          have hval : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
          have hd2' : HasDerivAt (fun t : ℝ => u ((t : ℂ) + (y : ℂ) * Complex.I))
              (px u (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ((-1 / 2 : ℝ) + 1) := by
            rwa [hval]
          have hc := hd2'.comp (-1 / 2 : ℝ) hadd
          simpa only [Function.comp_def, mul_one] using hc
        have hfeq : (fun t : ℝ => u (((t + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
            (fun t : ℝ => u ((t : ℂ) + (y : ℂ) * Complex.I)) := funext hper_x
        rw [hfeq] at hshift
        exact hshift.unique hd1
      linarith
    -- Pointwise: y^2 * pyy u (x + i y) + ev * u (x + i y) = -(y^2 * pxx u (x + i y))
    have hpt : ∀ x : ℝ, y ^ 2 * pyy u ((x : ℂ) + (y : ℂ) * Complex.I) +
        ev * u ((x : ℂ) + (y : ℂ) * Complex.I) = -(y ^ 2 * pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      intro x
      let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; exact hy⟩
      have hl := hlap τ
      have him : τ.im = y := by
        change ((x : ℂ) + (y : ℂ) * Complex.I).im = y
        simp
      rw [him, laplacian_eq_pxx_add_pyy] at hl
      change -(y ^ 2) * (pxx u ((x : ℂ) + (y : ℂ) * Complex.I) +
          pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) = ev * u ((x : ℂ) + (y : ℂ) * Complex.I) at hl
      linarith
    have hint_pyy : IntervalIntegrable (fun x : ℝ => pyy u ((x : ℂ) + (y : ℂ) * Complex.I))
        volume (-1 / 2) (1 / 2) := by
      have hc : ContinuousOn (fun x : ℝ => pyy u ((x : ℂ) + (y : ℂ) * Complex.I))
          (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
        intro x _
        have hz : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
          simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add]; exact hy
        have hca : ContDiffAt ℝ 2 u ((x : ℂ) + (y : ℂ) * Complex.I) :=
          (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hc2 : ContinuousAt (iteratedFDeriv ℝ 2 u) ((x : ℂ) + (y : ℂ) * Complex.I) :=
          hca.continuousAt_iteratedFDeriv le_rfl
        have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ =>
            L ![Complex.I, Complex.I]) := continuous_eval_const ![Complex.I, Complex.I]
        have hpyy_c : ContinuousAt (pyy u) ((x : ℂ) + (y : ℂ) * Complex.I) :=
          heval.continuousAt.comp hc2
        have hpath : Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        exact (ContinuousAt.comp (g := pyy u) (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I)
          hpyy_c hpath.continuousAt).continuousWithinAt
      exact hc.intervalIntegrable
    have hint_u : IntervalIntegrable (fun x : ℝ => u ((x : ℂ) + (y : ℂ) * Complex.I))
        volume (-1 / 2) (1 / 2) := by
      exact (hu1.continuousOn.comp (by fun_prop) fun x _ => by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]; exact hy).intervalIntegrable
    calc y ^ 2 * (∫ x in (-1 / 2 : ℝ)..(1 / 2), pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) +
            ev * (∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I))
        = (∫ x in (-1 / 2 : ℝ)..(1 / 2), y ^ 2 * pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) +
            (∫ x in (-1 / 2 : ℝ)..(1 / 2), ev * u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = ∫ x in (-1 / 2 : ℝ)..(1 / 2), (y ^ 2 * pyy u ((x : ℂ) + (y : ℂ) * Complex.I) +
            ev * u ((x : ℂ) + (y : ℂ) * Complex.I)) :=
              (intervalIntegral.integral_add (hint_pyy.const_mul _) (hint_u.const_mul _)).symm
      _ = ∫ x in (-1 / 2 : ℝ)..(1 / 2), -(y ^ 2 * pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) :=
              intervalIntegral.integral_congr fun x _ => hpt x
      _ = -(y ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2), pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
              rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
      _ = 0 := by rw [hpxx_zero, mul_zero, neg_zero]
  -- Apply euler_ode_solution
  rcases euler_ode_solution hs_gt
    (fun y hy => (ha1 y hy).differentiableAt)
    (fun y hy => (ha2 y hy).differentiableAt)
    hode with ⟨c₁, c₂, ha0_eq⟩
  -- Show c₁ = 0 using L^2 integrability on S₁ = [-1/2, 1/2] × (1, ∞) ⊂ fd
  have hc₁ : c₁ = 0 := by
    by_contra hc1_ne
    let S₁ : Set ℍ := {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ioi (1 : ℝ)}
    have hS1_sub : S₁ ⊆ ModularGroup.fd := by
      intro z hz
      refine ⟨?_, abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩⟩
      rw [Complex.normSq_apply]
      have hre : (z : ℂ).re = z.re := rfl
      have him : (z : ℂ).im = z.im := rfl
      rw [hre, him]
      have hy : 1 < z.im := hz.2
      nlinarith
    have hS1_meas : MeasurableSet S₁ :=
      (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
        (measurableSet_Ioi.preimage UpperHalfPlane.continuous_im.measurable)
    have hS1_img : toProd '' S₁ = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 : ℝ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, Set.mem_prod, S₁, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨z, hz, rfl, rfl⟩; exact hz
      · rintro ⟨hx, hy⟩
        exact ⟨⟨⟨x, y⟩, lt_trans zero_lt_one hy⟩, ⟨hx, hy⟩, rfl, rfl⟩
    have hint_S1 : IntegrableOn (fun z : ℍ => u (z : ℂ) ^ 2) S₁ := hint.mono_set hS1_sub
    rw [integrableOn_uhp_iff_prod hS1_meas (fun w => u w ^ 2), hS1_img] at hint_S1
    have hint_outer : IntegrableOn
        (fun y : ℝ => ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          (y ^ 2)⁻¹ * u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) (Set.Ioi (1 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_S1
      exact hint_S1.integral_prod_right
    -- For every y > 1, (y^2)⁻¹ * (a₀ y)^2 ≤ ∫_{-1/2}^{1/2} (y^2)⁻¹ * u(x + iy)^2 dx
    have ha0_int : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹ * a₀ y ^ 2) (Set.Ioi (1 : ℝ)) := by
      have ha0_cont : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹ * a₀ y ^ 2) (Set.Ioi (1 : ℝ)) := by
        have h1 : ContinuousOn a₀ (Set.Ioi 0) := fun y hy =>
          (ha1 y hy).continuousAt.continuousWithinAt
        have h2 : ContinuousOn a₀ (Set.Ioi (1 : ℝ)) := h1.mono (Set.Ioi_subset_Ioi zero_le_one)
        refine ContinuousOn.mul ?_ (h2.pow 2)
        intro y hy
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (lt_trans zero_lt_one hy).ne')).continuousWithinAt
      refine hint_outer.mono' (ha0_cont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hypos : 0 < y := lt_trans zero_lt_one hy
      rw [Real.norm_of_nonneg (by positivity)]
      have hcs : a₀ y ^ 2 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
        have hc := sq_intervalIntegral_le (a := -1 / 2) (b := 1 / 2)
          (f := fun x : ℝ => u ((x : ℂ) + (y : ℂ) * Complex.I)) (by norm_num)
          (hu1.continuousOn.comp (by fun_prop) fun x _ => by
            simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
              mul_zero, add_zero, zero_add]; exact hypos)
        have hsub : (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 := by norm_num
        rw [hsub, one_mul] at hc
        exact hc
      have hset : ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
          ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
      rw [integral_const_mul, ← hset]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    -- For large y ≥ Y₀, |a₀ y| ≥ (|c₁| / 2) * y^s, so (y^2)⁻¹ * a₀ y ^ 2 ≥ (c₁^2 / 4) * y^(2s - 2)
    have hexp_pos : 0 < 2 * s - 1 := by linarith
    -- Pick Y₀ ≥ 1 such that |c₂| ≤ (|c₁| / 2) * Y₀^(2s - 1)
    let M₀ : ℝ := max 1 ((2 * |c₂| / |c₁| + 1) ^ ((2 * s - 1)⁻¹))
    have hM0_ge1 : 1 ≤ M₀ := le_max_left _ _
    have hM0_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM0_ge1
    have hrpow_int : IntegrableOn (fun y : ℝ => y ^ (2 * s - 2)) (Set.Ioi M₀) := by
      have ha0_sub : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹ * a₀ y ^ 2) (Set.Ioi M₀) :=
        ha0_int.mono_set (Set.Ioi_subset_Ioi hM0_ge1)
      have hconst_int : IntegrableOn (fun y : ℝ => (c₁ ^ 2 / 4) * y ^ (2 * s - 2)) (Set.Ioi M₀) := by
        have hmeas : AEStronglyMeasurable (fun y : ℝ => (c₁ ^ 2 / 4) * y ^ (2 * s - 2))
            (volume.restrict (Set.Ioi M₀)) :=
          ((ContinuousOn.rpow_const continuousOn_id (fun y hy => Or.inl (lt_trans hM0_pos hy).ne')).const_mul _).aestronglyMeasurable
            measurableSet_Ioi
        refine ha0_sub.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hypos : 0 < y := lt_trans hM0_pos hy
        have hM0_lt_y : M₀ < y := hy
        have hc1_abs : 0 < |c₁| := abs_pos.mpr hc1_ne
        have hpow_ge : 2 * |c₂| / |c₁| + 1 ≤ y ^ (2 * s - 1) := by
          have h1 : (2 * |c₂| / |c₁| + 1) ^ ((2 * s - 1)⁻¹) ≤ y :=
            le_trans (le_max_right _ _) hM0_lt_y.le
          have hbase_nn : 0 ≤ 2 * |c₂| / |c₁| + 1 := by positivity
          calc 2 * |c₂| / |c₁| + 1
              = ((2 * |c₂| / |c₁| + 1) ^ ((2 * s - 1)⁻¹)) ^ (2 * s - 1) := by
                  rw [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one]
            _ ≤ y ^ (2 * s - 1) := Real.rpow_le_rpow (by positivity) h1 hexp_pos.le
        have hdom : |c₂ * y ^ (1 - s)| ≤ (|c₁| / 2) * y ^ s := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hypos _)]
          have hmul : 2 * |c₂| ≤ |c₁| * y ^ (2 * s - 1) := by
            have := mul_le_mul_of_nonneg_left hpow_ge hc1_abs.le
            have hsimp : |c₁| * (2 * |c₂| / |c₁| + 1) = 2 * |c₂| + |c₁| := by
              field_simp [hc1_abs.ne']
            linarith
          have hys_split : y ^ s = y ^ (2 * s - 1) * y ^ (1 - s) := by
            rw [← Real.rpow_add hypos]; congr 1; ring
          rw [hys_split]
          have hy1s : 0 < y ^ (1 - s) := Real.rpow_pos_of_pos hypos _
          nlinarith
        have ha_lb : (|c₁| / 2) * y ^ s ≤ |a₀ y| := by
          rw [ha0_eq y hypos]
          have htri := abs_sub_abs_le_abs_add (c₁ * y ^ s) (c₂ * y ^ (1 - s))
          -- Wait: |a + b| ≥ |a| - |b|
          have htri2 : |c₁ * y ^ s| - |c₂ * y ^ (1 - s)| ≤ |c₁ * y ^ s + c₂ * y ^ (1 - s)| := by
            have := abs_add_le (c₁ * y ^ s + c₂ * y ^ (1 - s)) (-(c₂ * y ^ (1 - s)))
            simp only [add_neg_cancel_right, abs_neg] at this
            linarith
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hypos _)] at htri2
          linarith
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq_lb : (c₁ ^ 2 / 4) * y ^ (2 * s) ≤ a₀ y ^ 2 := by
          have h1 : ((|c₁| / 2) * y ^ s) ^ 2 ≤ |a₀ y| ^ 2 :=
            pow_le_pow_left₀ (by positivity) ha_lb 2
          rw [sq_abs, mul_pow, div_pow, sq_abs, ← Real.rpow_natCast (y ^ s) 2,
            ← Real.rpow_mul hypos.le] at h1
          have h2s : s * (2 : ℕ) = 2 * s := by norm_num; ring
          rw [h2s] at h1
          linarith
        have hpow_comb : (y ^ 2)⁻¹ * y ^ (2 * s) = y ^ (2 * s - 2) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hypos.le, ← Real.rpow_add hypos]
          congr 1; ring
        calc (c₁ ^ 2 / 4) * y ^ (2 * s - 2)
            = (y ^ 2)⁻¹ * ((c₁ ^ 2 / 4) * y ^ (2 * s)) := by rw [← hpow_comb]; ring
          _ ≤ (y ^ 2)⁻¹ * a₀ y ^ 2 := mul_le_mul_of_nonneg_left hsq_lb (by positivity)
      have hc1_sq_ne : (c₁ ^ 2 / 4 : ℝ) ≠ 0 := by positivity
      have hdiv : IntegrableOn (fun y : ℝ => (c₁ ^ 2 / 4)⁻¹ * ((c₁ ^ 2 / 4) * y ^ (2 * s - 2)))
          (Set.Ioi M₀) := hconst_int.const_mul (c₁ ^ 2 / 4)⁻¹
      refine hdiv.congr_fun (fun y _ => ?_) measurableSet_Ioi
      dsimp only
      field_simp [hc1_sq_ne]
    rw [integrableOn_Ioi_rpow_iff hM0_pos] at hrpow_int
    linarith
  refine ⟨c₂, fun y hy => ?_⟩
  have h := ha0_eq y hy
  rw [hc₁, zero_mul, zero_add] at h
  exact h

/-! ### Section 4: Smooth cutoff `phiR`, partition of unity `thetaR`, unfolding, and Green identities -/

/-- Exact representatives for `PSL(2, ℤ) = SL(2, ℤ) / {±1}`. -/
def Gpos : Set SL(2, ℤ) := {g | 0 < g 1 0 ∨ (g 1 0 = 0 ∧ 0 < g 1 1)}

lemma neg_smul_uhp (g : SL(2, ℤ)) (τ : ℍ) : (-g) • τ = g • τ := by
  have hneg1 : (-1 : SL(2, ℤ)) • (g • τ) = g • τ := by
    apply UpperHalfPlane.ext
    let mSL : SL(2, ℝ) := (-1 : SL(2, ℤ)).map (Int.castRingHom ℝ)
    let mR : GL (Fin 2) ℝ := mSL.toGL
    have hdet1 : mR.val.det = 1 := mSL.det_coe
    have hdet : 0 < mR.val.det := by linarith
    change ((mR • (g • τ) : ℍ) : ℂ) = ((g • τ : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, mR, mSL]
  have h : (-g : SL(2, ℤ)) = (-1 : SL(2, ℤ)) * g := by simp
  rw [h, mul_smul]
  exact hneg1

lemma mem_Gpos_or_neg (g : SL(2, ℤ)) : g ∈ Gpos ∨ -g ∈ Gpos := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.prop
    rw [Matrix.det_fin_two] at this
    exact this
  rcases lt_trichotomy (g 1 0) 0 with hlt | heq | hgt
  · right
    left
    change 0 < -(g 1 0)
    linarith
  · rw [heq, mul_zero, sub_zero] at hdet
    have hne : g 1 1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hdet; norm_num at hdet
    rcases lt_or_gt_of_ne hne with h1 | h1
    · right
      right
      refine ⟨?_, ?_⟩
      · change -(g 1 0) = 0; linarith
      · change 0 < -(g 1 1); linarith
    · left
      exact Or.inr ⟨heq, h1⟩
  · left
    exact Or.inl hgt

lemma neg_not_mem_Gpos {g : SL(2, ℤ)} (hg : g ∈ Gpos) : -g ∉ Gpos := by
  intro hneg
  rcases hg with h1 | ⟨h1, h2⟩ <;> rcases hneg with h3 | ⟨h3, h4⟩
  · change 0 < -(g 1 0) at h3; linarith
  · change -(g 1 0) = 0 at h3; linarith
  · change 0 < -(g 1 0) at h3; linarith
  · change 0 < -(g 1 1) at h4; linarith

lemma one_mem_Gpos : (1 : SL(2, ℤ)) ∈ Gpos := by
  right
  constructor
  · change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0; simp
  · change 0 < (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1; simp

lemma pairwiseDisjoint_Gpos_fdo :
    Set.PairwiseDisjoint Gpos (fun g : SL(2, ℤ) => g • ModularGroup.fdo) := by
  intro g₁ hg₁ g₂ hg₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  have hsmul : (g₂⁻¹ * g₁) • z₁ = z₂ := by
    dsimp only at hEq
    rw [mul_smul, ← hEq, inv_smul_smul]
  have h1or := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hz₁
    (hsmul ▸ ModularGroup.fdo_subset_fd hz₂)
  rcases h1or with h1 | hm1
  · have : g₁ = g₂ := inv_mul_eq_one.mp h1 |>.symm
    exact hne this
  · have : g₁ = -g₂ := by
      have := congrArg (g₂ * ·) hm1
      simpa [mul_assoc] using this
    rw [this] at hg₁
    exact neg_not_mem_Gpos hg₂ hg₁

/-- Horoball uniqueness: in any `SL(2, ℤ)`-orbit, at most one imaginary part exceeds `1`. -/
lemma im_smul_eq_of_c_zero (g : SL(2, ℤ)) (hc : g 1 0 = 0) (τ : ℍ) :
    (g • τ).im = τ.im := by
  let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
  let gR : GL (Fin 2) ℝ := gSL.toGL
  have hdet : gR.val.det = 1 := gSL.det_coe
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.prop; rw [Matrix.det_fin_two] at this; exact this
  rw [hc, mul_zero, sub_zero] at hdetZ
  have hd_sq : (g 1 1 : ℝ) * (g 1 1 : ℝ) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdetZ with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have him := UpperHalfPlane.im_smul_eq_div_normSq gR τ
  have hdenom : Complex.normSq (UpperHalfPlane.denom gR τ) = 1 := by
    change Complex.normSq ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)) = 1
    rw [hc, Int.cast_zero, zero_mul, zero_add]
    rw [Complex.normSq_apply]
    simpa using hd_sq
  have hdet_abs : |((Matrix.GeneralLinearGroup.det gR : ℝˣ) : ℝ)| = 1 := by
    change |gR.val.det| = 1
    rw [hdet, abs_one]
  change (gR • τ).im = τ.im
  rw [him, hdet_abs, hdenom]
  ring

lemma im_smul_le_inv_of_c_ne_zero (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) (τ : ℍ) :
    (g • τ).im ≤ τ.im⁻¹ := by
  let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
  let gR : GL (Fin 2) ℝ := gSL.toGL
  have hdet : gR.val.det = 1 := gSL.det_coe
  have hdet_abs : |((Matrix.GeneralLinearGroup.det gR : ℝˣ) : ℝ)| = 1 := by
    change |gR.val.det| = 1; rw [hdet, abs_one]
  have him := UpperHalfPlane.im_smul_eq_div_normSq gR τ
  have hc_ge : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by
    have : (1 : ℤ) ≤ |g 1 0| := Int.one_le_abs hc
    exact_mod_cast this
  have hns_ge : τ.im ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom gR τ) := by
    have hden : UpperHalfPlane.denom gR τ = (g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ) := rfl
    rw [hden, Complex.normSq_apply]
    have him_eq : ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)).im = (g 1 0 : ℝ) * τ.im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [him_eq]
    have hcsq : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by nlinarith [sq_abs (g 1 0 : ℝ)]
    nlinarith [sq_nonneg ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)).re, sq_nonneg τ.im]
  change (gR • τ).im ≤ τ.im⁻¹
  rw [him, hdet_abs, one_mul]
  have hypos : 0 < τ.im := τ.im_pos
  have hns_pos : 0 < Complex.normSq (UpperHalfPlane.denom gR τ) := by nlinarith
  rw [div_le_iff₀ hns_pos]
  have h1 : τ.im⁻¹ * τ.im ^ 2 = τ.im := by field_simp [hypos.ne']
  have hinv_pos : 0 < τ.im⁻¹ := inv_pos.mpr hypos
  nlinarith

lemma im_eq_of_one_lt_im {τ : ℍ} {g₁ g₂ : SL(2, ℤ)}
    (h₁ : 1 < (g₁ • τ).im) (h₂ : 1 < (g₂ • τ).im) :
    (g₁ • τ).im = (g₂ • τ).im := by
  let w : ℍ := g₁ • τ
  let δ : SL(2, ℤ) := g₂ * g₁⁻¹
  have hdw : δ • w = g₂ • τ := by simp [δ, w, mul_smul]
  by_cases hc : δ 1 0 = 0
  · rw [← hdw, im_smul_eq_of_c_zero δ hc w]
  · have hle := im_smul_le_inv_of_c_ne_zero δ hc w
    rw [hdw] at hle
    have hinv_lt : w.im⁻¹ < 1 := (inv_lt_one₀ (lt_trans zero_lt_one h₁)).mpr h₁
    linarith

lemma im_smul_le_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (g : SL(2, ℤ)) :
    (g • τ).im ≤ τ.im := by
  by_cases hc : g 1 0 = 0
  · rw [im_smul_eq_of_c_zero g hc τ]
  · let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
    let gR : GL (Fin 2) ℝ := gSL.toGL
    have hdet : gR.val.det = 1 := gSL.det_coe
    have hdet_abs : |((Matrix.GeneralLinearGroup.det gR : ℝˣ) : ℝ)| = 1 := by
      change |gR.val.det| = 1; rw [hdet, abs_one]
    have him := UpperHalfPlane.im_smul_eq_div_normSq gR τ
    have hc_ge : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by
      have : (1 : ℤ) ≤ |g 1 0| := Int.one_le_abs hc
      exact_mod_cast this
    have hns_ge : 1 ≤ Complex.normSq (UpperHalfPlane.denom gR τ) := by
      have hden : UpperHalfPlane.denom gR τ = (g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ) := rfl
      rw [hden, Complex.normSq_apply]
      have hre_eq : ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)).re = (g 1 0 : ℝ) * τ.re + (g 1 1 : ℝ) := by
        simp [Complex.add_re, Complex.mul_re]
      have him_eq : ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)).im = (g 1 0 : ℝ) * τ.im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [hre_eq, him_eq]
      have h1 : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
        have hns := hτ.1
        rw [Complex.normSq_apply] at hns
        have hre : (τ : ℂ).re = τ.re := rfl
        have him2 : (τ : ℂ).im = τ.im := rfl
        rw [hre, him2] at hns
        nlinarith
      have hre_le : |τ.re| ≤ 1 / 2 := hτ.2
      have h2cd : -(|(g 1 0 : ℝ)| * |(g 1 1 : ℝ)|) ≤ 2 * (g 1 0 : ℝ) * (g 1 1 : ℝ) * τ.re := by
        have habs : |2 * (g 1 0 : ℝ) * (g 1 1 : ℝ) * τ.re| ≤ |(g 1 0 : ℝ)| * |(g 1 1 : ℝ)| := by
          calc |2 * (g 1 0 : ℝ) * (g 1 1 : ℝ) * τ.re|
              = 2 * |(g 1 0 : ℝ)| * |(g 1 1 : ℝ)| * |τ.re| := by
                  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |(g 1 0 : ℝ)| * |(g 1 1 : ℝ)| * (1 / 2) := by
                  gcongr
            _ = |(g 1 0 : ℝ)| * |(g 1 1 : ℝ)| := by ring
        exact (abs_le.mp habs).1
      have hcsq : (g 1 0 : ℝ) ^ 2 = |(g 1 0 : ℝ)| ^ 2 := (sq_abs _).symm
      have hdsq : (g 1 1 : ℝ) ^ 2 = |(g 1 1 : ℝ)| ^ 2 := (sq_abs _).symm
      have hexp : ((g 1 0 : ℝ) * τ.re + (g 1 1 : ℝ)) * ((g 1 0 : ℝ) * τ.re + (g 1 1 : ℝ)) +
          (g 1 0 : ℝ) * τ.im * ((g 1 0 : ℝ) * τ.im) =
          (g 1 0 : ℝ) ^ 2 * (τ.re ^ 2 + τ.im ^ 2) + 2 * (g 1 0 : ℝ) * (g 1 1 : ℝ) * τ.re +
            (g 1 1 : ℝ) ^ 2 := by ring
      rw [hexp]
      have hterm1 : (g 1 0 : ℝ) ^ 2 ≤ (g 1 0 : ℝ) ^ 2 * (τ.re ^ 2 + τ.im ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg _) h1
      have hquad : 1 ≤ |(g 1 0 : ℝ)| ^ 2 - |(g 1 0 : ℝ)| * |(g 1 1 : ℝ)| + |(g 1 1 : ℝ)| ^ 2 := by
        have hsq_nn : 0 ≤ (|(g 1 0 : ℝ)| - |(g 1 1 : ℝ)|) ^ 2 := sq_nonneg _
        have hprod_nn : 0 ≤ |(g 1 0 : ℝ)| * |(g 1 1 : ℝ)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        by_cases hd0 : |(g 1 1 : ℝ)| = 0
        · rw [hd0]; nlinarith
        · have hd_ge : (1 : ℝ) ≤ |(g 1 1 : ℝ)| := by
            have hne : g 1 1 ≠ 0 := by intro h0; apply hd0; simp [h0]
            have : (1 : ℤ) ≤ |g 1 1| := Int.one_le_abs hne
            exact_mod_cast this
          nlinarith
      linarith
    change (gR • τ).im ≤ τ.im
    rw [him, hdet_abs, one_mul]
    exact div_le_self τ.im_pos.le hns_ge

/-- Smooth 1D cutoff `ψ(t)`: `1` on `[0, 1]`, `0` on `[2, ∞)`, `0 ≤ ψ ≤ 1`. -/
noncomputable def psiBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

lemma psiBump_one_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : psiBump t = 1 := by
  apply psiBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact h1

lemma psiBump_zero_of_ge {t : ℝ} (h2 : 2 ≤ t) : psiBump t = 0 := by
  apply psiBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
  exact h2

lemma exists_bound_deriv2_psiBump : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv (deriv psiBump) t| ≤ C := by
  have hc2 : ContDiff ℝ 2 (psiBump : ℝ → ℝ) := psiBump.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont : Continuous (deriv (deriv (psiBump : ℝ → ℝ))) := by
    have h1 : ContDiff ℝ 1 (deriv (psiBump : ℝ → ℝ)) := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ (psiBump : ℝ → ℝ)) :=
        hc2.fderiv_right (m := (1 : ℕ)) (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd
    exact h1.continuous_deriv le_rfl
  rcases isCompact_Icc (a := (-3 : ℝ)) (b := 3) |>.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (-3 : ℝ) 3
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM t ht) (le_max_left _ _)
  · have hzero : deriv (deriv (psiBump : ℝ → ℝ)) t = 0 := by
      have hout : (psiBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hdist : 2 < |t| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hdist] with s hs
        apply psiBump.zero_of_le_dist
        rw [Real.dist_eq, sub_zero]
        exact hs.le
      have hd1 : deriv (psiBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hout] with s hs
        rw [Filter.EventuallyEq.deriv_eq hs, deriv_const]
      rw [Filter.EventuallyEq.deriv_eq hd1, deriv_const]
    rw [hzero, abs_zero]
    exact le_max_right _ _

open Classical in
/-- `SL(2, ℤ)`-invariant smooth cutoff `phiR R` equal to `ψ(y / R)` on `fd` (for `R ≥ 2`). -/
noncomputable def phiR (R : ℝ) (z : ℂ) : ℝ :=
  if hz : 0 < z.im then
    let τ : ℍ := ⟨z, hz⟩
    if h : ∃ g : SL(2, ℤ), 1 < (g • τ).im then psiBump ((Classical.choose h • τ).im / R)
    else 1
  else 0

lemma phiR_eq_of_one_lt_im {R : ℝ} {τ : ℍ} {g : SL(2, ℤ)} (hg : 1 < (g • τ).im) :
    phiR R (τ : ℂ) = psiBump ((g • τ).im / R) := by
  have hz : 0 < (τ : ℂ).im := τ.im_pos
  have hex : ∃ g' : SL(2, ℤ), 1 < (g' • τ).im := ⟨g, hg⟩
  simp only [phiR, dif_pos hz, dif_pos hex]
  congr 2
  exact im_eq_of_one_lt_im (Classical.choose_spec hex) hg

lemma phiR_eq_one_of_le_one {R : ℝ} {τ : ℍ} (hle : ∀ g : SL(2, ℤ), (g • τ).im ≤ 1) :
    phiR R (τ : ℂ) = 1 := by
  have hz : 0 < (τ : ℂ).im := τ.im_pos
  have hno : ¬ ∃ g : SL(2, ℤ), 1 < (g • τ).im := by push Not; exact hle
  simp only [phiR, dif_pos hz, dif_neg hno]

lemma phiR_smul (R : ℝ) (g : SL(2, ℤ)) (τ : ℍ) :
    phiR R ((g • τ : ℍ) : ℂ) = phiR R (τ : ℂ) := by
  by_cases h : ∃ g' : SL(2, ℤ), 1 < (g' • τ).im
  · rcases h with ⟨g', hg'⟩
    have hg'' : 1 < ((g' * g⁻¹) • (g • τ)).im := by simpa [mul_smul] using hg'
    rw [phiR_eq_of_one_lt_im hg'', phiR_eq_of_one_lt_im hg']
    simp [mul_smul]
  · push Not at h
    have h' : ∀ g' : SL(2, ℤ), (g' • (g • τ)).im ≤ 1 := by
      intro g'; rw [← mul_smul]; exact h (g' * g)
    rw [phiR_eq_one_of_le_one h', phiR_eq_one_of_le_one h]

lemma phiR_eq_on_fd {R : ℝ} (hR : 2 ≤ R) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    phiR R (τ : ℂ) = psiBump (τ.im / R) := by
  by_cases h1 : 1 < τ.im
  · have hg : 1 < ((1 : SL(2, ℤ)) • τ).im := by simpa using h1
    simpa using phiR_eq_of_one_lt_im (R := R) hg
  · push Not at h1
    have hle : ∀ g : SL(2, ℤ), (g • τ).im ≤ 1 := fun g =>
      le_trans (im_smul_le_of_mem_fd hτ g) h1
    rw [phiR_eq_one_of_le_one hle, psiBump_one_of_mem (by positivity)]
    rw [div_le_one (by linarith)]
    linarith

lemma phiR_nonneg (R : ℝ) (z : ℂ) : 0 ≤ phiR R z := by
  unfold phiR
  dsimp only
  split_ifs
  · exact psiBump.nonneg
  · exact zero_le_one
  · exact le_rfl

lemma phiR_le_one (R : ℝ) (z : ℂ) : phiR R z ≤ 1 := by
  unfold phiR
  dsimp only
  split_ifs
  · exact psiBump.le_one
  · exact le_rfl
  · exact zero_le_one

/-- `phiR R` is `C^∞` on the upper half-plane `{z | 0 < z.im}` for `R ≥ 2`. -/
lemma contDiffOn_phiR {R : ℝ} (hR : 2 ≤ R) :
    ContDiffOn ℝ ∞ (phiR R) {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  let τ : ℍ := ⟨z, hz⟩
  by_cases h1 : ∃ g : SL(2, ℤ), 1 < (g • τ).im
  · rcases h1 with ⟨g, hg⟩
    let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
    let gR : GL (Fin 2) ℝ := gSL.toGL
    have hdet1 : gR.val.det = 1 := gSL.det_coe
    have hdet : 0 < gR.val.det := by linarith
    let φ : ℂ → ℂ := fun w => ((gR • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hφ_an : AnalyticAt ℂ φ z := UpperHalfPlane.analyticAt_smul hdet τ
    have hφ_c : ContDiffAt ℝ ∞ φ z := (hφ_an.contDiffAt.of_le le_top).restrict_scalars ℝ
    have hF_c : ContDiffAt ℝ ∞ (fun w : ℂ => psiBump ((φ w).im / R)) z := by
      have him_c : ContDiffAt ℝ ∞ (fun w : ℂ => (φ w).im / R) z :=
        (Complex.imCLM.contDiff.contDiffAt.comp z hφ_c).div_const R
      exact (psiBump.contDiff.contDiffAt).comp z him_c
    have hcont_im : ContinuousAt (fun w : ℂ => (φ w).im) z :=
      Complex.continuous_im.continuousAt.comp hφ_c.continuousAt
    have hval_im : (φ z).im = (g • τ).im := by
      change ((g • UpperHalfPlane.ofComplex (τ : ℂ) : ℍ) : ℂ).im = (g • τ).im
      rw [UpperHalfPlane.ofComplex_apply]
      rfl
    have hev_im : ∀ᶠ w in 𝓝 z, 0 < w.im ∧ 1 < (φ w).im :=
      Filter.Eventually.and (hopen.mem_nhds hz)
        (hcont_im.eventually (isOpen_Ioi.mem_nhds (by show (1 : ℝ) < (φ z).im; rw [hval_im]; exact hg)))
    have hev_eq : phiR R =ᶠ[𝓝 z] fun w : ℂ => psiBump ((φ w).im / R) := by
      filter_upwards [hev_im] with w ⟨hwpos, hw1⟩
      let τw : ℍ := ⟨w, hwpos⟩
      have hφw : φ w = ((g • τw : ℍ) : ℂ) := by
        change ((g • UpperHalfPlane.ofComplex (τw : ℂ) : ℍ) : ℂ) = _
        rw [UpperHalfPlane.ofComplex_apply]
      have hg' : 1 < (g • τw).im := by
        change 1 < ((g • τw : ℍ) : ℂ).im
        rw [← hφw]; exact hw1
      have hEq := phiR_eq_of_one_lt_im (R := R) hg'
      rw [hφw]
      exact hEq
    exact (hF_c.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  · push Not at h1
    rcases ModularGroup.exists_smul_mem_fd τ with ⟨g₀, hg₀⟩
    let gSL : SL(2, ℝ) := g₀.map (Int.castRingHom ℝ)
    let gR : GL (Fin 2) ℝ := gSL.toGL
    have hdet1 : gR.val.det = 1 := gSL.det_coe
    have hdet : 0 < gR.val.det := by linarith
    let φ : ℂ → ℂ := fun w => ((gR • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hφ_c : ContinuousAt φ z := (UpperHalfPlane.analyticAt_smul hdet τ).continuousAt
    have hcont_im : ContinuousAt (fun w : ℂ => (φ w).im) z :=
      Complex.continuous_im.continuousAt.comp hφ_c
    have hval_im : (φ z).im = (g₀ • τ).im := by
      change ((g₀ • UpperHalfPlane.ofComplex (τ : ℂ) : ℍ) : ℂ).im = (g₀ • τ).im
      rw [UpperHalfPlane.ofComplex_apply]
      rfl
    have hw_gt : 1 / 2 < (g₀ • τ).im := by
      have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg₀
      nlinarith [(g₀ • τ).im_pos]
    have hw_lt : (g₀ • τ).im < 3 / 2 := by linarith [h1 g₀]
    have hev_nbhd : ∀ᶠ w in 𝓝 z, 0 < w.im ∧ 1 / 2 < (φ w).im ∧ (φ w).im < 3 / 2 :=
      Filter.Eventually.and (hopen.mem_nhds hz)
        (Filter.Eventually.and
          (hcont_im.eventually (isOpen_Ioi.mem_nhds (by show (1 / 2 : ℝ) < (φ z).im; rw [hval_im]; exact hw_gt)))
          (hcont_im.eventually (isOpen_Iio.mem_nhds (by show (φ z).im < (3 / 2 : ℝ); rw [hval_im]; exact hw_lt))))
    have hev_eq : phiR R =ᶠ[𝓝 z] fun _ : ℂ => (1 : ℝ) := by
      filter_upwards [hev_nbhd] with w ⟨hwpos, hw_lo, hw_hi⟩
      let τw : ℍ := ⟨w, hwpos⟩
      have hφw : (φ w).im = (g₀ • τw).im := by
        change ((g₀ • UpperHalfPlane.ofComplex (τw : ℂ) : ℍ) : ℂ).im = (g₀ • τw).im
        rw [UpperHalfPlane.ofComplex_apply]
        rfl
      rw [hφw] at hw_lo hw_hi
      by_cases hex : ∃ g : SL(2, ℤ), 1 < (g • τw).im
      · rcases hex with ⟨g, hg⟩
        rw [phiR_eq_of_one_lt_im hg]
        apply psiBump_one_of_mem (by positivity)
        rw [div_le_one (by linarith)]
        let δ : SL(2, ℤ) := g * g₀⁻¹
        have hdw : δ • (g₀ • τw) = g • τw := by simp [δ, mul_smul]
        by_cases hc : δ 1 0 = 0
        · rw [← hdw, im_smul_eq_of_c_zero δ hc]; linarith
        · have hle := im_smul_le_inv_of_c_ne_zero δ hc (g₀ • τw)
          rw [hdw] at hle
          have hinv : (g₀ • τw).im⁻¹ < 2 := by
            rw [inv_lt_comm₀ (g₀ • τw).im_pos (by norm_num)]
            linarith
          linarith
      · push Not at hex
        exact phiR_eq_one_of_le_one hex
    exact (contDiffAt_const.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- Formula and uniform bound for `hypLap (phiR R)` on `ModularGroup.fdo`. -/
lemma hypLap_phiR_on_fdo {R : ℝ} (hR : 2 ≤ R) {τ : ℍ} (hτ : τ ∈ ModularGroup.fdo) :
    hypLap (phiR R) (τ : ℂ) = (τ.im / R) ^ 2 * deriv (deriv (psiBump : ℝ → ℝ)) (τ.im / R) := by
  have hopen_fdo : IsOpen ((↑) '' ModularGroup.fdo : Set ℂ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ ModularGroup.isOpen_fdo
  have hmem : (τ : ℂ) ∈ ((↑) '' ModularGroup.fdo : Set ℂ) := ⟨τ, hτ, rfl⟩
  have hev : phiR R =ᶠ[𝓝 (τ : ℂ)] fun z : ℂ => psiBump (z.im / R) := by
    filter_upwards [hopen_fdo.mem_nhds hmem] with z hz
    rcases hz with ⟨w, hw, rfl⟩
    exact phiR_eq_on_fd hR (ModularGroup.fdo_subset_fd hw)
  have hlap_eq : Laplacian.laplacian (phiR R) (τ : ℂ) =
      Laplacian.laplacian (fun z : ℂ => psiBump (z.im / R)) (τ : ℂ) := by
    have hfd_ev : fderiv ℝ (phiR R) =ᶠ[𝓝 (τ : ℂ)] fderiv ℝ (fun z : ℂ => psiBump (z.im / R)) := by
      filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hev] with w hw
      exact Filter.EventuallyEq.fderiv_eq hw
    have hfd2 : fderiv ℝ (fderiv ℝ (phiR R)) (τ : ℂ) =
        fderiv ℝ (fderiv ℝ (fun z : ℂ => psiBump (z.im / R))) (τ : ℂ) :=
      Filter.EventuallyEq.fderiv_eq hfd_ev
    rw [laplacian_eq_pxx_add_pyy, laplacian_eq_pxx_add_pyy, pxx, pyy, pxx, pyy,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfd2]
  rw [hypLap, hlap_eq, laplacian_eq_pxx_add_pyy]
  have hg_sm : ContDiff ℝ 2 (fun z : ℂ => psiBump (z.im / R)) := by
    have h1 : ContDiff ℝ 2 (fun z : ℂ => z.im / R) :=
      (Complex.imCLM.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).div_const R
    exact (psiBump.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp h1
  -- Compute pxx = 0 and pyy = deriv (deriv psiBump) (τ.im / R) / R^2
  have hpx_zero : ∀ z : ℂ, px (fun w : ℂ => psiBump (w.im / R)) z = 0 := by
    intro z
    have h1 := hasDerivAt_re_slice (u := fun w : ℂ => psiBump (w.im / R))
      (x := z.re) (y := z.im) (hg_sm.differentiable (by norm_num) _)
    have hcz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    rw [hcz] at h1
    have hconst : (fun t : ℝ => psiBump (((t : ℂ) + (z.im : ℂ) * Complex.I).im / R)) =
        fun _ : ℝ => psiBump (z.im / R) := by ext t; simp
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const z.re _)
  have hpxx_zero : pxx (fun w : ℂ => psiBump (w.im / R)) (τ : ℂ) = 0 := by
    have h1 := hasDerivAt_px_re_slice (u := fun w : ℂ => psiBump (w.im / R))
      (x := τ.re) (y := τ.im) (hg_sm.contDiffAt)
    have hcz : (τ.re : ℂ) + (τ.im : ℂ) * Complex.I = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
    rw [hcz] at h1
    simp_rw [hpx_zero] at h1
    exact h1.unique (hasDerivAt_const τ.re 0)
  have hpy_eq : ∀ z : ℂ, py (fun w : ℂ => psiBump (w.im / R)) z =
      deriv (psiBump : ℝ → ℝ) (z.im / R) / R := by
    intro z
    have h1 := hasDerivAt_im_slice (u := fun w : ℂ => psiBump (w.im / R))
      (x := z.re) (y := z.im) (hg_sm.differentiable (by norm_num) _)
    have hcz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    rw [hcz] at h1
    have hsimp : (fun t : ℝ => psiBump (((z.re : ℂ) + (t : ℂ) * Complex.I).im / R)) =
        fun t : ℝ => psiBump (t / R) := by ext t; simp
    rw [hsimp] at h1
    have h2 : HasDerivAt (fun t : ℝ => (psiBump : ℝ → ℝ) (t / R))
        (deriv (psiBump : ℝ → ℝ) (z.im / R) * (1 / R)) z.im := by
      let f : ℝ → ℝ := (psiBump : ℝ → ℝ)
      have hd : HasDerivAt f (deriv f (z.im / R)) (z.im / R) :=
        ((psiBump.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
          (n := (1 : ℕ)) (by norm_num) (z.im / R)).hasDerivAt
      have hdiv : HasDerivAt (fun t : ℝ => t / R) (1 / R) z.im := (hasDerivAt_id z.im).div_const R
      have hcomp : HasDerivAt (f ∘ fun t : ℝ => t / R) (deriv f (z.im / R) * (1 / R)) z.im :=
        hd.comp z.im hdiv
      exact hcomp
    have heq := h1.unique h2
    rw [heq]; ring
  have hpyy_eq : pyy (fun w : ℂ => psiBump (w.im / R)) (τ : ℂ) =
      deriv (deriv (psiBump : ℝ → ℝ)) (τ.im / R) / R ^ 2 := by
    have h1 := hasDerivAt_py_im_slice (u := fun w : ℂ => psiBump (w.im / R))
      (x := τ.re) (y := τ.im) (hg_sm.contDiffAt)
    have hcz : (τ.re : ℂ) + (τ.im : ℂ) * Complex.I = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
    rw [hcz] at h1
    simp_rw [hpy_eq] at h1
    have hsimp : (fun t : ℝ => deriv (psiBump : ℝ → ℝ) (((τ.re : ℂ) + (t : ℂ) * Complex.I).im / R) / R) =
        fun t : ℝ => deriv (psiBump : ℝ → ℝ) (t / R) / R := by ext t; simp
    rw [hsimp] at h1
    have hdiff_dpsi : DifferentiableAt ℝ (deriv (psiBump : ℝ → ℝ)) (τ.im / R) := by
      have hc2 : ContDiff ℝ 2 (psiBump : ℝ → ℝ) := psiBump.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
      have hfd : DifferentiableAt ℝ (fderiv ℝ (psiBump : ℝ → ℝ)) (τ.im / R) :=
        (hc2.contDiffAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (τ.im / R) hfd
    have h2 : HasDerivAt (fun t : ℝ => deriv (psiBump : ℝ → ℝ) (t / R) / R)
        (deriv (deriv (psiBump : ℝ → ℝ)) (τ.im / R) * (1 / R) / R) τ.im := by
      have hdiv : HasDerivAt (fun t : ℝ => t / R) (1 / R) τ.im := (hasDerivAt_id τ.im).div_const R
      have hcomp := HasDerivAt.comp τ.im hdiff_dpsi.hasDerivAt hdiv
      exact hcomp.div_const R
    have heq := h1.unique h2
    rw [heq]; ring
  rw [hpxx_zero, hpyy_eq, zero_add]
  change (τ.im) ^ 2 * _ = _
  ring

lemma hypLap_phiR_eq_zero_of_lt_or_gt {R : ℝ} (hR : 2 ≤ R) {τ : ℍ} (hτ : τ ∈ ModularGroup.fdo)
    (h : τ.im < R ∨ 2 * R < τ.im) : hypLap (phiR R) (τ : ℂ) = 0 := by
  rw [hypLap_phiR_on_fdo hR hτ]
  have hzero : deriv (deriv (psiBump : ℝ → ℝ)) (τ.im / R) = 0 := by
    rcases h with hlt | hgt
    · have h1 : τ.im / R < 1 := (div_lt_one (by linarith)).mpr hlt
      have h0 : 0 < τ.im / R := div_pos τ.im_pos (by linarith)
      have hev : (psiBump : ℝ → ℝ) =ᶠ[𝓝 (τ.im / R)] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨h0, h1⟩)] with t ⟨ht0, ht1⟩
        exact psiBump_one_of_mem ht0.le ht1.le
      have hd1 : deriv (psiBump : ℝ → ℝ) =ᶠ[𝓝 (τ.im / R)] fun _ => (0 : ℝ) := by
        filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hev] with t ht
        rw [Filter.EventuallyEq.deriv_eq ht, deriv_const]
      rw [Filter.EventuallyEq.deriv_eq hd1, deriv_const]
    · have h2 : 2 < τ.im / R := (lt_div_iff₀ (by linarith)).mpr (by linarith)
      have hev : (psiBump : ℝ → ℝ) =ᶠ[𝓝 (τ.im / R)] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds h2] with t ht
        exact psiBump_zero_of_ge ht.le
      have hd1 : deriv (psiBump : ℝ → ℝ) =ᶠ[𝓝 (τ.im / R)] fun _ => (0 : ℝ) := by
        filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hev] with t ht
        rw [Filter.EventuallyEq.deriv_eq ht, deriv_const]
      rw [Filter.EventuallyEq.deriv_eq hd1, deriv_const]
  rw [hzero, mul_zero]

/-! ### Section 4B: Partition of unity `thetaR`, unfolding, and Green identities -/

/-- Horizontal bump: `1` on `[-1/2, 1/2]`, `0` outside `(-1, 1)`. -/
noncomputable def b1Bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Vertical bump for cutoff `R ≥ 2`: `1` on `[3/4, 2*R + 1]`, `0` outside `(1/2, 2*R + 5/4)`. -/
noncomputable def b2Bump (R : ℝ) (hR : 2 ≤ R) : ContDiffBump ((2 * R + 7 / 4) / 2) :=
  ⟨(2 * R + 1 / 4) / 2, (2 * R + 3 / 4) / 2, by linarith, by linarith⟩

noncomputable def betaR (R : ℝ) (hR : 2 ≤ R) (z : ℂ) : ℝ :=
  b1Bump z.re * b2Bump R hR z.im

def boxR (R : ℝ) : Set ℍ := {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im ∧ z.im ≤ 2 * R + 2}

lemma contDiff_betaR (R : ℝ) (hR : 2 ≤ R) : ContDiff ℝ ∞ (betaR R hR) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => b1Bump z.re) :=
    b1Bump.contDiff.comp Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ (fun z : ℂ => b2Bump R hR z.im) :=
    (b2Bump R hR).contDiff.comp Complex.imCLM.contDiff
  exact h1.mul h2

lemma betaR_nonneg (R : ℝ) (hR : 2 ≤ R) (z : ℂ) : 0 ≤ betaR R hR z :=
  mul_nonneg b1Bump.nonneg (b2Bump R hR).nonneg

lemma betaR_eq_one_of_mem {R : ℝ} (hR : 2 ≤ R) {z : ℂ}
    (hx : |z.re| ≤ 1 / 2) (hy1 : 3 / 4 ≤ z.im) (hy2 : z.im ≤ 2 * R + 1) :
    betaR R hR z = 1 := by
  have h1 : b1Bump z.re = 1 := by
    apply b1Bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx
  have h2 : b2Bump R hR z.im = 1 := by
    apply (b2Bump R hR).one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp [b2Bump]
    constructor <;> linarith
  simp [betaR, h1, h2]

lemma betaR_eq_zero_of_outside {R : ℝ} (hR : 2 ≤ R) {z : ℂ}
    (hout : 1 ≤ |z.re| ∨ z.im ≤ 1 / 2 ∨ 2 * R + 5 / 4 ≤ z.im) :
    betaR R hR z = 0 := by
  rcases hout with hx | hy | hy
  · have h1 : b1Bump z.re = 0 := by
      apply b1Bump.zero_of_le_dist
      rw [Real.dist_eq, sub_zero]
      exact hx
    simp [betaR, h1]
  · have h2 : b2Bump R hR z.im = 0 := by
      apply (b2Bump R hR).zero_of_le_dist
      rw [Real.dist_eq]
      dsimp [b2Bump]
      rw [abs_of_neg (by linarith)]
      linarith
    simp [betaR, h2]
  · have h2 : b2Bump R hR z.im = 0 := by
      apply (b2Bump R hR).zero_of_le_dist
      rw [Real.dist_eq]
      dsimp [b2Bump]
      rw [abs_of_nonneg (by linarith)]
      linarith
    simp [betaR, h2]

lemma betaR_eq_zero_of_not_mem_boxR {R : ℝ} (hR : 2 ≤ R) {τ : ℍ} (hτ : τ ∉ boxR R) :
    betaR R hR (τ : ℂ) = 0 := by
  apply betaR_eq_zero_of_outside hR
  simp only [boxR, Set.mem_ofPred_eq, not_and_or, not_le] at hτ
  change 1 ≤ |τ.re| ∨ τ.im ≤ 1 / 2 ∨ 2 * R + 5 / 4 ≤ τ.im
  rcases hτ with h | h | h
  · exact Or.inl h.le
  · exact Or.inr (Or.inl h.le)
  · exact Or.inr (Or.inr (by linarith))

/-- Any set of `SL(2, ℤ)` matrices with uniformly bounded entries is finite. -/
lemma finite_SL_of_entry_bound (N : ℤ) :
    {g : SL(2, ℤ) | ∀ i j : Fin 2, |g i j| ≤ N}.Finite := by
  have hmat : {M : Matrix (Fin 2) (Fin 2) ℤ | ∀ i j : Fin 2, |M i j| ≤ N}.Finite := by
    have hsub : {M : Matrix (Fin 2) (Fin 2) ℤ | ∀ i j : Fin 2, |M i j| ≤ N} ⊆
        Set.univ.pi (fun _ : Fin 2 => Set.univ.pi (fun _ : Fin 2 => Set.Icc (-N) N)) := by
      intro M hM i _ j _
      exact abs_le.mp (hM i j)
    refine Set.Finite.subset ?_ hsub
    exact Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-N) N
  exact hmat.preimage (Subtype.val_injective.injOn)

/-- Only finitely many `g : SL(2, ℤ)` map some point of a bounded box in `ℍ` into another. -/
lemma finite_smul_box_to_box (M y₀ Y : ℝ) (hy₀ : 0 < y₀) :
    {g : SL(2, ℤ) | ∃ z : ℍ,
      |z.re| ≤ M ∧ y₀ ≤ z.im ∧ z.im ≤ Y ∧
      |(g • z).re| ≤ M ∧ y₀ ≤ (g • z).im ∧ (g • z).im ≤ Y}.Finite := by
  -- Compute explicit entry bound N
  let B : ℝ := Real.sqrt (Y / y₀) + 1
  let K : ℝ := (Real.sqrt (M ^ 2 + Y ^ 2) + 1) * B
  let N : ℤ := ⌈max (B / y₀) (K / y₀) + (max (B / y₀) (K / y₀) * |M| + max B K)⌉ + 1
  refine (finite_SL_of_entry_bound N).subset ?_
  rintro g ⟨z, hzre, hzim1, hzim2, hwre, hwim1, hwim2⟩
  let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
  let gR : GL (Fin 2) ℝ := gSL.toGL
  have hdet1 : gR.val.det = 1 := gSL.det_coe
  have hdet_pos : 0 < gR.val.det := by linarith
  have hdet_abs : |((Matrix.GeneralLinearGroup.det gR : ℝˣ) : ℝ)| = 1 := by
    change |gR.val.det| = 1; rw [hdet1, abs_one]
  -- Bound ‖denom gR z‖ ≤ B
  have hden_norm : ‖UpperHalfPlane.denom gR z‖ ≤ B := by
    have him := UpperHalfPlane.im_smul_eq_div_normSq gR z
    have hwim_eq : (gR • z).im = (g • z).im := rfl
    rw [hwim_eq, hdet_abs, one_mul] at him
    have hns_pos : 0 < Complex.normSq (UpperHalfPlane.denom gR z) :=
      Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero gR z)
    have hns_le : Complex.normSq (UpperHalfPlane.denom gR z) ≤ Y / y₀ := by
      have h1 : y₀ * Complex.normSq (UpperHalfPlane.denom gR z) ≤ z.im := by
        rw [him, le_div_iff₀ hns_pos] at hwim1
        nlinarith
      rw [le_div_iff₀ hy₀]
      linarith
    have hsq : ‖UpperHalfPlane.denom gR z‖ ^ 2 ≤ Y / y₀ := by
      rw [← Complex.normSq_eq_norm_sq]; exact hns_le
    have h1 : ‖UpperHalfPlane.denom gR z‖ ≤ Real.sqrt (Y / y₀) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    dsimp only [B]; linarith
  -- Bound ‖num gR z‖ ≤ K
  have hnum_norm : ‖UpperHalfPlane.num gR z‖ ≤ K := by
    have hsmul : ((gR • z : ℍ) : ℂ) = UpperHalfPlane.num gR z / UpperHalfPlane.denom gR z :=
      UpperHalfPlane.coe_smul_of_det_pos hdet_pos z
    have hne : UpperHalfPlane.denom gR z ≠ 0 := UpperHalfPlane.denom_ne_zero gR z
    have hnum_eq : UpperHalfPlane.num gR z = ((g • z : ℍ) : ℂ) * UpperHalfPlane.denom gR z := by
      change UpperHalfPlane.num gR z = ((gR • z : ℍ) : ℂ) * UpperHalfPlane.denom gR z
      rw [hsmul, div_mul_cancel₀ _ hne]
    rw [hnum_eq, norm_mul]
    have hw_norm : ‖((g • z : ℍ) : ℂ)‖ ≤ Real.sqrt (M ^ 2 + Y ^ 2) + 1 := by
      have hns : Complex.normSq ((g • z : ℍ) : ℂ) ≤ M ^ 2 + Y ^ 2 := by
        rw [Complex.normSq_apply]
        have hre : ((g • z : ℍ) : ℂ).re = (g • z).re := rfl
        have him2 : ((g • z : ℍ) : ℂ).im = (g • z).im := rfl
        rw [hre, him2]
        have h1 : (g • z).re ^ 2 ≤ M ^ 2 := by
          have hle := abs_le.mp hwre
          nlinarith
        have h2 : (g • z).im ^ 2 ≤ Y ^ 2 := by nlinarith
        nlinarith
      have h1 : ‖((g • z : ℍ) : ℂ)‖ ≤ Real.sqrt (M ^ 2 + Y ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
        exact Real.sqrt_le_sqrt hns
      linarith
    have hBnn : 0 ≤ B := by dsimp only [B]; positivity
    exact mul_le_mul hw_norm hden_norm (norm_nonneg _) (by positivity)
  -- Helper: from ‖(p : ℂ) * z + (q : ℂ)‖ ≤ R₀ get |p| ≤ R₀ / y₀ and |q| ≤ (R₀ / y₀) * |M| + R₀
  have hbound_pair : ∀ (p q : ℤ) (R₀ : ℝ), 0 ≤ R₀ →
      ‖(p : ℂ) * (z : ℂ) + (q : ℂ)‖ ≤ R₀ →
      |(p : ℝ)| ≤ R₀ / y₀ ∧ |(q : ℝ)| ≤ (R₀ / y₀) * |M| + R₀ := by
    intro p q R₀ hR₀ hnorm
    have him_le : |((p : ℂ) * (z : ℂ) + (q : ℂ)).im| ≤ R₀ :=
      le_trans (Complex.abs_im_le_norm _) hnorm
    have hre_le : |((p : ℂ) * (z : ℂ) + (q : ℂ)).re| ≤ R₀ :=
      le_trans (Complex.abs_re_le_norm _) hnorm
    have him_eq : ((p : ℂ) * (z : ℂ) + (q : ℂ)).im = (p : ℝ) * z.im := by
      simp [Complex.add_im, Complex.mul_im]
    have hre_eq : ((p : ℂ) * (z : ℂ) + (q : ℂ)).re = (p : ℝ) * z.re + (q : ℝ) := by
      simp [Complex.add_re, Complex.mul_re]
    rw [him_eq, abs_mul, abs_of_pos z.im_pos] at him_le
    rw [hre_eq] at hre_le
    have hp : |(p : ℝ)| ≤ R₀ / y₀ := by
      rw [le_div_iff₀ hy₀]
      calc |(p : ℝ)| * y₀ ≤ |(p : ℝ)| * z.im := mul_le_mul_of_nonneg_left hzim1 (abs_nonneg _)
        _ ≤ R₀ := him_le
    have hq : |(q : ℝ)| ≤ (R₀ / y₀) * |M| + R₀ := by
      have htri : |(q : ℝ)| ≤ |(p : ℝ) * z.re + (q : ℝ)| + |(p : ℝ) * z.re| := by
        have := abs_add_le ((p : ℝ) * z.re + (q : ℝ)) (-((p : ℝ) * z.re))
        have hsimp : (p : ℝ) * z.re + (q : ℝ) + -((p : ℝ) * z.re) = (q : ℝ) := by ring
        rw [hsimp, abs_neg] at this
        exact this
      rw [abs_mul] at htri
      have hM : |z.re| ≤ |M| := le_trans hzre (le_abs_self M)
      have hmul : |(p : ℝ)| * |z.re| ≤ (R₀ / y₀) * |M| :=
        mul_le_mul hp hM (abs_nonneg _) (by positivity)
      linarith
    exact ⟨hp, hq⟩
  have hBnn : 0 ≤ B := by dsimp only [B]; positivity
  have hKnn : 0 ≤ K := by dsimp only [K, B]; positivity
  have hcd := hbound_pair (g 1 0) (g 1 1) B hBnn hden_norm
  have hab := hbound_pair (g 0 0) (g 0 1) K hKnn hnum_norm
  have hN_ge : max (B / y₀) (K / y₀) + (max (B / y₀) (K / y₀) * |M| + max B K) ≤ (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [Int.le_ceil (max (B / y₀) (K / y₀) + (max (B / y₀) (K / y₀) * |M| + max B K))]
  have hMnn : 0 ≤ |M| := abs_nonneg M
  have hmx_nn : 0 ≤ max (B / y₀) (K / y₀) := le_trans (by positivity) (le_max_left _ _)
  intro i j
  have hreal : |(g i j : ℝ)| ≤ (N : ℝ) := by
    fin_cases i <;> fin_cases j
    · exact le_trans hab.1 (le_trans (le_max_right _ _) (by nlinarith [le_max_left B K]))
    · calc |(g 0 1 : ℝ)| ≤ (K / y₀) * |M| + K := hab.2
        _ ≤ max (B / y₀) (K / y₀) * |M| + max B K := by gcongr; exact le_max_right _ _; exact le_max_right _ _
        _ ≤ (N : ℝ) := by linarith
    · exact le_trans hcd.1 (le_trans (le_max_left _ _) (by nlinarith [le_max_left B K]))
    · calc |(g 1 1 : ℝ)| ≤ (B / y₀) * |M| + B := hcd.2
        _ ≤ max (B / y₀) (K / y₀) * |M| + max B K := by gcongr; exact le_max_left _ _; exact le_max_left _ _
        _ ≤ (N : ℝ) := by linarith
  exact_mod_cast hreal

/-- Only finitely many `g ∈ Gpos` satisfy `(g • ModularGroup.fd) ∩ boxR R ≠ ∅`. -/
lemma finite_Gpos_fd_to_boxR {R : ℝ} (hR : 2 ≤ R) :
    {g : SL(2, ℤ) | g ∈ Gpos ∧ ∃ z ∈ ModularGroup.fd, g • z ∈ boxR R}.Finite := by
  refine (finite_smul_box_to_box 1 (1 / 2) (2 * R + 2) (by norm_num)).subset ?_
  rintro g ⟨_, z, hzfd, hgz⟩
  refine ⟨z, le_trans hzfd.2 (by norm_num), ?_, ?_, hgz.1, hgz.2.1, hgz.2.2⟩
  · have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hzfd
    nlinarith [z.im_pos]
  · by_cases hc : g 1 0 = 0
    · have him := im_smul_eq_of_c_zero g hc z
      linarith [hgz.2.2]
    · have hc_inv : g⁻¹ 1 0 ≠ 0 := by
        intro h0
        have hneg : g⁻¹ 1 0 = -(g 1 0) := by
          change (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate 1 0 = -(g 1 0)
          simp [Matrix.adjugate_fin_two]
        rw [hneg] at h0
        exact hc (neg_eq_zero.mp h0)
      have hle := im_smul_le_inv_of_c_ne_zero g⁻¹ hc_inv (g • z)
      rw [inv_smul_smul] at hle
      have hinv_le : (g • z).im⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (g • z).im_pos (by norm_num)]
        linarith [hgz.2.1]
      linarith

/-- Local finiteness of `g ∈ Gpos` mapping a neighborhood of `τ₀` into `boxR R`. -/
lemma exists_nbhd_finset_Gpos {R : ℝ} (_hR : 2 ≤ R) (τ₀ : ℍ) :
    ∃ (U : Set ℂ) (F : Finset SL(2, ℤ)),
      IsOpen U ∧ (τ₀ : ℂ) ∈ U ∧ (∃ hU_sub : U ⊆ {z : ℂ | 0 < z.im},
      (∀ g ∈ F, g ∈ Gpos) ∧
      ∀ g ∈ Gpos, ∀ (z : ℂ) (hz : z ∈ U),
        g • (⟨z, hU_sub hz⟩ : ℍ) ∈ boxR R → g ∈ F) := by
  let M : ℝ := max (|τ₀.re| + 1) 1
  let y₀ : ℝ := min (τ₀.im / 2) (1 / 2)
  let Y : ℝ := max (2 * τ₀.im) (2 * R + 2)
  have hy₀ : 0 < y₀ := lt_min (by linarith [τ₀.im_pos]) (by norm_num)
  let Sset : Set SL(2, ℤ) := {g : SL(2, ℤ) | g ∈ Gpos ∧ ∃ z : ℍ,
      |z.re| ≤ M ∧ y₀ ≤ z.im ∧ z.im ≤ Y ∧
      |(g • z).re| ≤ M ∧ y₀ ≤ (g • z).im ∧ (g • z).im ≤ Y}
  have hSfin : Sset.Finite :=
    (finite_smul_box_to_box M y₀ Y hy₀).subset fun g hg => hg.2
  let U : Set ℂ := {z : ℂ | |z.re - τ₀.re| < 1 ∧ τ₀.im / 2 < z.im ∧ z.im < 2 * τ₀.im}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | |z.re - τ₀.re| < 1} :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
    have h2 : IsOpen {z : ℂ | τ₀.im / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h3 : IsOpen {z : ℂ | z.im < 2 * τ₀.im} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter h3)
  have hU_mem : (τ₀ : ℂ) ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · change |τ₀.re - τ₀.re| < 1; simp
    · change τ₀.im / 2 < τ₀.im; linarith [τ₀.im_pos]
    · change τ₀.im < 2 * τ₀.im; linarith [τ₀.im_pos]
  have hU_sub : U ⊆ {z : ℂ | 0 < z.im} := fun z hz => by
    change 0 < z.im; linarith [hz.2.1, τ₀.im_pos]
  refine ⟨U, hSfin.toFinset, hU_open, hU_mem, hU_sub, fun g hg => (hSfin.mem_toFinset.mp hg).1, ?_⟩
  intro g hg z hz hgz
  rw [hSfin.mem_toFinset]
  refine ⟨hg, ⟨z, hU_sub hz⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htri : |z.re| ≤ |z.re - τ₀.re| + |τ₀.re| := by
      have := abs_add_le (z.re - τ₀.re) τ₀.re
      simpa using this
    change |z.re| ≤ M
    exact le_trans (by linarith [hz.1]) (le_max_left _ _)
  · change y₀ ≤ z.im
    exact le_trans (min_le_left _ _) hz.2.1.le
  · change z.im ≤ Y
    exact le_trans hz.2.2.le (le_max_left _ _)
  · exact le_trans hgz.1 (le_max_right _ _)
  · exact le_trans (min_le_right _ _) hgz.2.1
  · exact le_trans hgz.2.2 (le_max_right _ _)

/-- Orbit sum `Splus R hR z = ∑'_{g ∈ Gpos} betaR R hR (g • z)`. -/
noncomputable def Splus (R : ℝ) (hR : 2 ≤ R) (z : ℂ) : ℝ :=
  if hz : 0 < z.im then
    ∑' g : Gpos, betaR R hR ((g.1 • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ)
  else 0

lemma Splus_eq_finset_sum {R : ℝ} (hR : 2 ≤ R) {F : Finset SL(2, ℤ)}
    (hF_sub : ∀ g ∈ F, g ∈ Gpos) {τ : ℍ}
    (hF_cover : ∀ g ∈ Gpos, g • τ ∈ boxR R → g ∈ F) :
    Splus R hR (τ : ℂ) = ∑ g ∈ F, betaR R hR ((g • τ : ℍ) : ℂ) := by
  have hz : 0 < (τ : ℂ).im := τ.im_pos
  simp only [Splus, dif_pos hz]
  let emb : {x // x ∈ F} ↪ Gpos :=
    ⟨fun x => ⟨x.1, hF_sub x.1 x.2⟩, fun a b h => by
      cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h⟩
  let Fsub : Finset Gpos := F.attach.map emb
  have hsupp : ∀ g : Gpos, g ∉ Fsub → betaR R hR ((g.1 • τ : ℍ) : ℂ) = 0 := by
    intro g hg
    apply betaR_eq_zero_of_not_mem_boxR hR
    intro hmem
    apply hg
    have hgF : g.1 ∈ F := hF_cover g.1 g.2 hmem
    rw [Finset.mem_map]
    exact ⟨⟨g.1, hgF⟩, Finset.mem_attach _ _, rfl⟩
  rw [tsum_eq_sum hsupp, Finset.sum_map]
  exact Finset.sum_attach F (fun g => betaR R hR ((g • τ : ℍ) : ℂ))

open Classical in
lemma Splus_smul {R : ℝ} (hR : 2 ≤ R) (g₀ : SL(2, ℤ)) (τ : ℍ) :
    Splus R hR ((g₀ • τ : ℍ) : ℂ) = Splus R hR (τ : ℂ) := by
  have hz1 : 0 < ((g₀ • τ : ℍ) : ℂ).im := (g₀ • τ).im_pos
  have hz2 : 0 < (τ : ℂ).im := τ.im_pos
  simp only [Splus, dif_pos hz1, dif_pos hz2]
  -- Bijection on Gpos given by g ↦ ±(g * g₀) ∈ Gpos
  let act : Gpos → Gpos := fun g =>
    if h : g.1 * g₀ ∈ Gpos then ⟨g.1 * g₀, h⟩
    else ⟨-(g.1 * g₀), (mem_Gpos_or_neg (g.1 * g₀)).resolve_left h⟩
  let actInv : Gpos → Gpos := fun g =>
    if h : g.1 * g₀⁻¹ ∈ Gpos then ⟨g.1 * g₀⁻¹, h⟩
    else ⟨-(g.1 * g₀⁻¹), (mem_Gpos_or_neg (g.1 * g₀⁻¹)).resolve_left h⟩
  have hleft : Function.LeftInverse actInv act := by
    intro g
    apply Subtype.ext
    dsimp only [act, actInv]
    split_ifs with h1 h2 h3
    · simp [mul_assoc]
    · exfalso; apply h2; simp [mul_assoc, g.2]
    · exfalso; apply neg_not_mem_Gpos g.2
      have : -(g.1 * g₀) * g₀⁻¹ = -g.1 := by simp [mul_assoc]
      rwa [this] at h3
    · simp [mul_assoc]
  have hright : Function.RightInverse actInv act := by
    intro g
    apply Subtype.ext
    dsimp only [act, actInv]
    split_ifs with h1 h2 h3
    · simp [mul_assoc]
    · exfalso; apply h2; simp [mul_assoc, g.2]
    · exfalso; apply neg_not_mem_Gpos g.2
      have : -(g.1 * g₀⁻¹) * g₀ = -g.1 := by simp [mul_assoc]
      rwa [this] at h3
    · simp [mul_assoc]
  let e : Gpos ≃ Gpos := ⟨act, actInv, hleft, hright⟩
  rw [← e.symm.tsum_eq]
  congr 1
  ext g
  dsimp only [e, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, actInv]
  split_ifs with h1
  · have hmul : (g.1 * g₀⁻¹) • (g₀ • τ) = g.1 • τ := by rw [mul_smul, inv_smul_smul]
    change betaR R hR (((g.1 * g₀⁻¹) • (g₀ • τ) : ℍ) : ℂ) = betaR R hR ((g.1 • τ : ℍ) : ℂ)
    rw [hmul]
  · have hmul : (-(g.1 * g₀⁻¹)) • (g₀ • τ) = g.1 • τ := by
      rw [neg_smul_uhp, mul_smul, inv_smul_smul]
    change betaR R hR (((-(g.1 * g₀⁻¹)) • (g₀ • τ) : ℍ) : ℂ) = betaR R hR ((g.1 • τ : ℍ) : ℂ)
    rw [hmul]

lemma contDiffOn_Splus {R : ℝ} (hR : 2 ≤ R) :
    ContDiffOn ℝ ∞ (Splus R hR) {z : ℂ | 0 < z.im} := by
  intro z hz
  let τ₀ : ℍ := ⟨z, hz⟩
  rcases exists_nbhd_finset_Gpos hR τ₀ with ⟨U, F, hU_open, hU_mem, hU_sub, hF_sub, hF_cov⟩
  have hev : Splus R hR =ᶠ[𝓝 z]
      fun w : ℂ => ∑ g ∈ F, betaR R hR ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ) := by
    filter_upwards [hU_open.mem_nhds hU_mem] with w hw
    let τw : ℍ := ⟨w, hU_sub hw⟩
    have hEq := Splus_eq_finset_sum hR hF_sub (τ := τw) (fun g hg hmem => hF_cov g hg w hw hmem)
    rw [hEq]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hof : UpperHalfPlane.ofComplex w = τw := UpperHalfPlane.ofComplex_apply τw
    rw [hof]
  have hsum_c : ContDiffAt ℝ ∞
      (fun w : ℂ => ∑ g ∈ F, betaR R hR ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z := by
    refine ContDiffAt.sum fun g _ => ?_
    let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
    let gR : GL (Fin 2) ℝ := gSL.toGL
    have hdet1 : gR.val.det = 1 := gSL.det_coe
    have hdet : 0 < gR.val.det := by linarith
    have hφ_c : ContDiffAt ℝ ∞ (fun w : ℂ => ((gR • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z :=
      ((UpperHalfPlane.analyticAt_smul hdet τ₀).contDiffAt.of_le le_top).restrict_scalars ℝ
    exact (contDiff_betaR R hR).contDiffAt.comp z hφ_c
  exact (hsum_c.congr_of_eventuallyEq hev).contDiffWithinAt

lemma Splus_ge_one_of_mem_fd {R : ℝ} (hR : 2 ≤ R) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (him : τ.im ≤ 2 * R + 1) :
    1 ≤ Splus R hR (τ : ℂ) := by
  rcases exists_nbhd_finset_Gpos hR τ with ⟨U, F, _, hU_mem, _, hF_sub, hF_cov⟩
  have hEq := Splus_eq_finset_sum hR hF_sub (τ := τ) (fun g hg hmem => hF_cov g hg (τ : ℂ) hU_mem hmem)
  rw [hEq]
  have h1_box : (1 : SL(2, ℤ)) • τ ∈ boxR R := by
    rw [one_smul]
    refine ⟨le_trans hτ.2 (by norm_num), ?_, by linarith⟩
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    nlinarith [τ.im_pos]
  have h1_mem : (1 : SL(2, ℤ)) ∈ F := hF_cov 1 one_mem_Gpos (τ : ℂ) hU_mem h1_box
  have hbeta1 : betaR R hR (((1 : SL(2, ℤ)) • τ : ℍ) : ℂ) = 1 := by
    rw [one_smul]
    apply betaR_eq_one_of_mem hR hτ.2 _ him
    change 3 / 4 ≤ τ.im
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    nlinarith [τ.im_pos]
  calc (1 : ℝ) = betaR R hR (((1 : SL(2, ℤ)) • τ : ℍ) : ℂ) := hbeta1.symm
    _ ≤ ∑ g ∈ F, betaR R hR ((g • τ : ℍ) : ℂ) :=
        Finset.single_le_sum (f := fun g : SL(2, ℤ) => betaR R hR ((g • τ : ℍ) : ℂ))
          (fun g _ => betaR_nonneg R hR _) h1_mem

/-- Partition of unity function `thetaR R hR z = phiR R z * betaR R hR z / Splus R hR z`. -/
noncomputable def thetaR (R : ℝ) (hR : 2 ≤ R) (z : ℂ) : ℝ :=
  if Splus R hR z = 0 then 0 else phiR R z * betaR R hR z / Splus R hR z

lemma thetaR_eq_zero_of_outside {R : ℝ} (hR : 2 ≤ R) {z : ℂ}
    (hout : 1 ≤ |z.re| ∨ z.im ≤ 1 / 2 ∨ 2 * R + 5 / 4 ≤ z.im) :
    thetaR R hR z = 0 := by
  unfold thetaR
  split_ifs
  · rfl
  · rw [betaR_eq_zero_of_outside hR hout, mul_zero, zero_div]

lemma thetaR_eq_zero_of_not_mem_boxR {R : ℝ} (hR : 2 ≤ R) {τ : ℍ} (hτ : τ ∉ boxR R) :
    thetaR R hR (τ : ℂ) = 0 := by
  unfold thetaR
  split_ifs
  · rfl
  · rw [betaR_eq_zero_of_not_mem_boxR hR hτ, mul_zero, zero_div]

lemma contDiffOn_thetaR {R : ℝ} (hR : 2 ≤ R) :
    ContDiffOn ℝ ∞ (thetaR R hR) {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  let τ : ℍ := ⟨z, hz⟩
  rcases ModularGroup.exists_smul_mem_fd τ with ⟨g₀, hg₀⟩
  by_cases him : (g₀ • τ).im ≤ 2 * R + 1 / 2
  · have hSge : 1 ≤ Splus R hR z := by
      have := Splus_ge_one_of_mem_fd hR hg₀ (by linarith)
      rwa [Splus_smul] at this
    have hScont : ContinuousAt (Splus R hR) z :=
      ((contDiffOn_Splus hR).contDiffAt (hopen.mem_nhds hz)).continuousAt
    have hSpos : ∀ᶠ w in 𝓝 z, 0 < Splus R hR w :=
      hScont.eventually (isOpen_Ioi.mem_nhds (by show (0 : ℝ) < Splus R hR z; linarith))
    have hev : thetaR R hR =ᶠ[𝓝 z] fun w => phiR R w * betaR R hR w / Splus R hR w := by
      filter_upwards [hSpos] with w hw
      simp [thetaR, hw.ne']
    have hquot : ContDiffAt ℝ ∞ (fun w => phiR R w * betaR R hR w / Splus R hR w) z := by
      have h1 : ContDiffAt ℝ ∞ (phiR R) z := (contDiffOn_phiR hR).contDiffAt (hopen.mem_nhds hz)
      have h2 : ContDiffAt ℝ ∞ (betaR R hR) z := (contDiff_betaR R hR).contDiffAt
      have h3 : ContDiffAt ℝ ∞ (Splus R hR) z := (contDiffOn_Splus hR).contDiffAt (hopen.mem_nhds hz)
      exact (h1.mul h2).div h3 (by linarith)
    exact (hquot.congr_of_eventuallyEq hev).contDiffWithinAt
  · push Not at him
    let gSL : SL(2, ℝ) := g₀.map (Int.castRingHom ℝ)
    let gR : GL (Fin 2) ℝ := gSL.toGL
    have hdet1 : gR.val.det = 1 := gSL.det_coe
    have hdet : 0 < gR.val.det := by linarith
    let φ : ℂ → ℂ := fun w => ((gR • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hcont_im : ContinuousAt (fun w : ℂ => (φ w).im) z :=
      Complex.continuous_im.continuousAt.comp (UpperHalfPlane.analyticAt_smul hdet τ).continuousAt
    have hval_im : (φ z).im = (g₀ • τ).im := by
      change ((g₀ • UpperHalfPlane.ofComplex (τ : ℂ) : ℍ) : ℂ).im = (g₀ • τ).im
      rw [UpperHalfPlane.ofComplex_apply]; rfl
    have hev_hi : ∀ᶠ w in 𝓝 z, 0 < w.im ∧ 2 * R < (φ w).im :=
      Filter.Eventually.and (hopen.mem_nhds hz)
        (hcont_im.eventually (isOpen_Ioi.mem_nhds (by show 2 * R < (φ z).im; rw [hval_im]; linarith)))
    have hev_zero : thetaR R hR =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hev_hi] with w ⟨hwpos, hwhi⟩
      let τw : ℍ := ⟨w, hwpos⟩
      have hφw : (φ w).im = (g₀ • τw).im := by
        change ((g₀ • UpperHalfPlane.ofComplex (τw : ℂ) : ℍ) : ℂ).im = (g₀ • τw).im
        rw [UpperHalfPlane.ofComplex_apply]; rfl
      rw [hφw] at hwhi
      have hphi0 : phiR R w = 0 := by
        have h1 : 1 < (g₀ • τw).im := by linarith
        change phiR R (τw : ℂ) = 0
        rw [phiR_eq_of_one_lt_im h1]
        apply psiBump_zero_of_ge
        rw [le_div_iff₀ (by linarith)]
        linarith
      simp [thetaR, hphi0]
    exact (contDiffAt_const.congr_of_eventuallyEq hev_zero).contDiffWithinAt

lemma sum_thetaR_eq_phiR {R : ℝ} (hR : 2 ≤ R) {F : Finset SL(2, ℤ)}
    (hF_sub : ∀ g ∈ F, g ∈ Gpos)
    (hF_cover : ∀ g ∈ Gpos, ∀ z ∈ ModularGroup.fd, g • z ∈ boxR R → g ∈ F)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    ∑ g ∈ F, thetaR R hR ((g • τ : ℍ) : ℂ) = phiR R (τ : ℂ) := by
  have hS_eq : Splus R hR (τ : ℂ) = ∑ g ∈ F, betaR R hR ((g • τ : ℍ) : ℂ) :=
    Splus_eq_finset_sum hR hF_sub (fun g hg hmem => hF_cover g hg τ hτ hmem)
  by_cases hS0 : Splus R hR (τ : ℂ) = 0
  · have hphi0 : phiR R (τ : ℂ) = 0 := by
      by_cases him : τ.im ≤ 2 * R + 1
      · linarith [Splus_ge_one_of_mem_fd hR hτ him]
      · rw [phiR_eq_on_fd hR hτ]
        apply psiBump_zero_of_ge
        rw [le_div_iff₀ (by linarith)]
        linarith
    rw [hphi0]
    apply Finset.sum_eq_zero
    intro g _
    rw [thetaR, Splus_smul, hS0, if_pos rfl]
  · calc ∑ g ∈ F, thetaR R hR ((g • τ : ℍ) : ℂ)
        = ∑ g ∈ F, phiR R (τ : ℂ) * betaR R hR ((g • τ : ℍ) : ℂ) / Splus R hR (τ : ℂ) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [thetaR, Splus_smul, phiR_smul, if_neg hS0]
      _ = phiR R (τ : ℂ) * (∑ g ∈ F, betaR R hR ((g • τ : ℍ) : ℂ)) / Splus R hR (τ : ℂ) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = phiR R (τ : ℂ) := by rw [← hS_eq, mul_div_cancel_right₀ _ hS0]

lemma sum_hypLap_thetaR_eq_hypLap_phiR {R : ℝ} (hR : 2 ≤ R) {F : Finset SL(2, ℤ)}
    (hF_sub : ∀ g ∈ F, g ∈ Gpos)
    (hF_cover : ∀ g ∈ Gpos, ∀ z ∈ ModularGroup.fd, g • z ∈ boxR R → g ∈ F)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fdo) :
    ∑ g ∈ F, hypLap (thetaR R hR) ((g • τ : ℍ) : ℂ) = hypLap (phiR R) (τ : ℂ) := by
  have hopen_fdo : IsOpen ((↑) '' ModularGroup.fdo : Set ℂ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ ModularGroup.isOpen_fdo
  have hmem : (τ : ℂ) ∈ ((↑) '' ModularGroup.fdo : Set ℂ) := ⟨τ, hτ, rfl⟩
  have hev : phiR R =ᶠ[𝓝 (τ : ℂ)]
      fun z : ℂ => ∑ g ∈ F, thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ) := by
    filter_upwards [hopen_fdo.mem_nhds hmem] with z hz
    rcases hz with ⟨w, hw, rfl⟩
    have hEq := sum_thetaR_eq_phiR hR hF_sub hF_cover (ModularGroup.fdo_subset_fd hw)
    rw [← hEq]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [UpperHalfPlane.ofComplex_apply]
  have hfd2 : fderiv ℝ (fderiv ℝ (phiR R)) (τ : ℂ) =
      fderiv ℝ (fderiv ℝ (fun z : ℂ => ∑ g ∈ F, thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)))
        (τ : ℂ) := by
    have hfd1 : fderiv ℝ (phiR R) =ᶠ[𝓝 (τ : ℂ)]
        fderiv ℝ (fun z : ℂ => ∑ g ∈ F, thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) := by
      filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hev] with w hw
      exact Filter.EventuallyEq.fderiv_eq hw
    exact Filter.EventuallyEq.fderiv_eq hfd1
  have hlap_eq : Laplacian.laplacian (phiR R) (τ : ℂ) =
      Laplacian.laplacian (fun z : ℂ => ∑ g ∈ F, thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ))
        (τ : ℂ) := by
    rw [laplacian_eq_pxx_add_pyy, laplacian_eq_pxx_add_pyy, pxx, pyy, pxx, pyy,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfd2]
  -- Linearity of fderiv twice on finite sum of smooth functions
  have hterm_sm : ∀ g ∈ F, ContDiffAt ℝ 2
      (fun z : ℂ => thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (τ : ℂ) := by
    intro g _
    let gSL : SL(2, ℝ) := g.map (Int.castRingHom ℝ)
    let gR : GL (Fin 2) ℝ := gSL.toGL
    have hdet1 : gR.val.det = 1 := gSL.det_coe
    have hdet : 0 < gR.val.det := by linarith
    have hφ_c : ContDiffAt ℝ 2 (fun z : ℂ => ((gR • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (τ : ℂ) :=
      ((UpperHalfPlane.analyticAt_smul hdet τ).contDiffAt.of_le le_top).restrict_scalars ℝ
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hth_c : ContDiffAt ℝ 2 (thetaR R hR) ((g • τ : ℍ) : ℂ) :=
      ((contDiffOn_thetaR hR).contDiffAt (hopen.mem_nhds (g • τ).im_pos)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hEq_at : ((gR • UpperHalfPlane.ofComplex (τ : ℂ) : ℍ) : ℂ) = ((g • τ : ℍ) : ℂ) := by
      rw [UpperHalfPlane.ofComplex_apply]; rfl
    rw [← hEq_at] at hth_c
    exact hth_c.comp (τ : ℂ) hφ_c
  have hlap_sum : Laplacian.laplacian
      (fun z : ℂ => ∑ g ∈ F, thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (τ : ℂ) =
      ∑ g ∈ F, Laplacian.laplacian
        (fun z : ℂ => thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (τ : ℂ) := by
    have hfd_sum_ev : fderiv ℝ
        (fun z : ℂ => ∑ g ∈ F, thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) =ᶠ[𝓝 (τ : ℂ)]
        fun z : ℂ => ∑ g ∈ F, fderiv ℝ (fun w : ℂ => thetaR R hR ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z := by
      have hall : ∀ g ∈ F, ∀ᶠ z in 𝓝 (τ : ℂ),
          DifferentiableAt ℝ (fun w : ℂ => thetaR R hR ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z := by
        intro g hg
        have h1 : ContDiffAt ℝ 1 (fun w : ℂ => thetaR R hR ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) (τ : ℂ) :=
          (hterm_sm g hg).of_le (by norm_num)
        exact (h1.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hall_fin : ∀ᶠ z in 𝓝 (τ : ℂ), ∀ g ∈ F,
          DifferentiableAt ℝ (fun w : ℂ => thetaR R hR ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z :=
        Filter.eventually_all_finset F |>.mpr hall
      filter_upwards [hall_fin] with z hz
      exact fderiv_fun_sum hz
    have hfd2_sum : fderiv ℝ (fderiv ℝ
        (fun z : ℂ => ∑ g ∈ F, thetaR R hR ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ))) (τ : ℂ) =
        ∑ g ∈ F, fderiv ℝ (fderiv ℝ
          (fun w : ℂ => thetaR R hR ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ))) (τ : ℂ) := by
      rw [Filter.EventuallyEq.fderiv_eq hfd_sum_ev]
      refine fderiv_fun_sum fun g hg => ?_
      exact ((hterm_sm g hg).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
    simp_rw [laplacian_eq_pxx_add_pyy, pxx, pyy, iteratedFDeriv_two_apply]
    rw [hfd2_sum]
    simp [Finset.sum_add_distrib]
  rw [hypLap, hlap_eq, hlap_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact (hypLap_smul (contDiffOn_thetaR hR) g τ).symm

/-- Unfolding integral from `fd` to `ℍ` using a finite `Gpos` cover of `boxR R`. -/
lemma unfolding_integral {R : ℝ} (_hR : 2 ≤ R) {F : Finset SL(2, ℤ)}
    (hF_sub : ∀ g ∈ F, g ∈ Gpos)
    (hF_cover : ∀ g ∈ Gpos, ∀ z ∈ ModularGroup.fd, g • z ∈ boxR R → g ∈ F)
    {χ Φ H : ℂ → ℝ}
    (hχ_cont : ContinuousOn χ {z : ℂ | 0 < z.im})
    (hχ_supp : ∀ τ : ℍ, τ ∉ boxR R → χ (τ : ℂ) = 0)
    (hH_cont : ContinuousOn H {z : ℂ | 0 < z.im})
    (hH_inv : ∀ (g : SL(2, ℤ)) (τ : ℍ), H ((g • τ : ℍ) : ℂ) = H (τ : ℂ))
    (hΦ_sum : ∀ τ ∈ ModularGroup.fdo, Φ (τ : ℂ) = ∑ g ∈ F, χ ((g • τ : ℍ) : ℂ)) :
    ∫ τ in ModularGroup.fd, Φ (τ : ℂ) * H (τ : ℂ) =
      ∫ τ : ℍ, χ (τ : ℂ) * H (τ : ℂ) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hχH_cont : Continuous (fun τ : ℍ => χ (τ : ℂ) * H (τ : ℂ)) := by
    have hc1 : Continuous (fun τ : ℍ => χ (τ : ℂ)) :=
      hχ_cont.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
    have hc2 : Continuous (fun τ : ℍ => H (τ : ℂ)) :=
      hH_cont.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
    exact hc1.mul hc2
  have hbox_comp : IsCompact (boxR R) := by
    have hcomp_prod : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) (2 * R + 2)) :=
      isCompact_Icc.prod isCompact_Icc
    have himg : UpperHalfPlane.coe '' boxR R =
        (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) (2 * R + 2)) := by
      ext z
      simp only [Set.mem_image, boxR, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨(τ.re, τ.im), ⟨abs_le.mp h1, h2, h3⟩, Complex.re_add_im (τ : ℂ)⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy1, hy2⟩, rfl⟩
        have hypos : 0 < y := by linarith
        refine ⟨⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hypos]⟩, ?_, rfl⟩
        refine ⟨abs_le.mpr ?_, ?_, ?_⟩
        · change -1 ≤ ((x : ℂ) + (y : ℂ) * Complex.I).re ∧ ((x : ℂ) + (y : ℂ) * Complex.I).re ≤ 1
          simp [hx.1, hx.2]
        · change 1 / 2 ≤ ((x : ℂ) + (y : ℂ) * Complex.I).im
          simpa using hy1
        · change ((x : ℂ) + (y : ℂ) * Complex.I).im ≤ 2 * R + 2
          simp [hy2]
    have hcomp_coe : IsCompact (UpperHalfPlane.coe '' boxR R) := by
      rw [himg]; exact hcomp_prod.image (by fun_prop)
    exact UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_iff.mpr hcomp_coe
  have hχH_int : Integrable (fun τ : ℍ => χ (τ : ℂ) * H (τ : ℂ)) := by
    refine hχH_cont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hbox_comp ?_
    intro τ hτ
    by_contra hnot
    exact hτ (by simp [hχ_supp τ hnot])
  -- Measure-preserving action of SL(2, ℤ) on ℍ
  have hmp_smul : ∀ g : SL(2, ℤ), MeasurePreserving (fun τ : ℍ => g • τ) volume volume := by
    intro g
    let gR : GL (Fin 2) ℝ := (g.map (Int.castRingHom ℝ)).toGL
    exact MeasureTheory.measurePreserving_smul gR volume
  -- Every point of boxR R lies in ⋃ g ∈ F, g • fd
  have hbox_cov : boxR R ⊆ ⋃ g ∈ F, g • ModularGroup.fd := by
    intro w hw
    rcases ModularGroup.exists_smul_mem_fd w with ⟨δ, hδ⟩
    rcases mem_Gpos_or_neg δ⁻¹ with hg | hg
    · have hgw : δ⁻¹ • (δ • w) = w := inv_smul_smul δ w
      have hmemF : δ⁻¹ ∈ F := hF_cover δ⁻¹ hg (δ • w) hδ (hgw.symm ▸ hw)
      exact Set.mem_biUnion hmemF ⟨δ • w, hδ, hgw⟩
    · have hgw : (-δ⁻¹) • (δ • w) = w := by rw [neg_smul_uhp, inv_smul_smul]
      have hmemF : -δ⁻¹ ∈ F := hF_cover (-δ⁻¹) hg (δ • w) hδ (hgw.symm ▸ hw)
      exact Set.mem_biUnion hmemF ⟨δ • w, hδ, hgw⟩
  -- The boundary ⋃ g ∈ F, g • (fd \ fdo) has measure zero
  have hbd_null : volume (⋃ g ∈ F, g • (ModularGroup.fd \ ModularGroup.fdo)) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet F)).mpr fun g _ => ?_
    have hsm : volume (g • (ModularGroup.fd \ ModularGroup.fdo)) =
        volume (ModularGroup.fd \ ModularGroup.fdo) := by
      let gR : GL (Fin 2) ℝ := (g.map (Int.castRingHom ℝ)).toGL
      have hpre : g • (ModularGroup.fd \ ModularGroup.fdo) =
          (fun τ : ℍ => gR⁻¹ • τ) ⁻¹' (ModularGroup.fd \ ModularGroup.fdo) := by
        ext τ
        simp only [Set.mem_smul_set, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have : gR⁻¹ • (g • z) = z := inv_smul_smul gR z
          rwa [this]
        · intro h
          refine ⟨gR⁻¹ • τ, h, ?_⟩
          exact smul_inv_smul gR τ
      rw [hpre]
      exact MeasureTheory.measure_preimage_smul volume gR⁻¹ (ModularGroup.fd \ ModularGroup.fdo)
    rw [hsm, volume_fd_diff_fdo]
  -- Integral over ℍ equals integral over ⋃ g ∈ F, g • fd (since support ⊆ boxR R ⊆ union)
  have hfull_eq_fd : ∫ τ : ℍ, χ (τ : ℂ) * H (τ : ℂ) =
      ∫ τ in (⋃ g ∈ F, g • ModularGroup.fd), χ (τ : ℂ) * H (τ : ℂ) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_
    have hnotbox : τ ∉ boxR R := fun h => hτ (hbox_cov h)
    simp [hχ_supp τ hnotbox]
  -- Integral over ⋃ g ∈ F, g • fd equals integral over ⋃ g ∈ F, g • fdo (boundary has measure 0)
  have hae_eq : ((⋃ g ∈ F, g • ModularGroup.fdo : Set ℍ) : Set ℍ) =ᵐ[volume]
      (⋃ g ∈ F, g • ModularGroup.fd : Set ℍ) := by
    have hsub1 : (⋃ g ∈ F, g • ModularGroup.fdo) ⊆ (⋃ g ∈ F, g • ModularGroup.fd) :=
      Set.iUnion₂_mono fun g _ => Set.smul_set_mono ModularGroup.fdo_subset_fd
    have hdiff : (⋃ g ∈ F, g • ModularGroup.fd) \ (⋃ g ∈ F, g • ModularGroup.fdo) ⊆
        ⋃ g ∈ F, g • (ModularGroup.fd \ ModularGroup.fdo) := by
      rintro w ⟨hw1, hw2⟩
      simp only [Set.mem_iUnion, exists_prop] at hw1 hw2
      rcases hw1 with ⟨g, hg, z, hzfd, rfl⟩
      refine Set.mem_biUnion hg ⟨z, ⟨hzfd, fun hzfdo => hw2 ⟨g, hg, z, hzfdo, rfl⟩⟩, rfl⟩
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty], measure_mono_null hdiff hbd_null⟩
  have hfull_eq_union : ∫ τ : ℍ, χ (τ : ℂ) * H (τ : ℂ) =
      ∫ τ in (⋃ g ∈ F, g • ModularGroup.fdo), χ (τ : ℂ) * H (τ : ℂ) := by
    rw [hfull_eq_fd, setIntegral_congr_set hae_eq]
  -- Split the finite disjoint union ⋃ g ∈ F, g • fdo
  have hdisj : (F : Set SL(2, ℤ)).PairwiseDisjoint (fun g : SL(2, ℤ) => g • ModularGroup.fdo) :=
    pairwiseDisjoint_Gpos_fdo.subset hF_sub
  have hmeas_g : ∀ g : SL(2, ℤ), MeasurableSet (g • ModularGroup.fdo) := by
    intro g
    let gR : GL (Fin 2) ℝ := (g.map (Int.castRingHom ℝ)).toGL
    have hopen_g : IsOpen (gR • ModularGroup.fdo) :=
      (Homeomorph.smul gR).isOpenMap _ ModularGroup.isOpen_fdo
    exact hopen_g.measurableSet
  rw [hfull_eq_union, integral_biUnion_finset F (fun g _ => hmeas_g g) hdisj
    (fun g _ => hχH_int.integrableOn)]
  -- Change variables τ ↦ g • τ on each piece g • fdo
  have hpiece : ∀ g ∈ F,
      ∫ τ in g • ModularGroup.fdo, χ (τ : ℂ) * H (τ : ℂ) =
        ∫ τ in ModularGroup.fdo, χ ((g • τ : ℍ) : ℂ) * H (τ : ℂ) := by
    intro g _
    let gR : GL (Fin 2) ℝ := (g.map (Int.castRingHom ℝ)).toGL
    have hemb : MeasurableEmbedding (fun τ : ℍ => g • τ) :=
      (Homeomorph.smul gR).measurableEmbedding
    have hmp_s : MeasurePreserving (fun τ : ℍ => g • τ)
        (volume.restrict ModularGroup.fdo) (volume.restrict (g • ModularGroup.fdo)) := by
      have h1 := (hmp_smul g).restrict_preimage_emb hemb (g • ModularGroup.fdo)
      have hpre : (fun τ : ℍ => g • τ) ⁻¹' (g • ModularGroup.fdo) = ModularGroup.fdo := by
        ext τ; simp [Set.mem_smul_set]
      rwa [hpre] at h1
    rw [← hmp_s.integral_comp hemb (fun τ : ℍ => χ (τ : ℂ) * H (τ : ℂ))]
    refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ => ?_
    rw [hH_inv g τ]
  have hint_piece : ∀ g ∈ F,
      IntegrableOn (fun τ : ℍ => χ ((g • τ : ℍ) : ℂ) * H (τ : ℂ)) ModularGroup.fdo := by
    intro g _
    let gR : GL (Fin 2) ℝ := (g.map (Int.castRingHom ℝ)).toGL
    have hemb : MeasurableEmbedding (fun τ : ℍ => g • τ) :=
      (Homeomorph.smul gR).measurableEmbedding
    have hmp_s : MeasurePreserving (fun τ : ℍ => g • τ)
        (volume.restrict ModularGroup.fdo) (volume.restrict (g • ModularGroup.fdo)) := by
      have h1 := (hmp_smul g).restrict_preimage_emb hemb (g • ModularGroup.fdo)
      have hpre : (fun τ : ℍ => g • τ) ⁻¹' (g • ModularGroup.fdo) = ModularGroup.fdo := by
        ext τ; simp [Set.mem_smul_set]
      rwa [hpre] at h1
    have h1 : IntegrableOn (fun τ : ℍ => χ ((g • τ : ℍ) : ℂ) * H ((g • τ : ℍ) : ℂ))
        ModularGroup.fdo :=
      (hmp_s.integrable_comp_emb hemb (g := fun τ : ℍ => χ (τ : ℂ) * H (τ : ℂ))).mpr
        hχH_int.integrableOn
    refine h1.congr_fun (fun τ _ => ?_) ModularGroup.isOpen_fdo.measurableSet
    dsimp only
    rw [hH_inv g τ]
  rw [Finset.sum_congr rfl hpiece, ← integral_finsetSum F hint_piece]
  have hsum_eq : ∫ τ in ModularGroup.fdo, ∑ g ∈ F, χ ((g • τ : ℍ) : ℂ) * H (τ : ℂ) =
      ∫ τ in ModularGroup.fdo, Φ (τ : ℂ) * H (τ : ℂ) := by
    refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ hτ => ?_
    rw [← Finset.sum_mul, hΦ_sum τ hτ]
  rw [hsum_eq]
  have hae_fd : (ModularGroup.fdo : Set ℍ) =ᵐ[volume] ModularGroup.fd := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr ModularGroup.fdo_subset_fd, measure_empty], volume_fd_diff_fdo⟩
  rw [setIntegral_congr_set hae_fd]

/-! ### Section 4C: 2D Rectangle IBP and Green Identities on `fd` -/

lemma ibp_1d_lap {a b : ℝ} {g g' g'' v v' v'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.uIcc a b, HasDerivAt g' (g'' t) t)
    (hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Set.uIcc a b, HasDerivAt v' (v'' t) t)
    (hg'_int : IntervalIntegrable g' volume a b)
    (hg''_int : IntervalIntegrable g'' volume a b)
    (hv'_int : IntervalIntegrable v' volume a b)
    (hv''_int : IntervalIntegrable v'' volume a b)
    (hga : g a = 0) (hgb : g b = 0) (hg'a : g' a = 0) (hg'b : g' b = 0) :
    ∫ t in a..b, g t * v'' t = ∫ t in a..b, g'' t * v t := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hv' hg'_int hv''_int
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg' hv hg''_int hv'_int
  rw [hga, hgb] at h1
  rw [hg'a, hg'b] at h2
  linarith

lemma ibp_1d_energy {a b : ℝ} {g g' g'' v v' v'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.uIcc a b, HasDerivAt g' (g'' t) t)
    (hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Set.uIcc a b, HasDerivAt v' (v'' t) t)
    (hg_cont : ContinuousOn g (Set.uIcc a b))
    (hg'_cont : ContinuousOn g' (Set.uIcc a b))
    (hg''_cont : ContinuousOn g'' (Set.uIcc a b))
    (hv_cont : ContinuousOn v (Set.uIcc a b))
    (hv'_cont : ContinuousOn v' (Set.uIcc a b))
    (hv''_cont : ContinuousOn v'' (Set.uIcc a b))
    (hga : g a = 0) (hgb : g b = 0) (hg'a : g' a = 0) (hg'b : g' b = 0) :
    -(∫ t in a..b, g t * v t * v'' t) =
      (∫ t in a..b, g t * v' t ^ 2) - (1 / 2 : ℝ) * ∫ t in a..b, g'' t * v t ^ 2 := by
  have hgv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => g s * v s) (g' t * v t + g t * v' t) t := fun t ht =>
    (hg t ht).mul (hv t ht)
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hgv hv'
    ((hg'_cont.mul hv_cont).add (hg_cont.mul hv'_cont)).intervalIntegrable
    hv''_cont.intervalIntegrable
  rw [hga, hgb, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero] at h1
  have hvsq : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s => v s ^ 2 / 2) (v t * v' t) t := by
    intro t ht
    have hd := ((hv t ht).pow 2).div_const 2
    refine hd.congr_deriv ?_; ring
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg' hvsq
    hg''_cont.intervalIntegrable (hv_cont.mul hv'_cont).intervalIntegrable
  rw [hg'a, hg'b, zero_mul, zero_mul, sub_zero] at h2
  have hexp : ∫ t in a..b, (g' t * v t + g t * v' t) * v' t =
      (∫ t in a..b, g' t * (v t * v' t)) + ∫ t in a..b, g t * v' t ^ 2 := by
    have hcongr : ∀ t ∈ Set.uIcc a b,
        (g' t * v t + g t * v' t) * v' t = g' t * (v t * v' t) + g t * v' t ^ 2 := by
      intro t _; ring
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_add
      ((hg'_cont.mul (hv_cont.mul hv'_cont)).intervalIntegrable)
      ((hg_cont.mul (hv'_cont.pow 2)).intervalIntegrable)
  have hhalf : ∫ t in a..b, g'' t * (v t ^ 2 / 2) =
      (1 / 2 : ℝ) * ∫ t in a..b, g'' t * v t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hmul : ∫ t in a..b, (g t * v t) * v'' t = ∫ t in a..b, g t * v t * v'' t := rfl
  linarith

/-- Convert integral on `ℍ` of a continuous function supported in `boxR R` to an iterated
interval integral on `[-2, 2] × [1/4, 2*R + 3]`. -/
lemma integral_uhp_eq_iterated_box {R : ℝ} (hR : 2 ≤ R) {F : ℂ → ℝ}
    (hF_cont : ContinuousOn F {z : ℂ | 0 < z.im})
    (hF_supp : ∀ τ : ℍ, τ ∉ boxR R → F (τ : ℂ) = 0) :
    ∫ τ : ℍ, F (τ : ℂ) =
      ∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
        (y ^ 2)⁻¹ * F ((x : ℂ) + (y : ℂ) * Complex.I) := by
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Icc (-2 : ℝ) 2 ∧ z.im ∈ Set.Icc (1 / 4 : ℝ) (2 * R + 3)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
      (measurableSet_Icc.preimage UpperHalfPlane.continuous_im.measurable)
  have hbox_sub : boxR R ⊆ S := by
    intro z hz
    have hre := abs_le.mp hz.1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hfull : ∫ τ : ℍ, F (τ : ℂ) = ∫ τ in S, F (τ : ℂ) := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ =>
      hF_supp τ (fun h => hτ (hbox_sub h))
  have hS_img : toProd '' S = Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (1 / 4 : ℝ) (2 * R + 3) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, S, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact hz
    · rintro ⟨hx, hy⟩
      have hypos : 0 < y := by linarith [hy.1]
      exact ⟨⟨⟨x, y⟩, hypos⟩, ⟨hx, hy⟩, rfl, rfl⟩
  rw [hfull, setIntegral_uhp_eq_prod hS_meas F, hS_img]
  have hprod_int : IntegrableOn
      (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ * F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (1 / 4 : ℝ) (2 * R + 3)) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹)
        (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (1 / 4 : ℝ) (2 * R + 3)) := by
      intro p hp
      have hp2 : p.2 ≠ 0 := by linarith [hp.2.1]
      exact (((continuous_snd.continuousAt).pow 2).inv₀ (pow_ne_zero 2 hp2)).continuousWithinAt
    have h2 : ContinuousOn (fun p : ℝ × ℝ => F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (1 / 4 : ℝ) (2 * R + 3)) :=
      hF_cont.comp (by fun_prop) fun p hp => by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]
        linarith [hp.2.1]
    exact h1.mul h2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ hprod_int]
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

lemma hypLap_thetaR_supp {R : ℝ} (hR : 2 ≤ R) {τ : ℍ} (hτ : τ ∉ boxR R) :
    hypLap (thetaR R hR) (τ : ℂ) = 0 := by
  have hout_open : IsOpen {z : ℂ | 1 < |z.re| ∨ z.im < 1 / 2 ∨ 2 * R + 5 / 4 < z.im} := by
    refine IsOpen.union (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re)) ?_
    exact IsOpen.union (isOpen_lt Complex.continuous_im continuous_const)
      (isOpen_lt continuous_const Complex.continuous_im)
  have hmem : (τ : ℂ) ∈ {z : ℂ | 1 < |z.re| ∨ z.im < 1 / 2 ∨ 2 * R + 5 / 4 < z.im} := by
    simp only [boxR, Set.mem_ofPred_eq, not_and_or, not_le] at hτ
    change 1 < |τ.re| ∨ τ.im < 1 / 2 ∨ 2 * R + 5 / 4 < τ.im
    rcases hτ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))
  have hev : thetaR R hR =ᶠ[𝓝 (τ : ℂ)] fun _ => (0 : ℝ) := by
    filter_upwards [hout_open.mem_nhds hmem] with z hz
    apply thetaR_eq_zero_of_outside hR
    rcases hz with h | h | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inl h.le)
    · exact Or.inr (Or.inr h.le)
  have hfd1 : fderiv ℝ (thetaR R hR) =ᶠ[𝓝 (τ : ℂ)] fun _ => 0 := by
    filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hev] with w hw
    rw [Filter.EventuallyEq.fderiv_eq hw]
    exact fderiv_const_apply (0 : ℝ)
  have hfd2 : fderiv ℝ (fderiv ℝ (thetaR R hR)) (τ : ℂ) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hfd1]
    exact fderiv_const_apply (0 : ℂ →L[ℝ] ℝ)
  rw [hypLap, laplacian_eq_pxx_add_pyy, pxx, pyy, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    hfd2]
  simp

/-- 2D rectangle integration by parts for `thetaR R hR` against smooth `u` on `ℍ`. -/
lemma ibp_thetaR {R : ℝ} (hR : 2 ≤ R) {u : ℂ → ℝ} (hu : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im}) :
    (∫ τ : ℍ, thetaR R hR (τ : ℂ) * hypLap u (τ : ℂ) =
      ∫ τ : ℍ, hypLap (thetaR R hR) (τ : ℂ) * u (τ : ℂ)) ∧
    (-(∫ τ : ℍ, thetaR R hR (τ : ℂ) * u (τ : ℂ) * hypLap u (τ : ℂ)) =
      (∫ τ : ℍ, thetaR R hR (τ : ℂ) * hypGradSq u (τ : ℂ)) -
        (1 / 2 : ℝ) * ∫ τ : ℍ, hypLap (thetaR R hR) (τ : ℂ) * u (τ : ℂ) ^ 2) := by
  let χ : ℂ → ℝ := thetaR R hR
  have hχ : ContDiffOn ℝ ∞ χ {z : ℂ | 0 < z.im} := contDiffOn_thetaR hR
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  -- Continuity helpers for derivatives of any C^∞ function on ℍ
  have hcont_px : ∀ {F : ℂ → ℝ}, ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im} →
      ContinuousOn (px F) {z : ℂ | 0 < z.im} := fun {F} hF => by
    intro z hz
    have hca : ContDiffAt ℝ 1 F z := (hF.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.continuousAt.comp
      (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hcont_py : ∀ {F : ℂ → ℝ}, ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im} →
      ContinuousOn (py F) {z : ℂ | 0 < z.im} := fun {F} hF => by
    intro z hz
    have hca : ContDiffAt ℝ 1 F z := (hF.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.continuousAt.comp
      (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hcont_pxx : ∀ {F : ℂ → ℝ}, ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im} →
      ContinuousOn (pxx F) {z : ℂ | 0 < z.im} := fun {F} hF => by
    intro z hz
    have hca : ContDiffAt ℝ 2 F z := (hF.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((continuous_eval_const ![1, 1]).continuousAt.comp
      (hca.continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
  have hcont_pyy : ∀ {F : ℂ → ℝ}, ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im} →
      ContinuousOn (pyy F) {z : ℂ | 0 < z.im} := fun {F} hF => by
    intro z hz
    have hca : ContDiffAt ℝ 2 F z := (hF.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((continuous_eval_const ![Complex.I, Complex.I]).continuousAt.comp
      (hca.continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
  have hcont_hypLap : ∀ {F : ℂ → ℝ}, ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im} →
      ContinuousOn (hypLap F) {z : ℂ | 0 < z.im} := fun {F} hF => by
    have hlap : ContinuousOn (Laplacian.laplacian F) {z : ℂ | 0 < z.im} := by
      have heq : Laplacian.laplacian F = fun z => pxx F z + pyy F z := funext (laplacian_eq_pxx_add_pyy F)
      rw [heq]; exact (hcont_pxx hF).add (hcont_pyy hF)
    exact ((Complex.continuous_im.pow 2).continuousOn).mul hlap
  have hcont_hypGradSq : ContinuousOn (hypGradSq u) {z : ℂ | 0 < z.im} :=
    ((Complex.continuous_im.pow 2).continuousOn).mul (((hcont_px hu).pow 2).add ((hcont_py hu).pow 2))
  -- Boundary vanishing of χ, px χ, py χ at |x| = 2 and y = 1/4, 2R + 3
  have hχ_bd : ∀ z : ℂ, (1 < |z.re| ∨ z.im < 1 / 2 ∨ 2 * R + 5 / 4 < z.im) →
      χ z = 0 ∧ px χ z = 0 ∧ py χ z = 0 := by
    intro z hz
    have hout_open : IsOpen {w : ℂ | 1 < |w.re| ∨ w.im < 1 / 2 ∨ 2 * R + 5 / 4 < w.im} :=
      (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re)).union
        ((isOpen_lt Complex.continuous_im continuous_const).union
          (isOpen_lt continuous_const Complex.continuous_im))
    have hev : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hout_open.mem_nhds hz] with w hw
      apply thetaR_eq_zero_of_outside hR
      rcases hw with h | h | h
      · exact Or.inl h.le
      · exact Or.inr (Or.inl h.le)
      · exact Or.inr (Or.inr h.le)
    have hfd : fderiv ℝ χ z = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      exact fderiv_const_apply (0 : ℝ)
    exact ⟨hev.self_of_nhds, by simp [px, hfd], by simp [py, hfd]⟩
  -- Helper: ContinuousOn on box [-2, 2] × [1/4, 2R + 3] → ContinuousOn slices & Fubini swap
  let Box : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (1 / 4 : ℝ) (2 * R + 3)
  have hswap : ∀ {G : ℂ → ℝ}, ContinuousOn G {z : ℂ | 0 < z.im} →
      (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ), G ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ x in (-2 : ℝ)..(2 : ℝ), ∫ y in (1 / 4 : ℝ)..(2 * R + 3), G ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro G hG
    have hGprod : ContinuousOn (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Box :=
      hG.comp (by fun_prop) fun p hp => by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]; linarith [hp.2.1]
    have hint : IntegrableOn (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Box :=
      hGprod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    have h1 : (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ), G ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ p in Box, G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint,
        intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    have h2 : (∫ x in (-2 : ℝ)..(2 : ℝ), ∫ y in (1 / 4 : ℝ)..(2 * R + 3), G ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ p in Box, G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint,
        intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    rw [h1, h2]
  have hslice_x_cont : ∀ {G : ℂ → ℝ}, ContinuousOn G {z : ℂ | 0 < z.im} →
      ∀ y ∈ Set.uIcc (1 / 4 : ℝ) (2 * R + 3),
        ContinuousOn (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-2 : ℝ) 2) := by
    intro G hG y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact hG.comp (by fun_prop) fun x _ => by
      simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add]; linarith [hy.1]
  have hslice_y_cont : ∀ {G : ℂ → ℝ}, ContinuousOn G {z : ℂ | 0 < z.im} →
      ∀ x ∈ Set.uIcc (-2 : ℝ) 2,
        ContinuousOn (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (1 / 4 : ℝ) (2 * R + 3)) := by
    intro G hG x _
    exact hG.comp (by fun_prop) fun y hy => by
      rw [Set.uIcc_of_le (by linarith)] at hy
      simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add]; linarith [hy.1]
  have hzpos : ∀ {x y : ℝ}, y ∈ Set.uIcc (1 / 4 : ℝ) (2 * R + 3) →
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    intro x y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, zero_add]; linarith [hy.1]
  have hy_ne : ∀ y ∈ Set.uIcc (1 / 4 : ℝ) (2 * R + 3), y ≠ 0 := by
    intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy; linarith [hy.1]
  -- Simplify (y^2)⁻¹ * hypLap/hypGradSq
  have hcancel_lap : ∀ {F : ℂ → ℝ} (x y : ℝ), y ≠ 0 →
      (y ^ 2)⁻¹ * hypLap F ((x : ℂ) + (y : ℂ) * Complex.I) =
        pxx F ((x : ℂ) + (y : ℂ) * Complex.I) + pyy F ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro F x y hy
    rw [hypLap, laplacian_eq_pxx_add_pyy]
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him]
    field_simp [hy]
  have hcancel_grad : ∀ (x y : ℝ), y ≠ 0 →
      (y ^ 2)⁻¹ * hypGradSq u ((x : ℂ) + (y : ℂ) * Complex.I) =
        px u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + py u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
    intro x y hy
    rw [hypGradSq]
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him]
    field_simp [hy]
  -- 1D slice identities for Part 1 (Laplacian symmetry)
  have hx_lap : ∀ y ∈ Set.uIcc (1 / 4 : ℝ) (2 * R + 3),
      (∫ x in (-2 : ℝ)..(2 : ℝ), χ ((x : ℂ) + (y : ℂ) * Complex.I) * pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ x in (-2 : ℝ)..(2 : ℝ), pxx χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y hy
    have hbd1 := hχ_bd (((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) (Or.inl (by simp))
    have hbd2 := hχ_bd (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) (Or.inl (by simp))
    exact ibp_1d_lap
      (fun x _ => hasDerivAt_re_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun x _ => hasDerivAt_px_re_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (fun x _ => hasDerivAt_re_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun x _ => hasDerivAt_px_re_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (hslice_x_cont (hcont_px hχ) y hy).intervalIntegrable
      (hslice_x_cont (hcont_pxx hχ) y hy).intervalIntegrable
      (hslice_x_cont (hcont_px hu) y hy).intervalIntegrable
      (hslice_x_cont (hcont_pxx hu) y hy).intervalIntegrable
      hbd1.1 hbd2.1 hbd1.2.1 hbd2.2.1
  have hy_lap : ∀ x ∈ Set.uIcc (-2 : ℝ) 2,
      (∫ y in (1 / 4 : ℝ)..(2 * R + 3), χ ((x : ℂ) + (y : ℂ) * Complex.I) * pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (1 / 4 : ℝ)..(2 * R + 3), pyy χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro x hx
    have hbd1 := hχ_bd ((x : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I) (Or.inr (Or.inl (by simp; norm_num)))
    have hbd2 := hχ_bd ((x : ℂ) + ((2 * R + 3 : ℝ) : ℂ) * Complex.I) (Or.inr (Or.inr (by simp; linarith)))
    exact ibp_1d_lap
      (fun y hy => hasDerivAt_im_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun y hy => hasDerivAt_py_im_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (fun y hy => hasDerivAt_im_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun y hy => hasDerivAt_py_im_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (hslice_y_cont (hcont_py hχ) x hx).intervalIntegrable
      (hslice_y_cont (hcont_pyy hχ) x hx).intervalIntegrable
      (hslice_y_cont (hcont_py hu) x hx).intervalIntegrable
      (hslice_y_cont (hcont_pyy hu) x hx).intervalIntegrable
      hbd1.1 hbd2.1 hbd1.2.2 hbd2.2.2
  -- 1D slice identities for Part 2 (Energy identity)
  have hx_en : ∀ y ∈ Set.uIcc (1 / 4 : ℝ) (2 * R + 3),
      -(∫ x in (-2 : ℝ)..(2 : ℝ), χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
          pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ x in (-2 : ℝ)..(2 : ℝ), χ ((x : ℂ) + (y : ℂ) * Complex.I) * px u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
        (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..(2 : ℝ), pxx χ ((x : ℂ) + (y : ℂ) * Complex.I) *
          u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
    intro y hy
    have hbd1 := hχ_bd (((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) (Or.inl (by simp))
    have hbd2 := hχ_bd (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) (Or.inl (by simp))
    exact ibp_1d_energy
      (fun x _ => hasDerivAt_re_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun x _ => hasDerivAt_px_re_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (fun x _ => hasDerivAt_re_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun x _ => hasDerivAt_px_re_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (hslice_x_cont hχ.continuousOn y hy)
      (hslice_x_cont (hcont_px hχ) y hy)
      (hslice_x_cont (hcont_pxx hχ) y hy)
      (hslice_x_cont hu.continuousOn y hy)
      (hslice_x_cont (hcont_px hu) y hy)
      (hslice_x_cont (hcont_pxx hu) y hy)
      hbd1.1 hbd2.1 hbd1.2.1 hbd2.2.1
  have hy_en : ∀ x ∈ Set.uIcc (-2 : ℝ) 2,
      -(∫ y in (1 / 4 : ℝ)..(2 * R + 3), χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
          pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (1 / 4 : ℝ)..(2 * R + 3), χ ((x : ℂ) + (y : ℂ) * Complex.I) * py u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
        (1 / 2 : ℝ) * ∫ y in (1 / 4 : ℝ)..(2 * R + 3), pyy χ ((x : ℂ) + (y : ℂ) * Complex.I) *
          u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
    intro x hx
    have hbd1 := hχ_bd ((x : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I) (Or.inr (Or.inl (by simp; norm_num)))
    have hbd2 := hχ_bd ((x : ℂ) + ((2 * R + 3 : ℝ) : ℂ) * Complex.I) (Or.inr (Or.inr (by simp; linarith)))
    exact ibp_1d_energy
      (fun y hy => hasDerivAt_im_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun y hy => hasDerivAt_py_im_slice ((hχ.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (fun y hy => hasDerivAt_im_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).differentiableAt (by simp)))
      (fun y hy => hasDerivAt_py_im_slice ((hu.contDiffAt (hopen.mem_nhds (hzpos hy))).of_le (WithTop.coe_le_coe.mpr le_top)))
      (hslice_y_cont hχ.continuousOn x hx)
      (hslice_y_cont (hcont_py hχ) x hx)
      (hslice_y_cont (hcont_pyy hχ) x hx)
      (hslice_y_cont hu.continuousOn x hx)
      (hslice_y_cont (hcont_py hu) x hx)
      (hslice_y_cont (hcont_pyy hu) x hx)
      hbd1.1 hbd2.1 hbd1.2.2 hbd2.2.2
  -- Helper: interval integrability of outer integral of any ContinuousOn function on ℍ
  have houter_y_int : ∀ {G : ℂ → ℝ}, ContinuousOn G {z : ℂ | 0 < z.im} →
      IntervalIntegrable (fun y : ℝ => ∫ x in (-2 : ℝ)..(2 : ℝ), G ((x : ℂ) + (y : ℂ) * Complex.I))
        volume (1 / 4 : ℝ) (2 * R + 3) := by
    intro G hG
    have hGprod : ContinuousOn (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Box :=
      hG.comp (by fun_prop) fun p hp => by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]; linarith [hp.2.1]
    have hint : IntegrableOn (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Box :=
      hGprod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    have hout : IntegrableOn (fun y : ℝ => ∫ x in Set.Icc (-2 : ℝ) 2, G ((x : ℂ) + (y : ℂ) * Complex.I))
        (Set.Icc (1 / 4 : ℝ) (2 * R + 3)) := hint.integral_prod_right
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine (hout.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun y _ => ?_) measurableSet_Ioc
    dsimp only
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  have houter_x_int : ∀ {G : ℂ → ℝ}, ContinuousOn G {z : ℂ | 0 < z.im} →
      IntervalIntegrable (fun x : ℝ => ∫ y in (1 / 4 : ℝ)..(2 * R + 3), G ((x : ℂ) + (y : ℂ) * Complex.I))
        volume (-2 : ℝ) 2 := by
    intro G hG
    have hGprod : ContinuousOn (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Box :=
      hG.comp (by fun_prop) fun p hp => by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]; linarith [hp.2.1]
    have hint : IntegrableOn (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Box :=
      hGprod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    have hout : IntegrableOn (fun x : ℝ => ∫ y in Set.Icc (1 / 4 : ℝ) (2 * R + 3), G ((x : ℂ) + (y : ℂ) * Complex.I))
        (Set.Icc (-2 : ℝ) 2) := hint.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine (hout.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun x _ => ?_) measurableSet_Ioc
    dsimp only
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  constructor
  · -- Part 1: ∫ χ * hypLap u = ∫ hypLap χ * u
    rw [integral_uhp_eq_iterated_box hR (F := fun z => χ z * hypLap u z)
        (hχ.continuousOn.mul (hcont_hypLap hu))
        (fun τ hτ => by simp [χ, thetaR_eq_zero_of_not_mem_boxR hR hτ]),
      integral_uhp_eq_iterated_box hR (F := fun z => hypLap χ z * u z)
        ((hcont_hypLap hχ).mul hu.continuousOn)
        (fun τ hτ => by simp [χ, hypLap_thetaR_supp hR hτ])]
    have hL : (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
        (y ^ 2)⁻¹ * (χ ((x : ℂ) + (y : ℂ) * Complex.I) * hypLap u ((x : ℂ) + (y : ℂ) * Complex.I))) =
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_add
        (houter_y_int (G := fun z => χ z * pxx u z) (hχ.continuousOn.mul (hcont_pxx hu)))
        (houter_y_int (G := fun z => χ z * pyy u z) (hχ.continuousOn.mul (hcont_pyy hu)))]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [← intervalIntegral.integral_add
        (hslice_x_cont (G := fun z => χ z * pxx u z) (hχ.continuousOn.mul (hcont_pxx hu)) y hy).intervalIntegrable
        (hslice_x_cont (G := fun z => χ z * pyy u z) (hχ.continuousOn.mul (hcont_pyy hu)) y hy).intervalIntegrable]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [mul_left_comm, hcancel_lap x y (hy_ne y hy)]
      ring
    have hR_eq : (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
        (y ^ 2)⁻¹ * (hypLap χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I))) =
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          pxx χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          pyy χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_add
        (houter_y_int (G := fun z => pxx χ z * u z) ((hcont_pxx hχ).mul hu.continuousOn))
        (houter_y_int (G := fun z => pyy χ z * u z) ((hcont_pyy hχ).mul hu.continuousOn))]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [← intervalIntegral.integral_add
        (hslice_x_cont (G := fun z => pxx χ z * u z) ((hcont_pxx hχ).mul hu.continuousOn) y hy).intervalIntegrable
        (hslice_x_cont (G := fun z => pyy χ z * u z) ((hcont_pyy hχ).mul hu.continuousOn) y hy).intervalIntegrable]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [← mul_assoc, hcancel_lap x y (hy_ne y hy)]
      ring
    rw [hL, hR_eq, hswap (G := fun z => χ z * pyy u z) (hχ.continuousOn.mul (hcont_pyy hu)),
      hswap (G := fun z => pyy χ z * u z) ((hcont_pyy hχ).mul hu.continuousOn)]
    rw [intervalIntegral.integral_congr hx_lap, intervalIntegral.integral_congr hy_lap]
  · -- Part 2: - ∫ χ * u * hypLap u = ∫ χ * hypGradSq u - (1/2) ∫ hypLap χ * u^2
    rw [integral_uhp_eq_iterated_box hR (F := fun z => χ z * u z * hypLap u z)
        ((hχ.continuousOn.mul hu.continuousOn).mul (hcont_hypLap hu))
        (fun τ hτ => by simp [χ, thetaR_eq_zero_of_not_mem_boxR hR hτ]),
      integral_uhp_eq_iterated_box hR (F := fun z => χ z * hypGradSq u z)
        (hχ.continuousOn.mul hcont_hypGradSq)
        (fun τ hτ => by simp [χ, thetaR_eq_zero_of_not_mem_boxR hR hτ]),
      integral_uhp_eq_iterated_box hR (F := fun z => hypLap χ z * u z ^ 2)
        ((hcont_hypLap hχ).mul (hu.continuousOn.pow 2))
        (fun τ hτ => by simp [χ, hypLap_thetaR_supp hR hτ])]
    have hL : -(∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
        (y ^ 2)⁻¹ * (χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
          hypLap u ((x : ℂ) + (y : ℂ) * Complex.I))) =
        -(∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
            pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) +
        -(∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
            pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      have hsum : (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          (y ^ 2)⁻¹ * (χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
            hypLap u ((x : ℂ) + (y : ℂ) * Complex.I))) =
          (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
            χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
              pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
            χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
              pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_add
          (houter_y_int (G := fun z => χ z * u z * pxx u z) ((hχ.continuousOn.mul hu.continuousOn).mul (hcont_pxx hu)))
          (houter_y_int (G := fun z => χ z * u z * pyy u z) ((hχ.continuousOn.mul hu.continuousOn).mul (hcont_pyy hu)))]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [← intervalIntegral.integral_add
          (hslice_x_cont (G := fun z => χ z * u z * pxx u z) ((hχ.continuousOn.mul hu.continuousOn).mul (hcont_pxx hu)) y hy).intervalIntegrable
          (hslice_x_cont (G := fun z => χ z * u z * pyy u z) ((hχ.continuousOn.mul hu.continuousOn).mul (hcont_pyy hu)) y hy).intervalIntegrable]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have h1 : (y ^ 2)⁻¹ * (χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
            hypLap u ((x : ℂ) + (y : ℂ) * Complex.I)) =
            (χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I)) *
              ((y ^ 2)⁻¹ * hypLap u ((x : ℂ) + (y : ℂ) * Complex.I)) := by ring
        rw [h1, hcancel_lap x y (hy_ne y hy)]
        ring
      linarith
    have hG : (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
        (y ^ 2)⁻¹ * (χ ((x : ℂ) + (y : ℂ) * Complex.I) * hypGradSq u ((x : ℂ) + (y : ℂ) * Complex.I))) =
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * px u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) +
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * py u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
      rw [← intervalIntegral.integral_add
        (houter_y_int (G := fun z => χ z * px u z ^ 2) (hχ.continuousOn.mul ((hcont_px hu).pow 2)))
        (houter_y_int (G := fun z => χ z * py u z ^ 2) (hχ.continuousOn.mul ((hcont_py hu).pow 2)))]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [← intervalIntegral.integral_add
        (hslice_x_cont (G := fun z => χ z * px u z ^ 2) (hχ.continuousOn.mul ((hcont_px hu).pow 2)) y hy).intervalIntegrable
        (hslice_x_cont (G := fun z => χ z * py u z ^ 2) (hχ.continuousOn.mul ((hcont_py hu).pow 2)) y hy).intervalIntegrable]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [mul_left_comm, hcancel_grad x y (hy_ne y hy)]
      ring
    have hB : (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
        (y ^ 2)⁻¹ * (hypLap χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)) =
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          pxx χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) +
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          pyy χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
      rw [← intervalIntegral.integral_add
        (houter_y_int (G := fun z => pxx χ z * u z ^ 2) ((hcont_pxx hχ).mul (hu.continuousOn.pow 2)))
        (houter_y_int (G := fun z => pyy χ z * u z ^ 2) ((hcont_pyy hχ).mul (hu.continuousOn.pow 2)))]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [← intervalIntegral.integral_add
        (hslice_x_cont (G := fun z => pxx χ z * u z ^ 2) ((hcont_pxx hχ).mul (hu.continuousOn.pow 2)) y hy).intervalIntegrable
        (hslice_x_cont (G := fun z => pyy χ z * u z ^ 2) ((hcont_pyy hχ).mul (hu.continuousOn.pow 2)) y hy).intervalIntegrable]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [← mul_assoc, hcancel_lap x y (hy_ne y hy)]
      ring
    rw [hL, hG, hB]
    have hX : -(∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
            pxx u ((x : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * px u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
        (1 / 2 : ℝ) * ∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          pxx χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr hx_en,
        intervalIntegral.integral_sub
          (houter_y_int (G := fun z => χ z * px u z ^ 2) (hχ.continuousOn.mul ((hcont_px hu).pow 2)))
          ((houter_y_int (G := fun z => pxx χ z * u z ^ 2) ((hcont_pxx hχ).mul (hu.continuousOn.pow 2))).const_mul (1 / 2 : ℝ)),
        intervalIntegral.integral_const_mul]
    have hY : -(∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) *
            pyy u ((x : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          χ ((x : ℂ) + (y : ℂ) * Complex.I) * py u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
        (1 / 2 : ℝ) * ∫ y in (1 / 4 : ℝ)..(2 * R + 3), ∫ x in (-2 : ℝ)..(2 : ℝ),
          pyy χ ((x : ℂ) + (y : ℂ) * Complex.I) * u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      rw [hswap (G := fun z => χ z * u z * pyy u z) ((hχ.continuousOn.mul hu.continuousOn).mul (hcont_pyy hu)),
        hswap (G := fun z => χ z * py u z ^ 2) (hχ.continuousOn.mul ((hcont_py hu).pow 2)),
        hswap (G := fun z => pyy χ z * u z ^ 2) ((hcont_pyy hχ).mul (hu.continuousOn.pow 2))]
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr hy_en,
        intervalIntegral.integral_sub
          (houter_x_int (G := fun z => χ z * py u z ^ 2) (hχ.continuousOn.mul ((hcont_py hu).pow 2)))
          ((houter_x_int (G := fun z => pyy χ z * u z ^ 2) ((hcont_pyy hχ).mul (hu.continuousOn.pow 2))).const_mul (1 / 2 : ℝ)),
        intervalIntegral.integral_const_mul]
    linarith

/-- Both Green identities on `fd`:
1. `∫ τ in fd, u τ = 0`
2. `IntegrableOn (hypGradSq u) fd` and `∫ τ in fd, hypGradSq u τ = ev * ∫ τ in fd, u τ ^ 2`. -/
lemma green_identities_fd {u : ℂ → ℝ} {ev : ℝ} (hev_pos : 0 < ev)
    (hsm : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (τ : ℍ), u ((g • τ : ℍ) : ℂ) = u (τ : ℂ))
    (hint : IntegrableOn (fun τ : ℍ => u (τ : ℂ) ^ 2) ModularGroup.fd)
    (hlap : ∀ τ : ℍ, -(τ.im ^ 2) * Laplacian.laplacian u (τ : ℂ) = ev * u (τ : ℂ)) :
    (∫ τ in ModularGroup.fd, u (τ : ℂ) = 0) ∧
    IntegrableOn (fun τ : ℍ => hypGradSq u (τ : ℂ)) ModularGroup.fd ∧
    (∫ τ in ModularGroup.fd, hypGradSq u (τ : ℂ) = ev * ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  -- hypLap u τ = - ev * u τ on ℍ
  have hhypLap_u : ∀ τ : ℍ, hypLap u (τ : ℂ) = -(ev * u (τ : ℂ)) := by
    intro τ
    have h := hlap τ
    rw [hypLap]
    change τ.im ^ 2 * Laplacian.laplacian u (τ : ℂ) = -(ev * u (τ : ℂ))
    linarith
  -- hypGradSq u is continuous and SL(2, ℤ)-invariant on ℍ
  have hgs_cont : ContinuousOn (hypGradSq u) {z : ℂ | 0 < z.im} := by
    have hpx : ContinuousOn (px u) {z : ℂ | 0 < z.im} := fun z hz => by
      have hca : ContDiffAt ℝ 1 u z := (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.continuousAt.comp
        (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
    have hpy : ContinuousOn (py u) {z : ℂ | 0 < z.im} := fun z hz => by
      have hca : ContDiffAt ℝ 1 u z := (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.continuousAt.comp
        (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
    exact ((Complex.continuous_im.pow 2).continuousOn).mul ((hpx.pow 2).add (hpy.pow 2))
  have hgs_inv : ∀ (g : SL(2, ℤ)) (τ : ℍ), hypGradSq u ((g • τ : ℍ) : ℂ) = hypGradSq u (τ : ℂ) := by
    intro g τ
    rw [← hypGradSq_smul hsm g τ]
    have hev_eq : (fun z => u ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) =ᶠ[𝓝 (τ : ℂ)] u := by
      filter_upwards [hopen.mem_nhds τ.im_pos] with z hz
      let τz : ℍ := ⟨z, hz⟩
      have hof : UpperHalfPlane.ofComplex z = τz := UpperHalfPlane.ofComplex_apply τz
      rw [hof]
      exact hinv g τz
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev_eq
    rw [hypGradSq, hypGradSq, px, px, py, py, hfd]
  have hcont_hypLap_theta : ∀ (R : ℝ) (hR : 2 ≤ R), ContinuousOn (hypLap (thetaR R hR)) {z : ℂ | 0 < z.im} := by
    intro R hR
    have hθ := contDiffOn_thetaR hR
    have hpxx : ContinuousOn (pxx (thetaR R hR)) {z : ℂ | 0 < z.im} := fun z hz =>
      ((continuous_eval_const ![1, 1]).continuousAt.comp
        (((hθ.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
    have hpyy : ContinuousOn (pyy (thetaR R hR)) {z : ℂ | 0 < z.im} := fun z hz =>
      ((continuous_eval_const ![Complex.I, Complex.I]).continuousAt.comp
        (((hθ.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
    have hlap_c : ContinuousOn (Laplacian.laplacian (thetaR R hR)) {z : ℂ | 0 < z.im} := by
      have heq : Laplacian.laplacian (thetaR R hR) = fun z => pxx (thetaR R hR) z + pyy (thetaR R hR) z :=
        funext (laplacian_eq_pxx_add_pyy _)
      rw [heq]; exact hpxx.add hpyy
    exact ((Complex.continuous_im.pow 2).continuousOn).mul hlap_c
  -- Truncated Green identities for every R ≥ 2
  have htrunc : ∀ (R : ℝ) (hR : 2 ≤ R),
      (ev * ∫ τ in ModularGroup.fd, phiR R (τ : ℂ) * u (τ : ℂ) =
        -(∫ τ in ModularGroup.fd, hypLap (phiR R) (τ : ℂ) * u (τ : ℂ))) ∧
      (∫ τ in ModularGroup.fd, phiR R (τ : ℂ) * hypGradSq u (τ : ℂ) =
        ev * (∫ τ in ModularGroup.fd, phiR R (τ : ℂ) * u (τ : ℂ) ^ 2) +
          (1 / 2 : ℝ) * ∫ τ in ModularGroup.fd, hypLap (phiR R) (τ : ℂ) * u (τ : ℂ) ^ 2) := by
    intro R hR
    have hfin := finite_Gpos_fd_to_boxR hR
    let F : Finset SL(2, ℤ) := hfin.toFinset
    have hF_sub : ∀ g ∈ F, g ∈ Gpos := fun g hg => (hfin.mem_toFinset.mp hg).1
    have hF_cov : ∀ g ∈ Gpos, ∀ z ∈ ModularGroup.fd, g • z ∈ boxR R → g ∈ F :=
      fun g hg z hz hmem => hfin.mem_toFinset.mpr ⟨hg, z, hz, hmem⟩
    have hibp := ibp_thetaR hR hsm
    -- Unfold the 4 integrals
    have hunf_u := unfolding_integral hR hF_sub hF_cov (contDiffOn_thetaR hR).continuousOn
      (fun τ hτ => thetaR_eq_zero_of_not_mem_boxR hR hτ) hsm.continuousOn hinv
      (fun τ hτ => (sum_thetaR_eq_phiR hR hF_sub hF_cov (ModularGroup.fdo_subset_fd hτ)).symm)
    have hunf_Lu := unfolding_integral hR hF_sub hF_cov (hcont_hypLap_theta R hR)
      (fun τ hτ => hypLap_thetaR_supp hR hτ) hsm.continuousOn hinv
      (fun τ hτ => (sum_hypLap_thetaR_eq_hypLap_phiR hR hF_sub hF_cov hτ).symm)
    have hunf_u2 := unfolding_integral hR hF_sub hF_cov (H := fun z => u z ^ 2)
      (contDiffOn_thetaR hR).continuousOn
      (fun τ hτ => thetaR_eq_zero_of_not_mem_boxR hR hτ) (hsm.continuousOn.pow 2)
      (fun g τ => by rw [hinv g τ])
      (fun τ hτ => (sum_thetaR_eq_phiR hR hF_sub hF_cov (ModularGroup.fdo_subset_fd hτ)).symm)
    have hunf_Lu2 := unfolding_integral hR hF_sub hF_cov (H := fun z => u z ^ 2)
      (hcont_hypLap_theta R hR)
      (fun τ hτ => hypLap_thetaR_supp hR hτ) (hsm.continuousOn.pow 2)
      (fun g τ => by rw [hinv g τ])
      (fun τ hτ => (sum_hypLap_thetaR_eq_hypLap_phiR hR hF_sub hF_cov hτ).symm)
    have hunf_gs := unfolding_integral hR hF_sub hF_cov (contDiffOn_thetaR hR).continuousOn
      (fun τ hτ => thetaR_eq_zero_of_not_mem_boxR hR hτ) hgs_cont hgs_inv
      (fun τ hτ => (sum_thetaR_eq_phiR hR hF_sub hF_cov (ModularGroup.fdo_subset_fd hτ)).symm)
    have h1 : ∫ τ : ℍ, thetaR R hR (τ : ℂ) * hypLap u (τ : ℂ) =
        -(ev * ∫ τ : ℍ, thetaR R hR (τ : ℂ) * u (τ : ℂ)) := by
      have hcongr : (fun τ : ℍ => thetaR R hR (τ : ℂ) * hypLap u (τ : ℂ)) =
          fun τ : ℍ => (-ev) * (thetaR R hR (τ : ℂ) * u (τ : ℂ)) := by
        ext τ; rw [hhypLap_u τ]; ring
      rw [hcongr, integral_const_mul]; ring
    have h2 : -(∫ τ : ℍ, thetaR R hR (τ : ℂ) * u (τ : ℂ) * hypLap u (τ : ℂ)) =
        ev * ∫ τ : ℍ, thetaR R hR (τ : ℂ) * u (τ : ℂ) ^ 2 := by
      have hcongr : (fun τ : ℍ => thetaR R hR (τ : ℂ) * u (τ : ℂ) * hypLap u (τ : ℂ)) =
          fun τ : ℍ => (-ev) * (thetaR R hR (τ : ℂ) * u (τ : ℂ) ^ 2) := by
        ext τ; rw [hhypLap_u τ]; ring
      rw [hcongr, integral_const_mul]; ring
    rw [hunf_u, hunf_Lu, hunf_u2, hunf_Lu2, hunf_gs]
    constructor <;> linarith [hibp.1, hibp.2, h1, h2]
  -- Integrability of u on fd (since |u| ≤ 1 + u^2 and volume fd < ∞)
  have hint_u : IntegrableOn (fun τ : ℍ => u (τ : ℂ)) ModularGroup.fd := by
    have h1 : IntegrableOn (fun _ : ℍ => (1 : ℝ)) ModularGroup.fd :=
      integrableOn_const (hs := volume_fd_lt_top.ne)
    have hdom : IntegrableOn (fun τ : ℍ => 1 + u (τ : ℂ) ^ 2) ModularGroup.fd := h1.add hint
    have hmeas : AEStronglyMeasurable (fun τ : ℍ => u (τ : ℂ)) (volume.restrict ModularGroup.fd) :=
      (hsm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun τ => ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|u (τ : ℂ)| - 1), sq_abs (u (τ : ℂ))]
  -- Uniform bound on hypLap (phiR R) on fdo
  rcases exists_bound_deriv2_psiBump with ⟨Cpsi, hCpsi_nn, hCpsi⟩
  have hLap_phi_bound : ∀ (R : ℝ) (hR : 2 ≤ R) (τ : ℍ), τ ∈ ModularGroup.fdo →
      |hypLap (phiR R) (τ : ℂ)| ≤ 4 * Cpsi := by
    intro R hR τ hτ
    by_cases hgt : 2 * R < τ.im
    · rw [hypLap_phiR_eq_zero_of_lt_or_gt hR hτ (Or.inr hgt), abs_zero]
      exact mul_nonneg (by norm_num) hCpsi_nn
    · push Not at hgt
      rw [hypLap_phiR_on_fdo hR hτ, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hratio : (τ.im / R) ^ 2 ≤ 4 := by
        have h1 : τ.im / R ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        have h0 : 0 ≤ τ.im / R := by positivity
        nlinarith
      exact mul_le_mul hratio (hCpsi _) (abs_nonneg _) (by norm_num)
  have hae_fdo : ∀ᵐ τ ∂(volume.restrict ModularGroup.fd), τ ∈ ModularGroup.fdo := by
    rw [ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet]
    have hnull : volume {τ : ℍ | ¬(τ ∈ ModularGroup.fd → τ ∈ ModularGroup.fdo)} = 0 := by
      have heq : {τ : ℍ | ¬(τ ∈ ModularGroup.fd → τ ∈ ModularGroup.fdo)} =
          ModularGroup.fd \ ModularGroup.fdo := by ext τ; simp
      rw [heq]; exact volume_fd_diff_fdo
    exact measure_mono_null (fun _ h => h) hnull
  -- Pass R = (n : ℝ) + 2 → ∞
  let Rn : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hRn : ∀ n : ℕ, 2 ≤ Rn n := fun n => by dsimp [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hphi_tendsto : ∀ τ ∈ ModularGroup.fd, Tendsto (fun n : ℕ => phiR (Rn n) (τ : ℂ)) atTop (𝓝 1) := by
    intro τ hτ
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈τ.im⌉₊) fun n hn => ?_
    rw [phiR_eq_on_fd (hRn n) hτ]
    apply psiBump_one_of_mem (by dsimp [Rn]; positivity)
    rw [div_le_one (by dsimp [Rn]; positivity)]
    have hceil : τ.im ≤ (⌈τ.im⌉₊ : ℝ) := Nat.le_ceil τ.im
    have hcast : (⌈τ.im⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    dsimp [Rn]; linarith
  have hLap_phi_tendsto : ∀ τ ∈ ModularGroup.fdo,
      Tendsto (fun n : ℕ => hypLap (phiR (Rn n)) (τ : ℂ)) atTop (𝓝 0) := by
    intro τ hτ
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈τ.im⌉₊) fun n hn => ?_
    apply hypLap_phiR_eq_zero_of_lt_or_gt (hRn n) hτ
    left
    have hceil : τ.im ≤ (⌈τ.im⌉₊ : ℝ) := Nat.le_ceil τ.im
    have hcast : (⌈τ.im⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    dsimp [Rn]; linarith
  -- Limit of ∫ phiR (Rn n) * u → ∫ u
  have hlim_phi_u : Tendsto (fun n : ℕ => ∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * u (τ : ℂ))
      atTop (𝓝 (∫ τ in ModularGroup.fd, u (τ : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun τ : ℍ => |u (τ : ℂ)|) ?_ hint_u.norm ?_ ?_
    · intro n
      have hc1 : Continuous (fun τ : ℍ => phiR (Rn n) (τ : ℂ)) :=
        (contDiffOn_phiR (hRn n)).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      have hc2 : Continuous (fun τ : ℍ => u (τ : ℂ)) :=
        hsm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      exact (hc1.mul hc2).aestronglyMeasurable
    · intro n
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phiR_nonneg _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (phiR_le_one _ _)
    · filter_upwards [ae_restrict_mem ModularGroup.isClosed_fd.measurableSet] with τ hτ
      simpa using (hphi_tendsto τ hτ).mul_const (u (τ : ℂ))
  -- Limit of ∫ hypLap (phiR (Rn n)) * u → 0
  have hlim_Lu : Tendsto (fun n : ℕ => ∫ τ in ModularGroup.fd, hypLap (phiR (Rn n)) (τ : ℂ) * u (τ : ℂ))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ τ in ModularGroup.fd, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun τ : ℍ => (4 * Cpsi) * |u (τ : ℂ)|) ?_
      (hint_u.norm.const_mul (4 * Cpsi)) ?_ ?_
    · intro n
      have hφ_c := contDiffOn_phiR (hRn n)
      have hpxx : ContinuousOn (pxx (phiR (Rn n))) {z : ℂ | 0 < z.im} := fun z hz =>
        ((continuous_eval_const ![1, 1]).continuousAt.comp
          (((hφ_c.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
      have hpyy : ContinuousOn (pyy (phiR (Rn n))) {z : ℂ | 0 < z.im} := fun z hz =>
        ((continuous_eval_const ![Complex.I, Complex.I]).continuousAt.comp
          (((hφ_c.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
      have hlap_c : ContinuousOn (hypLap (phiR (Rn n))) {z : ℂ | 0 < z.im} := by
        have heq : Laplacian.laplacian (phiR (Rn n)) = fun z => pxx (phiR (Rn n)) z + pyy (phiR (Rn n)) z :=
          funext (laplacian_eq_pxx_add_pyy _)
        exact ((Complex.continuous_im.pow 2).continuousOn).mul (heq ▸ hpxx.add hpyy)
      have hc1 : Continuous (fun τ : ℍ => hypLap (phiR (Rn n)) (τ : ℂ)) :=
        hlap_c.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      have hc2 : Continuous (fun τ : ℍ => u (τ : ℂ)) :=
        hsm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      exact (hc1.mul hc2).aestronglyMeasurable
    · intro n
      filter_upwards [hae_fdo] with τ hτ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hLap_phi_bound (Rn n) (hRn n) τ hτ) (abs_nonneg _)
    · filter_upwards [hae_fdo] with τ hτ
      simpa using (hLap_phi_tendsto τ hτ).mul_const (u (τ : ℂ))
  -- Identity 1: ∫ fd, u = 0
  have hid1 : ∫ τ in ModularGroup.fd, u (τ : ℂ) = 0 := by
    have hL := hlim_phi_u.const_mul ev
    have hR := hlim_Lu.neg
    have heq : (fun n : ℕ => ev * ∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * u (τ : ℂ)) =
        fun n : ℕ => -(∫ τ in ModularGroup.fd, hypLap (phiR (Rn n)) (τ : ℂ) * u (τ : ℂ)) :=
      funext fun n => (htrunc (Rn n) (hRn n)).1
    rw [heq] at hL
    have h0 := tendsto_nhds_unique hL hR
    rw [neg_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hev_pos.ne'
  -- Limit of ∫ phiR (Rn n) * u^2 → ∫ u^2 and ∫ hypLap (phiR (Rn n)) * u^2 → 0
  have hlim_phi_u2 : Tendsto (fun n : ℕ => ∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * u (τ : ℂ) ^ 2)
      atTop (𝓝 (∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun τ : ℍ => u (τ : ℂ) ^ 2) ?_ hint ?_ ?_
    · intro n
      have hc1 : Continuous (fun τ : ℍ => phiR (Rn n) (τ : ℂ)) :=
        (contDiffOn_phiR (hRn n)).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      have hc2 : Continuous (fun τ : ℍ => u (τ : ℂ) ^ 2) :=
        (hsm.continuousOn.pow 2).comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      exact (hc1.mul hc2).aestronglyMeasurable
    · intro n
      filter_upwards with τ
      rw [Real.norm_of_nonneg (mul_nonneg (phiR_nonneg _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (phiR_le_one _ _)
    · filter_upwards [ae_restrict_mem ModularGroup.isClosed_fd.measurableSet] with τ hτ
      simpa using (hphi_tendsto τ hτ).mul_const (u (τ : ℂ) ^ 2)
  have hlim_Lu2 : Tendsto (fun n : ℕ => ∫ τ in ModularGroup.fd, hypLap (phiR (Rn n)) (τ : ℂ) * u (τ : ℂ) ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ τ in ModularGroup.fd, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun τ : ℍ => (4 * Cpsi) * u (τ : ℂ) ^ 2) ?_
      (hint.const_mul (4 * Cpsi)) ?_ ?_
    · intro n
      have hφ_c := contDiffOn_phiR (hRn n)
      have hpxx : ContinuousOn (pxx (phiR (Rn n))) {z : ℂ | 0 < z.im} := fun z hz =>
        ((continuous_eval_const ![1, 1]).continuousAt.comp
          (((hφ_c.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
      have hpyy : ContinuousOn (pyy (phiR (Rn n))) {z : ℂ | 0 < z.im} := fun z hz =>
        ((continuous_eval_const ![Complex.I, Complex.I]).continuousAt.comp
          (((hφ_c.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt
      have hlap_c : ContinuousOn (hypLap (phiR (Rn n))) {z : ℂ | 0 < z.im} := by
        have heq : Laplacian.laplacian (phiR (Rn n)) = fun z => pxx (phiR (Rn n)) z + pyy (phiR (Rn n)) z :=
          funext (laplacian_eq_pxx_add_pyy _)
        exact ((Complex.continuous_im.pow 2).continuousOn).mul (heq ▸ hpxx.add hpyy)
      have hc1 : Continuous (fun τ : ℍ => hypLap (phiR (Rn n)) (τ : ℂ)) :=
        hlap_c.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      have hc2 : Continuous (fun τ : ℍ => u (τ : ℂ) ^ 2) :=
        (hsm.continuousOn.pow 2).comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      exact (hc1.mul hc2).aestronglyMeasurable
    · intro n
      filter_upwards [hae_fdo] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u (τ : ℂ)))]
      exact mul_le_mul_of_nonneg_right (hLap_phi_bound (Rn n) (hRn n) τ hτ) (sq_nonneg _)
    · filter_upwards [hae_fdo] with τ hτ
      simpa using (hLap_phi_tendsto τ hτ).mul_const (u (τ : ℂ) ^ 2)
  -- Limit of ∫ phiR (Rn n) * hypGradSq u → ev * ∫ u^2
  have hlim_gs_trunc : Tendsto (fun n : ℕ => ∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ))
      atTop (𝓝 (ev * ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2)) := by
    have hcomb := (hlim_phi_u2.const_mul ev).add (hlim_Lu2.const_mul (1 / 2 : ℝ))
    simp only [mul_zero, add_zero] at hcomb
    have heq : (fun n : ℕ => ∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)) =
        fun n : ℕ => ev * (∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * u (τ : ℂ) ^ 2) +
          (1 / 2 : ℝ) * ∫ τ in ModularGroup.fd, hypLap (phiR (Rn n)) (τ : ℂ) * u (τ : ℂ) ^ 2 :=
      funext fun n => (htrunc (Rn n) (hRn n)).2
    rw [heq]; exact hcomb
  -- Use Fatou's lemma to show IntegrableOn (hypGradSq u) fd
  have hgs_nonneg : ∀ τ : ℍ, 0 ≤ hypGradSq u (τ : ℂ) := fun τ => by
    rw [hypGradSq]; positivity
  have hgs_int : IntegrableOn (fun τ : ℍ => hypGradSq u (τ : ℂ)) ModularGroup.fd := by
    have hgs_meas : AEStronglyMeasurable (fun τ : ℍ => hypGradSq u (τ : ℂ))
        (volume.restrict ModularGroup.fd) :=
      (hgs_cont.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).aestronglyMeasurable
    refine ⟨hgs_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hgs_nonneg)]
    -- Each truncated integrand phiR (Rn n) * hypGradSq u is integrable on fd (compact support on fd)
    have htrunc_int : ∀ n : ℕ,
        IntegrableOn (fun τ : ℍ => phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)) ModularGroup.fd := by
      intro n
      have hcomp := ModularGroup.isCompact_truncatedFundamentalDomain (2 * Rn n)
      have hcont_n : Continuous (fun τ : ℍ => phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)) :=
        ((contDiffOn_phiR (hRn n)).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).mul
          (hgs_cont.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos)
      have hint_c : IntegrableOn (fun τ : ℍ => phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ))
          (ModularGroup.truncatedFundamentalDomain (2 * Rn n)) :=
        hcont_n.continuousOn.integrableOn_compact hcomp
      have hzero_out : ∀ τ ∈ ModularGroup.fd, τ ∉ ModularGroup.truncatedFundamentalDomain (2 * Rn n) →
          phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ) = 0 := by
        intro τ hτ hnot
        simp only [ModularGroup.truncatedFundamentalDomain, Set.mem_ofPred_eq, not_and, not_le] at hnot
        have hgt : 2 * Rn n < τ.im := hnot hτ
        rw [phiR_eq_on_fd (hRn n) hτ, psiBump_zero_of_ge ((le_div_iff₀ (by dsimp [Rn]; positivity)).mpr (by linarith)),
          zero_mul]
      rw [← integrable_indicator_iff ModularGroup.isClosed_fd.measurableSet]
      have heq_ind : Set.indicator ModularGroup.fd (fun τ : ℍ => phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)) =
          Set.indicator (ModularGroup.truncatedFundamentalDomain (2 * Rn n))
            (fun τ : ℍ => phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)) := by
        ext τ
        by_cases h1 : τ ∈ ModularGroup.truncatedFundamentalDomain (2 * Rn n)
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1.1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : τ ∈ ModularGroup.fd
          · rw [Set.indicator_of_mem h2, hzero_out τ h2 h1]
          · rw [Set.indicator_of_notMem h2]
      rw [heq_ind]
      exact (integrable_indicator_iff hcomp.isClosed.measurableSet).mpr hint_c
    have hlint_eq : ∀ n : ℕ,
        ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)) =
          ENNReal.ofReal (∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)) :=
      fun n => (ofReal_integral_eq_lintegral_ofReal (htrunc_int n)
        (ae_of_all _ fun τ => mul_nonneg (phiR_nonneg _ _) (hgs_nonneg τ))).symm
    have hlim_enn : Tendsto (fun n : ℕ =>
        ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)))
        atTop (𝓝 (ENNReal.ofReal (ev * ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2))) := by
      simp_rw [hlint_eq]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_gs_trunc
    have hfatou : ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (hypGradSq u (τ : ℂ)) ≤
        liminf (fun n : ℕ =>
          ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ))) atTop := by
      have hae_lim : ∀ᵐ (τ : ℍ) ∂(volume.restrict ModularGroup.fd),
          ENNReal.ofReal (hypGradSq u (τ : ℂ)) =
            liminf (fun n : ℕ => ENNReal.ofReal (phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ))) atTop := by
        filter_upwards [ae_restrict_mem ModularGroup.isClosed_fd.measurableSet] with τ hτ
        have hpt : Tendsto (fun n : ℕ => ENNReal.ofReal (phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ)))
            atTop (𝓝 (ENNReal.ofReal (hypGradSq u (τ : ℂ)))) := by
          have h1 := (hphi_tendsto τ hτ).mul_const (hypGradSq u (τ : ℂ))
          rw [one_mul] at h1
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        exact hpt.liminf_eq.symm
      rw [lintegral_congr_ae hae_lim]
      exact lintegral_liminf_le fun n =>
        (((contDiffOn_phiR (hRn n)).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).mul
          (hgs_cont.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos)).measurable.ennreal_ofReal
    rw [hlim_enn.liminf_eq] at hfatou
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  -- Now dominated convergence gives exact equality ∫ hypGradSq u = ev * ∫ u^2
  have hlim_gs_dom : Tendsto (fun n : ℕ => ∫ τ in ModularGroup.fd, phiR (Rn n) (τ : ℂ) * hypGradSq u (τ : ℂ))
      atTop (𝓝 (∫ τ in ModularGroup.fd, hypGradSq u (τ : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun τ : ℍ => hypGradSq u (τ : ℂ)) ?_ hgs_int ?_ ?_
    · intro n
      exact (((contDiffOn_phiR (hRn n)).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).mul
        (hgs_cont.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos)).aestronglyMeasurable
    · intro n
      filter_upwards with τ
      rw [Real.norm_of_nonneg (mul_nonneg (phiR_nonneg _ _) (hgs_nonneg τ))]
      exact mul_le_of_le_one_left (hgs_nonneg τ) (phiR_le_one _ _)
    · filter_upwards [ae_restrict_mem ModularGroup.isClosed_fd.measurableSet] with τ hτ
      simpa using (hphi_tendsto τ hτ).mul_const (hypGradSq u (τ : ℂ))
  exact ⟨hid1, hgs_int, tendsto_nhds_unique hlim_gs_dom hlim_gs_trunc⟩

/-! ### Section 5: 4-translate covering of the strip and final proof of Roelcke's theorem -/

def fdLe2 : Set ℍ := ModularGroup.truncatedFundamentalDomain 2

def stripLe2 : Set ℍ :=
  {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Icc (Real.sqrt 3 / 2) 2}

def stripFull : Set ℍ :=
  {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ici (Real.sqrt 3 / 2)}

lemma strip_diff_fd_subset {z : ℍ} (hre : |z.re| ≤ 1 / 2) (him : Real.sqrt 3 / 2 ≤ z.im)
    (hns : Complex.normSq (z : ℂ) < 1) :
    z ∈ (ModularGroup.S⁻¹ • fdLe2) ∪
      ((ModularGroup.S⁻¹ * ModularGroup.T) • fdLe2) ∪
      ((ModularGroup.S⁻¹ * ModularGroup.T⁻¹) • fdLe2) := by
  let w : ℍ := ModularGroup.S • z
  have hw_coe : (w : ℂ) = -(z : ℂ)⁻¹ := by
    have h := congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul z)
    simpa [w, inv_neg] using h
  have hns_pos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero z)
  have hns_ge : 3 / 4 ≤ Complex.normSq (z : ℂ) := by
    rw [Complex.normSq_apply]
    have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
    norm_num at h1
    have hsq : z.im ^ 2 = z.im * z.im := sq z.im
    change 3 / 4 ≤ z.re * z.re + z.im * z.im
    nlinarith [sq_nonneg z.re]
  have hw_re : w.re = -z.re / Complex.normSq (z : ℂ) := by
    change (w : ℂ).re = -z.re / Complex.normSq (z : ℂ)
    rw [hw_coe, Complex.neg_re, Complex.inv_re]
    change -((z.re) / Complex.normSq (z : ℂ)) = -z.re / Complex.normSq (z : ℂ)
    ring
  have hw_im : w.im = z.im / Complex.normSq (z : ℂ) := by
    change (w : ℂ).im = z.im / Complex.normSq (z : ℂ)
    rw [hw_coe, Complex.neg_im, Complex.inv_im]
    change -(-(z.im) / Complex.normSq (z : ℂ)) = z.im / Complex.normSq (z : ℂ)
    ring
  have hw_ns : Complex.normSq (w : ℂ) = (Complex.normSq (z : ℂ))⁻¹ := by
    rw [hw_coe, Complex.normSq_neg, Complex.normSq_inv]
  have hw_ns_ge : 1 ≤ Complex.normSq (w : ℂ) := by
    rw [hw_ns, one_le_inv₀ hns_pos]
    exact hns.le
  have hw_im_le : w.im ≤ 2 := by
    rw [hw_im, div_le_iff₀ hns_pos]
    have hz_sq_le : z.im ^ 2 ≤ Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_apply]
      change z.im ^ 2 ≤ z.re * z.re + z.im * z.im
      nlinarith
    have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : 1 / 2 ≤ z.im := by linarith
    nlinarith
  have hw_re_abs : |w.re| ≤ 2 / 3 := by
    rw [hw_re, abs_div, abs_neg, abs_of_pos hns_pos, div_le_iff₀ hns_pos]
    linarith
  by_cases hmid : |w.re| ≤ 1 / 2
  · left; left
    refine ⟨w, ⟨⟨hw_ns_ge, hmid⟩, hw_im_le⟩, ?_⟩
    simp [w]
  · push Not at hmid
    rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at hmid; norm_num at hmid : w.re ≠ 0) with hwneg | hwpos
    · -- w.re < -1/2, use T • w
      right
      let w' : ℍ := ModularGroup.T • w
      have hw'_re : w'.re = w.re + 1 := ModularGroup.re_T_smul w
      have hw'_im : w'.im = w.im := ModularGroup.im_T_smul w
      have hw_re_lt : w.re < -1 / 2 := by rw [abs_of_neg hwneg] at hmid; linarith
      have hw_re_ge : -2 / 3 ≤ w.re := by linarith [(abs_le.mp hw_re_abs).1]
      have hw'_re_abs : |w'.re| ≤ 1 / 2 := by
        rw [hw'_re, abs_le]; constructor <;> linarith
      have hz_re_lt : z.re < 1 / 2 := by
        by_contra hge; push Not at hge
        have hzeq : z.re = 1 / 2 := le_antisymm (abs_le.mp hre).2 hge
        have hns1 : 1 ≤ Complex.normSq (z : ℂ) := by
          rw [Complex.normSq_apply]
          have hsq : 3 / 4 ≤ z.im ^ 2 := by
            have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
            rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
            norm_num at h1; exact h1
          change 1 ≤ z.re * z.re + z.im * z.im
          rw [hzeq]; nlinarith
        linarith
      have hw'_ns : 1 ≤ Complex.normSq (w' : ℂ) := by
        rw [Complex.normSq_apply]
        change 1 ≤ w'.re * w'.re + w'.im * w'.im
        rw [hw'_re, hw'_im]
        have hns_w : w.re * w.re + w.im * w.im = (Complex.normSq (z : ℂ))⁻¹ := by
          rw [← hw_ns, Complex.normSq_apply]; rfl
        have hcalc : (w.re + 1) * (w.re + 1) + w.im * w.im =
            (1 - 2 * z.re + Complex.normSq (z : ℂ)) / Complex.normSq (z : ℂ) := by
          have hexp : (w.re + 1) * (w.re + 1) + w.im * w.im =
              (w.re * w.re + w.im * w.im) + 2 * w.re + 1 := by ring
          rw [hexp, hns_w, hw_re]
          field_simp [hns_pos.ne']
          ring
        rw [hcalc, one_le_div hns_pos]
        linarith
      refine ⟨w', ⟨⟨hw'_ns, hw'_re_abs⟩, by rw [hw'_im]; exact hw_im_le⟩, ?_⟩
      simp [w', w, mul_smul]
    · -- 1/2 < w.re, use T⁻¹ • w
      left; right
      let w' : ℍ := ModularGroup.T⁻¹ • w
      have hw'_re : w'.re = w.re - 1 := ModularGroup.re_T_inv_smul w
      have hw'_im : w'.im = w.im := ModularGroup.im_T_inv_smul w
      have hw_re_gt : 1 / 2 < w.re := by rw [abs_of_pos hwpos] at hmid; exact hmid
      have hw_re_le : w.re ≤ 2 / 3 := (abs_le.mp hw_re_abs).2
      have hw'_re_abs : |w'.re| ≤ 1 / 2 := by
        rw [hw'_re, abs_le]; constructor <;> linarith
      have hz_re_gt : -1 / 2 < z.re := by
        by_contra hle; push Not at hle
        have hzeq : z.re = -1 / 2 := le_antisymm hle (by linarith [(abs_le.mp hre).1])
        have hns1 : 1 ≤ Complex.normSq (z : ℂ) := by
          rw [Complex.normSq_apply]
          have hsq : 3 / 4 ≤ z.im ^ 2 := by
            have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
            rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
            norm_num at h1; exact h1
          change 1 ≤ z.re * z.re + z.im * z.im
          rw [hzeq]; nlinarith
        linarith
      have hw'_ns : 1 ≤ Complex.normSq (w' : ℂ) := by
        rw [Complex.normSq_apply]
        change 1 ≤ w'.re * w'.re + w'.im * w'.im
        rw [hw'_re, hw'_im]
        have hns_w : w.re * w.re + w.im * w.im = (Complex.normSq (z : ℂ))⁻¹ := by
          rw [← hw_ns, Complex.normSq_apply]; rfl
        have hcalc : (w.re - 1) * (w.re - 1) + w.im * w.im =
            (1 + 2 * z.re + Complex.normSq (z : ℂ)) / Complex.normSq (z : ℂ) := by
          have hexp : (w.re - 1) * (w.re - 1) + w.im * w.im =
              (w.re * w.re + w.im * w.im) - 2 * w.re + 1 := by ring
          rw [hexp, hns_w, hw_re]
          field_simp [hns_pos.ne']
          ring
        rw [hcalc, one_le_div hns_pos]
        linarith
      refine ⟨w', ⟨⟨hw'_ns, hw'_re_abs⟩, by rw [hw'_im]; exact hw_im_le⟩, ?_⟩
      simp [w', w, mul_smul]

lemma stripLe2_subset_four_translates :
    stripLe2 ⊆ fdLe2 ∪ (ModularGroup.S⁻¹ • fdLe2) ∪
      ((ModularGroup.S⁻¹ * ModularGroup.T) • fdLe2) ∪
      ((ModularGroup.S⁻¹ * ModularGroup.T⁻¹) • fdLe2) := by
  intro z hz
  have hre : |z.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
  by_cases hns : 1 ≤ Complex.normSq (z : ℂ)
  · left; left; left; exact ⟨⟨hns, hre⟩, hz.2.2⟩
  · push Not at hns
    have hcov := strip_diff_fd_subset hre hz.2.1 hns
    rcases hcov with (h1 | h2) | h3
    · left; left; right; exact h1
    · left; right; exact h2
    · right; exact h3

lemma stripFull_subset_four_translates :
    stripFull ⊆ ModularGroup.fd ∪ (ModularGroup.S⁻¹ • ModularGroup.fd) ∪
      ((ModularGroup.S⁻¹ * ModularGroup.T) • ModularGroup.fd) ∪
      ((ModularGroup.S⁻¹ * ModularGroup.T⁻¹) • ModularGroup.fd) := by
  intro z hz
  have hre : |z.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
  by_cases hns : 1 ≤ Complex.normSq (z : ℂ)
  · left; left; left; exact ⟨hns, hre⟩
  · push Not at hns
    have hcov := strip_diff_fd_subset hre hz.2 hns
    have hsub : fdLe2 ⊆ ModularGroup.fd := fun w hw => hw.1
    rcases hcov with (h1 | h2) | h3
    · left; left; right; exact Set.smul_set_mono hsub h1
    · left; right; exact Set.smul_set_mono hsub h2
    · right; exact Set.smul_set_mono hsub h3

lemma setIntegral_le_four_mul_of_subset_smul {H : ℍ → ℝ} {A B : Set ℍ} {g₁ g₂ g₃ : SL(2, ℤ)}
    (hAm : MeasurableSet A)
    (hH_nn : ∀ τ, 0 ≤ H τ)
    (hH_inv : ∀ (g : SL(2, ℤ)) (τ : ℍ), H (g • τ) = H τ)
    (hA_int : IntegrableOn H A)
    (hB_sub : B ⊆ A ∪ (g₁ • A) ∪ (g₂ • A) ∪ (g₃ • A)) :
    IntegrableOn H B ∧ ∫ τ in B, H τ ≤ 4 * ∫ τ in A, H τ := by
  have hmeas_g : ∀ g : SL(2, ℤ), MeasurableSet (g • A) := by
    intro g
    let gR : GL (Fin 2) ℝ := (g.map (Int.castRingHom ℝ)).toGL
    have hpre : g • A = (fun τ : ℍ => gR⁻¹ • τ) ⁻¹' A := by
      ext τ; simp only [Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; have : gR⁻¹ • (g • z) = z := inv_smul_smul gR z; rwa [this]
      · intro h; exact ⟨gR⁻¹ • τ, h, smul_inv_smul gR τ⟩
    rw [hpre]
    exact hAm.preimage (Homeomorph.smul gR⁻¹).continuous.measurable
  have hsmul_int_eq : ∀ g : SL(2, ℤ), IntegrableOn H (g • A) ∧ ∫ τ in g • A, H τ = ∫ τ in A, H τ := by
    intro g
    let gR : GL (Fin 2) ℝ := (g.map (Int.castRingHom ℝ)).toGL
    have hemb : MeasurableEmbedding (fun τ : ℍ => g • τ) :=
      (Homeomorph.smul gR).measurableEmbedding
    have hmp : MeasurePreserving (fun τ : ℍ => g • τ) volume volume :=
      MeasureTheory.measurePreserving_smul gR volume
    have hmp_s : MeasurePreserving (fun τ : ℍ => g • τ) (volume.restrict A) (volume.restrict (g • A)) := by
      have h1 := hmp.restrict_preimage_emb hemb (g • A)
      have hpre : (fun τ : ℍ => g • τ) ⁻¹' (g • A) = A := by ext τ; simp [Set.mem_smul_set]
      rwa [hpre] at h1
    have hcomp_eq : H ∘ (fun τ : ℍ => g • τ) = H := funext (hH_inv g)
    have hint_g : IntegrableOn H (g • A) := by
      rw [IntegrableOn, ← hmp_s.integrable_comp_emb hemb, hcomp_eq]
      exact hA_int
    have heq_g : ∫ τ in g • A, H τ = ∫ τ in A, H τ := by
      rw [← hmp_s.integral_comp hemb H]
      simp_rw [hH_inv g]
    exact ⟨hint_g, heq_g⟩
  have h1 := hsmul_int_eq g₁
  have h2 := hsmul_int_eq g₂
  have h3 := hsmul_int_eq g₃
  have hu1 : IntegrableOn H (A ∪ g₁ • A) := hA_int.union h1.1
  have hu2 : IntegrableOn H (A ∪ g₁ • A ∪ g₂ • A) := hu1.union h2.1
  have hu3 : IntegrableOn H (A ∪ g₁ • A ∪ g₂ • A ∪ g₃ • A) := hu2.union h3.1
  refine ⟨hu3.mono_set hB_sub, ?_⟩
  have hle_union : ∀ {X Y : Set ℍ}, MeasurableSet X → MeasurableSet Y →
      IntegrableOn H X → IntegrableOn H Y →
      ∫ τ in X ∪ Y, H τ ≤ (∫ τ in X, H τ) + ∫ τ in Y, H τ := by
    intro X Y hXm hYm hX hY
    have hsplit : X ∪ Y = X ∪ (Y \ X) := Set.union_sdiff_self.symm
    have hdisj : Disjoint X (Y \ X) := disjoint_sdiff_self_right
    rw [hsplit, setIntegral_union hdisj (hYm.diff hXm) hX (hY.mono_set Set.sdiff_subset)]
    have hsub : ∫ τ in Y \ X, H τ ≤ ∫ τ in Y, H τ :=
      setIntegral_mono_set hY (ae_of_all _ hH_nn) (Eventually.of_forall Set.sdiff_subset)
    linarith
  calc ∫ τ in B, H τ
      ≤ ∫ τ in A ∪ g₁ • A ∪ g₂ • A ∪ g₃ • A, H τ :=
          setIntegral_mono_set hu3 (ae_of_all _ hH_nn) (Eventually.of_forall hB_sub)
    _ ≤ (∫ τ in A ∪ g₁ • A ∪ g₂ • A, H τ) + ∫ τ in g₃ • A, H τ :=
          hle_union ((hAm.union (hmeas_g g₁)).union (hmeas_g g₂)) (hmeas_g g₃) hu2 h3.1
    _ ≤ ((∫ τ in A ∪ g₁ • A, H τ) + ∫ τ in g₂ • A, H τ) + ∫ τ in g₃ • A, H τ := by
          linarith [hle_union (hAm.union (hmeas_g g₁)) (hmeas_g g₂) hu1 h2.1]
    _ ≤ (((∫ τ in A, H τ) + ∫ τ in g₁ • A, H τ) + ∫ τ in g₂ • A, H τ) + ∫ τ in g₃ • A, H τ := by
          linarith [hle_union hAm (hmeas_g g₁) hA_int h1.1]
    _ = 4 * ∫ τ in A, H τ := by rw [h1.2, h2.2, h3.2]; ring

/-- Case 1 of Roelcke's theorem: cuspidal eigenfunction (`a₀(y) = 0`). -/
lemma roelcke_real_cusp {u : ℂ → ℝ} {ev : ℝ} (hev_pos : 0 < ev) (hev_lt : ev < 1 / 4)
    (hsm : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im})
    (hne : ∃ z : ℍ, u (z : ℂ) ≠ 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), u ((g • z : ℍ) : ℂ) = u (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => u (z : ℂ) ^ 2) ModularGroup.fd)
    (hgs_int : IntegrableOn (fun τ : ℍ => hypGradSq u (τ : ℂ)) ModularGroup.fd)
    (hgs_eq : ∫ τ in ModularGroup.fd, hypGradSq u (τ : ℂ) = ev * ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2)
    (hgs_inv : ∀ (g : SL(2, ℤ)) (τ : ℍ), hypGradSq u ((g • τ : ℍ) : ℂ) = hypGradSq u (τ : ℂ))
    (hper_slice : ∀ y : ℝ, 0 < y → Function.Periodic (fun x : ℝ => u ((x : ℂ) + (y : ℂ) * Complex.I)) 1)
    (hslice_c1 : ∀ y : ℝ, 0 < y → ContDiff ℝ 1 (fun x : ℝ => u ((x : ℂ) + (y : ℂ) * Complex.I)))
    (hderiv_slice : ∀ (y : ℝ), 0 < y → ∀ x : ℝ,
      deriv (fun t : ℝ => u ((t : ℂ) + (y : ℂ) * Complex.I)) x = px u ((x : ℂ) + (y : ℂ) * Complex.I))
    (hmean0 : ∀ y : ℝ, 0 < y → ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) = 0) :
    False := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  -- Show ∫ fd, u^2 > 0 from ∃ z₀, u z₀ ≠ 0
  have hint_pos : 0 < ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2 := by
    rcases hne with ⟨z₀, hz₀⟩
    rcases ModularGroup.exists_smul_mem_fd z₀ with ⟨g₀, hg₀⟩
    have hu_fd : u ((g₀ • z₀ : ℍ) : ℂ) ≠ 0 := by rwa [hinv g₀ z₀]
    have hu_cont : Continuous (fun τ : ℍ => u (τ : ℂ)) :=
      hsm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
    have hne_open : IsOpen {τ : ℍ | u (τ : ℂ) ≠ 0} := isOpen_ne.preimage hu_cont
    have hex_fdo : ∃ w ∈ ModularGroup.fdo, u (w : ℂ) ≠ 0 := by
      have hmem_cl : g₀ • z₀ ∈ closure ModularGroup.fdo := by
        rw [← ModularGroup.fd_eq_closure_fdo]; exact hg₀
      rcases mem_closure_iff.mp hmem_cl _ hne_open hu_fd with ⟨w, hw1, hw2⟩
      exact ⟨w, hw2, hw1⟩
    rcases hex_fdo with ⟨w, hw_fdo, hw_ne⟩
    have hw_sq_pos : 0 < u (w : ℂ) ^ 2 := sq_pos_of_ne_zero hw_ne
    let U : Set ℍ := ModularGroup.fdo ∩ {τ : ℍ | u (w : ℂ) ^ 2 / 2 < u (τ : ℂ) ^ 2}
    have hU_open : IsOpen U :=
      ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const (hu_cont.pow 2))
    have hU_mem : w ∈ U := ⟨hw_fdo, by dsimp only [U, Set.mem_ofPred_eq]; linarith⟩
    have hU_sub : U ⊆ ModularGroup.fd := fun τ hτ => ModularGroup.fdo_subset_fd hτ.1
    have hU_vol_pos : 0 < volume U := by
      rw [volume_uhp_eq_prod_lintegral hU_open.measurableSet]
      have hU_prod_open : IsOpen (toProd '' U) := by
        rw [toProd_eq, Set.image_comp]
        exact Complex.equivRealProdCLM.toHomeomorph.isOpenMap _
          (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU_open)
      have hprod_pos : 0 < volume (toProd '' U) :=
        hU_prod_open.measure_pos volume ⟨toProd w, ⟨w, hU_mem, rfl⟩⟩
      rw [lintegral_pos_iff_support (by fun_prop)]
      have hsupp : Function.support (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹) ∩ toProd '' U = toProd '' U := by
        ext p
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
          and_iff_right_iff_imp]
        rintro ⟨z, -, rfl⟩
        exact inv_pos.mpr (sq_pos_of_pos z.im_pos)
      rw [Measure.restrict_apply' hU_prod_open.measurableSet, hsupp]
      exact hprod_pos
    -- Pick a small compact subset inside U with positive finite measure, or just use volume_fd_lt_top!
    have hU_vol_lt : volume U < ⊤ := lt_of_le_of_lt (measure_mono hU_sub) volume_fd_lt_top
    have hU_real_pos : 0 < volume.real U := ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt.ne
    have hconst_le : (u (w : ℂ) ^ 2 / 2) * volume.real U ≤ ∫ τ in U, u (τ : ℂ) ^ 2 := by
      have h1 : IntegrableOn (fun _ : ℍ => u (w : ℂ) ^ 2 / 2) U := integrableOn_const (hs := hU_vol_lt.ne)
      have h2 := setIntegral_mono_on h1 (hint.mono_set hU_sub) hU_open.measurableSet
        (fun τ hτ => hτ.2.le)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
      exact h2
    have hU_le_fd : ∫ τ in U, u (τ : ℂ) ^ 2 ≤ ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2 :=
      setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hU_sub)
    nlinarith
  -- Covering bounds on stripFull
  have hcov_u2 := setIntegral_le_four_mul_of_subset_smul (H := fun τ : ℍ => u (τ : ℂ) ^ 2)
    ModularGroup.isClosed_fd.measurableSet
    (fun _ => sq_nonneg _) (fun g τ => by rw [hinv g τ]) hint stripFull_subset_four_translates
  have hcov_gs := setIntegral_le_four_mul_of_subset_smul (H := fun τ : ℍ => hypGradSq u (τ : ℂ))
    ModularGroup.isClosed_fd.measurableSet
    (fun τ => by rw [hypGradSq]; positivity) hgs_inv hgs_int stripFull_subset_four_translates
  -- Fubini on stripFull: ∫ stripFull, u^2 ≤ (1/6) ∫ stripFull, hypGradSq u
  have hstrip_meas : MeasurableSet stripFull :=
    (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
      (measurableSet_Ici.preimage UpperHalfPlane.continuous_im.measurable)
  have hstrip_img : toProd '' stripFull = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ici (Real.sqrt 3 / 2) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, stripFull, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact hz
    · rintro ⟨hx, hy⟩
      have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
      exact ⟨⟨⟨x, y⟩, hypos⟩, ⟨hx, hy⟩, rfl, rfl⟩
  have hpoinc_strip : ∫ τ in stripFull, u (τ : ℂ) ^ 2 ≤
      (1 / 6 : ℝ) * ∫ τ in stripFull, hypGradSq u (τ : ℂ) := by
    have hu2_prod := (integrableOn_uhp_iff_prod hstrip_meas (fun w => u w ^ 2)).mp hcov_u2.1
    have hgs_prod := (integrableOn_uhp_iff_prod hstrip_meas (hypGradSq u)).mp hcov_gs.1
    rw [hstrip_img, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hu2_prod hgs_prod
    rw [setIntegral_uhp_eq_prod hstrip_meas (fun w => u w ^ 2),
      setIntegral_uhp_eq_prod hstrip_meas (hypGradSq u), hstrip_img,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ hu2_prod, integral_prod_symm _ hgs_prod, ← integral_const_mul]
    refine setIntegral_mono_on hu2_prod.integral_prod_right (hgs_prod.integral_prod_right.const_mul _)
      measurableSet_Ici fun y hy => ?_
    have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hy_ge : Real.sqrt 3 / 2 ≤ y := hy
    have hy_sq : 3 / 4 ≤ y ^ 2 := by
      have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ y ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
      norm_num at h1; exact h1
    have hpoinc := poincare_periodic (hslice_c1 y hypos) (hper_slice y hypos) (hmean0 y hypos)
    simp_rw [hderiv_slice y hypos] at hpoinc
    have hL : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (y ^ 2)⁻¹ * u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
        (y ^ 2)⁻¹ * ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      rw [integral_const_mul, intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    have hpx_c : ContinuousOn (px u) {z : ℂ | 0 < z.im} := fun z hz => by
      have hca : ContDiffAt ℝ 1 u z := (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.continuousAt.comp
        (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
    have hpy_c : ContinuousOn (py u) {z : ℂ | 0 < z.im} := fun z hz => by
      have hca : ContDiffAt ℝ 1 u z := (hsm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.continuousAt.comp
        (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
    have hgs_c : ContinuousOn (hypGradSq u) {z : ℂ | 0 < z.im} :=
      ((Complex.continuous_im.pow 2).continuousOn).mul ((hpx_c.pow 2).add (hpy_c.pow 2))
    have hR_ge : ∫ x in (-1 / 2 : ℝ)..(1 / 2), px u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 ≤
        ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (y ^ 2)⁻¹ * hypGradSq u ((x : ℂ) + (y : ℂ) * Complex.I) := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_mono_on
        ((hpx_c.pow 2).comp (by fun_prop) fun x _ => by simp [hypos]).integrableOn_Icc
        ((hgs_c.comp (by fun_prop) fun x _ => by simp [hypos]).const_mul _).integrableOn_Icc
        measurableSet_Icc fun x _ => ?_
      rw [hypGradSq]
      have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [him, inv_mul_cancel_left₀ (pow_ne_zero 2 hypos.ne')]
      nlinarith [sq_nonneg (py u ((x : ℂ) + (y : ℂ) * Complex.I))]
    rw [hL]
    have hinv_le : (y ^ 2)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have hu2_nn : 0 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    calc (y ^ 2)⁻¹ * ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2
        ≤ (4 / 3 : ℝ) * ∫ x in (-1 / 2 : ℝ)..(1 / 2), u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_le hu2_nn
      _ ≤ (1 / 6 : ℝ) * ∫ x in (-1 / 2 : ℝ)..(1 / 2), px u ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by linarith
      _ ≤ (1 / 6 : ℝ) * ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2),
            (y ^ 2)⁻¹ * hypGradSq u ((x : ℂ) + (y : ℂ) * Complex.I) := by linarith
  have hfd_sub_strip : ModularGroup.fd ⊆ stripFull := by
    intro z hz
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    have habs := abs_le.mp hz.2
    refine ⟨⟨by linarith, habs.2⟩, ?_⟩
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have h0 : 0 ≤ z.im - Real.sqrt 3 / 2 := by nlinarith [Real.sqrt_nonneg 3, z.im_pos]
    exact sub_nonneg.mp h0
  have hchain : ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2 ≤
      (2 / 3 : ℝ) * ev * ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2 := by
    calc ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2
        ≤ ∫ τ in stripFull, u (τ : ℂ) ^ 2 :=
            setIntegral_mono_set hcov_u2.1 (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hfd_sub_strip)
      _ ≤ (1 / 6 : ℝ) * ∫ τ in stripFull, hypGradSq u (τ : ℂ) := hpoinc_strip
      _ ≤ (1 / 6 : ℝ) * (4 * ∫ τ in ModularGroup.fd, hypGradSq u (τ : ℂ)) := by linarith [hcov_gs.2]
      _ = (2 / 3 : ℝ) * ev * ∫ τ in ModularGroup.fd, u (τ : ℂ) ^ 2 := by rw [hgs_eq]; ring
  nlinarith

/-- Case 2 (Part A) of Roelcke's theorem: upper bound `G₂ < 1` on `stripLe2`. -/
lemma roelcke_noncusp_upper {v : ℂ → ℝ} {ev s : ℝ}
    (hev_pos : 0 < ev) (hev_lt : ev < 1 / 4)
    (hs_gt : 1 / 2 < s) (hs_lt : s < 1) (hs_prod : s * (1 - s) = ev)
    (hv_sm : ContDiffOn ℝ ∞ v {z : ℂ | 0 < z.im})
    (hv_inv : ∀ (g : SL(2, ℤ)) (z : ℍ), v ((g • z : ℍ) : ℂ) = v (z : ℂ))
    (hv_a0 : ∀ y : ℝ, 0 < y → ∫ x in (-1 / 2 : ℝ)..(1 / 2), v ((x : ℂ) + (y : ℂ) * Complex.I) = y ^ (1 - s))
    (hv_int : IntegrableOn (fun τ : ℍ => v (τ : ℂ) ^ 2) ModularGroup.fd)
    (hv_gs_int : IntegrableOn (fun τ : ℍ => hypGradSq v (τ : ℂ)) ModularGroup.fd)
    (hv_gs_eq : ∫ τ in ModularGroup.fd, hypGradSq v (τ : ℂ) = ev * ∫ τ in ModularGroup.fd, v (τ : ℂ) ^ 2)
    (hv_gs_inv : ∀ (g : SL(2, ℤ)) (τ : ℍ), hypGradSq v ((g • τ : ℍ) : ℂ) = hypGradSq v (τ : ℂ)) :
    ∫ τ in stripLe2, (v (τ : ℂ) - (τ : ℂ).im ^ (1 - s)) ^ 2 < 1 := by
  let g : ℂ → ℝ := fun z => v z - z.im ^ (1 - s)
  -- Slice properties of g and v for any y > 0
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hv_per_T : ∀ z : ℍ, v ((z : ℂ) + 1) = v (z : ℂ) := by
    intro z
    have h := hv_inv ModularGroup.T z
    have hT : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
      simpa using ModularGroup.coe_T_zpow_smul_eq z (n := 1)
    rwa [hT] at h
  have hv_slice_c1 : ∀ y : ℝ, 0 < y → ContDiff ℝ 1 (fun x : ℝ => v ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y hy
    have hpath : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiff_const
    exact (hv_sm.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiff hpath fun x => by simp [hy]
  have hg_slice_c1 : ∀ y : ℝ, 0 < y → ContDiff ℝ 1 (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y hy
    have hsimp : (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) =
        fun x : ℝ => v ((x : ℂ) + (y : ℂ) * Complex.I) - y ^ (1 - s) := by ext x; simp [g]
    rw [hsimp]; exact (hv_slice_c1 y hy).sub contDiff_const
  have hg_per : ∀ y : ℝ, 0 < y → Function.Periodic (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) 1 := by
    intro y hy x
    dsimp only [g]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
    have h := hv_per_T τ
    have h1 : ((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I = (τ : ℂ) + 1 := by
      dsimp only [τ]; push_cast; ring
    rw [h1, h]
  have hg_mean0 : ∀ y : ℝ, 0 < y → ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    intro y hy
    have hsimp : (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) =
        fun x : ℝ => v ((x : ℂ) + (y : ℂ) * Complex.I) - y ^ (1 - s) := by ext x; simp [g]
    rw [hsimp, intervalIntegral.integral_sub ((hv_slice_c1 y hy).continuous.intervalIntegrable _ _)
      intervalIntegrable_const, hv_a0 y hy, intervalIntegral.integral_const]
    norm_num
  have hg_deriv : ∀ (y : ℝ), 0 < y → ∀ x : ℝ,
      deriv (fun t : ℝ => g ((t : ℂ) + (y : ℂ) * Complex.I)) x = px v ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro y hy x
    have hsimp : (fun t : ℝ => g ((t : ℂ) + (y : ℂ) * Complex.I)) =
        fun t : ℝ => v ((t : ℂ) + (y : ℂ) * Complex.I) - y ^ (1 - s) := by ext t; simp [g]
    rw [hsimp, deriv_sub_const]
    have hz : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by simp [hy]
    exact (hasDerivAt_re_slice ((hv_sm.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp))).deriv
  have hpy_mean : ∀ y : ℝ, 0 < y →
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), py v ((x : ℂ) + (y : ℂ) * Complex.I) = (1 - s) * y ^ (-s) := by
    intro y hy
    have h1 := hasDerivAt_integral_im_slice (hv_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hy
    have hev : (fun t : ℝ => ∫ x in (-1 / 2 : ℝ)..(1 / 2), v ((x : ℂ) + (t : ℂ) * Complex.I)) =ᶠ[𝓝 y]
        fun t : ℝ => t ^ (1 - s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun t ht => hv_a0 t ht
    have h2 : HasDerivAt (fun t : ℝ => t ^ (1 - s)) ((1 - s) * y ^ (1 - s - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have h3 := h1.congr_of_eventuallyEq hev.symm |>.unique h2
    have hexp : 1 - s - 1 = -s := by ring
    rwa [hexp] at h3
  -- Orthogonality on x ∈ [-1/2, 1/2] for any y > 0:
  -- ∫ v^2 = y^(2 - 2s) + ∫ g^2, and ∫ py v ^ 2 ≥ (1 - s)^2 * y^(-2s)
  have horth_v2 : ∀ y : ℝ, 0 < y →
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
        y ^ (2 - 2 * s) + ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
    intro y hy
    have hexp : ∀ x : ℝ, v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
        y ^ (2 - 2 * s) + 2 * y ^ (1 - s) * g ((x : ℂ) + (y : ℂ) * Complex.I) +
          g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      intro x
      have hdef : v ((x : ℂ) + (y : ℂ) * Complex.I) = y ^ (1 - s) + g ((x : ℂ) + (y : ℂ) * Complex.I) := by
        simp [g]
      have hsq : (y ^ (1 - s)) ^ 2 = y ^ (2 - 2 * s) := by
        rw [← Real.rpow_natCast (y ^ (1 - s)) 2, ← Real.rpow_mul hy.le]
        congr 1; norm_num; ring
      rw [hdef]; nlinarith [hsq]
    simp_rw [hexp]
    have hc1 : IntervalIntegrable (fun _ : ℝ => y ^ (2 - 2 * s)) volume (-1 / 2) (1 / 2) :=
      intervalIntegrable_const
    have hc2 : IntervalIntegrable (fun x : ℝ => 2 * y ^ (1 - s) * g ((x : ℂ) + (y : ℂ) * Complex.I))
        volume (-1 / 2) (1 / 2) :=
      ((hg_slice_c1 y hy).continuous.intervalIntegrable _ _).const_mul _
    have hc3 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)
        volume (-1 / 2) (1 / 2) :=
      ((hg_slice_c1 y hy).continuous.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hg_mean0 y hy]
    norm_num
  have horth_py2 : ∀ y : ℝ, 0 < y →
      (1 - s) ^ 2 * y ^ (-2 * s) ≤
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), py v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
    intro y hy
    have hpy_cont : ContinuousOn (fun x : ℝ => py v ((x : ℂ) + (y : ℂ) * Complex.I))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      have hpy_c : ContinuousOn (py v) {z : ℂ | 0 < z.im} := fun z hz => by
        have hca : ContDiffAt ℝ 1 v z := (hv_sm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.continuousAt.comp
          (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
      exact hpy_c.comp (by fun_prop) fun x _ => by simp [hy]
    have hcs := sq_intervalIntegral_le (a := -1 / 2) (b := 1 / 2) (by norm_num) hpy_cont
    rw [hpy_mean y hy] at hcs
    have hsub : (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 := by norm_num
    rw [hsub, one_mul, mul_pow, ← Real.rpow_natCast (y ^ (-s)) 2, ← Real.rpow_mul hy.le] at hcs
    have h2s : -s * (2 : ℕ) = -2 * s := by norm_num; ring
    rwa [h2s] at hcs
  -- PART A: Upper bound G₂ := ∫ stripLe2, g^2 ≤ 14 / 15 < 1
  let S₂ : Set ℍ := {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ioi (2 : ℝ)}
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
      (measurableSet_Ioi.preimage UpperHalfPlane.continuous_im.measurable)
  have hS₂_sub : S₂ ⊆ ModularGroup.fd := by
    intro z hz
    refine ⟨?_, abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩⟩
    rw [Complex.normSq_apply]
    change 1 ≤ z.re * z.re + z.im * z.im
    have : 2 < z.im := hz.2
    nlinarith
  have hfd_split2 : ModularGroup.fd = fdLe2 ∪ S₂ ∧ Disjoint fdLe2 S₂ := by
    constructor
    · ext z
      simp only [Set.mem_union, fdLe2, ModularGroup.truncatedFundamentalDomain, S₂,
        Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro hz
        by_cases h2 : z.im ≤ 2
        · exact Or.inl ⟨hz, h2⟩
        · push Not at h2
          have habs := abs_le.mp hz.2
          exact Or.inr ⟨⟨by linarith, habs.2⟩, h2⟩
      · rintro (⟨hz, _⟩ | hz)
        · exact hz
        · exact hS₂_sub hz
    · rw [Set.disjoint_left]
      intro z h1 h2
      have : z.im ≤ 2 := h1.2
      have : 2 < z.im := h2.2
      linarith
  have hS₂_img : toProd '' S₂ = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (2 : ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, S₂, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact hz
    · rintro ⟨hx, hy⟩
      exact ⟨⟨⟨x, y⟩, lt_trans (by norm_num) hy⟩, ⟨hx, hy⟩, rfl, rfl⟩
  -- Lower bound ∫ S₂, (hypGradSq v - ev * v^2) ≥ -1/2
  have hS₂_lower : -(1 / 2 : ℝ) ≤ ∫ τ in S₂, (hypGradSq v (τ : ℂ) - ev * v (τ : ℂ) ^ 2) := by
    have hint_S2 : IntegrableOn (fun τ : ℍ => hypGradSq v (τ : ℂ) - ev * v (τ : ℂ) ^ 2) S₂ :=
      (hv_gs_int.sub (hv_int.const_mul ev)).mono_set hS₂_sub
    have hprod := (integrableOn_uhp_iff_prod hS₂_meas (fun w => hypGradSq v w - ev * v w ^ 2)).mp hint_S2
    rw [hS₂_img, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    rw [setIntegral_uhp_eq_prod hS₂_meas (fun w => hypGradSq v w - ev * v w ^ 2), hS₂_img,
      Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hprod]
    have htail_int : IntegrableOn (fun y : ℝ => -((1 - s) * (2 * s - 1)) * y ^ (-2 * s)) (Set.Ioi (2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    have htail_val : ∫ y in Set.Ioi (2 : ℝ), -((1 - s) * (2 * s - 1)) * y ^ (-2 * s) =
        -(1 - s) * 2 ^ (1 - 2 * s) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
      have hexp : -2 * s + 1 = 1 - 2 * s := by ring
      have hden : 1 - 2 * s ≠ 0 := by linarith
      rw [hexp]
      have hnum : -((1 - s) * (2 * s - 1)) * (-(2 : ℝ) ^ (1 - 2 * s)) =
          (-(1 - s) * (2 : ℝ) ^ (1 - 2 * s)) * (1 - 2 * s) := by ring
      rw [← mul_div_assoc, hnum, mul_div_cancel_right₀ _ hden]
    have htail_ge : -(1 / 2 : ℝ) ≤ -(1 - s) * 2 ^ (1 - 2 * s) := by
      have hpow_le : (2 : ℝ) ^ (1 - 2 * s) ≤ 1 := by
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h1s : 0 < 1 - s := by linarith
      have h1s_le : 1 - s < 1 / 2 := by linarith
      nlinarith
    refine le_trans htail_ge (le_trans (le_of_eq htail_val.symm) ?_)
    refine setIntegral_mono_on htail_int hprod.integral_prod_right measurableSet_Ioi fun y hy => ?_
    have hypos : 0 < y := lt_trans (by norm_num) hy
    have hy2 : 2 < y := hy
    have hslice_eq : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          (y ^ 2)⁻¹ * (hypGradSq v ((x : ℂ) + (y : ℂ) * Complex.I) -
            ev * v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) =
        (∫ x in (-1 / 2 : ℝ)..(1 / 2), px v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) +
        (∫ x in (-1 / 2 : ℝ)..(1 / 2), py v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
        ev * (y ^ 2)⁻¹ * (∫ x in (-1 / 2 : ℝ)..(1 / 2), v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hpt : ∀ x : ℝ,
          (y ^ 2)⁻¹ * (hypGradSq v ((x : ℂ) + (y : ℂ) * Complex.I) -
            ev * v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) =
          (px v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + py v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
            (ev * (y ^ 2)⁻¹) * v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
        intro x
        rw [hypGradSq]
        have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [him]; field_simp [hypos.ne']
      simp_rw [hpt]
      have hpx_c : ContinuousOn (px v) {z : ℂ | 0 < z.im} := fun z hz => by
        have hca : ContDiffAt ℝ 1 v z := (hv_sm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.continuousAt.comp
          (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
      have hpy_c : ContinuousOn (py v) {z : ℂ | 0 < z.im} := fun z hz => by
        have hca : ContDiffAt ℝ 1 v z := (hv_sm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.continuousAt.comp
          (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
      have hi1 : IntervalIntegrable (fun x : ℝ => px v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)
          volume (-1 / 2) (1 / 2) :=
        ((hpx_c.pow 2).comp (by fun_prop) fun x _ => by simp [hypos]).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x : ℝ => py v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)
          volume (-1 / 2) (1 / 2) :=
        ((hpy_c.pow 2).comp (by fun_prop) fun x _ => by simp [hypos]).intervalIntegrable
      have hi3 : IntervalIntegrable (fun x : ℝ => (ev * (y ^ 2)⁻¹) * v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)
          volume (-1 / 2) (1 / 2) :=
        (((hv_slice_c1 y hypos).continuous.pow 2).intervalIntegrable _ _).const_mul _
      rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul]
    rw [hslice_eq, horth_v2 y hypos]
    have hpoinc := poincare_periodic (hg_slice_c1 y hypos) (hg_per y hypos) (hg_mean0 y hypos)
    simp_rw [hg_deriv y hypos] at hpoinc
    have hpy_lb := horth_py2 y hypos
    have hpow_y : (y ^ 2)⁻¹ * y ^ (2 - 2 * s) = y ^ (-2 * s) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hypos.le, ← Real.rpow_add hypos]
      congr 1; ring
    have hg2_nn : 0 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hevy : ev * (y ^ 2)⁻¹ ≤ 8 := by
      have hy4 : 4 ≤ y ^ 2 := by nlinarith
      have hinv : (y ^ 2)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    calc -((1 - s) * (2 * s - 1)) * y ^ (-2 * s)
        = ((1 - s) ^ 2 - ev) * y ^ (-2 * s) := by rw [← hs_prod]; ring
      _ = (1 - s) ^ 2 * y ^ (-2 * s) - ev * ((y ^ 2)⁻¹ * y ^ (2 - 2 * s)) := by rw [hpow_y]; ring
      _ ≤ (∫ x in (-1 / 2 : ℝ)..(1 / 2), px v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) +
          (∫ x in (-1 / 2 : ℝ)..(1 / 2), py v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
          ev * (y ^ 2)⁻¹ * (y ^ (2 - 2 * s) +
            ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
            nlinarith only [hpoinc, hpy_lb, hg2_nn, hevy]
  -- Energy bound on fdLe2: ∫ fdLe2, hypGradSq v ≤ 1/2 + ev * ∫ fdLe2, v^2
  have hfdLe2_sub : fdLe2 ⊆ ModularGroup.fd := fun _ h => h.1
  have hfdLe2_energy : ∫ τ in fdLe2, hypGradSq v (τ : ℂ) ≤
      1 / 2 + ev * ∫ τ in fdLe2, v (τ : ℂ) ^ 2 := by
    have hdiff_zero : ∫ τ in ModularGroup.fd, (hypGradSq v (τ : ℂ) - ev * v (τ : ℂ) ^ 2) = 0 := by
      rw [integral_sub hv_gs_int (hv_int.const_mul ev), integral_const_mul, hv_gs_eq, sub_self]
    have hint_diff : IntegrableOn (fun τ : ℍ => hypGradSq v (τ : ℂ) - ev * v (τ : ℂ) ^ 2) ModularGroup.fd :=
      hv_gs_int.sub (hv_int.const_mul ev)
    have hsplit := setIntegral_union (f := fun τ : ℍ => hypGradSq v (τ : ℂ) - ev * v (τ : ℂ) ^ 2)
      hfd_split2.2 hS₂_meas (hint_diff.mono_set hfdLe2_sub) (hint_diff.mono_set hS₂_sub)
    rw [← hfd_split2.1, hdiff_zero] at hsplit
    have hfdLe2_sub_eq : ∫ τ in fdLe2, (hypGradSq v (τ : ℂ) - ev * v (τ : ℂ) ^ 2) =
        (∫ τ in fdLe2, hypGradSq v (τ : ℂ)) - ev * ∫ τ in fdLe2, v (τ : ℂ) ^ 2 := by
      rw [integral_sub (hv_gs_int.mono_set hfdLe2_sub)
        ((hv_int.mono_set hfdLe2_sub).const_mul ev), integral_const_mul]
    rw [hfdLe2_sub_eq] at hsplit
    linarith only [hsplit, hS₂_lower]
  -- Covering bound on stripLe2
  have hstripLe2_meas : MeasurableSet stripLe2 :=
    (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
      (measurableSet_Icc.preimage UpperHalfPlane.continuous_im.measurable)
  have hstripLe2_img : toProd '' stripLe2 = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 2 := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, stripLe2, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact hz
    · rintro ⟨hx, hy⟩
      have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      exact ⟨⟨⟨x, y⟩, hypos⟩, ⟨hx, hy⟩, rfl, rfl⟩
  have hfdLe2_m : MeasurableSet fdLe2 :=
    (ModularGroup.isCompact_truncatedFundamentalDomain 2).isClosed.measurableSet
  have hcov2_gs := setIntegral_le_four_mul_of_subset_smul (H := fun τ : ℍ => hypGradSq v (τ : ℂ))
    hfdLe2_m
    (fun τ => by rw [hypGradSq]; positivity) hv_gs_inv
    (hv_gs_int.mono_set hfdLe2_sub) stripLe2_subset_four_translates
  have hcov2_v2 := setIntegral_le_four_mul_of_subset_smul (H := fun τ : ℍ => v (τ : ℂ) ^ 2)
    hfdLe2_m
    (fun _ => sq_nonneg _) (fun g τ => by rw [hv_inv g τ])
    (hv_int.mono_set hfdLe2_sub) stripLe2_subset_four_translates
  have hfdLe2_sub_stripLe2 : fdLe2 ⊆ stripLe2 := by
    intro z hz
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz.1
    have habs := abs_le.mp hz.1.2
    refine ⟨⟨by linarith, habs.2⟩, ⟨?_, hz.2⟩⟩
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have h0 : 0 ≤ z.im - Real.sqrt 3 / 2 := by nlinarith only [hsq, Real.sqrt_nonneg 3, z.im_pos]
    exact sub_nonneg.mp h0
  -- Continuity / integrability of g^2 on compact stripLe2
  have hg_cont : ContinuousOn g {z : ℂ | 0 < z.im} := by
    refine hv_sm.continuousOn.sub ?_
    exact ContinuousOn.rpow_const Complex.continuous_im.continuousOn fun z hz => Or.inl hz.ne'
  have hg2_strip_int : IntegrableOn (fun τ : ℍ => g (τ : ℂ) ^ 2) stripLe2 := by
    rw [integrableOn_uhp_iff_prod hstripLe2_meas (fun w => g w ^ 2), hstripLe2_img]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 2) := by
      intro p hp
      have hp2 : p.2 ≠ 0 := (lt_of_lt_of_le (by positivity) hp.2.1).ne'
      exact (((continuous_snd.continuousAt).pow 2).inv₀ (pow_ne_zero 2 hp2)).continuousWithinAt
    have h2 : ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 2) :=
      (hg_cont.pow 2).comp (by fun_prop) fun p hp => by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]
        exact lt_of_lt_of_le (by positivity) hp.2.1
    exact h1.mul h2
  set G₂ : ℝ := ∫ τ in stripLe2, g (τ : ℂ) ^ 2
  -- Poincare on stripLe2: G₂ ≤ (1/6) ∫ stripLe2, hypGradSq v
  have hG2_le_gs : G₂ ≤ (1 / 6 : ℝ) * ∫ τ in stripLe2, hypGradSq v (τ : ℂ) := by
    have hg2_prod := (integrableOn_uhp_iff_prod hstripLe2_meas (fun w => g w ^ 2)).mp hg2_strip_int
    have hgs_prod := (integrableOn_uhp_iff_prod hstripLe2_meas (hypGradSq v)).mp hcov2_gs.1
    rw [hstripLe2_img, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg2_prod hgs_prod
    dsimp only [G₂]
    rw [setIntegral_uhp_eq_prod hstripLe2_meas (fun w => g w ^ 2),
      setIntegral_uhp_eq_prod hstripLe2_meas (hypGradSq v), hstripLe2_img,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ hg2_prod, integral_prod_symm _ hgs_prod, ← integral_const_mul]
    refine setIntegral_mono_on hg2_prod.integral_prod_right (hgs_prod.integral_prod_right.const_mul _)
      measurableSet_Icc fun y hy => ?_
    have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
    have hy_sq : 3 / 4 ≤ y ^ 2 := by
      have hy_ge : Real.sqrt 3 / 2 ≤ y := hy.1
      have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ y ^ 2 := by nlinarith only [hy_ge, Real.sqrt_nonneg 3]
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; norm_num at h1; exact h1
    have hpoinc := poincare_periodic (hg_slice_c1 y hypos) (hg_per y hypos) (hg_mean0 y hypos)
    simp_rw [hg_deriv y hypos] at hpoinc
    have hL : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (y ^ 2)⁻¹ * g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
        (y ^ 2)⁻¹ * ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      rw [integral_const_mul, intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    have hR_ge : ∫ x in (-1 / 2 : ℝ)..(1 / 2), px v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 ≤
        ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (y ^ 2)⁻¹ * hypGradSq v ((x : ℂ) + (y : ℂ) * Complex.I) := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      have hpx_c : ContinuousOn (px v) {z : ℂ | 0 < z.im} := fun z hz => by
        have hca : ContDiffAt ℝ 1 v z := (hv_sm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.continuousAt.comp
          (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
      have hpy_c : ContinuousOn (py v) {z : ℂ | 0 < z.im} := fun z hz => by
        have hca : ContDiffAt ℝ 1 v z := (hv_sm.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.continuousAt.comp
          (hca.continuousAt_fderiv one_ne_zero)).continuousWithinAt
      have hgs_c : ContinuousOn (hypGradSq v) {z : ℂ | 0 < z.im} :=
        ((Complex.continuous_im.pow 2).continuousOn).mul ((hpx_c.pow 2).add (hpy_c.pow 2))
      refine setIntegral_mono_on
        ((hpx_c.pow 2).comp (by fun_prop) fun x _ => by simp [hypos]).integrableOn_Icc
        ((hgs_c.comp (by fun_prop) fun x _ => by simp [hypos]).const_mul _).integrableOn_Icc
        measurableSet_Icc fun x _ => ?_
      rw [hypGradSq]
      have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [him, inv_mul_cancel_left₀ (pow_ne_zero 2 hypos.ne')]
      nlinarith [sq_nonneg (py v ((x : ℂ) + (y : ℂ) * Complex.I))]
    rw [hL]
    have hinv_le : (y ^ 2)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have hg2_nn : 0 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    calc (y ^ 2)⁻¹ * ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2
        ≤ (4 / 3 : ℝ) * ∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_le hg2_nn
      _ ≤ (1 / 6 : ℝ) * ∫ x in (-1 / 2 : ℝ)..(1 / 2), px v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by linarith
      _ ≤ (1 / 6 : ℝ) * ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2),
            (y ^ 2)⁻¹ * hypGradSq v ((x : ℂ) + (y : ℂ) * Complex.I) := by linarith
  -- Orthogonality on stripLe2: ∫ stripLe2, v^2 ≤ 8/3 + G₂
  have hv2_stripLe2 : ∫ τ in stripLe2, v (τ : ℂ) ^ 2 ≤ 8 / 3 + G₂ := by
    have hv2_prod := (integrableOn_uhp_iff_prod hstripLe2_meas (fun w => v w ^ 2)).mp hcov2_v2.1
    have hg2_prod := (integrableOn_uhp_iff_prod hstripLe2_meas (fun w => g w ^ 2)).mp hg2_strip_int
    rw [hstripLe2_img, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hv2_prod hg2_prod
    dsimp only [G₂]
    rw [setIntegral_uhp_eq_prod hstripLe2_meas (fun w => v w ^ 2),
      setIntegral_uhp_eq_prod hstripLe2_meas (fun w => g w ^ 2), hstripLe2_img,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ hv2_prod, integral_prod_symm _ hg2_prod]
    have hpow_int : IntegrableOn (fun y : ℝ => y ^ (-2 * s)) (Set.Icc (Real.sqrt 3 / 2) 2) :=
      (ContinuousOn.rpow_const continuousOn_id fun y hy =>
        Or.inl (lt_of_lt_of_le (by positivity) hy.1).ne').integrableOn_Icc
    have heq_y : ∫ y in Set.Icc (Real.sqrt 3 / 2) 2,
          ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (y ^ 2)⁻¹ * v ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
        (∫ y in Set.Icc (Real.sqrt 3 / 2) 2, y ^ (-2 * s)) +
        ∫ y in Set.Icc (Real.sqrt 3 / 2) 2,
          ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (y ^ 2)⁻¹ * g ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      rw [← integral_add hpow_int hg2_prod.integral_prod_right]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      dsimp only
      rw [integral_const_mul, integral_const_mul,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        horth_v2 y hypos, mul_add]
      have hpow_y : (y ^ 2)⁻¹ * y ^ (2 - 2 * s) = y ^ (-2 * s) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hypos.le, ← Real.rpow_add hypos]
        congr 1; ring
      rw [hpow_y]
    rw [heq_y]
    have hpow_le : ∫ y in Set.Icc (Real.sqrt 3 / 2) 2, y ^ (-2 * s) ≤ 8 / 3 := by
      have hconst : IntegrableOn (fun _ : ℝ => (4 / 3 : ℝ)) (Set.Icc (Real.sqrt 3 / 2) 2) :=
        integrableOn_const (hs := by simp)
      have hle1 := setIntegral_mono_on hpow_int hconst measurableSet_Icc fun y hy => by
        have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
        by_cases hy1 : 1 ≤ y
        · calc y ^ (-2 * s) ≤ y ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
            _ = 1 := Real.rpow_zero y
            _ ≤ 4 / 3 := by norm_num
        · push Not at hy1
          have h1 : y ^ (-2 * s) ≤ y ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hypos hy1.le (by linarith)
          have h2 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
            rw [Real.rpow_neg hypos.le]; norm_cast
          have hy_sq : 3 / 4 ≤ y ^ 2 := by
            have hy_ge : Real.sqrt 3 / 2 ≤ y := hy.1
            have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ y ^ 2 := by nlinarith only [hy_ge, Real.sqrt_nonneg 3]
            rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq; exact hsq
          have h3 : (y ^ 2)⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
          linarith
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by
          have : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith), smul_eq_mul] at hle1
      have hsqrt_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      linarith
    linarith
  have hG2_upper : G₂ < 1 := by
    have hv2_mono : ∫ τ in fdLe2, v (τ : ℂ) ^ 2 ≤ ∫ τ in stripLe2, v (τ : ℂ) ^ 2 :=
      setIntegral_mono_set hcov2_v2.1 (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall hfdLe2_sub_stripLe2)
    have hstep : G₂ ≤ 1 / 3 + (2 / 3 : ℝ) * ev * (8 / 3 + G₂) := by
      have h1 : G₂ ≤ (1 / 6 : ℝ) * (4 * (1 / 2 + ev * ∫ τ in fdLe2, v (τ : ℂ) ^ 2)) := by
        linarith [hG2_le_gs, hcov2_gs.2, hfdLe2_energy]
      have h2 : ev * ∫ τ in fdLe2, v (τ : ℂ) ^ 2 ≤ ev * (8 / 3 + G₂) :=
        mul_le_mul_of_nonneg_left (le_trans hv2_mono hv2_stripLe2) hev_pos.le
      linarith
    have hG2_nn : 0 ≤ G₂ := setIntegral_nonneg hstripLe2_meas fun _ _ => sq_nonneg _
    nlinarith only [hstep, hG2_nn, hev_pos, hev_lt]
  exact hG2_upper

/-- Case 2 (Part B) of Roelcke's theorem: lower bound `1 < G₂` on `stripLe2`. -/
lemma roelcke_noncusp_lower {v : ℂ → ℝ} {s : ℝ}
    (hs_gt : 1 / 2 < s) (hs_lt : s < 1)
    (hv_sm : ContDiffOn ℝ ∞ v {z : ℂ | 0 < z.im})
    (hv_a0 : ∀ y : ℝ, 0 < y → ∫ x in (-1 / 2 : ℝ)..(1 / 2), v ((x : ℂ) + (y : ℂ) * Complex.I) = y ^ (1 - s))
    (hv_int_zero : ∫ τ in ModularGroup.fd, v (τ : ℂ) = 0)
    (hv_int : IntegrableOn (fun τ : ℍ => v (τ : ℂ) ^ 2) ModularGroup.fd) :
    1 < ∫ τ in stripLe2, (v (τ : ℂ) - (τ : ℂ).im ^ (1 - s)) ^ 2 := by
  let g : ℂ → ℝ := fun z => v z - z.im ^ (1 - s)
  have hv_int1 : IntegrableOn (fun τ : ℍ => v (τ : ℂ)) ModularGroup.fd := by
    have h1 : IntegrableOn (fun _ : ℍ => (1 : ℝ)) ModularGroup.fd :=
      integrableOn_const (hs := volume_fd_lt_top.ne)
    have hdom : IntegrableOn (fun τ : ℍ => 1 + v (τ : ℂ) ^ 2) ModularGroup.fd := h1.add hv_int
    have hmeas : AEStronglyMeasurable (fun τ : ℍ => v (τ : ℂ)) (volume.restrict ModularGroup.fd) :=
      (hv_sm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun τ => ?_)
    rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|v (τ : ℂ)| - 1), sq_abs (v (τ : ℂ))]
  have hstripLe2_meas : MeasurableSet stripLe2 :=
    (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
      (measurableSet_Icc.preimage UpperHalfPlane.continuous_im.measurable)
  have hstripLe2_img : toProd '' stripLe2 = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 2 := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, stripLe2, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact hz
    · rintro ⟨hx, hy⟩
      have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      exact ⟨⟨⟨x, y⟩, hypos⟩, ⟨hx, hy⟩, rfl, rfl⟩
  have hfdLe2_sub_stripLe2 : fdLe2 ⊆ stripLe2 := by
    intro z hz
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz.1
    have habs := abs_le.mp hz.1.2
    refine ⟨⟨by linarith, habs.2⟩, ⟨?_, hz.2⟩⟩
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have h0 : 0 ≤ z.im - Real.sqrt 3 / 2 := by nlinarith only [hsq, Real.sqrt_nonneg 3, z.im_pos]
    exact sub_nonneg.mp h0
  have hg_cont : ContinuousOn g {z : ℂ | 0 < z.im} := by
    refine hv_sm.continuousOn.sub ?_
    exact ContinuousOn.rpow_const Complex.continuous_im.continuousOn fun z hz => Or.inl hz.ne'
  have hg2_strip_int : IntegrableOn (fun τ : ℍ => g (τ : ℂ) ^ 2) stripLe2 := by
    rw [integrableOn_uhp_iff_prod hstripLe2_meas (fun w => g w ^ 2), hstripLe2_img]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 2) := by
      intro p hp
      have hp2 : p.2 ≠ 0 := (lt_of_lt_of_le (by positivity) hp.2.1).ne'
      exact (((continuous_snd.continuousAt).pow 2).inv₀ (pow_ne_zero 2 hp2)).continuousWithinAt
    have h2 : ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 2) :=
      (hg_cont.pow 2).comp (by fun_prop) fun p hp => by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]
        exact lt_of_lt_of_le (by positivity) hp.2.1
    exact h1.mul h2
  set G₂ : ℝ := ∫ τ in stripLe2, g (τ : ℂ) ^ 2
  -- PART B: Lower bound 1 < G₂ from ∫ fd, v = 0
  let S₁ : Set ℍ := {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ici (1 : ℝ)}
  let fdLt1 : Set ℍ := {z : ℍ | z ∈ ModularGroup.fd ∧ z.im < 1}
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_Icc.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable).inter
      (measurableSet_Ici.preimage UpperHalfPlane.continuous_im.measurable)
  have hfdLt1_meas : MeasurableSet fdLt1 :=
    ModularGroup.isClosed_fd.measurableSet.inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const).measurableSet
  have hS₁_sub : S₁ ⊆ ModularGroup.fd := by
    intro z hz
    refine ⟨?_, abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩⟩
    rw [Complex.normSq_apply]
    change 1 ≤ z.re * z.re + z.im * z.im
    have : 1 ≤ z.im := hz.2
    nlinarith
  have hfd_split1 : ModularGroup.fd = fdLt1 ∪ S₁ ∧ Disjoint fdLt1 S₁ := by
    constructor
    · ext z
      simp only [Set.mem_union, fdLt1, S₁, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici]
      constructor
      · intro hz
        by_cases h1 : z.im < 1
        · exact Or.inl ⟨hz, h1⟩
        · push Not at h1
          have habs := abs_le.mp hz.2
          exact Or.inr ⟨⟨by linarith, habs.2⟩, h1⟩
      · rintro (⟨hz, _⟩ | hz)
        · exact hz
        · exact hS₁_sub hz
    · rw [Set.disjoint_left]
      intro z h1 h2
      have : z.im < 1 := h1.2
      have : 1 ≤ z.im := h2.2
      linarith
  have hS₁_img : toProd '' S₁ = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ici (1 : ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, S₁, toProd, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact hz
    · rintro ⟨hx, hy⟩
      exact ⟨⟨⟨x, y⟩, lt_of_lt_of_le zero_lt_one hy⟩, ⟨hx, hy⟩, rfl, rfl⟩
  -- Compute ∫ S₁, v = 1 / s > 1
  have hS₁_int_val : ∫ τ in S₁, v (τ : ℂ) = 1 / s := by
    have hv_S1_prod := (integrableOn_uhp_iff_prod hS₁_meas v).mp (hv_int1.mono_set hS₁_sub)
    rw [hS₁_img, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hv_S1_prod
    rw [setIntegral_uhp_eq_prod hS₁_meas v, hS₁_img, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ hv_S1_prod]
    have hcongr : ∀ y ∈ Set.Ici (1 : ℝ),
        ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (y ^ 2)⁻¹ * v ((x : ℂ) + (y : ℂ) * Complex.I) =
          y ^ (-1 - s) := by
      intro y hy
      have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        hv_a0 y hypos, ← Real.rpow_natCast y 2, ← Real.rpow_neg hypos.le, ← Real.rpow_add hypos]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    have h1 : (-1 - s) + 1 = -s := by ring
    rw [h1, Real.one_rpow]
    field_simp [(by linarith : s ≠ 0)]
  -- On fdLt1: ∫ fdLt1, g ≤ ∫ fdLt1, v = -1 / s < -1
  have hfdLt1_sub_stripLe2 : fdLt1 ⊆ stripLe2 := by
    intro z hz
    exact hfdLe2_sub_stripLe2 ⟨hz.1, by linarith [hz.2]⟩
  have hg_fdLt1_int : IntegrableOn (fun τ : ℍ => g (τ : ℂ)) fdLt1 := by
    have h1 : IntegrableOn (fun _ : ℍ => (1 : ℝ)) fdLt1 :=
      integrableOn_const (hs := (lt_of_le_of_lt (measure_mono fun τ hτ => hτ.1) volume_fd_lt_top).ne)
    have hdom : IntegrableOn (fun τ : ℍ => 1 + g (τ : ℂ) ^ 2) fdLt1 :=
      h1.add (hg2_strip_int.mono_set hfdLt1_sub_stripLe2)
    have hmeas : AEStronglyMeasurable (fun τ : ℍ => g (τ : ℂ)) (volume.restrict fdLt1) :=
      (hg_cont.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun τ => ?_)
    rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|g (τ : ℂ)| - 1), sq_abs (g (τ : ℂ))]
  have hg_fdLt1_lt : ∫ τ in fdLt1, g (τ : ℂ) < -1 := by
    have hsplit := setIntegral_union hfd_split1.2 hS₁_meas
      (hv_int1.mono_set (fun τ hτ => hτ.1)) (hv_int1.mono_set hS₁_sub)
    rw [← hfd_split1.1, hv_int_zero, hS₁_int_val] at hsplit
    have hle : ∫ τ in fdLt1, g (τ : ℂ) ≤ ∫ τ in fdLt1, v (τ : ℂ) := by
      refine setIntegral_mono_on hg_fdLt1_int (hv_int1.mono_set (fun τ hτ => hτ.1)) hfdLt1_meas fun τ _ => ?_
      have hpos : 0 < τ.im ^ (1 - s) := Real.rpow_pos_of_pos τ.im_pos _
      change v (τ : ℂ) - τ.im ^ (1 - s) ≤ v (τ : ℂ)
      linarith
    have h1s : 1 < 1 / s := (one_lt_div (by linarith)).mpr hs_lt
    linarith
  -- Volume of fdLt1 < 1 (contained in [-1/2, 1/2] × [√3/2, 1] ⊂ [-1/2, 1/2] × [√3/2, ∞) \ [-1/2, 1/2] × [1, ∞))
  have hvol_fdLt1_lt : volume.real fdLt1 < 1 := by
    let B0 : Set ℍ := {z : ℍ | z.re ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ico (Real.sqrt 3 / 2) 1}
    have hsub_B0 : fdLt1 ⊆ B0 := by
      intro z hz
      have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz.1
      have habs := abs_le.mp hz.1.2
      refine ⟨⟨by linarith, habs.2⟩, ⟨?_, hz.2⟩⟩
      have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
      nlinarith [Real.sqrt_nonneg 3, z.im_pos]
    have hdisj_B0 : Disjoint B0 S₁ := by
      rw [Set.disjoint_left]; intro z h1 h2
      have hlt : z.im < 1 := h1.2.2
      have hge : 1 ≤ z.im := h2.2
      linarith
    have hunion_B0 : B0 ∪ S₁ = stripFull := by
      ext z
      simp only [Set.mem_union, B0, S₁, stripFull, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico, Set.mem_Ici]
      constructor
      · rintro (⟨hx, hy1, _⟩ | ⟨hx, hy1⟩)
        · exact ⟨hx, hy1⟩
        · refine ⟨hx, ?_⟩
          have : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
      · rintro ⟨hx, hy⟩
        by_cases h1 : z.im < 1
        · exact Or.inl ⟨hx, hy, h1⟩
        · push Not at h1; exact Or.inr ⟨hx, h1⟩
    have hvol_strip := volume_strip_eq (-1 / 2) (1 / 2) (Real.sqrt 3 / 2) (by positivity)
    have hvol_S1 := volume_strip_eq (-1 / 2) (1 / 2) 1 zero_lt_one
    have hvol_add : volume B0 + volume S₁ = volume stripFull := by
      rw [← hunion_B0, measure_union hdisj_B0 hS₁_meas]
    have hvol_B0_lt : volume B0 < ENNReal.ofReal 1 := by
      have hfin_S1 : volume S₁ ≠ ⊤ := by rw [hvol_S1]; exact ENNReal.ofReal_ne_top
      have hB0_eq : volume B0 = volume stripFull - volume S₁ := by
        rw [← hvol_add, ENNReal.add_sub_cancel_right hfin_S1]
      have hvol_sf : volume stripFull = ENNReal.ofReal ((1 / 2 - (-1 / 2 : ℝ)) / (Real.sqrt 3 / 2)) := hvol_strip
      rw [hB0_eq, hvol_sf, hvol_S1, ← ENNReal.ofReal_sub _ (by norm_num)]
      refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr ?_
      have hsqrt3 : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hdiv_lt : (1 / 2 - (-1 / 2 : ℝ)) / (Real.sqrt 3 / 2) < 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hvol_fdLt1_enn : volume fdLt1 < ENNReal.ofReal 1 :=
      lt_of_le_of_lt (measure_mono hsub_B0) hvol_B0_lt
    rw [Measure.real]
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hvol_fdLt1_enn
    simpa using h
  -- Cauchy-Schwarz on fdLt1 gives 1 < volume.real fdLt1 * G₂ ≤ G₂
  have hG2_lower : 1 < G₂ := by
    have hcs := sq_integral_le_mul (μ := volume.restrict fdLt1)
      (f := fun _ : ℍ => (1 : ℝ)) (g := fun τ : ℍ => g (τ : ℂ))
      (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono fun τ hτ => hτ.1) volume_fd_lt_top).ne))
      (hg2_strip_int.mono_set hfdLt1_sub_stripLe2)
      (by
        have heq : (fun τ : ℍ => (1 : ℝ) * g (τ : ℂ)) = fun τ : ℍ => g (τ : ℂ) := by
          ext τ; exact one_mul _
        rw [heq]; exact hg_fdLt1_int)
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
    have hsq_gt : 1 < (∫ τ in fdLt1, g (τ : ℂ)) ^ 2 := by nlinarith
    have hg2_mono : ∫ τ in fdLt1, g (τ : ℂ) ^ 2 ≤ G₂ :=
      setIntegral_mono_set hg2_strip_int (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall hfdLt1_sub_stripLe2)
    have hvol_eq : (volume.restrict fdLt1).real Set.univ = volume.real fdLt1 := by
      rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
    rw [hvol_eq] at hcs
    have hG2_nn : 0 ≤ G₂ := setIntegral_nonneg hstripLe2_meas fun _ _ => sq_nonneg _
    have hvol_nn : 0 ≤ volume.real fdLt1 := ENNReal.toReal_nonneg
    nlinarith only [hcs, hsq_gt, hg2_mono, hvol_fdLt1_lt, hG2_nn, hvol_nn]
  exact hG2_lower

/-- Roelcke's theorem for real-valued smooth `SL(2, ℤ)`-invariant `L^2` eigenfunctions. -/
lemma roelcke_real {u : ℂ → ℝ} {ev : ℝ} (hev_pos : 0 < ev) (hev_lt : ev < 1 / 4)
    (hsm : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im})
    (hne : ∃ z : ℍ, u (z : ℂ) ≠ 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), u ((g • z : ℍ) : ℂ) = u (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => u (z : ℂ) ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, -(z.im ^ 2) * Laplacian.laplacian u (z : ℂ) = ev * u (z : ℂ)) :
    False := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hper_T : ∀ z : ℍ, u ((z : ℂ) + 1) = u (z : ℂ) := by
    intro z
    have h := hinv ModularGroup.T z
    have hT : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
      simpa using ModularGroup.coe_T_zpow_smul_eq z (n := 1)
    rwa [hT] at h
  have hper_slice : ∀ y : ℝ, 0 < y → Function.Periodic (fun x : ℝ => u ((x : ℂ) + (y : ℂ) * Complex.I)) 1 := by
    intro y hy x
    let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
    have h := hper_T τ
    convert h using 2
    push_cast; ring
  have hslice_c1 : ∀ y : ℝ, 0 < y → ContDiff ℝ 1 (fun x : ℝ => u ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y hy
    have hpath : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiff_const
    exact (hsm.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiff hpath fun x => by simp [hy]
  have hderiv_slice : ∀ (y : ℝ), 0 < y → ∀ x : ℝ,
      deriv (fun t : ℝ => u ((t : ℂ) + (y : ℂ) * Complex.I)) x = px u ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro y hy x
    have hz : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by simp [hy]
    exact (hasDerivAt_re_slice ((hsm.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp))).deriv
  -- Green identities on fd
  rcases green_identities_fd hev_pos hsm hinv hint hlap with ⟨hint_zero, hgs_int, hgs_eq⟩
  -- SL(2, ℤ)-invariance of hypGradSq u
  have hgs_inv : ∀ (g : SL(2, ℤ)) (τ : ℍ), hypGradSq u ((g • τ : ℍ) : ℂ) = hypGradSq u (τ : ℂ) := by
    intro g τ
    rw [← hypGradSq_smul hsm g τ]
    have hev_eq : (fun z => u ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) =ᶠ[𝓝 (τ : ℂ)] u := by
      filter_upwards [hopen.mem_nhds τ.im_pos] with z hz
      let τz : ℍ := ⟨z, hz⟩
      rw [UpperHalfPlane.ofComplex_apply τz]
      exact hinv g τz
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev_eq
    rw [hypGradSq, hypGradSq, px, px, py, py, hfd]
  -- 0-th Fourier mode a₀(y) = c₂ * y ^ (1 - s)
  let s : ℝ := 1 / 2 + Real.sqrt (1 / 4 - ev)
  have hs_gt : 1 / 2 < s := by
    dsimp [s]; linarith [Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 / 4 - ev)]
  have hs_lt : s < 1 := by
    dsimp [s]
    have : Real.sqrt (1 / 4 - ev) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hs_prod : s * (1 - s) = ev := by
    dsimp [s]
    have hsq : Real.sqrt (1 / 4 - ev) ^ 2 = 1 / 4 - ev := Real.sq_sqrt (by linarith)
    nlinarith
  rcases a0_eq_c2_rpow hev_pos hev_lt hsm hper_T hint hlap with ⟨c₂, ha0⟩
  by_cases hc₂ : c₂ = 0
  · exact roelcke_real_cusp hev_pos hev_lt hsm hne hinv hint hgs_int hgs_eq hgs_inv
      hper_slice hslice_c1 hderiv_slice (fun y hy => by rw [ha0 y hy, hc₂, zero_mul])
  · -- Case 2: c₂ ≠ 0 (non-cuspidal). Normalize v = c₂⁻¹ * u so a₀(y) = y^(1 - s)!
    let v : ℂ → ℝ := fun z => c₂⁻¹ * u z
    have hv_sm : ContDiffOn ℝ ∞ v {z : ℂ | 0 < z.im} := contDiffOn_const.mul hsm
    have hv_inv : ∀ (g : SL(2, ℤ)) (z : ℍ), v ((g • z : ℍ) : ℂ) = v (z : ℂ) :=
      fun g z => by dsimp only [v]; rw [hinv g z]
    have hv_a0 : ∀ y : ℝ, 0 < y → ∫ x in (-1 / 2 : ℝ)..(1 / 2), v ((x : ℂ) + (y : ℂ) * Complex.I) = y ^ (1 - s) := by
      intro y hy
      simp only [v, intervalIntegral.integral_const_mul, ha0 y hy]
      change c₂⁻¹ * (c₂ * y ^ (1 - s)) = y ^ (1 - s)
      field_simp [hc₂]
    have hv_int_zero : ∫ τ in ModularGroup.fd, v (τ : ℂ) = 0 := by
      simp [v, integral_const_mul, hint_zero]
    have hv_int : IntegrableOn (fun τ : ℍ => v (τ : ℂ) ^ 2) ModularGroup.fd := by
      have heq : (fun τ : ℍ => v (τ : ℂ) ^ 2) = fun τ : ℍ => (c₂⁻¹ ^ 2) * u (τ : ℂ) ^ 2 := by
        ext τ; simp [v, mul_pow]
      rw [heq]; exact hint.const_mul _
    have hv_int1 : IntegrableOn (fun τ : ℍ => v (τ : ℂ)) ModularGroup.fd := by
      have h1 : IntegrableOn (fun _ : ℍ => (1 : ℝ)) ModularGroup.fd :=
        integrableOn_const (hs := volume_fd_lt_top.ne)
      have hdom : IntegrableOn (fun τ : ℍ => 1 + v (τ : ℂ) ^ 2) ModularGroup.fd := h1.add hv_int
      have hmeas : AEStronglyMeasurable (fun τ : ℍ => v (τ : ℂ)) (volume.restrict ModularGroup.fd) :=
        (hv_sm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos).aestronglyMeasurable
      refine hdom.mono' hmeas (ae_of_all _ fun τ => ?_)
      rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|v (τ : ℂ)| - 1), sq_abs (v (τ : ℂ))]
    have hv_px : ∀ z ∈ {z : ℂ | 0 < z.im}, px v z = c₂⁻¹ * px u z := by
      intro z hz
      have hd := (hsm.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
      have hf : fderiv ℝ v z = c₂⁻¹ • fderiv ℝ u z := (hd.hasFDerivAt.const_mul c₂⁻¹).fderiv
      simp [px, hf]
    have hv_py : ∀ z ∈ {z : ℂ | 0 < z.im}, py v z = c₂⁻¹ * py u z := by
      intro z hz
      have hd := (hsm.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
      have hf : fderiv ℝ v z = c₂⁻¹ • fderiv ℝ u z := (hd.hasFDerivAt.const_mul c₂⁻¹).fderiv
      simp [py, hf]
    have hv_gs_eq_pt : ∀ τ : ℍ, hypGradSq v (τ : ℂ) = (c₂⁻¹ ^ 2) * hypGradSq u (τ : ℂ) := by
      intro τ; rw [hypGradSq, hypGradSq, hv_px _ τ.im_pos, hv_py _ τ.im_pos]; ring
    have hv_gs_int : IntegrableOn (fun τ : ℍ => hypGradSq v (τ : ℂ)) ModularGroup.fd := by
      simp_rw [hv_gs_eq_pt]; exact hgs_int.const_mul _
    have hv_gs_eq : ∫ τ in ModularGroup.fd, hypGradSq v (τ : ℂ) = ev * ∫ τ in ModularGroup.fd, v (τ : ℂ) ^ 2 := by
      have h1 : (fun τ : ℍ => v (τ : ℂ) ^ 2) = fun τ : ℍ => (c₂⁻¹ ^ 2) * u (τ : ℂ) ^ 2 := by
        ext τ; simp [v, mul_pow]
      simp_rw [hv_gs_eq_pt]
      rw [h1, integral_const_mul, integral_const_mul, hgs_eq]; ring
    have hv_gs_inv : ∀ (g : SL(2, ℤ)) (τ : ℍ), hypGradSq v ((g • τ : ℍ) : ℂ) = hypGradSq v (τ : ℂ) := by
      intro g τ; simp_rw [hv_gs_eq_pt]; rw [hgs_inv g τ]
    -- Define g(z) = v(z) - z.im ^ (1 - s)
    have hup := roelcke_noncusp_upper hev_pos hev_lt hs_gt hs_lt hs_prod hv_sm hv_inv hv_a0
      hv_int hv_gs_int hv_gs_eq hv_gs_inv
    have hlo := roelcke_noncusp_lower hs_gt hs_lt hv_sm hv_a0 hv_int_zero hv_int
    linarith

/-- Roelcke's theorem for `SL(2, ℤ)` (complex-valued `f : ℂ → ℂ`): every positive Laplace
eigenvalue of a nonzero smooth `SL(2, ℤ)`-invariant `L^2` eigenfunction is at least `1/4`. -/
theorem roelcke_main
    (f : ℂ → ℂ) (eigenvalue : ℝ) (hev_pos : 0 < eigenvalue)
    (hsm : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hne : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f ((g • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : ∀ g : SL(2, ℤ), IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) :
    1 / 4 ≤ eigenvalue := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hint1 : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd := by
    have h := hint 1
    simpa using h
  rcases hne with ⟨z₀, hz₀⟩
  have hre_or_im : (f (z₀ : ℂ)).re ≠ 0 ∨ (f (z₀ : ℂ)).im ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hz₀ (Complex.ext hboth.1 hboth.2)
  rcases hre_or_im with hre_ne | him_ne
  · refine roelcke_real (u := fun z => (f z).re) hev_pos hlt
      (Complex.reCLM.contDiff.comp_contDiffOn hsm)
      ⟨z₀, hre_ne⟩
      (fun g z => congrArg Complex.re (hinv g z))
      ?_ ?_
    · refine hint1.mono'
        (((Complex.reCLM.contDiff.comp_contDiffOn hsm).continuousOn.pow 2).comp_continuous
          UpperHalfPlane.continuous_coe fun z => z.im_pos).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f (z : ℂ))) 2
    · intro z
      have hca : ContDiffAt ℝ 2 f (z : ℂ) :=
        (hsm.contDiffAt (hopen.mem_nhds z.im_pos)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [re_laplacian_eq hca]
      have h := congrArg Complex.re (hlap z)
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at h
      exact h
  · refine roelcke_real (u := fun z => (f z).im) hev_pos hlt
      (Complex.imCLM.contDiff.comp_contDiffOn hsm)
      ⟨z₀, him_ne⟩
      (fun g z => congrArg Complex.im (hinv g z))
      ?_ ?_
    · refine hint1.mono'
        (((Complex.imCLM.contDiff.comp_contDiffOn hsm).continuousOn.pow 2).comp_continuous
          UpperHalfPlane.continuous_coe fun z => z.im_pos).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (f (z : ℂ))) 2
    · intro z
      have hca : ContDiffAt ℝ 2 f (z : ℂ) :=
        (hsm.contDiffAt (hopen.mem_nhds z.im_pos)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [im_laplacian_eq hca]
      have h := congrArg Complex.im (hlap z)
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at h
      exact h

end RoelckeProof

-- Step wp-selberg-s-1-4-conjecture.R2.H1: hypothesis H1 of reduction wp-selberg-s-1-4-conjecture.R2
-- Credit: @chenyangsu

theorem OMA.solution : OMA.R_wp_selberg_s_1_4_conjecture_R2.H1 := by
  exact RoelckeProof.roelcke_main
