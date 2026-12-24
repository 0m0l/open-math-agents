import OMAStatements.S_mo_332715
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disproof of MathOverflow 332715

We refute `OMA.S_mo_332715.main` at `n = 2` on the smooth connected projective plane
`M = ℝP² = S² / {±1}` equipped with its standard round Riemannian metric `gTilde` of constant
sectional curvature `+1 > 0`, taking `c(t) = [((1/2) cos t, (1/2) sin t, √3/2)]` (`T = 2π`), a
smooth contractible simple closed curve on `ℝP²`. If `g` is any smooth Riemannian metric of
positive sectional curvature on `ℝP²` realizing `c` as a geodesic (even up to arbitrary smooth
regular reparametrization), pulling `g` back to the spherical cylinder `(0, π) × ℝ` makes both
disjoint lifts `φ = π/6` and `φ = 5π/6` geodesics with vanishing Liouville-Gauss boundary
term `ω_θ`, while integrating `∂_φ ω_θ - ∂_θ ω_φ = R_{0110} / √(det G) > 0` over
`[π/6, 5π/6] × [0, 2π]` yields `0 < ∫∫ K dA = 0`, a contradiction.
-/

noncomputable section

namespace MO332715Proof

open OMA.S_mo_332715 MeasureTheory
open scoped Manifold ContDiff

abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

def mkE2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

lemma mkE2_apply_zero (a b : ℝ) : (mkE2 a b).ofLp 0 = a := rfl
lemma mkE2_apply_one (a b : ℝ) : (mkE2 a b).ofLp 1 = b := rfl

lemma mkE2_eta (y : E2) : mkE2 (y.ofLp 0) (y.ofLp 1) = y := by
  ext i; fin_cases i <;> rfl

lemma e2_single_zero : (EuclideanSpace.single 0 (1 : ℝ) : E2) = mkE2 1 0 := by
  ext i; fin_cases i <;> simp [mkE2]

lemma e2_single_one : (EuclideanSpace.single 1 (1 : ℝ) : E2) = mkE2 0 1 := by
  ext i; fin_cases i <;> simp [mkE2]

lemma contDiff_ofLp_apply {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun y : Euc n => y.ofLp i) :=
  (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).contDiff

lemma contDiff_mkE2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f g : α → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => mkE2 (f x) (g x)) := by
  have h : (fun x => mkE2 (f x) (g x)) =
      fun x => f x • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
        g x • (EuclideanSpace.single 1 (1 : ℝ) : E2) := by
    ext x i; fin_cases i <;> simp [mkE2]
  rw [h]; exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

lemma contDiffOn_mkE2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {s : Set α} {f g : α → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => mkE2 (f x) (g x)) s := by
  have h : (fun x => mkE2 (f x) (g x)) =
      fun x => f x • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
        g x • (EuclideanSpace.single 1 (1 : ℝ) : E2) := by
    ext x i; fin_cases i <;> simp [mkE2]
  rw [h]; exact (hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)

/-! ### Section 1: Two-dimensional local Riemannian calculus and the Liouville-Gauss identity -/

lemma hasDerivAt_mkE2_left (b t : ℝ) :
    HasDerivAt (fun s : ℝ => mkE2 s b) (EuclideanSpace.single 0 (1 : ℝ)) t := by
  have h0 : HasDerivAt (fun s : ℝ => mkE2 0 b + s • (EuclideanSpace.single 0 (1 : ℝ) : E2))
      ((1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) t :=
    ((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add (mkE2 0 b)
  rw [one_smul] at h0
  refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  ext i; fin_cases i <;> simp [mkE2]

lemma hasDerivAt_mkE2_right (a t : ℝ) :
    HasDerivAt (fun s : ℝ => mkE2 a s) (EuclideanSpace.single 1 (1 : ℝ)) t := by
  have h0 : HasDerivAt (fun s : ℝ => mkE2 a 0 + s • (EuclideanSpace.single 1 (1 : ℝ) : E2))
      ((1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) t :=
    ((hasDerivAt_id t).smul_const (EuclideanSpace.single 1 (1 : ℝ))).const_add (mkE2 a 0)
  rw [one_smul] at h0
  refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  ext i; fin_cases i <;> simp [mkE2]

lemma coordDeriv_hasDerivAt_zero {f : E2 → ℝ} {a b : ℝ} (hf : DifferentiableAt ℝ f (mkE2 a b)) :
    HasDerivAt (fun s : ℝ => f (mkE2 s b)) (coordDeriv f 0 (mkE2 a b)) a :=
  hf.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_mkE2_left b a)

lemma coordDeriv_hasDerivAt_one {f : E2 → ℝ} {a b : ℝ} (hf : DifferentiableAt ℝ f (mkE2 a b)) :
    HasDerivAt (fun s : ℝ => f (mkE2 a s)) (coordDeriv f 1 (mkE2 a b)) b :=
  hf.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_mkE2_right a b)

lemma contDiffOn_coordDeriv {f : E2 → ℝ} {U : Set E2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (coordDeriv f i) U := by
  have hfd : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ f U y (EuclideanSpace.single i 1)) U :=
    (hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)).clm_apply contDiffOn_const
  exact hfd.congr fun y hy => by
    simp only [coordDeriv, fderivWithin_of_isOpen hU hy]

lemma coordDeriv_add {f g : E2 → ℝ} {y : E2} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    coordDeriv (fun z => f z + g z) i y = coordDeriv f i y + coordDeriv g i y := by
  have h := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  simp only [coordDeriv, h, add_apply]

lemma coordDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → E2 → ℝ} {y : E2}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) y) (i : Fin 2) :
    coordDeriv (fun z => ∑ a ∈ s, f a z) i y = ∑ a ∈ s, coordDeriv (f a) i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordDeriv]
  | @insert a t ha ih =>
    have hsum_d : DifferentiableAt ℝ (fun z => ∑ b ∈ t, f b z) y :=
      DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hcongr : (fun z => ∑ b ∈ insert a t, f b z) = fun z => f a z + ∑ b ∈ t, f b z :=
      funext fun z => Finset.sum_insert ha
    rw [hcongr, coordDeriv_add (hf a (Finset.mem_insert_self a t)) hsum_d i,
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

lemma coordDeriv_sub {f g : E2 → ℝ} {y : E2} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    coordDeriv (fun z => f z - g z) i y = coordDeriv f i y - coordDeriv g i y := by
  have h := (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv
  simp only [coordDeriv, h, sub_apply]

lemma coordDeriv_mul {f g : E2 → ℝ} {y : E2} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    coordDeriv (fun z => f z * g z) i y = f y * coordDeriv g i y + coordDeriv f i y * g y := by
  have hm := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [coordDeriv, hm, add_apply, smul_apply,
    smul_eq_mul]
  ring

lemma coordDeriv_const_mul {f : E2 → ℝ} (c : ℝ) {y : E2} (hf : DifferentiableAt ℝ f y) (i : Fin 2) :
    coordDeriv (fun z => c * f z) i y = c * coordDeriv f i y := by
  rw [coordDeriv_mul (differentiableAt_const c) hf i]
  have hc : coordDeriv (fun _ : E2 => c) i y = 0 := by simp [coordDeriv]
  rw [hc, zero_mul, add_zero]

lemma coordDeriv_neg {f : E2 → ℝ} {y : E2} (hf : DifferentiableAt ℝ f y) (i : Fin 2) :
    coordDeriv (fun z => -f z) i y = -coordDeriv f i y := by
  simpa only [neg_one_mul] using coordDeriv_const_mul (-1) hf i

lemma diffAt_div {f g : E2 → ℝ} {y : E2} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (hgy : g y ≠ 0) :
    DifferentiableAt ℝ (fun z => f z / g z) y := by
  have hinv : DifferentiableAt ℝ (fun z => (g z)⁻¹) y :=
    ((hasDerivAt_inv hgy).comp_hasFDerivAt y hg.hasFDerivAt).differentiableAt
  have hm : DifferentiableAt ℝ (fun z => f z * (g z)⁻¹) y := hf.mul hinv
  simpa only [div_eq_mul_inv] using hm

lemma coordDeriv_div {f g : E2 → ℝ} {y : E2} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (hgy : g y ≠ 0) (i : Fin 2) :
    coordDeriv (fun z => f z / g z) i y =
      (coordDeriv f i y * g y - f y * coordDeriv g i y) / (g y) ^ 2 := by
  have hinv : HasFDerivAt (fun z => (g z)⁻¹) (-(g y ^ 2)⁻¹ • fderiv ℝ g y) y := by
    have h0 := (hasDerivAt_inv hgy).comp_hasFDerivAt y hg.hasFDerivAt
    exact h0.congr_fderiv (by ext v; simp [smul_eq_mul])
  have hinv_d : DifferentiableAt ℝ (fun z => (g z)⁻¹) y := hinv.differentiableAt
  simp only [div_eq_mul_inv]
  rw [coordDeriv_mul hf hinv_d i]
  have hci : coordDeriv (fun z => (g z)⁻¹) i y = -(g y ^ 2)⁻¹ * coordDeriv g i y := by
    simp only [coordDeriv, hinv.fderiv]; simp [smul_eq_mul]
  rw [hci]; field_simp [hgy]; ring

lemma coordDeriv_sqrt {f : E2 → ℝ} {y : E2} (hf : DifferentiableAt ℝ f y) (hpos : 0 < f y)
    (i : Fin 2) :
    coordDeriv (fun z => Real.sqrt (f z)) i y = coordDeriv f i y / (2 * Real.sqrt (f y)) := by
  have hs := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt y hf.hasFDerivAt
  have h1 : coordDeriv (fun z => Real.sqrt (f z)) i y =
      ((2 * Real.sqrt (f y))⁻¹ • fderiv ℝ f y) (EuclideanSpace.single i 1) := by
    have hs' : HasFDerivAt (fun z => Real.sqrt (f z))
        ((2 * Real.sqrt (f y))⁻¹ • fderiv ℝ f y) y :=
      hs.congr_fderiv (by ext v; simp [smul_eq_mul])
    simp only [coordDeriv, hs'.fderiv]
  rw [h1, smul_apply, smul_eq_mul, inv_mul_eq_div]; rfl

lemma coordDeriv_congr {f g : E2 → ℝ} {y : E2} (h : f =ᶠ[nhds y] g) (i : Fin 2) :
    coordDeriv f i y = coordDeriv g i y := by
  simp only [coordDeriv, h.fderiv_eq]

/-- Symmetry of mixed partial derivatives `∂_0 ∂_1 f = ∂_1 ∂_0 f` on an open set for `C^∞` `f`. -/
lemma coordDeriv_comm {f : E2 → ℝ} {U : Set E2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {y : E2} (hy : y ∈ U) :
    coordDeriv (coordDeriv f 1) 0 y = coordDeriv (coordDeriv f 0) 1 y := by
  have h2 : ContDiffAt ℝ ∞ f y := hf.contDiffAt (hU.mem_nhds hy)
  have h2le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top
  have hsymm := (h2.of_le h2le).isSymmSndFDerivAt le_rfl
  have heq : ∀ i j : Fin 2, coordDeriv (coordDeriv f j) i y =
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    have hff : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (h2.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
    let ev : (E2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    have happ : HasFDerivAt (ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) y)) y :=
      ev.hasFDerivAt.comp y hff.hasFDerivAt
    change fderiv ℝ (ev ∘ fderiv ℝ f) y (EuclideanSpace.single i 1) = _
    rw [happ.fderiv]; rfl
  rw [heq 0 1, heq 1 0]
  exact hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

lemma fderiv_apply_eq_sum_coordDeriv {f : E2 → ℝ} {y : E2} (_hf : DifferentiableAt ℝ f y)
    (v : E2) :
    fderiv ℝ f y v = v.ofLp 0 * coordDeriv f 0 y + v.ofLp 1 * coordDeriv f 1 y := by
  have hv : v = v.ofLp 0 • EuclideanSpace.single 0 1 + v.ofLp 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, coordDeriv]

/-- Chain rule for `coordDeriv (f ∘ F)`. -/
lemma coordDeriv_comp {f : E2 → ℝ} {F : E2 → E2} {y : E2}
    (hf : DifferentiableAt ℝ f (F y)) (hF : DifferentiableAt ℝ F y) (i : Fin 2) :
    coordDeriv (fun z => f (F z)) i y =
      ∑ a : Fin 2, coordDeriv (fun z => (F z).ofLp a) i y * coordDeriv f a (F y) := by
  have hc : fderiv ℝ (f ∘ F) y = (fderiv ℝ f (F y)).comp (fderiv ℝ F y) :=
    fderiv_comp y hf hF
  have hcomp : coordDeriv (fun z => f (F z)) i y =
      fderiv ℝ f (F y) (fderiv ℝ F y (EuclideanSpace.single i 1)) := by
    change fderiv ℝ (f ∘ F) y _ = _; rw [hc]; rfl
  have hproj : ∀ a : Fin 2, (fderiv ℝ F y (EuclideanSpace.single i 1)).ofLp a =
      coordDeriv (fun z => (F z).ofLp a) i y := fun a => by
    have hp := ((EuclideanSpace.proj a : E2 →L[ℝ] ℝ).hasFDerivAt.comp y hF.hasFDerivAt).fderiv
    simp only [coordDeriv]; change _ = fderiv ℝ ((EuclideanSpace.proj a) ∘ F) y _
    rw [hp]; rfl
  rw [hcomp, fderiv_apply_eq_sum_coordDeriv hf, Fin.sum_univ_two, hproj 0, hproj 1]

/-- Chain rule for `deriv (f ∘ γ)` where `γ : ℝ → E2`. -/
lemma deriv_comp_e2 {f : E2 → ℝ} {γ : ℝ → E2} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s => f (γ s)) t =
      ∑ a : Fin 2, deriv (fun s => (γ s).ofLp a) t * coordDeriv f a (γ t) := by
  have hc : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) (deriv γ t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hproj : ∀ a : Fin 2, (deriv γ t).ofLp a = deriv (fun s => (γ s).ofLp a) t := fun a =>
    (((EuclideanSpace.proj a : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv).symm
  rw [hc.deriv, fderiv_apply_eq_sum_coordDeriv hf, Fin.sum_univ_two, hproj 0, hproj 1]

/-- Abstract 2D local Christoffel, Riemann, determinant, and connection 1-form operators. -/
def det2 (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (y : E2) : ℝ :=
  G y 0 0 * G y 1 1 - G y 0 1 * G y 1 0

def chr2 (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (y : E2) (k i j : Fin 2) : ℝ :=
  ∑ l : Fin 2, (1 / 2 : ℝ) * (G y)⁻¹ k l *
    (coordDeriv (fun z => G z j l) i y +
      coordDeriv (fun z => G z i l) j y -
      coordDeriv (fun z => G z i j) l y)

def riem2 (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (y : E2) (l i j k : Fin 2) : ℝ :=
  coordDeriv (fun z => chr2 G z l j k) i y -
    coordDeriv (fun z => chr2 G z l i k) j y +
    ∑ m : Fin 2, (chr2 G y m j k * chr2 G y l i m - chr2 G y m i k * chr2 G y l j m)

def riemLow2 (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (y : E2) (i j k p : Fin 2) : ℝ :=
  ∑ l : Fin 2, G y p l * riem2 G y l i j k

def omegaTheta (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (y : E2) : ℝ :=
  Real.sqrt (det2 G y) / G y 1 1 * chr2 G y 0 1 1

def omegaPhi (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (y : E2) : ℝ :=
  Real.sqrt (det2 G y) / G y 1 1 * chr2 G y 0 0 1

/-- Smooth symmetric positive-definite `2 × 2` metric on an open set `U ⊆ E2`. -/
structure IsSmoothMetric2D (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (U : Set E2) : Prop where
  isOpen : IsOpen U
  smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun y => G y i j) U
  symm : ∀ y ∈ U, ∀ i j : Fin 2, G y i j = G y j i
  pos : ∀ y ∈ U, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i : Fin 2, ∑ j : Fin 2, v i * v j * G y i j

lemma IsSmoothMetric2D.diag_pos {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) (i : Fin 2) : 0 < G y i i := by
  fin_cases i
  · have h := hG.pos y hy ![1, 0] (fun e => one_ne_zero (congrFun e 0))
    simpa [Fin.sum_univ_two] using h
  · have h := hG.pos y hy ![0, 1] (fun e => one_ne_zero (congrFun e 1))
    simpa [Fin.sum_univ_two] using h

lemma IsSmoothMetric2D.det_pos {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) : 0 < det2 G y := by
  have h11 : 0 < G y 1 1 := hG.diag_pos hy 1
  have hv : (![G y 1 1, -G y 0 1] : Fin 2 → ℝ) ≠ 0 := fun e => h11.ne' (congrFun e 0)
  have h := hG.pos y hy ![G y 1 1, -G y 0 1] hv
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, det2,
    hG.symm y hy 1 0] at h ⊢
  nlinarith

lemma mat2_inv_explicit (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) :
    M⁻¹ = (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  set d : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := d⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  have hmul : M * B = 1 := by
    have hinv_mul : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * d⁻¹ = 1 := mul_inv_cancel₀ hd
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [B, Matrix.mul_apply, Matrix.one_apply] <;>
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination hinv_mul
    · ring
    · ring
    · linear_combination hinv_mul
  have hdet : IsUnit M.det := by
    rw [Matrix.det_fin_two]; exact Ne.isUnit hd
  calc M⁻¹ = M⁻¹ * (M * B) := by rw [hmul, Matrix.mul_one]
    _ = (M⁻¹ * M) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]

lemma IsSmoothMetric2D.mul_inv {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) : G y * (G y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [Matrix.det_fin_two]; exact Ne.isUnit (hG.det_pos hy).ne')

lemma IsSmoothMetric2D.smooth_det {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) : ContDiffOn ℝ ∞ (det2 G) U :=
  ((hG.smooth 0 0).mul (hG.smooth 1 1)).sub ((hG.smooth 0 1).mul (hG.smooth 1 0))

lemma IsSmoothMetric2D.smooth_inv {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) (k l : Fin 2) : ContDiffOn ℝ ∞ (fun y => (G y)⁻¹ k l) U := by
  have hd : ∀ y ∈ U, det2 G y ≠ 0 := fun y hy => (hG.det_pos hy).ne'
  have hinv_d : ContDiffOn ℝ ∞ (fun y => (det2 G y)⁻¹) U := hG.smooth_det.inv hd
  have hnum : ContDiffOn ℝ ∞ (fun y => (!![G y 1 1, -G y 0 1; -G y 1 0, G y 0 0] :
      Matrix (Fin 2) (Fin 2) ℝ) k l) U := by
    fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact hG.smooth 1 1
    · exact (hG.smooth 0 1).neg
    · exact (hG.smooth 1 0).neg
    · exact hG.smooth 0 0
  refine (hinv_d.mul hnum).congr fun y hy => ?_
  rw [mat2_inv_explicit (G y) (hd y hy)]; rfl

lemma IsSmoothMetric2D.smooth_chr {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) (k i j : Fin 2) : ContDiffOn ℝ ∞ (fun y => chr2 G y k i j) U :=
  ContDiffOn.sum fun l _ =>
    (contDiffOn_const.mul (hG.smooth_inv k l)).mul
      (((contDiffOn_coordDeriv hG.isOpen (hG.smooth j l) i).add
        (contDiffOn_coordDeriv hG.isOpen (hG.smooth i l) j)).sub
        (contDiffOn_coordDeriv hG.isOpen (hG.smooth i j) l))

lemma IsSmoothMetric2D.diffAt_G {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) (i j : Fin 2) :
    DifferentiableAt ℝ (fun z => G z i j) y :=
  ((hG.smooth i j).contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)

lemma IsSmoothMetric2D.diffAt_chr {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) (k i j : Fin 2) :
    DifferentiableAt ℝ (fun z => chr2 G z k i j) y :=
  ((hG.smooth_chr k i j).contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)

lemma IsSmoothMetric2D.chr_symm {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) (k i j : Fin 2) :
    chr2 G y k i j = chr2 G y k j i := by
  have hsym : (fun z => G z i j) =ᶠ[nhds y] (fun z => G z j i) :=
    Filter.eventually_of_mem (hG.isOpen.mem_nhds hy) fun z hz => hG.symm z hz i j
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coordDeriv_congr hsym l]; ring

lemma IsSmoothMetric2D.contract_chr {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) (p i j : Fin 2) :
    ∑ k : Fin 2, G y p k * chr2 G y k i j =
      (1 / 2 : ℝ) * (coordDeriv (fun z => G z j p) i y +
        coordDeriv (fun z => G z i p) j y -
        coordDeriv (fun z => G z i j) p y) := by
  have hmul := hG.mul_inv hy
  have hδ : ∀ l : Fin 2, (∑ k : Fin 2, G y p k * (G y)⁻¹ k l) = if p = l then 1 else 0 :=
    fun l => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul p) l
  calc ∑ k : Fin 2, G y p k * chr2 G y k i j
      = ∑ l : Fin 2, (∑ k : Fin 2, G y p k * (G y)⁻¹ k l) *
          ((1 / 2 : ℝ) * (coordDeriv (fun z => G z j l) i y +
            coordDeriv (fun z => G z i l) j y -
            coordDeriv (fun z => G z i j) l y)) := by
          simp only [chr2, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by simp [hδ]

lemma IsSmoothMetric2D.coordDeriv_G_eq {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) (i a b : Fin 2) :
    coordDeriv (fun z => G z a b) i y =
      (∑ k : Fin 2, G y b k * chr2 G y k i a) + (∑ k : Fin 2, G y a k * chr2 G y k i b) := by
  rw [hG.contract_chr hy b i a, hG.contract_chr hy a i b]
  have hs : (fun z => G z b a) =ᶠ[nhds y] (fun z => G z a b) :=
    Filter.eventually_of_mem (hG.isOpen.mem_nhds hy) fun z hz => hG.symm z hz b a
  rw [coordDeriv_congr hs i]; ring

lemma IsSmoothMetric2D.trace_chr {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    coordDeriv (det2 G) i y = 2 * det2 G y * (chr2 G y 0 i 0 + chr2 G y 1 i 1) := by
  have hd : coordDeriv (det2 G) i y =
      G y 0 0 * coordDeriv (fun z => G z 1 1) i y +
        coordDeriv (fun z => G z 0 0) i y * G y 1 1 -
        (G y 0 1 * coordDeriv (fun z => G z 1 0) i y +
          coordDeriv (fun z => G z 0 1) i y * G y 1 0) := by
    have hs := coordDeriv_sub (y := y)
      ((hG.diffAt_G hy 0 0).mul (hG.diffAt_G hy 1 1))
      ((hG.diffAt_G hy 0 1).mul (hG.diffAt_G hy 1 0)) i
    have hm1 := coordDeriv_mul (hG.diffAt_G hy 0 0) (hG.diffAt_G hy 1 1) i
    have hm2 := coordDeriv_mul (hG.diffAt_G hy 0 1) (hG.diffAt_G hy 1 0) i
    exact hs.trans (congrArg₂ (· - ·) hm1 hm2)
  rw [hd, hG.coordDeriv_G_eq hy i 1 1, hG.coordDeriv_G_eq hy i 0 0,
    hG.coordDeriv_G_eq hy i 1 0, hG.coordDeriv_G_eq hy i 0 1]
  simp only [Fin.sum_univ_two, det2, hG.symm y hy 1 0]
  ring

/-- Skew-symmetry `R_{0111} = 0` of the lowered Riemann tensor. -/
lemma IsSmoothMetric2D.riemLow_0111 {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) :
    riemLow2 G y 0 1 1 1 = 0 := by
  let f1 : E2 → ℝ := fun z => ∑ k : Fin 2, G z 1 k * chr2 G z k 1 1
  let f0 : E2 → ℝ := fun z => ∑ k : Fin 2, G z 1 k * chr2 G z k 0 1
  have hf1 : f1 =ᶠ[nhds y] fun z => (1 / 2 : ℝ) * coordDeriv (fun w => G w 1 1) 1 z :=
    Filter.eventually_of_mem (hG.isOpen.mem_nhds hy) fun z hz => by
      have h := hG.contract_chr hz 1 1 1; dsimp [f1]; linarith
  have hf0 : f0 =ᶠ[nhds y] fun z => (1 / 2 : ℝ) * coordDeriv (fun w => G w 1 1) 0 z :=
    Filter.eventually_of_mem (hG.isOpen.mem_nhds hy) fun z hz => by
      have h := hG.contract_chr hz 1 0 1; dsimp [f0]; linarith
  have hdiff_zero : coordDeriv f1 0 y - coordDeriv f0 1 y = 0 := by
    have hd1 : DifferentiableAt ℝ (coordDeriv (fun w => G w 1 1) 1) y :=
      ((contDiffOn_coordDeriv hG.isOpen (hG.smooth 1 1) 1).contDiffAt
        (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hd0 : DifferentiableAt ℝ (coordDeriv (fun w => G w 1 1) 0) y :=
      ((contDiffOn_coordDeriv hG.isOpen (hG.smooth 1 1) 0).contDiffAt
        (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [coordDeriv_congr hf1 0, coordDeriv_congr hf0 1,
      coordDeriv_const_mul _ hd1 0, coordDeriv_const_mul _ hd0 1,
      coordDeriv_comm hG.isOpen (hG.smooth 1 1) hy, sub_self]
  have hexp1 : coordDeriv f1 0 y =
      ∑ k : Fin 2, (G y 1 k * coordDeriv (fun z => chr2 G z k 1 1) 0 y +
        coordDeriv (fun z => G z 1 k) 0 y * chr2 G y k 1 1) := by
    simp only [f1, Fin.sum_univ_two]
    exact (coordDeriv_add ((hG.diffAt_G hy 1 0).mul (hG.diffAt_chr hy 0 1 1))
      ((hG.diffAt_G hy 1 1).mul (hG.diffAt_chr hy 1 1 1)) 0).trans
      (congrArg₂ (· + ·) (coordDeriv_mul (hG.diffAt_G hy 1 0) (hG.diffAt_chr hy 0 1 1) 0)
        (coordDeriv_mul (hG.diffAt_G hy 1 1) (hG.diffAt_chr hy 1 1 1) 0))
  have hexp0 : coordDeriv f0 1 y =
      ∑ k : Fin 2, (G y 1 k * coordDeriv (fun z => chr2 G z k 0 1) 1 y +
        coordDeriv (fun z => G z 1 k) 1 y * chr2 G y k 0 1) := by
    simp only [f0, Fin.sum_univ_two]
    exact (coordDeriv_add ((hG.diffAt_G hy 1 0).mul (hG.diffAt_chr hy 0 0 1))
      ((hG.diffAt_G hy 1 1).mul (hG.diffAt_chr hy 1 0 1)) 1).trans
      (congrArg₂ (· + ·) (coordDeriv_mul (hG.diffAt_G hy 1 0) (hG.diffAt_chr hy 0 0 1) 1)
        (coordDeriv_mul (hG.diffAt_G hy 1 1) (hG.diffAt_chr hy 1 0 1) 1))
  rw [hexp1, hexp0] at hdiff_zero
  simp only [Fin.sum_univ_two, hG.coordDeriv_G_eq hy, hG.symm y hy 1 0] at hdiff_zero
  unfold riemLow2 riem2
  simp only [Fin.sum_univ_two, hG.symm y hy 1 0]
  linarith

/-- The Liouville-Gauss curvature identity `∂_0 ω_θ - ∂_1 ω_φ = R_{0110} / √(det G)`. -/
lemma IsSmoothMetric2D.liouville_gauss {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) {y : E2} (hy : y ∈ U) :
    coordDeriv (omegaTheta G) 0 y - coordDeriv (omegaPhi G) 1 y =
      riemLow2 G y 0 1 1 0 / Real.sqrt (det2 G y) := by
  have hdet : 0 < det2 G y := hG.det_pos hy
  have hsq : 0 < Real.sqrt (det2 G y) := Real.sqrt_pos.mpr hdet
  have h11 : 0 < G y 1 1 := hG.diag_pos hy 1
  let h : E2 → ℝ := fun z => Real.sqrt (det2 G z) / G z 1 1
  have hddet : DifferentiableAt ℝ (det2 G) y :=
    (hG.smooth_det.contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hdsq : DifferentiableAt ℝ (fun z => Real.sqrt (det2 G z)) y :=
    ((Real.hasDerivAt_sqrt hdet.ne').comp_hasFDerivAt y hddet.hasFDerivAt).differentiableAt
  have hdh : DifferentiableAt ℝ h y := diffAt_div hdsq (hG.diffAt_G hy 1 1) h11.ne'
  have hdh_i : ∀ i : Fin 2, coordDeriv h i y =
      h y * (chr2 G y 0 i 0 - chr2 G y 1 i 1 - 2 * (G y 0 1 / G y 1 1) * chr2 G y 0 i 1) := by
    intro i
    have hgi : coordDeriv (fun z => G z 1 1) i y =
        2 * (G y 0 1 * chr2 G y 0 i 1 + G y 1 1 * chr2 G y 1 i 1) := by
      rw [hG.coordDeriv_G_eq hy i 1 1]; simp only [Fin.sum_univ_two, hG.symm y hy 1 0]; ring
    dsimp only [h]
    rw [coordDeriv_div hdsq (hG.diffAt_G hy 1 1) h11.ne' i,
      coordDeriv_sqrt hddet hdet i, hG.trace_chr hy i, hgi]
    have hsq2 : Real.sqrt (det2 G y) ^ 2 = det2 G y := Real.sq_sqrt hdet.le
    have hne1 : G y 1 1 ≠ 0 := h11.ne'
    have hne2 : Real.sqrt (det2 G y) ≠ 0 := hsq.ne'
    field_simp [hne1, hne2]
    rw [hsq2]; ring
  have hdθ : coordDeriv (omegaTheta G) 0 y =
      h y * coordDeriv (fun z => chr2 G z 0 1 1) 0 y + coordDeriv h 0 y * chr2 G y 0 1 1 :=
    coordDeriv_mul hdh (hG.diffAt_chr hy 0 1 1) 0
  have hdφ : coordDeriv (omegaPhi G) 1 y =
      h y * coordDeriv (fun z => chr2 G z 0 0 1) 1 y + coordDeriv h 1 y * chr2 G y 0 0 1 :=
    coordDeriv_mul hdh (hG.diffAt_chr hy 0 0 1) 1
  have hchr10 : chr2 G y 0 1 0 = chr2 G y 0 0 1 := hG.chr_symm hy 0 1 0
  have hlhs : coordDeriv (omegaTheta G) 0 y - coordDeriv (omegaPhi G) 1 y =
      h y * riem2 G y 0 0 1 1 := by
    rw [hdθ, hdφ, hdh_i 0, hdh_i 1, hchr10]
    unfold riem2; simp only [Fin.sum_univ_two, hchr10]; ring
  have hr111 : G y 0 1 * riem2 G y 0 0 1 1 + G y 1 1 * riem2 G y 1 0 1 1 = 0 := by
    have := hG.riemLow_0111 hy
    simpa only [riemLow2, Fin.sum_univ_two, hG.symm y hy 1 0] using this
  have hr110 : riemLow2 G y 0 1 1 0 = det2 G y / G y 1 1 * riem2 G y 0 0 1 1 := by
    unfold riemLow2 det2
    simp only [Fin.sum_univ_two, hG.symm y hy 1 0]
    field_simp [h11.ne']
    linarith [mul_comm (G y 0 1) (G y 1 1 * riem2 G y 1 0 1 1),
      congrArg (fun t => G y 0 1 * t) hr111]
  rw [hlhs, hr110]; dsimp only [h]
  have hsq2 : Real.sqrt (det2 G y) * Real.sqrt (det2 G y) = det2 G y :=
    Real.mul_self_sqrt hdet.le
  field_simp [h11.ne', hsq.ne']
  rw [sq, hsq2, mul_comm]

lemma contDiffOn_sqrt_pos {f : E2 → ℝ} {U : Set E2}
    (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ y ∈ U, f y ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => Real.sqrt (f y)) U := fun y hy =>
  ((Real.contDiffAt_sqrt (hpos y hy)).of_le le_top).comp_contDiffWithinAt y (hf y hy)

lemma IsSmoothMetric2D.smooth_omegaTheta {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) : ContDiffOn ℝ ∞ (omegaTheta G) U :=
  (((contDiffOn_sqrt_pos hG.smooth_det fun _ hy => (hG.det_pos hy).ne').div
    (hG.smooth 1 1) fun _ hy => (hG.diag_pos hy 1).ne')).mul (hG.smooth_chr 0 1 1)

lemma IsSmoothMetric2D.smooth_omegaPhi {G : E2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E2}
    (hG : IsSmoothMetric2D G U) : ContDiffOn ℝ ∞ (omegaPhi G) U :=
  (((contDiffOn_sqrt_pos hG.smooth_det fun _ hy => (hG.det_pos hy).ne').div
    (hG.smooth 1 1) fun _ hy => (hG.diag_pos hy 1).ne')).mul (hG.smooth_chr 0 0 1)

/-- Jacobian matrix `J_{ai}(y) = ∂_i F^a(y)` of a smooth map `F : E2 → E2`. -/
def jac2 (F : E2 → E2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a i => coordDeriv (fun z => (F z).ofLp a) i y

/-- Pullback identity for Christoffel symbols under a local `C^∞` diffeomorphism `F : V → U`. -/
lemma pullback_chr2 {G H : E2 → Matrix (Fin 2) (Fin 2) ℝ} {V U : Set E2} {F : E2 → E2}
    (hG : IsSmoothMetric2D G V) (hH : IsSmoothMetric2D H U)
    (hF : ContDiffOn ℝ ∞ F V) (hFU : Set.MapsTo F V U)
    (hpull : ∀ z ∈ V, ∀ i j : Fin 2,
      G z i j = ∑ a : Fin 2, ∑ b : Fin 2, jac2 F z a i * jac2 F z b j * H (F z) a b)
    {y : E2} (hy : y ∈ V) (hJ : (jac2 F y).det ≠ 0) (a i j : Fin 2) :
    ∑ c : Fin 2, jac2 F y a c * chr2 G y c i j =
      coordDeriv (fun z => jac2 F z a j) i y +
        ∑ b : Fin 2, ∑ d : Fin 2, chr2 H (F y) a b d * jac2 F y b i * jac2 F y d j := by
  have hFy : F y ∈ U := hFU hy
  have hFdiff : DifferentiableAt ℝ F y :=
    (hF.contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hJdiff : ∀ b k : Fin 2, DifferentiableAt ℝ (fun z => jac2 F z b k) y := fun b k => by
    have hFa : ContDiffOn ℝ ∞ (fun z => (F z).ofLp b) V :=
      (contDiff_ofLp_apply b).comp_contDiffOn hF
    exact ((contDiffOn_coordDeriv hG.isOpen hFa k).contDiffAt
      (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hJcomm : ∀ b k l : Fin 2,
      coordDeriv (fun z => jac2 F z b l) k y = coordDeriv (fun z => jac2 F z b k) l y := by
    intro b k l
    have hFa : ContDiffOn ℝ ∞ (fun z => (F z).ofLp b) V :=
      (contDiff_ofLp_apply b).comp_contDiffOn hF
    fin_cases k <;> fin_cases l
    · rfl
    · exact coordDeriv_comm hG.isOpen hFa hy
    · exact (coordDeriv_comm hG.isOpen hFa hy).symm
    · rfl
  have hdG : ∀ r p q : Fin 2, coordDeriv (fun z => G z p q) r y =
      ∑ b : Fin 2, ∑ d : Fin 2,
        ((coordDeriv (fun z => jac2 F z b p) r y * jac2 F y d q +
            jac2 F y b p * coordDeriv (fun z => jac2 F z d q) r y) * H (F y) b d +
          jac2 F y b p * jac2 F y d q *
            (∑ s : Fin 2, jac2 F y s r *
              ((∑ m : Fin 2, H (F y) d m * chr2 H (F y) m s b) +
                (∑ m : Fin 2, H (F y) b m * chr2 H (F y) m s d)))) := by
    intro r p q
    have hev : (fun z => G z p q) =ᶠ[nhds y]
        fun z => ∑ b : Fin 2, ∑ d : Fin 2, jac2 F z b p * jac2 F z d q * H (F z) b d :=
      Filter.eventually_of_mem (hG.isOpen.mem_nhds hy) fun z hz => hpull z hz p q
    rw [coordDeriv_congr hev r]
    have hterm : ∀ b d : Fin 2,
        DifferentiableAt ℝ (fun z => jac2 F z b p * jac2 F z d q * H (F z) b d) y :=
      fun b d => ((hJdiff b p).mul (hJdiff d q)).mul ((hH.diffAt_G hFy b d).comp y hFdiff)
    have hterm_d : ∀ b d : Fin 2,
        coordDeriv (fun z => jac2 F z b p * jac2 F z d q * H (F z) b d) r y =
          (coordDeriv (fun z => jac2 F z b p) r y * jac2 F y d q +
              jac2 F y b p * coordDeriv (fun z => jac2 F z d q) r y) * H (F y) b d +
            jac2 F y b p * jac2 F y d q *
              (∑ s : Fin 2, jac2 F y s r *
                ((∑ m : Fin 2, H (F y) d m * chr2 H (F y) m s b) +
                  (∑ m : Fin 2, H (F y) b m * chr2 H (F y) m s d))) := by
      intro b d
      have hJJ : DifferentiableAt ℝ (fun z => jac2 F z b p * jac2 F z d q) y :=
        (hJdiff b p).mul (hJdiff d q)
      have hHF : DifferentiableAt ℝ (fun z => H (F z) b d) y :=
        (hH.diffAt_G hFy b d).comp y hFdiff
      rw [coordDeriv_mul hJJ hHF r, coordDeriv_mul (hJdiff b p) (hJdiff d q) r,
        coordDeriv_comp (hH.diffAt_G hFy b d) hFdiff r]
      simp_rw [hH.coordDeriv_G_eq hFy _ b d]
      dsimp only [jac2]; ring
    rw [coordDeriv_sum Finset.univ (fun b _ => DifferentiableAt.fun_sum fun d _ => hterm b d) r]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coordDeriv_sum Finset.univ (fun d _ => hterm b d) r]
    exact Finset.sum_congr rfl fun d _ => hterm_d b d
  let diffVec : Fin 2 → ℝ := fun e =>
    (∑ c : Fin 2, jac2 F y e c * chr2 G y c i j) -
      (coordDeriv (fun z => jac2 F z e j) i y +
        ∑ b : Fin 2, ∑ d : Fin 2, chr2 H (F y) e b d * jac2 F y b i * jac2 F y d j)
  have horth : ∀ k : Fin 2,
      ∑ q : Fin 2, ∑ e : Fin 2, jac2 F y q k * H (F y) q e * diffVec e = 0 := by
    intro k
    have hL : ∑ q : Fin 2, ∑ e : Fin 2,
        jac2 F y q k * H (F y) q e * (∑ c : Fin 2, jac2 F y e c * chr2 G y c i j) =
        ∑ c : Fin 2, G y k c * chr2 G y c i j := by
      simp only [hpull y hy k, Fin.sum_univ_two]; ring
    have hsub : ∑ q : Fin 2, ∑ e : Fin 2, jac2 F y q k * H (F y) q e * diffVec e =
        (∑ c : Fin 2, G y k c * chr2 G y c i j) -
          ∑ q : Fin 2, ∑ e : Fin 2, jac2 F y q k * H (F y) q e *
            (coordDeriv (fun z => jac2 F z e j) i y +
              ∑ b : Fin 2, ∑ d : Fin 2, chr2 H (F y) e b d * jac2 F y b i * jac2 F y d j) := by
      rw [← hL]; simp only [diffVec, Fin.sum_univ_two]; ring
    rw [hsub, hG.contract_chr hy k i j, hdG i j k, hdG j i k, hdG k i j]
    have hj0 := hJcomm 0 1 0; have hj1 := hJcomm 1 1 0
    have hc0 := hH.chr_symm hFy 0 1 0; have hc1 := hH.chr_symm hFy 1 1 0
    have hs10 := hH.symm (F y) hFy 1 0
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.sum_univ_two] <;>
      (try rw [hj0]) <;> (try rw [hj1]) <;> (try rw [hc0]) <;> (try rw [hc1]) <;>
      (try rw [hs10]) <;> ring
  let M : Matrix (Fin 2) (Fin 2) ℝ := (jac2 F y).transpose * H (F y)
  have hMdet : IsUnit M.det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    have hHd : (H (F y)).det = det2 H (F y) := Matrix.det_fin_two _
    rw [hHd]
    exact Ne.isUnit (mul_ne_zero hJ (hH.det_pos hFy).ne')
  have hMv : M.mulVec diffVec = 0 := by
    ext k; have hk := horth k
    simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Pi.zero_apply] at hk ⊢
    linear_combination hk
  have hv0 : diffVec = 0 := by
    have := congrArg M⁻¹.mulVec hMv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  exact sub_eq_zero.mp (congrFun hv0 a)

/-- Pullback identity for `R_{0110}` under a local `C^∞` diffeomorphism `F : V → U`. -/
lemma pullback_riemLow2_0110 {G H : E2 → Matrix (Fin 2) (Fin 2) ℝ} {V U : Set E2} {F : E2 → E2}
    (hG : IsSmoothMetric2D G V) (hH : IsSmoothMetric2D H U)
    (hF : ContDiffOn ℝ ∞ F V) (hFU : Set.MapsTo F V U)
    (hpull : ∀ z ∈ V, ∀ i j : Fin 2,
      G z i j = ∑ a : Fin 2, ∑ b : Fin 2, jac2 F z a i * jac2 F z b j * H (F z) a b)
    {y : E2} (hy : y ∈ V) (hJ : (jac2 F y).det ≠ 0) :
    riemLow2 G y 0 1 1 0 =
      ∑ b : Fin 2, ∑ d : Fin 2, ∑ p : Fin 2, ∑ q : Fin 2,
        jac2 F y b 0 * jac2 F y d 1 * jac2 F y p 1 * jac2 F y q 0 *
          riemLow2 H (F y) b d p q := by
  have hFy : F y ∈ U := hFU hy
  have hFdiff : DifferentiableAt ℝ F y :=
    (hF.contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hJcont : ∀ a i : Fin 2, ContDiffOn ℝ ∞ (fun z => jac2 F z a i) V := fun a i =>
    contDiffOn_coordDeriv hG.isOpen ((contDiff_ofLp_apply a).comp_contDiffOn hF) i
  have hJdiff : ∀ a i : Fin 2, DifferentiableAt ℝ (fun z => jac2 F z a i) y := fun a i =>
    ((hJcont a i).contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hJopen : ∀ᶠ z in nhds y, z ∈ V ∧ (jac2 F z).det ≠ 0 := by
    have hcdet : ContinuousAt (fun z => (jac2 F z).det) y := by
      simp only [Matrix.det_fin_two]
      exact (((hJdiff 0 0).continuousAt.mul (hJdiff 1 1).continuousAt).sub
        ((hJdiff 0 1).continuousAt.mul (hJdiff 1 0).continuousAt))
    exact Filter.inter_mem (hG.isOpen.mem_nhds hy) (hcdet.eventually_ne hJ)
  have hRvec : ∀ a : Fin 2,
      ∑ c : Fin 2, jac2 F y a c * riem2 G y c 0 1 1 =
        ∑ b : Fin 2, ∑ d : Fin 2, ∑ p : Fin 2,
          riem2 H (F y) a b d p * jac2 F y b 0 * jac2 F y d 1 * jac2 F y p 1 := by
    intro a
    let lhs1 : E2 → ℝ := fun z => ∑ c : Fin 2, jac2 F z a c * chr2 G z c 1 1
    let lhs0 : E2 → ℝ := fun z => ∑ c : Fin 2, jac2 F z a c * chr2 G z c 0 1
    let rhs1 : E2 → ℝ := fun z => coordDeriv (fun w => jac2 F w a 1) 1 z +
      ∑ b : Fin 2, ∑ d : Fin 2, chr2 H (F z) a b d * jac2 F z b 1 * jac2 F z d 1
    let rhs0 : E2 → ℝ := fun z => coordDeriv (fun w => jac2 F w a 1) 0 z +
      ∑ b : Fin 2, ∑ d : Fin 2, chr2 H (F z) a b d * jac2 F z b 0 * jac2 F z d 1
    have he1 : coordDeriv lhs1 0 y = coordDeriv rhs1 0 y :=
      coordDeriv_congr (hJopen.mono fun z ⟨hzV, hzJ⟩ =>
        pullback_chr2 hG hH hF hFU hpull hzV hzJ a 1 1) 0
    have he0 : coordDeriv lhs0 1 y = coordDeriv rhs0 1 y :=
      coordDeriv_congr (hJopen.mono fun z ⟨hzV, hzJ⟩ =>
        pullback_chr2 hG hH hF hFU hpull hzV hzJ a 0 1) 1
    have hsub := congrArg₂ (· - ·) he1 he0
    have hl : coordDeriv lhs1 0 y - coordDeriv lhs0 1 y =
        (∑ c : Fin 2, jac2 F y a c *
          (coordDeriv (fun z => chr2 G z c 1 1) 0 y - coordDeriv (fun z => chr2 G z c 0 1) 1 y)) +
        (∑ m : Fin 2, (coordDeriv (fun z => jac2 F z a m) 0 y * chr2 G y m 1 1 -
          coordDeriv (fun z => jac2 F z a m) 1 y * chr2 G y m 0 1)) := by
      have hl1 : coordDeriv lhs1 0 y = ∑ c : Fin 2,
          (jac2 F y a c * coordDeriv (fun z => chr2 G z c 1 1) 0 y +
            coordDeriv (fun z => jac2 F z a c) 0 y * chr2 G y c 1 1) := by
        have hprod1 : ∀ c : Fin 2,
            DifferentiableAt ℝ (fun z => jac2 F z a c * chr2 G z c 1 1) y :=
          fun c => (hJdiff a c).mul (hG.diffAt_chr hy c 1 1)
        exact (coordDeriv_sum Finset.univ (fun c _ => hprod1 c) 0).trans
          (Finset.sum_congr rfl fun c _ => coordDeriv_mul (hJdiff a c) (hG.diffAt_chr hy c 1 1) 0)

      have hl0 : coordDeriv lhs0 1 y = ∑ c : Fin 2,
          (jac2 F y a c * coordDeriv (fun z => chr2 G z c 0 1) 1 y +
            coordDeriv (fun z => jac2 F z a c) 1 y * chr2 G y c 0 1) := by
        have hprod0 : ∀ c : Fin 2,
            DifferentiableAt ℝ (fun z => jac2 F z a c * chr2 G z c 0 1) y :=
          fun c => (hJdiff a c).mul (hG.diffAt_chr hy c 0 1)
        exact (coordDeriv_sum Finset.univ (fun c _ => hprod0 c) 1).trans
          (Finset.sum_congr rfl fun c _ => coordDeriv_mul (hJdiff a c) (hG.diffAt_chr hy c 0 1) 1)

      rw [hl1, hl0]; simp only [Fin.sum_univ_two]; ring
    have hdj : ∀ k : Fin 2, DifferentiableAt ℝ (coordDeriv (fun w => jac2 F w a 1) k) y :=
      fun k => ((contDiffOn_coordDeriv hG.isOpen (hJcont a 1) k).contDiffAt
        (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hchrF : ∀ b d : Fin 2, DifferentiableAt ℝ (fun z => chr2 H (F z) a b d) y :=
      fun b d => (hH.diffAt_chr hFy a b d).comp y hFdiff
    have htm : ∀ (i₀ : Fin 2) (b d : Fin 2),
        DifferentiableAt ℝ (fun z => chr2 H (F z) a b d * jac2 F z b i₀ * jac2 F z d 1) y :=
      fun i₀ b d => ((hchrF b d).mul (hJdiff b i₀)).mul (hJdiff d 1)
    have htmd : ∀ (r i₀ b d : Fin 2),
        coordDeriv (fun z => chr2 H (F z) a b d * jac2 F z b i₀ * jac2 F z d 1) r y =
          (∑ s : Fin 2, jac2 F y s r * coordDeriv (fun w => chr2 H w a b d) s (F y)) *
            jac2 F y b i₀ * jac2 F y d 1 +
          chr2 H (F y) a b d *
            (coordDeriv (fun z => jac2 F z b i₀) r y * jac2 F y d 1 +
              jac2 F y b i₀ * coordDeriv (fun z => jac2 F z d 1) r y) := by
      intro r i₀ b d
      have hCJ : DifferentiableAt ℝ (fun z => chr2 H (F z) a b d * jac2 F z b i₀) y :=
        (hchrF b d).mul (hJdiff b i₀)
      rw [coordDeriv_mul hCJ (hJdiff d 1) r,
        coordDeriv_mul (hchrF b d) (hJdiff b i₀) r,
        coordDeriv_comp (hH.diffAt_chr hFy a b d) hFdiff r]
      dsimp only [jac2]; ring
    have hr : coordDeriv rhs1 0 y - coordDeriv rhs0 1 y =
        (∑ b : Fin 2, ∑ d : Fin 2,
          ((∑ s : Fin 2, jac2 F y s 0 * coordDeriv (fun w => chr2 H w a b d) s (F y)) *
              jac2 F y b 1 * jac2 F y d 1 -
            (∑ s : Fin 2, jac2 F y s 1 * coordDeriv (fun w => chr2 H w a b d) s (F y)) *
              jac2 F y b 0 * jac2 F y d 1 +
            chr2 H (F y) a b d *
              (coordDeriv (fun z => jac2 F z b 1) 0 y * jac2 F y d 1 +
                jac2 F y b 1 * coordDeriv (fun z => jac2 F z d 1) 0 y -
                coordDeriv (fun z => jac2 F z b 0) 1 y * jac2 F y d 1 -
                jac2 F y b 0 * coordDeriv (fun z => jac2 F z d 1) 1 y))) := by
      have hcomm := coordDeriv_comm hG.isOpen (hJcont a 1) hy
      have hr1 : coordDeriv rhs1 0 y = coordDeriv (coordDeriv (fun w => jac2 F w a 1) 1) 0 y +
          ∑ b : Fin 2, ∑ d : Fin 2,
            coordDeriv (fun z => chr2 H (F z) a b d * jac2 F z b 1 * jac2 F z d 1) 0 y := by
        dsimp only [rhs1]; rw [coordDeriv_add (hdj 1) (DifferentiableAt.fun_sum fun b _ =>
            DifferentiableAt.fun_sum fun d _ => htm 1 b d) 0,
          coordDeriv_sum Finset.univ (fun b _ => DifferentiableAt.fun_sum fun d _ => htm 1 b d) 0]
        congr 1; exact Finset.sum_congr rfl fun b _ =>
          coordDeriv_sum Finset.univ (fun d _ => htm 1 b d) 0
      have hr0 : coordDeriv rhs0 1 y = coordDeriv (coordDeriv (fun w => jac2 F w a 1) 0) 1 y +
          ∑ b : Fin 2, ∑ d : Fin 2,
            coordDeriv (fun z => chr2 H (F z) a b d * jac2 F z b 0 * jac2 F z d 1) 1 y := by
        dsimp only [rhs0]; rw [coordDeriv_add (hdj 0) (DifferentiableAt.fun_sum fun b _ =>
            DifferentiableAt.fun_sum fun d _ => htm 0 b d) 1,
          coordDeriv_sum Finset.univ (fun b _ => DifferentiableAt.fun_sum fun d _ => htm 0 b d) 1]
        congr 1; exact Finset.sum_congr rfl fun b _ =>
          coordDeriv_sum Finset.univ (fun d _ => htm 0 b d) 1
      rw [hr1, hr0, hcomm]; simp only [htmd, Fin.sum_univ_two]; ring
    have hdj_eq : ∀ m i₀ : Fin 2, coordDeriv (fun z => jac2 F z a m) i₀ y =
        (∑ c : Fin 2, jac2 F y a c * chr2 G y c i₀ m) -
          ∑ b : Fin 2, ∑ d : Fin 2, chr2 H (F y) a b d * jac2 F y b i₀ * jac2 F y d m :=
      fun m i₀ => eq_sub_of_add_eq (pullback_chr2 hG hH hF hFU hpull hy hJ a i₀ m).symm
    have hjb : ∀ b : Fin 2,
        coordDeriv (fun z => jac2 F z b 1) 0 y = coordDeriv (fun z => jac2 F z b 0) 1 y :=
      fun b => coordDeriv_comm hG.isOpen ((contDiff_ofLp_apply b).comp_contDiffOn hF) hy
    have hdj11 : ∀ d : Fin 2, coordDeriv (fun z => jac2 F z d 1) 1 y =
        (∑ c : Fin 2, jac2 F y d c * chr2 G y c 1 1) -
          ∑ r : Fin 2, ∑ s : Fin 2, chr2 H (F y) d r s * jac2 F y r 1 * jac2 F y s 1 :=
      fun d => eq_sub_of_add_eq (pullback_chr2 hG hH hF hFU hpull hy hJ d 1 1).symm
    have hdj01 : ∀ d : Fin 2, coordDeriv (fun z => jac2 F z d 1) 0 y =
        (∑ c : Fin 2, jac2 F y d c * chr2 G y c 0 1) -
          ∑ r : Fin 2, ∑ s : Fin 2, chr2 H (F y) d r s * jac2 F y r 0 * jac2 F y s 1 :=
      fun d => eq_sub_of_add_eq (pullback_chr2 hG hH hF hFU hpull hy hJ d 0 1).symm
    rw [hl, hr] at hsub
    simp only [Fin.sum_univ_two] at hsub
    have hdj10 : ∀ d : Fin 2, coordDeriv (fun z => jac2 F z d 0) 1 y =
        (∑ c : Fin 2, jac2 F y d c * chr2 G y c 0 1) -
          ∑ r : Fin 2, ∑ s : Fin 2, chr2 H (F y) d r s * jac2 F y r 0 * jac2 F y s 1 :=
      fun d => (hjb d).symm.trans (hdj01 d)
    rw [hjb 0, hjb 1,
      hdj_eq 0 0, hdj_eq 0 1, hdj_eq 1 0, hdj_eq 1 1,
      hdj11 0, hdj11 1, hdj10 0, hdj10 1] at hsub
    simp only [Fin.sum_univ_two, hH.chr_symm hFy a 1 0, hH.chr_symm hFy 0 1 0,
      hH.chr_symm hFy 1 1 0, hG.chr_symm hy 0 1 0, hG.chr_symm hy 1 1 0] at hsub
    unfold riem2
    simp only [Fin.sum_univ_two, hH.chr_symm hFy a 1 0, hH.chr_symm hFy 0 1 0,
      hH.chr_symm hFy 1 1 0, hG.chr_symm hy 0 1 0, hG.chr_symm hy 1 1 0]
    linear_combination hsub
  calc riemLow2 G y 0 1 1 0
      = ∑ q : Fin 2, ∑ a : Fin 2,
          jac2 F y q 0 * H (F y) q a * (∑ c : Fin 2, jac2 F y a c * riem2 G y c 0 1 1) := by
          unfold riemLow2; simp only [hpull y hy 0, Fin.sum_univ_two]; ring
    _ = _ := by
          simp_rw [hRvec]; unfold riemLow2; simp only [Fin.sum_univ_two]; ring

/-- Geodesic pullback along a horizontal coordinate curve `r ↦ F(mkE2 φ₀ (τ r))`: implies
`chr2 G (mkE2 φ₀ (τ s)) 0 1 1 = 0`. -/
lemma pullback_geodesic_chr011 {G H : E2 → Matrix (Fin 2) (Fin 2) ℝ} {V U : Set E2} {F : E2 → E2}
    (hG : IsSmoothMetric2D G V) (hH : IsSmoothMetric2D H U)
    (hF : ContDiffOn ℝ ∞ F V) (hFU : Set.MapsTo F V U)
    (hpull : ∀ z ∈ V, ∀ i j : Fin 2,
      G z i j = ∑ a : Fin 2, ∑ b : Fin 2, jac2 F z a i * jac2 F z b j * H (F z) a b)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {φ₀ s : ℝ}
    (hy : mkE2 φ₀ (τ s) ∈ V) (hJ : (jac2 F (mkE2 φ₀ (τ s))).det ≠ 0) (hdτ : deriv τ s ≠ 0)
    (hgeo : ∀ a : Fin 2,
      deriv (fun t => deriv (fun r => (F (mkE2 φ₀ (τ r))).ofLp a) t) s +
        ∑ b : Fin 2, ∑ d : Fin 2,
          chr2 H (F (mkE2 φ₀ (τ s))) a b d *
            deriv (fun r => (F (mkE2 φ₀ (τ r))).ofLp b) s *
            deriv (fun r => (F (mkE2 φ₀ (τ r))).ofLp d) s = 0) :
    chr2 G (mkE2 φ₀ (τ s)) 0 1 1 = 0 := by
  let γ : ℝ → E2 := fun r => mkE2 φ₀ (τ r)
  have hγ : ContDiff ℝ ∞ γ := contDiff_mkE2 contDiff_const hτ
  have hγ0 : ∀ t, deriv (fun r => (γ r).ofLp 0) t = 0 := fun t => deriv_const t φ₀
  have hγ1 : ∀ t, deriv (fun r => (γ r).ofLp 1) t = deriv τ t := fun _ => rfl
  have hevV : ∀ᶠ t in nhds s, γ t ∈ V := hγ.continuous.continuousAt.preimage_mem_nhds
    (hG.isOpen.mem_nhds hy)
  have hvel : ∀ a : Fin 2, ∀ᶠ t in nhds s,
      deriv (fun r => (F (γ r)).ofLp a) t = jac2 F (γ t) a 1 * deriv τ t := fun a =>
    hevV.mono fun t ht => by
      have hFa : DifferentiableAt ℝ (fun z => (F z).ofLp a) (γ t) :=
        (((contDiff_ofLp_apply a).comp_contDiffOn hF).contDiffAt
          (hG.isOpen.mem_nhds ht)).differentiableAt (by simp)
      rw [deriv_comp_e2 hFa (hγ.differentiable (by simp) t), Fin.sum_univ_two, hγ0, hγ1]
      dsimp [jac2]; ring
  have hacc : ∀ a : Fin 2,
      deriv (fun t => deriv (fun r => (F (γ r)).ofLp a) t) s =
        coordDeriv (fun z => jac2 F z a 1) 1 (γ s) * (deriv τ s) ^ 2 +
          jac2 F (γ s) a 1 * deriv (deriv τ) s := fun a => by
    have hJa : DifferentiableAt ℝ (fun z => jac2 F z a 1) (γ s) :=
      ((contDiffOn_coordDeriv hG.isOpen ((contDiff_ofLp_apply a).comp_contDiffOn hF) 1).contDiffAt
        (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hJa_γ : DifferentiableAt ℝ (fun t => jac2 F (γ t) a 1) s :=
      hJa.comp s (hγ.differentiable (by simp) s)
    have hdJa : deriv (fun t => jac2 F (γ t) a 1) s =
        coordDeriv (fun z => jac2 F z a 1) 1 (γ s) * deriv τ s := by
      rw [deriv_comp_e2 hJa (hγ.differentiable (by simp) s), Fin.sum_univ_two, hγ0, hγ1]; ring
    have hdτ_diff : DifferentiableAt ℝ (deriv τ) s :=
      (contDiff_succ_iff_deriv.mp
        (hτ.of_le (WithTop.coe_le_coe.mpr le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞))).2.2.differentiable
        one_ne_zero s
    have hveq : deriv (fun t => deriv (fun r => (F (γ r)).ofLp a) t) s =
        deriv (fun t => jac2 F (γ t) a 1 * deriv τ t) s := Filter.EventuallyEq.deriv_eq (hvel a)
    have hmul_d : deriv (fun t => jac2 F (γ t) a 1 * deriv τ t) s =
        deriv (fun t => jac2 F (γ t) a 1) s * deriv τ s +
          jac2 F (γ s) a 1 * deriv (deriv τ) s :=
      (hJa_γ.hasDerivAt.fun_mul hdτ_diff.hasDerivAt).deriv
    rw [hveq, hmul_d, hdJa]; ring
  let w : Fin 2 → ℝ := ![chr2 G (γ s) 0 1 1 * (deriv τ s) ^ 2,
    deriv (deriv τ) s + chr2 G (γ s) 1 1 1 * (deriv τ s) ^ 2]
  have hJw : (jac2 F (γ s)).mulVec w = 0 := by
    ext a
    have hga := hgeo a
    have hv0 : deriv (fun r => (F (γ r)).ofLp 0) s = jac2 F (γ s) 0 1 * deriv τ s :=
      (hvel 0).self_of_nhds
    have hv1 : deriv (fun r => (F (γ r)).ofLp 1) s = jac2 F (γ s) 1 1 * deriv τ s :=
      (hvel 1).self_of_nhds
    simp only [Fin.sum_univ_two] at hga
    change deriv (fun t => deriv (fun r => (F (γ r)).ofLp a) t) s + _ = 0 at hga
    rw [hacc a, hv0, hv1] at hga
    have hpb := pullback_chr2 hG hH hF hFU hpull hy hJ a 1 1
    dsimp only [γ] at hpb hga ⊢
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at hpb hga ⊢
    linear_combination hga + (deriv τ s) ^ 2 * hpb
  have hw0 : w = 0 := by
    have hunit : IsUnit (jac2 F (γ s)).det := Ne.isUnit hJ
    have := congrArg (jac2 F (γ s))⁻¹.mulVec hJw
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  have h0 : chr2 G (γ s) 0 1 1 * (deriv τ s) ^ 2 = 0 := congrFun hw0 0
  exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hdτ)

/-! ### Section 2: The smooth 2-manifold `ℝP² = S² / {±1}` and its three affine charts -/

def S2 : Type := {x : Fin 3 → ℝ // x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}

instance : TopologicalSpace S2 := inferInstanceAs (TopologicalSpace (Subtype _))
instance : T2Space S2 := inferInstanceAs (T2Space (Subtype _))
instance : SecondCountableTopology S2 := inferInstanceAs (SecondCountableTopology (Subtype _))

def negS2 (x : S2) : S2 := ⟨-x.1, by simp [x.2]⟩

lemma continuous_negS2 : Continuous negS2 :=
  Continuous.subtype_mk continuous_subtype_val.neg _

lemma negS2_invol (x : S2) : negS2 (negS2 x) = x := Subtype.ext (neg_neg x.1)

lemma s2_nonempty : Nonempty S2 := ⟨⟨![1, 0, 0], by simp⟩⟩

lemma isPreconnected_s2 : IsPreconnected (Set.univ : Set S2) := by
  let north : S2 := ⟨![0, 0, 1], by simp⟩
  let east : S2 := ⟨![1, 0, 0], by simp⟩
  have hjoin : ∀ x y : S2, x.1 ≠ -y.1 → Joined x y := fun x y hne => by
    have hnorm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        let v := fun i => (1 - t) * x.1 i + t * y.1 i
        0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      intro t ht0 ht1 v
      by_contra hle
      have hv0 : ∀ i : Fin 3, v i = 0 := fun i => by
        have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1); have h2 := sq_nonneg (v 2)
        fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
          nlinarith
      have ht_ne0 : t ≠ 0 := fun e => by
        have h1 := x.2
        have h00 := hv0 0; have h01 := hv0 1; have h02 := hv0 2
        simp only [v, e, sub_zero, one_mul, zero_mul, add_zero] at h00 h01 h02
        nlinarith
      have ht_ne1 : 1 - t ≠ 0 := fun e => by
        have h1 := y.2
        have h00 := hv0 0; have h01 := hv0 1; have h02 := hv0 2
        have ht1' : t = 1 := by linarith
        simp only [v, ht1', sub_self, zero_mul, one_mul, zero_add] at h00 h01 h02
        nlinarith
      have hrat : ∀ i : Fin 3, x.1 i = -(t / (1 - t)) * y.1 i := fun i => by
        have hi := hv0 i; dsimp only [v] at hi
        field_simp [ht_ne1]; linarith
      have hsq : (t / (1 - t)) ^ 2 = 1 := by
        have hx2 := x.2; rw [hrat 0, hrat 1, hrat 2] at hx2
        nlinarith [y.2]
      have hpos : 0 < t / (1 - t) :=
        div_pos (lt_of_le_of_ne ht0 (Ne.symm ht_ne0)) (lt_of_le_of_ne (by linarith) (Ne.symm ht_ne1))
      have heq1 : t / (1 - t) = 1 := by nlinarith
      exact hne (funext fun i => by rw [hrat i, heq1]; simp)
    let raw : unitInterval → Fin 3 → ℝ := fun t i =>
      (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i
    let nrm : unitInterval → ℝ := fun t =>
      Real.sqrt (raw t 0 ^ 2 + raw t 1 ^ 2 + raw t 2 ^ 2)
    have hnrm_pos : ∀ t : unitInterval, 0 < nrm t :=
      fun t => Real.sqrt_pos.mpr (hnorm t.1 t.2.1 t.2.2)
    have hraw_c : ∀ i, Continuous (fun t => raw t i) := fun i =>
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hnrm_c : Continuous nrm :=
      ((((hraw_c 0).pow 2).add ((hraw_c 1).pow 2)).add ((hraw_c 2).pow 2)).sqrt
    have hunit : ∀ t : unitInterval,
        (raw t 0 / nrm t) ^ 2 + (raw t 1 / nrm t) ^ 2 + (raw t 2 / nrm t) ^ 2 = 1 := fun t => by
      have hpos := hnorm t.1 t.2.1 t.2.2
      have hsq : nrm t ^ 2 = raw t 0 ^ 2 + raw t 1 ^ 2 + raw t 2 ^ 2 := Real.sq_sqrt hpos.le
      field_simp [(hnrm_pos t).ne']; linarith
    refine ⟨{
      toFun := fun t => ⟨fun i => raw t i / nrm t, hunit t⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun i => (hraw_c i).div hnrm_c fun t => (hnrm_pos t).ne') hunit
      source' := Subtype.ext <| funext fun i => by
        dsimp [raw, nrm]; simp [x.2]
      target' := Subtype.ext <| funext fun i => by
        dsimp [raw, nrm]; simp [y.2] }⟩
  have hconn_north : ∀ x : S2, Joined north x := fun x => by
    by_cases h : north.1 = -x.1
    · have h1 : north.1 ≠ -east.1 := fun e => by
        have h2e : (1 : ℝ) = 0 := by simpa [north, east] using congrFun e 2
        norm_num at h2e
      have h2 : east.1 ≠ -x.1 := fun e => by
        have h2e : (1 : ℝ) = 0 := by simpa [north, east] using congrFun (h.trans e.symm) 2
        norm_num at h2e
      exact (hjoin north east h1).trans (hjoin east x h2)
    · exact hjoin north x h
  have _ : PathConnectedSpace S2 :=
    ⟨⟨north⟩, fun x y => (hconn_north x).symm.trans (hconn_north y)⟩
  exact isPreconnected_univ

def rp2Setoid : Setoid S2 where
  r x y := x.1 = y.1 ∨ x.1 = -y.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun e => Or.inl e.symm)
        (fun e => Or.inr (by rw [e, neg_neg]))
      trans := fun h₁ h₂ => by
        rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂
        · exact Or.inl (e₁.trans e₂)
        · exact Or.inr (e₁.trans e₂)
        · exact Or.inr (e₁.trans (congrArg Neg.neg e₂))
        · exact Or.inl (by rw [e₁, e₂, neg_neg]) }

def RP2 : Type := Quotient rp2Setoid

instance : TopologicalSpace RP2 := inferInstanceAs (TopologicalSpace (Quotient rp2Setoid))

def projRP2 : S2 → RP2 := Quotient.mk rp2Setoid

lemma continuous_projRP2 : Continuous projRP2 := continuous_quotient_mk'

lemma projRP2_neg (x : S2) : projRP2 (negS2 x) = projRP2 x :=
  Quotient.sound (Or.inr rfl)

lemma projRP2_eq_iff {x y : S2} : projRP2 x = projRP2 y ↔ x.1 = y.1 ∨ x.1 = -y.1 :=
  Quotient.eq (r := rp2Setoid)

lemma isOpenMap_projRP2 : IsOpenMap projRP2 := by
  intro U hU
  change IsOpen (projRP2 ⁻¹' (projRP2 '' U))
  have hpre : projRP2 ⁻¹' (projRP2 '' U) = U ∪ negS2 ⁻¹' U := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, projRP2_eq_iff]
    constructor
    · rintro ⟨y, hy, h | h⟩
      · exact Or.inl (by rwa [show x = y from Subtype.ext h.symm])
      · exact Or.inr (by
          have hxy : negS2 x = y := Subtype.ext (show -x.1 = y.1 from h.symm)
          rwa [hxy])
    · rintro (hx | hx)
      · exact ⟨x, hx, Or.inl rfl⟩
      · exact ⟨negS2 x, hx, Or.inr rfl⟩
  rw [hpre]; exact hU.union (hU.preimage continuous_negS2)

instance : Nonempty RP2 := ⟨projRP2 ⟨![1, 0, 0], by simp⟩⟩

instance : ConnectedSpace RP2 :=
  { toPreconnectedSpace := ⟨by
      have hsurj : projRP2 '' Set.univ = Set.univ :=
        Set.image_univ_of_surjective Quotient.mk_surjective
      rw [← hsurj]; exact isPreconnected_s2.image projRP2 continuous_projRP2.continuousOn⟩
    toNonempty := inferInstance }

instance : SecondCountableTopology RP2 := by
  let B : Set (Set RP2) := (fun U => projRP2 '' U) '' TopologicalSpace.countableBasis S2
  have hBc : B.Countable := (TopologicalSpace.countable_countableBasis S2).image _
  have hbasis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨U, hU, rfl⟩
          exact isOpenMap_projRP2 U (TopologicalSpace.isOpen_of_mem_countableBasis hU))
      (fun p W hp hW => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep p
        obtain ⟨U, hUB, hxU, hUW⟩ :=
          (TopologicalSpace.isBasis_countableBasis S2).exists_subset_of_mem_open hp
            (hW.preimage continuous_projRP2)
        refine ⟨projRP2 '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, ?_⟩
        rintro _ ⟨y, hyU, rfl⟩; exact hUW hyU)
  exact hbasis.secondCountableTopology hBc

instance : T2Space RP2 := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  have hne1 : x ≠ y := fun e => hpq (congrArg projRP2 e)
  have hne2 : x ≠ negS2 y := fun e => hpq (by rw [e]; exact projRP2_neg y)
  obtain ⟨U₁, V₁, hU₁, hV₁, hxU₁, hyV₁, hd₁⟩ := t2_separation hne1
  obtain ⟨U₂, V₂, hU₂, hV₂, hxU₂, hnyV₂, hd₂⟩ := t2_separation hne2
  let U : Set S2 := U₁ ∩ U₂
  let V : Set S2 := V₁ ∩ negS2 ⁻¹' V₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hV : IsOpen V := hV₁.inter (hV₂.preimage continuous_negS2)
  refine ⟨projRP2 '' U, projRP2 '' V, isOpenMap_projRP2 U hU, isOpenMap_projRP2 V hV,
    ⟨x, ⟨hxU₁, hxU₂⟩, rfl⟩, ⟨y, ⟨hyV₁, hnyV₂⟩, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩ ⟨b, ⟨hb1, hb2⟩, hab⟩
  rcases projRP2_eq_iff.mp hab with h | h
  · have : a = b := Subtype.ext h.symm
    subst this; exact Set.disjoint_left.mp hd₁ ha1 hb1
  · have : b = negS2 a := Subtype.ext (by change b.1 = -a.1; exact h)
    have : a = negS2 b := by rw [this, negS2_invol]
    rw [this] at ha2; exact Set.disjoint_left.mp hd₂ ha2 hb2

/-- The three cyclic coordinate orderings for affine charts on `ℝP²`:
`m = 0 : (0, 1, 2)`, `m = 1 : (1, 0, 2)`, `m = 2 : (2, 0, 1)`. -/
def idxA : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 0
def idxB : Fin 3 → Fin 3 | 0 => 2 | 1 => 2 | 2 => 1

def affInvVec (m : Fin 3) (u : E2) : Fin 3 → ℝ :=
  let s := Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
  match m with
  | 0 => ![1 / s, u.ofLp 0 / s, u.ofLp 1 / s]
  | 1 => ![u.ofLp 0 / s, 1 / s, u.ofLp 1 / s]
  | 2 => ![u.ofLp 0 / s, u.ofLp 1 / s, 1 / s]

lemma gnomSq_pos (u : E2) : 0 < 1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by positivity

def affInvS2 (m : Fin 3) (u : E2) : S2 :=
  ⟨affInvVec m u, by
    have hp := gnomSq_pos u
    have hs : Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hsq : Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ^ 2 =
        1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := Real.sq_sqrt hp.le
    fin_cases m <;> dsimp [affInvVec] <;> field_simp [hs] <;> linarith⟩

lemma continuous_affInvS2 (m : Fin 3) : Continuous (affInvS2 m) := by
  have hc0 : Continuous (fun u : E2 => u.ofLp 0) := (contDiff_ofLp_apply 0).continuous
  have hc1 : Continuous (fun u : E2 => u.ofLp 1) := (contDiff_ofLp_apply 1).continuous
  have hs : Continuous (fun u : E2 => Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)) :=
    ((continuous_const.add (hc0.pow 2)).add (hc1.pow 2)).sqrt
  have hne : ∀ u : E2, Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≠ 0 :=
    fun u => (Real.sqrt_pos.mpr (gnomSq_pos u)).ne'
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases m <;> fin_cases i <;> dsimp [affInvVec]
  · exact continuous_const.div hs hne
  · exact hc0.div hs hne
  · exact hc1.div hs hne
  · exact hc0.div hs hne
  · exact continuous_const.div hs hne
  · exact hc1.div hs hne
  · exact hc0.div hs hne
  · exact hc1.div hs hne
  · exact continuous_const.div hs hne

def affFunS2 (m : Fin 3) (x : S2) : E2 :=
  mkE2 (x.1 (idxA m) / x.1 m) (x.1 (idxB m) / x.1 m)

lemma affFunS2_wd (m : Fin 3) (x y : S2) (h : rp2Setoid.r x y) :
    affFunS2 m x = affFunS2 m y := by
  rcases h with e | e
  · simp [affFunS2, e]
  · simp only [affFunS2, e, Pi.neg_apply, neg_div_neg_eq]

def affSource (m : Fin 3) : Set RP2 :=
  Quotient.lift (fun x : S2 => x.1 m ≠ 0) (fun x y h => propext <| by
    rcases h with e | e
    · rw [e]
    · simp [e])

lemma isOpen_affSource (m : Fin 3) : IsOpen (affSource m) := by
  change IsOpen {x : S2 | x.1 m ≠ 0}
  exact isOpen_ne.preimage ((continuous_apply m).comp continuous_subtype_val)

def affChart (m : Fin 3) : OpenPartialHomeomorph RP2 E2 where
  toFun := Quotient.lift (affFunS2 m) (affFunS2_wd m)
  invFun u := projRP2 (affInvS2 m u)
  source := affSource m
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' u _ := by
    have hs : 0 < Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := Real.sqrt_pos.mpr (gnomSq_pos u)
    change (affInvVec m u) m ≠ 0
    fin_cases m <;> exact one_div_ne_zero hs.ne'
  left_inv' p hp := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    have hxm : x.1 m ≠ 0 := hp
    apply projRP2_eq_iff.mpr
    set u := affFunS2 m x
    set s := Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (gnomSq_pos u)
    have hsq : s ^ 2 * x.1 m ^ 2 = 1 := by
      have hs2 : s ^ 2 = 1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := Real.sq_sqrt (gnomSq_pos u).le
      rw [hs2]; dsimp [u, affFunS2, idxA, idxB]
      have hx2 := x.2
      fin_cases m <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        mkE2_apply_zero, mkE2_apply_one] at hxm ⊢ <;> field_simp [hxm] <;> linarith
    have habs : s * |x.1 m| = 1 := by
      have hnn : 0 ≤ s * |x.1 m| := mul_nonneg hs_pos.le (abs_nonneg _)
      nlinarith [sq_abs (x.1 m)]
    have hdiv : ∀ c : ℝ, (c / x.1 m) / s = c / (s * x.1 m) := fun c => by rw [div_div, mul_comm]
    rcases le_or_gt 0 (x.1 m) with hge | hlt
    · left
      have hprod : s * x.1 m = 1 := by rwa [abs_of_nonneg hge] at habs
      have hinv : 1 / s = x.1 m := by field_simp [hs_pos.ne']; linarith
      have hd1 : ∀ c : ℝ, (c / x.1 m) / s = c := fun c => by rw [hdiv, hprod, div_one]
      have hu0 : u.ofLp 0 / s = x.1 (idxA m) := hd1 _
      have hu1 : u.ofLp 1 / s = x.1 (idxB m) := hd1 _
      ext i; fin_cases m <;> fin_cases i <;>
        dsimp [affInvS2, affInvVec, idxA, idxB] at hu0 hu1 hinv ⊢ <;>
        first | exact hinv | exact hu0 | exact hu1
    · right
      have hprod : s * x.1 m = -1 := by rw [abs_of_neg hlt] at habs; linarith
      have hinv : 1 / s = -x.1 m := by field_simp [hs_pos.ne']; linarith
      have hd1 : ∀ c : ℝ, (c / x.1 m) / s = -c := fun c => by rw [hdiv, hprod, div_neg, div_one]
      have hu0 : u.ofLp 0 / s = -x.1 (idxA m) := hd1 _
      have hu1 : u.ofLp 1 / s = -x.1 (idxB m) := hd1 _
      ext i; fin_cases m <;> fin_cases i <;>
        dsimp [affInvS2, affInvVec, idxA, idxB] at hu0 hu1 hinv ⊢ <;>
        first | exact hinv | exact hu0 | exact hu1
  right_inv' u _ := by
    have hs : Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (gnomSq_pos u)).ne'
    change affFunS2 m (affInvS2 m u) = u
    ext i; fin_cases m <;> fin_cases i <;>
      dsimp [affFunS2, affInvS2, affInvVec, idxA, idxB, mkE2] <;>
      field_simp [hs]
  open_source := isOpen_affSource m
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    have hxm : x.1 m ≠ 0 := hp
    have hopen : IsOpen {y : S2 | y.1 m ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply m).comp continuous_subtype_val)
    have hcontS : ContinuousAt (affFunS2 m) x := by
      have hcm : ContinuousAt (fun y : S2 => y.1 m) x :=
        ((continuous_apply m).comp continuous_subtype_val).continuousAt
      have hca : ContinuousAt (fun y : S2 => y.1 (idxA m)) x :=
        ((continuous_apply (idxA m)).comp continuous_subtype_val).continuousAt
      have hcb : ContinuousAt (fun y : S2 => y.1 (idxB m)) x :=
        ((continuous_apply (idxB m)).comp continuous_subtype_val).continuousAt
      have hf : ContinuousAt (fun y : S2 =>
          (y.1 (idxA m) / y.1 m) • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
            (y.1 (idxB m) / y.1 m) • (EuclideanSpace.single 1 (1 : ℝ) : E2)) x :=
        ((hca.div hcm hxm).smul continuousAt_const).add ((hcb.div hcm hxm).smul continuousAt_const)
      refine hf.congr (Filter.Eventually.of_forall fun y => ?_)
      ext i; fin_cases i <;> simp [affFunS2, mkE2]
    intro W hW
    obtain ⟨O, hsub, hO, hxO⟩ := mem_nhds_iff.mp (hcontS hW)
    have hnhds : projRP2 '' (O ∩ {y | y.1 m ≠ 0}) ∈ nhds (⟦x⟧ : RP2) :=
      (isOpenMap_projRP2 (O ∩ {y | y.1 m ≠ 0}) (hO.inter hopen)).mem_nhds ⟨x, ⟨hxO, hxm⟩, rfl⟩
    exact Filter.mem_map.mpr (Filter.mem_of_superset hnhds (by
      rintro _ ⟨y, ⟨hyO, _⟩, rfl⟩; exact hsub hyO))

  continuousOn_invFun := (continuous_projRP2.comp (continuous_affInvS2 m)).continuousOn

lemma affSource_cover (p : RP2) : p ∈ affSource 0 ∨ p ∈ affSource 1 ∨ p ∈ affSource 2 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  by_contra h
  have h0 : x.1 0 = 0 := not_not.mp fun hc => h (Or.inl hc)
  have h1 : x.1 1 = 0 := not_not.mp fun hc => h (Or.inr (Or.inl hc))
  have h2 : x.1 2 = 0 := not_not.mp fun hc => h (Or.inr (Or.inr hc))
  have hx := x.2; rw [h0, h1, h2] at hx; norm_num at hx

instance : ChartedSpace E2 RP2 where
  atlas := Set.range affChart
  chartAt p := by
    classical
    exact if p ∈ affSource 0 then affChart 0
      else if p ∈ affSource 1 then affChart 1
      else affChart 2
  mem_chart_source p := by
    classical
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · exact ((affSource_cover p).resolve_left h0).resolve_left h1
  chart_mem_atlas p := by
    classical
    split_ifs <;> exact ⟨_, rfl⟩

/-- Explicit transition maps `transMap m₁ m₂ = (affChart m₂) ∘ (affChart m₁).symm`. -/
def transMap (m₁ m₂ : Fin 3) (u : E2) : E2 :=
  match m₁, m₂ with
  | 0, 0 => u
  | 1, 1 => u
  | 2, 2 => u
  | 0, 1 => mkE2 (1 / u.ofLp 0) (u.ofLp 1 / u.ofLp 0)
  | 1, 0 => mkE2 (1 / u.ofLp 0) (u.ofLp 1 / u.ofLp 0)
  | 0, 2 => mkE2 (1 / u.ofLp 1) (u.ofLp 0 / u.ofLp 1)
  | 2, 0 => mkE2 (u.ofLp 1 / u.ofLp 0) (1 / u.ofLp 0)
  | 1, 2 => mkE2 (u.ofLp 0 / u.ofLp 1) (1 / u.ofLp 1)
  | 2, 1 => mkE2 (u.ofLp 0 / u.ofLp 1) (1 / u.ofLp 1)

def transDom (m₁ m₂ : Fin 3) : Set E2 :=
  match m₁, m₂ with
  | 0, 0 => Set.univ
  | 1, 1 => Set.univ
  | 2, 2 => Set.univ
  | 0, 1 => {u | u.ofLp 0 ≠ 0}
  | 1, 0 => {u | u.ofLp 0 ≠ 0}
  | 0, 2 => {u | u.ofLp 1 ≠ 0}
  | 2, 0 => {u | u.ofLp 0 ≠ 0}
  | 1, 2 => {u | u.ofLp 1 ≠ 0}
  | 2, 1 => {u | u.ofLp 1 ≠ 0}

lemma isOpen_transDom (m₁ m₂ : Fin 3) : IsOpen (transDom m₁ m₂) := by
  fin_cases m₁ <;> fin_cases m₂ <;> dsimp [transDom] <;>
    first
    | exact isOpen_univ
    | exact isOpen_ne.preimage (contDiff_ofLp_apply 0).continuous
    | exact isOpen_ne.preimage (contDiff_ofLp_apply 1).continuous

lemma symm_trans_source_eq (m₁ m₂ : Fin 3) :
    ((affChart m₁).symm ≫ₕ affChart m₂).source = transDom m₁ m₂ := by
  ext u
  have hs : Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (gnomSq_pos u)).ne'
  change True ∧ (affInvVec m₁ u) m₂ ≠ 0 ↔ u ∈ transDom m₁ m₂
  rw [true_and]
  fin_cases m₁ <;> fin_cases m₂ <;>
    simp [affInvVec, transDom, hs]

lemma transMap_eq (m₁ m₂ : Fin 3) (u : E2) :
    affChart m₂ ((affChart m₁).symm u) = transMap m₁ m₂ u := by
  have hs : Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (gnomSq_pos u)).ne'
  change affFunS2 m₂ (affInvS2 m₁ u) = transMap m₁ m₂ u
  have hdd : ∀ a b : ℝ, (a / Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)) /
      (b / Real.sqrt (1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)) = a / b :=
    fun a b => div_div_div_cancel_right₀ hs a b
  ext i; fin_cases m₁ <;> fin_cases m₂ <;> fin_cases i <;>
    dsimp [affFunS2, affInvS2, affInvVec, idxA, idxB, transMap, mkE2] <;>
    rw [hdd] <;> (try rw [div_one])

lemma contDiffOn_transMap (m₁ m₂ : Fin 3) :
    ContDiffOn ℝ ∞ (transMap m₁ m₂) (transDom m₁ m₂) := by
  have hc0 : ContDiffOn ℝ ∞ (fun u : E2 => u.ofLp 0) (transDom m₁ m₂) :=
    (contDiff_ofLp_apply 0).contDiffOn
  have hc1 : ContDiffOn ℝ ∞ (fun u : E2 => u.ofLp 1) (transDom m₁ m₂) :=
    (contDiff_ofLp_apply 1).contDiffOn
  fin_cases m₁ <;> fin_cases m₂ <;> dsimp only [transMap]
  · exact contDiffOn_id
  · exact contDiffOn_mkE2 (contDiffOn_const.div hc0 fun _ h => h) (hc1.div hc0 fun _ h => h)
  · exact contDiffOn_mkE2 (contDiffOn_const.div hc1 fun _ h => h) (hc0.div hc1 fun _ h => h)
  · exact contDiffOn_mkE2 (contDiffOn_const.div hc0 fun _ h => h) (hc1.div hc0 fun _ h => h)
  · exact contDiffOn_id
  · exact contDiffOn_mkE2 (hc0.div hc1 fun _ h => h) (contDiffOn_const.div hc1 fun _ h => h)
  · exact contDiffOn_mkE2 (hc1.div hc0 fun _ h => h) (contDiffOn_const.div hc0 fun _ h => h)
  · exact contDiffOn_mkE2 (hc0.div hc1 fun _ h => h) (contDiffOn_const.div hc1 fun _ h => h)
  · exact contDiffOn_id

instance : IsManifold (𝓡 2) ∞ RP2 := by
  refine isManifold_of_contDiffOn (𝓡 2) ∞ RP2 ?_
  rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩ u hu
  rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id]
  have hmem : u ∈ transDom m₁ m₂ := by
    rw [← symm_trans_source_eq m₁ m₂]
    exact hu.1
  have hcd : ContDiffOn ℝ ∞ (affChart m₂ ∘ (affChart m₁).symm) (transDom m₁ m₂) :=
    (contDiffOn_transMap m₁ m₂).congr fun z _ => transMap_eq m₁ m₂ z
  exact (hcd u hmem).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds ((isOpen_transDom m₁ m₂).mem_nhds hmem))

lemma chartAt_eq_some_affChart (p : RP2) :
    ∃ m : Fin 3, chartAt E2 p = affChart m ∧ p ∈ affSource m := by
  obtain ⟨m, hm⟩ := chart_mem_atlas E2 p
  refine ⟨m, hm.symm, ?_⟩
  have hsrc := mem_chart_source E2 p; rw [← hm] at hsrc; exact hsrc

lemma mfderiv_affChart_symm_apply (m₁ m₂ : Fin 3) (u v : E2)
    (hch : chartAt E2 ((affChart m₁).symm u) = affChart m₂) :
    (mfderiv (𝓡 2) (𝓡 2) (affChart m₁).symm u v : E2) = fderiv ℝ (transMap m₁ m₂) u v := by
  have hmemA : affChart m₁ ∈ atlas E2 RP2 := ⟨m₁, rfl⟩
  have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) (affChart m₁).symm u :=
    mdifferentiableAt_atlas_symm (I := 𝓡 2) hmemA (Set.mem_univ u)
  have hclm : (mfderiv (𝓡 2) (𝓡 2) (affChart m₁).symm u : E2 →L[ℝ] E2) =
      fderiv ℝ (transMap m₁ m₂) u := by
    rw [mfderiv]; simp only [hmd, ↓reduceIte]
    have hrange : Set.range (𝓡 2) = Set.univ := by simp
    rw [hrange, fderivWithin_univ]
    have hfn : writtenInExtChartAt (𝓡 2) (𝓡 2) u (affChart m₁).symm = transMap m₁ m₂ := by
      funext z
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, hch,
        chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply]
      exact transMap_eq m₁ m₂ z
    rw [hfn]; rfl
  exact congrArg (fun L : E2 →L[ℝ] E2 => L v) hclm

lemma fderiv_transMap_single (m₁ m₂ : Fin 3) {u : E2} (hu : u ∈ transDom m₁ m₂) (i : Fin 2) :
    fderiv ℝ (transMap m₁ m₂) u (EuclideanSpace.single i 1) =
      mkE2 (jac2 (transMap m₁ m₂) u 0 i) (jac2 (transMap m₁ m₂) u 1 i) := by
  have hd : DifferentiableAt ℝ (transMap m₁ m₂) u :=
    ((contDiffOn_transMap m₁ m₂).contDiffAt
      ((isOpen_transDom m₁ m₂).mem_nhds hu)).differentiableAt (by simp)
  ext a
  have hp := ((EuclideanSpace.proj a : E2 →L[ℝ] ℝ).hasFDerivAt.comp u hd.hasFDerivAt).fderiv
  have hca : (fderiv ℝ (transMap m₁ m₂) u (EuclideanSpace.single i 1)).ofLp a =
      jac2 (transMap m₁ m₂) u a i := by
    dsimp [jac2, coordDeriv]
    change _ = fderiv ℝ ((EuclideanSpace.proj a : E2 →L[ℝ] ℝ) ∘ transMap m₁ m₂) u _
    rw [hp]; rfl
  rw [hca]; fin_cases a <;> rfl

lemma jac2_transMap_explicit (m₁ m₂ : Fin 3) {u : E2} (hu : u ∈ transDom m₁ m₂) :
    jac2 (transMap m₁ m₂) u =
      match m₁, m₂ with
      | 0, 0 => !![1, 0; 0, 1]
      | 1, 1 => !![1, 0; 0, 1]
      | 2, 2 => !![1, 0; 0, 1]
      | 0, 1 => !![-1 / u.ofLp 0 ^ 2, 0; -u.ofLp 1 / u.ofLp 0 ^ 2, 1 / u.ofLp 0]
      | 1, 0 => !![-1 / u.ofLp 0 ^ 2, 0; -u.ofLp 1 / u.ofLp 0 ^ 2, 1 / u.ofLp 0]
      | 0, 2 => !![0, -1 / u.ofLp 1 ^ 2; 1 / u.ofLp 1, -u.ofLp 0 / u.ofLp 1 ^ 2]
      | 2, 0 => !![-u.ofLp 1 / u.ofLp 0 ^ 2, 1 / u.ofLp 0; -1 / u.ofLp 0 ^ 2, 0]
      | 1, 2 => !![1 / u.ofLp 1, -u.ofLp 0 / u.ofLp 1 ^ 2; 0, -1 / u.ofLp 1 ^ 2]
      | 2, 1 => !![1 / u.ofLp 1, -u.ofLp 0 / u.ofLp 1 ^ 2; 0, -1 / u.ofLp 1 ^ 2] := by
  have hd0 : DifferentiableAt ℝ (fun z : E2 => z.ofLp 0) u :=
    (contDiff_ofLp_apply 0).differentiable (by simp) u
  have hd1 : DifferentiableAt ℝ (fun z : E2 => z.ofLp 1) u :=
    (contDiff_ofLp_apply 1).differentiable (by simp) u
  have hc00 : coordDeriv (fun z : E2 => z.ofLp 0) 0 u = 1 := by
    rw [show coordDeriv (fun z : E2 => z.ofLp 0) 0 = _ from rfl]
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1))
      ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc01 : coordDeriv (fun z : E2 => z.ofLp 0) 1 u = 0 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1))
      ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc10 : coordDeriv (fun z : E2 => z.ofLp 1) 0 u = 0 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1))
      ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc11 : coordDeriv (fun z : E2 => z.ofLp 1) 1 u = 1 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1))
      ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hconst : ∀ i : Fin 2, coordDeriv (fun _ : E2 => (1 : ℝ)) i u = 0 :=
    fun i => by simp [coordDeriv]
  ext a i
  fin_cases m₁ <;> fin_cases m₂ <;> dsimp [transDom] at hu <;>
    fin_cases a <;> fin_cases i <;>
    dsimp [jac2, transMap, mkE2] <;>
    (try exact hc00) <;> (try exact hc01) <;> (try exact hc10) <;> (try exact hc11) <;>
    (change _ ≠ 0 at hu
     rw [coordDeriv_div (by first | exact differentiableAt_const 1 | exact hd0 | exact hd1)
        (by first | exact hd0 | exact hd1) hu]
     simp only [hc00, hc01, hc10, hc11, hconst]
     field_simp [hu]; ring)

lemma det_jac2_transMap_ne_zero (m₁ m₂ : Fin 3) {u : E2} (hu : u ∈ transDom m₁ m₂) :
    (jac2 (transMap m₁ m₂) u).det ≠ 0 := by
  rw [jac2_transMap_explicit m₁ m₂ hu, Matrix.det_fin_two]
  have hcase1 : ∀ t s : ℝ, t ≠ 0 → (-1 / t ^ 2) * (1 / t) - 0 * (-s / t ^ 2) ≠ 0 :=
    fun t _ ht => by rw [zero_mul, sub_zero]; exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 ht)) (one_div_ne_zero ht)
  have hcase2 : ∀ t s : ℝ, t ≠ 0 → 0 * (-s / t ^ 2) - (-1 / t ^ 2) * (1 / t) ≠ 0 :=
    fun t _ ht => by rw [zero_mul, zero_sub, neg_ne_zero]; exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 ht)) (one_div_ne_zero ht)
  have hcase3 : ∀ t s : ℝ, t ≠ 0 → (-s / t ^ 2) * 0 - (1 / t) * (-1 / t ^ 2) ≠ 0 :=
    fun t _ ht => by rw [mul_zero, zero_sub, neg_ne_zero]; exact mul_ne_zero (one_div_ne_zero ht) (div_ne_zero (by norm_num) (pow_ne_zero 2 ht))
  have hcase4 : ∀ t s : ℝ, t ≠ 0 → (1 / t) * (-1 / t ^ 2) - (-s / t ^ 2) * 0 ≠ 0 :=
    fun t _ ht => by rw [mul_zero, sub_zero]; exact mul_ne_zero (one_div_ne_zero ht) (div_ne_zero (by norm_num) (pow_ne_zero 2 ht))
  fin_cases m₁ <;> fin_cases m₂ <;> dsimp [transDom] at hu ⊢
  · norm_num
  · exact hcase1 _ _ hu
  · exact hcase2 _ _ hu
  · exact hcase1 _ _ hu
  · norm_num
  · exact hcase4 _ _ hu
  · exact hcase3 _ _ hu
  · exact hcase4 _ _ hu
  · norm_num

lemma metricMat_isSmoothMetric2D (g : SmoothRiemannianMetric 2 RP2) (m : Fin 3) :
    IsSmoothMetric2D (metricMat g (affChart m)) Set.univ where
  isOpen := isOpen_univ
  smooth i j := g.smooth_in_chart (affChart m) ⟨m, rfl⟩ i j
  symm y _ i j := g.symm _ _ _
  pos y _ v hv := by
    let w : TangentSpace (𝓡 2) ((affChart m).symm y) :=
      v 0 • mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single 0 1) +
        v 1 • mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single 1 1)
    have hbilin : (∑ i : Fin 2, ∑ j : Fin 2, v i * v j * metricMat g (affChart m) y i j) =
        g.inner ((affChart m).symm y) w w := by
      simp only [w, metricMat, Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hbilin]; refine g.pos _ w fun hw => hv ?_
    obtain ⟨m₂, hm₂, hsrc⟩ := chartAt_eq_some_affChart ((affChart m).symm y)
    have hy_dom : y ∈ transDom m m₂ := by
      rw [← symm_trans_source_eq m m₂]; exact ⟨Set.mem_univ y, hsrc⟩
    have hw_eq : (w : E2) =
        v 0 • mkE2 (jac2 (transMap m m₂) y 0 0) (jac2 (transMap m m₂) y 1 0) +
          v 1 • mkE2 (jac2 (transMap m m₂) y 0 1) (jac2 (transMap m m₂) y 1 1) := by
      change v 0 • (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single 0 1) : E2) +
          v 1 • (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single 1 1) : E2) = _
      have h0 := (mfderiv_affChart_symm_apply m m₂ y (EuclideanSpace.single 0 1) hm₂).trans
        (fderiv_transMap_single m m₂ hy_dom 0)
      have h1 := (mfderiv_affChart_symm_apply m m₂ y (EuclideanSpace.single 1 1) hm₂).trans
        (fderiv_transMap_single m m₂ hy_dom 1)
      exact congrArg₂ (· + ·) (congrArg (v 0 • ·) h0) (congrArg (v 1 • ·) h1)
    have hJv : (jac2 (transMap m m₂) y).mulVec v = 0 := by
      ext a
      have ha : (w : E2).ofLp a = 0 := by rw [hw]; rfl
      rw [hw_eq] at ha
      fin_cases a <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mkE2, mul_comm] using ha
    have hunit : IsUnit (jac2 (transMap m m₂) y).det :=
      Ne.isUnit (det_jac2_transMap_ne_zero m m₂ hy_dom)
    have := congrArg (jac2 (transMap m m₂) y)⁻¹.mulVec hJv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this

lemma metricMat_transition (g : SmoothRiemannianMetric 2 RP2) (m₁ m₂ : Fin 3)
    {u : E2} (hu : u ∈ transDom m₁ m₂) (i j : Fin 2) :
    metricMat g (affChart m₁) u i j =
      ∑ a : Fin 2, ∑ b : Fin 2,
        jac2 (transMap m₁ m₂) u a i * jac2 (transMap m₁ m₂) u b j *
          metricMat g (affChart m₂) (transMap m₁ m₂ u) a b := by
  let p : RP2 := (affChart m₁).symm u
  have hp2 : p ∈ affSource m₂ :=
    ((symm_trans_source_eq m₁ m₂ ▸ hu : u ∈ ((affChart m₁).symm ≫ₕ affChart m₂).source)).2
  have hsym2 : (affChart m₂).symm (transMap m₁ m₂ u) = p := by
    rw [← transMap_eq m₁ m₂ u]; exact (affChart m₂).left_inv hp2
  obtain ⟨m₃, hm₃, hp3⟩ := chartAt_eq_some_affChart p
  have htu3 : transMap m₁ m₂ u ∈ transDom m₂ m₃ := by
    rw [← symm_trans_source_eq m₂ m₃]
    refine ⟨Set.mem_univ _, ?_⟩
    change (affChart m₂).symm (transMap m₁ m₂ u) ∈ affSource m₃
    rwa [hsym2]
  have hcomp_ev : transMap m₁ m₃ =ᶠ[nhds u] (transMap m₂ m₃ ∘ transMap m₁ m₂) := by
    refine Filter.eventually_of_mem ((isOpen_transDom m₁ m₂).mem_nhds hu) fun z hz => ?_
    have hz2 : (affChart m₁).symm z ∈ affSource m₂ :=
      ((symm_trans_source_eq m₁ m₂ ▸ hz : z ∈ ((affChart m₁).symm ≫ₕ affChart m₂).source)).2
    simp only [Function.comp_apply, ← transMap_eq, (affChart m₂).left_inv hz2]
  have hchain : ∀ k : Fin 2,
      (mfderiv (𝓡 2) (𝓡 2) (affChart m₁).symm u (EuclideanSpace.single k 1) : E2) =
        jac2 (transMap m₁ m₂) u 0 k •
            (mfderiv (𝓡 2) (𝓡 2) (affChart m₂).symm (transMap m₁ m₂ u)
              (EuclideanSpace.single 0 1) : E2) +
          jac2 (transMap m₁ m₂) u 1 k •
            (mfderiv (𝓡 2) (𝓡 2) (affChart m₂).symm (transMap m₁ m₂ u)
              (EuclideanSpace.single 1 1) : E2) := by
    intro k
    have hd12 : DifferentiableAt ℝ (transMap m₁ m₂) u :=
      ((contDiffOn_transMap m₁ m₂).contDiffAt
        ((isOpen_transDom m₁ m₂).mem_nhds hu)).differentiableAt (by simp)
    have hd23 : DifferentiableAt ℝ (transMap m₂ m₃) (transMap m₁ m₂ u) :=
      ((contDiffOn_transMap m₂ m₃).contDiffAt
        ((isOpen_transDom m₂ m₃).mem_nhds htu3)).differentiableAt (by simp)
    have hch2 : chartAt E2 ((affChart m₂).symm (transMap m₁ m₂ u)) = affChart m₃ := by
      rw [hsym2]; exact hm₃
    have hfd : fderiv ℝ (transMap m₁ m₃) u =
        (fderiv ℝ (transMap m₂ m₃) (transMap m₁ m₂ u)).comp (fderiv ℝ (transMap m₁ m₂) u) :=
      hcomp_ev.fderiv_eq.trans (fderiv_comp u hd23 hd12)
    have hv : fderiv ℝ (transMap m₁ m₂) u (EuclideanSpace.single k 1) =
        jac2 (transMap m₁ m₂) u 0 k • (EuclideanSpace.single 0 1 : E2) +
          jac2 (transMap m₁ m₂) u 1 k • (EuclideanSpace.single 1 1 : E2) := by
      rw [fderiv_transMap_single m₁ m₂ hu k]
      ext c; fin_cases c <;> simp [mkE2]
    have hL := mfderiv_affChart_symm_apply m₁ m₃ u (EuclideanSpace.single k 1) hm₃
    have hR0 := mfderiv_affChart_symm_apply m₂ m₃ (transMap m₁ m₂ u) (EuclideanSpace.single 0 1) hch2
    have hR1 := mfderiv_affChart_symm_apply m₂ m₃ (transMap m₁ m₂ u) (EuclideanSpace.single 1 1) hch2
    refine hL.trans ?_
    rw [hfd, ContinuousLinearMap.comp_apply, hv, map_add, map_smul, map_smul]
    exact congrArg₂ (· + ·) (congrArg (jac2 (transMap m₁ m₂) u 0 k • ·) hR0.symm)
      (congrArg (jac2 (transMap m₁ m₂) u 1 k • ·) hR1.symm)
  let inn : RP2 → E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ := fun q => g.inner q
  let B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ := inn ((affChart m₂).symm (transMap m₁ m₂ u))
  have hBp : inn p = B := congrArg inn hsym2.symm
  let w₁ : Fin 2 → E2 := fun k =>
    mfderiv (𝓡 2) (𝓡 2) (affChart m₁).symm u (EuclideanSpace.single k 1)
  let w₂ : Fin 2 → E2 := fun a =>
    mfderiv (𝓡 2) (𝓡 2) (affChart m₂).symm (transMap m₁ m₂ u) (EuclideanSpace.single a 1)
  change inn p (w₁ i) (w₁ j) =
    ∑ a : Fin 2, ∑ b : Fin 2, jac2 (transMap m₁ m₂) u a i * jac2 (transMap m₁ m₂) u b j *
      B (w₂ a) (w₂ b)
  rw [hBp, show w₁ i = jac2 (transMap m₁ m₂) u 0 i • w₂ 0 + jac2 (transMap m₁ m₂) u 1 i • w₂ 1
        from hchain i,
      show w₁ j = jac2 (transMap m₁ m₂) u 0 j • w₂ 0 + jac2 (transMap m₁ m₂) u 1 j • w₂ 1
        from hchain j]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

/-! ### Section 3: The round metric on `ℝP²` (`K ≡ +1 > 0`) and a smooth simple closed curve -/

def gnomDen (u : E2) : ℝ := 1 + u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2

def gnomMat (u : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + u.ofLp 1 ^ 2) / gnomDen u ^ 2, -(u.ofLp 0 * u.ofLp 1) / gnomDen u ^ 2;
     -(u.ofLp 0 * u.ofLp 1) / gnomDen u ^ 2, (1 + u.ofLp 0 ^ 2) / gnomDen u ^ 2]

def gnomBilin (u : E2) : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w => ∑ i : Fin 2, ∑ j : Fin 2, v.ofLp i * w.ofLp j * gnomMat u i j
      map_add' := fun w₁ w₂ => by simp [Fin.sum_univ_two]; ring
      map_smul' := fun r w => by simp [Fin.sum_univ_two]; ring }
  map_add' v₁ v₂ := LinearMap.ext fun w => by simp [Fin.sum_univ_two]; ring
  map_smul' r v := LinearMap.ext fun w => by simp [Fin.sum_univ_two]; ring

lemma gnomMat_invariance (m₁ m₂ : Fin 3) {u : E2} (hu : u ∈ transDom m₁ m₂) (i j : Fin 2) :
    ∑ a : Fin 2, ∑ b : Fin 2,
      jac2 (transMap m₁ m₂) u a i * jac2 (transMap m₁ m₂) u b j *
        gnomMat (transMap m₁ m₂ u) a b = gnomMat u i j := by
  have hd : gnomDen u ≠ 0 := (gnomSq_pos u).ne'
  have hdt : gnomDen (transMap m₁ m₂ u) ≠ 0 := (gnomSq_pos _).ne'
  rw [jac2_transMap_explicit m₁ m₂ hu]
  fin_cases m₁ <;> fin_cases m₂ <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two] <;>
    dsimp [transDom, gnomMat, gnomDen, transMap, mkE2] at hu hdt hd ⊢
  all_goals (field_simp [hd]; ring)

def roundMetric : SmoothRiemannianMetric 2 RP2 where
  inner p := gnomBilin (chartAt E2 p p)
  symm p v w := by
    change (∑ i : Fin 2, ∑ j : Fin 2, (v : E2).ofLp i * (w : E2).ofLp j *
        gnomMat (chartAt E2 p p) i j) =
      ∑ i : Fin 2, ∑ j : Fin 2, (w : E2).ofLp i * (v : E2).ofLp j *
        gnomMat (chartAt E2 p p) i j
    simp only [Fin.sum_univ_two]; dsimp [gnomMat]; ring
  pos p v hv := by
    set u := chartAt E2 p p
    have hd : 0 < gnomDen u ^ 2 := sq_pos_of_pos (gnomSq_pos u)
    have hne : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 > 0 := by
      by_contra hle
      have h0 : v.ofLp 0 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
      have h1 : v.ofLp 1 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
      have hv0 : (v : E2) = 0 := by
        refine PiLp.ext fun i => ?_; fin_cases i; exact h0; exact h1
      exact hv hv0
    have hval : gnomBilin u v v =
        (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + (u.ofLp 1 * v.ofLp 0 - u.ofLp 0 * v.ofLp 1) ^ 2) /
          gnomDen u ^ 2 := by
      change (∑ i : Fin 2, ∑ j : Fin 2, (v : E2).ofLp i * (v : E2).ofLp j * gnomMat u i j) = _
      simp only [Fin.sum_univ_two]; dsimp [gnomMat]; field_simp [hd.ne']; ring
    change 0 < gnomBilin u v v; rw [hval]
    exact div_pos (by nlinarith [sq_nonneg (u.ofLp 1 * v.ofLp 0 - u.ofLp 0 * v.ofLp 1)]) hd
  smooth_in_chart := by
    rintro _ ⟨m, rfl⟩ i j
    have heq : ∀ y : E2, (gnomBilin (chartAt E2 ((affChart m).symm y) ((affChart m).symm y)))
        (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single i 1))
        (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single j 1)) =
        gnomMat y i j := fun y => by
      obtain ⟨m₂, hm₂, hsrc⟩ := chartAt_eq_some_affChart ((affChart m).symm y)
      have hy_dom : y ∈ transDom m m₂ := by
        rw [← symm_trans_source_eq m m₂]; exact ⟨Set.mem_univ y, hsrc⟩
      change gnomBilin (chartAt E2 ((affChart m).symm y) ((affChart m).symm y))
        (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single i 1) : E2)
        (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single j 1) : E2) = _
      rw [hm₂, transMap_eq m m₂ y, mfderiv_affChart_symm_apply m m₂ y _ hm₂,
        mfderiv_affChart_symm_apply m m₂ y _ hm₂,
        fderiv_transMap_single m m₂ hy_dom i, fderiv_transMap_single m m₂ hy_dom j]
      simpa only [gnomBilin, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
        mkE2_apply_zero, mkE2_apply_one] using gnomMat_invariance m m₂ hy_dom i j
    have hc0 : ContDiff ℝ ∞ (fun y : E2 => y.ofLp 0) := contDiff_ofLp_apply 0
    have hc1 : ContDiff ℝ ∞ (fun y : E2 => y.ofLp 1) := contDiff_ofLp_apply 1
    have hden : ContDiff ℝ ∞ (fun y : E2 => gnomDen y ^ 2) :=
      ((contDiff_const.add (hc0.pow 2)).add (hc1.pow 2)).pow 2
    have hne : ∀ y : E2, gnomDen y ^ 2 ≠ 0 := fun y => (sq_pos_of_pos (gnomSq_pos y)).ne'
    have hsm : ContDiff ℝ ∞ (fun y : E2 => gnomMat y i j) := by
      fin_cases i <;> fin_cases j
      · exact (contDiff_const.add (hc1.pow 2)).div hden hne
      · exact (hc0.mul hc1).neg.div hden hne
      · exact (hc0.mul hc1).neg.div hden hne
      · exact (contDiff_const.add (hc0.pow 2)).div hden hne
    exact hsm.contDiffOn.congr fun y _ => heq y

lemma metricMat_roundMetric (m : Fin 3) (y : E2) :
    metricMat roundMetric (affChart m) y = gnomMat y := by
  ext i j
  obtain ⟨m₂, hm₂, hsrc⟩ := chartAt_eq_some_affChart ((affChart m).symm y)
  have hy_dom : y ∈ transDom m m₂ := by
    rw [← symm_trans_source_eq m m₂]; exact ⟨Set.mem_univ y, hsrc⟩
  change gnomBilin (chartAt E2 ((affChart m).symm y) ((affChart m).symm y))
    (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single i 1) : E2)
    (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y (EuclideanSpace.single j 1) : E2) = gnomMat y i j
  rw [hm₂, transMap_eq m m₂ y, mfderiv_affChart_symm_apply m m₂ y _ hm₂,
    mfderiv_affChart_symm_apply m m₂ y _ hm₂,
    fderiv_transMap_single m m₂ hy_dom i, fderiv_transMap_single m m₂ hy_dom j]
  simpa only [gnomBilin, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
    mkE2_apply_zero, mkE2_apply_one] using gnomMat_invariance m m₂ hy_dom i j

def gnomChr (y : E2) (k i j : Fin 2) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => -2 * y.ofLp 0 / gnomDen y
  | 0, 0, 1 => -y.ofLp 1 / gnomDen y
  | 0, 1, 0 => -y.ofLp 1 / gnomDen y
  | 0, 1, 1 => 0
  | 1, 0, 0 => 0
  | 1, 0, 1 => -y.ofLp 0 / gnomDen y
  | 1, 1, 0 => -y.ofLp 0 / gnomDen y
  | 1, 1, 1 => -2 * y.ofLp 1 / gnomDen y

lemma christoffel_roundMetric (m : Fin 3) (y : E2) (k i j : Fin 2) :
    christoffel roundMetric (affChart m) y k i j = gnomChr y k i j := by
  have hmat : metricMat roundMetric (affChart m) = gnomMat :=
    funext (metricMat_roundMetric m)
  unfold christoffel; rw [hmat]
  have hd : 0 < gnomDen y := gnomSq_pos y
  have hdet : gnomMat y 0 0 * gnomMat y 1 1 - gnomMat y 0 1 * gnomMat y 1 0 =
      1 / gnomDen y ^ 3 := by
    dsimp [gnomMat, gnomDen]; field_simp [hd.ne']; ring
  have hinv := mat2_inv_explicit (gnomMat y) (by rw [hdet]; positivity)
  have hd0 : DifferentiableAt ℝ (fun z : E2 => z.ofLp 0) y :=
    (contDiff_ofLp_apply 0).differentiable (by simp) y
  have hd1 : DifferentiableAt ℝ (fun z : E2 => z.ofLp 1) y :=
    (contDiff_ofLp_apply 1).differentiable (by simp) y
  have hdden : DifferentiableAt ℝ gnomDen y :=
    ((differentiableAt_const 1).add (hd0.pow 2)).add (hd1.pow 2)
  have hdden2 : DifferentiableAt ℝ (fun z : E2 => gnomDen z ^ 2) y := hdden.pow 2
  have hc00 : coordDeriv (fun z : E2 => z.ofLp 0) 0 y = 1 := by
    rw [show coordDeriv (fun z : E2 => z.ofLp 0) 0 = _ from rfl]
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1))
      ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc01 : coordDeriv (fun z : E2 => z.ofLp 0) 1 y = 0 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1))
      ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc10 : coordDeriv (fun z : E2 => z.ofLp 1) 0 y = 0 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1))
      ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc11 : coordDeriv (fun z : E2 => z.ofLp 1) 1 y = 1 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1))
      ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hd0sq : DifferentiableAt ℝ (fun z : E2 => z.ofLp 0 ^ 2) y := hd0.pow 2
  have hd1sq : DifferentiableAt ℝ (fun z : E2 => z.ofLp 1 ^ 2) y := hd1.pow 2
  have h1p0 : DifferentiableAt ℝ (fun z : E2 => 1 + z.ofLp 0 ^ 2) y :=
    (differentiableAt_const 1).add hd0sq
  have h1p1 : DifferentiableAt ℝ (fun z : E2 => 1 + z.ofLp 1 ^ 2) y :=
    (differentiableAt_const 1).add hd1sq
  have hcden0 : coordDeriv gnomDen 0 y = 2 * y.ofLp 0 := by
    unfold gnomDen
    rw [coordDeriv_add h1p0 hd1sq 0, coordDeriv_add (differentiableAt_const 1) hd0sq 0]
    simp only [sq, coordDeriv_mul hd0 hd0, coordDeriv_mul hd1 hd1, hc00, hc10,
      show coordDeriv (fun _ : E2 => (1 : ℝ)) 0 y = 0 by simp [coordDeriv]]; ring
  have hcden1 : coordDeriv gnomDen 1 y = 2 * y.ofLp 1 := by
    unfold gnomDen
    rw [coordDeriv_add h1p0 hd1sq 1, coordDeriv_add (differentiableAt_const 1) hd0sq 1]
    simp only [sq, coordDeriv_mul hd0 hd0, coordDeriv_mul hd1 hd1, hc01, hc11,
      show coordDeriv (fun _ : E2 => (1 : ℝ)) 1 y = 0 by simp [coordDeriv]]; ring
  have hcden2 : ∀ r : Fin 2, coordDeriv (fun z => gnomDen z ^ 2) r y =
      2 * gnomDen y * coordDeriv gnomDen r y := fun r => by
    simp only [sq]; rw [coordDeriv_mul hdden hdden r]; ring
  have hdG : ∀ (a b r : Fin 2), coordDeriv (fun z => gnomMat z a b) r y =
      match a, b, r with
      | 0, 0, 0 => -4 * y.ofLp 0 * (1 + y.ofLp 1 ^ 2) / gnomDen y ^ 3
      | 0, 0, 1 => (2 * y.ofLp 1 * gnomDen y - 4 * y.ofLp 1 * (1 + y.ofLp 1 ^ 2)) / gnomDen y ^ 3
      | 0, 1, 0 => (-y.ofLp 1 * gnomDen y + 4 * y.ofLp 0 ^ 2 * y.ofLp 1) / gnomDen y ^ 3
      | 0, 1, 1 => (-y.ofLp 0 * gnomDen y + 4 * y.ofLp 0 * y.ofLp 1 ^ 2) / gnomDen y ^ 3
      | 1, 0, 0 => (-y.ofLp 1 * gnomDen y + 4 * y.ofLp 0 ^ 2 * y.ofLp 1) / gnomDen y ^ 3
      | 1, 0, 1 => (-y.ofLp 0 * gnomDen y + 4 * y.ofLp 0 * y.ofLp 1 ^ 2) / gnomDen y ^ 3
      | 1, 1, 0 => (2 * y.ofLp 0 * gnomDen y - 4 * y.ofLp 0 * (1 + y.ofLp 0 ^ 2)) / gnomDen y ^ 3
      | 1, 1, 1 => -4 * y.ofLp 1 * (1 + y.ofLp 0 ^ 2) / gnomDen y ^ 3 := by
    intro a b r
    have hdn2 : gnomDen y ^ 2 ≠ 0 := (sq_pos_of_pos hd).ne'
    have h01m : DifferentiableAt ℝ (fun z : E2 => z.ofLp 0 * z.ofLp 1) y := hd0.mul hd1
    have hn01 : DifferentiableAt ℝ (fun z : E2 => -(z.ofLp 0 * z.ofLp 1)) y := h01m.neg
    fin_cases a <;> fin_cases b <;> fin_cases r <;> dsimp [gnomMat]
    · rw [coordDeriv_div h1p1 hdden2 hdn2 0,
        coordDeriv_add (differentiableAt_const 1) hd1sq 0, hcden2 0, hcden0]
      simp only [sq, coordDeriv_mul hd1 hd1, hc10,
        show coordDeriv (fun _ : E2 => (1 : ℝ)) 0 y = 0 by simp [coordDeriv]]
      field_simp [hd.ne']; ring
    · rw [coordDeriv_div h1p1 hdden2 hdn2 1,
        coordDeriv_add (differentiableAt_const 1) hd1sq 1, hcden2 1, hcden1]
      simp only [sq, coordDeriv_mul hd1 hd1, hc11,
        show coordDeriv (fun _ : E2 => (1 : ℝ)) 1 y = 0 by simp [coordDeriv]]
      field_simp [hd.ne']; ring
    · rw [coordDeriv_div hn01 hdden2 hdn2 0, coordDeriv_neg h01m 0,
        coordDeriv_mul hd0 hd1 0, hc00, hc10, hcden2 0, hcden0]
      field_simp [hd.ne']; ring
    · rw [coordDeriv_div hn01 hdden2 hdn2 1, coordDeriv_neg h01m 1,
        coordDeriv_mul hd0 hd1 1, hc01, hc11, hcden2 1, hcden1]
      field_simp [hd.ne']; ring
    · rw [coordDeriv_div hn01 hdden2 hdn2 0, coordDeriv_neg h01m 0,
        coordDeriv_mul hd0 hd1 0, hc00, hc10, hcden2 0, hcden0]
      field_simp [hd.ne']; ring
    · rw [coordDeriv_div hn01 hdden2 hdn2 1, coordDeriv_neg h01m 1,
        coordDeriv_mul hd0 hd1 1, hc01, hc11, hcden2 1, hcden1]
      field_simp [hd.ne']; ring
    · rw [coordDeriv_div h1p0 hdden2 hdn2 0,
        coordDeriv_add (differentiableAt_const 1) hd0sq 0, hcden2 0, hcden0]
      simp only [sq, coordDeriv_mul hd0 hd0, hc00,
        show coordDeriv (fun _ : E2 => (1 : ℝ)) 0 y = 0 by simp [coordDeriv]]
      field_simp [hd.ne']; ring
    · rw [coordDeriv_div h1p0 hdden2 hdn2 1,
        coordDeriv_add (differentiableAt_const 1) hd0sq 1, hcden2 1, hcden1]
      simp only [sq, coordDeriv_mul hd0 hd0, hc01,
        show coordDeriv (fun _ : E2 => (1 : ℝ)) 1 y = 0 by simp [coordDeriv]]
      field_simp [hd.ne']; ring
  rw [hinv, hdet]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.sum_univ_two, hdG, gnomChr, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    simp only [gnomMat, gnomDen, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd ⊢ <;>
    field_simp [hd.ne'] <;> ring

lemma roundMetric_pos_sectional : HasPositiveSectionalCurvature roundMetric := by
  rintro _ ⟨m, rfl⟩ x _ v w hvw
  set y := affChart m x
  have hd : 0 < gnomDen y := gnomSq_pos y
  have hd0 : DifferentiableAt ℝ (fun z : E2 => z.ofLp 0) y :=
    (contDiff_ofLp_apply 0).differentiable (by simp) y
  have hd1 : DifferentiableAt ℝ (fun z : E2 => z.ofLp 1) y :=
    (contDiff_ofLp_apply 1).differentiable (by simp) y
  have hdden : DifferentiableAt ℝ gnomDen y :=
    ((differentiableAt_const 1).add (hd0.pow 2)).add (hd1.pow 2)
  have hc00 : coordDeriv (fun z : E2 => z.ofLp 0) 0 y = 1 := by
    rw [show coordDeriv (fun z : E2 => z.ofLp 0) 0 = _ from rfl]
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1))
      ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc01 : coordDeriv (fun z : E2 => z.ofLp 0) 1 y = 0 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1))
      ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc10 : coordDeriv (fun z : E2 => z.ofLp 1) 0 y = 0 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1))
      ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hc11 : coordDeriv (fun z : E2 => z.ofLp 1) 1 y = 1 := by
    simpa [coordDeriv] using congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1))
      ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt (x := _)).fderiv
  have hd0sq : DifferentiableAt ℝ (fun z : E2 => z.ofLp 0 ^ 2) y := hd0.pow 2
  have hd1sq : DifferentiableAt ℝ (fun z : E2 => z.ofLp 1 ^ 2) y := hd1.pow 2
  have h1p0 : DifferentiableAt ℝ (fun z : E2 => 1 + z.ofLp 0 ^ 2) y :=
    (differentiableAt_const 1).add hd0sq
  have hcden0 : coordDeriv gnomDen 0 y = 2 * y.ofLp 0 := by
    unfold gnomDen
    rw [coordDeriv_add h1p0 hd1sq 0, coordDeriv_add (differentiableAt_const 1) hd0sq 0]
    simp only [sq, coordDeriv_mul hd0 hd0, coordDeriv_mul hd1 hd1, hc00, hc10,
      show coordDeriv (fun _ : E2 => (1 : ℝ)) 0 y = 0 by simp [coordDeriv]]; ring
  have hcden1 : coordDeriv gnomDen 1 y = 2 * y.ofLp 1 := by
    unfold gnomDen
    rw [coordDeriv_add h1p0 hd1sq 1, coordDeriv_add (differentiableAt_const 1) hd0sq 1]
    simp only [sq, coordDeriv_mul hd0 hd0, coordDeriv_mul hd1 hd1, hc01, hc11,
      show coordDeriv (fun _ : E2 => (1 : ℝ)) 1 y = 0 by simp [coordDeriv]]; ring
  have hrl : ∀ i j k p : Fin 2, riemannLower roundMetric (affChart m) y i j k p =
      if i = j ∨ k = p then 0
      else if i = p then 1 / gnomDen y ^ 3 else -(1 / gnomDen y ^ 3) := by
    have hR : ∀ l i j k : Fin 2, riemannCoord roundMetric (affChart m) y l i j k =
        if i = j then 0
        else
          let sgn : ℝ := if i = 0 then 1 else -1
          sgn * match l, k with
            | 0, 0 => -y.ofLp 0 * y.ofLp 1 / gnomDen y ^ 2
            | 0, 1 => (1 + y.ofLp 0 ^ 2) / gnomDen y ^ 2
            | 1, 0 => -(1 + y.ofLp 1 ^ 2) / gnomDen y ^ 2
            | 1, 1 => y.ofLp 0 * y.ofLp 1 / gnomDen y ^ 2 := by
      intro l i j k
      unfold riemannCoord
      simp_rw [christoffel_roundMetric m]
      have hd_neg0 : ∀ r : Fin 2, coordDeriv (fun z => -z.ofLp 0 / gnomDen z) r y =
          (-coordDeriv (fun z => z.ofLp 0) r y * gnomDen y +
            y.ofLp 0 * coordDeriv gnomDen r y) / gnomDen y ^ 2 := fun r => by
        have hn0 : DifferentiableAt ℝ (fun z : E2 => -z.ofLp 0) y := hd0.neg
        rw [coordDeriv_div hn0 hdden hd.ne' r, coordDeriv_neg hd0 r]; ring
      have hd_neg1 : ∀ r : Fin 2, coordDeriv (fun z => -z.ofLp 1 / gnomDen z) r y =
          (-coordDeriv (fun z => z.ofLp 1) r y * gnomDen y +
            y.ofLp 1 * coordDeriv gnomDen r y) / gnomDen y ^ 2 := fun r => by
        have hn1 : DifferentiableAt ℝ (fun z : E2 => -z.ofLp 1) y := hd1.neg
        rw [coordDeriv_div hn1 hdden hd.ne' r, coordDeriv_neg hd1 r]; ring
      have hd_20 : ∀ r : Fin 2, coordDeriv (fun z => -2 * z.ofLp 0 / gnomDen z) r y =
          (-2 * coordDeriv (fun z => z.ofLp 0) r y * gnomDen y +
            2 * y.ofLp 0 * coordDeriv gnomDen r y) / gnomDen y ^ 2 := fun r => by
        have h20 : DifferentiableAt ℝ (fun z : E2 => -2 * z.ofLp 0) y := hd0.const_mul (-2)
        rw [coordDeriv_div h20 hdden hd.ne' r, coordDeriv_const_mul (-2) hd0 r]
        ring
      have hd_21 : ∀ r : Fin 2, coordDeriv (fun z => -2 * z.ofLp 1 / gnomDen z) r y =
          (-2 * coordDeriv (fun z => z.ofLp 1) r y * gnomDen y +
            2 * y.ofLp 1 * coordDeriv gnomDen r y) / gnomDen y ^ 2 := fun r => by
        have h21 : DifferentiableAt ℝ (fun z : E2 => -2 * z.ofLp 1) y := hd1.const_mul (-2)
        rw [coordDeriv_div h21 hdden hd.ne' r, coordDeriv_const_mul (-2) hd1 r]
        ring
      have hd_z : ∀ r : Fin 2, coordDeriv (fun _ : E2 => (0 : ℝ)) r y = 0 :=
        fun r => by simp [coordDeriv]
      fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, gnomChr, Fin.sum_univ_two, hd_neg0, hd_neg1, hd_20, hd_21, hd_z,
          hc00, hc01, hc10, hc11, hcden0, hcden1, if_true, if_false,
          show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm,
          show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one] <;>
        (dsimp only [gnomDen] at hd ⊢; field_simp [hd.ne']; ring)
    intro i j k p
    unfold riemannLower
    rw [metricMat_roundMetric m y]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.sum_univ_two, hR, gnomMat, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, if_true, if_false,
        or_self, or_true, true_or, show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm,
        show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one] <;>
      (dsimp only [gnomDen] at hd ⊢; field_simp [hd.ne']; ring)
  have hcross : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    intro h0
    have hli := Fintype.linearIndependent_iff.mp hvw ![w 1, -v 1]
    by_cases hw1 : w 1 = 0
    · have hw0 : w 0 ≠ 0 := fun e =>
        hvw.ne_zero 1 (by ext i; fin_cases i; exact e; exact hw1)
      have hv1 : v 1 = 0 := by rw [hw1, mul_zero, zero_sub, neg_eq_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hw0
      have hli' := Fintype.linearIndependent_iff.mp hvw ![w 0, -v 0]
        (by ext i; fin_cases i; (simp [Fin.sum_univ_two]; ring); simp [Fin.sum_univ_two, hv1, hw1]) 0
      exact hw0 hli'
    · have := hli (by ext i; fin_cases i <;> simp [Fin.sum_univ_two] <;> linarith) 0
      exact hw1 this
  have hK : sectionalCurvatureCoord roundMetric (affChart m) y v w = 1 := by
    unfold sectionalCurvatureCoord
    rw [metricMat_roundMetric m y]
    have hnum : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ p : Fin 2,
        v i * w j * w k * v p * riemannLower roundMetric (affChart m) y i j k p) =
        (v 0 * w 1 - v 1 * w 0) ^ 2 / gnomDen y ^ 3 := by
      simp only [Fin.sum_univ_two, hrl, if_true, if_false, or_self, or_true, true_or,
        show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm, show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one]
      field_simp [hd.ne']; ring
    have hden : ((∑ i : Fin 2, ∑ j : Fin 2, v i * v j * gnomMat y i j) *
          (∑ i : Fin 2, ∑ j : Fin 2, w i * w j * gnomMat y i j) -
        (∑ i : Fin 2, ∑ j : Fin 2, v i * w j * gnomMat y i j) ^ 2) =
        (v 0 * w 1 - v 1 * w 0) ^ 2 / gnomDen y ^ 3 := by
      simp only [Fin.sum_univ_two, gnomMat, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [gnomDen] at hd ⊢; field_simp [hd.ne']; ring
    rw [hnum, hden]
    exact div_self (div_ne_zero (pow_ne_zero 2 hcross) (pow_ne_zero 3 hd.ne'))
  rw [hK]; exact zero_lt_one

/-- The smooth simple closed latitude circle `c(t) = [(1/2 cos t, 1/2 sin t, √3/2)]` in `ℝP²`,
which lifts to two disjoint latitude circles `φ = π/6` and `φ = 5π/6` on `S²`. -/
def latChart (t : ℝ) : E2 :=
  mkE2 (Real.cos t / Real.sqrt 3) (Real.sin t / Real.sqrt 3)

def latCurve (t : ℝ) : RP2 := (affChart 2).symm (latChart t)

lemma latCurve_eq_proj (t : ℝ) :
    latCurve t = projRP2 ⟨![(1 / 2 : ℝ) * Real.cos t, (1 / 2 : ℝ) * Real.sin t,
      Real.sqrt 3 / 2], by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcs := Real.cos_sq_add_sin_sq t
      dsimp; nlinarith⟩ := by
  dsimp [latCurve, affChart, affInvS2, affInvVec, latChart]
  apply projRP2_eq_iff.mpr; left
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsum : 1 + (Real.cos t / Real.sqrt 3) ^ 2 + (Real.sin t / Real.sqrt 3) ^ 2 = 4 / 3 := by
    field_simp [h3ne]; rw [h3]; linarith [Real.cos_sq_add_sin_sq t]
  have hsqrt : Real.sqrt (4 / 3 : ℝ) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ext i; fin_cases i <;> dsimp [mkE2] <;> rw [hsum, hsqrt] <;> field_simp [h3ne]

lemma latCurve_simpleClosed : IsSmoothSimpleClosedCurve 2 RP2 (2 * Real.pi) latCurve := by
  have hlat_cd : ContDiff ℝ ∞ latChart :=
    contDiff_mkE2 (Real.contDiff_cos.div_const _) (Real.contDiff_sin.div_const _)
  have hchart_cmd : ContMDiff (𝓡 2) (𝓡 2) ∞ (affChart 2).symm := fun u => by
    obtain ⟨m₂, hm₂, hsrc⟩ := chartAt_eq_some_affChart ((affChart 2).symm u)
    have hdom : u ∈ transDom 2 m₂ := by
      rw [← symm_trans_source_eq 2 m₂]; exact ⟨Set.mem_univ u, hsrc⟩
    rw [contMDiffAt_iff]
    refine ⟨((affChart 2).continuousOn_invFun.continuousAt
      (isOpen_univ.mem_nhds (Set.mem_univ u))), ?_⟩
    have hfn : extChartAt (𝓡 2) ((affChart 2).symm u) ∘ (affChart 2).symm ∘
        (extChartAt (𝓡 2) u).symm = transMap 2 m₂ := by
      funext z; simp [extChartAt, hm₂, chartAt_self_eq, transMap_eq]
    rw [hfn]
    exact (((contDiffOn_transMap 2 m₂).contDiffAt
      ((isOpen_transDom 2 m₂).mem_nhds hdom))).contDiffWithinAt
  have hcmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ latCurve :=
    hchart_cmd.comp hlat_cd.contMDiff
  have hper : Function.Periodic latCurve (2 * Real.pi) := fun t => by
    simp only [latCurve, latChart, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hmem2 : ∀ t : ℝ, latCurve t ∈ (affChart 2).source :=
    fun t => (affChart 2).map_target (Set.mem_univ (latChart t))
  have hcomp2 : ∀ t : ℝ, affChart 2 (latCurve t) = latChart t :=
    fun t => (affChart 2).right_inv (Set.mem_univ (latChart t))
  refine ⟨by positivity, hcmd, hper, fun t hzero => ?_, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
  · have hmd_e : MDifferentiableAt (𝓡 2) (𝓡 2) (affChart 2) (latCurve t) :=
      mdifferentiableAt_atlas (I := 𝓡 2) (show affChart 2 ∈ atlas E2 RP2 from ⟨2, rfl⟩)
        (hmem2 t)
    have hmd_c : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) latCurve t :=
      (hcmd t).mdifferentiableAt (by simp)
    have hcomp_d : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (affChart 2 ∘ latCurve) t (1 : ℝ) =
        (mfderiv (𝓡 2) (𝓡 2) (affChart 2) (latCurve t))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) latCurve t (1 : ℝ)) := by
      rw [mfderiv_comp t hmd_e hmd_c]; rfl
    rw [hzero, map_zero] at hcomp_d
    have heq_fn : affChart 2 ∘ latCurve = latChart := funext hcomp2
    rw [heq_fn, mfderiv_eq_fderiv] at hcomp_d
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hd0 : deriv (fun s => (latChart s).ofLp 0) t = -Real.sin t / Real.sqrt 3 := by
      dsimp [latChart]; exact ((Real.hasDerivAt_cos t).div_const (Real.sqrt 3)).deriv
    have hd1 : deriv (fun s => (latChart s).ofLp 1) t = Real.cos t / Real.sqrt 3 := by
      dsimp [latChart]; exact ((Real.hasDerivAt_sin t).div_const (Real.sqrt 3)).deriv
    have hpr : ∀ a : Fin 2, deriv (fun s => (latChart s).ofLp a) t = 0 := fun a => by
      have hp := ((EuclideanSpace.proj a : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hlat_cd.differentiable (by simp) t).hasDerivAt).deriv
      change deriv ((EuclideanSpace.proj a : E2 →L[ℝ] ℝ) ∘ latChart) t = 0
      rw [hp, deriv]; exact congrArg (fun u : E2 => u.ofLp a) hcomp_d
    have hs0 : Real.sin t = 0 := by
      have := (hpr 0).symm.trans hd0; field_simp [h3ne] at this; linarith
    have hc0 : Real.cos t = 0 := by
      have := (hpr 1).symm.trans hd1; field_simp [h3ne] at this; linarith
    have hcs := Real.cos_sq_add_sin_sq t; rw [hs0, hc0] at hcs; norm_num at hcs
  · have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hlc : latChart t₁ = latChart t₂ := by rw [← hcomp2 t₁, ← hcomp2 t₂, heq]
    have hcos : Real.cos t₁ = Real.cos t₂ :=
      div_left_inj' h3ne |>.mp (congrArg (fun u : E2 => u.ofLp 0) hlc)
    have hsin : Real.sin t₁ = Real.sin t₂ :=
      div_left_inj' h3ne |>.mp (congrArg (fun u : E2 => u.ofLp 1) hlc)
    have hcdiff : Real.cos (t₁ - t₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin]; simpa only [sq] using Real.cos_sq_add_sin_sq t₂
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (t₁ - t₂)).mp hcdiff
    have hlt1 : -(2 * Real.pi) < t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
    have hlt2 : t₁ - t₂ < 2 * Real.pi := by linarith [ht₁.2, ht₂.1]
    rw [← hk] at hlt1 hlt2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    rw [hk0] at hk; simp at hk; linarith

/-! ### Section 4: Spherical-cylinder pullback and Liouville-Gauss integral refutation -/

/-- Open strip `V = {(φ, θ) ∈ ℝ² | 0 < φ < π}` and the two overlapping coordinate patches
`V₀ = V ∩ {cos θ ≠ 0}` (mapping into `affChart 0`) and `V₁ = V ∩ {sin θ ≠ 0}` (`affChart 1`). -/
def cylSet : Set E2 := {y | 0 < y.ofLp 0 ∧ y.ofLp 0 < Real.pi}
def cylSet0 : Set E2 := {y ∈ cylSet | Real.cos (y.ofLp 1) ≠ 0}
def cylSet1 : Set E2 := {y ∈ cylSet | Real.sin (y.ofLp 1) ≠ 0}

lemma isOpen_cylSet : IsOpen cylSet :=
  (isOpen_lt continuous_const (contDiff_ofLp_apply 0).continuous).inter
    (isOpen_lt (contDiff_ofLp_apply 0).continuous continuous_const)

lemma isOpen_cylSet0 : IsOpen cylSet0 :=
  isOpen_cylSet.inter (isOpen_ne.preimage (Real.continuous_cos.comp (contDiff_ofLp_apply 1).continuous))

lemma isOpen_cylSet1 : IsOpen cylSet1 :=
  isOpen_cylSet.inter (isOpen_ne.preimage (Real.continuous_sin.comp (contDiff_ofLp_apply 1).continuous))

lemma cylSet_cover {y : E2} (hy : y ∈ cylSet) : y ∈ cylSet0 ∨ y ∈ cylSet1 := by
  by_cases hc : Real.cos (y.ofLp 1) = 0
  · refine Or.inr ⟨hy, fun hs => ?_⟩
    have := Real.cos_sq_add_sin_sq (y.ofLp 1); rw [hc, hs] at this; norm_num at this
  · exact Or.inl ⟨hy, hc⟩

def sphS2 (y : E2) : S2 :=
  ⟨![Real.cos (y.ofLp 1) * Real.sin (y.ofLp 0),
     Real.sin (y.ofLp 1) * Real.sin (y.ofLp 0),
     Real.cos (y.ofLp 0)], by
    dsimp
    calc (Real.cos (y.ofLp 1) * Real.sin (y.ofLp 0)) ^ 2 +
          (Real.sin (y.ofLp 1) * Real.sin (y.ofLp 0)) ^ 2 + Real.cos (y.ofLp 0) ^ 2
        = (Real.cos (y.ofLp 1) ^ 2 + Real.sin (y.ofLp 1) ^ 2) * Real.sin (y.ofLp 0) ^ 2 +
            Real.cos (y.ofLp 0) ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_mul, Real.sin_sq_add_cos_sq]⟩

def sphRP2 (y : E2) : RP2 := projRP2 (sphS2 y)

/-- Chart representations `F₀ = affChart 0 ∘ sphRP2` on `cylSet0` and
`F₁ = affChart 1 ∘ sphRP2` on `cylSet1`. -/
def F0 (y : E2) : E2 :=
  mkE2 (Real.sin (y.ofLp 1) / Real.cos (y.ofLp 1))
    (Real.cos (y.ofLp 0) / (Real.cos (y.ofLp 1) * Real.sin (y.ofLp 0)))

def F1 (y : E2) : E2 :=
  mkE2 (Real.cos (y.ofLp 1) / Real.sin (y.ofLp 1))
    (Real.cos (y.ofLp 0) / (Real.sin (y.ofLp 1) * Real.sin (y.ofLp 0)))

lemma sin_phi_pos {y : E2} (hy : y ∈ cylSet) : 0 < Real.sin (y.ofLp 0) :=
  Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2

lemma contDiffOn_F0 : ContDiffOn ℝ ∞ F0 cylSet0 := by
  have hp0 : ContDiffOn ℝ ∞ (fun y : E2 => y.ofLp 0) cylSet0 := (contDiff_ofLp_apply 0).contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun y : E2 => y.ofLp 1) cylSet0 := (contDiff_ofLp_apply 1).contDiffOn
  exact contDiffOn_mkE2
    ((Real.contDiff_sin.comp_contDiffOn hp1).div (Real.contDiff_cos.comp_contDiffOn hp1)
      fun _ h => h.2)
    ((Real.contDiff_cos.comp_contDiffOn hp0).div
      ((Real.contDiff_cos.comp_contDiffOn hp1).mul (Real.contDiff_sin.comp_contDiffOn hp0))
      fun _ h => mul_ne_zero h.2 (sin_phi_pos h.1).ne')

lemma contDiffOn_F1 : ContDiffOn ℝ ∞ F1 cylSet1 := by
  have hp0 : ContDiffOn ℝ ∞ (fun y : E2 => y.ofLp 0) cylSet1 := (contDiff_ofLp_apply 0).contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun y : E2 => y.ofLp 1) cylSet1 := (contDiff_ofLp_apply 1).contDiffOn
  exact contDiffOn_mkE2
    ((Real.contDiff_cos.comp_contDiffOn hp1).div (Real.contDiff_sin.comp_contDiffOn hp1)
      fun _ h => h.2)
    ((Real.contDiff_cos.comp_contDiffOn hp0).div
      ((Real.contDiff_sin.comp_contDiffOn hp1).mul (Real.contDiff_sin.comp_contDiffOn hp0))
      fun _ h => mul_ne_zero h.2 (sin_phi_pos h.1).ne')

lemma sphRP2_mem0 {y : E2} (hy : y ∈ cylSet0) : sphRP2 y ∈ (affChart 0).source :=
  mul_ne_zero hy.2 (sin_phi_pos hy.1).ne'

lemma sphRP2_mem1 {y : E2} (hy : y ∈ cylSet1) : sphRP2 y ∈ (affChart 1).source :=
  mul_ne_zero hy.2 (sin_phi_pos hy.1).ne'

lemma affChart0_sph {y : E2} (hy : y ∈ cylSet0) : affChart 0 (sphRP2 y) = F0 y := by
  have hs : Real.sin (y.ofLp 0) ≠ 0 := (sin_phi_pos hy.1).ne'
  change affFunS2 0 (sphS2 y) = F0 y
  ext i; fin_cases i <;> simp [affFunS2, sphS2, F0, idxA, idxB, mkE2, mul_div_mul_right _ _ hs]

lemma affChart1_sph {y : E2} (hy : y ∈ cylSet1) : affChart 1 (sphRP2 y) = F1 y := by
  have hs : Real.sin (y.ofLp 0) ≠ 0 := (sin_phi_pos hy.1).ne'
  change affFunS2 1 (sphS2 y) = F1 y
  ext i; fin_cases i <;> simp [affFunS2, sphS2, F1, idxA, idxB, mkE2, mul_div_mul_right _ _ hs]

lemma jac2_F0_det_ne {y : E2} (hy : y ∈ cylSet0) : (jac2 F0 y).det ≠ 0 := by
  have hs : Real.sin (y.ofLp 0) ≠ 0 := (sin_phi_pos hy.1).ne'
  have hc : Real.cos (y.ofLp 1) ≠ 0 := hy.2
  have h00 : jac2 F0 y 0 0 = 0 := by
    have hd : DifferentiableAt ℝ (fun z => (F0 z).ofLp 0) y :=
      (((contDiff_ofLp_apply 0).comp_contDiffOn contDiffOn_F0).contDiffAt
        (isOpen_cylSet0.mem_nhds hy)).differentiableAt (by simp)
    have hh := coordDeriv_hasDerivAt_zero (a := y.ofLp 0) (b := y.ofLp 1)
      (by rw [mkE2_eta]; exact hd)
    have hu := hh.unique (hasDerivAt_const (y.ofLp 0)
      (Real.sin (y.ofLp 1) / Real.cos (y.ofLp 1)))
    simpa only [jac2, mkE2_eta] using hu
  have h01 : jac2 F0 y 0 1 = 1 / Real.cos (y.ofLp 1) ^ 2 := by
    have hd : DifferentiableAt ℝ (fun z => (F0 z).ofLp 0) y :=
      (((contDiff_ofLp_apply 0).comp_contDiffOn contDiffOn_F0).contDiffAt
        (isOpen_cylSet0.mem_nhds hy)).differentiableAt (by simp)
    have hh := coordDeriv_hasDerivAt_one (a := y.ofLp 0) (b := y.ofLp 1) (by rw [mkE2_eta]; exact hd)
    have ht : HasDerivAt (fun s => Real.sin s / Real.cos s)
        (1 / Real.cos (y.ofLp 1) ^ 2) (y.ofLp 1) := by
      refine ((Real.hasDerivAt_sin (y.ofLp 1)).div (Real.hasDerivAt_cos (y.ofLp 1)) hc).congr_deriv ?_
      congr 1; nlinarith [Real.cos_sq_add_sin_sq (y.ofLp 1)]
    simpa only [jac2, mkE2_eta] using hh.unique ht
  have h10 : jac2 F0 y 1 0 = -1 / (Real.cos (y.ofLp 1) * Real.sin (y.ofLp 0) ^ 2) := by
    have hd : DifferentiableAt ℝ (fun z => (F0 z).ofLp 1) y :=
      (((contDiff_ofLp_apply 1).comp_contDiffOn contDiffOn_F0).contDiffAt
        (isOpen_cylSet0.mem_nhds hy)).differentiableAt (by simp)
    have hh := coordDeriv_hasDerivAt_zero (a := y.ofLp 0) (b := y.ofLp 1) (by rw [mkE2_eta]; exact hd)
    have ht : HasDerivAt (fun s => Real.cos s / (Real.cos (y.ofLp 1) * Real.sin s))
        (-1 / (Real.cos (y.ofLp 1) * Real.sin (y.ofLp 0) ^ 2)) (y.ofLp 0) := by
      refine ((Real.hasDerivAt_cos (y.ofLp 0)).div
        ((Real.hasDerivAt_sin (y.ofLp 0)).const_mul (Real.cos (y.ofLp 1)))
        (mul_ne_zero hc hs)).congr_deriv ?_
      have hcs := Real.cos_sq_add_sin_sq (y.ofLp 0)
      field_simp [hc, hs]; nlinarith
    simpa only [jac2, mkE2_eta] using hh.unique ht
  rw [Matrix.det_fin_two, h00, h01, h10, zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hc))
    (div_ne_zero (by norm_num) (mul_ne_zero hc (pow_ne_zero 2 hs)))

lemma jac2_F1_det_ne {y : E2} (hy : y ∈ cylSet1) : (jac2 F1 y).det ≠ 0 := by
  have hs : Real.sin (y.ofLp 0) ≠ 0 := (sin_phi_pos hy.1).ne'
  have hc : Real.sin (y.ofLp 1) ≠ 0 := hy.2
  have h00 : jac2 F1 y 0 0 = 0 := by
    have hd : DifferentiableAt ℝ (fun z => (F1 z).ofLp 0) y :=
      (((contDiff_ofLp_apply 0).comp_contDiffOn contDiffOn_F1).contDiffAt
        (isOpen_cylSet1.mem_nhds hy)).differentiableAt (by simp)
    have hh := coordDeriv_hasDerivAt_zero (a := y.ofLp 0) (b := y.ofLp 1) (by rw [mkE2_eta]; exact hd)
    have hu := hh.unique (hasDerivAt_const (y.ofLp 0)
      (Real.cos (y.ofLp 1) / Real.sin (y.ofLp 1)))
    simpa only [jac2, mkE2_eta] using hu
  have h01 : jac2 F1 y 0 1 = -1 / Real.sin (y.ofLp 1) ^ 2 := by
    have hd : DifferentiableAt ℝ (fun z => (F1 z).ofLp 0) y :=
      (((contDiff_ofLp_apply 0).comp_contDiffOn contDiffOn_F1).contDiffAt
        (isOpen_cylSet1.mem_nhds hy)).differentiableAt (by simp)
    have hh := coordDeriv_hasDerivAt_one (a := y.ofLp 0) (b := y.ofLp 1) (by rw [mkE2_eta]; exact hd)
    have ht : HasDerivAt (fun s => Real.cos s / Real.sin s)
        (-1 / Real.sin (y.ofLp 1) ^ 2) (y.ofLp 1) := by
      refine ((Real.hasDerivAt_cos (y.ofLp 1)).div (Real.hasDerivAt_sin (y.ofLp 1)) hc).congr_deriv ?_
      congr 1; nlinarith [Real.cos_sq_add_sin_sq (y.ofLp 1)]
    simpa only [jac2, mkE2_eta] using hh.unique ht
  have h10 : jac2 F1 y 1 0 = -1 / (Real.sin (y.ofLp 1) * Real.sin (y.ofLp 0) ^ 2) := by
    have hd : DifferentiableAt ℝ (fun z => (F1 z).ofLp 1) y :=
      (((contDiff_ofLp_apply 1).comp_contDiffOn contDiffOn_F1).contDiffAt
        (isOpen_cylSet1.mem_nhds hy)).differentiableAt (by simp)
    have hh := coordDeriv_hasDerivAt_zero (a := y.ofLp 0) (b := y.ofLp 1) (by rw [mkE2_eta]; exact hd)
    have ht : HasDerivAt (fun s => Real.cos s / (Real.sin (y.ofLp 1) * Real.sin s))
        (-1 / (Real.sin (y.ofLp 1) * Real.sin (y.ofLp 0) ^ 2)) (y.ofLp 0) := by
      refine ((Real.hasDerivAt_cos (y.ofLp 0)).div
        ((Real.hasDerivAt_sin (y.ofLp 0)).const_mul (Real.sin (y.ofLp 1)))
        (mul_ne_zero hc hs)).congr_deriv ?_
      have hcs := Real.cos_sq_add_sin_sq (y.ofLp 0)
      field_simp [hc, hs]; nlinarith
    simpa only [jac2, mkE2_eta] using hh.unique ht
  rw [Matrix.det_fin_two, h00, h01, h10, zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hc))
    (div_ne_zero (by norm_num) (mul_ne_zero hc (pow_ne_zero 2 hs)))

def pullMat (H : E2 → Matrix (Fin 2) (Fin 2) ℝ) (F : E2 → E2) (y : E2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∑ a : Fin 2, ∑ b : Fin 2, jac2 F y a i * jac2 F y b j * H (F y) a b

def cylMetric (g : SmoothRiemannianMetric 2 RP2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  @ite _ (Real.cos (y.ofLp 1) ≠ 0) (Classical.propDecidable _)
    (pullMat (metricMat g (affChart 0)) F0 y)
    (pullMat (metricMat g (affChart 1)) F1 y)

lemma pullMat_F0_eq_F1 (g : SmoothRiemannianMetric 2 RP2) {y : E2}
    (hy0 : y ∈ cylSet0) (hy1 : y ∈ cylSet1) :
    pullMat (metricMat g (affChart 0)) F0 y = pullMat (metricMat g (affChart 1)) F1 y := by
  have hF0_dom : F0 y ∈ transDom 0 1 := div_ne_zero hy1.2 hy0.2
  have hcomp : F1 =ᶠ[nhds y] (transMap 0 1 ∘ F0) := by
    refine Filter.eventually_of_mem
      ((isOpen_cylSet0.inter isOpen_cylSet1).mem_nhds ⟨hy0, hy1⟩) fun z ⟨hz0, hz1⟩ => ?_
    simp only [Function.comp_apply, ← affChart0_sph hz0, ← affChart1_sph hz1, ← transMap_eq,
      (affChart 0).left_inv (sphRP2_mem0 hz0)]
  have hjac : ∀ c i : Fin 2, jac2 F1 y c i =
      ∑ a : Fin 2, jac2 F0 y a i * jac2 (transMap 0 1) (F0 y) c a := fun c i => by
    have hdF0 : DifferentiableAt ℝ F0 y :=
      (contDiffOn_F0.contDiffAt (isOpen_cylSet0.mem_nhds hy0)).differentiableAt (by simp)
    have hdT : DifferentiableAt ℝ (fun w => (transMap 0 1 w).ofLp c) (F0 y) :=
      (((contDiff_ofLp_apply c).comp_contDiffOn (contDiffOn_transMap 0 1)).contDiffAt
        ((isOpen_transDom 0 1).mem_nhds hF0_dom)).differentiableAt (by simp)
    have hev : (fun z => (F1 z).ofLp c) =ᶠ[nhds y] fun z => (transMap 0 1 (F0 z)).ofLp c :=
      hcomp.mono fun z hz => congrArg (fun w : E2 => w.ofLp c) hz
    dsimp only [jac2]
    rw [coordDeriv_congr hev i, coordDeriv_comp hdT hdF0 i]
  have hTF : transMap 0 1 (F0 y) = F1 y := hcomp.self_of_nhds.symm
  ext i j; dsimp only [pullMat]
  simp_rw [metricMat_transition g 0 1 hF0_dom, hTF, hjac]
  simp only [Fin.sum_univ_two]; ring

lemma cylMetric_eq_F0 (g : SmoothRiemannianMetric 2 RP2) {y : E2} (hy : y ∈ cylSet0) :
    cylMetric g y = pullMat (metricMat g (affChart 0)) F0 y :=
  if_pos hy.2

lemma cylMetric_eq_F1 (g : SmoothRiemannianMetric 2 RP2) {y : E2} (hy : y ∈ cylSet1) :
    cylMetric g y = pullMat (metricMat g (affChart 1)) F1 y := by
  unfold cylMetric
  split_ifs with hc
  · exact pullMat_F0_eq_F1 g ⟨hy.1, hc⟩ hy
  · rfl

lemma cylMetric_isSmooth (g : SmoothRiemannianMetric 2 RP2) :
    IsSmoothMetric2D (cylMetric g) cylSet := by
  have hH0 := metricMat_isSmoothMetric2D g 0
  have hH1 := metricMat_isSmoothMetric2D g 1
  have hsm0 : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun y => cylMetric g y i j) cylSet0 := fun i j => by
    have hp : ContDiffOn ℝ ∞ (fun y => pullMat (metricMat g (affChart 0)) F0 y i j) cylSet0 :=
      ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((contDiffOn_coordDeriv isOpen_cylSet0
            ((contDiff_ofLp_apply a).comp_contDiffOn contDiffOn_F0) i).mul
          (contDiffOn_coordDeriv isOpen_cylSet0
            ((contDiff_ofLp_apply b).comp_contDiffOn contDiffOn_F0) j)).mul
          ((hH0.smooth a b).comp contDiffOn_F0 fun _ _ => Set.mem_univ _)
    exact hp.congr fun y hy => by rw [cylMetric_eq_F0 g hy]
  have hsm1 : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun y => cylMetric g y i j) cylSet1 := fun i j => by
    have hp : ContDiffOn ℝ ∞ (fun y => pullMat (metricMat g (affChart 1)) F1 y i j) cylSet1 :=
      ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((contDiffOn_coordDeriv isOpen_cylSet1
            ((contDiff_ofLp_apply a).comp_contDiffOn contDiffOn_F1) i).mul
          (contDiffOn_coordDeriv isOpen_cylSet1
            ((contDiff_ofLp_apply b).comp_contDiffOn contDiffOn_F1) j)).mul
          ((hH1.smooth a b).comp contDiffOn_F1 fun _ _ => Set.mem_univ _)
    exact hp.congr fun y hy => by rw [cylMetric_eq_F1 g hy]
  refine ⟨isOpen_cylSet, fun i j y hy => ?_, fun y hy i j => ?_, fun y hy v hv => ?_⟩
  · rcases cylSet_cover hy with h0 | h1
    · exact ((hsm0 i j).contDiffAt (isOpen_cylSet0.mem_nhds h0)).contDiffWithinAt
    · exact ((hsm1 i j).contDiffAt (isOpen_cylSet1.mem_nhds h1)).contDiffWithinAt
  · rcases cylSet_cover hy with h0 | h1
    · simp only [cylMetric_eq_F0 g h0, pullMat, Fin.sum_univ_two,
        hH0.symm (F0 y) (Set.mem_univ _) 1 0]; ring
    · simp only [cylMetric_eq_F1 g h1, pullMat, Fin.sum_univ_two,
        hH1.symm (F1 y) (Set.mem_univ _) 1 0]; ring
  · have hpos_patch : ∀ (F : E2 → E2) (m : Fin 3),
        (jac2 F y).det ≠ 0 →
        0 < ∑ i : Fin 2, ∑ j : Fin 2, v i * v j * pullMat (metricMat g (affChart m)) F y i j := by
      intro F m hJ
      let w : Fin 2 → ℝ := (jac2 F y).mulVec v
      have hw : w ≠ 0 := fun e => hv <| by
        have := congrArg (jac2 F y)⁻¹.mulVec e
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hJ), Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      have heq : (∑ i : Fin 2, ∑ j : Fin 2,
          v i * v j * pullMat (metricMat g (affChart m)) F y i j) =
          ∑ a : Fin 2, ∑ b : Fin 2, w a * w b * metricMat g (affChart m) (F y) a b := by
        simp only [pullMat, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [heq]; exact (metricMat_isSmoothMetric2D g m).pos (F y) (Set.mem_univ _) w hw
    rcases cylSet_cover hy with h0 | h1
    · rw [cylMetric_eq_F0 g h0]; exact hpos_patch F0 0 (jac2_F0_det_ne h0)
    · rw [cylMetric_eq_F1 g h1]; exact hpos_patch F1 1 (jac2_F1_det_ne h1)

lemma cylMetric_periodic (g : SmoothRiemannianMetric 2 RP2) (y : E2) :
    cylMetric g (mkE2 (y.ofLp 0) (y.ofLp 1 + 2 * Real.pi)) = cylMetric g y := by
  let shift : E2 → E2 := fun z => mkE2 (z.ofLp 0) (z.ofLp 1 + 2 * Real.pi)
  have hjac_shift : ∀ (F : E2 → E2), (∀ z, F (shift z) = F z) →
      ∀ z, jac2 F (shift z) = jac2 F z := fun F hper z => by
    ext a i; dsimp only [jac2, coordDeriv]
    have htr : HasFDerivAt shift (ContinuousLinearMap.id ℝ E2) z := by
      have h0 : HasFDerivAt (fun w : E2 => w + mkE2 0 (2 * Real.pi))
          (ContinuousLinearMap.id ℝ E2) z := (hasFDerivAt_id z).add_const _
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        ext k; fin_cases k <;> simp [shift, mkE2])
    by_cases hd : DifferentiableAt ℝ (fun w => (F w).ofLp a) (shift z)
    · have hcomp : ((fun w => (F w).ofLp a) ∘ shift) = fun w => (F w).ofLp a := funext fun w =>
        congrArg (fun u : E2 => u.ofLp a) (hper w)
      have hcf := (hd.hasFDerivAt.comp z htr).fderiv
      rw [ContinuousLinearMap.comp_id] at hcf
      rw [← hcf, hcomp]
    · have hnd : ¬ DifferentiableAt ℝ (fun w => (F w).ofLp a) z := fun hdz => hd <| by
        let unshift : E2 → E2 := fun w => mkE2 (w.ofLp 0) (w.ofLp 1 - 2 * Real.pi)
        have hu : DifferentiableAt ℝ unshift (shift z) :=
          (contDiff_mkE2 (contDiff_ofLp_apply 0)
            ((contDiff_ofLp_apply 1).sub contDiff_const)).differentiable (by simp) _
        have hzu : unshift (shift z) = z := by ext k; fin_cases k <;> simp [shift, unshift, mkE2]
        have heq : (fun w => (F w).ofLp a) = fun w => (F (unshift w)).ofLp a := funext fun w => by
          have : shift (unshift w) = w := by ext k; fin_cases k <;> simp [shift, unshift, mkE2]
          exact congrArg (fun u : E2 => u.ofLp a) ((hper (unshift w)).symm ▸ by rw [this])
        rw [heq]; exact (hzu.symm ▸ hdz).comp (shift z) hu
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
  have hF0p : ∀ z, F0 (shift z) = F0 z := fun z => by
    simp [F0, shift, mkE2_apply_zero, mkE2_apply_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hF1p : ∀ z, F1 (shift z) = F1 z := fun z => by
    simp [F1, shift, mkE2_apply_zero, mkE2_apply_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hp0 : pullMat (metricMat g (affChart 0)) F0 (shift y) =
      pullMat (metricMat g (affChart 0)) F0 y := by
    ext i j; simp only [pullMat, hjac_shift F0 hF0p, hF0p]
  have hp1 : pullMat (metricMat g (affChart 1)) F1 (shift y) =
      pullMat (metricMat g (affChart 1)) F1 y := by
    ext i j; simp only [pullMat, hjac_shift F1 hF1p, hF1p]
  by_cases hc : Real.cos (y.ofLp 1) ≠ 0
  · have hc' : Real.cos ((shift y).ofLp 1) ≠ 0 := by
      dsimp [shift, mkE2]; rwa [Real.cos_add_two_pi]
    calc cylMetric g (shift y) = pullMat (metricMat g (affChart 0)) F0 (shift y) := if_pos hc'
      _ = pullMat (metricMat g (affChart 0)) F0 y := hp0
      _ = cylMetric g y := (if_pos hc).symm
  · have hc' : ¬ Real.cos ((shift y).ofLp 1) ≠ 0 := by
      dsimp [shift, mkE2]; rwa [Real.cos_add_two_pi]
    calc cylMetric g (shift y) = pullMat (metricMat g (affChart 1)) F1 (shift y) := if_neg hc'
      _ = pullMat (metricMat g (affChart 1)) F1 y := hp1
      _ = cylMetric g y := (if_neg hc).symm

lemma omegaPhi_periodic (g : SmoothRiemannianMetric 2 RP2) (φ θ : ℝ) :
    omegaPhi (cylMetric g) (mkE2 φ (θ + 2 * Real.pi)) = omegaPhi (cylMetric g) (mkE2 φ θ) := by
  let shift : E2 → E2 := fun z => mkE2 (z.ofLp 0) (z.ofLp 1 + 2 * Real.pi)
  have hG : ∀ z, cylMetric g (shift z) = cylMetric g z := cylMetric_periodic g
  have hcd : ∀ (i j k : Fin 2) (z : E2),
      coordDeriv (fun w => cylMetric g w i j) k (shift z) =
        coordDeriv (fun w => cylMetric g w i j) k z := by
    intro i j k z
    have htr : HasFDerivAt shift (ContinuousLinearMap.id ℝ E2) z :=
      ((hasFDerivAt_id z).add_const (mkE2 0 (2 * Real.pi))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by ext c; fin_cases c <;> simp [shift, mkE2])
    have heq : (fun w => cylMetric g (shift w) i j) = fun w => cylMetric g w i j :=
      funext fun w => by rw [hG w]
    by_cases hd : DifferentiableAt ℝ (fun w => cylMetric g w i j) (shift z)
    · have hcf := (hd.hasFDerivAt.comp z htr).fderiv
      rw [ContinuousLinearMap.comp_id] at hcf
      change fderiv ℝ (fun w => cylMetric g w i j) (shift z) _ = _
      rw [← hcf]
      exact congrArg (fun L : E2 →L[ℝ] ℝ => L _) (congrArg (fun fn => fderiv ℝ fn z) heq)
    · have hnd : ¬ DifferentiableAt ℝ (fun w => cylMetric g w i j) z := fun hdz => hd <| by
        let unshift : E2 → E2 := fun w => mkE2 (w.ofLp 0) (w.ofLp 1 - 2 * Real.pi)
        have hu : DifferentiableAt ℝ unshift (shift z) :=
          (contDiff_mkE2 (contDiff_ofLp_apply 0)
            ((contDiff_ofLp_apply 1).sub contDiff_const)).differentiable (by simp) _
        have hzu : unshift (shift z) = z := by ext c; fin_cases c <;> simp [shift, unshift, mkE2]
        have heq2 : (fun w => cylMetric g w i j) = fun w => cylMetric g (unshift w) i j :=
          funext fun w => by
            have hs : shift (unshift w) = w := by ext c; fin_cases c <;> simp [shift, unshift, mkE2]
            rw [← hG (unshift w), hs]
        rw [heq2]; exact (hzu.symm ▸ hdz).comp (shift z) hu
      simp only [coordDeriv, fderiv_zero_of_not_differentiableAt hd,
        fderiv_zero_of_not_differentiableAt hnd]
  change omegaPhi (cylMetric g) (shift (mkE2 φ θ)) = omegaPhi (cylMetric g) (mkE2 φ θ)
  simp only [omegaPhi, det2, chr2, hG, hcd]

lemma cylMetric_riemLow_pos (g : SmoothRiemannianMetric 2 RP2)
    (hpos : HasPositiveSectionalCurvature g) {y : E2} (hy : y ∈ cylSet) :
    0 < riemLow2 (cylMetric g) y 0 1 1 0 := by
  have hG := cylMetric_isSmooth g
  have hpatch : ∀ (V : Set E2) (hV : IsOpen V) (hsub : V ⊆ cylSet) (F : E2 → E2) (m : Fin 3),
      ContDiffOn ℝ ∞ F V →
      (∀ z ∈ V, cylMetric g z = pullMat (metricMat g (affChart m)) F z) →
      y ∈ V → (jac2 F y).det ≠ 0 →
      sphRP2 y ∈ (affChart m).source → affChart m (sphRP2 y) = F y →
      0 < riemLow2 (cylMetric g) y 0 1 1 0 := by
    intro V hV hsub F m hF hpull hyV hJ hsrc hFeq
    have hGV : IsSmoothMetric2D (cylMetric g) V :=
      ⟨hV, fun i j => (hG.smooth i j).mono hsub, fun z hz => hG.symm z (hsub hz),
       fun z hz => hG.pos z (hsub hz)⟩
    have hH := metricMat_isSmoothMetric2D g m
    rw [pullback_riemLow2_0110 hGV hH hF (fun _ _ => Set.mem_univ _)
      (fun z hz i j => by rw [hpull z hz]; rfl) hyV hJ]
    let v : Fin 2 → ℝ := fun a => jac2 F y a 0
    let w : Fin 2 → ℝ := fun a => jac2 F y a 1
    have hli : LinearIndependent ℝ ![v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hJc : (jac2 F y).mulVec c = 0 := by
        ext a; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, w, mul_comm] using
          congrFun hc a
      have hc0 : c = 0 := by
        have := congrArg (jac2 F y)⁻¹.mulVec hJc
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hJ), Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      exact fun i => congrFun hc0 i
    have hsect := hpos (affChart m) ⟨m, rfl⟩ (sphRP2 y) hsrc v w hli
    rw [hFeq] at hsect
    unfold sectionalCurvatureCoord at hsect
    have hden_eq : ((∑ i : Fin 2, ∑ j : Fin 2, v i * v j * metricMat g (affChart m) (F y) i j) *
          (∑ i : Fin 2, ∑ j : Fin 2, w i * w j * metricMat g (affChart m) (F y) i j) -
        (∑ i : Fin 2, ∑ j : Fin 2, v i * w j * metricMat g (affChart m) (F y) i j) ^ 2) =
        det2 (cylMetric g) y := by
      simp only [det2, hpull y hyV, pullMat, v, w, Fin.sum_univ_two,
        hH.symm (F y) (Set.mem_univ _) 1 0]; ring
    rw [hden_eq] at hsect
    have hnum_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ p : Fin 2,
        v i * w j * w k * v p * riemannLower g (affChart m) (F y) i j k p :=
      (div_pos_iff_of_pos_right (hG.det_pos hy)).mp hsect
    exact hnum_pos
  rcases cylSet_cover hy with h0 | h1
  · exact hpatch cylSet0 isOpen_cylSet0 (fun _ h => h.1) F0 0 contDiffOn_F0
      (fun _ hz => cylMetric_eq_F0 g hz) h0 (jac2_F0_det_ne h0) (sphRP2_mem0 h0) (affChart0_sph h0)
  · exact hpatch cylSet1 isOpen_cylSet1 (fun _ h => h.1) F1 1 contDiffOn_F1
      (fun _ hz => cylMetric_eq_F1 g hz) h1 (jac2_F1_det_ne h1) (sphRP2_mem1 h1) (affChart1_sph h1)

lemma sphRP2_pi_div_six (θ : ℝ) : sphRP2 (mkE2 (Real.pi / 6) θ) = latCurve θ := by
  rw [latCurve_eq_proj]
  dsimp [sphRP2, sphS2]
  apply projRP2_eq_iff.mpr; left
  ext i; fin_cases i <;>
    simp [mkE2_apply_zero, mkE2_apply_one, Real.sin_pi_div_six, Real.cos_pi_div_six, mul_comm]

lemma sphRP2_five_pi_div_six (θ : ℝ) :
    sphRP2 (mkE2 (5 * Real.pi / 6) θ) = latCurve (θ + Real.pi) := by
  rw [latCurve_eq_proj]
  dsimp [sphRP2, sphS2]
  have hs : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hc : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  apply projRP2_eq_iff.mpr; right
  ext i; fin_cases i <;> dsimp [mkE2] <;>
    simp only [hs, hc, Real.cos_add_pi, Real.sin_add_pi] <;> ring

lemma omegaTheta_boundary_zero (g : SmoothRiemannianMetric 2 RP2)
    (hgeo : IsGeodesicUpToReparam g latCurve) :
    (∀ θ : ℝ, omegaTheta (cylMetric g) (mkE2 (Real.pi / 6) θ) = 0) ∧
    (∀ θ : ℝ, omegaTheta (cylMetric g) (mkE2 (5 * Real.pi / 6) θ) = 0) := by
  obtain ⟨τ, hτ, hsurj, hdτ, _, hgeoeq⟩ := hgeo
  have hG := cylMetric_isSmooth g
  have hvanish : ∀ (φ₀ : ℝ) (hφ : 0 < φ₀ ∧ φ₀ < Real.pi) (σ : ℝ → ℝ),
      ContDiff ℝ ∞ σ → Function.Surjective σ → (∀ s, deriv σ s ≠ 0) →
      (∀ r, sphRP2 (mkE2 φ₀ (σ r)) = latCurve (τ r)) →
      ∀ θ : ℝ, omegaTheta (cylMetric g) (mkE2 φ₀ θ) = 0 := by
    intro φ₀ hφ σ hσ hσ_surj hdσ hcurve θ
    obtain ⟨s, rfl⟩ := hσ_surj θ
    have hy : mkE2 φ₀ (σ s) ∈ cylSet := hφ
    suffices hchr : chr2 (cylMetric g) (mkE2 φ₀ (σ s)) 0 1 1 = 0 by
      simp [omegaTheta, hchr]
    rcases cylSet_cover hy with h0 | h1
    · have hGV : IsSmoothMetric2D (cylMetric g) cylSet0 :=
        ⟨isOpen_cylSet0, fun i j => (hG.smooth i j).mono fun _ h => h.1,
         fun z hz => hG.symm z hz.1, fun z hz => hG.pos z hz.1⟩
      have hev : ∀ᶠ r in nhds s, mkE2 φ₀ (σ r) ∈ cylSet0 :=
        (contDiff_mkE2 contDiff_const hσ).continuous.continuousAt.preimage_mem_nhds
          (isOpen_cylSet0.mem_nhds h0)
      have hfeq : ∀ a : Fin 2,
          (fun r => (F0 (mkE2 φ₀ (σ r))).ofLp a) =ᶠ[nhds s]
            fun r => (affChart 0 (latCurve (τ r))).ofLp a := fun a =>
        hev.mono fun r hr => congrArg (fun u : E2 => u.ofLp a)
          ((affChart0_sph hr).symm.trans (congrArg (affChart 0) (hcurve r)))
      refine pullback_geodesic_chr011 hGV (metricMat_isSmoothMetric2D g 0) contDiffOn_F0
        (fun _ _ => Set.mem_univ _) (fun z hz i j => by rw [cylMetric_eq_F0 g hz]; rfl)
        hσ h0 (jac2_F0_det_ne h0) (hdσ s) fun a => ?_
      have hda : deriv (fun t => deriv (fun r => (F0 (mkE2 φ₀ (σ r))).ofLp a) t) s =
          deriv (fun t => deriv (fun r => (affChart 0 (latCurve (τ r))).ofLp a) t) s :=
        Filter.EventuallyEq.deriv_eq ((hfeq a).eventuallyEq_nhds.mono fun t ht => ht.deriv_eq)
      have hv : ∀ b : Fin 2, deriv (fun r => (F0 (mkE2 φ₀ (σ r))).ofLp b) s =
          deriv (fun r => (affChart 0 (latCurve (τ r))).ofLp b) s :=
        fun b => (hfeq b).deriv_eq
      have hsrc : latCurve (τ s) ∈ (affChart 0).source := hcurve s ▸ sphRP2_mem0 h0
      have hpt : F0 (mkE2 φ₀ (σ s)) = affChart 0 (latCurve (τ s)) :=
        (affChart0_sph h0).symm.trans (congrArg (affChart 0) (hcurve s))
      simp only [Fin.sum_univ_two, hda, hv 0, hv 1, hpt]
      have hg0 := hgeoeq (affChart 0) ⟨0, rfl⟩ s hsrc a
      simp only [Function.comp_apply, Fin.sum_univ_two] at hg0
      exact hg0
    · have hGV : IsSmoothMetric2D (cylMetric g) cylSet1 :=
        ⟨isOpen_cylSet1, fun i j => (hG.smooth i j).mono fun _ h => h.1,
         fun z hz => hG.symm z hz.1, fun z hz => hG.pos z hz.1⟩
      have hev : ∀ᶠ r in nhds s, mkE2 φ₀ (σ r) ∈ cylSet1 :=
        (contDiff_mkE2 contDiff_const hσ).continuous.continuousAt.preimage_mem_nhds
          (isOpen_cylSet1.mem_nhds h1)
      have hfeq : ∀ a : Fin 2,
          (fun r => (F1 (mkE2 φ₀ (σ r))).ofLp a) =ᶠ[nhds s]
            fun r => (affChart 1 (latCurve (τ r))).ofLp a := fun a =>
        hev.mono fun r hr => congrArg (fun u : E2 => u.ofLp a)
          ((affChart1_sph hr).symm.trans (congrArg (affChart 1) (hcurve r)))
      refine pullback_geodesic_chr011 hGV (metricMat_isSmoothMetric2D g 1) contDiffOn_F1
        (fun _ _ => Set.mem_univ _) (fun z hz i j => by rw [cylMetric_eq_F1 g hz]; rfl)
        hσ h1 (jac2_F1_det_ne h1) (hdσ s) fun a => ?_
      have hda : deriv (fun t => deriv (fun r => (F1 (mkE2 φ₀ (σ r))).ofLp a) t) s =
          deriv (fun t => deriv (fun r => (affChart 1 (latCurve (τ r))).ofLp a) t) s :=
        Filter.EventuallyEq.deriv_eq ((hfeq a).eventuallyEq_nhds.mono fun t ht => ht.deriv_eq)
      have hv : ∀ b : Fin 2, deriv (fun r => (F1 (mkE2 φ₀ (σ r))).ofLp b) s =
          deriv (fun r => (affChart 1 (latCurve (τ r))).ofLp b) s :=
        fun b => (hfeq b).deriv_eq
      have hsrc : latCurve (τ s) ∈ (affChart 1).source := hcurve s ▸ sphRP2_mem1 h1
      have hpt : F1 (mkE2 φ₀ (σ s)) = affChart 1 (latCurve (τ s)) :=
        (affChart1_sph h1).symm.trans (congrArg (affChart 1) (hcurve s))
      simp only [Fin.sum_univ_two, hda, hv 0, hv 1, hpt]
      have hg1 := hgeoeq (affChart 1) ⟨1, rfl⟩ s hsrc a
      simp only [Function.comp_apply, Fin.sum_univ_two] at hg1
      exact hg1
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨hvanish (Real.pi / 6) ⟨by linarith, by linarith⟩ τ hτ hsurj hdτ
      fun r => sphRP2_pi_div_six (τ r),
    hvanish (5 * Real.pi / 6) ⟨by linarith, by linarith⟩ (fun r => τ r - Real.pi)
      (hτ.sub contDiff_const)
      (fun θ => by obtain ⟨s, hs⟩ := hsurj (θ + Real.pi); exact ⟨s, by linarith⟩)
      (fun s => by rw [deriv_sub_const]; exact hdτ s)
      fun r => by rw [sphRP2_five_pi_div_six, sub_add_cancel]⟩

/-- No smooth Riemannian metric of positive sectional curvature on `ℝP²` realizes `latCurve` as a
geodesic (even up to arbitrary smooth regular reparametrization). -/
theorem no_positively_curved_metric_realizes_latCurve :
    ¬ ∃ g : SmoothRiemannianMetric 2 RP2,
        HasPositiveSectionalCurvature g ∧ IsGeodesicUpToReparam g latCurve := by
  rintro ⟨g, hpos, hgeo⟩
  have hG := cylMetric_isSmooth g
  obtain ⟨hb1, hb2⟩ := omegaTheta_boundary_zero g hgeo
  let a : ℝ := Real.pi / 6
  let b : ℝ := 5 * Real.pi / 6
  let T : ℝ := 2 * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : a < b := by dsimp [a, b]; linarith
  have h0T : (0 : ℝ) < T := by dsimp [T]; linarith
  have hmem : ∀ φ ∈ Set.Icc a b, ∀ θ : ℝ, mkE2 φ θ ∈ cylSet := fun φ hφ _ =>
    ⟨by change 0 < φ; dsimp [a] at hφ; linarith [hφ.1],
     by change φ < Real.pi; dsimp [b] at hφ; linarith [hφ.2]⟩
  let dθ : ℝ × ℝ → ℝ := fun p => coordDeriv (omegaTheta (cylMetric g)) 0 (mkE2 p.1 p.2)
  let dφ : ℝ × ℝ → ℝ := fun p => coordDeriv (omegaPhi (cylMetric g)) 1 (mkE2 p.1 p.2)
  let Kvol : ℝ × ℝ → ℝ := fun p =>
    riemLow2 (cylMetric g) (mkE2 p.1 p.2) 0 1 1 0 /
      Real.sqrt (det2 (cylMetric g) (mkE2 p.1 p.2))
  have hpair_c : Continuous (fun p : ℝ × ℝ => mkE2 p.1 p.2) :=
    (contDiff_mkE2 contDiff_fst contDiff_snd).continuous
  have hdθ_cont : ContinuousOn dθ (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (contDiffOn_coordDeriv isOpen_cylSet hG.smooth_omegaTheta 0).continuousOn.comp
      hpair_c.continuousOn fun p hp => hmem p.1 hp.1 p.2
  have hdφ_cont : ContinuousOn dφ (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (contDiffOn_coordDeriv isOpen_cylSet hG.smooth_omegaPhi 1).continuousOn.comp
      hpair_c.continuousOn fun p hp => hmem p.1 hp.1 p.2
  have hrect_eq : ∀ φ ∈ Set.Icc a b, ∀ θ ∈ Set.Icc (0 : ℝ) T,
      Kvol (φ, θ) = dθ (φ, θ) - dφ (φ, θ) :=
    fun φ hφ θ _ => (hG.liouville_gauss (hmem φ hφ θ)).symm
  have hK_cont : ContinuousOn Kvol (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (hdθ_cont.sub hdφ_cont).congr fun p hp => hrect_eq p.1 hp.1 p.2 hp.2
  have hK_pos : ∀ φ ∈ Set.Icc a b, ∀ θ ∈ Set.Icc (0 : ℝ) T, 0 < Kvol (φ, θ) :=
    fun φ hφ θ _ => div_pos (cylMetric_riemLow_pos g hpos (hmem φ hφ θ))
      (Real.sqrt_pos.mpr (hG.det_pos (hmem φ hφ θ)))
  -- Integral of `dφ` over `θ ∈ [0, 2π]` vanishes by `2π`-periodicity of `omegaPhi`.
  have hint_dφ : ∀ φ ∈ Set.Icc a b, (∫ θ in (0 : ℝ)..T, dφ (φ, θ)) = 0 := by
    intro φ hφ
    have hhd : ∀ θ ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s => omegaPhi (cylMetric g) (mkE2 φ s)) (dφ (φ, θ)) θ := fun θ _ =>
      coordDeriv_hasDerivAt_one
        ((hG.smooth_omegaPhi.contDiffAt
          (isOpen_cylSet.mem_nhds (hmem φ hφ θ))).differentiableAt (by simp))
    have hi : IntervalIntegrable (fun θ => dφ (φ, θ)) volume 0 T :=
      (hdφ_cont.comp (Continuous.prodMk_right φ).continuousOn
        (fun θ hθ => ⟨hφ, hθ⟩)).intervalIntegrable_of_Icc h0T.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hi]
    have hp := omegaPhi_periodic g φ 0; rw [zero_add] at hp
    dsimp [T]; rw [hp, sub_self]
  -- Integral of `dθ` over `φ ∈ [π/6, 5π/6]` vanishes by the geodesic boundary conditions.
  have hint_dθ : ∀ θ ∈ Set.Icc (0 : ℝ) T, (∫ φ in a..b, dθ (φ, θ)) = 0 := by
    intro θ _
    have hhd : ∀ φ ∈ Set.uIcc a b,
        HasDerivAt (fun s => omegaTheta (cylMetric g) (mkE2 s θ)) (dθ (φ, θ)) φ := fun φ hφ => by
      rw [Set.uIcc_of_le hab.le] at hφ
      exact coordDeriv_hasDerivAt_zero
        ((hG.smooth_omegaTheta.contDiffAt
          (isOpen_cylSet.mem_nhds (hmem φ hφ θ))).differentiableAt (by simp))
    have hi : IntervalIntegrable (fun φ => dθ (φ, θ)) volume a b :=
      (hdθ_cont.comp (Continuous.prodMk_left θ).continuousOn
        (fun φ hφ => ⟨hφ, ‹θ ∈ Set.Icc 0 T›⟩)).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hi, hb2 θ, hb1 θ, sub_self]
  -- Swap the iterated integral of `dθ` via Fubini on the compact rectangle `[a, b] × [0, T]`.
  have hswap : (∫ φ in a..b, ∫ θ in (0 : ℝ)..T, dθ (φ, θ)) =
      ∫ θ in (0 : ℝ)..T, ∫ φ in a..b, dθ (φ, θ) := by
    have hbox' : Set.Ioc a b ×ˢ Set.Ioc 0 T ⊆ Set.Icc a b ×ˢ Set.Icc 0 T :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hint_prod : Integrable dθ
        ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hdθ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hbox'
    simp only [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le h0T.le]
    exact MeasureTheory.integral_integral_swap hint_prod
  have htotal_zero : (∫ φ in a..b, ∫ θ in (0 : ℝ)..T, Kvol (φ, θ)) = 0 := by
    have hinner : ∀ φ ∈ Set.Icc a b,
        (∫ θ in (0 : ℝ)..T, Kvol (φ, θ)) = ∫ θ in (0 : ℝ)..T, dθ (φ, θ) := fun φ hφ => by
      have hi1 : IntervalIntegrable (fun θ => dθ (φ, θ)) volume 0 T :=
        (hdθ_cont.comp (Continuous.prodMk_right φ).continuousOn
          (fun θ hθ => ⟨hφ, hθ⟩)).intervalIntegrable_of_Icc h0T.le
      have hi2 : IntervalIntegrable (fun θ => dφ (φ, θ)) volume 0 T :=
        (hdφ_cont.comp (Continuous.prodMk_right φ).continuousOn
          (fun θ hθ => ⟨hφ, hθ⟩)).intervalIntegrable_of_Icc h0T.le
      have hcongr : (∫ θ in (0 : ℝ)..T, Kvol (φ, θ)) =
          ∫ θ in (0 : ℝ)..T, (dθ (φ, θ) - dφ (φ, θ)) :=
        intervalIntegral.integral_congr fun θ hθ => by
          rw [Set.uIcc_of_le h0T.le] at hθ; exact hrect_eq φ hφ θ hθ
      rw [hcongr, intervalIntegral.integral_sub hi1 hi2, hint_dφ φ hφ, sub_zero]
    have houter : (∫ φ in a..b, ∫ θ in (0 : ℝ)..T, Kvol (φ, θ)) =
        ∫ φ in a..b, ∫ θ in (0 : ℝ)..T, dθ (φ, θ) :=
      intervalIntegral.integral_congr fun φ hφ => by
        rw [Set.uIcc_of_le hab.le] at hφ; exact hinner φ hφ
    rw [houter, hswap]
    have hz : (∫ θ in (0 : ℝ)..T, ∫ φ in a..b, dθ (φ, θ)) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le h0T.le] at hθ; exact hint_dθ θ hθ
    rw [hz, intervalIntegral.integral_zero]
  -- Yet `Kvol > 0` is continuous on the compact rectangle `[a, b] × [0, T]`, so has a positive min.
  have hne_rect : (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T).Nonempty :=
    ⟨(a, 0), Set.left_mem_Icc.mpr hab.le, Set.left_mem_Icc.mpr h0T.le⟩
  obtain ⟨p₀, hp₀, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne_rect hK_cont
  set m₀ : ℝ := Kvol p₀
  have hm₀ : 0 < m₀ := hK_pos p₀.1 hp₀.1 p₀.2 hp₀.2
  have hinner_ge : ∀ φ ∈ Set.Icc a b, m₀ * T ≤ ∫ θ in (0 : ℝ)..T, Kvol (φ, θ) := fun φ hφ => by
    have hiK : IntervalIntegrable (fun θ => Kvol (φ, θ)) volume 0 T :=
      (hK_cont.comp (Continuous.prodMk_right φ).continuousOn
        (fun θ hθ => ⟨hφ, hθ⟩)).intervalIntegrable_of_Icc h0T.le
    calc m₀ * T = ∫ _ in (0 : ℝ)..T, m₀ := by simp [intervalIntegral.integral_const, mul_comm]
      _ ≤ ∫ θ in (0 : ℝ)..T, Kvol (φ, θ) :=
        intervalIntegral.integral_mono_on h0T.le intervalIntegrable_const hiK
          fun θ hθ => hmin ⟨hφ, hθ⟩
  have houter_int : IntervalIntegrable (fun φ => ∫ θ in (0 : ℝ)..T, Kvol (φ, θ)) volume a b := by
    have hcont_in : ContinuousOn (fun φ => ∫ θ in (0 : ℝ)..T, Kvol (φ, θ)) (Set.Icc a b) := by
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_cont
      rw [Metric.uniformContinuousOn_iff] at huc
      intro φ₀ hφ₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := huc (ε / (2 * T)) (div_pos hε (by positivity))
      refine ⟨δ, hδ, fun φ hφ hdist => ?_⟩
      have hi1 : IntervalIntegrable (fun θ => Kvol (φ, θ)) volume 0 T :=
        (hK_cont.comp (Continuous.prodMk_right φ).continuousOn
          (fun θ hθ => ⟨hφ, hθ⟩)).intervalIntegrable_of_Icc h0T.le
      have hi0 : IntervalIntegrable (fun θ => Kvol (φ₀, θ)) volume 0 T :=
        (hK_cont.comp (Continuous.prodMk_right φ₀).continuousOn
          (fun θ hθ => ⟨hφ₀, hθ⟩)).intervalIntegrable_of_Icc h0T.le
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi0]
      have hle : ‖∫ θ in (0 : ℝ)..T, (Kvol (φ, θ) - Kvol (φ₀, θ))‖ ≤ (ε / (2 * T)) * |T - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => by
          rw [Set.uIoc_of_le h0T.le] at hθ
          have hθ' : θ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hθ
          have hc := hclose (φ, θ) ⟨hφ, hθ'⟩ (φ₀, θ) ⟨hφ₀, hθ'⟩
            (by rw [Prod.dist_eq, dist_self]; exact max_lt hdist hδ)
          rw [Real.dist_eq] at hc; exact hc.le
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos h0T] at hle
      have hsimp : ε / (2 * T) * T = ε / 2 := by field_simp [h0T.ne']
      rw [hsimp] at hle; linarith
    exact hcont_in.intervalIntegrable_of_Icc hab.le
  have htotal_ge : (m₀ * T) * (b - a) ≤ ∫ φ in a..b, ∫ θ in (0 : ℝ)..T, Kvol (φ, θ) := by
    calc (m₀ * T) * (b - a) = ∫ _ in a..b, m₀ * T := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ φ in a..b, ∫ θ in (0 : ℝ)..T, Kvol (φ, θ) :=
        intervalIntegral.integral_mono_on hab.le intervalIntegrable_const houter_int hinner_ge
  have hpos_tot : 0 < (m₀ * T) * (b - a) := mul_pos (mul_pos hm₀ h0T) (sub_pos.mpr hab)
  linarith

/-! ### Section 5: Universe-polymorphic lifting of `ℝP²` to every `Type u` -/

section ULiftRP2

universe u

abbrev RP2U : Type u := ULift.{u} RP2

def uliftHomeo : RP2U.{u} ≃ₜ RP2 := Homeomorph.ulift

def affChartU (m : Fin 3) : OpenPartialHomeomorph RP2U.{u} E2 :=
  uliftHomeo.toOpenPartialHomeomorph ≫ₕ affChart m

instance : T2Space RP2U.{u} := uliftHomeo.symm.t2Space
instance : SecondCountableTopology RP2U.{u} := uliftHomeo.isInducing.secondCountableTopology
instance : ConnectedSpace RP2U.{u} :=
  uliftHomeo.symm.surjective.connectedSpace uliftHomeo.symm.continuous

instance : ChartedSpace E2 RP2U.{u} where
  atlas := Set.range affChartU.{u}
  chartAt p := by
    classical
    exact if p.down ∈ affSource 0 then affChartU.{u} 0
      else if p.down ∈ affSource 1 then affChartU.{u} 1
      else affChartU.{u} 2
  mem_chart_source p := by
    classical
    split_ifs with h0 h1
    · exact ⟨Set.mem_univ p, h0⟩
    · exact ⟨Set.mem_univ p, h1⟩
    · exact ⟨Set.mem_univ p, ((affSource_cover p.down).resolve_left h0).resolve_left h1⟩
  chart_mem_atlas p := by
    classical
    split_ifs <;> exact ⟨_, rfl⟩

lemma chartAt_rp2U (p : RP2U.{u}) :
    chartAt E2 p = uliftHomeo.toOpenPartialHomeomorph ≫ₕ chartAt E2 p.down := by
  classical
  change (if p.down ∈ affSource 0 then affChartU.{u} 0
    else if p.down ∈ affSource 1 then affChartU.{u} 1 else affChartU.{u} 2) =
    uliftHomeo.toOpenPartialHomeomorph ≫ₕ
      (if p.down ∈ affSource 0 then affChart 0
       else if p.down ∈ affSource 1 then affChart 1 else affChart 2)
  split_ifs <;> rfl

lemma symm_trans_affChartU (m₁ m₂ : Fin 3) :
    (affChartU.{u} m₁).symm ≫ₕ affChartU.{u} m₂ = (affChart m₁).symm ≫ₕ affChart m₂ := by
  apply OpenPartialHomeomorph.ext
  · intro u; rfl
  · intro u; rfl
  · ext u; simp [affChartU, uliftHomeo]

instance : IsManifold (𝓡 2) ∞ RP2U.{u} := by
  refine isManifold_of_contDiffOn (𝓡 2) ∞ RP2U.{u} ?_
  rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩ u hu
  rw [symm_trans_affChartU] at hu ⊢
  rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
  have hmem : u ∈ transDom m₁ m₂ := by rw [← symm_trans_source_eq m₁ m₂]; exact hu.1
  exact (((contDiffOn_transMap m₁ m₂).congr fun z _ => transMap_eq m₁ m₂ z) u hmem).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds ((isOpen_transDom m₁ m₂).mem_nhds hmem))

lemma contMDiff_up : ContMDiff (𝓡 2) (𝓡 2) ∞ (ULift.up : RP2 → RP2U.{u}) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_uliftUp.continuousAt, ?_⟩
  have hfn : (extChartAt (𝓡 2) (ULift.up x)) ∘ ULift.up ∘ (extChartAt (𝓡 2) x).symm = id := by
    funext z
    obtain ⟨m, hm, _⟩ := chartAt_eq_some_affChart x
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, chartAt_rp2U, hm]
    exact (affChart m).right_inv (Set.mem_univ z)
  rw [hfn]; exact contDiffWithinAt_id

lemma contMDiff_down : ContMDiff (𝓡 2) (𝓡 2) ∞ (ULift.down : RP2U.{u} → RP2) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_uliftDown.continuousAt, ?_⟩
  have hfn : (extChartAt (𝓡 2) p.down) ∘ ULift.down ∘ (extChartAt (𝓡 2) p).symm = id := by
    funext z
    obtain ⟨m, hm, _⟩ := chartAt_eq_some_affChart p.down
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, chartAt_rp2U, hm]
    exact (affChart m).right_inv (Set.mem_univ z)
  rw [hfn]; exact contDiffWithinAt_id

lemma mfderiv_affChartU_symm_eq (m : Fin 3) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (affChartU.{u} m).symm y : E2 →L[ℝ] E2) =
      (mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y : E2 →L[ℝ] E2) := by
  have hmdU : MDifferentiableAt (𝓡 2) (𝓡 2) (affChartU.{u} m).symm y :=
    mdifferentiableAt_atlas_symm (I := 𝓡 2)
      (show affChartU.{u} m ∈ atlas E2 RP2U.{u} from ⟨m, rfl⟩)
      (by change y ∈ Set.univ ∧ _; exact ⟨Set.mem_univ y, Set.mem_univ y⟩)
  have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) (affChart m).symm y :=
    mdifferentiableAt_atlas_symm (I := 𝓡 2)
      (show affChart m ∈ atlas E2 RP2 from ⟨m, rfl⟩) (Set.mem_univ y)
  simp only [mfderiv, hmdU, hmd, ↓reduceIte]
  have hfn : writtenInExtChartAt (𝓡 2) (𝓡 2) y (affChartU.{u} m).symm =
      writtenInExtChartAt (𝓡 2) (𝓡 2) y (affChart m).symm := by
    funext z; simp [writtenInExtChartAt, extChartAt, chartAt_rp2U, affChartU, uliftHomeo]; rfl
  rw [hfn]

def roundMetricU : SmoothRiemannianMetric 2 RP2U.{u} where
  inner p := roundMetric.inner p.down
  symm p := roundMetric.symm p.down
  pos p := roundMetric.pos p.down
  smooth_in_chart := by
    rintro _ ⟨m, rfl⟩ i j
    have h := roundMetric.smooth_in_chart (affChart m) ⟨m, rfl⟩ i j
    have ht : (affChartU.{u} m).target = Set.univ := by simp [affChartU]; rfl
    rw [ht]
    refine h.congr fun y _ => ?_
    change roundMetric.inner ((affChart m).symm y)
      ((mfderiv (𝓡 2) (𝓡 2) (affChartU.{u} m).symm y : E2 →L[ℝ] E2) (EuclideanSpace.single i 1))
      ((mfderiv (𝓡 2) (𝓡 2) (affChartU.{u} m).symm y : E2 →L[ℝ] E2) (EuclideanSpace.single j 1)) = _
    rw [mfderiv_affChartU_symm_eq]; exact rfl

lemma metricMat_roundMetricU (m : Fin 3) :
    metricMat roundMetricU.{u} (affChartU.{u} m) = metricMat roundMetric (affChart m) := by
  funext y i j
  let B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ := roundMetric.inner ((affChart m).symm y)
  have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single i 1))
    (mfderiv_affChartU_symm_eq.{u} m y)
  have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single j 1))
    (mfderiv_affChartU_symm_eq.{u} m y)
  exact congrArg₂ (fun a b : E2 => B a b) h1 h2

def downMetric (gU : SmoothRiemannianMetric 2 RP2U.{u}) : SmoothRiemannianMetric 2 RP2 where
  inner x := gU.inner (ULift.up x)
  symm x := gU.symm (ULift.up x)
  pos x := gU.pos (ULift.up x)
  smooth_in_chart := by
    rintro _ ⟨m, rfl⟩ i j
    have h := gU.smooth_in_chart (affChartU.{u} m) ⟨m, rfl⟩ i j
    have ht : (affChartU.{u} m).target = Set.univ := by simp [affChartU]; rfl
    rw [ht] at h
    refine h.congr fun y _ => ?_
    change gU.inner ((affChartU.{u} m).symm y)
      ((mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y : E2 →L[ℝ] E2) (EuclideanSpace.single i 1))
      ((mfderiv (𝓡 2) (𝓡 2) (affChart m).symm y : E2 →L[ℝ] E2) (EuclideanSpace.single j 1)) = _
    rw [← mfderiv_affChartU_symm_eq]; exact rfl

lemma metricMat_downMetric (gU : SmoothRiemannianMetric 2 RP2U.{u}) (m : Fin 3) :
    metricMat (downMetric.{u} gU) (affChart m) = metricMat gU (affChartU.{u} m) := by
  funext y i j
  let B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ := gU.inner ((affChartU.{u} m).symm y)
  have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single i 1))
    (mfderiv_affChartU_symm_eq.{u} m y).symm
  have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single j 1))
    (mfderiv_affChartU_symm_eq.{u} m y).symm
  exact congrArg₂ (fun a b : E2 => B a b) h1 h2

theorem disproof : ¬ (type_of% @OMA.S_mo_332715.main.{u}) := by
  intro hmain
  have hposU : HasPositiveSectionalCurvature roundMetricU.{u} := by
    rintro _ ⟨m, rfl⟩ p ⟨_, hp⟩ v w hvw
    have h := roundMetric_pos_sectional (affChart m) ⟨m, rfl⟩ p.down hp v w hvw
    have hmeq := metricMat_roundMetricU.{u} m
    have hceq : christoffel roundMetricU.{u} (affChartU.{u} m) =
        christoffel roundMetric (affChart m) := by
      funext y k i j; simp only [christoffel, hmeq]
    have hreq : riemannLower roundMetricU.{u} (affChartU.{u} m) =
        riemannLower roundMetric (affChart m) := by
      funext y i j k q; simp only [riemannLower, riemannCoord, hmeq, hceq]
    have happ : affChartU.{u} m p = affChart m p.down := rfl
    rw [sectionalCurvatureCoord, happ, hmeq, hreq]; exact h
  let cU : ℝ → RP2U.{u} := fun t => ULift.up (latCurve t)
  obtain ⟨hT, hc_sm, hc_per, hc_reg, hc_inj⟩ := latCurve_simpleClosed
  have hcU : IsSmoothSimpleClosedCurve 2 RP2U.{u} (2 * Real.pi) cU := by
    refine ⟨hT, contMDiff_up.comp hc_sm, fun t => congrArg ULift.up (hc_per t),
      fun t hz => hc_reg t ?_,
      fun t₁ ht₁ t₂ ht₂ h => hc_inj ht₁ ht₂ (congrArg ULift.down h)⟩
    let oneT : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
    have hz' : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (ULift.up ∘ latCurve) t oneT = 0 := hz
    have hmc := congrArg (fun L => L oneT)
      (mfderiv_comp t (contMDiff_down.contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_up.comp hc_sm).contMDiffAt.mdifferentiableAt (by simp)))
    exact hmc.trans (by rw [ContinuousLinearMap.comp_apply, hz', map_zero])
  obtain ⟨gU, hgU_pos, τ, hτ, hsurj, hdτ, hγ_sm, hγ_geo⟩ :=
    hmain 2 (by norm_num) RP2U.{u} roundMetricU.{u} hposU (2 * Real.pi) cU hcU
  refine no_positively_curved_metric_realizes_latCurve ⟨downMetric.{u} gU, ?_, τ, hτ, hsurj, hdτ,
    contMDiff_down.comp hγ_sm, ?_⟩
  · rintro _ ⟨m, rfl⟩ x hx v w hvw
    have h := hgU_pos (affChartU.{u} m) ⟨m, rfl⟩ (ULift.up x) ⟨Set.mem_univ _, hx⟩ v w hvw
    have hmeq := metricMat_downMetric.{u} gU m
    have hceq : christoffel (downMetric.{u} gU) (affChart m) =
        christoffel gU (affChartU.{u} m) := by funext y k i j; simp only [christoffel, hmeq]
    have hreq : riemannLower (downMetric.{u} gU) (affChart m) =
        riemannLower gU (affChartU.{u} m) := by
      funext y i j k q; simp only [riemannLower, riemannCoord, hmeq, hceq]
    have happ : affChart m x = affChartU.{u} m (ULift.up x) := rfl
    rw [sectionalCurvatureCoord, happ, hmeq, hreq]; exact h
  · rintro _ ⟨m, rfl⟩ t ht k
    have h := hγ_geo (affChartU.{u} m) ⟨m, rfl⟩ t ⟨Set.mem_univ _, ht⟩ k
    have hmeq := metricMat_downMetric.{u} gU m
    have hceq : christoffel (downMetric.{u} gU) (affChart m) =
        christoffel gU (affChartU.{u} m) := by funext y a i j; simp only [christoffel, hmeq]
    have happ : ∀ r, affChart m ((latCurve ∘ τ) r) = affChartU.{u} m ((cU ∘ τ) r) :=
      fun _ => rfl
    simp only [happ, hceq]; exact h

end ULiftRP2

end MO332715Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332715.main) := MO332715Proof.disproof
