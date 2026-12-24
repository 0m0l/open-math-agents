import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped Topology

/-!
# MathOverflow 426431: Product of distributions under wavefront set condition is zero

Source: https://mathoverflow.net/questions/426431

Let `u, v ∈ 𝒟'(ℝⁿ)` (`n ≥ 1`) be Schwartz distributions with compact support, and denote by
`WF(·) ⊆ T*ℝⁿ \ 0` the wavefront set (Hörmander, *The Analysis of Linear Partial Differential
Operators I*, Chapters 2 and 8: Definitions 2.1.1, 2.2.1, and 8.1.2). Assuming both the stated
disjointness `WF(u) ∩ WF(v) = ∅` and Hörmander's Theorem 8.2.10 product condition
`(x, ξ) ∈ WF(u) → (x, -ξ) ∉ WF(v)` (which coincide for real distributions), suppose the
Hörmander product `u v` vanishes as a distribution. Does it follow that
`supp(u)ᶜ ∪ supp(v)ᶜ` is open and dense in `ℝⁿ`?
-/

namespace OMA.S_mo_426431

/-- Smooth compactly supported complex-valued test functions `C_c^∞(ℝⁿ, ℂ)`. -/
def TestFun (n : ℕ) : Type :=
  { φ : (Fin n → ℝ) → ℂ // ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ }

namespace TestFun

/-- Pointwise addition of test functions. -/
def add {n : ℕ} (φ ψ : TestFun n) : TestFun n :=
  ⟨fun x => φ.1 x + ψ.1 x, φ.2.1.add ψ.2.1, φ.2.2.add ψ.2.2⟩

/-- Scalar multiplication of a test function by a complex constant. -/
def smul {n : ℕ} (c : ℂ) (φ : TestFun n) : TestFun n :=
  ⟨fun x => c * φ.1 x, contDiff_const.mul φ.2.1, φ.2.2.mul_left⟩

/-- Pointwise product of two test functions. -/
def mul {n : ℕ} (φ ψ : TestFun n) : TestFun n :=
  ⟨fun x => φ.1 x * ψ.1 x, φ.2.1.mul ψ.2.1, φ.2.2.mul_right⟩

/-- Fourier exponential factor `x ↦ exp(-i ⟨x, ξ⟩)` on `ℝⁿ`. -/
noncomputable def fourierPhase {n : ℕ} (ξ x : Fin n → ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((∑ j : Fin n, x j * ξ j : ℝ) : ℂ))

/-- Test function `x ↦ ψ(x) exp(-i ⟨x, ξ⟩)` defining the localized Fourier transform. -/
noncomputable def fourierTwist {n : ℕ} (ψ : TestFun n) (ξ : Fin n → ℝ) : TestFun n :=
  ⟨fun x => ψ.1 x * fourierPhase ξ x,
    ψ.2.1.mul
      (Complex.contDiff_exp.comp
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp
            (ContDiff.sum (s := Finset.univ) fun j _ =>
              (contDiff_apply ℝ ℝ j).mul contDiff_const)))),
    ψ.2.2.mul_right⟩

end TestFun

/-- A Schwartz distribution `u ∈ 𝒟'(ℝⁿ)` (Hörmander, Definition 2.1.1). -/
structure Distribution (n : ℕ) where
  toFun : TestFun n → ℂ
  map_add' : ∀ φ ψ : TestFun n, toFun (φ.add ψ) = toFun φ + toFun ψ
  map_smul' : ∀ (c : ℂ) (φ : TestFun n), toFun (φ.smul c) = c * toFun φ
  bound' : ∀ K : Set (Fin n → ℝ), IsCompact K →
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ φ : TestFun n, tsupport φ.1 ⊆ K →
        ∀ M : ℝ, 0 ≤ M →
          (∀ j ≤ k, ∀ x : Fin n → ℝ, ‖iteratedFDeriv ℝ j φ.1 x‖ ≤ M) →
          ‖toFun φ‖ ≤ C * M

namespace Distribution

/-- The zero distribution on `ℝⁿ`. -/
def zero (n : ℕ) : Distribution n where
  toFun _ := 0
  map_add' _ _ := (zero_add 0).symm
  map_smul' c _ := (mul_zero c).symm
  bound' _ _ := ⟨0, 0, le_rfl, fun _ _ _ _ _ =>
    le_of_eq (norm_zero.trans (zero_mul _).symm)⟩

/-- `u` vanishes on an open set `U ⊆ ℝⁿ` if `u(φ) = 0` for all `φ ∈ C_c^∞(U)`. -/
def VanishesOn {n : ℕ} (u : Distribution n) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ φ : TestFun n, tsupport φ.1 ⊆ U → u.toFun φ = 0

/-- Distributional support `supp(u) ⊆ ℝⁿ` (Hörmander, Definition 2.2.1). -/
def distSupport {n : ℕ} (u : Distribution n) : Set (Fin n → ℝ) :=
  { x | ∀ U : Set (Fin n → ℝ), IsOpen U → x ∈ U → ¬ u.VanishesOn U }

/-- Compact distributional support (`u ∈ ℰ'(ℝⁿ)`). -/
def HasCompactDistSupport {n : ℕ} (u : Distribution n) : Prop :=
  IsCompact u.distSupport

/-- Localized Fourier transform `ξ ↦ (ψ u)ˆ(ξ) = u(ψ(·) exp(-i ⟨·, ξ⟩))`. -/
noncomputable def locFourier {n : ℕ} (u : Distribution n) (ψ : TestFun n)
    (ξ : Fin n → ℝ) : ℂ :=
  u.toFun (ψ.fourierTwist ξ)

/-- Open conic neighborhood `Γ ⊆ ℝⁿ` of `ξ₀`. -/
def IsOpenConeNbhd {n : ℕ} (Γ : Set (Fin n → ℝ)) (ξ₀ : Fin n → ℝ) : Prop :=
  IsOpen Γ ∧ ξ₀ ∈ Γ ∧ ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ

/-- Microlocal smoothness of `u` at `(x₀, ξ₀)` (Hörmander, Definition 8.1.2). -/
def IsMicrolocallySmoothAt {n : ℕ} (u : Distribution n) (x₀ ξ₀ : Fin n → ℝ) : Prop :=
  ∃ (φ : TestFun n) (Γ : Set (Fin n → ℝ)),
    φ.1 x₀ ≠ 0 ∧ IsOpenConeNbhd Γ ξ₀ ∧
    ∀ N : ℕ, ∃ C : ℝ, ∀ ξ ∈ Γ, (1 + ‖ξ‖) ^ N * ‖u.locFourier φ ξ‖ ≤ C

/-- Wavefront set `WF(u) ⊆ ℝⁿ × (ℝⁿ \ {0})` (Hörmander, Definition 8.1.2). -/
def wavefrontSet {n : ℕ} (u : Distribution n) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  { p | p.2 ≠ 0 ∧ ¬ u.IsMicrolocallySmoothAt p.1 p.2 }

/-- Hörmander product `w = u v` defined via localized Fourier convolution
(Hörmander, Theorem 8.2.10). -/
def IsHormanderProduct {n : ℕ} (u v w : Distribution n) : Prop :=
  ∀ x : Fin n → ℝ, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧
    ∀ χ₁ χ₂ : TestFun n, tsupport χ₁.1 ⊆ U → tsupport χ₂.1 ⊆ U →
      ∀ ξ : Fin n → ℝ,
        Integrable (fun η : Fin n → ℝ => u.locFourier χ₁ η * v.locFourier χ₂ (ξ - η)) ∧
        w.locFourier (χ₁.mul χ₂) ξ =
          (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
            ∫ η : Fin n → ℝ, u.locFourier χ₁ η * v.locFourier χ₂ (ξ - η)

end Distribution

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ u v : Distribution n,
        u.HasCompactDistSupport →
        v.HasCompactDistSupport →
        Disjoint u.wavefrontSet v.wavefrontSet →
        (∀ x ξ : Fin n → ℝ, (x, ξ) ∈ u.wavefrontSet → (x, -ξ) ∉ v.wavefrontSet) →
        Distribution.IsHormanderProduct u v (Distribution.zero n) →
        IsOpen (u.distSupportᶜ ∪ v.distSupportᶜ) ∧
          Dense (u.distSupportᶜ ∪ v.distSupportᶜ) := by
  sorry

end OMA.S_mo_426431
