import Mathlib

noncomputable section
open MeasureTheory FourierTransform
open scoped RealInnerProductSpace

namespace OMA.S_mo_381742
namespace Pekar

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Wave (n : ℕ) := Lp ℂ 2 (volume : Measure (X n))

variable {n : ℕ}

/-- By Bochner–Schwartz, positive definite distributions are parametrized by
positive measures of tempered growth on the dual space. This includes ordinary
positive definite kernels (e.g. the constant one has spectrum δ₀). -/
abbrev Spectrum (n : ℕ) := {μ : Measure (X n) // μ.HasTemperateGrowth}

/-- Fourier transform of the probability density, in cycles per unit length. -/
def densityFT (u : Wave n) (k : X n) : ℂ :=
  ∫ x : X n, Complex.exp (-2 * Real.pi * Complex.I * ⟪x, k⟫) *
    inner ℂ (u x) (u x)

def moment (f : Wave n) (k : X n) : ℝ := ‖k‖ ^ 2 * ‖f k‖ ^ 2

/-- H¹ by Plancherel, with finite interaction. -/
def domain (V : Spectrum n) (u : Wave n) : Prop :=
  Integrable (moment (𝓕 u)) ∧ Integrable (fun k => ‖densityFT u k‖ ^ 2) V.val

def admissible (V : Spectrum n) (u : Wave n) : Prop :=
  ‖u‖ ^ 2 = 1 ∧ domain V u

/-- The spectral pairing is the double integral against V(x-y) for function
kernels. The factor (2π)² converts the Fourier moment to Dirichlet energy. -/
def energy (V : Spectrum n) (u : Wave n) : ℝ :=
  (2 * Real.pi) ^ 2 * (∫ k, moment (𝓕 u) k) -
    ∫ k, ‖densityFT u k‖ ^ 2 ∂V.val

def minimizes (V : Spectrum n) (u : Wave n) : Prop :=
  admissible V u ∧ ∀ v, admissible V v → energy V u ≤ energy V v

/-- Weak form of Δu + 2(V * |u|²)u = e u, using real first variations
along finite-energy lines. -/
def stationary (V : Spectrum n) (u : Wave n) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ h : Wave n, (∀ t : ℝ, domain V (u + t • h)) →
    HasDerivAt (fun t : ℝ => energy V (u + t • h))
      (-2 * e * (inner ℂ u h).re) 0

/-- Fix the center and phase for the radial ground state. -/
def radialSolution (V : Spectrum n) (u : Wave n) : Prop :=
  admissible V u ∧ (∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧
    ∀ᵐ x ∂(volume : Measure (X n)), u x = (g ‖x‖ : ℂ)) ∧ stationary V u

def theory (V : Spectrum n) : Prop :=
  ∃ u : Wave n, minimizes V u ∧
    (∀ v, minimizes V v → ∃ a : X n, ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ᵐ x ∂(volume : Measure (X n)), v x = c * u (x - a)) ∧
    radialSolution V u ∧ ∀ v, radialSolution V v → v = u

end Pekar

/-- Does positive definiteness alone guarantee the analogue of Lieb's result? -/
theorem main : ∀ n : ℕ, 0 < n → ∀ V : Pekar.Spectrum n, Pekar.theory V := by sorry

end OMA.S_mo_381742
