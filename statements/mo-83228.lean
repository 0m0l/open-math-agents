import Mathlib

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff
namespace OMA.S_mo_83228
noncomputable section
namespace Henon

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
def B (n : ℕ) := ball (0 : X n) 1
def μ (n : ℕ) : Measure (X n) := volume.restrict (B n)
abbrev Graph (n : ℕ) :=
  Lp ℝ 2 (μ n) × Lp (X n) 2 (μ n) × Lp ℝ 2 (μ n)

variable {n : ℕ}
def weight (a p : ℝ) (u : X n → ℝ) (x : X n) :=
  ‖x‖ ^ a * u x ^ (p - 1)

/-- Coordinates are the function, gradient and square-root-weighted function. -/
def Represents (a p : ℝ) (u f : X n → ℝ) (g : Graph n) : Prop :=
  ∀ᵐ x ∂μ n, g.1 x = f x ∧ g.2.1 x = gradient f x ∧
    g.2.2 x = Real.sqrt (weight a p u x) * f x

/-- H¹₀ on the ball, by completion of compactly supported smooth functions.
The redundant third coordinate records the weighted L² pairing. The weight
is bounded for a continuous solution on the closed ball. -/
def dirichlet (a p : ℝ) (u : X n → ℝ) : Submodule ℝ (Graph n) :=
  (Submodule.span ℝ {g | ∃ f : X n → ℝ, ContDiff ℝ ∞ f ∧
    HasCompactSupport f ∧ tsupport f ⊆ B n ∧ Represents a p u f g}).topologicalClosure

abbrev H (a p : ℝ) (u : X n → ℝ) := ↥(dirichlet a p u)

variable {a p : ℝ} {u : X n → ℝ}
def energy (v w : H a p u) : ℝ := ⟪v.val.2.1, w.val.2.1⟫
def mass (v w : H a p u) : ℝ := ⟪v.val.2.2, w.val.2.2⟫
def Q (v w : H a p u) : ℝ := energy v w - p * mass v w

/-- Weak Dirichlet equation with right hand side |x|^a u^p. -/
def Solution (U : H a p u) : Prop :=
  ContinuousOn u (closedBall 0 1) ∧
  (∀ x ∈ B n, 0 < u x) ∧ (∀ x ∈ sphere (0 : X n) 1, u x = 0) ∧
  (∀ x ∈ B n, ∀ y ∈ B n, ‖x‖ = ‖y‖ → u x = u y) ∧
  Represents a p u u U.val ∧ ∀ v : H a p u, energy U v = mass U v

/-- No symmetry restriction on eigenfunctions. -/
def ZeroEigenvalue (a p : ℝ) (u : X n → ℝ) : Prop :=
  ∃ v : H a p u, v ≠ 0 ∧ ∀ w : H a p u, Q v w = 0

/-- Every finite family tangent to the weighted constraint is captured
by a finite Galerkin space with diagonal, nonsingular linearized form. -/
def DiagonalTest (U : H a p u) : Prop :=
  ∀ s : Set (H a p u), s.Finite → (∀ v ∈ s, mass U v = 0) →
    ∃ d : Set (H a p u), d.Finite ∧ s ⊆ Submodule.span ℝ d ∧
      (∀ v ∈ d, mass U v = 0 ∧ Q v v ≠ 0) ∧
      ∀ v ∈ d, ∀ w ∈ d, v ≠ w → Q v w = 0

end Henon
open Henon

/-- An exact finite-family criterion, and a sufficient weighted Rayleigh
inequality on just one hyperplane, allowing the negative direction u.
The last test compares the potential with an unweighted Dirichlet
Rayleigh bound off a single L² direction (e.g. the first eigenfunction). -/
theorem main : ∀ {n : ℕ} [NeZero n] {a p : ℝ} (_ha : 0 < a) (_hp : 1 < p)
    {u : X n → ℝ} (U : H a p u) (_hu : Solution U),
    Q U U < 0 ∧
    (¬ ZeroEigenvalue a p u ↔ DiagonalTest U) ∧
    ((∀ v : H a p u, v ≠ 0 → mass U v = 0 → p * mass v v < energy v v) →
      ¬ ZeroEigenvalue a p u) ∧
    (∀ (M : ℝ) (φ : Lp ℝ 2 (μ n)), 0 ≤ M →
      (∀ x ∈ B n, weight a p u x ≤ M) →
      (∀ v : H a p u, v ≠ 0 → ⟪v.val.1, φ⟫ = 0 →
        p * M * ‖v.val.1‖ ^ 2 < energy v v) →
      ¬ ZeroEigenvalue a p u) := by sorry

end
end OMA.S_mo_83228
