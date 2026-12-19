import Mathlib

/-!
Source: https://mathoverflow.net/questions/161706

For a Euclidean Schrödinger operator with a regular real potential, does a
strictly positive eigenfunction at zero force zero to be the lowest
eigenvalue and its eigenspace to have dimension one? We use the nonnegative
Laplacian convention, so the kinetic term is minus the sum of the second
partial derivatives in an orthonormal coordinate basis.

We use square-integrable classical eigenfunctions on the whole connected
Euclidean space. For a smooth potential, including a Schwartz potential,
eigenfunctions have smooth representatives by elliptic regularity. The
statement only needs continuity of the potential once the representatives
are twice continuously differentiable. A complex eigenfunction satisfies
the real equation in both components. Every zero mode being a complex
multiple of the given positive mode is the simplicity assertion.
Severin Schraven answered the question on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_161706

open MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def part {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i)

def RealMode {n : ℕ} (V : Space n → ℝ) (l : ℝ) (f : Space n → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ Integrable (fun x => (f x)^2) ∧
    ∀ x, -(∑ i, part i (part i f) x) + V x * f x = l * f x

def ComplexMode {n : ℕ} (V : Space n → ℝ) (l : ℝ) (f : Space n → ℂ) : Prop :=
  RealMode V l (fun x => (f x).re) ∧ RealMode V l (fun x => (f x).im)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (V u : Space n → ℝ),
    Continuous V → RealMode V 0 u → (∀ x, 0 < u x) →
    (∀ (l : ℝ) (f : Space n → ℂ), ComplexMode V l f → f ≠ 0 → 0 ≤ l) ∧
    (∀ f : Space n → ℂ, ComplexMode V 0 f → ∃ c : ℂ, ∀ x, f x = c * (u x : ℂ)) := by
  sorry

end OMA.S_mo_161706

