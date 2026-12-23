import Mathlib

/-!
https://mathoverflow.net/questions/138016 asks, in its first question,
whether an elliptic boundary problem whose boundary symbols fail the
Shapiro–Lopatinskii condition necessarily has infinite-dimensional kernel.
We address that question for classical solutions, including smooth
bounded Euclidean domains, square systems of arbitrary order and
boundary rows of their specified orders. Real systems suffice also
to express a complex linear equation in real and imaginary parts.

A differential row is a sum of coefficients times directional
derivatives of individual components, with the direction frozen at
the evaluation point. Mixed derivatives have this form by polarization.
The principal symbol keeps the top degree. At a boundary point the
inward normal is the gradient of a regular defining function. A
decaying solution of the frozen principal normal system is a finite
sum of exponentials times polynomials in the normal variable. On the
term with exponent r, differentiation in a direction v acts on its
polynomial by the normal component of v times differentiation plus
multiplication by r times that component and by i times the tangential
frequency paired with v. Boundary equations are tested at zero.
Distinct exponents make nonzero polynomial data a nonzero solution.

Solutions smooth up to the boundary are measured by their restrictions
to the closed domain. Infinite dimension is expressed by independent
families of every finite size. Michael Renardy answered the first
question on MathOverflow by a biharmonic disk example. The second
question about loss of interior ellipticity is separate.

The theorem below is the affirmative answer, stated for classical
solutions. It is false: on the unit ball in three dimensions, the
equation u - Δu = 0 with the boundary condition u + ∂_θ u = 0, where
∂_θ is the rotation field about one axis, is elliptic and fails the
Shapiro–Lopatinskii condition, yet its only classical solution is zero
by the maximum principle.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_138016
open Set Polynomial
open scoped ContDiff

abbrev Space (n : ℕ) := Fin n → ℝ
def pairing {n} (a b : Space n) : ℝ := ∑ i, a i * b i

structure Term (n q : ℕ) where
  order : ℕ
  input : Fin q
  direction : Space n → Space n
  coeff : Space n → ℝ

abbrev Row (n q : ℕ) := List (Term n q)

noncomputable def rowValue {n q} (R : Row n q) (u : Fin q → Space n → ℝ) (x : Space n) : ℝ :=
  (R.map fun t => t.coeff x * iteratedDeriv t.order
    (fun a : ℝ => u t.input (x + a • t.direction x)) 0).sum

noncomputable def symbol {n q} (R : Row n q) (m : ℕ) (x ξ : Space n)
    (c : Fin q → ℂ) : ℂ :=
  (R.map fun t => if t.order = m then
    (t.coeff x : ℂ) * (pairing ξ (t.direction x) : ℂ)^m * c t.input else 0).sum

noncomputable def normalRow {n q} (R : Row n q) (m : ℕ) (x ξ ν : Space n)
    (r : ℂ) (p : Fin q → ℂ[X]) : ℂ[X] :=
  (R.map fun t => if t.order = m then
    let a : ℂ := pairing ν (t.direction x)
    let b : ℂ := pairing ξ (t.direction x)
    let D := fun P : ℂ[X] => C a * derivative P + C (a*r + Complex.I*b)*P
    C (t.coeff x : ℂ) * D^[m] (p t.input) else 0).sum

def inward {n} (ρ : Space n → ℝ) (x ν : Space n) : Prop :=
  ν ≠ 0 ∧ ∀ v, deriv (fun t : ℝ => ρ (x+t • v)) 0 = pairing ν v

def regularRow {n q} (R : Row n q) (m : ℕ) : Prop :=
  ∀ t ∈ R, t.order ≤ m ∧ ContDiff ℝ ∞ t.direction ∧ ContDiff ℝ ∞ t.coeff

def badBoundary {n q h} (ρ : Space n → ℝ) (A : Fin q → Row n q) (m : ℕ)
    (B : Fin h → Row n q) (b : Fin h → ℕ) : Prop :=
  ∃ x ν ξ : Space n, ρ x = 0 ∧ inward ρ x ν ∧ ξ ≠ 0 ∧ pairing ξ ν = 0 ∧
  ∃ (l : ℕ) (r : Fin l → ℂ) (p : Fin l → Fin q → ℂ[X]),
    Function.Injective r ∧ (∀ j, (r j).re < 0) ∧ (∃ j i, p j i ≠ 0) ∧
    (∀ j i, normalRow (A i) m x ξ ν (r j) (p j) = 0) ∧
    ∀ i, ∑ j, (normalRow (B i) (b i) x ξ ν (r j) (p j)).eval 0 = 0

def solves {n q h} (ρ : Space n → ℝ) (A : Fin q → Row n q) (B : Fin h → Row n q)
    (u : Fin q → Space n → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (u i)) ∧ (∀ x, 0 < ρ x → ∀ i, rowValue (A i) u x = 0) ∧
    ∀ x, ρ x = 0 → ∀ i, rowValue (B i) u x = 0

theorem main : ∀ (n q h m : ℕ) (ρ : Space n → ℝ) (A : Fin q → Row n q)
    (B : Fin h → Row n q) (b : Fin h → ℕ), 0 < n → 0 < q → 0 < m → 2*h = m*q →
    ContDiff ℝ ∞ ρ → IsCompact {x | 0 ≤ ρ x} → (∃ x, 0 < ρ x) →
    (∀ x, ρ x = 0 → ∃ ν, inward ρ x ν) →
    (∀ i, regularRow (A i) m) → (∀ i, regularRow (B i) (b i)) →
    (∀ x, 0 ≤ ρ x → ∀ ξ : Space n, ξ ≠ 0 → ∀ c : Fin q → ℂ,
      (∀ i, symbol (A i) m x ξ c = 0) → c = 0) →
    badBoundary ρ A m B b →
    ∀ k, ∃ u : Fin k → Fin q → Space n → ℝ, (∀ j, solves ρ A B (u j)) ∧
      LinearIndependent ℝ (fun j (x : {x : Space n // 0 ≤ ρ x}) (i : Fin q) => u j i x.val) := by
  sorry

end OMA.S_mo_138016
