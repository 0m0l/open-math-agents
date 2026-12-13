import Mathlib

/-!
# Darboux first integrals for smooth vector fields

Source: https://mathoverflow.net/questions/451253

The cofactor argument works for smooth defining functions when the cofactors lie
in a finite-dimensional space. Independence of the logarithms modulo constants
ensures a nonconstant integral. Counting invariant curves in a fixed smooth
function space alone cannot supply such a criterion: the field `(1, sin y)`
and arbitrarily many distinct invariant lines `y = i * π` use the same
three functions `1`, `y`, and `sin y`. On any nonempty open set avoiding the
lines, every invariant product of powers of their equations has zero exponents.
-/

namespace SmoothDarboux

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential equation defining a cofactor. -/
def HasCofactor (F : E → E) (f k : E → ℝ) (U : Set E) : Prop :=
  ∀ x ∈ U, HasDerivAt (fun t : ℝ => f (x + t • F x)) (k x * f x) 0

/-- A differentiable function whose derivative vanishes along the vector field. -/
def FirstIntegralOn (F : E → E) (H : E → ℝ) (U : Set E) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ H x ∧
    HasDerivAt (fun t : ℝ => H (x + t • F x)) 0 0

/-- The logarithm of a Darboux product on the complement of its zero sets. -/
def logSum {n : ℕ} (f : Fin n → E → ℝ) (a : Fin n → ℝ) (x : E) : ℝ :=
  ∑ i, a i * Real.log (f i x)

/-- The product of the absolute values of the defining functions to real powers. -/
def darbouxProduct {n : ℕ} (f : Fin n → E → ℝ) (a : Fin n → ℝ) (x : E) : ℝ :=
  Real.exp (logSum f a x)

def planeField (p : ℝ × ℝ) : ℝ × ℝ := (1, Real.sin p.2)

/-- The common smooth function space for both components and all defining functions. -/
def InPlaneSpan (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ c b a : ℝ, f = fun p => c + b * p.2 + a * Real.sin p.2

def level {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) * Real.pi

def lineEquation {n : ℕ} (i : Fin n) (p : ℝ × ℝ) : ℝ := p.2 - level i

def strip : Set (ℝ × ℝ) := {p | -Real.pi < p.2 ∧ p.2 < 0}

end

end SmoothDarboux

namespace OMA.S_mo_451253

open SmoothDarboux

theorem main :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {n : ℕ} (F : E → E) (U : Set E) (f k : Fin n → E → ℝ)
      (K : Submodule ℝ (E → ℝ)) [FiniteDimensional ℝ K],
      Module.finrank ℝ K < n →
      (∀ i, Differentiable ℝ (f i) ∧ k i ∈ K ∧ HasCofactor F (f i) (k i) U) →
      (∀ x ∈ U, ∀ i, f i x ≠ 0) →
      (∀ a : Fin n → ℝ, a ≠ 0 → ∃ x ∈ U, ∃ y ∈ U, logSum f a x ≠ logSum f a y) →
      ∃ a : Fin n → ℝ, a ≠ 0 ∧ FirstIntegralOn F (darbouxProduct f a) U ∧
        ∃ x ∈ U, ∃ y ∈ U, darbouxProduct f a x ≠ darbouxProduct f a y) ∧
    ContDiff ℝ ⊤ planeField ∧
    (∀ f, InPlaneSpan f → ContDiff ℝ ⊤ f) ∧
    InPlaneSpan (fun p => (planeField p).1) ∧
    InPlaneSpan (fun p => (planeField p).2) ∧
    IsOpen strip ∧ strip.Nonempty ∧
    ∀ n : ℕ, 2 ≤ n →
      (∀ i : Fin n, InPlaneSpan (lineEquation i) ∧
        (∀ p ∈ strip, lineEquation i p ≠ 0) ∧
        (∃ γ : ℝ → ℝ × ℝ, Set.range γ = {p | lineEquation i p = 0} ∧
          ∀ t : ℝ, HasDerivAt γ (planeField (γ t)) t)) ∧
      Function.Injective (fun i : Fin n => {p | lineEquation i p = 0}) ∧
      (∀ (U : Set (ℝ × ℝ)) (a : Fin n → ℝ), IsOpen U → U.Nonempty →
        (∀ p ∈ U, ∀ i : Fin n, lineEquation i p ≠ 0) →
        FirstIntegralOn planeField (darbouxProduct lineEquation a) U → a = 0) := by
  sorry

end OMA.S_mo_451253
