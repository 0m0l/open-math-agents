import Mathlib

/-!
Title: Reasons behind different conventions for symbol of operator
Source: https://mathoverflow.net/questions/416967

An advantage of the second convention is that real differential operators
have real symbols, which can be recovered using real exponential functions,
without complexification. We prove this for arbitrary dimension and finite
order, allowing variable coefficients on the left. We also prove the complex
exponential formula (specialize q to i for plane waves) and the i^m change
on the homogeneous order-m part (in particular the principal symbol).
-/
namespace OMA.S_mo_416967
open scoped BigOperators
abbrev Space (n : ℕ) := Fin n → ℝ

def coordinateLine {n : ℕ} (j : Fin n) (x : Space n) (t : ℝ) : Space n :=
  fun k => x k + if k = j then t else 0

noncomputable def partialDerivative {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin n) (f : Space n → E) (x : Space n) : E :=
  deriv (fun t => f (coordinateLine j x t)) 0

noncomputable def wordDerivative {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : List (Fin n) → (Space n → E) → Space n → E
  | [], f => f
  | j :: w, f => partialDerivative j (wordDerivative w f)

noncomputable def differentialOperator {n : ℕ} {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] (s : Finset (List (Fin n)))
    (a : List (Fin n) → Space n → R) (f : Space n → R) (x : Space n) : R :=
  ∑ w ∈ s, a w x * wordDerivative w f x

def symbol {n : ℕ} {R : Type*} [Semiring R] (s : Finset (List (Fin n)))
    (a : List (Fin n) → Space n → R) (x : Space n) (z : Fin n → R) : R :=
  ∑ w ∈ s, a w x * (w.map z).prod

def phase {n : ℕ} (ξ x : Space n) : ℝ := ∑ j, x j * ξ j

theorem main :
    ∀ (n : ℕ) (s : Finset (List (Fin n))) (x ξ : Space n),
    (∀ a : List (Fin n) → Space n → ℝ,
      Real.exp (-phase ξ x) * differentialOperator s a (fun y => Real.exp (phase ξ y)) x =
        symbol s a x ξ) ∧
    (∀ (a : List (Fin n) → Space n → ℂ) (q : ℂ),
      Complex.exp (-(q * (phase ξ x : ℂ))) *
          differentialOperator s a (fun y => Complex.exp (q * (phase ξ y : ℂ))) x =
        symbol s a x (fun j => q * (ξ j : ℂ))) ∧
    (∀ (a : List (Fin n) → Space n → ℂ) (m : ℕ),
      symbol (s.filter fun w => w.length = m) a x (fun j => Complex.I * (ξ j : ℂ)) =
        Complex.I ^ m * symbol (s.filter fun w => w.length = m) a x (fun j => (ξ j : ℂ))) := by
  sorry
end OMA.S_mo_416967
