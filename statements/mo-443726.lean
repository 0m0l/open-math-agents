import Mathlib

/-!
# A measure of non-reflexivity of Banach spaces

Source: https://mathoverflow.net/questions/443726 (Dongyang Chen, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `X` be a Banach space and define `γ(X)` as the supremum of
`|lim_n lim_m ⟨x*_m, x_n⟩ - lim_m lim_n ⟨x*_m, x_n⟩|`, where `(x_n)` is a sequence in the unit
ball of `X`, `(x*_m)` is a sequence in the unit ball of the dual `X*`, and all the involved
limits exist. Then `γ(X) = 0` if and only if `X` is reflexive, and `γ(X) ≥ 1` for every
non-reflexive space `X`. Question 1. Is `γ(X) = 1` or `2` for every non-reflexive Banach space
`X`?

`main` states the positive answer to Question 1. A non-reflexive Banach space `X` with
`γ(X)` different from `1` and `2` gives a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The scalar field is not named in the source. The real field is chosen here.
* The unit balls are the closed unit balls.
* Reflexive has its usual meaning: the canonical embedding into the bidual is surjective.

Not stated here: Question 2 of the source, whether every `t ∈ [1,2]` is `γ(X)` for some `X`.
A positive answer to it gives a negative answer to Question 1.
-/

namespace OMA.S_mo_443726

universe u

/-- The values `|lim_n lim_m ⟨φ m, x n⟩ - lim_m lim_n ⟨φ m, x n⟩|` over sequences `x` in the
unit ball of `X` and `φ` in the unit ball of the dual for which all the limits exist. -/
def gammaSet (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set ℝ :=
  {t : ℝ | ∃ (x : ℕ → X) (φ : ℕ → StrongDual ℝ X) (f g : ℕ → ℝ) (a b : ℝ),
    (∀ n, ‖x n‖ ≤ 1) ∧ (∀ m, ‖φ m‖ ≤ 1) ∧
    (∀ n, Filter.Tendsto (fun m => φ m (x n)) Filter.atTop (nhds (f n))) ∧
    Filter.Tendsto f Filter.atTop (nhds a) ∧
    (∀ m, Filter.Tendsto (fun n => φ m (x n)) Filter.atTop (nhds (g m))) ∧
    Filter.Tendsto g Filter.atTop (nhds b) ∧
    t = |a - b|}

/-- The quantity `γ(X)` of the source. -/
noncomputable def gamma (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  sSup (gammaSet X)

theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) →
      gamma X = 1 ∨ gamma X = 2 := by
  sorry

end OMA.S_mo_443726
