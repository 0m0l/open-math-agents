import Mathlib

/-!
# Relation between elliptic curves and hypergeometric functions

Source: https://mathoverflow.net/questions/278414
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

For the curve `y² = (x - e₁)(x - e₂)(x - e₃)` with real `e₁ > e₂ > e₃` the periods are Gauss
hypergeometric functions (Legendre: `ω₁ = 2π / √(e₁ - e₃) · ₂F₁(1/2, 1/2; 1; (e₂ - e₃)/(e₁ - e₃))`).
The asker asks for the converse: given `₂F₁(a, b; c; z)`, is it possible to get the elliptic curve
whose period is this hypergeometric function, i.e. given `(a, b, c)`, to determine `(e₁, e₂, e₃)`?

## Formalisation

`main` is the asker's claim, read generously:
for every choice of (positive) parameters `a, b, c` there are real numbers `e₁ > e₂ > e₃`,
depending on the variable `z ∈ (0, 1)` of the hypergeometric function, such that the real
period of `y² = (x - e₁)(x - e₂)(x - e₃)` equals `₂F₁(a, b; c; z)`.

* The `eᵢ` must be determined explicitly by `z`; we only ask them to be *algebraic functions*
  of `z` (each satisfies `P(z, eᵢ(z)) = 0` for some nonzero real polynomial `P`), the broadest
  usual meaning of an explicit family (constants, polynomials, rational functions, radicals ...;
  the Legendre case `e = (4π², 4π² z, 0)` is of this form). No continuity is asked.
  Without any such requirement the question is empty: rescaling a fixed curve,
  `ω(t e) = t^(-1/2) ω(e)`, produces any positive value.
* `realPeriod e₁ e₂ e₃ = 2 ∫_{e₁}^∞ dx / √((x-e₁)(x-e₂)(x-e₃))` is the real period. Constant or
  algebraic prefactors are absorbed by rescaling the `eᵢ`, and the imaginary (dual) period of
  `(e₁, e₂, e₃)` is the real period of `(-e₃, -e₂, -e₁)`, so asking for the real period with
  exact equality loses nothing.
* The hypotheses `0 < a, 0 < b, 0 < c` only weaken the claim (then `₂F₁(a, b; c; z) ≥ 1` on
  `(0, 1)`, no sign or terminating-series degeneracies). The answer to the question is
  expected to be negative (only special parameters, such as `(1/2, 1/2, 1)`, come from elliptic
  curves).
-/

namespace OMA.S_mo_278414

open MeasureTheory

/-- The real period `2 ∫_{e₁}^∞ dx / √((x - e₁)(x - e₂)(x - e₃))` of the elliptic curve
`y² = (x - e₁)(x - e₂)(x - e₃)` (for `e₁ > e₂ > e₃` the integral converges). -/
noncomputable def realPeriod (e₁ e₂ e₃ : ℝ) : ℝ :=
  2 * ∫ x in Set.Ioi e₁, 1 / Real.sqrt ((x - e₁) * (x - e₂) * (x - e₃))

/-- `f` is an algebraic function of `z` on `(0, 1)`: some nonzero bivariate real polynomial
`P(X, Y)` satisfies `P(z, f z) = 0` for every `z ∈ (0, 1)`. -/
def IsAlgebraicFunction (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧
    ∀ z ∈ Set.Ioo (0 : ℝ) 1, P.evalEval z (f z) = 0

/-- The asker's claim: every `₂F₁(a, b; c; z)` (with positive parameters) is the real period of an
explicit (algebraic in `z`) family of curves `y² = (x - e₁)(x - e₂)(x - e₃)`, `e₁ > e₂ > e₃`. -/
theorem main :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ∃ e₁ e₂ e₃ : ℝ → ℝ,
        IsAlgebraicFunction e₁ ∧ IsAlgebraicFunction e₂ ∧ IsAlgebraicFunction e₃ ∧
        ∀ z ∈ Set.Ioo (0 : ℝ) 1,
          e₃ z < e₂ z ∧ e₂ z < e₁ z ∧
          realPeriod (e₁ z) (e₂ z) (e₃ z) = ordinaryHypergeometric a b c z := by
  sorry

end OMA.S_mo_278414
