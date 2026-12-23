import Mathlib

/-!
# Endpoint classification of a singular Sturm–Liouville equation

Source: https://mathoverflow.net/questions/320161

The author's final comment specifies the endpoint classification as the remaining question.
Write the original coordinate as `x = side * t` for `t > 0`, where `side` is `1`
or `-1`. Reflection preserves the Lebesgue measure and the differential part
`(x² y')'`. Thus on each half-line the endpoint at zero and the endpoint at
infinity are tested on `(0, ε)` and `(R, ∞)` respectively, with weight one.

We use the real-parameter Weyl test. The limit-circle property would require
every solution at every real spectral value to be square integrable near the
endpoint. Its negation is the limit-point property.
The second assertion gives the Kummer substitution with a positive independent
variable on either half-line, including the sign in its first parameter.
The four endpoint conclusions apply to either half-line alone and to their
union in the full-line problem.
-/

namespace OMA.S_mo_320161

open Set MeasureTheory

/-- A function has two derivatives on the open positive ray. -/
def TwiceDifferentiable (y : ℝ → ℝ) : Prop :=
  (∀ t > 0, DifferentiableAt ℝ y t) ∧ (∀ t > 0, DifferentiableAt ℝ (deriv y) t)

/-- The equation's left-hand side in the positive coordinate, with `E = λ²`. -/
noncomputable def residual (a side E : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ 2 * deriv (deriv y) t + 2 * t * deriv y t +
    (E - ((side * t / 2 + a) ^ 2 + a)) * y t

/-- The equation's classical solutions on one open half-line. -/
def Solution (a side E : ℝ) (y : ℝ → ℝ) : Prop :=
  TwiceDifferentiable y ∧ ∀ t > 0, residual a side E y t = 0

/-- The endpoint at zero fails the Weyl limit-circle test. -/
def LimitPointAtZero (a side : ℝ) : Prop :=
  ¬ ∀ (E : ℝ) (y : ℝ → ℝ), Solution a side E y →
    ∃ ε > 0, IntegrableOn (fun t => y t ^ 2) (Ioo 0 ε)

/-- The endpoint at infinity fails the Weyl limit-circle test. -/
def LimitPointAtInfinity (a side : ℝ) : Prop :=
  ¬ ∀ (E : ℝ) (y : ℝ → ℝ), Solution a side E y →
    ∃ R > 0, IntegrableOn (fun t => y t ^ 2) (Ioi R)

/-- The prefactor used in the confluent hypergeometric substitution. -/
noncomputable def prefactor (b k : ℝ) (t : ℝ) : ℝ :=
  Real.exp (k * t) * t ^ b

/-- At `E = a² + a - b(b+1)`, the prefactor with `k = -1/2`
gives Kummer's equation with parameters `b+1+side*a` and `2b+2`. -/
def KummerReduction (a side : ℝ) : Prop :=
  ∀ (b : ℝ) (u : ℝ → ℝ), TwiceDifferentiable u →
    (Solution a side (a ^ 2 + a - b * (b + 1)) (fun t => prefactor b (-1 / 2) t * u t) ↔
      ∀ t > 0, t * deriv (deriv u) t + (2 * b + 2 - t) * deriv u t -
        (b + 1 + side * a) * u t = 0)

theorem main : ∀ a : ℝ, 0 < a → ∀ side : ℝ, side = 1 ∨ side = -1 →
    LimitPointAtZero a side ∧ LimitPointAtInfinity a side ∧ KummerReduction a side := by
  sorry

end OMA.S_mo_320161
