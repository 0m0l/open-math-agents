import Mathlib

/-!
# Binary quartic forms fixed by a large matrix

Source: https://mathoverflow.net/questions/232824/binary-quartic-forms-fixed-by-a-large-matrix

We state the expected zero count above the threshold in Stanley Yao Xiao's
March 20, 2016 comment. The count vanishes exactly when there are no such forms,
whether one counts forms or their integral equivalence classes.

The invariants and height use Bhargava and Shankar's normalization, as in
https://arxiv.org/pdf/1702.07407, §1, equations (1.1)–(1.2).
We use Gauss reduction for definite forms (up to sign) and nonsquare indefinite
forms. Gauss treats square determinants separately in *Disquisitiones
Arithmeticae*, Articles 206–212. For the split case we use the representatives
of Tsang and Xiao, equation (1.11). The counterexample has nonsquare discriminant.
-/

namespace OMA.S_mo_232824

open Polynomial

/-- Integral coefficients of `a x⁴ + b x³ y + c x² y² + d x y³ + e y⁴`. -/
structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

noncomputable def Quartic.eval (f : Quartic) (x y : ℝ) : ℝ :=
  f.a * x ^ 4 + f.b * x ^ 3 * y + f.c * x ^ 2 * y ^ 2 +
    f.d * x * y ^ 3 + f.e * y ^ 4

noncomputable def Quartic.dehomogenize (f : Quartic) : ℚ[X] :=
  C (f.a : ℚ) * X ^ 4 + C (f.b : ℚ) * X ^ 3 + C (f.c : ℚ) * X ^ 2 +
    C (f.d : ℚ) * X + C (f.e : ℚ)

/-- The leading coefficient condition excludes a factor of `y` before setting `y = 1`. -/
def Quartic.IrreducibleOverQ (f : Quartic) : Prop :=
  f.a ≠ 0 ∧ Irreducible f.dehomogenize

def Quartic.invariantI (f : Quartic) : ℤ := 12 * f.a * f.e - 3 * f.b * f.d + f.c ^ 2

def Quartic.invariantJ (f : Quartic) : ℤ :=
  72 * f.a * f.c * f.e + 9 * f.b * f.c * f.d - 27 * f.a * f.d ^ 2 -
    27 * f.b ^ 2 * f.e - 2 * f.c ^ 3

noncomputable def Quartic.height (f : Quartic) : ℝ :=
  max (|(f.invariantI : ℝ)| ^ 3) ((f.invariantJ : ℝ) ^ 2 / 4)

/-- Integral coefficients of `α x² + β xy + γ y²`. -/
structure Quadratic where
  α : ℤ
  β : ℤ
  γ : ℤ

def Quadratic.disc (q : Quadratic) : ℤ := q.β ^ 2 - 4 * q.α * q.γ

def Quadratic.Primitive (q : Quadratic) : Prop := Int.gcd (Int.gcd q.α q.β) q.γ = 1

private def positiveReduced (a b c : ℤ) : Prop :=
  0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ (|b| = a ∨ a = c → 0 ≤ b)

/-- Gauss reduction in the nonsplit cases and the Tsang–Xiao split representatives. -/
def Quadratic.GaussReduced (q : Quadratic) : Prop :=
  (q.disc < 0 ∧
    (positiveReduced q.α q.β q.γ ∨ positiveReduced (-q.α) (-q.β) (-q.γ))) ∨
  (0 < q.disc ∧ ¬ IsSquare q.disc ∧
    |2 * |(q.α : ℝ)| - Real.sqrt (q.disc : ℝ)| < (q.β : ℝ) ∧
    (q.β : ℝ) < Real.sqrt (q.disc : ℝ)) ∨
  (q.γ = 0 ∧ 0 < q.α ∧ q.α ≤ q.β)

/-- Invariance under the source's real substitution matrix `U(α, β, γ)`. -/
def Quartic.FixedBy (f : Quartic) (q : Quadratic) : Prop :=
  ∀ x y : ℝ,
    f.eval (((q.β : ℝ) * x + 2 * q.γ * y) / Real.sqrt |(q.disc : ℝ)|)
      ((-2 * (q.α : ℝ) * x - q.β * y) / Real.sqrt |(q.disc : ℝ)|) = f.eval x y

/-- The predicted vanishing of the count for a sufficiently large constant times `Z^(1/6)`. -/
theorem main : ∃ C Z₀ : ℝ, 0 < C ∧ 0 < Z₀ ∧
    ∀ (Z : ℝ), Z₀ ≤ Z → ∀ (f : Quartic) (q : Quadratic),
      f.IrreducibleOverQ → f.height ≤ Z → q.Primitive → q.GaussReduced → f.FixedBy q →
      |(q.disc : ℝ)| ≤ C * Real.rpow Z (1 / 6 : ℝ) := by
  sorry

end OMA.S_mo_232824
