import Mathlib

/-!
# The first partial derivative of the Hurwitz zeta function

Source: https://mathoverflow.net/questions/93406
Question by Anixx.
Credit: @Cameron-Lyons

The question asks for nonexpressibility and does not specify a syntax.
We use the differential-algebra interpretation, with p as the variable and
q as parameter. We allow a larger class than elementary operations on the
usual fixed-order zeta functions. We allow any number of orders, positive
real rescalings and real translations of p, as in the duplication formula.
Even arbitrary holomorphic solutions of the same shift equation are allowed.

A formula can use finitely many auxiliary analytic germs satisfying a system
of polynomial differential equations over these functions. This includes
elementary towers. For example, adjoin a reciprocal v of f using v' = -v² f',
an exponential u using u' = u f', and any local logarithm using l' = v f'.
An algebraic branch P(p,y) = 0 at a simple root uses the reciprocal of P_y
and implicit differentiation. The base is closed under p differentiation
after allowing constant multiples and shifted orders. All identities are
local, so branch choices are permitted at any ordinary point of the formula.

We prove impossibility for every fixed q in the half-plane of absolute
convergence. This excludes a general identity in q and p of this kind.
This interpretation does not require arbitrary substitutions of functions
of p into the order of another zeta function.
-/

namespace OMA.S_mo_93406

open Filter Set
open scoped Topology

/-- The defining series. Mathlib's periodic-parameter function is on the real
unit circle, whereas the argument p here ranges over a complex domain. -/
noncomputable def Z (q p : ℂ) : ℂ := ∑' n : ℕ, (p + n) ^ (-q)

/-- The right and upper half-planes together, using a common branch. -/
def domain (a : ℝ) : Set ℂ := {z | a < z.re ∨ 0 < z.im}

/-- This includes ζ(t,·) for any fixed order t other than the pole. -/
def ShiftLaw (t : ℂ) (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F (domain 0) ∧
    ∀ z ∈ domain 0, F z = F (z + 1) + z ^ (-t)

/-- Polynomials in auxiliary functions, p and the allowed zeta values.
The cutoff a permits negative translations wherever the arguments are regular. -/
inductive Expr (a : ℝ) {d : ℕ} (y : Fin d → ℂ → ℂ) : (ℂ → ℂ) → Prop
  | const (c : ℂ) : Expr a y (fun _ => c)
  | arg : Expr a y (fun p => p)
  | aux (i : Fin d) : Expr a y (y i)
  | zeta (t : ℂ) (F : ℂ → ℂ) (r b : ℝ) (hr : 0 < r) (hb : 0 ≤ r * a + b)
      (hF : ShiftLaw t F) : Expr a y (fun p => F (r * p + b))
  | add {f g : ℂ → ℂ} : Expr a y f → Expr a y g → Expr a y (fun p => f p + g p)
  | mul {f g : ℂ → ℂ} : Expr a y f → Expr a y g → Expr a y (fun p => f p * g p)

/-- A local expression over the zeta functions in a finitely generated
differential algebra of analytic germs. -/
def Expressible (a : ℝ) (p : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (d : ℕ) (y : Fin d → ℂ → ℂ),
    (∀ i, AnalyticAt ℂ (y i) p) ∧
    (∀ i, ∃ g, Expr a y g ∧ deriv (y i) =ᶠ[𝓝 p] g) ∧
    ∃ g, Expr a y g ∧ f =ᶠ[𝓝 p] g

theorem main :
    ∀ q : ℂ, 1 < q.re →
      ShiftLaw q (Z q) ∧
      (∀ p ∈ domain 0, DifferentiableAt ℂ (fun t => Z t p) q) ∧
      ∀ a : ℝ, 0 ≤ a → ∀ p ∈ domain a,
        ¬ Expressible a p (fun z => deriv (fun t => Z t z) q) := by
  sorry

end OMA.S_mo_93406
