import Mathlib

/-!
Source: https://mathoverflow.net/questions/124851

The mathematical question is whether one can always reverse the passage from
an ODE to a recurrence obtained by substituting a power series solution.
We take a power series solution to mean an actual solution near the expansion
point, given there by a convergent ordinary power series.

The universal claim tested here is that even for real autonomous first-order
polynomial recurrences, every solution sequence is the coefficient sequence
of a convergent local power series solution to some real ODE of positive,
finite order. A failure for this class of recurrences answers the universal
question in the negative under the convergent power series interpretation.
The origin is the expansion point and the initial value is the constant term.
The ODE can depend on the sequence and its right-hand side is unrestricted.
-/

namespace OMA.S_mo_124851

/-- The series with coefficients `a` gives a solution of an ODE of order
`k + 1` on an open interval about zero. -/
def HasPowerSeriesODESolution (a : ℕ → ℝ) : Prop :=
  ∃ (r : ℝ) (f : ℝ → ℝ) (k : ℕ) (F : ℝ → (Fin (k + 1) → ℝ) → ℝ),
    0 < r ∧ ∀ x : ℝ, |x| < r →
      HasSum (fun n : ℕ => a n * x ^ n) (f x) ∧
        HasDerivAt (iteratedDeriv k f)
          (F x (fun j => iteratedDeriv j.val f x)) x

theorem main :
    ∀ (P : Polynomial ℝ) (a : ℕ → ℝ),
      (∀ n : ℕ, a (n + 1) = P.eval (a n)) → HasPowerSeriesODESolution a := by
  sorry

end OMA.S_mo_124851
