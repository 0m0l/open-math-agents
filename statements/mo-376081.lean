import Mathlib

/-!
# The cardinal and Newton extensions can differ

Source: https://mathoverflow.net/questions/376081

This is the independent question asking whether the two interpolation methods
coincide whenever both apply. We use the specified choice of the square for
the function in the partial fractions. The coefficient of a(k) for k>0 is
the sum of the two cardinal sine terms at k and -k: off the integers it is
((-1)^k sin(πt)/π) · (1/(t-k)+1/(t+k)).
The sinc terms also give the removable values at the integers.

The forward-difference recurrence below gives the ordinary Newton
coefficients, i.e. the kth forward difference evaluated at 0. The
generalized binomial is specified by the falling-factorial recurrence.
-/

namespace OMA.S_mo_376081

noncomputable def sample (n : ℕ) : ℝ := (1 / 2 : ℝ)^n

def forwardDiff : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, a => a
  | n + 1, a => fun k => forwardDiff n a (k + 1) - forwardDiff n a k

noncomputable def binomial (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => binomial t n * (t - n) / (n + 1)

noncomputable def newtonTerm (a : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  forwardDiff n a 0 * binomial t n

noncomputable def cardinalTerm (a : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => a 0 * Real.sinc (Real.pi * t)
  | n + 1 => a (n + 1) *
      (Real.sinc (Real.pi * (t - ((n : ℝ) + 1))) +
       Real.sinc (Real.pi * (t + ((n : ℝ) + 1))))

theorem main :
    (∀ t : ℝ, Summable (newtonTerm sample t) ∧ Summable (cardinalTerm sample t)) ∧
    (∑' n, newtonTerm sample (-1) n) = 2 ∧
    (∑' n, cardinalTerm sample (-1) n) = 1 / 2 := by
  sorry

end OMA.S_mo_376081
