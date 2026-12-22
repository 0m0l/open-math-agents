import Mathlib

/-!
# Non-integer double zeros of a Wilson-type function

Source: https://mathoverflow.net/questions/141666
Credit: @petepp2

For real `x ≥ 1` let `f(x) = sin(π (Γ(x) + 1) / ⌊x⌋)`. By Wilson's theorem the positive integer
zeros of `f` are exactly the primes. Let `t(x) = f(x) f(x + 2)`, whose integer double zeros
appear to be the smaller members of twin prime pairs.

Question 2: does `t` have positive double real zeros which are not integers? We formalize a
double zero as a point where `t` vanishes and has derivative `0`, and state the question in its
positive (existential) form.
-/

namespace OMA.S_mo_141666

/-- `f(x) = sin(π (Γ(x) + 1) / ⌊x⌋)`. -/
noncomputable def f (x : ℝ) : ℝ := Real.sin (Real.pi * (Real.Gamma x + 1) / ⌊x⌋)

/-- `t(x) = f(x) f(x + 2)`. -/
noncomputable def t (x : ℝ) : ℝ := f x * f (x + 2)

/-- MathOverflow 141666 (Q2): `t` has a double zero at some non-integer `x ≥ 1`. -/
theorem main : ∃ x : ℝ, 1 ≤ x ∧ x ∉ Set.range (Int.cast : ℤ → ℝ) ∧ t x = 0 ∧ HasDerivAt t 0 x := by
  sorry

end OMA.S_mo_141666
