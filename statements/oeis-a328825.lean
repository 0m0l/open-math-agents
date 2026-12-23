import Mathlib

/-!
# A328825: Negative discriminants with form class group isomorphic to C_3 (negated).

Source: https://oeis.org/A328825
Credit: @GodGMN

The entry lists the positive integers `n` such that `-n` is a discriminant whose form class group
(the group of proper equivalence classes of primitive positive definite integral binary quadratic
forms `a x² + b x y + c y²` of discriminant `b² - 4ac = -n`) is isomorphic to `C_3`, and states:
"Conjecture: this sequence is finite and this is the full list." The listed terms are
23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379, 499, 547,
643, 652, 883, 907.

Since every group of order 3 is cyclic, the form class group of discriminant `-n` is isomorphic
to `C_3` exactly when the form class number `h(-n)` equals 3 (the entry itself notes "Also
negative discriminants with form class number 3"). By Gauss's reduction theory every proper
equivalence class of primitive positive definite forms contains exactly one reduced form, i.e.
one `(a, b, c)` with `|b| ≤ a ≤ c`, and `b ≥ 0` whenever `|b| = a` or `a = c`. Hence `h(-n)` is
the number of reduced primitive triples `(a, b, c)` with `b² - 4ac = -n`, which is how the class
number is defined below. If `-n` is not a discriminant (`n ≢ 0, 3 mod 4`) there are no such
triples and the count is `0`.
-/

namespace OMA.S_oeis_a328825

/-- The reduced primitive positive definite binary quadratic forms `(a, b, c)`, standing for
`a x² + b x y + c y²`, of discriminant `b² - 4ac = -n`. -/
def reducedForms (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {f | f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(n : ℤ) ∧
    Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1 ∧
    |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)}

/-- The form class number `h(-n)` of the discriminant `-n`. -/
noncomputable def classNumber (n : ℕ) : ℕ := (reducedForms n).ncard

theorem main :
    {n : ℕ | 0 < n ∧ classNumber n = 3} =
      {23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
        499, 547, 643, 652, 883, 907} := by
  sorry

end OMA.S_oeis_a328825
