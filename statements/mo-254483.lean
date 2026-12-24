import Mathlib

/-!
# Quasiprimes in arithmetic progressions
Source: https://mathoverflow.net/questions/254483
Credit: @jaredwilder

READING CHOICES:
- The parameter x is real and q is a positive integer modulus, as in the source.
- The sum over n ≤ x runs over positive integers from 1 through floor x.
- Lambda_z uses Mathlib's arithmetic Möbius function, with real logarithms and strict d > z.
- The squared absolute values are plain real squares because Lambda_z is real-valued.
- At most a constant times x²/q is formalized by one constant C > 0 and a sufficiently-large-x threshold X0.
- The source specifies x/q ≤ z ≤ x but no stronger restriction on q; the literal range includes q = x.
-/

namespace OMA.S_mo_254483
open Finset

noncomputable def quasiLambda (z : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun (d : ℕ) => z < (d : ℝ)),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((d : ℝ) / z)

noncomputable def residueMoment (x q : ℕ) (z : ℝ) : ℝ :=
  ∑ a ∈ Finset.range q,
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a), quasiLambda z n) ^ 2

noncomputable def residueMomentAtReal (x : ℝ) (q : ℕ) (z : ℝ) : ℝ :=
  residueMoment ⌊x⌋₊ q z

/-- The source's proposed absolute-constant asymptotic upper bound. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ (x : ℝ) (q : ℕ) (z : ℝ),
      X0 ≤ x → 0 < x → 0 < q → x / (q : ℝ) ≤ z → z ≤ x →
      residueMomentAtReal x q z ≤ C * x ^ 2 / (q : ℝ) := by
  sorry

end OMA.S_mo_254483
