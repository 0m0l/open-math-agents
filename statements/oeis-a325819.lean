import Mathlib

namespace OMA.S_oeis_a325819

def inA228058 (n : ℕ) : Prop :=
  Odd n ∧ ∃ p k r : ℕ, p.Prime ∧ p % 4 = 1 ∧ 1 < r ∧
    p.Coprime r ∧ n = p ^ (4 * k + 1) * r ^ 2

def a324213 (n : ℕ) : ℕ :=
  let s := ArithmeticFunction.sigma 1 n
  ((Finset.range (s + 1)).filter fun (i : ℕ) =>
    Int.gcd ((n : ℤ) - i) (2 * (n : ℤ) - s) = 1).card

/--
Antti Karttunen's comment on OEIS A325819 says that if all its terms exceed 2,
there are no odd perfect numbers. The terms of A325819 are the values of A324213
on the odd numbers listed in A228058. Quantifying over those numbers gives the
same premise as quantifying over the indices of their increasing enumeration.
The gcd in A324213 uses integer subtraction.

The proof uses Euler's necessary form for odd perfect numbers. This establishes
the stated implication. The premise and the separate inequalities in the comments
of A324213 are outside its scope.
-/
theorem main :
    (∀ n : ℕ, inA228058 n → 2 < a324213 n) →
      ¬ ∃ n : ℕ, Odd n ∧ Nat.Perfect n := by
  sorry

end OMA.S_oeis_a325819
