import Mathlib

/-!
# OEIS A253897: The greedy sum-divides-product sequence starting at 3

Sources: https://oeis.org/A253897 and https://oeis.org/A127644

The example in A253897 conjectures that the start at 3 generates a
permutation of the positive integers.
-/

namespace OMA.S_oeis_a253897

/-- Append the least unused positive value for which the enlarged sum divides
the enlarged product. -/
noncomputable def next (terms : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ terms ∧ (terms.sum + m) ∣ (terms.prod * m)}

noncomputable def initialTerms : ℕ → List ℕ
  | 0 => [3]
  | k + 1 => initialTerms k ++ [next (initialTerms k)]

noncomputable def value (k : ℕ) : ℕ :=
  (initialTerms k).getD k 0

theorem main : Function.Injective value ∧
    Set.range value = {m : ℕ | 0 < m} := by
  sorry

end OMA.S_oeis_a253897
