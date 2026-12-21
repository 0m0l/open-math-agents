import Mathlib

namespace OMA.S_oeis_a387201

open Finset

/-- The common center for the terms indexed by exponents in A387197
and A387201. -/
def center (k : ℕ) : ℕ := 32 * 3 ^ k

/-- The Dan numbers, as used in A027856. -/
def dan (n : ℕ) : Prop :=
  n ≠ 0 ∧ n.primeFactors ⊆ ({2, 3} : Finset ℕ) ∧
  (n - 1).Prime ∧ (n + 1).Prime
instance : DecidablePred dan := fun n => by unfold dan; infer_instance

/-- The explicitly conjectured intersection at k = 4, with the cited
center and its one-based position as a Dan number. -/
theorem main : (center 4 - 1).Prime ∧ (center 4 + 1).Prime ∧
    center 4 = 2592 ∧
    #{n ∈ range 2592 | dan n} = 9 := by
  sorry

end OMA.S_oeis_a387201
