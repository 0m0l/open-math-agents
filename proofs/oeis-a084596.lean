import OMAStatements.S_oeis_a084596

open OMA.S_oeis_a084596

-- simp turns encard = 1 into a unique zero of a014085 and the prime condition into a014085 m being nonzero;
-- with a014085 0 = 0 (rfl), grind closes the remaining first-order logic.
theorem OMA.solution : type_of% @OMA.S_oeis_a084596.main := by
  have : a014085 0 = 0 := rfl
  simp [a084596, Set.encard_eq_one, Set.eq_singleton_iff_unique_mem, ← show ∀ m, a014085 m ≠ 0 ↔ ∃ p, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ p.Prime by simp [a014085]]
  grind
