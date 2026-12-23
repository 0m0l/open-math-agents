import OMAStatements.S_oeis_a112000

-- Problem: A112000: One half of third column (k=2) of triangle A111999.
-- Upstream: formal-conjectures statements/oeis-a112000.lean:0 (declaration OMA.S_oeis_a112000.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: by induction on the column recurrences, 3 T(m+1,1) = 2m T(m+1,0) and
-- 9 T(m+2,2) = -(m+1) m (4m+5) T(m+1,0); with T(m+2,0) = -(2m+3) T(m+1,0) the conjectured
-- recurrence is a linear combination of these closed forms.
-- Successor indices are definitionally equal; use the recurrence directly and transfer
-- its closed forms to the rationals without additional index-normalization lemmas.

namespace P1A112000

open OMA.S_oeis_a112000

theorem e0 (m : ℕ) : T (m + 2) 0 = -(2 * ((m : ℤ) + 2) - 1) * T (m + 1) 0 := rfl

theorem L1 (m : ℕ) : 3 * T (m + 1) 1 = 2 * (m : ℤ) * T (m + 1) 0 := by
  induction m with
  | zero => rfl
  | succ j ih =>
    rw [T, T, if_neg (by omega)]
    push_cast
    linear_combination -(2 * j + 2) * ih

theorem L2 (m : ℕ) :
    9 * T (m + 2) 2 = -((m : ℤ) + 1) * (m : ℤ) * (4 * (m : ℤ) + 5) * T (m + 1) 0 := by
  induction m with
  | zero => rfl
  | succ j ih =>
    have l1 := L1 (j + 1)
    rw [T, T, if_neg (by omega)]
    push_cast at l1 ⊢
    linear_combination -(2 * j + 3) * (ih + 3 * l1 + 6 * (j + 1) * e0 j)

end P1A112000

open OMA.S_oeis_a112000 P1A112000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a112000.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have x := congrArg ((↑) : ℤ → ℚ) (L2 (j + 2))
  have y := congrArg ((↑) : ℤ → ℚ) (L2 (j + 1))
  have z := congrArg ((↑) : ℤ → ℚ) (e0 (j + 1))
  unfold a
  push_cast at x y z ⊢
  linear_combination 1 / 18 * ((j + 1) * (4 * j + 9) * x
    + (2 * j + 5) * (j + 3) * (4 * j + 13) * y
    - (j + 1) * (4 * j + 9) * (j + 3) * (j + 2) * (4 * j + 13) * z)


