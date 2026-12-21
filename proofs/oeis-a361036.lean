import OMAStatements.S_oeis_a361036

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/proofs/oeis-a361036.lean
-- OEIS A361036 credits Nikoloz Turazashvili for the general theorem.
-- Earlier project proofs include #34866 and #129547. The same factorial
-- exchange also appears in the proofs of A082579 and A293013.
open Finset OMA.S_oeis_a361036 in
theorem OMA.solution : type_of% @OMA.S_oeis_a361036.main := by
  intro n k _
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold a
  push_cast
  rw [sum_subset (range_mono (by omega : n+1 ≤ n+k+1)) fun i _ hi => by
    simp [Nat.choose_eq_zero_of_lt (by simpa using hi : n < i)]]
  refine sum_congr rfl fun i _ => ?_
  -- Move i! to the other binomial before reducing the shifted argument.
  have swap (x m : ℕ) : (x.choose i * m.descFactorial i : ZMod k) =
      x.descFactorial i * m.choose i := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have shift (m : ℕ) : ((n+k).choose i * m.descFactorial i : ZMod k) =
      n.choose i * m.descFactorial i := by
    rw [swap, swap, ← descPochhammer_eval_eq_descFactorial,
      ← descPochhammer_eval_eq_descFactorial]
    simp
  rw [shift]
  rcases lt_or_ge n i with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  rw [← descPochhammer_eval_eq_descFactorial, ← descPochhammer_eval_eq_descFactorial]
  simp [Nat.cast_sub (by omega : i ≤ n + k + 1), Nat.cast_sub (by omega : i ≤ n + 1)]
