import OMAStatements.S_oeis_a293013

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/proofs/oeis-a293013.lean
open Finset OMA.S_oeis_a293013 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293013.main := by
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
  cases i with
  | zero => simp
  | succ i =>
    rw [← descPochhammer_eval_eq_descFactorial, ← descPochhammer_eval_eq_descFactorial]
    simp [Nat.cast_sub h, Nat.cast_sub (by omega : i + 1 ≤ n + k), ← Nat.add_assoc]
