import OMAStatements.S_oeis_a245691
import Mathlib

/-!
# A245691: the 6-trajectory and the Collatz trajectory have the same first hitting times

Original solution: @rpabani (PR 38125). Previous version: @rexmhall09 (PR 40137).
Shorter version, same argument. Decode a state x as collatz(x/3) if 3 | x and
as x otherwise. For n > 1, step^j(3n) stays above 1 and decodes to collatz^(j+1)(n), since decoding
intertwines step with collatz. A state x > 1 decodes to 1 exactly when x = 6. Hence the two index
sets agree (index 0 lies in neither), and so do their least elements.
-/

open OMA.S_oeis_a245691 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245691.main := by
  intro n hn k
  have t (j : ℕ) : 1 < step^[j] (3 * n) ∧ (if step^[j] (3 * n) % 3 = 0 then
      collatz (step^[j] (3 * n) / 3) else step^[j] (3 * n)) = collatz^[j + 1] n := by
    induction j with
    | zero => simp [collatz]; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
      have := ih.1
      generalize step^[j] (3 * n) = x at *
      unfold step collatz; split_ifs <;> omega
  suffices {j : ℕ | 1 ≤ j ∧ T n j = 6} = {j : ℕ | collatz^[j] n = 1} by rw [this]
  ext (_ | j)
  · simp; omega
  · simp only [Set.mem_setOf_eq, T, ← (t j).2]
    have := (t j).1
    generalize step^[j] (3 * n) = x at *
    unfold collatz; split_ifs <;> omega
