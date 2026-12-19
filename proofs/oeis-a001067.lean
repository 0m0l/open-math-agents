import OMAStatements.S_oeis_a001067
import Mathlib.Tactic

-- OEIS A001067, offset 1: the tenth absolute numerator is 283 * 617.
-- https://oeis.org/A001067
-- Previous proofs: @eliayousf, @takanashi898, @BulletproofXXII.

open OMA.S_oeis_a001067

private def values (n : ℕ) : ℚ :=
  ([1, 1/2, 1/6, 0, -1/30, 0, 1/42, 0, -1/30, 0, 5/66, 0, -691/2730, 0, 7/6, 0,
    -3617/510, 0, 43867/798, 0, -174611/330] : List ℚ).getD n 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001067.main) := by
  have recurrence : ∀ n : Fin 21, 1 - ∑ k ∈ Finset.range n.val,
      n.val.choose k / (n.val - k + 1) * values k = values n := by decide +kernel
  have bern (n : ℕ) (hn : n < 21) : bernoulli' n = values n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [bernoulli'_def, ← recurrence ⟨n, hn⟩]
      congr 1
      exact Finset.sum_congr rfl fun k hk => by
        have h := Finset.mem_range.mp hk
        rw [ih k h (h.trans hn)]
  have bad : absNumerator 10 = 174611 := by
    unfold absNumerator
    rw [show (2 : ℕ) * 10 = 20 by decide, bernoulli_eq_bernoulli'_of_ne_one (by decide),
      bern 20 (by decide)]
    decide +kernel
  intro claim
  exact (by norm_num : ¬ (174611 = 1 ∨ Nat.Prime 174611)) (bad ▸ claim 10 (by decide))
