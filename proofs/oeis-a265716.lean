import OMAStatements.S_oeis_a265716
import Mathlib

-- A265716: bitwise implication n -> 2n equals (A003817(n) - n) OR 2n.
-- Statement: statements/oeis-a265716.lean (declaration OMA.S_oeis_a265716.main)
-- Credit: @Nursec22b (shorter proof; first proof by @ivillar, PR 13070)
-- Proof idea: with L = size n, both 2^(L+1)-1-n and 2n split off the top bit 2^L as an OR,
-- so the two sides agree because OR is associative, commutative and idempotent.
open Nat OMA.S_oeis_a265716

theorem OMA.solution : type_of% @OMA.S_oeis_a265716.main := by
  intro n
  by_cases h : n = 0
  · subst h; rfl
  have s : size (2 * n) = _ := size_bit (b := false) (n := n) (by simp [bit, h])
  have p := lt_size.1 (s ▸ lt_succ_self _)
  have q := lt_size_self n
  have t r (g : r < 2 ^ size n) := two_pow_add_eq_or_of_lt g 1
  rw [a, impl, A003817, if_neg h, s, show 2 ^ succ _ - 1 - n = 2 ^ size n * 1 + (2 ^ size n - 1 - n) by omega,
    show 2 * n = 2 ^ size n * 1 + (2 * n - 2 ^ size n) by omega, t _ (by omega), t _ (by omega)]
  ac_rfl
