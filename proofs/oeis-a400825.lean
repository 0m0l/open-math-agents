import OMAStatements.S_oeis_a400825
import Mathlib

/-
N = 4 m + 1 with m = (2^k - 1) 2^(k+2). Let r be the least prime factor of a composite N.
In ZMod r, x = 2^(2^k - 1) has x^(2^(k+2)) = -1, so its order is 2^(k+3), which divides r - 1.
Then r ^ 2 is at least (2^(k+3) + 1) ^ 2, which exceeds N.
-/

open Nat ZMod OMA.S_oeis_a400825 in
theorem OMA.solution : type_of% @OMA.S_oeis_a400825.main := by
  intro k _ h
  by_contra p
  obtain ⟨n, hn⟩ := le.dest (Nat.one_lt_two_pow (by omega : k ≠ 0))
  have e : N k = 4 * ((n + 1) * 2 ^ (k + 2)) + 1 := by simp [N, pow_add, ← hn]; ring
  generalize N k = M at *
  simp [e] at h
  have := Fact.mk (minFac_prime (n := M) (by simp [e]))
  have f := Fact.mk (this.1.two_le.lt_of_ne' (mt M.minFac_eq_two_iff.1 (by omega)))
  have c := congrArg (castHom M.minFac_dvd (ZMod M.minFac)) h
  simp [pow_mul, map_ofNat, -castHom_apply] at c
  have d := orderOf_eq_prime_pow (c ▸ neg_one_ne_one) (by simp [pow_succ _ (k + 2), pow_mul, c]) ▸ orderOf_dvd_card_sub_one fun z => by simp [z] at c
  rw [pow_succ, pow_add, ← hn] at d e
  nlinarith [minFac_sq_le_self (by omega) p, show 8 * n + 17 ≤ M.minFac by have := f.1; have := le_of_dvd (by omega) d; omega]
