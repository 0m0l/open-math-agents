import OMAStatements.S_oeis_a214758
import Mathlib

-- Credit: @caa1982 (merged disproof: Carmichael numbers 29341 < 46657 < 63973 in arithmetic progression).

open OMA.S_oeis_a214758 ArithmeticFunction

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214758.main) := by
  -- Korselt-type criterion via the Carmichael function: carmichael n ∣ n - 1 suffices.
  have K : ∀ n, 1 < n → ¬ n.Prime → carmichael n ∣ n - 1 → IsCarmichael n := fun n h1 hn ⟨k, hk⟩ =>
    ⟨h1, hn, fun b hb => by
      have := congrArg Units.val (congrArg (· ^ k) (pow_carmichael (ZMod.unitOfCoprime b hb)))
      simp only [← pow_mul, ← hk, one_pow, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
        Units.val_one] at this
      exact ((ZMod.natCast_eq_natCast_iff' _ 1 n).1 (by push_cast; exact this)).trans
        (Nat.mod_eq_of_lt h1)⟩
  have P : ∀ p, p.Prime → p ≠ 2 → carmichael p = p - 1 := fun p hp h2 => by
    simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h2
  intro h
  have := (h (13 * 37 * 97) (13 * 37 * 61) (7 * 13 * 19 * 37) ?_ ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num)).1
  · norm_num at this
  all_goals
    refine K _ (by norm_num) (by norm_num) ?_
    repeat rw [carmichael_mul]
    all_goals try simp (disch := norm_num) only [P]
    all_goals norm_num
