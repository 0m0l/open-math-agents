import OMAStatements.S_oeis_a068689

/-!
Shortening the common-modulus proof on main (earlier versions #6786 and #31314).
Cino Hilliard's claim for Amarnath Murthy's A068689.
The table chooses a proper divisor before we reduce the decimal power.
-/

open OMA.S_oeis_a068689

theorem OMA.solution : type_of% @OMA.S_oeis_a068689.main := by
  intro d k hd _ hp
  by_contra hn
  have T : ∀ d < 10, ∀ j < 6, ¬ (d = 1 ∨ d = 2 ∨ d = 8) →
      ∃ p < 14, 2 ≤ p ∧ p ∣ 3003 ∧ p ∣ sandwich d j := by decide
  obtain ⟨p, h, l, a, b⟩ := T d hd _ (Nat.mod_lt k (by decide : 0 < 6)) hn
  have e : 10 ^ 6 ≡ 1 [MOD 27027] := by decide
  have u := (e.pow (k / 6)).mul_left (10 ^ (k % 6))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at u
  have : 0 < 10^k := by positivity
  have : 0 < 10^(k%6) := by positivity
  refine Nat.not_prime_of_dvd_of_lt ?_ l ?_ hp
  · refine (Nat.ModEq.dvd_iff (m := 3003) ?_ a).mpr b
    unfold sandwich
    simp only [pow_succ]
    exact ((((u.of_dvd (by decide : 3003 ∣ 27027)).mul_right 10).mul_left 9).add
      (((show (10^k-1)/9 ≡ (10^(k%6)-1)/9 [MOD 3003] from by
        unfold Nat.ModEq at *; omega).mul_left d).mul_left 10)).add_right 9
  · unfold sandwich
    rw [pow_succ]
    omega

