import OMAStatements.S_oeis_a262534

/- OEIS A262534. Nielsen and Israel (2016) gave the complete classification
   on OEIS, using binary digits. Statement and first bounded proof by @xor2k
   (#22650, #23198). This proof by @green87945 builds on their Euler argument
   and the halving and squaring steps of @nikkkitp (#49249). To remove the
   cutoff, use Euler's factor 641 of the sixth Fermat number. -/

open Nat OMA.S_oeis_a262534

private theorem half (n : ℕ) (h : 2 * n.totient = n) (hn : 0 < n) :
    ∃ a : ℕ, n = 2 ^ (a + 1) := by
  induction n using Nat.strong_induction_on
  next n ih =>
    obtain ⟨m, rfl⟩ : 2 ∣ n := ⟨_, h.symm⟩
    rcases Nat.even_or_odd m with e | o
    · rw [totient_two_mul_of_even e] at h
      obtain ⟨a, rfl⟩ := ih m (by omega) (by omega) (by omega)
      exact ⟨a + 1, (pow_succ' ..).symm⟩
    · rw [totient_two_mul_of_odd o] at h
      refine ⟨0, ?_⟩
      by_contra!
      have := totient_lt m (by omega)
      omega

-- Divisibility of Mersenne numbers detects divisibility of the exponents.
private theorem mersenneDvd (b c : ℕ) : 2 ^ b - 1 ∣ 2 ^ c - 1 ↔ b ∣ c := by
  rw [Nat.dvd_iff_mod_eq_zero, pow_sub_one_mod_pow_sub_one, Nat.dvd_iff_mod_eq_zero,
    Nat.sub_eq_zero_iff_le, ← pow_zero (2 : ℕ), Nat.pow_le_pow_iff_right (by decide)]
  omega

-- For the odd arguments, adjoin one coprime Fermat prime at a time.
private theorem row (i : ℕ) (hi : i < 6) :
    totient (2 ^ (2 ^ i) - 1) = 2 ^ (2 ^ i - 1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    let x := 2 ^ (2 ^ i)
    have h : i ≤ 4 := by omega
    have p : (x + 1).Prime := by unfold x; interval_cases i <;> norm_num
    have c : Coprime (x - 1) (x + 1) := by unfold x; interval_cases i <;> decide
    rw [show 2 ^ (2 ^ (i + 1)) - 1 = (x - 1) * (x + 1) by unfold x; interval_cases i <;> decide,
      totient_mul c, totient_prime p, ih (by omega)]
    unfold x
    interval_cases i <;> decide

/-- The entire sequence consists of the first six Fermat numbers. -/
theorem OMA.a262534_all (k : ℕ) : InA262534 k ↔ ∃ i : Fin 6, k = 2 ^ (2 ^ i.val) + 1 := by
  constructor
  · rintro ⟨hk, f, g⟩
    obtain ⟨a, ha⟩ := half _ g (by omega)
    have hm : k - 2 = 2 ^ (a + 1) - 1 := by omega
    have c : Coprime 2 (k - 2) := coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    have d := (modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.pow_totient c).symm
    have t : totient (k - 2) = 2 ^ a := by simp [f, ha, totient_prime_pow_succ prime_two]
    rw [t, hm, mersenneDvd] at d
    obtain ⟨i, _, e⟩ := (dvd_prime_pow prime_two).mp d
    -- Every later candidate has 641 dividing k - 2, so 5 divides the totient of k - 2.
    have hi : i < 6 := by
      by_contra!
      have u : 641 ∣ k - 2 := by
        rw [hm, e]
        exact (by decide : 641 ∣ 2 ^ 64 - 1).trans
          ((mersenneDvd 64 _).mpr (Nat.pow_dvd_pow 2 this))
      have v := totient_dvd_of_dvd u
      rw [t, totient_prime (by norm_num : Nat.Prime 641)] at v
      have := prime_five.dvd_of_dvd_pow ((by decide : 5 ∣ 640).trans v)
      omega
    rw [e] at ha
    exact ⟨⟨i, hi⟩, by dsimp; omega⟩
  · rintro ⟨⟨i, h⟩, rfl⟩
    have r := row i h
    have s := totient_prime_pow prime_two (show 0 < 2 ^ i by positivity)
    unfold InA262534
    dsimp
    interval_cases i <;> norm_num at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a262534.main := by
  intro k
  rw [OMA.a262534_all]
  simp [Fin.exists_fin_succ]
  omega
