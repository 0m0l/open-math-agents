import OMAStatements.S_oeis_a378143

-- Reduction oeis-a378143.R2 of A378143: a(n) is the smallest prime of the form (2*p)^(2^n) + 1 for some prime p.
-- Credit: @goncalomsdias
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch (main is fully proved here). For n ≥ 1 and a prime p ≠ 5, (2p)^2 ends in 4 or 6, so
-- (2p)^(2^n) ends in 4 or 6. Ending in 4 would make (2p)^(2^n) + 1 a multiple of 5 that is larger
-- than 5. So the least prime of the form ends in 7 unless its p is 5. If p = 5 gives the least prime
-- 10^(2^n) + 1, then 4^(2^n) + 1 (p = 2) and 6^(2^n) + 1 (p = 3) are both composite, being smaller
-- members of the form. Hence the conjecture follows from the OEIS-stated equivalent: whenever
-- 10^(2^n) + 1 is prime, 4^(2^n) + 1 or 6^(2^n) + 1 is prime. This is split at n = 13:
--   H1 (finite): 1 ≤ n ≤ 13. For n = 1 the Fermat prime 17 works. For 2 ≤ n ≤ 13,
--       10^(2^n) + 1 is composite, with a small prime factor or a failed base-3 Fermat test
--       (e.g. 73, 17, 353, 19841, 257, 10753, 1514497 for n = 2, 3, 4, 5, 7, 8, 9).
--       Kernel-checkable by binary modular exponentiation.
--   H2 (open core): n > 13. No 10^(2^n) + 1 with n ≥ 2 is known to be prime, but that is open.

namespace OMA.R_oeis_a378143_R2

/-- The OEIS-stated equivalent for `1 ≤ n ≤ 13` (a finite computation). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 13 → (10 ^ (2 ^ n) + 1).Prime →
    (4 ^ (2 ^ n) + 1).Prime ∨ (6 ^ (2 ^ n) + 1).Prime

/-- The OEIS-stated equivalent for `n > 13` (open). -/
def H2 : Prop :=
  ∀ n : ℕ, 13 < n → (10 ^ (2 ^ n) + 1).Prime →
    (4 ^ (2 ^ n) + 1).Prime ∨ (6 ^ (2 ^ n) + 1).Prime

theorem sq_mod_ten {p : ℕ} (h : p % 5 ≠ 0) :
    (2 * p) ^ 2 % 10 = 4 ∨ (2 * p) ^ 2 % 10 = 6 := by
  have h1 : (2 * p) % 10 = 2 * (p % 5) := by omega
  rw [Nat.pow_mod, h1]
  have : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases this with h2 | h2 | h2 | h2 <;> rw [h2] <;> norm_num

theorem pow_mod_ten {y : ℕ} (hy : y % 10 = 4 ∨ y % 10 = 6) :
    ∀ k : ℕ, y ^ (k + 1) % 10 = 4 ∨ y ^ (k + 1) % 10 = 6 := by
  intro k
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rcases hy with h' | h' <;> rw [h, h'] <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378143.main := by
  intro h1 h2 n hn m hm
  obtain ⟨⟨hmp, p, hp, rfl⟩, hlow⟩ := hm
  have hpos : 2 ^ n ≠ 0 := by positivity
  by_cases h5 : p = 5
  · subst h5
    exfalso
    have hcases : (4 ^ (2 ^ n) + 1).Prime ∨ (6 ^ (2 ^ n) + 1).Prime := by
      rcases le_or_gt n 13 with h | h
      · exact h1 n hn h (by simpa using hmp)
      · exact h2 n h (by simpa using hmp)
    rcases hcases with hq | hq
    · have hle := hlow ⟨hq, 2, Nat.prime_two, by norm_num⟩
      have : 4 ^ (2 ^ n) < (2 * 5) ^ (2 ^ n) := Nat.pow_lt_pow_left (by norm_num) hpos
      omega
    · have hle := hlow ⟨hq, 3, Nat.prime_three, by norm_num⟩
      have : 6 ^ (2 ^ n) < (2 * 5) ^ (2 ^ n) := Nat.pow_lt_pow_left (by norm_num) hpos
      omega
  · have hp5 : p % 5 ≠ 0 := by
      intro h
      have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd).symm
    have hx := pow_mod_ten (sq_mod_ten hp5) (2 ^ (n - 1) - 1)
    have hsub : 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
    rw [hsub, ← pow_mul] at hx
    have hexp' : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ']; congr 1; omega
    rw [hexp'] at hx
    have hbig : 16 ≤ (2 * p) ^ (2 ^ n) := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left (by have := hp.two_le; omega) 2
        _ ≤ (2 * p) ^ (2 ^ n) := Nat.pow_le_pow_right (by have := hp.two_le; omega)
            (by calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn)
    rcases hx with h4 | h6
    · exfalso
      have h5d : 5 ∣ (2 * p) ^ (2 ^ n) + 1 := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hmp).mp h5d
      omega
    · omega

end OMA.R_oeis_a378143_R2
