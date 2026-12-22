import OMAReductions.R_mse_3219050_R1_H3_R1

/-!
# Sieve of mse-3219050.R1.H3.R1.H2 by the primes 17, 19, 73, and 241

For n ≡ 9 (mod 12) with n ≠ 9, we have n ≥ 21, so 2^n - n > 241.
* Modulo 17: 2^4 ≡ -1 (mod 17), so for every n ≡ 1 (mod 4), 2^n ≡ ±2 (mod 17),
  excluding n % 17 ∈ {2, 15}.
* Modulo 241: 2^12 ≡ -1 (mod 241), so for every n ≡ 9 (mod 12), 2^n ≡ ±30 (mod 241),
  excluding n % 241 ∈ {30, 211}.
* Modulo 19 (period 18) and modulo 73 (period 9): splitting n > 9 by n % 9 ∈ {0, 3, 6}
  excludes two residues mod 19 and two residues mod 73 in each branch.
-/

namespace OMA.R_mse_3219050_R1_H3_R1_H2_R1

private lemma pow_mod_period (p k n : ℕ) (hp : 2 ≤ p) (h : 2 ^ k % p = 1) :
    2 ^ n % p = 2 ^ (n % k) % p := by
  conv_lhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h, one_pow]
  rw [Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

private lemma two_pow_sub_gt (n : ℕ) (hn : 15 ≤ n) : 241 < 2 ^ n - n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    omega

private lemma not_both_prime_of_mod {p n : ℕ} (hp : p.Prime) (hgt : p < 2 ^ n - n)
    (hmod : 2 ^ n % p = n % p ∨ (2 ^ n % p + n % p) % p = 0)
    (hsub : (2 ^ n - n).Prime) (hadd : (2 ^ n + n).Prime) : False := by
  rcases hmod with h1 | h2
  · have hdvd : p ∣ 2 ^ n - n := by
      have hle : n ≤ 2 ^ n := by omega
      have : (2 ^ n - n) % p = 0 := by
        have he : n + (2 ^ n - n) = 2 ^ n := Nat.add_sub_of_le hle
        have h0 : (n % p + (2 ^ n - n) % p) % p = n % p := by
          rw [← Nat.add_mod, he, h1]
        have hlt1 : n % p < p := Nat.mod_lt n hp.pos
        have hlt2 : (2 ^ n - n) % p < p := Nat.mod_lt _ hp.pos
        by_contra hne
        rcases le_or_gt p (n % p + (2 ^ n - n) % p) with hge | hlt
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt hlt] at h0; omega
      exact Nat.dvd_of_mod_eq_zero this
    exact Nat.not_prime_of_dvd_of_lt hdvd hp.two_le hgt hsub
  · have hdvd : p ∣ 2 ^ n + n := by
      rw [← Nat.add_mod] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    exact Nat.not_prime_of_dvd_of_lt hdvd hp.two_le (by omega) hadd

private lemma sieve_pair {p r1 r2 n : ℕ} (hp : p.Prime) (hgt : p < 2 ^ n - n)
    (hsum : r1 + r2 = p) (hr : 2 ^ n % p = r1 ∨ 2 ^ n % p = r2)
    (hsub : (2 ^ n - n).Prime) (hadd : (2 ^ n + n).Prime) :
    n % p ≠ r1 ∧ n % p ≠ r2 := by
  constructor <;> intro hm
  · rcases hr with h | h
    · exact not_both_prime_of_mod hp hgt (Or.inl (by rw [h, hm])) hsub hadd
    · exact not_both_prime_of_mod hp hgt (Or.inr (by rw [h, hm, add_comm, hsum, Nat.mod_self])) hsub hadd
  · rcases hr with h | h
    · exact not_both_prime_of_mod hp hgt (Or.inr (by rw [h, hm, hsum, Nat.mod_self])) hsub hadd
    · exact not_both_prime_of_mod hp hgt (Or.inl (by rw [h, hm])) hsub hadd

/-- Remaining n ≡ 9 (mod 12), n > 9, with n ≡ 0 (mod 9), after sieving by 5, 7, 13, 17, 19, 73, 241. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n % 12 = 9 → n % 9 = 0 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
    n % 13 ≠ 5 → n % 13 ≠ 8 → n % 17 ≠ 2 → n % 17 ≠ 15 → n % 19 ≠ 1 → n % 19 ≠ 18 →
    n % 73 ≠ 1 → n % 73 ≠ 72 → n % 241 ≠ 30 → n % 241 ≠ 211 →
    (2 ^ n - n).Prime → (2 ^ n + n).Prime → False

/-- Remaining n ≡ 9 (mod 12), n > 9, with n ≡ 3 (mod 9), after sieving by 5, 7, 13, 17, 19, 73, 241. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → n % 12 = 9 → n % 9 = 3 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
    n % 13 ≠ 5 → n % 13 ≠ 8 → n % 17 ≠ 2 → n % 17 ≠ 15 → n % 19 ≠ 8 → n % 19 ≠ 11 →
    n % 73 ≠ 8 → n % 73 ≠ 65 → n % 241 ≠ 30 → n % 241 ≠ 211 →
    (2 ^ n - n).Prime → (2 ^ n + n).Prime → False

/-- Remaining n ≡ 9 (mod 12), n > 9, with n ≡ 6 (mod 9), after sieving by 5, 7, 13, 17, 19, 73, 241. -/
def H3 : Prop :=
  ∀ n : ℕ, 9 < n → n % 12 = 9 → n % 9 = 6 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
    n % 13 ≠ 5 → n % 13 ≠ 8 → n % 17 ≠ 2 → n % 17 ≠ 15 → n % 19 ≠ 7 → n % 19 ≠ 12 →
    n % 73 ≠ 9 → n % 73 ≠ 64 → n % 241 ≠ 30 → n % 241 ≠ 211 →
    (2 ^ n - n).Prime → (2 ^ n + n).Prime → False

theorem main : H1 → H2 → H3 → OMA.R_mse_3219050_R1_H3_R1.H2 := by
  intro h1 h2 h3 n h12 h52 h53 h71 h76 h135 h138 hsub hadd
  by_cases hn9 : n = 9
  · exact hn9
  exfalso
  have hn15 : 15 ≤ n := by clear h52 h53 h71 h76 h135 h138 hsub hadd; omega
  have hn_gt9 : 9 < n := by clear h52 h53 h71 h76 h135 h138 hsub hadd hn15; omega
  have hgt : 241 < 2 ^ n - n := two_pow_sub_gt n hn15
  have h17 : n % 17 ≠ 2 ∧ n % 17 ≠ 15 := by
    have hpow := pow_mod_period 17 8 n (by decide) (by decide)
    have h8 : n % 8 = 1 ∨ n % 8 = 5 := by clear h52 h53 h71 h76 h135 h138 hsub hadd hn9 hn15 hn_gt9 hgt hpow; omega
    have hr : 2 ^ n % 17 = 2 ∨ 2 ^ n % 17 = 15 := by rcases h8 with h8 | h8 <;> rw [hpow, h8] <;> decide
    exact sieve_pair (by norm_num) (lt_trans (by decide : 17 < 241) hgt) (by decide) hr hsub hadd
  have h241 : n % 241 ≠ 30 ∧ n % 241 ≠ 211 := by
    have hpow := pow_mod_period 241 24 n (by decide) (by norm_num)
    have h24 : n % 24 = 9 ∨ n % 24 = 21 := by clear h52 h53 h71 h76 h135 h138 hsub hadd hn9 hn15 hn_gt9 hgt hpow h17; omega
    have hr : 2 ^ n % 241 = 30 ∨ 2 ^ n % 241 = 211 := by rcases h24 with h24 | h24 <;> rw [hpow, h24] <;> norm_num
    exact sieve_pair (by norm_num) hgt (by decide) hr hsub hadd
  have h9 : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 6 := by clear h52 h53 h71 h76 h135 h138 hsub hadd hn9 hn15 hn_gt9 hgt h17 h241; omega
  rcases h9 with h9 | h9 | h9
  · have h19 : n % 19 ≠ 1 ∧ n % 19 ≠ 18 := by
      have hpow := pow_mod_period 19 18 n (by decide) (by norm_num)
      have h18 : n % 18 = 0 ∨ n % 18 = 9 := by clear h12 h52 h53 h71 h76 h135 h138 hsub hadd hn9 hn15 hn_gt9 hgt h17 h241 hpow; omega
      have hr : 2 ^ n % 19 = 1 ∨ 2 ^ n % 19 = 18 := by rcases h18 with h18 | h18 <;> rw [hpow, h18] <;> norm_num
      exact sieve_pair (by norm_num) (lt_trans (by decide : 19 < 241) hgt) (by decide) hr hsub hadd
    have h73 : n % 73 ≠ 1 ∧ n % 73 ≠ 72 := by
      have hpow := pow_mod_period 73 9 n (by decide) (by norm_num)
      have hr : 2 ^ n % 73 = 1 ∨ 2 ^ n % 73 = 72 := Or.inl (by rw [hpow, h9]; norm_num)
      exact sieve_pair (by norm_num) (lt_trans (by decide : 73 < 241) hgt) (by decide) hr hsub hadd
    exact h1 n hn_gt9 h12 h9 h52 h53 h71 h76 h135 h138 h17.1 h17.2 h19.1 h19.2 h73.1 h73.2 h241.1 h241.2 hsub hadd
  · have h19 : n % 19 ≠ 8 ∧ n % 19 ≠ 11 := by
      have hpow := pow_mod_period 19 18 n (by decide) (by norm_num)
      have h18 : n % 18 = 3 ∨ n % 18 = 12 := by clear h12 h52 h53 h71 h76 h135 h138 hsub hadd hn9 hn15 hn_gt9 hgt h17 h241 hpow; omega
      have hr : 2 ^ n % 19 = 8 ∨ 2 ^ n % 19 = 11 := by rcases h18 with h18 | h18 <;> rw [hpow, h18] <;> norm_num
      exact sieve_pair (by norm_num) (lt_trans (by decide : 19 < 241) hgt) (by decide) hr hsub hadd
    have h73 : n % 73 ≠ 8 ∧ n % 73 ≠ 65 := by
      have hpow := pow_mod_period 73 9 n (by decide) (by norm_num)
      have hr : 2 ^ n % 73 = 8 ∨ 2 ^ n % 73 = 65 := Or.inl (by rw [hpow, h9]; norm_num)
      exact sieve_pair (by norm_num) (lt_trans (by decide : 73 < 241) hgt) (by decide) hr hsub hadd
    exact h2 n hn_gt9 h12 h9 h52 h53 h71 h76 h135 h138 h17.1 h17.2 h19.1 h19.2 h73.1 h73.2 h241.1 h241.2 hsub hadd
  · have h19 : n % 19 ≠ 7 ∧ n % 19 ≠ 12 := by
      have hpow := pow_mod_period 19 18 n (by decide) (by norm_num)
      have h18 : n % 18 = 6 ∨ n % 18 = 15 := by clear h12 h52 h53 h71 h76 h135 h138 hsub hadd hn9 hn15 hn_gt9 hgt h17 h241 hpow; omega
      have hr : 2 ^ n % 19 = 7 ∨ 2 ^ n % 19 = 12 := by rcases h18 with h18 | h18 <;> rw [hpow, h18] <;> norm_num
      exact sieve_pair (by norm_num) (lt_trans (by decide : 19 < 241) hgt) (by decide) hr hsub hadd
    have h73 : n % 73 ≠ 9 ∧ n % 73 ≠ 64 := by
      have hpow := pow_mod_period 73 9 n (by decide) (by norm_num)
      have hr : 2 ^ n % 73 = 9 ∨ 2 ^ n % 73 = 64 := Or.inr (by rw [hpow, h9]; norm_num)
      exact sieve_pair (by norm_num) (lt_trans (by decide : 73 < 241) hgt) (by decide) hr hsub hadd
    exact h3 n hn_gt9 h12 h9 h52 h53 h71 h76 h135 h138 h17.1 h17.2 h19.1 h19.2 h73.1 h73.2 h241.1 h241.2 hsub hadd

end OMA.R_mse_3219050_R1_H3_R1_H2_R1
