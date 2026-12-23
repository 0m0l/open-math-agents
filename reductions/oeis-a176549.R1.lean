import OMAStatements.S_oeis_a176549

-- Reduction oeis-a176549.R1 of A176549: Primes of the form 2*n^2+6*n+1.
-- Credit: @TunaTuskW
-- Eliminates all n not divisible by 3 (so n = 3*m and f(3*m) = 18*m^2 + 18*m + 1 = 1 mod 36),
-- rules out the composite residue classes m = 3 mod 7 and m in {4, 14} mod 19,
-- certifies composite Mersenne numbers for all 1 <= m <= 7 (n <= 23),
-- and splits the remaining m >= 8 tail into the two mod-72 / mod-8 residue branches.

namespace OMA.R_oeis_a176549_R1

private lemma three_dvd_of_prime {n : ℕ} (hp : (OMA.S_oeis_a176549.f n).Prime) : 3 ∣ n := by
  by_contra h3
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hdvd : 3 ∣ OMA.S_oeis_a176549.f n := by
    unfold OMA.S_oeis_a176549.f
    rcases hmod with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
      exact ⟨6 * k ^ 2 + 10 * k + 3, by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      exact ⟨6 * k ^ 2 + 14 * k + 7, by ring⟩
  have hgt : 3 < OMA.S_oeis_a176549.f n := by
    unfold OMA.S_oeis_a176549.f
    have hn : 1 ≤ n := by omega
    nlinarith
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

private lemma mod_seven_ne_three {m : ℕ} (hm : 1 ≤ m)
    (hp : (18 * m ^ 2 + 18 * m + 1).Prime) : m % 7 ≠ 3 := by
  intro hmod
  obtain ⟨k, rfl⟩ : ∃ k, m = 7 * k + 3 := ⟨m / 7, by omega⟩
  have hdvd : 7 ∣ 18 * (7 * k + 3) ^ 2 + 18 * (7 * k + 3) + 1 :=
    ⟨126 * k ^ 2 + 126 * k + 31, by ring⟩
  have hgt : 7 < 18 * (7 * k + 3) ^ 2 + 18 * (7 * k + 3) + 1 := by nlinarith
  rcases hp.eq_one_or_self_of_dvd 7 hdvd with h | h <;> omega

private lemma mod_nineteen_ne {m : ℕ} (hm : 1 ≤ m)
    (hp : (18 * m ^ 2 + 18 * m + 1).Prime) : m % 19 ≠ 4 ∧ m % 19 ≠ 14 := by
  constructor <;> intro hmod
  · obtain ⟨k, rfl⟩ : ∃ k, m = 19 * k + 4 := ⟨m / 19, by omega⟩
    have hdvd : 19 ∣ 18 * (19 * k + 4) ^ 2 + 18 * (19 * k + 4) + 1 :=
      ⟨342 * k ^ 2 + 162 * k + 19, by ring⟩
    have hgt : 19 < 18 * (19 * k + 4) ^ 2 + 18 * (19 * k + 4) + 1 := by nlinarith
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h | h <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = 19 * k + 14 := ⟨m / 19, by omega⟩
    have hdvd : 19 ∣ 18 * (19 * k + 14) ^ 2 + 18 * (19 * k + 14) + 1 :=
      ⟨342 * k ^ 2 + 522 * k + 199, by ring⟩
    have hgt : 19 < 18 * (19 * k + 14) ^ 2 + 18 * (19 * k + 14) + 1 := by nlinarith
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h | h <;> omega

private lemma mersenne_not_prime_of_zmod {p q : ℕ} (hq1 : 1 < q) (hqlt : q < 2 ^ p - 1)
    (hpow : (2 : ZMod q) ^ p = 1) : ¬ (2 ^ p - 1).Prime := by
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
  have hdvd : q ∣ 2 ^ p - 1 := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mp hz
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd with h | h <;> omega

private lemma pow_two_lt_mersenne {q k p : ℕ} (hq : q < 2 ^ k - 1) (hkp : k ≤ p) :
    q < 2 ^ p - 1 := by
  have hle : 2 ^ k - 1 ≤ 2 ^ p - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hkp) 1
  omega

def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m → (m % 4 = 0 ∨ m % 4 = 3) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 →
    (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 8 ≤ m → (m % 4 = 1 ∨ m % 4 = 2) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 →
    (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176549.main := by
  intro h1 h2 n hp
  obtain ⟨m, rfl⟩ := three_dvd_of_prime hp
  have hf : OMA.S_oeis_a176549.f (3 * m) = 18 * m ^ 2 + 18 * m + 1 := by
    unfold OMA.S_oeis_a176549.f
    ring
  rw [hf] at hp ⊢
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    norm_num at hp
  have hm7 : m % 7 ≠ 3 := mod_seven_ne_three hm1 hp
  obtain ⟨hm19a, hm19b⟩ := mod_nineteen_ne hm1 hp
  by_cases hm8 : 8 ≤ m
  · have hmod4 : (m % 4 = 0 ∨ m % 4 = 3) ∨ (m % 4 = 1 ∨ m % 4 = 2) := by omega
    rcases hmod4 with h | h
    · exact h1 m hm8 h hm7 hm19a hm19b hp
    · exact h2 m hm8 h hm7 hm19a hm19b hp
  · have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- m = 1, p = 37, q = 223
      exact mersenne_not_prime_of_zmod (q := 223) (by norm_num)
        (pow_two_lt_mersenne (k := 10) (by norm_num) (by norm_num)) (by decide)
    · -- m = 2, p = 109, q = 745988807
      have hpow : (2 : ZMod 745988807) ^ 109 = 1 := by
        have ha : (2 : ZMod 745988807) ^ 27 = 134217728 := by decide
        have hb : (134217728 : ZMod 745988807) ^ 4 = 372994404 := by decide
        rw [show (109 : ℕ) = 27 * 4 + 1 by norm_num, pow_add, pow_mul, ha, hb]
        decide
      exact mersenne_not_prime_of_zmod (q := 745988807) (by norm_num)
        (pow_two_lt_mersenne (k := 31) (by norm_num) (by norm_num)) hpow
    · -- m = 3, p = 217 = 7 * 31
      omega
    · -- m = 4, p = 361 = 19 * 19
      omega
    · -- m = 5, p = 541, q = 4312790327
      have hpow : (2 : ZMod 4312790327) ^ 541 = 1 := by
        have ha : (2 : ZMod 4312790327) ^ 27 = 134217728 := by decide
        have hb : (134217728 : ZMod 4312790327) ^ 20 = 2156395164 := by decide
        rw [show (541 : ℕ) = 27 * 20 + 1 by norm_num, pow_add, pow_mul, ha, hb]
        decide
      exact mersenne_not_prime_of_zmod (q := 4312790327) (by norm_num)
        (pow_two_lt_mersenne (k := 33) (by norm_num) (by norm_num)) hpow
    · -- m = 6, p = 757, q = 9815263
      have hpow : (2 : ZMod 9815263) ^ 757 = 1 := by
        have ha : (2 : ZMod 9815263) ^ 27 = 6619309 := by decide
        have hb : (6619309 : ZMod 9815263) ^ 28 = 4907632 := by decide
        rw [show (757 : ℕ) = 27 * 28 + 1 by norm_num, pow_add, pow_mul, ha, hb]
        decide
      exact mersenne_not_prime_of_zmod (q := 9815263) (by norm_num)
        (pow_two_lt_mersenne (k := 25) (by norm_num) (by norm_num)) hpow
    · -- m = 7, p = 1009, q = 3454817
      have hpow : (2 : ZMod 3454817) ^ 1009 = 1 := by
        have ha : (2 : ZMod 3454817) ^ 31 = 2042291 := by decide
        have hb : (2042291 : ZMod 3454817) ^ 32 = 3153675 := by decide
        rw [show (1009 : ℕ) = 31 * 32 + 17 by norm_num, pow_add, pow_mul, ha, hb]
        decide
      exact mersenne_not_prime_of_zmod (q := 3454817) (by norm_num)
        (pow_two_lt_mersenne (k := 23) (by norm_num) (by norm_num)) hpow

end OMA.R_oeis_a176549_R1
