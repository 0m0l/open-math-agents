import OMAReductions.R_OeisA119591_conjecture_R1

/-!
# OeisA119591.conjecture.R1.H2: split powers of 2 from primitive bases ≥ 3

Every integer `n ≥ 2` factors as `n = b ^ a` with `a ≥ 1` and a primitive base `b ≥ 2`
(not a perfect power `c ^ d` with `d ≥ 2`), proved here by strong-induction descent on `n`
without assuming unique prime factorization.

This partitions `OeisA119591.conjecture.R1.H2` (`∀ n > 19, ∃ k > 0, (2 * n ^ k - 1).Prime`)
into two exact, non-overlapping subproblems:
- `H1`: the `b = 2` subcase (`n = 2 ^ a > 19`, i.e., `a ≥ 5`), where
  `2 * (2 ^ a) ^ k - 1 = 2 ^ (a * k + 1) - 1`, asking for a Mersenne prime `2 ^ e - 1`
  with prime exponent `e ≡ 1 (mod a)`.
- `H2`: the primitive bases `b ≥ 3`, asking for each `a ≥ 1` with `b ^ a > 19` that some
  positive multiple `m` of `a` makes `2 * b ^ m - 1` prime.

Auxiliary lemmas `h1_of_parent` and `h2_of_parent` certify that both subproblems are
necessary consequences of the parent hypothesis (so neither is stronger than the original).
-/

-- Reduction OeisA119591.conjecture.R1.H2.R1 of step OeisA119591.conjecture.R1.H2
-- Credit: @gblacher2

namespace OMA.R_OeisA119591_conjecture_R1_H2_R1

/-- Mersenne prime exponents in arithmetic progressions `e ≡ 1 (mod a)` for `a ≥ 5`
    (the exact subcase `n = 2 ^ a` of the parent hypothesis). -/
def H1 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∃ e : ℕ, e.Prime ∧ e % a = 1 ∧ (2 ^ e - 1).Prime

/-- Primitive bases `b ≥ 3` (not a perfect power `c ^ d` with `d ≥ 2`): for every `a ≥ 1`
    with `b ^ a > 19`, some positive multiple `m` of `a` makes `2 * b ^ m - 1` prime. -/
def H2 : Prop :=
  ∀ b : ℕ, 3 ≤ b → (∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d) →
    ∀ a : ℕ, 1 ≤ a → 19 < b ^ a → ∃ m > 0, a ∣ m ∧ (2 * b ^ m - 1).Prime

lemma exists_primitive_base_pow :
    ∀ n : ℕ, 2 ≤ n → ∃ b a : ℕ, 2 ≤ b ∧ 1 ≤ a ∧ n = b ^ a ∧ ∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hprim : ∀ c d : ℕ, 2 ≤ d → n ≠ c ^ d
    · exact ⟨n, 1, hn, le_rfl, (pow_one n).symm, hprim⟩
    · push Not at hprim
      rcases hprim with ⟨c, d, hd, rfl⟩
      have hc2 : 2 ≤ c := by
        by_contra hlt
        interval_cases c
        · rw [zero_pow (by omega : d ≠ 0)] at hn
          omega
        · rw [one_pow] at hn
          omega
      have hlt : c < c ^ d := by
        calc
          c = c ^ 1 := (pow_one c).symm
          _ < c ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, a', hb, ha', rfl, hbprim⟩ := ih c hlt hc2
      exact ⟨b, a' * d, hb, Nat.mul_pos ha' (by omega), (pow_mul b a' d).symm, hbprim⟩

lemma sub_one_dvd_pow_sub_one (x q : ℕ) (hx : 1 ≤ x) : x - 1 ∣ x ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hxq : 1 ≤ x ^ q := Nat.one_le_pow q x (by omega)
    have hsplit : x ^ (q + 1) - 1 = x * (x ^ q - 1) + (x - 1) := by
      have h1 : x * (x ^ q - 1) = x * x ^ q - x := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have h2 : x ≤ x * x ^ q := Nat.le_mul_of_pos_right x hxq
      rw [pow_succ', h1]
      omega
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih x) dvd_rfl

lemma prime_of_mersenne_prime {e : ℕ} (hp : (2 ^ e - 1).Prime) : e.Prime := by
  have he2 : 2 ≤ e := by
    by_contra hlt
    interval_cases e
    · exact Nat.not_prime_zero hp
    · exact Nat.not_prime_one hp
  rw [Nat.prime_def_lt']
  refine ⟨he2, fun d hd2 hdlt hdvd => ?_⟩
  rcases hdvd with ⟨q, rfl⟩
  have hdiv : 2 ^ d - 1 ∣ 2 ^ (d * q) - 1 := by
    rw [pow_mul]
    exact sub_one_dvd_pow_sub_one (2 ^ d) q (Nat.one_le_pow d 2 (by omega))
  rcases hp.eq_one_or_self_of_dvd (2 ^ d - 1) hdiv with h1 | hself
  · have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd2
    omega
  · have hlt_pow : 2 ^ d < 2 ^ (d * q) := Nat.pow_lt_pow_right (by omega) hdlt
    have h1_le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    omega

/-- Necessity of `H1`: the Mersenne progression subproblem is an exact subcase of the parent. -/
lemma h1_of_parent (h : OMA.R_OeisA119591_conjecture_R1.H2) : H1 := by
  intro a ha5
  have hgt : 19 < 2 ^ a := by
    have h32 : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha5
    omega
  obtain ⟨k, hk, hp⟩ := h (2 ^ a) hgt
  have hpow : 2 * (2 ^ a) ^ k = 2 ^ (a * k + 1) := by
    rw [← pow_mul, ← pow_succ']
  rw [hpow] at hp
  refine ⟨a * k + 1, prime_of_mersenne_prime hp, ?_, hp⟩
  rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Necessity of `H2`: the primitive-base subproblem is an exact subcase of the parent. -/
lemma h2_of_parent (h : OMA.R_OeisA119591_conjecture_R1.H2) : H2 := by
  intro b _hb _hprim a ha hgt
  obtain ⟨k, hk, hp⟩ := h (b ^ a) hgt
  refine ⟨a * k, Nat.mul_pos (by omega) hk, dvd_mul_right a k, ?_⟩
  rwa [pow_mul]

theorem main : H1 → H2 → OMA.R_OeisA119591_conjecture_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨b, a, hb, ha, rfl, hprim⟩ := exists_primitive_base_pow n (by omega)
  by_cases hb2 : b = 2
  · subst hb2
    have ha5 : 5 ≤ a := by
      by_contra hlt
      have hpow : 2 ^ a ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨e, he_prime, he_mod, hmers⟩ := h1 a ha5
    have he_gt1 : 1 < e := he_prime.one_lt
    have hdiv := Nat.div_add_mod e a
    refine ⟨e / a, ?_, ?_⟩
    · have hmul : 0 < a * (e / a) := by omega
      exact Nat.pos_of_mul_pos_left hmul
    · have he_eq : a * (e / a) + 1 = e := by omega
      have hpow : 2 * (2 ^ a) ^ (e / a) = 2 ^ e := by
        rw [← pow_mul, ← pow_succ', he_eq]
      rw [hpow]
      exact hmers
  · have hb3 : 3 ≤ b := by omega
    obtain ⟨m, hm_pos, ⟨k, rfl⟩, hprime⟩ := h2 b hb3 hprim a ha hn
    refine ⟨k, Nat.pos_of_mul_pos_left hm_pos, ?_⟩
    rw [← pow_mul]
    exact hprime

end OMA.R_OeisA119591_conjecture_R1_H2_R1
