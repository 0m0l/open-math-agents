-- Credit: @MBimrose
import OMAReductions.R_oeis_a276136_R1
import Mathlib

/-!
# A276136 step `oeis-a276136.R1.H2`: residual finiteness after removing the composite classes

The reduction `reductions/oeis-a276136.R1.lean` proves the OEIS A276136 conjecture from `H2`, the
assertion that `4 * (3 * 2 ^ k) - 1` and `4 * (3 * 2 ^ k) + 1` are both prime only finitely often.
This file splits that statement into a part proved here and a strictly smaller open part.

For each prime listed below, the residue classes of `k` modulo the order of `2` for which it divides
one member of the pair are computed and proved.  Whenever `k >= 30` lies in one of those classes, the
divided member is strictly larger than the prime, hence composite, so the pair is not a pair of
primes; the ten exclusions are discharged below as the lemma `excl` (type `H2`).  `H1` is the
residual finiteness statement, quantified only over `k < 30` or over the classes not excluded.  The
bound `k < 30` is needed because a member can *equal* its divisor there, e.g. `12 * 2 ^ 0 - 1 = 11`.
-/

namespace OMA.R_oeis_a276136_R1_H2_R1

def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ, (k < 30 ∨ ¬ (k % 4 = 3 ∨ k % 4 = 1 ∨ k % 3 = 2 ∨ k % 10 = 0 ∨ k % 10 = 5 ∨ k % 12 = 6 ∨
  k % 12 = 0 ∨ k % 18 = 3 ∨ k % 18 = 12 ∨ k % 11 = 1)) →
  (4 * (3 * 2 ^ k) - 1).Prime → (4 * (3 * 2 ^ k) + 1).Prime → 3 * 2 ^ k ≤ B

def H2 : Prop := ∀ k : ℕ, 30 ≤ k → (k % 4 = 3 ∨ k % 4 = 1 ∨ k % 3 = 2 ∨ k % 10 = 0 ∨ k % 10 = 5 ∨ k % 12 = 6 ∨
  k % 12 = 0 ∨ k % 18 = 3 ∨ k % 18 = 12 ∨ k % 11 = 1) → ¬ ((4 * (3 * 2 ^ k) - 1).Prime ∧ (4 * (3 * 2 ^ k) + 1).Prime)


/-! ## The ten bad classes -/


/-! ## Periodicity machinery -/

/-- `4 * (3 * 2^k) = 12 * 2^k`. -/
theorem e2_four_mul_three_mul_two_pow (k : ℕ) : 4 * (3 * 2 ^ k) = 12 * 2 ^ k := by
  ring

/-- Periodicity of `k ↦ 2^k` in `ZMod p` once `2^e = 1`. -/
theorem e2_pow_eq_pow_mod {p e k : ℕ} (h : (2 : ZMod p) ^ e = 1) :
    (2 : ZMod p) ^ k = (2 : ZMod p) ^ (k % e) := by
  conv_lhs => rw [← Nat.div_add_mod k e]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

/-- `p ∣ 12*2^k - 1` as soon as `12*2^k = 1` in `ZMod p`. -/
theorem e2_dvd_sub_of_zmod_one {p k : ℕ} (h : ((12 * 2 ^ k : ℕ) : ZMod p) = 1) :
    p ∣ 12 * 2 ^ k - 1 := by
  have hcast : ((12 * 2 ^ k - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < 12 * 2 ^ k)), h]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-- `p ∣ 12*2^k + 1` as soon as `12*2^k = -1` in `ZMod p`. -/
theorem e2_dvd_add_of_zmod_one {p k : ℕ} (h : ((12 * 2 ^ k : ℕ) : ZMod p) = -1) :
    p ∣ 12 * 2 ^ k + 1 := by
  have hcast : ((12 * 2 ^ k + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, h]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-! ## The ten divisibility lemmas, prime by prime

Each modulus below is `ord_p(2)`; the residue is the discrete log of the target
value of `2^k` in `ZMod p`, and each proof is a `decide`-check of a single
residue class after reducing the exponent modulo `ord_p(2)`. -/

/-- `ord_5(2) = 4`: `5 ∣ 12*2^k - 1` for `k ≡ 3 (mod 4)`. -/
theorem e2_five_dvd_sub (k : ℕ) (h : k % 4 = 3) : 5 ∣ 12 * 2 ^ k - 1 :=
  e2_dvd_sub_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 5) ^ 4 = 1), h]
    decide)

/-- `ord_5(2) = 4`: `5 ∣ 12*2^k + 1` for `k ≡ 1 (mod 4)`. -/
theorem e2_five_dvd_add (k : ℕ) (h : k % 4 = 1) : 5 ∣ 12 * 2 ^ k + 1 :=
  e2_dvd_add_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 5) ^ 4 = 1), h]
    decide)

/-- `ord_7(2) = 3`: `7 ∣ 12*2^k + 1` for `k ≡ 2 (mod 3)`. -/
theorem e2_seven_dvd_add (k : ℕ) (h : k % 3 = 2) : 7 ∣ 12 * 2 ^ k + 1 :=
  e2_dvd_add_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 7) ^ 3 = 1), h]
    decide)

/-- `ord_11(2) = 10`: `11 ∣ 12*2^k - 1` for `k ≡ 0 (mod 10)`. -/
theorem e2_eleven_dvd_sub (k : ℕ) (h : k % 10 = 0) : 11 ∣ 12 * 2 ^ k - 1 :=
  e2_dvd_sub_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 11) ^ 10 = 1), h]
    decide)

/-- `ord_11(2) = 10`: `11 ∣ 12*2^k + 1` for `k ≡ 5 (mod 10)`. -/
theorem e2_eleven_dvd_add (k : ℕ) (h : k % 10 = 5) : 11 ∣ 12 * 2 ^ k + 1 :=
  e2_dvd_add_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 11) ^ 10 = 1), h]
    decide)

/-- `ord_13(2) = 12`: `13 ∣ 12*2^k - 1` for `k ≡ 6 (mod 12)`. -/
theorem e2_thirteen_dvd_sub (k : ℕ) (h : k % 12 = 6) : 13 ∣ 12 * 2 ^ k - 1 :=
  e2_dvd_sub_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 13) ^ 12 = 1), h]
    decide)

/-- `ord_13(2) = 12`: `13 ∣ 12*2^k + 1` for `k ≡ 0 (mod 12)`. -/
theorem e2_thirteen_dvd_add (k : ℕ) (h : k % 12 = 0) : 13 ∣ 12 * 2 ^ k + 1 :=
  e2_dvd_add_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 13) ^ 12 = 1), h]
    decide)

/-- `ord_19(2) = 18`: `19 ∣ 12*2^k - 1` for `k ≡ 3 (mod 18)`. -/
theorem e2_nineteen_dvd_sub (k : ℕ) (h : k % 18 = 3) : 19 ∣ 12 * 2 ^ k - 1 :=
  e2_dvd_sub_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 19) ^ 18 = 1), h]
    decide)

/-- `ord_19(2) = 18`: `19 ∣ 12*2^k + 1` for `k ≡ 12 (mod 18)`. -/
theorem e2_nineteen_dvd_add (k : ℕ) (h : k % 18 = 12) : 19 ∣ 12 * 2 ^ k + 1 :=
  e2_dvd_add_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 19) ^ 18 = 1), h]
    decide)

/-- `ord_23(2) = 11`: `23 ∣ 12*2^k - 1` for `k ≡ 1 (mod 11)`. -/
theorem e2_twentythree_dvd_sub (k : ℕ) (h : k % 11 = 1) : 23 ∣ 12 * 2 ^ k - 1 :=
  e2_dvd_sub_of_zmod_one (by
    push_cast
    rw [e2_pow_eq_pow_mod (by decide : (2 : ZMod 23) ^ 11 = 1), h]
    decide)

/-! ## From divisibility to compositeness

For `k >= 30` both members are `>= 12*2^30 - 1 > 23`, so a prime `p <= 23`
dividing one of them is a proper divisor. -/

/-- For `k ≥ 30`, `12*2^k - 1` is bigger than any prime `p ≤ 23`. -/
theorem e2_lt_sub {p k : ℕ} (hp : p ≤ 23) (hk : 30 ≤ k) : p < 12 * 2 ^ k - 1 := by
  have hpow : (2 : ℕ) ^ 30 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hmul : 12 * 2 ^ 30 ≤ 12 * 2 ^ k := Nat.mul_le_mul_left 12 hpow
  have h24 : (24 : ℕ) ≤ 12 * 2 ^ 30 := by norm_num
  omega

/-- For `k ≥ 30`, `12*2^k + 1` is bigger than any prime `p ≤ 23`. -/
theorem e2_lt_add {p k : ℕ} (hp : p ≤ 23) (hk : 30 ≤ k) : p < 12 * 2 ^ k + 1 := by
  have hpow : (2 : ℕ) ^ 30 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hmul : 12 * 2 ^ 30 ≤ 12 * 2 ^ k := Nat.mul_le_mul_left 12 hpow
  have h24 : (24 : ℕ) ≤ 12 * 2 ^ 30 := by norm_num
  omega

/-- A prime `p ≤ 23` dividing `12*2^k - 1` makes the `-1` member composite. -/
theorem e2_not_prime_sub {p k : ℕ} (hp : 2 ≤ p) (hp23 : p ≤ 23) (hk : 30 ≤ k)
    (h : p ∣ 12 * 2 ^ k - 1) : ¬ (4 * (3 * 2 ^ k) - 1).Prime := by
  rw [e2_four_mul_three_mul_two_pow]
  exact Nat.not_prime_of_dvd_of_lt h hp (e2_lt_sub hp23 hk)

/-- A prime `p ≤ 23` dividing `12*2^k + 1` makes the `+1` member composite. -/
theorem e2_not_prime_add {p k : ℕ} (hp : 2 ≤ p) (hp23 : p ≤ 23) (hk : 30 ≤ k)
    (h : p ∣ 12 * 2 ^ k + 1) : ¬ (4 * (3 * 2 ^ k) + 1).Prime := by
  rw [e2_four_mul_three_mul_two_pow]
  exact Nat.not_prime_of_dvd_of_lt h hp (e2_lt_add hp23 hk)

/-! ## The ten `not_prime` corollaries -/

theorem e2_not_prime_five_sub (k : ℕ) (hk : 30 ≤ k) (h : k % 4 = 3) :
    ¬ (4 * (3 * 2 ^ k) - 1).Prime :=
  e2_not_prime_sub (by norm_num) (by norm_num) hk (e2_five_dvd_sub k h)

theorem e2_not_prime_five_add (k : ℕ) (hk : 30 ≤ k) (h : k % 4 = 1) :
    ¬ (4 * (3 * 2 ^ k) + 1).Prime :=
  e2_not_prime_add (by norm_num) (by norm_num) hk (e2_five_dvd_add k h)

theorem e2_not_prime_seven_add (k : ℕ) (hk : 30 ≤ k) (h : k % 3 = 2) :
    ¬ (4 * (3 * 2 ^ k) + 1).Prime :=
  e2_not_prime_add (by norm_num) (by norm_num) hk (e2_seven_dvd_add k h)

theorem e2_not_prime_eleven_sub (k : ℕ) (hk : 30 ≤ k) (h : k % 10 = 0) :
    ¬ (4 * (3 * 2 ^ k) - 1).Prime :=
  e2_not_prime_sub (by norm_num) (by norm_num) hk (e2_eleven_dvd_sub k h)

theorem e2_not_prime_eleven_add (k : ℕ) (hk : 30 ≤ k) (h : k % 10 = 5) :
    ¬ (4 * (3 * 2 ^ k) + 1).Prime :=
  e2_not_prime_add (by norm_num) (by norm_num) hk (e2_eleven_dvd_add k h)

theorem e2_not_prime_thirteen_sub (k : ℕ) (hk : 30 ≤ k) (h : k % 12 = 6) :
    ¬ (4 * (3 * 2 ^ k) - 1).Prime :=
  e2_not_prime_sub (by norm_num) (by norm_num) hk (e2_thirteen_dvd_sub k h)

theorem e2_not_prime_thirteen_add (k : ℕ) (hk : 30 ≤ k) (h : k % 12 = 0) :
    ¬ (4 * (3 * 2 ^ k) + 1).Prime :=
  e2_not_prime_add (by norm_num) (by norm_num) hk (e2_thirteen_dvd_add k h)

theorem e2_not_prime_nineteen_sub (k : ℕ) (hk : 30 ≤ k) (h : k % 18 = 3) :
    ¬ (4 * (3 * 2 ^ k) - 1).Prime :=
  e2_not_prime_sub (by norm_num) (by norm_num) hk (e2_nineteen_dvd_sub k h)

theorem e2_not_prime_nineteen_add (k : ℕ) (hk : 30 ≤ k) (h : k % 18 = 12) :
    ¬ (4 * (3 * 2 ^ k) + 1).Prime :=
  e2_not_prime_add (by norm_num) (by norm_num) hk (e2_nineteen_dvd_add k h)

theorem e2_not_prime_twentythree_sub (k : ℕ) (hk : 30 ≤ k) (h : k % 11 = 1) :
    ¬ (4 * (3 * 2 ^ k) - 1).Prime :=
  e2_not_prime_sub (by norm_num) (by norm_num) hk (e2_twentythree_dvd_sub k h)

/-- The exclusion half: no `k >= 30` in a bad class gives two primes. -/
theorem excl : H2 := by
  intro k hk hbad
  rcases hbad with h | h | h | h | h | h | h | h | h | h
  · exact fun ⟨h1, _⟩ => e2_not_prime_five_sub k hk h h1
  · exact fun ⟨_, h2⟩ => e2_not_prime_five_add k hk h h2
  · exact fun ⟨_, h2⟩ => e2_not_prime_seven_add k hk h h2
  · exact fun ⟨h1, _⟩ => e2_not_prime_eleven_sub k hk h h1
  · exact fun ⟨_, h2⟩ => e2_not_prime_eleven_add k hk h h2
  · exact fun ⟨h1, _⟩ => e2_not_prime_thirteen_sub k hk h h1
  · exact fun ⟨_, h2⟩ => e2_not_prime_thirteen_add k hk h h2
  · exact fun ⟨h1, _⟩ => e2_not_prime_nineteen_sub k hk h h1
  · exact fun ⟨_, h2⟩ => e2_not_prime_nineteen_add k hk h h2
  · exact fun ⟨h1, _⟩ => e2_not_prime_twentythree_sub k hk h h1

/-- The step `oeis-a276136.R1.H2` follows from the residual finiteness and the exclusion. -/
theorem main : H1 → H2 → OMA.R_oeis_a276136_R1.H2 := by
  rintro ⟨B, hB⟩ h2
  refine ⟨max B 196608, fun k hp hq => ?_⟩
  by_cases hk : k < 30
  · exact le_trans (hB k (Or.inl hk) hp hq) (le_max_left _ _)
  · by_cases hb : (k % 4 = 3 ∨ k % 4 = 1 ∨ k % 3 = 2 ∨ k % 10 = 0 ∨ k % 10 = 5 ∨ k % 12 = 6 ∨ k % 12 = 0 ∨ k % 18 = 3 ∨ k % 18 = 12 ∨ k % 11 = 1)
    · exact absurd ⟨hp, hq⟩ (h2 k (by omega) hb)
    · exact le_trans (hB k (Or.inr hb) hp hq) (le_max_left _ _)

end OMA.R_oeis_a276136_R1_H2_R1
