import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.Ring.Nat

/-!
Isolate the two finite cases where one compositeness certificate is available.
The k=9 factors and the k=14 and k=15 factors are checked by modular arithmetic.
The remaining exponents also avoid three additional small prime divisors.
-/

namespace MersennePlusH3

private theorem not_prime_of_proper_factor {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d)
    (h2 : d < n) : ¬ n.Prime := by
  intro h
  exact h2.ne ((Nat.dvd_prime_two_le h h1).mp hd)

theorem mersenne_factor {p q bits : ℕ} (hq : 1 < q)
    (hsmall : q + 2 ≤ (2 : ℕ) ^ bits) (hbits : bits ≤ p)
    (hmod : (2 : ZMod q) ^ p = 1) : ¬ ((2 : ℕ) ^ p - 1).Prime := by
  have hsize := hsmall.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbits)
  have hd : q ∣ (2 : ℕ) ^ p - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have hpos : 1 ≤ (2 : ℕ) ^ p := by omega
    simpa only [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] using hmod
  exact not_prime_of_proper_factor hd hq (by omega)

theorem wagstaff_factor {p q bits : ℕ} (hq : 1 < q)
    (hsmall : 3 * (q + 1) ≤ (2 : ℕ) ^ bits) (hbits : bits ≤ p)
    (hmod : (2 : ZMod (3 * q)) ^ p + 1 = 0) : ¬ (((2 : ℕ) ^ p + 1) / 3).Prime := by
  have hsize := hsmall.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbits)
  have hd : 3 * q ∣ (2 : ℕ) ^ p + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hmod
  obtain ⟨k, hk⟩ := hd
  have hqk : q ∣ ((2 : ℕ) ^ p + 1) / 3 := by
    refine ⟨k, ?_⟩
    rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  exact not_prime_of_proper_factor hqk hq (by omega)

theorem k9_mersenne : ¬ ((2 : ℕ) ^ 262147 - 1).Prime := by
  refine mersenne_factor (q := 268179002471) (bits := 40)
    (by decide) (by decide) (by decide) ?_
  reduce_mod_char

theorem k9_wagstaff : ¬ (((2 : ℕ) ^ 262147 + 1) / 3).Prime := by
  refine wagstaff_factor (q := 4194353) (bits := 30)
    (by decide) (by decide) (by decide) ?_
  reduce_mod_char

theorem k14_wagstaff : ¬ (((2 : ℕ) ^ 268435459 + 1) / 3).Prime := by
  refine wagstaff_factor (q := 414099276471761) (bits := 52)
    (by decide) (by decide) (by decide) ?_
  reduce_mod_char

theorem k15_mersenne : ¬ ((2 : ℕ) ^ 1073741827 - 1).Prime := by
  refine mersenne_factor (q := 16084529043983099051873383) (bits := 88)
    (by decide) (by decide) (by decide) ?_
  reduce_mod_char

theorem k12_not_prime : ¬ ((4 : ℕ) ^ 12 + 3).Prime :=
  not_prime_of_proper_factor (d := 1549) (by decide) (by decide) (by decide)

private theorem pow_mod_period {q t k : ℕ} (hq : 1 < q)
    (hperiod : 4 ^ t % q = 1) : 4 ^ k % q = 4 ^ (k % t) % q := by
  conv_lhs => rw [← Nat.div_add_mod k t, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hperiod]
  simp [Nat.mod_eq_of_lt hq]

private theorem exclude_residue {k q t a : ℕ} (hk : 9 ≤ k)
    (hp : ((4 : ℕ) ^ k + 3).Prime) (hq : 1 < q) (hsmall : q < (4 : ℕ) ^ 9)
    (hperiod : (4 : ℕ) ^ t % q = 1) (hzero : ((4 : ℕ) ^ a + 3) % q = 0) :
    k % t ≠ a := by
  intro h
  have hpow : (4 : ℕ) ^ k % q = 4 ^ a % q := by rw [pow_mod_period hq hperiod,h]
  have hd : q ∣ (4 : ℕ) ^ k + 3 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hpow, ← Nat.add_mod]
    exact hzero
  have hlarge := hsmall.trans_le (Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hk)
  exact not_prime_of_proper_factor hd hq (by omega) hp

theorem plus_sieve {k : ℕ} (hk : 9 ≤ k) (hp : ((4 : ℕ) ^ k + 3).Prime) :
    k % 9 ≠ 2 ∧ k % 30 ≠ 18 ∧ k % 105 ≠ 74 :=
  ⟨exclude_residue (q := 19) hk hp (by decide) (by decide) (by decide) (by decide),
   exclude_residue (q := 61) hk hp (by decide) (by decide) (by decide) (by decide),
   exclude_residue (q := 211) hk hp (by decide) (by decide) (by decide) (by decide)⟩

end MersennePlusH3

open Mersenne

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H3_R1

open MersennePlusH3

/-- At k=14, the Wagstaff number has a verified proper factor. -/
def H1 : Prop := ¬ (mersenne 268435459).Prime

/-- At k=15, the Mersenne number has a verified proper factor. -/
def H2 : Prop := ¬ Nat.GivesWagstaffPrime 1073741827

/-- The plus-family equivalence on the remaining sieved exponents. -/
def H3 : Prop :=
  ∀ k : ℕ, 16 ≤ k → (k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3) →
    k % 9 ≠ 2 → k % 30 ≠ 18 → k % 105 ≠ 74 →
    ((4 : ℕ) ^ k + 3).Prime → ¬ (2 * (4 ^ k + 3) + 1).Prime →
    ((mersenne (4 ^ k + 3)).Prime ↔ Nat.GivesWagstaffPrime (4 ^ k + 3))

private theorem small_cases {k : ℕ} (hk : 9 ≤ k) (hu : ¬ 16 ≤ k)
    (hclass : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3) :
    k = 9 ∨ k = 12 ∨ k = 14 ∨ k = 15 := by omega

private theorem not_mersenne_of_raw {p : ℕ} (h : ¬ ((2 : ℕ) ^ p - 1).Prime) :
    ¬ (mersenne p).Prime := h

private theorem finite15 (h : ¬ Nat.GivesWagstaffPrime 1073741827) :
    (mersenne 1073741827).Prime ↔ Nat.GivesWagstaffPrime 1073741827 :=
  @iff_of_false (mersenne 1073741827).Prime (Nat.GivesWagstaffPrime 1073741827)
    (not_mersenne_of_raw (p := 1073741827) MersennePlusH3.k15_mersenne) h

theorem main : H1 → H2 → H3 →
    OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1.H3 := by
  intro h14 h15 hlarge k hk hclass hp hq
  by_cases htail : 16 ≤ k
  · obtain ⟨h9, h30, h105⟩ := plus_sieve hk hp
    exact hlarge k htail hclass h9 h30 h105 hp hq
  have hrs := small_cases hk htail hclass
  let Goal (p : ℕ) := (mersenne p).Prime ↔ Nat.GivesWagstaffPrime p
  change Goal (4 ^ k + 3)
  rcases hrs with h9 | h12 | h14k | h15k
  · have h : (4 : ℕ) ^ k + 3 = 262147 :=
      (congrArg (fun n : ℕ => 4 ^ n + 3) h9).trans (by decide)
    have hv : Goal 262147 := iff_of_false (show ¬ (mersenne 262147).Prime from k9_mersenne)
      (fun w : Nat.GivesWagstaffPrime 262147 => k9_wagstaff w.2)
    exact (congrArg Goal h).mpr hv
  · have he := congrArg (fun n : ℕ => ((4 : ℕ) ^ n + 3).Prime) h12
    exact False.elim (k12_not_prime (he.mp hp))
  · have h : (4 : ℕ) ^ k + 3 = 268435459 :=
      (congrArg (fun n : ℕ => 4 ^ n + 3) h14k).trans (by decide)
    have hv : Goal 268435459 := iff_of_false h14
      (fun w : Nat.GivesWagstaffPrime 268435459 => k14_wagstaff w.2)
    exact (congrArg Goal h).mpr hv
  · have h : (4 : ℕ) ^ k + 3 = 1073741827 :=
      (congrArg (fun n : ℕ => 4 ^ n + 3) h15k).trans (by decide)
    exact (congrArg Goal h).mpr (finite15 h15)

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H3_R1
