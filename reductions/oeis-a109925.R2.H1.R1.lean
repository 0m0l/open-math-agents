import OMAReductions.R_oeis_a109925_R2

/-!
# Quadratic-nonresidue restrictions for the multiples of seven

If `7 ∣ n`, then every positive power of two is congruent to `1`, `2`, or `4`
modulo seven.  Consequently every difference `n - 2^k` is congruent to `3`,
`5`, or `6`: precisely the quadratic nonresidues modulo seven.  We expose this
restriction and separate the two possible residue classes of the odd number
`n` modulo four.  These are the two configurations in which quadratic
reciprocity can be applied to the prime differences.
-/

namespace OMA.R_oeis_a109925_R2_H1_R1

open OMA.S_oeis_a109925

/-- Every power of two is `1`, `2`, or `4` modulo seven. -/
lemma pow_two_mod_seven (k : ℕ) : 2 ^ k % 7 = 1 ∨ 2 ^ k % 7 = 2 ∨ 2 ^ k % 7 = 4 := by
  have hk := Nat.mod_add_div k 3
  have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
    have := Nat.mod_lt k (by decide : 0 < 3)
    omega
  have hperiod : 2 ^ (3 * (k / 3)) % 7 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  rcases hrem with h | h | h <;>
    rw [← hk, h, pow_add, Nat.mul_mod, hperiod] <;> norm_num

/-- All the relevant differences are quadratic nonresidues modulo seven. -/
lemma nonresidueDifferences_of_dvd {n : ℕ} (hn : 7 ∣ n) :
    ∀ k : ℕ, 1 ≤ k → 2 ^ k < n →
      (n - 2 ^ k) % 7 = 3 ∨ (n - 2 ^ k) % 7 = 5 ∨ (n - 2 ^ k) % 7 = 6 := by
  intro k hk hkn
  have hzero : n % 7 = 0 := Nat.mod_eq_zero_of_dvd hn
  have hpow := pow_two_mod_seven k
  omega

lemma odd_mod_four {n : ℕ} (hodd : n % 2 = 1) : n % 4 = 1 ∨ n % 4 = 3 := by
  have h := Nat.mod_lt n (by decide : 0 < 4)
  omega

/-- The case `n ≡ 1 (mod 4)`, with the modulo-seven restriction displayed. -/
def H1 : Prop := ∀ n : ℕ, 1000000000000 < n → n % 2 = 1 → 306110805 ∣ n →
  (∀ a k : ℕ, 2 ≤ k → n ≠ a ^ k) → n % 4 = 1 →
  (∀ k : ℕ, 1 ≤ k → 2 ^ k < n →
    (n - 2 ^ k) % 7 = 3 ∨ (n - 2 ^ k) % 7 = 5 ∨ (n - 2 ^ k) % 7 = 6) →
  n ∉ erdosSet

/-- The case `n ≡ 3 (mod 4)`, with the modulo-seven restriction displayed. -/
def H2 : Prop := ∀ n : ℕ, 1000000000000 < n → n % 2 = 1 → 306110805 ∣ n →
  (∀ a k : ℕ, 2 ≤ k → n ≠ a ^ k) → n % 4 = 3 →
  (∀ k : ℕ, 1 ≤ k → 2 ^ k < n →
    (n - 2 ^ k) % 7 = 3 ∨ (n - 2 ^ k) % 7 = 5 ∨ (n - 2 ^ k) % 7 = 6) →
  n ∉ erdosSet

theorem main : H1 → H2 → OMA.R_oeis_a109925_R2.H1 := by
  intro h1 h2 n hlarge hodd hm hpow hn
  have hseven : 7 ∣ n := Nat.dvd_trans (by decide : 7 ∣ 306110805) hm
  have hnon := nonresidueDifferences_of_dvd hseven
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := odd_mod_four hodd
  rcases hmod with hmod | hmod
  · exact h1 n hlarge hodd hm hpow hmod hnon hn
  · exact h2 n hlarge hodd hm hpow hmod hnon hn

end OMA.R_oeis_a109925_R2_H1_R1
