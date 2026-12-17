import OMAReductions.R_oeis_a113191_R1
import Mathlib

/-!
# Refinement of step `oeis-a113191.R1.H1` (a Lucas number is not a non-square odd prime power)

`H1` states: for an odd prime `p > 2` and `a` not a square, `lucas k ≠ a ^ p`.

This file proves one quarter of the indices outright and reduces the rest to the two residual
statements `H1` (exponent `3`) and `H2` (prime exponent `p >= 5`) below:

* the slice `k % 12 ∈ {0, 3, 6}` is **proved here** (`h1_classes`): `lucas` is periodic modulo `8`
  with period `12` (residues `2,1,3,4,7,3,2,5,7,4,3,7` for `k = 0..11`), so those classes give
  `lucas k ≡ 2` or `4 (mod 8)`, while for an odd prime `p > 2` one has
  `a ^ p % 8 ∈ {0,1,3,5,7}` (a even ⟹ `8 ∣ a^p`; a odd ⟹ `a^p ≡ a (mod 8)`);
* the residuals keep only `k % 12 ∉ {0, 3, 6}`, split by whether the exponent is `3` or `>= 5`.

Both residuals are strict weakenings of `H1` (they drop an infinite, positive-density family of
indices), and the dropped family is proved, not assumed, so this is a reduction and not a
restatement.  `theorem main` derives `H1` from the two residuals plus the proved classes.

Credit: @MBimrose.  The period/table/power-residue lemmas are copied from the kernel-clean
draft `drafts/oeis-a113191@t1/h1_mod8.lean`.
-/

namespace OMA.R_oeis_a113191_R1_H1_R1

open OMA.S_oeis_a113191 (lucas)

/-! ## The six-step identity and mod-8 periodicity (period 12) -/

private theorem h1_lucas_step (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := rfl

/-- `L(n+6) = 8·L(n+2) − 3·L n`, as an identity over `ℤ`. -/
theorem h1_lz_six (n : ℕ) :
    ((lucas (n + 6) : ℕ) : ℤ) = 8 * ((lucas (n + 2) : ℕ) : ℤ) - 3 * ((lucas n : ℕ) : ℤ) := by
  have h4 (m : ℕ) : ((lucas (m + 4) : ℕ) : ℤ) =
      3 * ((lucas (m + 2) : ℕ) : ℤ) - ((lucas m : ℕ) : ℤ) := by
    have h2 : ((lucas (m + 3) : ℕ) : ℤ) = ((lucas (m + 1) : ℕ) : ℤ) + ((lucas (m + 2) : ℕ) : ℤ) := by
      rw [h1_lucas_step]; push_cast; ring
    have h3 : ((lucas (m + 4) : ℕ) : ℤ) = ((lucas (m + 2) : ℕ) : ℤ) + ((lucas (m + 3) : ℕ) : ℤ) := by
      rw [h1_lucas_step]; push_cast; ring
    have h0 : ((lucas (m + 2) : ℕ) : ℤ) = ((lucas m : ℕ) : ℤ) + ((lucas (m + 1) : ℕ) : ℤ) := by
      rw [h1_lucas_step]; push_cast; ring
    linear_combination h3 + h2 - h0
  have h1 := h4 n
  have h2 := h4 (n + 2)
  rw [show n + 2 + 4 = n + 6 by omega, show n + 2 + 2 = n + 4 by omega] at h2
  linear_combination h2 + 3 * h1

/-- `lucas` is periodic modulo 8 with period 12. -/
theorem h1_mod_eight_period (n : ℕ) : lucas (n + 12) % 8 = lucas n % 8 := by
  have h : lucas (n + 12) ≡ lucas n [MOD 8] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨3 * ((lucas (n + 2) : ℕ) : ℤ) - ((lucas (n + 8) : ℕ) : ℤ) - ((lucas n : ℕ) : ℤ), ?_⟩
    have h1 := h1_lz_six n
    have h2 := h1_lz_six (n + 6)
    rw [show n + 6 + 6 = n + 12 by omega, show n + 6 + 2 = n + 8 by omega] at h2
    linear_combination 3 * h1 - h2
  simpa [Nat.ModEq] using h

/-- The iterated form of the period. -/
theorem h1_mod_eight_period_mul (n k : ℕ) : lucas (n + 12 * k) % 8 = lucas n % 8 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have e : n + 12 * (k + 1) = (n + 12 * k) + 12 := by ring
      rw [e, h1_mod_eight_period, ih]

/-- Modulo 8, only `m % 12` matters. -/
theorem h1_mod_eight_eq (m : ℕ) : lucas m % 8 = lucas (m % 12) % 8 := by
  have hm : m = m % 12 + 12 * (m / 12) := by
    rw [Nat.add_comm]; exact (Nat.div_add_mod m 12).symm
  conv_lhs => rw [hm]
  rw [h1_mod_eight_period_mul]

/-! ## The finite residue table -/

/-- The complete table of `lucas n % 8` for `n = 0..11`: `2,1,3,4,7,3,2,5,7,4,3,7`. -/
theorem h1_mod_eight_table :
    lucas 0 % 8 = 2 ∧ lucas 1 % 8 = 1 ∧ lucas 2 % 8 = 3 ∧ lucas 3 % 8 = 4 ∧
    lucas 4 % 8 = 7 ∧ lucas 5 % 8 = 3 ∧ lucas 6 % 8 = 2 ∧ lucas 7 % 8 = 5 ∧
    lucas 8 % 8 = 7 ∧ lucas 9 % 8 = 4 ∧ lucas 10 % 8 = 3 ∧ lucas 11 % 8 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [lucas]

/-- `lucas 0 % 8 = 2`. -/
theorem h1_lucas_zero_mod_eight : lucas 0 % 8 = 2 := by norm_num [lucas]

/-- `lucas 3 % 8 = 4`. -/
theorem h1_lucas_three_mod_eight : lucas 3 % 8 = 4 := by norm_num [lucas]

/-- `lucas 6 % 8 = 2`. -/
theorem h1_lucas_six_mod_eight : lucas 6 % 8 = 2 := by norm_num [lucas]

/-- The classes `r ∈ {0, 3, 6}` of the period-12 table give `lucas r % 8 ∈ {2, 4}`. -/
theorem h1_residue_two_or_four (r : ℕ) (h : r = 0 ∨ r = 3 ∨ r = 6) :
    lucas r % 8 = 2 ∨ lucas r % 8 = 4 := by
  rcases h with h | h | h
  · subst h; exact Or.inl h1_lucas_zero_mod_eight
  · subst h; exact Or.inr h1_lucas_three_mod_eight
  · subst h; exact Or.inl h1_lucas_six_mod_eight

/-! ## `a ^ p % 8` for an odd prime exponent -/

theorem h1_odd_sq_mod_eight (a : ℕ) (ha : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, hd⟩ := Nat.even_mul_succ_self c
  have key : (2 * c + 1) ^ 2 = 8 * d + 1 := by nlinarith
  rw [key]
  omega

theorem h1_odd_pow_mod_eight (a p : ℕ) (ha : Odd a) (hp : Odd p) : a ^ p % 8 = a % 8 := by
  obtain ⟨m, rfl⟩ := hp
  have h1 : a ^ 2 ≡ 1 [MOD 8] := by
    have h := h1_odd_sq_mod_eight a ha
    show a ^ 2 % 8 = 1 % 8
    rw [h]
  have h3 : a * (a ^ 2) ^ m ≡ a [MOD 8] := by
    have h4 := (Nat.ModEq.refl a).mul (by simpa using h1.pow m)
    simpa [Nat.mul_one] using h4
  have hpow : a ^ (2 * m + 1) = a * (a ^ 2) ^ m := by
    rw [pow_succ, pow_mul, mul_comm]
  rw [hpow]
  show a * (a ^ 2) ^ m % 8 = a % 8
  exact h3

/-- For a prime `p > 2`, `a ^ p % 8` is never `2`, `4` or `6`. -/
theorem h1_pow_mod_eight_ne (a p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    a ^ p % 8 ≠ 2 ∧ a ^ p % 8 ≠ 4 ∧ a ^ p % 8 ≠ 6 := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by omega
  rcases Nat.even_or_odd a with ha | ha
  · obtain ⟨b, rfl⟩ := ha
    have hpow : (b + b) ^ p = 2 ^ p * b ^ p := by
      rw [show b + b = 2 * b by ring, mul_pow]
    have h8 : 8 ∣ 2 ^ p := by
      simpa using Nat.pow_dvd_pow 2 hp3
    have hdvd : 8 ∣ (b + b) ^ p := by
      rw [hpow]
      exact dvd_mul_of_dvd_left h8 _
    have hmod : (b + b) ^ p % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have h := h1_odd_pow_mod_eight a p ha hpodd
    rw [h]
    have hlt : a % 8 < 8 := Nat.mod_lt a (by norm_num)
    have hodd : a % 8 % 2 = 1 := by
      obtain ⟨k, hk⟩ := ha
      omega
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## The two target theorems -/

/-- **Infinite sub-case of `H1`**: a Lucas value congruent to `2` or `4` modulo `8` is not an
odd-prime power with non-square base. -/
theorem h1_mod8 {k a p : ℕ} (hk : lucas k % 8 = 2 ∨ lucas k % 8 = 4) (hp : p.Prime)
    (hp2 : 2 < p) (_ha : ¬ IsSquare a) : lucas k ≠ a ^ p := by
  intro h
  obtain ⟨h2, h4, _⟩ := h1_pow_mod_eight_ne a p hp hp2
  rw [h] at hk
  rcases hk with hk | hk
  · exact h2 hk
  · exact h4 hk

/-- **Explicit residue classes**: for `k % 12 ∈ {0, 3, 6}` there is no odd-prime-power
representation `lucas k = a ^ p` with non-square base. -/
theorem h1_classes {k a p : ℕ} (hk : k % 12 = 0 ∨ k % 12 = 3 ∨ k % 12 = 6) (hp : p.Prime)
    (hp2 : 2 < p) (ha : ¬ IsSquare a) : lucas k ≠ a ^ p := by
  refine h1_mod8 (k := k) (a := a) (p := p) ?_ hp hp2 ha
  rw [h1_mod_eight_eq k]
  exact h1_residue_two_or_four (k % 12) hk



/-! ## The reduction -/

/-- Residual of `H1` for exponent `3`: only `k % 12 ∉ {0, 3, 6}` is left. -/
def H1 : Prop :=
  ∀ k a : ℕ, k % 12 ≠ 0 → k % 12 ≠ 3 → k % 12 ≠ 6 → ¬ IsSquare a →
    lucas k ≠ a ^ 3

/-- Residual of `H1` for prime exponents `p >= 5`: only `k % 12 ∉ {0, 3, 6}` is left. -/
def H2 : Prop :=
  ∀ k a p : ℕ, k % 12 ≠ 0 → k % 12 ≠ 3 → k % 12 ≠ 6 → p.Prime → 5 ≤ p →
    ¬ IsSquare a → lucas k ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1.H1 := by
  intro h1 h2 k a p hp hp2 hsq heq
  by_cases h0 : k % 12 = 0
  · exact h1_classes (Or.inl h0) hp hp2 hsq heq
  by_cases h3 : k % 12 = 3
  · exact h1_classes (Or.inr (Or.inl h3)) hp hp2 hsq heq
  by_cases h6 : k % 12 = 6
  · exact h1_classes (Or.inr (Or.inr h6)) hp hp2 hsq heq
  · by_cases hp3 : p = 3
    · subst hp3
      exact h1 k a h0 h3 h6 hsq heq
    · have hp5 : 5 ≤ p := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · omega
      exact h2 k a p h0 h3 h6 hp hp5 hsq heq

end OMA.R_oeis_a113191_R1_H1_R1
