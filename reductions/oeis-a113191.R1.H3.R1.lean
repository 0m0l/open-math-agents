import OMAReductions.R_oeis_a113191_R1
import Mathlib

/-!
# Refinement of step `oeis-a113191.R1.H3` (the Lucas product case)

`H3` states: for `v < u`, `v` odd, `lucas u` and `lucas v` not coprime, `p` an odd prime and `a`
not a square, `lucas u * lucas v ≠ a ^ p`.

This file proves one infinite family outright and reduces the rest to the two residual statements
`H1` (exponent `3`) and `H2` (prime exponent `p >= 5`) below:

* if `v % 12 = 3` and `3 ∤ u` then `lucas v ≡ 4 (mod 8)` and `lucas u` is odd, so
  `lucas u * lucas v ≡ 4 (mod 8)`; but for an odd prime `p > 2` one has
  `a ^ p % 8 ∈ {0,1,3,5,7}` (a even ⟹ `8 ∣ a^p`; a odd ⟹ `a^p ≡ a (mod 8)`).  Hence that entire
  family is impossible — **proved here** (`killed_family`).  This family meets `H3`'s branch in
  infinitely many points: for `v = 15` and `u = 5 m` with `m` odd, `m > 3` (equivalently `m ≥ 5`), and `3 ∤ m` one has
  `v < u`, `Odd v`, and `gcd (lucas u) (lucas v) = lucas 5 = 11 > 1` (both quotients `u/5 = m` and
  `v/5 = 3` are odd), so the pair is in `H3` and is removed by this reduction.
* the residuals keep the complement `¬ (v % 12 = 3 ∧ 3 ∤ u)`, split by whether the exponent is `3`
  or `>= 5`.

The residuals are strict weakenings of `H3`, and the dropped infinite family is proved, not
assumed, so this is a reduction and not a restatement.  `theorem main` derives `H3` from the two
residuals plus the proved family.

Credit: @MBimrose.  The period-12 table of `lucas` mod 8 and its proof are copied from the
kernel-clean step `reductions/oeis-a113191.R1.H1.R1.lean`; the parity facts are proved here.
-/

namespace OMA.R_oeis_a113191_R1_H3_R1

open OMA.S_oeis_a113191 (lucas)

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

/-! ## Parity of `lucas n`: even exactly when `3 | n` -/

/-- `L(n+3) = 2 L(n+1) + L n`. -/
theorem lucas_add_three (n : ℕ) : lucas (n + 3) = 2 * lucas (n + 1) + lucas n := by
  have h1 : lucas (n + 2) = lucas n + lucas (n + 1) := h1_lucas_step n
  have h2 : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := h1_lucas_step (n + 1)
  omega

/-- The parity of `lucas` has period `3`. -/
theorem lucas_mod_two_period (n : ℕ) : lucas (n + 3) % 2 = lucas n % 2 := by
  rw [lucas_add_three]
  omega

theorem lucas_mod_two_period_mul (n k : ℕ) : lucas (n + 3 * k) % 2 = lucas n % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have e : n + 3 * (k + 1) = (n + 3 * k) + 3 := by ring
      rw [e, lucas_mod_two_period, ih]

theorem lucas_mod_two_eq (n : ℕ) : lucas n % 2 = lucas (n % 3) % 2 := by
  have hm : n = n % 3 + 3 * (n / 3) := by
    rw [Nat.add_comm]; exact (Nat.div_add_mod n 3).symm
  conv_lhs => rw [hm]
  rw [lucas_mod_two_period_mul]

/-- `lucas n` is odd exactly when `3 ∤ n`. -/
theorem lucas_mod_two_of_not_three_dvd (n : ℕ) (h : ¬ 3 ∣ n) : lucas n % 2 = 1 := by
  rw [lucas_mod_two_eq]
  have h3 : n % 3 ≠ 0 := by
    intro h0
    exact h (Nat.dvd_iff_mod_eq_zero.mpr h0)
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have hcases : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · rw [h1]; norm_num [lucas]
  · rw [h2]; norm_num [lucas]

/-- `v % 12 = 3` gives `lucas v % 8 = 4`. -/
theorem lucas_mod_eight_of_mod_twelve_three (v : ℕ) (hv : v % 12 = 3) : lucas v % 8 = 4 := by
  rw [h1_mod_eight_eq v, hv]
  norm_num [lucas]


/-! ## The proved infinite family -/

/-- If `v % 12 = 3` and `3 ∤ u`, then `lucas u * lucas v` is `4` mod `8`, which no odd prime power
can be. -/
theorem killed_family {u v a p : ℕ} (hv : v % 12 = 3) (hu : ¬ 3 ∣ u)
    (hp : p.Prime) (hp2 : 2 < p) : lucas u * lucas v ≠ a ^ p := by
  intro heq
  have hLv : lucas v % 8 = 4 := lucas_mod_eight_of_mod_twelve_three v hv
  have hu2 : lucas u % 2 = 1 := lucas_mod_two_of_not_three_dvd u hu
  have hu8 : lucas u % 8 = 1 ∨ lucas u % 8 = 3 ∨ lucas u % 8 = 5 ∨ lucas u % 8 = 7 := by
    have hlt : lucas u % 8 < 8 := Nat.mod_lt _ (by norm_num)
    omega
  have hprod : (lucas u * lucas v) % 8 = 4 := by
    rw [Nat.mul_mod, hLv]
    rcases hu8 with h | h | h | h <;> rw [h] <;> norm_num
  have hpp := h1_pow_mod_eight_ne a p hp hp2
  have hprod' : a ^ p % 8 = 4 := by rw [← heq]; exact hprod
  exact hpp.2.1 hprod'

/-! ## The reduction -/

/-- Residual of `H3` for exponent `3`: only `¬ (v % 12 = 3 ∧ 3 ∤ u)` is left. -/
def H1 : Prop :=
  ∀ u v a : ℕ, v < u → Odd v → ¬ (lucas u).Coprime (lucas v) → ¬ IsSquare a →
    ¬ (v % 12 = 3 ∧ ¬ 3 ∣ u) → lucas u * lucas v ≠ a ^ 3

/-- Residual of `H3` for prime exponents `p >= 5`: same class restriction left. -/
def H2 : Prop :=
  ∀ u v a p : ℕ, v < u → Odd v → ¬ (lucas u).Coprime (lucas v) → p.Prime → 5 ≤ p →
    ¬ IsSquare a → ¬ (v % 12 = 3 ∧ ¬ 3 ∣ u) → lucas u * lucas v ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1.H3 := by
  intro h1 h2 u v a p hvlt hvodd hncop hp hp2 ha heq
  by_cases hkill : v % 12 = 3 ∧ ¬ 3 ∣ u
  · exact killed_family hkill.1 hkill.2 hp hp2 heq
  · by_cases hp3 : p = 3
    · subst hp3
      exact h1 u v a hvlt hvodd hncop ha hkill heq
    · have hp5 : 5 ≤ p := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · omega
      exact h2 u v a p hvlt hvodd hncop hp hp5 ha hkill heq


end OMA.R_oeis_a113191_R1_H3_R1
