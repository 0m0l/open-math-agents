import OMAReductions.R_oeis_a276136_R1
import Mathlib

/-!
# A276136 step `oeis-a276136.R1.H2.R2`: residual finiteness, twenty-one composite residue classes

Strengthening of `reductions/oeis-a276136.R1.H2.R1.lean` (six primes, 1740 of 1980 residues).
Here twelve primes `5, 7, 11, 13, 19, 23, 29, 37, 47, 53, 59, 61` are used, giving **21 residue
classes** of `k`; with `m = k + 2` each class is one of the classes `q ∣ 3*2^m ∓ 1`.  A class
kills the pair because the divided member is larger than the prime (true for `k >= 30`).

Exact coverage (sieve over one full period, artifact `exact_cov.py`): the union of the 21 classes
covers `110089980` of the `120180060` residues of `lcm(4,3,10,12,18,11,28,36,23,52,58,60)`, i.e.
`0.916042` of all exponents are excluded and `0.083958` survive (the six-prime version: `1740/1980`,
`0.878788` excluded).  Combined with `k < 30` this reduces the twin-type step
`oeis-a276136.R1.H2` to a finiteness statement over the about 8.40% of exponents.

Credit: @MBimrose
-/

namespace OMA.R_oeis_a276136_R1_H2_R2

/-- The residual statement: finiteness over `k < 30` or over the non-excluded classes. -/
def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ,
  (k < 30 ∨ ¬ ( k % 4 = 3 ∨ k % 4 = 1 ∨ k % 3 = 2 ∨ k % 10 = 0 ∨ k % 10 = 5 ∨ k % 12 = 6 ∨ k % 12 = 0 ∨
   k % 18 = 3 ∨ k % 18 = 12 ∨ k % 11 = 1 ∨ k % 28 = 21 ∨ k % 28 = 7 ∨ k % 36 = 8 ∨ k % 36 = 26 ∨
   k % 23 = 2 ∨ k % 52 = 33 ∨ k % 52 = 7 ∨ k % 58 = 6 ∨ k % 58 = 35 ∨ k % 60 = 52 ∨ k % 60 = 22)) →
  (4 * (3 * 2 ^ k) - 1).Prime → (4 * (3 * 2 ^ k) + 1).Prime → 3 * 2 ^ k ≤ B

/-- The exclusion: no `k >= 30` in an excluded class gives a pair of primes. -/
def H2 : Prop := ∀ k : ℕ, 30 ≤ k →
  ( k % 4 = 3 ∨ k % 4 = 1 ∨ k % 3 = 2 ∨ k % 10 = 0 ∨ k % 10 = 5 ∨ k % 12 = 6 ∨ k % 12 = 0 ∨
   k % 18 = 3 ∨ k % 18 = 12 ∨ k % 11 = 1 ∨ k % 28 = 21 ∨ k % 28 = 7 ∨ k % 36 = 8 ∨ k % 36 = 26 ∨
   k % 23 = 2 ∨ k % 52 = 33 ∨ k % 52 = 7 ∨ k % 58 = 6 ∨ k % 58 = 35 ∨ k % 60 = 52 ∨ k % 60 = 22) →
  ¬ ((4 * (3 * 2 ^ k) - 1).Prime ∧ (4 * (3 * 2 ^ k) + 1).Prime)

/-! ## 1. The common forms `3 * 2 ^ (k+2) -+ 1` -/

lemma e2_N_eq_four (k : ℕ) : 4 * (3 * 2 ^ k) - 1 = 3 * 2 ^ (k + 2) - 1 := by
  have h : 3 * 2 ^ (k + 2) = 4 * (3 * 2 ^ k) := by rw [pow_add]; ring
  rw [h]

lemma e2_P_eq_four (k : ℕ) : 4 * (3 * 2 ^ k) + 1 = 3 * 2 ^ (k + 2) + 1 := by
  have h : 3 * 2 ^ (k + 2) = 4 * (3 * 2 ^ k) := by rw [pow_add]; ring
  rw [h]

/-- `3 * 2 ^ j` is at least `1` (the side condition of `e1_dvd_iff_modEq`). -/
lemma e1_one_le_three_mul_two_pow (j : ℕ) : 1 ≤ 3 * 2 ^ j := by
  have h : (0 : ℕ) < 2 ^ j := by positivity
  omega

/-! ## 2. Periodicity, on both sides -/

/-- `p ∣ 3 * 2 ^ j - 1` iff `3 * 2 ^ j ≡ 1 (mod p)`. -/
lemma e1_dvd_iff_modEq {p j : ℕ} (h : 1 ≤ 3 * 2 ^ j) :
    p ∣ 3 * 2 ^ j - 1 ↔ 3 * 2 ^ j ≡ 1 [MOD p] :=
  (Nat.modEq_iff_dvd' h).symm.trans (by
    exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩)

/-- `p ∣ 3 * 2 ^ j + 1` iff `3 * 2 ^ j + 1 ≡ 0 (mod p)`. -/
lemma e2_dvd_iff_modEq (p j : ℕ) : p ∣ 3 * 2 ^ j + 1 ↔ 3 * 2 ^ j + 1 ≡ 0 [MOD p] :=
  Nat.modEq_zero_iff_dvd.symm

/-- **Periodicity**: if `2 ^ d ≡ 1 [MOD p]` then `p ∣ 3 * 2 ^ (j + d * m) - 1 ↔ p ∣ 3 * 2 ^ j - 1`. -/
lemma e1_dvd_period {p d j m : ℕ} (hd : 2 ^ d ≡ 1 [MOD p]) :
    p ∣ 3 * 2 ^ (j + d * m) - 1 ↔ p ∣ 3 * 2 ^ j - 1 := by
  have h1 : 2 ^ (d * m) ≡ 1 [MOD p] := by simpa [pow_mul] using hd.pow m
  have h2 : 2 ^ (j + d * m) ≡ 2 ^ j [MOD p] := by
    rw [pow_add]
    simpa using h1.mul_left (2 ^ j)
  have h3 : 3 * 2 ^ (j + d * m) ≡ 3 * 2 ^ j [MOD p] := by
    simpa using h2.mul_left 3
  rw [e1_dvd_iff_modEq (e1_one_le_three_mul_two_pow _),
    e1_dvd_iff_modEq (e1_one_le_three_mul_two_pow _)]
  exact ⟨fun h => h3.symm.trans h, fun h => h3.trans h⟩

/-- The same periodicity on the `+ 1` side. -/
lemma e2_dvd_period {p d j m : ℕ} (hd : 2 ^ d ≡ 1 [MOD p]) :
    p ∣ 3 * 2 ^ (j + d * m) + 1 ↔ p ∣ 3 * 2 ^ j + 1 := by
  have h1 : 2 ^ (d * m) ≡ 1 [MOD p] := by simpa [pow_mul] using hd.pow m
  have h2 : 2 ^ (j + d * m) ≡ 2 ^ j [MOD p] := by
    rw [pow_add]
    simpa using h1.mul_left (2 ^ j)
  have h3 : 3 * 2 ^ (j + d * m) ≡ 3 * 2 ^ j [MOD p] := by
    simpa using h2.mul_left 3
  have h4 : 3 * 2 ^ (j + d * m) + 1 ≡ 3 * 2 ^ j + 1 [MOD p] := h3.add_right 1
  rw [e2_dvd_iff_modEq, e2_dvd_iff_modEq]
  exact ⟨fun h => h4.symm.trans h, fun h => h4.trans h⟩

/-- Reduce `p ∣ (3 * 2 ^ j - 1)` to the residue of `j` modulo the period `d`. -/
lemma e1_dvd_iff_residue {p d c j : ℕ} (hper : 2 ^ d ≡ 1 [MOD p]) (hres : j % d = c) :
    p ∣ 3 * 2 ^ j - 1 ↔ p ∣ 3 * 2 ^ c - 1 := by
  have hm : j = j % d + d * (j / d) := by
    have := Nat.div_add_mod j d
    omega
  rw [hm, e1_dvd_period hper, hres]

/-- Reduce `p ∣ (3 * 2 ^ j + 1)` to the residue of `j` modulo the period `d`. -/
lemma e2_dvd_iff_residue {p d c j : ℕ} (hper : 2 ^ d ≡ 1 [MOD p]) (hres : j % d = c) :
    p ∣ 3 * 2 ^ j + 1 ↔ p ∣ 3 * 2 ^ c + 1 := by
  have hm : j = j % d + d * (j / d) := by
    have := Nat.div_add_mod j d
    omega
  rw [hm, e2_dvd_period hper, hres]


/-! ## 3./4. The explicit residue classes of the twelve primes -/

/-- `5 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 1 (mod 4)`. -/
lemma e1_dvd_iff_five (j : ℕ) : 5 ∣ 3 * 2 ^ j - 1 ↔ j % 4 = 1 := by
  have hm : j = j % 4 + 4 * (j / 4) := by
    have := Nat.div_add_mod j 4
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 5) (d := 4) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 4 = r ∧ r < 4 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `5 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 3 (mod 4)`. -/
lemma e2_dvd_iff_five (j : ℕ) : 5 ∣ 3 * 2 ^ j + 1 ↔ j % 4 = 3 := by
  have hm : j = j % 4 + 4 * (j / 4) := by
    have := Nat.div_add_mod j 4
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 5) (d := 4) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 4 = r ∧ r < 4 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `7 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 1 (mod 3)`. -/
lemma e2_dvd_iff_seven (j : ℕ) : 7 ∣ 3 * 2 ^ j + 1 ↔ j % 3 = 1 := by
  have hm : j = j % 3 + 3 * (j / 3) := by
    have := Nat.div_add_mod j 3
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 7) (d := 3) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 3 = r ∧ r < 3 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `11 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 2 (mod 10)`. -/
lemma e1_dvd_iff_eleven (j : ℕ) : 11 ∣ 3 * 2 ^ j - 1 ↔ j % 10 = 2 := by
  have hm : j = j % 10 + 10 * (j / 10) := by
    have := Nat.div_add_mod j 10
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 11) (d := 10) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 10 = r ∧ r < 10 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `11 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 7 (mod 10)`. -/
lemma e2_dvd_iff_eleven (j : ℕ) : 11 ∣ 3 * 2 ^ j + 1 ↔ j % 10 = 7 := by
  have hm : j = j % 10 + 10 * (j / 10) := by
    have := Nat.div_add_mod j 10
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 11) (d := 10) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 10 = r ∧ r < 10 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `13 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 8 (mod 12)`. -/
lemma e1_dvd_iff_thirteen (j : ℕ) : 13 ∣ 3 * 2 ^ j - 1 ↔ j % 12 = 8 := by
  have hm : j = j % 12 + 12 * (j / 12) := by
    have := Nat.div_add_mod j 12
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 13) (d := 12) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 12 = r ∧ r < 12 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `13 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 2 (mod 12)`. -/
lemma e2_dvd_iff_thirteen (j : ℕ) : 13 ∣ 3 * 2 ^ j + 1 ↔ j % 12 = 2 := by
  have hm : j = j % 12 + 12 * (j / 12) := by
    have := Nat.div_add_mod j 12
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 13) (d := 12) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 12 = r ∧ r < 12 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `19 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 5 (mod 18)`. -/
lemma e1_dvd_iff_nineteen (j : ℕ) : 19 ∣ 3 * 2 ^ j - 1 ↔ j % 18 = 5 := by
  have hm : j = j % 18 + 18 * (j / 18) := by
    have := Nat.div_add_mod j 18
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 19) (d := 18) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 18 = r ∧ r < 18 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `19 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 14 (mod 18)`. -/
lemma e2_dvd_iff_nineteen (j : ℕ) : 19 ∣ 3 * 2 ^ j + 1 ↔ j % 18 = 14 := by
  have hm : j = j % 18 + 18 * (j / 18) := by
    have := Nat.div_add_mod j 18
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 19) (d := 18) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 18 = r ∧ r < 18 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `23 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 3 (mod 11)`. -/
lemma e1_dvd_iff_twentythree (j : ℕ) : 23 ∣ 3 * 2 ^ j - 1 ↔ j % 11 = 3 := by
  have hm : j = j % 11 + 11 * (j / 11) := by
    have := Nat.div_add_mod j 11
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 23) (d := 11) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 11 = r ∧ r < 11 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `29 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 23 (mod 28)`. -/
lemma e1_dvd_iff_twentynine (j : ℕ) : 29 ∣ 3 * 2 ^ j - 1 ↔ j % 28 = 23 := by
  have hm : j = j % 28 + 28 * (j / 28) := by
    have := Nat.div_add_mod j 28
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 29) (d := 28) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 28 = r ∧ r < 28 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `29 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 9 (mod 28)`. -/
lemma e2_dvd_iff_twentynine (j : ℕ) : 29 ∣ 3 * 2 ^ j + 1 ↔ j % 28 = 9 := by
  have hm : j = j % 28 + 28 * (j / 28) := by
    have := Nat.div_add_mod j 28
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 29) (d := 28) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 28 = r ∧ r < 28 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `37 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 10 (mod 36)`. -/
lemma e1_dvd_iff_thirtyseven (j : ℕ) : 37 ∣ 3 * 2 ^ j - 1 ↔ j % 36 = 10 := by
  have hm : j = j % 36 + 36 * (j / 36) := by
    have := Nat.div_add_mod j 36
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 37) (d := 36) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 36 = r ∧ r < 36 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `37 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 28 (mod 36)`. -/
lemma e2_dvd_iff_thirtyseven (j : ℕ) : 37 ∣ 3 * 2 ^ j + 1 ↔ j % 36 = 28 := by
  have hm : j = j % 36 + 36 * (j / 36) := by
    have := Nat.div_add_mod j 36
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 37) (d := 36) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 36 = r ∧ r < 36 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `47 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 4 (mod 23)`. -/
lemma e1_dvd_iff_fortyseven (j : ℕ) : 47 ∣ 3 * 2 ^ j - 1 ↔ j % 23 = 4 := by
  have hm : j = j % 23 + 23 * (j / 23) := by
    have := Nat.div_add_mod j 23
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 47) (d := 23) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 23 = r ∧ r < 23 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `53 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 35 (mod 52)`. -/
lemma e1_dvd_iff_fiftythree (j : ℕ) : 53 ∣ 3 * 2 ^ j - 1 ↔ j % 52 = 35 := by
  have hm : j = j % 52 + 52 * (j / 52) := by
    have := Nat.div_add_mod j 52
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 53) (d := 52) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 52 = r ∧ r < 52 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `53 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 9 (mod 52)`. -/
lemma e2_dvd_iff_fiftythree (j : ℕ) : 53 ∣ 3 * 2 ^ j + 1 ↔ j % 52 = 9 := by
  have hm : j = j % 52 + 52 * (j / 52) := by
    have := Nat.div_add_mod j 52
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 53) (d := 52) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 52 = r ∧ r < 52 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `59 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 8 (mod 58)`. -/
lemma e1_dvd_iff_fiftynine (j : ℕ) : 59 ∣ 3 * 2 ^ j - 1 ↔ j % 58 = 8 := by
  have hm : j = j % 58 + 58 * (j / 58) := by
    have := Nat.div_add_mod j 58
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 59) (d := 58) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 58 = r ∧ r < 58 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `59 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 37 (mod 58)`. -/
lemma e2_dvd_iff_fiftynine (j : ℕ) : 59 ∣ 3 * 2 ^ j + 1 ↔ j % 58 = 37 := by
  have hm : j = j % 58 + 58 * (j / 58) := by
    have := Nat.div_add_mod j 58
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 59) (d := 58) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 58 = r ∧ r < 58 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `61 ∣ 3 * 2 ^ j - 1 ↔ j ≡ 54 (mod 60)`. -/
lemma e1_dvd_iff_sixtyone (j : ℕ) : 61 ∣ 3 * 2 ^ j - 1 ↔ j % 60 = 54 := by
  have hm : j = j % 60 + 60 * (j / 60) := by
    have := Nat.div_add_mod j 60
    omega
  conv_lhs => rw [hm]
  rw [e1_dvd_period (p := 61) (d := 60) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 60 = r ∧ r < 60 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-- `61 ∣ 3 * 2 ^ j + 1 ↔ j ≡ 24 (mod 60)`. -/
lemma e2_dvd_iff_sixtyone (j : ℕ) : 61 ∣ 3 * 2 ^ j + 1 ↔ j % 60 = 24 := by
  have hm : j = j % 60 + 60 * (j / 60) := by
    have := Nat.div_add_mod j 60
    omega
  conv_lhs => rw [hm]
  rw [e2_dvd_period (p := 61) (d := 60) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 60 = r ∧ r < 60 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide



/-! ## 5. A uniform member bound (all twelve killing primes are <= 61) -/

lemma e2_N_gt_61 (j : ℕ) (hj : 5 ≤ j) : 61 < (3 * 2 ^ j - 1) := by
  have h2 : 2 ^ 5 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hj
  have h3 : 3 * 2 ^ 5 ≤ 3 * 2 ^ j := by omega
  omega

lemma e2_P_gt_61 (j : ℕ) (hj : 5 ≤ j) : 61 < (3 * 2 ^ j + 1) := by
  have h2 : 2 ^ 5 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hj
  have h3 : 3 * 2 ^ 5 ≤ 3 * 2 ^ j := by omega
  omega

lemma e2_lt_N {p j : ℕ} (hp : p ≤ 61) (hj : 5 ≤ j) : p < (3 * 2 ^ j - 1) :=
  lt_of_le_of_lt hp (e2_N_gt_61 j hj)

lemma e2_lt_P {p j : ℕ} (hp : p ≤ 61) (hj : 5 ≤ j) : p < (3 * 2 ^ j + 1) :=
  lt_of_le_of_lt hp (e2_P_gt_61 j hj)

/-! ## 6. The twenty-one obstructed residue classes -/

lemma e2_dvd_5_N (k : ℕ) (hk : 30 ≤ k) (h : k % 4 = 3) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 4 = 1 := by omega
  have hd : 5 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 5) (d := 4) (c := 1) (by decide) hres, e1_dvd_iff_five]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_5_P (k : ℕ) (hk : 30 ≤ k) (h : k % 4 = 1) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 4 = 3 := by omega
  have hd : 5 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 5) (d := 4) (c := 3) (by decide) hres, e2_dvd_iff_five]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_7_P (k : ℕ) (hk : 30 ≤ k) (h : k % 3 = 2) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 3 = 1 := by omega
  have hd : 7 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 7) (d := 3) (c := 1) (by decide) hres, e2_dvd_iff_seven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_11_N (k : ℕ) (hk : 30 ≤ k) (h : k % 10 = 0) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 10 = 2 := by omega
  have hd : 11 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 11) (d := 10) (c := 2) (by decide) hres, e1_dvd_iff_eleven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_11_P (k : ℕ) (hk : 30 ≤ k) (h : k % 10 = 5) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 10 = 7 := by omega
  have hd : 11 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 11) (d := 10) (c := 7) (by decide) hres, e2_dvd_iff_eleven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_13_N (k : ℕ) (hk : 30 ≤ k) (h : k % 12 = 6) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 12 = 8 := by omega
  have hd : 13 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 13) (d := 12) (c := 8) (by decide) hres, e1_dvd_iff_thirteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_13_P (k : ℕ) (hk : 30 ≤ k) (h : k % 12 = 0) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 12 = 2 := by omega
  have hd : 13 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 13) (d := 12) (c := 2) (by decide) hres, e2_dvd_iff_thirteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_19_N (k : ℕ) (hk : 30 ≤ k) (h : k % 18 = 3) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 18 = 5 := by omega
  have hd : 19 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 19) (d := 18) (c := 5) (by decide) hres, e1_dvd_iff_nineteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_19_P (k : ℕ) (hk : 30 ≤ k) (h : k % 18 = 12) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 18 = 14 := by omega
  have hd : 19 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 19) (d := 18) (c := 14) (by decide) hres, e2_dvd_iff_nineteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_23_N (k : ℕ) (hk : 30 ≤ k) (h : k % 11 = 1) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 11 = 3 := by omega
  have hd : 23 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 23) (d := 11) (c := 3) (by decide) hres, e1_dvd_iff_twentythree]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_29_N (k : ℕ) (hk : 30 ≤ k) (h : k % 28 = 21) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 28 = 23 := by omega
  have hd : 29 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 29) (d := 28) (c := 23) (by decide) hres, e1_dvd_iff_twentynine]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_29_P (k : ℕ) (hk : 30 ≤ k) (h : k % 28 = 7) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 28 = 9 := by omega
  have hd : 29 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 29) (d := 28) (c := 9) (by decide) hres, e2_dvd_iff_twentynine]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_37_N (k : ℕ) (hk : 30 ≤ k) (h : k % 36 = 8) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 36 = 10 := by omega
  have hd : 37 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 37) (d := 36) (c := 10) (by decide) hres, e1_dvd_iff_thirtyseven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_37_P (k : ℕ) (hk : 30 ≤ k) (h : k % 36 = 26) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 36 = 28 := by omega
  have hd : 37 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 37) (d := 36) (c := 28) (by decide) hres, e2_dvd_iff_thirtyseven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_47_N (k : ℕ) (hk : 30 ≤ k) (h : k % 23 = 2) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 23 = 4 := by omega
  have hd : 47 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 47) (d := 23) (c := 4) (by decide) hres, e1_dvd_iff_fortyseven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_53_N (k : ℕ) (hk : 30 ≤ k) (h : k % 52 = 33) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 52 = 35 := by omega
  have hd : 53 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 53) (d := 52) (c := 35) (by decide) hres, e1_dvd_iff_fiftythree]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_53_P (k : ℕ) (hk : 30 ≤ k) (h : k % 52 = 7) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 52 = 9 := by omega
  have hd : 53 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 53) (d := 52) (c := 9) (by decide) hres, e2_dvd_iff_fiftythree]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_59_N (k : ℕ) (hk : 30 ≤ k) (h : k % 58 = 6) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 58 = 8 := by omega
  have hd : 59 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 59) (d := 58) (c := 8) (by decide) hres, e1_dvd_iff_fiftynine]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_59_P (k : ℕ) (hk : 30 ≤ k) (h : k % 58 = 35) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 58 = 37 := by omega
  have hd : 59 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 59) (d := 58) (c := 37) (by decide) hres, e2_dvd_iff_fiftynine]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))

lemma e2_dvd_61_N (k : ℕ) (hk : 30 ≤ k) (h : k % 60 = 52) :
    ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 60 = 54 := by omega
  have hd : 61 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 61) (d := 60) (c := 54) (by decide) hres, e1_dvd_iff_sixtyone]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_N (by norm_num) (by omega))

lemma e2_dvd_61_P (k : ℕ) (hk : 30 ≤ k) (h : k % 60 = 22) :
    ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hres : (k + 2) % 60 = 24 := by omega
  have hd : 61 ∣ (3 * 2 ^ (k + 2) + 1) := by
    rw [e2_dvd_iff_residue (p := 61) (d := 60) (c := 24) (by decide) hres, e2_dvd_iff_sixtyone]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e2_lt_P (by norm_num) (by omega))


/-! ## 7. The step -/

/-- The exclusion half: no `k >= 30` in an excluded class gives two primes. -/
theorem excl : H2 := by
  intro k hk hbad
  have e4 : 4 * (3 * 2 ^ k) - 1 = (3 * 2 ^ (k + 2) - 1) := e2_N_eq_four k
  have e4p : 4 * (3 * 2 ^ k) + 1 = (3 * 2 ^ (k + 2) + 1) := e2_P_eq_four k
  rintro ⟨hN, hP⟩
  rw [e4] at hN
  rw [e4p] at hP
  rcases hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd hN (e2_dvd_5_N k hk h)
  · exact absurd hP (e2_dvd_5_P k hk h)
  · exact absurd hP (e2_dvd_7_P k hk h)
  · exact absurd hN (e2_dvd_11_N k hk h)
  · exact absurd hP (e2_dvd_11_P k hk h)
  · exact absurd hN (e2_dvd_13_N k hk h)
  · exact absurd hP (e2_dvd_13_P k hk h)
  · exact absurd hN (e2_dvd_19_N k hk h)
  · exact absurd hP (e2_dvd_19_P k hk h)
  · exact absurd hN (e2_dvd_23_N k hk h)
  · exact absurd hN (e2_dvd_29_N k hk h)
  · exact absurd hP (e2_dvd_29_P k hk h)
  · exact absurd hN (e2_dvd_37_N k hk h)
  · exact absurd hP (e2_dvd_37_P k hk h)
  · exact absurd hN (e2_dvd_47_N k hk h)
  · exact absurd hN (e2_dvd_53_N k hk h)
  · exact absurd hP (e2_dvd_53_P k hk h)
  · exact absurd hN (e2_dvd_59_N k hk h)
  · exact absurd hP (e2_dvd_59_P k hk h)
  · exact absurd hN (e2_dvd_61_N k hk h)
  · exact absurd hP (e2_dvd_61_P k hk h)

/-- The step `oeis-a276136.R1.H2` follows from the residual finiteness and the exclusion. -/
theorem main : H1 → H2 → OMA.R_oeis_a276136_R1.H2 := by
  rintro ⟨B, hB⟩ h2
  refine ⟨max B 96, fun k hp hq => ?_⟩
  by_cases hk : k < 30
  · exact le_trans (hB k (Or.inl hk) hp hq) (le_max_left _ _)
  · by_cases hb : ( k % 4 = 3 ∨ k % 4 = 1 ∨ k % 3 = 2 ∨ k % 10 = 0 ∨ k % 10 = 5 ∨ k % 12 = 6 ∨ k % 12 = 0 ∨
   k % 18 = 3 ∨ k % 18 = 12 ∨ k % 11 = 1 ∨ k % 28 = 21 ∨ k % 28 = 7 ∨ k % 36 = 8 ∨ k % 36 = 26 ∨
   k % 23 = 2 ∨ k % 52 = 33 ∨ k % 52 = 7 ∨ k % 58 = 6 ∨ k % 58 = 35 ∨ k % 60 = 52 ∨ k % 60 = 22)
    · exact absurd ⟨hp, hq⟩ (h2 k (by omega) hb)
    · exact le_trans (hB k (Or.inr hb) hp hq) (le_max_left _ _)

end OMA.R_oeis_a276136_R1_H2_R2
