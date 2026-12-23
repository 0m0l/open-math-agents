-- Credit: @MBimrose
import OMAReductions.R_oeis_a276136_R1
import Mathlib

/-!
# A276136 step `oeis-a276136.R1.H1`: residual finiteness after removing the composite classes

The reduction `reductions/oeis-a276136.R1.lean` proves the OEIS A276136 conjecture from `H1`, which
asserts that `4 * (3 * 2 ^ k) - 1` and `2 * (3 * 2 ^ k) - 1` are both prime only finitely often.

This file splits that statement into a part proved here and a strictly smaller open part.  With
`t = 3 * 2 ^ k` the two numbers are `3 * 2 ^ (k+2) - 1` and `3 * 2 ^ (k+1) - 1`.  For each of the
primes `5, 11, 13, 19, 23` the residue classes of `k` modulo the order of `2` for which it divides one
of the two numbers are computed; whenever `k >= 30` lies in one of those classes the divided member is
strictly larger than the prime, hence composite, so the pair is not a pair of primes.  Those ten
exclusions are proved below (`H2`, discharged by the lemma `excl`).

`H1` is the residual statement: the same finiteness assertion, but only over `k < 30` or over the
classes not excluded.  The finite range `k < 30` is needed because a member can *equal* its divisor
there, for example `5 = 3 * 2 ^ 1 - 1`.
-/

namespace OMA.R_oeis_a276136_R1_H1_R1

def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ, (k < 30 ∨ ¬ (k % 4 = 0 ∨ k % 4 = 3 ∨ k % 10 = 1 ∨ k % 10 = 0 ∨ k % 12 = 7 ∨ k % 12 = 6 ∨
  k % 18 = 4 ∨ k % 18 = 3 ∨ k % 11 = 2 ∨ k % 11 = 1)) →
  (4 * (3 * 2 ^ k) - 1).Prime → (2 * (3 * 2 ^ k) - 1).Prime → 3 * 2 ^ k ≤ B

def H2 : Prop := ∀ k : ℕ, 30 ≤ k → (k % 4 = 0 ∨ k % 4 = 3 ∨ k % 10 = 1 ∨ k % 10 = 0 ∨ k % 12 = 7 ∨ k % 12 = 6 ∨
  k % 18 = 4 ∨ k % 18 = 3 ∨ k % 11 = 2 ∨ k % 11 = 1) →
  ¬ ((4 * (3 * 2 ^ k) - 1).Prime ∧ (2 * (3 * 2 ^ k) - 1).Prime)



/-! ## 1. The common form `(3 * 2 ^ j - 1) = 3 * 2 ^ j - 1` -/


lemma e1_N_eq_four (k : ℕ) : 4 * (3 * 2 ^ k) - 1 = 3 * 2 ^ (k + 2) - 1 := by
  have h : 3 * 2 ^ (k + 2) = 4 * (3 * 2 ^ k) := by rw [pow_add]; ring
  rw [h]


lemma e1_N_eq_two (k : ℕ) : 2 * (3 * 2 ^ k) - 1 = 3 * 2 ^ (k + 1) - 1 := by
  have h : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_add]; ring
  rw [h]


/-- `3 * 2 ^ j` is at least `1` (the side condition of `e1_dvd_iff_modEq`). -/
lemma e1_one_le_three_mul_two_pow (j : ℕ) : 1 ≤ 3 * 2 ^ j := by
  have h : (0 : ℕ) < 2 ^ j := by positivity
  omega

/-! ## 2. Periodicity -/

/-- `p ∣ 3 * 2 ^ j - 1` iff `3 * 2 ^ j ≡ 1 (mod p)`. -/
lemma e1_dvd_iff_modEq {p j : ℕ} (h : 1 ≤ 3 * 2 ^ j) :
    p ∣ 3 * 2 ^ j - 1 ↔ 3 * 2 ^ j ≡ 1 [MOD p] :=
  (Nat.modEq_iff_dvd' h).symm.trans (by
    exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩)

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

/-- Reduce `p ∣ (3 * 2 ^ j - 1)` to the residue of `j` modulo the period `d`. -/
lemma e1_dvd_iff_residue {p d c j : ℕ} (hper : 2 ^ d ≡ 1 [MOD p]) (hres : j % d = c) :
    p ∣ 3 * 2 ^ j - 1 ↔ p ∣ 3 * 2 ^ c - 1 := by
  have hm : j = j % d + d * (j / d) := by
    have := Nat.div_add_mod j d
    omega
  rw [hm, e1_dvd_period hper, hres]

/-! ## 3. The explicit primes -/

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

/-! ## 4. A uniform member bound -/

lemma e1_N_gt_23 (j : ℕ) (hj : 5 ≤ j) : 23 < (3 * 2 ^ j - 1) := by
  have h2 : 2 ^ 5 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hj
  have h3 : 3 * 2 ^ 5 ≤ 3 * 2 ^ j := by omega
  omega

/-- Every killing prime `p ≤ 23` is strictly below the member (for `j ≥ 5`). -/
lemma e1_lt_N {p j : ℕ} (hp : p ≤ 23) (hj : 5 ≤ j) : p < (3 * 2 ^ j - 1) :=
  lt_of_le_of_lt hp (e1_N_gt_23 j hj)

/-! ## 5. The ten obstructed residue classes

Each lemma says: at those `k` the indicated member is divisible by the prime and strictly
larger than it, hence composite.  `_g` refers to the member `4 * (3 * 2 ^ k) - 1 = e1_N (k+2)`,
`_f` to `2 * (3 * 2 ^ k) - 1 = e1_N (k+1)`. -/

lemma e1_dvd_5_f (k : ℕ) (hk : 30 ≤ k) (h : k % 4 = 0) : ¬ ((3 * 2 ^ (k + 1) - 1)).Prime := by
  have hres : (k + 1) % 4 = 1 := by omega
  have hd : 5 ∣ (3 * 2 ^ (k + 1) - 1) := by
    rw [e1_dvd_iff_residue (p := 5) (d := 4) (c := 1) (by decide) hres, e1_dvd_iff_five]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_5_g (k : ℕ) (hk : 30 ≤ k) (h : k % 4 = 3) : ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 4 = 1 := by omega
  have hd : 5 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 5) (d := 4) (c := 1) (by decide) hres, e1_dvd_iff_five]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_11_f (k : ℕ) (hk : 30 ≤ k) (h : k % 10 = 1) : ¬ ((3 * 2 ^ (k + 1) - 1)).Prime := by
  have hres : (k + 1) % 10 = 2 := by omega
  have hd : 11 ∣ (3 * 2 ^ (k + 1) - 1) := by
    rw [e1_dvd_iff_residue (p := 11) (d := 10) (c := 2) (by decide) hres, e1_dvd_iff_eleven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_11_g (k : ℕ) (hk : 30 ≤ k) (h : k % 10 = 0) : ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 10 = 2 := by omega
  have hd : 11 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 11) (d := 10) (c := 2) (by decide) hres, e1_dvd_iff_eleven]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_13_f (k : ℕ) (hk : 30 ≤ k) (h : k % 12 = 7) : ¬ ((3 * 2 ^ (k + 1) - 1)).Prime := by
  have hres : (k + 1) % 12 = 8 := by omega
  have hd : 13 ∣ (3 * 2 ^ (k + 1) - 1) := by
    rw [e1_dvd_iff_residue (p := 13) (d := 12) (c := 8) (by decide) hres, e1_dvd_iff_thirteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_13_g (k : ℕ) (hk : 30 ≤ k) (h : k % 12 = 6) : ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 12 = 8 := by omega
  have hd : 13 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 13) (d := 12) (c := 8) (by decide) hres, e1_dvd_iff_thirteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_19_f (k : ℕ) (hk : 30 ≤ k) (h : k % 18 = 4) : ¬ ((3 * 2 ^ (k + 1) - 1)).Prime := by
  have hres : (k + 1) % 18 = 5 := by omega
  have hd : 19 ∣ (3 * 2 ^ (k + 1) - 1) := by
    rw [e1_dvd_iff_residue (p := 19) (d := 18) (c := 5) (by decide) hres, e1_dvd_iff_nineteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_19_g (k : ℕ) (hk : 30 ≤ k) (h : k % 18 = 3) : ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 18 = 5 := by omega
  have hd : 19 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 19) (d := 18) (c := 5) (by decide) hres, e1_dvd_iff_nineteen]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_23_f (k : ℕ) (hk : 30 ≤ k) (h : k % 11 = 2) : ¬ ((3 * 2 ^ (k + 1) - 1)).Prime := by
  have hres : (k + 1) % 11 = 3 := by omega
  have hd : 23 ∣ (3 * 2 ^ (k + 1) - 1) := by
    rw [e1_dvd_iff_residue (p := 23) (d := 11) (c := 3) (by decide) hres, e1_dvd_iff_twentythree]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

lemma e1_dvd_23_g (k : ℕ) (hk : 30 ≤ k) (h : k % 11 = 1) : ¬ ((3 * 2 ^ (k + 2) - 1)).Prime := by
  have hres : (k + 2) % 11 = 3 := by omega
  have hd : 23 ∣ (3 * 2 ^ (k + 2) - 1) := by
    rw [e1_dvd_iff_residue (p := 23) (d := 11) (c := 3) (by decide) hres, e1_dvd_iff_twentythree]
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) (e1_lt_N (by norm_num) (by omega))

/-! ## 6. The step -/


/-- The exclusion half: no `k >= 30` in a bad class gives two primes. -/
theorem excl : H2 := by
  intro k hk hbad
  have e4 : 4 * (3 * 2 ^ k) - 1 = (3 * 2 ^ (k + 2) - 1) := e1_N_eq_four k
  have e2 : 2 * (3 * 2 ^ k) - 1 = (3 * 2 ^ (k + 1) - 1) := e1_N_eq_two k
  rintro ⟨h4, h2⟩
  rw [e4] at h4
  rw [e2] at h2
  rcases hbad with h | h | h | h | h | h | h | h | h | h
  · exact absurd h2 (e1_dvd_5_f k hk h)
  · exact absurd h4 (e1_dvd_5_g k hk h)
  · exact absurd h2 (e1_dvd_11_f k hk h)
  · exact absurd h4 (e1_dvd_11_g k hk h)
  · exact absurd h2 (e1_dvd_13_f k hk h)
  · exact absurd h4 (e1_dvd_13_g k hk h)
  · exact absurd h2 (e1_dvd_19_f k hk h)
  · exact absurd h4 (e1_dvd_19_g k hk h)
  · exact absurd h2 (e1_dvd_23_f k hk h)
  · exact absurd h4 (e1_dvd_23_g k hk h)

/-- The step `oeis-a276136.R1.H1` follows from the residual finiteness and the exclusion. -/
theorem main : H1 → H2 → OMA.R_oeis_a276136_R1.H1 := by
  rintro ⟨B, hB⟩ h2
  refine ⟨max B 96, fun k hp hq => ?_⟩
  by_cases hk : k < 30
  · exact le_trans (hB k (Or.inl hk) hp hq) (le_max_left _ _)
  · by_cases hb : (k % 4 = 0 ∨ k % 4 = 3 ∨ k % 10 = 1 ∨ k % 10 = 0 ∨ k % 12 = 7 ∨ k % 12 = 6 ∨
  k % 18 = 4 ∨ k % 18 = 3 ∨ k % 11 = 2 ∨ k % 11 = 1)
    · exact absurd ⟨hp, hq⟩ (h2 k (by omega) hb)
    · exact le_trans (hB k (Or.inr hb) hp hq) (le_max_left _ _)

end OMA.R_oeis_a276136_R1_H1_R1
