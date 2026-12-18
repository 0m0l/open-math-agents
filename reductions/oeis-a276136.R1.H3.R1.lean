-- Credit: @MBimrose
import OMAReductions.R_oeis_a276136_R1
import Mathlib

/-!
# A276136 step `oeis-a276136.R1.H3`: residual finiteness after removing the composite classes

The reduction `reductions/oeis-a276136.R1.lean` proves the OEIS A276136 conjecture from `H3`, the
assertion that `4 * (3 * 2 ^ k) + 1` and `2 * (3 * 2 ^ k) + 1` are both prime only finitely often.
This file splits that statement into a part proved here and a strictly smaller open part.

For each prime listed below, the residue classes of `k` modulo the order of `2` for which it divides
one member of the pair are computed and proved.  Whenever `k >= 30` lies in one of those classes, the
divided member is strictly larger than the prime, hence composite, so the pair is not a pair of
primes; the ten exclusions are discharged below as the lemma `excl` (type `H2`).  `H1` is the
residual finiteness statement, quantified only over `k < 30` or over the classes not excluded.  The
bound `k < 30` is needed because a member can *equal* its divisor there, e.g. `3 * 2 ^ 1 + 1 = 7`.
-/

namespace OMA.R_oeis_a276136_R1_H3_R1

def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ, (k < 30 ∨ ¬ (k % 4 = 2 ∨ k % 4 = 1 ∨ k % 3 = 0 ∨ k % 3 = 2 ∨ k % 10 = 6 ∨ k % 10 = 5 ∨
  k % 18 = 13 ∨ k % 18 = 12 ∨ k % 28 = 8 ∨ k % 28 = 7)) →
  (4 * (3 * 2 ^ k) + 1).Prime → (2 * (3 * 2 ^ k) + 1).Prime → 3 * 2 ^ k ≤ B

def H2 : Prop := ∀ k : ℕ, 30 ≤ k → (k % 4 = 2 ∨ k % 4 = 1 ∨ k % 3 = 0 ∨ k % 3 = 2 ∨ k % 10 = 6 ∨ k % 10 = 5 ∨
  k % 18 = 13 ∨ k % 18 = 12 ∨ k % 28 = 8 ∨ k % 28 = 7) → ¬ ((4 * (3 * 2 ^ k) + 1).Prime ∧ (2 * (3 * 2 ^ k) + 1).Prime)





theorem e3_A_eq (k : ℕ) : 2 * (3 * 2 ^ k) + 1 = (3 * 2 ^ (k + 1) + 1) := by
  rw [pow_succ]
  ring

theorem e3_B_eq (k : ℕ) : 4 * (3 * 2 ^ k) + 1 = (3 * 2 ^ (k + 2) + 1) := by
  rw [pow_add]
  ring

/-! ## Periodicity -/

/-- If `2^d ≡ 1 [MOD p]` then `p ∣ 3*2^j+1` depends only on `j % d`. -/
theorem e3_dvd_period' {p d j m : ℕ} (hd : 2 ^ d ≡ 1 [MOD p]) :
    p ∣ 3 * 2 ^ (j + d * m) + 1 ↔ p ∣ 3 * 2 ^ j + 1 := by
  have h1 : 2 ^ (d * m) ≡ 1 [MOD p] := by
    simpa [pow_mul] using hd.pow m
  have h2 : 2 ^ (j + d * m) ≡ 2 ^ j [MOD p] := by
    rw [pow_add]
    simpa using h1.mul_left (2 ^ j)
  have h3 : 3 * 2 ^ (j + d * m) + 1 ≡ 3 * 2 ^ j + 1 [MOD p] := by
    simpa using (h2.mul_left 3).add_right 1
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => h3.symm.trans h, fun h => h3.trans h⟩

/-- **Fermat periodicity**: for an odd prime `p` the obstruction `p ∣ 3*2^j+1` has period `p-1`. -/
theorem e3_dvd_period {p j m : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    p ∣ 3 * 2 ^ (j + (p - 1) * m) + 1 ↔ p ∣ 3 * 2 ^ j + 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
  exact e3_dvd_period' (p := p) (d := p - 1) (Nat.ModEq.pow_card_sub_one_eq_one hp hcop)

/-! ## The five killing primes -/

theorem e3_dvd_five_iff (j : ℕ) : 5 ∣ 3 * 2 ^ j + 1 ↔ j % 4 = 3 := by
  have hm : j = j % 4 + 4 * (j / 4) := by
    have := Nat.div_add_mod j 4
    omega
  conv_lhs => rw [hm]
  rw [e3_dvd_period' (p := 5) (d := 4) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 4 = r ∧ r < 4 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

theorem e3_dvd_seven_iff (j : ℕ) : 7 ∣ 3 * 2 ^ j + 1 ↔ j % 3 = 1 := by
  have hm : j = j % 3 + 3 * (j / 3) := by
    have := Nat.div_add_mod j 3
    omega
  conv_lhs => rw [hm]
  rw [e3_dvd_period' (p := 7) (d := 3) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 3 = r ∧ r < 3 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

theorem e3_dvd_11_iff (j : ℕ) : 11 ∣ 3 * 2 ^ j + 1 ↔ j % 10 = 7 := by
  have hm : j = j % 10 + 10 * (j / 10) := by
    have := Nat.div_add_mod j 10
    omega
  conv_lhs => rw [hm]
  rw [e3_dvd_period' (p := 11) (d := 10) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 10 = r ∧ r < 10 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

theorem e3_dvd_19_iff (j : ℕ) : 19 ∣ 3 * 2 ^ j + 1 ↔ j % 18 = 14 := by
  have hm : j = j % 18 + 18 * (j / 18) := by
    have := Nat.div_add_mod j 18
    omega
  conv_lhs => rw [hm]
  rw [e3_dvd_period' (p := 19) (d := 18) (by decide)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 18 = r ∧ r < 18 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

theorem e3_dvd_29_iff (j : ℕ) : 29 ∣ 3 * 2 ^ j + 1 ↔ j % 28 = 9 := by
  have hm : j = j % 28 + 28 * (j / 28) := by
    have := Nat.div_add_mod j 28
    omega
  conv_lhs => rw [hm]
  rw [e3_dvd_period (p := 29) (by norm_num) (by norm_num)]
  obtain ⟨r, hr, hlt⟩ : ∃ r, j % 28 = r ∧ r < 28 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr]
  interval_cases r <;> decide

/-! ## The ten excluded classes: the member has the prime as a proper divisor

Each proof: pass from `k % d = r` to `j = k + off` for the right member `A`/`B`,
apply the corresponding `dvd_*_iff`, and conclude with `Nat.not_prime_of_dvd_of_lt`.
The hypothesis `30 ≤ k` only enters through `p < member`, which is immediate since
`member ≥ 3 * 2 ^ 31 + 1 > 29`. -/

/-! ### `5` (period 4) -/

theorem e3_not_prime_A_of_5 {k : ℕ} (hk : 30 ≤ k) (h : k % 4 = 2) : ¬ ((3 * 2 ^ (k + 1) + 1)).Prime := by
  have hmod : (k + 1) % 4 = 3 := by omega
  have hd : 5 ∣ (3 * 2 ^ (k + 1) + 1) := by
    simpa using (e3_dvd_five_iff (k + 1)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 5 < (3 * 2 ^ (k + 1) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

theorem e3_not_prime_B_of_5 {k : ℕ} (hk : 30 ≤ k) (h : k % 4 = 1) : ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hmod : (k + 2) % 4 = 3 := by omega
  have hd : 5 ∣ (3 * 2 ^ (k + 2) + 1) := by
    simpa using (e3_dvd_five_iff (k + 2)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 5 < (3 * 2 ^ (k + 2) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

/-! ### `7` (period 3) -/

theorem e3_not_prime_A_of_7 {k : ℕ} (hk : 30 ≤ k) (h : k % 3 = 0) : ¬ ((3 * 2 ^ (k + 1) + 1)).Prime := by
  have hmod : (k + 1) % 3 = 1 := by omega
  have hd : 7 ∣ (3 * 2 ^ (k + 1) + 1) := by
    simpa using (e3_dvd_seven_iff (k + 1)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 7 < (3 * 2 ^ (k + 1) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

theorem e3_not_prime_B_of_7 {k : ℕ} (hk : 30 ≤ k) (h : k % 3 = 2) : ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hmod : (k + 2) % 3 = 1 := by omega
  have hd : 7 ∣ (3 * 2 ^ (k + 2) + 1) := by
    simpa using (e3_dvd_seven_iff (k + 2)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 7 < (3 * 2 ^ (k + 2) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

/-! ### `11` (period 10) -/

theorem e3_not_prime_A_of_11 {k : ℕ} (hk : 30 ≤ k) (h : k % 10 = 6) : ¬ ((3 * 2 ^ (k + 1) + 1)).Prime := by
  have hmod : (k + 1) % 10 = 7 := by omega
  have hd : 11 ∣ (3 * 2 ^ (k + 1) + 1) := by
    simpa using (e3_dvd_11_iff (k + 1)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 11 < (3 * 2 ^ (k + 1) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

theorem e3_not_prime_B_of_11 {k : ℕ} (hk : 30 ≤ k) (h : k % 10 = 5) : ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hmod : (k + 2) % 10 = 7 := by omega
  have hd : 11 ∣ (3 * 2 ^ (k + 2) + 1) := by
    simpa using (e3_dvd_11_iff (k + 2)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 11 < (3 * 2 ^ (k + 2) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

/-! ### `19` (period 18) -/

theorem e3_not_prime_A_of_19 {k : ℕ} (hk : 30 ≤ k) (h : k % 18 = 13) : ¬ ((3 * 2 ^ (k + 1) + 1)).Prime := by
  have hmod : (k + 1) % 18 = 14 := by omega
  have hd : 19 ∣ (3 * 2 ^ (k + 1) + 1) := by
    simpa using (e3_dvd_19_iff (k + 1)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 19 < (3 * 2 ^ (k + 1) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

theorem e3_not_prime_B_of_19 {k : ℕ} (hk : 30 ≤ k) (h : k % 18 = 12) : ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hmod : (k + 2) % 18 = 14 := by omega
  have hd : 19 ∣ (3 * 2 ^ (k + 2) + 1) := by
    simpa using (e3_dvd_19_iff (k + 2)).mpr hmod
  have hp : 2 ^ 7 ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 19 < (3 * 2 ^ (k + 2) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

/-! ### `29` (period 28) -/

theorem e3_not_prime_A_of_29 {k : ℕ} (hk : 30 ≤ k) (h : k % 28 = 8) : ¬ ((3 * 2 ^ (k + 1) + 1)).Prime := by
  have hmod : (k + 1) % 28 = 9 := by omega
  have hd : 29 ∣ (3 * 2 ^ (k + 1) + 1) := by
    simpa using (e3_dvd_29_iff (k + 1)).mpr hmod
  have hp : 2 ^ 9 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 29 < (3 * 2 ^ (k + 1) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

theorem e3_not_prime_B_of_29 {k : ℕ} (hk : 30 ≤ k) (h : k % 28 = 7) : ¬ ((3 * 2 ^ (k + 2) + 1)).Prime := by
  have hmod : (k + 2) % 28 = 9 := by omega
  have hd : 29 ∣ (3 * 2 ^ (k + 2) + 1) := by
    simpa using (e3_dvd_29_iff (k + 2)).mpr hmod
  have hp : 2 ^ 9 ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgt : 29 < (3 * 2 ^ (k + 2) + 1) := by
    omega
  exact Nat.not_prime_of_dvd_of_lt hd (by norm_num) hgt

/-- The two members in the form used by the class lemmas. -/
lemma two_mul_member (k : ℕ) : 2 * (3 * 2 ^ k) + 1 = 3 * 2 ^ (k + 1) + 1 := by
  rw [pow_add]; ring

lemma four_mul_member (k : ℕ) : 4 * (3 * 2 ^ k) + 1 = 3 * 2 ^ (k + 2) + 1 := by
  rw [pow_add]; ring

/-- The exclusion half: no `k >= 30` in a bad class gives two primes. -/
theorem excl : H2 := by
  intro k hk hbad
  rcases hbad with h | h | h | h | h | h | h | h | h | h
  · exact fun ⟨_, h2⟩ => by have h' := h2; rw [two_mul_member k] at h'; exact e3_not_prime_A_of_5 hk h h'
  · exact fun ⟨h1, _⟩ => by have h' := h1; rw [four_mul_member k] at h'; exact e3_not_prime_B_of_5 hk h h'
  · exact fun ⟨_, h2⟩ => by have h' := h2; rw [two_mul_member k] at h'; exact e3_not_prime_A_of_7 hk h h'
  · exact fun ⟨h1, _⟩ => by have h' := h1; rw [four_mul_member k] at h'; exact e3_not_prime_B_of_7 hk h h'
  · exact fun ⟨_, h2⟩ => by have h' := h2; rw [two_mul_member k] at h'; exact e3_not_prime_A_of_11 hk h h'
  · exact fun ⟨h1, _⟩ => by have h' := h1; rw [four_mul_member k] at h'; exact e3_not_prime_B_of_11 hk h h'
  · exact fun ⟨_, h2⟩ => by have h' := h2; rw [two_mul_member k] at h'; exact e3_not_prime_A_of_19 hk h h'
  · exact fun ⟨h1, _⟩ => by have h' := h1; rw [four_mul_member k] at h'; exact e3_not_prime_B_of_19 hk h h'
  · exact fun ⟨_, h2⟩ => by have h' := h2; rw [two_mul_member k] at h'; exact e3_not_prime_A_of_29 hk h h'
  · exact fun ⟨h1, _⟩ => by have h' := h1; rw [four_mul_member k] at h'; exact e3_not_prime_B_of_29 hk h h'

/-- The step `oeis-a276136.R1.H3` follows from the residual finiteness and the exclusion. -/
theorem main : H1 → H2 → OMA.R_oeis_a276136_R1.H3 := by
  rintro ⟨B, hB⟩ h2
  refine ⟨max B 48, fun k hp hq => ?_⟩
  by_cases hk : k < 30
  · exact le_trans (hB k (Or.inl hk) hp hq) (le_max_left _ _)
  · by_cases hb : k % 4 = 2 ∨ k % 4 = 1 ∨ k % 3 = 0 ∨ k % 3 = 2 ∨ k % 10 = 6 ∨ k % 10 = 5 ∨ k % 18 = 13 ∨ k % 18 = 12 ∨ k % 28 = 8 ∨ k % 28 = 7
    · exact absurd ⟨hp, hq⟩ (h2 k (by omega) hb)
    · exact le_trans (hB k (Or.inr hb) hp hq) (le_max_left _ _)

end OMA.R_oeis_a276136_R1_H3_R1
