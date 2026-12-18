import OMAReductions.R_oeis_a287164_R1

/-!
# Step H2 of reduction oeis-a287164.R1

Uses Thue's lemma `thue` from the reduction file reductions/oeis-a287164.R1.lean (credit: its
author). The square root of the discriminant comes from Mathlib's quadratic reciprocity; the descent on
the multiplier `k` from Thue's bound is written here.
-/

namespace OMA.P_oeis_a287164_R1_H2

open OMA.R_oeis_a287164_R1

theorem sq_mod3 (x : ℕ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 = 1 ∧ x ^ 2 % 3 = 1) ∨
    (x % 3 = 2 ∧ x ^ 2 % 3 = 1) := by
  have h := Nat.pow_mod x 2 3
  have hl : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, x % 3 = r := ⟨_, rfl⟩
  rw [hr] at h hl
  interval_cases r <;> simp only [Nat.reducePow, Nat.reduceMod] at h <;> omega

theorem sq_mod4 (x : ℕ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h := Nat.pow_mod x 2 4
  have hl : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, x % 4 = r := ⟨_, rfl⟩
  rw [hr] at h hl
  interval_cases r <;> simp only [Nat.reducePow, Nat.reduceMod] at h <;> omega

theorem sq_mod5 (x : ℕ) : (x % 5 = 0 ∧ x ^ 2 % 5 = 0) ∨ (x % 5 = 1 ∧ x ^ 2 % 5 = 1) ∨
    (x % 5 = 2 ∧ x ^ 2 % 5 = 4) ∨ (x % 5 = 3 ∧ x ^ 2 % 5 = 4) ∨ (x % 5 = 4 ∧ x ^ 2 % 5 = 1) := by
  have h := Nat.pow_mod x 2 5
  have hl : x % 5 < 5 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, x % 5 = r := ⟨_, rfl⟩
  rw [hr] at h hl
  interval_cases r <;> simp only [Nat.reducePow, Nat.reduceMod] at h <;> omega

/-- `2` is not a square modulo `3`. -/
theorem not_sq_two_zmod3 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by
  unfold IsSquare
  decide

/-- `5` is a square modulo an odd prime `p ≡ ± 1 (mod 5)` (quadratic reciprocity). -/
theorem sq_five {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    IsSquare ((5 : ℕ) : ZMod p) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2).1 ?_
  rw [← ZMod.natCast_mod p 5]
  rcases h5 with h | h <;> rw [h]
  · exact ⟨1, by simp⟩
  · exact ⟨2, by norm_num⟩

/-- Euler: a prime `p ≡ 1, 9, 11, 19 (mod 40)` has the form `x ^ 2 + 10 y ^ 2`. Thue gives
`x ^ 2 + 10 y ^ 2 = k p` with `0 < k < 11`; `k = 2, 3, 7, 8` fail modulo `5`, `k = 5` fails
modulo `5` after `5 ∣ x`, `k = 6` fails since `3 ∣ x, y` would give `3 ∣ p`, and `k = 4, 9, 10`
descend. -/
theorem H2_holds : OMA.R_oeis_a287164_R1.H2 := by
  intro p hp h40
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hm2 : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).2 (by omega)
  have h5 := sq_five hp2 (by omega)
  obtain ⟨c, hc⟩ : IsSquare (-10 : ZMod p) := by
    have e : (-10 : ZMod p) = -2 * ((5 : ℕ) : ZMod p) := by push_cast; ring
    rw [e]
    exact hm2.mul h5
  have hr : p ∣ c.val ^ 2 + 10 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hpos : 0 < x ^ 2 + 10 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk11 : k < 11 := by nlinarith [hp.pos]
  have hp3 : p ≠ 3 := by rintro rfl; omega
  have h3x : ∀ z : ℕ, z % 3 = 0 → 9 ∣ z ^ 2 := by
    intro z hz
    obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hz
    exact ⟨t ^ 2, by ring⟩
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · exfalso
    rcases sq_mod5 x with h | h | h | h | h <;> omega
  · exfalso
    rcases sq_mod5 x with h | h | h | h | h <;> omega
  · have hxy2 : x % 2 = 0 ∧ y % 2 = 0 := by
      rcases sq_mod4 x with h | h <;> rcases sq_mod4 y with h' | h' <;> omega
    obtain ⟨x', rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero hxy2.1
    obtain ⟨y', rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hxy2.2
    refine ⟨x', y', ?_⟩
    have e : (2 * x') ^ 2 + 10 * (2 * y') ^ 2 = 4 * (x' ^ 2 + 10 * y' ^ 2) := by ring
    omega
  · exfalso
    obtain ⟨x', rfl⟩ : 5 ∣ x := Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ x ^ 2 by omega)
    have e : (5 * x') ^ 2 = 5 * (5 * x' ^ 2) := by ring
    rcases sq_mod5 y with h | h | h | h | h <;> omega
  · exfalso
    have hxy3 : x % 3 = 0 ∧ y % 3 = 0 := by
      rcases sq_mod3 x with h | h | h <;> rcases sq_mod3 y with h' | h' | h' <;> omega
    have := h3x x hxy3.1
    have := h3x y hxy3.2
    have h3 : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
    omega
  · exfalso
    rcases sq_mod5 x with h | h | h | h | h <;> omega
  · exfalso
    rcases sq_mod5 x with h | h | h | h | h <;> omega
  · have hxy3 : x % 3 = 0 ∧ y % 3 = 0 := by
      rcases sq_mod3 x with h | h | h <;> rcases sq_mod3 y with h' | h' | h' <;> omega
    obtain ⟨x', rfl⟩ : 3 ∣ x := Nat.dvd_of_mod_eq_zero hxy3.1
    obtain ⟨y', rfl⟩ : 3 ∣ y := Nat.dvd_of_mod_eq_zero hxy3.2
    refine ⟨x', y', ?_⟩
    have e : (3 * x') ^ 2 + 10 * (3 * y') ^ 2 = 9 * (x' ^ 2 + 10 * y' ^ 2) := by ring
    omega
  · have h2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have h5' : 5 ∣ x := Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ : 10 ∣ x := by omega
    refine ⟨y, x', ?_⟩
    have e : (10 * x') ^ 2 = 10 * (10 * x' ^ 2) := by ring
    omega

end OMA.P_oeis_a287164_R1_H2

theorem OMA.solution : OMA.R_oeis_a287164_R1.H2 := OMA.P_oeis_a287164_R1_H2.H2_holds
