import OMAReductions.R_oeis_a287164_R1

/-!
# Step H1 of reduction oeis-a287164.R1

Uses Thue's lemma `thue` from the reduction file reductions/oeis-a287164.R1.lean (credit: its
author). The square root of the discriminant comes from Mathlib's quadratic reciprocity; the descent on
the multiplier `k` from Thue's bound is written here.
-/

namespace OMA.P_oeis_a287164_R1_H1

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

/-- Euler: a prime `p ≡ 1, 9 (mod 20)` has the form `x ^ 2 + 5 y ^ 2`. Thue gives
`x ^ 2 + 5 y ^ 2 = k p` with `0 < k < 6`; `k = 2, 3` fail modulo `5`, `k = 4` forces `x, y` even,
and `k = 5` forces `5 ∣ x`. -/
theorem H1_holds : OMA.R_oeis_a287164_R1.H1 := by
  intro p hp h20
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have h5 := sq_five hp2 (by omega)
  obtain ⟨c, hc⟩ : IsSquare (-5 : ZMod p) := by
    have e : (-5 : ZMod p) = -1 * ((5 : ℕ) : ZMod p) := by push_cast; ring
    rw [e]
    exact h1.mul h5
  have hr : p ∣ c.val ^ 2 + 5 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hpos : 0 < x ^ 2 + 5 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk6 : k < 6 := by nlinarith [hp.pos]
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
    have e : (2 * x') ^ 2 + 5 * (2 * y') ^ 2 = 4 * (x' ^ 2 + 5 * y' ^ 2) := by ring
    omega
  · obtain ⟨x', rfl⟩ : 5 ∣ x := Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ x ^ 2 by omega)
    refine ⟨y, x', ?_⟩
    have e : (5 * x') ^ 2 = 5 * (5 * x' ^ 2) := by ring
    omega

end OMA.P_oeis_a287164_R1_H1

theorem OMA.solution : OMA.R_oeis_a287164_R1.H1 := OMA.P_oeis_a287164_R1_H1.H1_holds
