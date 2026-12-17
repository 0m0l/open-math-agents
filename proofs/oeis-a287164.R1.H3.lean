import OMAReductions.R_oeis_a287164_R1

/-!
# Step H3 of reduction oeis-a287164.R1

Uses Thue's lemma `thue` from the reduction file reductions/oeis-a287164.R1.lean (credit: its
author). The square root of the discriminant comes from Mathlib's quadratic reciprocity; the descent on
the multiplier `k` from Thue's bound is written here.
-/

namespace OMA.P_oeis_a287164_R1_H3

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

/-- `-6` is a square modulo a prime `p ≡ 5, 11 (mod 24)`: for `p ≡ 11` both `-2` and `3` are
squares, for `p ≡ 5` both are non-squares. -/
theorem sq_neg_six {p : ℕ} [Fact p.Prime] (h : p % 24 = 5 ∨ p % 24 = 11) :
    IsSquare (-6 : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e6 : (-6 : ZMod p) = -2 * ((3 : ℕ) : ZMod p) := by push_cast; ring
  rcases h with h | h
  · -- `p ≡ 5 (mod 24)`
    have a : legendreSym p (-2) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      have : ¬ IsSquare (-2 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_two_iff hp2]; omega
      simpa using this
    have b : legendreSym p 3 = -1 := by
      have h3 : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
        rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num),
          ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
        exact not_sq_two_zmod3
      have := (legendreSym.eq_neg_one_iff' p).2 h3
      simpa using this
    have h0 : ((-6 : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have h6 : ((6 : ℕ) : ZMod p) = 0 := by
        have e : ((6 : ℕ) : ZMod p) = -((-6 : ℤ) : ZMod p) := by push_cast; ring
        rw [e, hz, neg_zero]
      rw [ZMod.natCast_eq_zero_iff] at h6
      have hle := Nat.le_of_dvd (by norm_num) h6
      have hp5 : p = 5 := by omega
      rw [hp5] at h6
      norm_num at h6
    have key : legendreSym p (-6) = 1 := by
      have hm : legendreSym p (-6) = legendreSym p (-2) * legendreSym p 3 := by
        rw [← legendreSym.mul]
        norm_num
      rw [hm, a, b]
      norm_num
    have := (legendreSym.eq_one_iff p h0).1 key
    simpa using this
  · -- `p ≡ 11 (mod 24)`
    have a : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).2 (by omega)
    have b : IsSquare ((3 : ℕ) : ZMod p) := by
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num) hp3,
        ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
      exact not_sq_two_zmod3
    rw [e6]
    exact a.mul b

/-- Lagrange: a prime `p ≡ 5, 11 (mod 24)` has the form `2 x ^ 2 + 3 y ^ 2`. Thue gives
`x ^ 2 + 6 y ^ 2 = k p` with `0 < k < 7`; `k = 1, 4` fail modulo `3`, `k = 2, 3` descend, `k = 6`
fails modulo `3` after `6 ∣ x`, and for `k = 5` we have `x ≡ ± 2 y (mod 5)` and compose with
`5 = 2 + 3`: `5 (x ^ 2 + 6 y ^ 2) = 2 (x ± 3 y) ^ 2 + 3 (x ∓ 2 y) ^ 2`. -/
theorem H3_holds : OMA.R_oeis_a287164_R1.H3 := by
  intro p hp h24
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := sq_neg_six h24
  have hr : p ∣ c.val ^ 2 + 6 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hpos : 0 < x ^ 2 + 6 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk7 : k < 7 := by nlinarith [hp.pos]
  have h3p : p % 3 = 2 := by omega
  interval_cases k
  · omega
  · exfalso
    rcases sq_mod3 x with h | h | h <;> omega
  · obtain ⟨x', rfl⟩ : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    refine ⟨x', y, ?_⟩
    have e : (2 * x') ^ 2 = 4 * x' ^ 2 := by ring
    omega
  · obtain ⟨x', rfl⟩ : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by omega)
    refine ⟨y, x', ?_⟩
    have e : (3 * x') ^ 2 = 9 * x' ^ 2 := by ring
    omega
  · exfalso
    rcases sq_mod3 x with h | h | h <;> omega
  · have hz : (x : ℤ) ^ 2 + 6 * (y : ℤ) ^ 2 = 5 * p := by
      exact_mod_cast (show x ^ 2 + 6 * y ^ 2 = 5 * p by omega)
    have hcase : (x % 5 = 0 ∧ y % 5 = 0) ∨ (5 : ℤ) ∣ (x : ℤ) - 2 * y ∨
        (5 : ℤ) ∣ (x : ℤ) + 2 * y := by
      rcases sq_mod5 x with h | h | h | h | h <;> rcases sq_mod5 y with h' | h' | h' | h' | h' <;>
        omega
    rcases hcase with ⟨h1, h2⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    · have h25 : ∀ z : ℕ, z % 5 = 0 → 25 ∣ z ^ 2 := by
        intro z hz
        obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hz
        exact ⟨t ^ 2, by ring⟩
      have := h25 x h1
      have := h25 y h2
      have h5 : 5 ∣ p := by omega
      have hp5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 h5
      subst hp5
      exact ⟨1, 1, by norm_num⟩
    · have hx' : (x : ℤ) = 2 * y + 5 * a := by linarith
      rw [hx'] at hz
      have h5 : (5 : ℤ) * (2 * (a + y) ^ 2 + 3 * a ^ 2) = 5 * p := by linear_combination hz
      have h1 : 2 * (a + y) ^ 2 + 3 * a ^ 2 = (p : ℤ) := mul_left_cancel₀ (by norm_num) h5
      refine ⟨(a + y).natAbs, a.natAbs, ?_⟩
      have : ((2 * (a + y).natAbs ^ 2 + 3 * a.natAbs ^ 2 : ℕ) : ℤ) = p := by
        push_cast
        rw [sq_abs, sq_abs]
        exact h1
      exact_mod_cast this
    · have hx' : (x : ℤ) = -2 * y + 5 * a := by linarith
      rw [hx'] at hz
      have h5 : (5 : ℤ) * (2 * (a - y) ^ 2 + 3 * a ^ 2) = 5 * p := by linear_combination hz
      have h1 : 2 * (a - y) ^ 2 + 3 * a ^ 2 = (p : ℤ) := mul_left_cancel₀ (by norm_num) h5
      refine ⟨(a - y).natAbs, a.natAbs, ?_⟩
      have : ((2 * (a - y).natAbs ^ 2 + 3 * a.natAbs ^ 2 : ℕ) : ℤ) = p := by
        push_cast
        rw [sq_abs, sq_abs]
        exact h1
      exact_mod_cast this
  · have h2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have h3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ : 6 ∣ x := by omega
    exfalso
    have e : (6 * x') ^ 2 = 6 * (6 * x' ^ 2) := by ring
    rcases sq_mod3 y with h | h | h <;> omega

end OMA.P_oeis_a287164_R1_H3

theorem OMA.solution : OMA.R_oeis_a287164_R1.H3 := OMA.P_oeis_a287164_R1_H3.H3_holds
