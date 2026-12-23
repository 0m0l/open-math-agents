import OMAStatements.S_mo_296529
import Mathlib

open PowerSeries OMA.S_mo_296529

namespace OMA_mo_296529_Proof

/-- Squaring a power series over `𝔽₂` spreads its coefficients to the even places. -/
private theorem coeff_sq (f : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff m (f ^ 2) = if 2 ∣ m then coeff (m / 2) f else 0 := by
  rw [pow_two, coeff_mul_eq_coeff_trunc_mul_trunc f f (Nat.lt_succ_self m),
    ← Polynomial.coe_mul, Polynomial.coeff_coe, ← pow_two]
  have hfrob : (trunc (m + 1) f) ^ 2 = Polynomial.expand (ZMod 2) 2 (trunc (m + 1) f) := by
    rw [← Polynomial.map_frobenius_expand 2 (trunc (m + 1) f), ZMod.frobenius_zmod,
      Polynomial.map_id]
  rw [hfrob, Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · rw [coeff_trunc, if_pos (show m / 2 < m + 1 by omega)]
  · rfl

private theorem coeff_pow_four (f : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff m (f ^ 4) = if 4 ∣ m then coeff (m / 4) f else 0 := by
  rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, coeff_sq]
  by_cases h4 : 4 ∣ m
  · rw [if_pos h4, if_pos (dvd_trans (by norm_num : (2 : ℕ) ∣ 4) h4), coeff_sq,
      if_pos (show 2 ∣ m / 2 by omega), show m / 2 / 2 = m / 4 by omega]
  · rw [if_neg h4]
    split_ifs with h2
    · rw [coeff_sq, if_neg (show ¬ 2 ∣ m / 2 by omega)]
    · rfl

/-- Base-`4` digits: `b ∈ B` iff its last digit is `0` or `1` and `b / 4 ∈ B`. -/
private theorem mem_B_iff (b : ℕ) : b ∈ B ↔ b % 4 ≤ 1 ∧ b / 4 ∈ B := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [B]
  · simp only [B, Set.mem_setOf_eq]
    rw [Nat.digits_def' (by norm_num) hb]
    simp

private theorem zero_mem_B : 0 ∈ B := by simp [B]

private theorem mem_S_even (k : ℕ) : 2 * k ∈ S ↔ k ∈ S := by
  simp only [S, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨a, b, hb, h⟩)
    · left; omega
    · rcases a with _ | a
      · exfalso; simp only [pow_zero, one_mul] at h; omega
      · right; refine ⟨a, b, hb, ?_⟩; rw [pow_succ] at h; linarith
  · rintro (h | ⟨a, b, hb, h⟩)
    · left; omega
    · right; refine ⟨a + 1, b, hb, ?_⟩; rw [pow_succ, h]; ring

private theorem mem_S_odd (k : ℕ) : 2 * k + 1 ∈ S ↔ k % 2 = 0 ∧ k / 2 ∈ B := by
  simp only [S, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨a, b, hb, h⟩)
    · omega
    · rcases a with _ | a
      · simp only [pow_zero, one_mul] at h
        refine ⟨by omega, ?_⟩
        rw [show k / 2 = b by omega]; exact hb
      · exfalso
        have h2 : 2 ∣ 2 ^ a * 2 * (1 + 4 * b) := ⟨2 ^ a * (1 + 4 * b), by ring⟩
        rw [pow_succ] at h
        rw [← h] at h2
        omega
  · rintro ⟨h0, hB⟩
    right; exact ⟨0, k / 2, hB, by simp only [pow_zero, one_mul]; omega⟩

open Classical in
/-- The series `H = ∑_{b ∈ B} x^(4 b)`. -/
private noncomputable def H : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if 4 ∣ k ∧ k / 4 ∈ B then 1 else 0

open Classical in
private theorem coeff_H (k : ℕ) : coeff k H = if 4 ∣ k ∧ k / 4 ∈ B then 1 else 0 := by
  rw [H, coeff_mk]

open Classical in
private theorem coeff_J (n : ℕ) : coeff n J = if n ∈ S then 1 else 0 := by
  rw [J, coeff_mk]

/-- Over `𝔽₂`, `J + J²` keeps exactly the odd elements of `S`: `J + J² = x H`. -/
private theorem J_add_sq : J + J ^ 2 = X * H := by
  ext m
  rw [map_add, coeff_sq, coeff_J]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [if_pos (dvd_mul_right 2 k), show 2 * k / 2 = k by omega, coeff_J]
    rcases k with _ | k
    · have h0S : (0 : ℕ) ∈ S := Or.inl rfl
      simp only [Nat.mul_zero]
      rw [if_pos h0S, coeff_zero_X_mul]
      decide
    · have hc : ¬ (4 ∣ 2 * k + 1 ∧ (2 * k + 1) / 4 ∈ B) := fun h => by have := h.1; omega
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, coeff_succ_X_mul, coeff_H, if_neg hc,
        show (2 * k + 1) + 1 = 2 * (k + 1) by ring]
      by_cases h : k + 1 ∈ S
      · rw [if_pos ((mem_S_even _).2 h), if_pos h]; decide
      · rw [if_neg (fun h' => h ((mem_S_even _).1 h')), if_neg h, add_zero]
  · rw [if_neg (show ¬ 2 ∣ 2 * k + 1 by omega), add_zero, coeff_succ_X_mul, coeff_H]
    by_cases h : 2 * k + 1 ∈ S
    · obtain ⟨h0, hB⟩ := (mem_S_odd k).1 h
      have hc : 4 ∣ 2 * k ∧ 2 * k / 4 ∈ B :=
        ⟨by omega, by rw [show 2 * k / 4 = k / 2 by omega]; exact hB⟩
      rw [if_pos h, if_pos hc]
    · have hc : ¬ (4 ∣ 2 * k ∧ 2 * k / 4 ∈ B) := by
        rintro ⟨h4, hB⟩
        exact h ((mem_S_odd k).2 ⟨by omega, by rw [show k / 2 = 2 * k / 4 by omega]; exact hB⟩)
      rw [if_neg h, if_neg hc]

/-- `H = (1 + x⁴) H⁴`: the digit recursion of `B`. -/
private theorem H_rec : H = (1 + X ^ 4) * H ^ 4 := by
  ext m
  rw [add_mul, one_mul, map_add, coeff_pow_four, coeff_X_pow_mul']
  by_cases h4 : 4 ∣ m
  · obtain ⟨k, rfl⟩ := h4
    rw [if_pos (dvd_mul_right 4 k), show 4 * k / 4 = k by omega]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [if_pos (by omega : 4 ≤ 4 * k), coeff_pow_four, show 4 * k - 4 = 4 * (k - 1) by omega,
        if_pos (dvd_mul_right 4 _), show 4 * (k - 1) / 4 = k - 1 by omega, coeff_H, coeff_H,
        coeff_H, show 4 * k / 4 = k by omega]
      have hd : 4 ∣ 4 * k := dvd_mul_right 4 k
      have L1 : k ∈ B ↔ (4 ∣ k ∧ k / 4 ∈ B) ∨ (4 ∣ k - 1 ∧ (k - 1) / 4 ∈ B) := by
        rw [mem_B_iff k]
        constructor
        · rintro ⟨hm, hb⟩
          rcases (show k % 4 = 0 ∨ k % 4 = 1 by omega) with h | h
          · exact Or.inl ⟨by omega, hb⟩
          · exact Or.inr ⟨by omega, by rw [show (k - 1) / 4 = k / 4 by omega]; exact hb⟩
        · rintro (⟨h, hb⟩ | ⟨h, hb⟩)
          · exact ⟨by omega, hb⟩
          · exact ⟨by omega, by rw [show (k - 1) / 4 = k / 4 by omega] at hb; exact hb⟩
      have L2 : ¬ ((4 ∣ k ∧ k / 4 ∈ B) ∧ (4 ∣ k - 1 ∧ (k - 1) / 4 ∈ B)) := by
        rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        omega
      split_ifs <;> first | decide | (exfalso; tauto)
  · have hc : ¬ (4 ∣ m ∧ m / 4 ∈ B) := fun h => h4 h.1
    rw [coeff_H m, if_neg hc, if_neg h4, zero_add]
    split_ifs with hm
    · rw [coeff_pow_four, if_neg (show ¬ 4 ∣ m - 4 by omega)]
    · rfl

end OMA_mo_296529_Proof

open OMA_mo_296529_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by
  have hH0 : H ≠ 0 := by
    intro h
    have h1 := congrArg (coeff 0) h
    rw [coeff_H, if_pos (show 4 ∣ 0 ∧ 0 / 4 ∈ B from ⟨dvd_zero 4, by simpa using zero_mem_B⟩),
      map_zero] at h1
    exact one_ne_zero h1
  have key : H ^ 3 * (1 + X ^ 4) = 1 := by
    have h1 : H * 1 = H * (H ^ 3 * (1 + X ^ 4)) := by
      rw [mul_one]
      conv_lhs => rw [H_rec]
      ring
    exact (mul_left_cancel₀ hH0 h1).symm
  rw [J_add_sq, mul_pow, mul_assoc, key, mul_one]
