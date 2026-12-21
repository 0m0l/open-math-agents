import OMAStatements.S_mo_507483
import Mathlib

/-! Set t to the twelfth root and certify the polynomial bounds by products of nonnegative powers. -/
open OMA.S_mo_507483 in
theorem OMA.solution : type_of% @OMA.S_mo_507483.main := by

  intro n hn x hx0 hx1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x ^ ((1 : ℝ) / 12) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ Real.rpow_nonneg hx0 _
  have t1 : t ≤ 1 := ht ▸ Real.rpow_le_one hx0 hx1 (by norm_num)
  have h1 : x ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) = t ^ 12 := by
    rw [ht, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0]; norm_num
  have h2 : x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = t ^ 6 := by
    rw [ht, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0]; norm_num
  have h3 : x ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)) = t ^ 4 := by
    rw [ht, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0]; norm_num
  have h4 : x ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0]; norm_num
  have hA : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u → 0 ≤ 6*u^4 - 15*u + 10 := by
    intro u u0 s0
    have B (i j : ℕ) := mul_nonneg (pow_nonneg u0 i) (pow_nonneg s0 j)
    linarith [B 0 9, B 1 8, B 2 7, B 3 6, B 4 5, B 5 4, B 6 3, B 9 0]
  have hB : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u → 0 ≤ 6*u^5 + 6*u^4 + 6*u^3 - 9*u^2 + u + 1 := by
    intro u u0 s0
    have B (i j : ℕ) := mul_nonneg (pow_nonneg u0 i) (pow_nonneg s0 j)
    linarith [B 0 8, B 1 7, B 2 6, B 3 5, B 4 4, B 5 3, B 6 2, B 7 1, B 8 0]
  have hQ : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u → 0 ≤ 2*u^8 + 2*u^7 + 2*u^6 + 2*u^5 + 2*u^4 + 2*u^3 - 7*u^2 - 7*u + 7 := by
    intro u u0 s0
    have B (i j : ℕ) := mul_nonneg (pow_nonneg u0 i) (pow_nonneg s0 j)
    linarith [B 0 16, B 1 15, B 2 14, B 3 13, B 4 12, B 5 11, B 6 10, B 7 9, B 8 8, B 9 7, B 10 6, B 11 5, B 12 4, B 13 3, B 14 2, B 15 1, B 16 0]
  have hC : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u → 0 ≤ 10*u^12 - 45*u^6 + 70*u^4 - 35*u^3 + 1 := by
    intro u u0 s0
    have B (i j : ℕ) := mul_nonneg (pow_nonneg u0 i) (pow_nonneg s0 j)
    linarith [B 0 25, B 1 24, B 2 23, B 3 22, B 4 21, B 5 20, B 6 19, B 7 18, B 8 17, B 9 16, B 10 15, B 11 14, B 12 13, B 13 12, B 14 11, B 15 10, B 16 9, B 17 8, B 18 7, B 19 6, B 20 5, B 21 4, B 22 3, B 25 0]
  have p0 : ∀ m : ℕ, 0 ≤ t ^ m := fun m => pow_nonneg t0 m
  have p1 : ∀ m : ℕ, 0 ≤ 1 - t ^ m := fun m => sub_nonneg.mpr (pow_le_one₀ t0 t1)
  interval_cases n
  · simp [f]
  · have e : f 1 x = 1 - 2 * t ^ 12 := by
      simp only [f]
      rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, h1]
      simp [k]
      ring
    rw [e, abs_le]
    have q0 : 0 ≤ t ^ 12 := pow_nonneg t0 12
    have q1 : t ^ 12 ≤ 1 := pow_le_one₀ t0 t1
    clear hA hB hQ hC h1 h2 h3 h4 ht p0 p1
    constructor <;> linarith
  · have e : f 2 x = 1 + 6 * t ^ 12 - 6 * t ^ 6 := by
      simp only [f]
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
        Finset.sum_singleton, h1, h2]
      simp [k, Nat.choose]
      ring
    rw [e, abs_le]
    constructor
    · nlinarith [sq_nonneg (t ^ 6 - 1 / 2)]
    · nlinarith [mul_nonneg (p0 6) (p1 6)]
  · have e : f 3 x = 1 - 12 * t ^ 12 + 30 * t ^ 6 - 20 * t ^ 4 := by
      simp only [f]
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3]
      simp [k, Nat.choose]
      ring
    rw [e, abs_le]
    have a := hA (t ^ 2) (p0 2) (p1 2)
    have b := hB (t ^ 2) (p0 2) (p1 2)
    constructor
    · nlinarith [mul_nonneg (p1 2) b]
    · nlinarith [mul_nonneg (p0 4) a]
  · have e : f 4 x = 1 + 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3 := by
      simp only [f]
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        h1, h2, h3, h4]
      simp [k, Nat.choose]
      ring
    rw [e, abs_le]
    have q := hQ t t0 (by linarith)
    have c := hC t t0 (by linarith)
    constructor
    · nlinarith [c]
    · nlinarith [mul_nonneg (mul_nonneg (p0 3) (show (0:ℝ) ≤ 1 - t by linarith)) q]
