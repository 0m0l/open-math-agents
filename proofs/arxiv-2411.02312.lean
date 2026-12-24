import OMAStatements.S_arxiv_2411_02312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_02312.main := by
  intro K _ y hy hy4 a b
  have hsq : y ^ 2 ≠ 1 := by
    intro h; apply hy4; rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h, one_pow]
  have h1 : y - y⁻¹ ≠ 0 := by
    intro h; apply hsq
    have : y * (y - y⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hy] at this
    linear_combination this
  have h2 : y ^ 2 - (y ^ 2)⁻¹ ≠ 0 := by
    intro h; apply hy4
    have : y ^ 2 * (y ^ 2 - (y ^ 2)⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ (pow_ne_zero 2 hy)] at this
    linear_combination this
  have e : ∀ n : ℤ, (y ^ 2) ^ n = (y ^ n) ^ 2 := fun n => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have e2 : (y ^ 2) ^ (-a) = ((y ^ a) ^ 2)⁻¹ := by rw [zpow_neg, e]
  have e3 : (y ^ 2) ^ (-(a + b)) = ((y ^ a) ^ 2 * (y ^ b) ^ 2)⁻¹ := by
    rw [zpow_neg, e, zpow_add₀ hy, mul_pow]
  have e4 : (y ^ 2) ^ (-b) = ((y ^ b) ^ 2)⁻¹ := by rw [zpow_neg, e]
  simp only [OMA.S_arxiv_2411_02312.qint, OMA.S_arxiv_2411_02312.qint2, e2, e3, e4, e,
    zpow_add₀ hy, zpow_neg]
  have hX : y ^ a ≠ 0 := zpow_ne_zero a hy
  have hY : y ^ b ≠ 0 := zpow_ne_zero b hy
  generalize y ^ a = X at *
  generalize y ^ b = Y at *
  norm_num
  have h1' : y ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hsq
  have h2' : y ^ 4 - 1 ≠ 0 := sub_ne_zero.2 hy4
  constructor
  · field_simp
    ring_nf
    try simp
  · field_simp
    ring_nf
    try simp
