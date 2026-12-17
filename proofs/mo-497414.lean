import OMAStatements.S_mo_497414
import Mathlib

open RealInnerProductSpace

private lemma real_key (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9 ≤ (1 / a + 1 / b + 1 / c) * (a + b + c) := by
  have e : (1 / a + 1 / b + 1 / c) * (a + b + c) =
      ((a * b + b * c + c * a) * (a + b + c)) / (a * b * c) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)),
    mul_nonneg hc.le (sq_nonneg (a - b))]

private lemma real_main (a b c S : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hS : a ^ 2 + b ^ 2 + c ^ 2 = S) (hS9 : S ≤ 9) :
    Real.sqrt 3 ≤ 1 / a + 1 / b + 1 / c ∧ (1 / a + 1 / b + 1 / c = Real.sqrt 3 → S = 9) := by
  set T := 1 / a + 1 / b + 1 / c with hT
  have hTpos : 0 < T := by positivity
  have hk := real_key a b c ha hb hc
  rw [← hT] at hk
  have hsum : (a + b + c) ^ 2 ≤ 3 * S := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < a + b + c := by positivity
  have h81 : 81 ≤ T ^ 2 * (a + b + c) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) hk 2
    nlinarith [this]
  constructor
  · by_contra hlt
    push Not at hlt
    have hT2 : T ^ 2 < 3 := by
      have := pow_lt_pow_left₀ hlt hTpos.le (by norm_num : (2 : ℕ) ≠ 0)
      linarith
    have hp2 : 0 < (a + b + c) ^ 2 := by positivity
    have := mul_lt_mul_of_pos_right hT2 hp2
    nlinarith
  · intro heq
    have hT2 : T ^ 2 = 3 := by rw [heq, hsq]
    rw [hT2] at h81
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_497414.main := by
  intro n p₁ p₂ p₃ h1 h2 h3 h12 h13 h23
  have ha : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hb : 0 < ‖p₁ - p₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h13)
  have hc : 0 < ‖p₂ - p₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h23)
  have ea : ‖p₁ - p₂‖ ^ 2 = 2 - 2 * ⟪p₁, p₂⟫ := by
    rw [norm_sub_sq_real, h1, h2]; ring
  have eb : ‖p₁ - p₃‖ ^ 2 = 2 - 2 * ⟪p₁, p₃⟫ := by
    rw [norm_sub_sq_real, h1, h3]; ring
  have ec : ‖p₂ - p₃‖ ^ 2 = 2 - 2 * ⟪p₂, p₃⟫ := by
    rw [norm_sub_sq_real, h2, h3]; ring
  have es : ‖p₁ + p₂ + p₃‖ ^ 2 = 3 + 2 * (⟪p₁, p₂⟫ + ⟪p₁, p₃⟫ + ⟪p₂, p₃⟫) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, h1, h2, h3]; ring
  have hS : ‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2 = 9 - ‖p₁ + p₂ + p₃‖ ^ 2 := by
    rw [ea, eb, ec, es]; ring
  have hS9 : 9 - ‖p₁ + p₂ + p₃‖ ^ 2 ≤ 9 := by
    have := sq_nonneg ‖p₁ + p₂ + p₃‖; linarith
  obtain ⟨hle, heq⟩ := real_main _ _ _ _ ha hb hc hS hS9
  refine ⟨hle, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := heq h
    have h0 : ‖p₁ + p₂ + p₃‖ ^ 2 = 0 := by linarith
    have : ‖p₁ + p₂ + p₃‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    exact norm_eq_zero.mp this
  · -- each pairwise distance is √3
    have hx : ‖p₁ + p₂‖ = 1 := by
      rw [show p₁ + p₂ = -p₃ by rw [← sub_eq_zero, sub_neg_eq_add, h], norm_neg, h3]
    have hy : ‖p₁ + p₃‖ = 1 := by
      rw [show p₁ + p₃ = -p₂ by rw [← sub_eq_zero, sub_neg_eq_add, ← h]; abel, norm_neg, h2]
    have hz : ‖p₂ + p₃‖ = 1 := by
      rw [show p₂ + p₃ = -p₁ by rw [← sub_eq_zero, sub_neg_eq_add, ← h]; abel, norm_neg, h1]
    have ix : ⟪p₁, p₂⟫ = -1 / 2 := by
      have := norm_add_sq_real p₁ p₂; rw [hx, h1, h2] at this; linarith
    have iy : ⟪p₁, p₃⟫ = -1 / 2 := by
      have := norm_add_sq_real p₁ p₃; rw [hy, h1, h3] at this; linarith
    have iz : ⟪p₂, p₃⟫ = -1 / 2 := by
      have := norm_add_sq_real p₂ p₃; rw [hz, h2, h3] at this; linarith
    have s3 : ∀ t : ℝ, 0 < t → t ^ 2 = 3 → t = Real.sqrt 3 := by
      intro t ht h2t
      rw [← h2t, Real.sqrt_sq ht.le]
    have da := s3 _ ha (by rw [ea, ix]; norm_num)
    have db := s3 _ hb (by rw [eb, iy]; norm_num)
    have dc := s3 _ hc (by rw [ec, iz]; norm_num)
    rw [da, db, dc]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 3 := by positivity
    field_simp
    linarith
