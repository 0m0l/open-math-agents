import OMAStatements.S_arxiv_2007_06527
import Mathlib

open OMA.S_arxiv_2007_06527

private lemma key1 (m₁ m₂ : ℕ) (h1 : 1 ≤ m₁) (h2 : m₁ < m₂) :
    0 ≤ bi m₁ m₂ ↔ 4 * ((m₁ : ℝ) + m₂) * ((m₁ : ℝ) + m₂ - 1) ≤
      ((m₁ : ℝ) + m₂ + 8) * ((m₂ : ℝ) - m₁) ^ 2 := by
  have ha : (1 : ℝ) ≤ m₁ := by exact_mod_cast h1
  have hab : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h2
  set a : ℝ := (m₁ : ℝ) with ha_def
  set b : ℝ := (m₂ : ℝ) with hb_def
  have hm : 0 < a + b := by linarith
  have hS : 0 < scal m₁ m₂ := by
    simp only [scal]; nlinarith
  have hF : 0 < fsq m₁ m₂ := by
    simp only [fsq]
    have : a - b ≠ 0 := by linarith
    positivity
  unfold bi
  rw [mul_assoc, mul_nonneg_iff_of_pos_right (mul_pos hS hF)]
  have e : ((a + b) * ((a + b) + 8) * fsq m₁ m₂ - 4 * ((a + b) - 1)) * (a + b) =
      (a + b + 8) * (b - a) ^ 2 - 4 * (a + b) * (a + b - 1) := by
    simp only [fsq]
    field_simp
    ring
  push_cast
  rw [← mul_nonneg_iff_of_pos_right hm, e, sub_nonneg]

private lemma key2 (m₁ m₂ : ℕ) (h1 : 1 ≤ m₁) (h2 : m₁ < m₂) :
    (m₁ : ℝ) ≤ ((m₁ + m₂ : ℕ) : ℝ) / 2 -
        Real.sqrt (((m₁ + m₂ : ℕ) : ℝ) * (((m₁ + m₂ : ℕ) : ℝ) - 1) / (((m₁ + m₂ : ℕ) : ℝ) + 8)) ↔
      4 * ((m₁ : ℝ) + m₂) * ((m₁ : ℝ) + m₂ - 1) ≤ ((m₁ : ℝ) + m₂ + 8) * ((m₂ : ℝ) - m₁) ^ 2 := by
  have ha : (1 : ℝ) ≤ m₁ := by exact_mod_cast h1
  have hab : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h2
  push_cast
  set a : ℝ := (m₁ : ℝ) with ha_def
  set b : ℝ := (m₂ : ℝ) with hb_def
  have h8 : 0 < a + b + 8 := by linarith
  rw [show a ≤ (a + b) / 2 - Real.sqrt ((a + b) * (a + b - 1) / (a + b + 8)) ↔
      Real.sqrt ((a + b) * (a + b - 1) / (a + b + 8)) ≤ (b - a) / 2 by
    constructor <;> intro h <;> linarith]
  rw [Real.sqrt_le_left (by linarith), div_le_iff₀ h8]
  constructor <;> intro h <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06527.main := by
  intro m₁ m₂ h1 h2
  refine ⟨(key1 m₁ m₂ h1 h2).trans (key2 m₁ m₂ h1 h2).symm, fun h3 => ?_⟩
  rw [key1 m₁ m₂ h1 h2]
  have ha : (1 : ℝ) ≤ m₁ := by exact_mod_cast h1
  have hb : 2 * (m₁ : ℝ) + 2 ≤ m₂ := by exact_mod_cast h3
  generalize (m₁ : ℝ) = a at *
  generalize (m₂ : ℝ) = b at *
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ b = 2 * a + 2 + k := ⟨b - 2 * a - 2, by linarith, by ring⟩
  nlinarith [mul_nonneg hk (sub_nonneg.2 ha), mul_nonneg (mul_nonneg hk hk) (sub_nonneg.2 ha),
    mul_nonneg hk (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha)), pow_two_nonneg (a - 2),
    mul_nonneg (sub_nonneg.2 ha) (pow_two_nonneg (a - 2)), pow_two_nonneg k, mul_nonneg hk (pow_two_nonneg k)]
