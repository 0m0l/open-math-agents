import OMAStatements.S_mo_232233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232233.main := by
  intro G _ a b c d e hab hbc hac hd he
  have hz : (a * b) ^ 3 = a ^ 2 * b * a ^ 2 * b := by
    calc
      (a * b) ^ 3 = a * (b * a * b) * a * b := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * (a * b * a) * a * b := by rw [← hab]
      _ = a ^ 2 * b * a ^ 2 * b := by simp only [pow_two, mul_assoc]
  have hc : c * b * c⁻¹ = b⁻¹ * c * b := by
    calc
      c * b * c⁻¹ = b⁻¹ * (b * c * b) * c⁻¹ := by group
      _ = b⁻¹ * (c * b * c) * c⁻¹ := by rw [hbc]
      _ = b⁻¹ * c * b := by group
  have ha : c * a ^ 2 = a ^ 2 * c := by
    calc
      c * a ^ 2 = (c * a) * a := by rw [pow_two, mul_assoc]
      _ = a * (c * a) := by rw [← hac, mul_assoc, ← hac]
      _ = a ^ 2 * c := by rw [← hac, pow_two, mul_assoc]
  have he' : e = ((a * b) ^ 3)⁻¹ * c * (a * b) ^ 3 := by
    rw [he, hz]
    calc
      _ = b⁻¹ * (a ^ 2)⁻¹ * (c * b * c⁻¹) * a ^ 2 * b := by group
      _ = b⁻¹ * (a ^ 2)⁻¹ * (b⁻¹ * c * b) * a ^ 2 * b := by rw [hc]
      _ = (a ^ 2 * b * a ^ 2 * b)⁻¹ * (a ^ 2 * c * (b * a ^ 2 * b)) := by group
      _ = (a ^ 2 * b * a ^ 2 * b)⁻¹ * c * (a ^ 2 * b * a ^ 2 * b) := by rw [← ha]; group
  constructor
  · rw [hd, he']
    group
  · rw [hd, ← hz]
    group
