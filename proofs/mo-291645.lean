import OMAStatements.S_mo_291645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba h1 h2
  have e1 : a * (a + b) = a * a := by rw [mul_add, hab, add_zero]
  have e2 : (a + b) * a = a * a := by rw [add_mul, hba, add_zero]
  have hcom : c * a = a * c := by
    calc c * a = c * a * ((a + b) * c) := by rw [h1, mul_one]
      _ = c * (a * (a + b)) * c := by simp only [mul_assoc]
      _ = c * ((a + b) * a) * c := by rw [e1, e2]
      _ = (c * (a + b)) * a * c := by simp only [mul_assoc]
      _ = a * c := by rw [h2, one_mul]
  calc a * c * a = a * (c * a) := by rw [mul_assoc]
    _ = a * (a * c) := by rw [hcom]
    _ = a * (a + b) * c := by rw [e1, mul_assoc]
    _ = a := by rw [mul_assoc, h1, mul_one]
