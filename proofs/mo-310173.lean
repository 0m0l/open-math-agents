import OMAStatements.S_mo_310173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hC
  have h := Matrix.add_mul_mul_inv_eq_sub A U 1 (V * B) hA isUnit_one (by simpa [Matrix.mul_assoc] using hC)
  simp only [inv_one, Matrix.mul_one] at h
  simpa [Matrix.mul_assoc] using h
