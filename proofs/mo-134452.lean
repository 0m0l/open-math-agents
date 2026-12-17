import OMAStatements.S_mo_134452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  have := congrArg Matrix.det h
  rw [Matrix.det_diagonal] at this
  rw [← this]
  simp [Units.val_mul, Matrix.det_mul]
  have hA : (A : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
    exact this.ne_zero
  have hB : (B : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit
    exact this.ne_zero
  field_simp
