import OMAStatements.S_mo_387216
import Mathlib

open scoped Kronecker

namespace P11j0Pauli

theorem mixed (A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℂ) :
    OMA.S_mo_387216.str3 A B C * OMA.S_mo_387216.str3 A' B' C' = OMA.S_mo_387216.str3 (A * A') (B * B') (C * C') := by
  unfold OMA.S_mo_387216.str3
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem smul_left (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    OMA.S_mo_387216.str3 (c • A) B C = c • OMA.S_mo_387216.str3 A B C := by
  unfold OMA.S_mo_387216.str3
  rw [Matrix.smul_kronecker, Matrix.smul_kronecker]

theorem smul_mid (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    OMA.S_mo_387216.str3 A (c • B) C = c • OMA.S_mo_387216.str3 A B C := by
  unfold OMA.S_mo_387216.str3
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker]

end P11j0Pauli

open OMA.S_mo_387216 in
theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  have YX : PY * PX = (-Complex.I) • PZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]
  have XZ : PX * PZ = (-Complex.I) • PY := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]
  have ZZ : PZ * PZ = PI := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PI, PZ, Matrix.mul_apply, Fin.sum_univ_two]
  have XY : PX * PY = Complex.I • PZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]
  have YZ : PY * PZ = Complex.I • PX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]
  have XI : PX * PI = PX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PI, Matrix.mul_apply, Fin.sum_univ_two]
  have YY : PY * PY = PI := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PY, PI, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [P11j0Pauli.mixed, YX, XZ, ZZ, P11j0Pauli.smul_left, P11j0Pauli.smul_mid, smul_smul]
    simp
  · rw [P11j0Pauli.mixed, XY, YZ, ZZ, P11j0Pauli.smul_left, P11j0Pauli.smul_mid, smul_smul]
    simp
  · rw [P11j0Pauli.mixed, XY, XI, YY, P11j0Pauli.smul_left]
