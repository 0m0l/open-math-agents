import OMAStatements.S_mo_287617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287617.main := by
  intro R _ d
  dsimp only
  let J0 : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]
  have hJ0_t : J0.transpose = -J0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J0]
  have hJ0_sq : J0 * J0 = -1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [J0]
  have hsymp2 : ∀ A : Matrix (Fin 2) (Fin 2) R, A.transpose * J0 * A = A.det • J0 := by
    intro A
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.det_fin_two, smul_eq_mul, J0, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hbd_t : ∀ g : Fin d → Matrix (Fin 2) (Fin 2) R,
      (Matrix.blockDiagonal g).transpose = Matrix.blockDiagonal (fun i ↦ (g i).transpose) := by
    intro g
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.transpose_apply, Matrix.blockDiagonal_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbd_t]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.neg_apply, Matrix.blockDiagonal_apply]
    by_cases h : a = b
    · subst h; simp only [↓reduceIte]; change J0.transpose i j = (-J0) i j; rw [hJ0_t]
    · simp [h]
  · rw [pow_two, ← Matrix.blockDiagonal_mul]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.blockDiagonal_apply, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte, and_true]
      change (J0 * J0) i j = -(if i = j then (1 : R) else 0)
      rw [hJ0_sq, Matrix.neg_apply, Matrix.one_apply]
    · simp [h]
  · intro g
    refine ⟨?_, Matrix.det_blockDiagonal g⟩
    rw [hbd_t, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1; funext i; exact hsymp2 (g i)
  · intro g c hc
    refine ⟨?_, by rw [Matrix.det_blockDiagonal]; simp [hc]⟩
    rw [hbd_t, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte]
      change ((g a).transpose * J0 * g a) i j = c * J0 i j
      rw [hsymp2 (g a), hc a, Matrix.smul_apply, smul_eq_mul]
    · simp [h]
