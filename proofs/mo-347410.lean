import OMAStatements.S_mo_347410
import Mathlib

open OMA.S_mo_347410

theorem OMA.solution : type_of% @OMA.S_mo_347410.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Skew-symmetry, coupling det, Pfaffian, 4x4 determinant, nondegeneracy
    intro α₁ β₁ α₂ β₂
    have hskew : Matrix.transpose (splitTwoForm α₁ β₁ α₂ β₂) = -splitTwoForm α₁ β₁ α₂ β₂ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [splitTwoForm, coupleMat]
    have hdetB : (coupleMat α₁ β₁ α₂ β₂).det = det2 α₁ β₁ * det2 α₂ β₂ := by
      rw [Matrix.det_fin_two]
      simp [coupleMat, det2]
      ring
    have hpf : pfaff4 (splitTwoForm α₁ β₁ α₂ β₂) = -(det2 α₁ β₁ * det2 α₂ β₂) := by
      simp [pfaff4, splitTwoForm, coupleMat, det2]
      ring
    have hdet4 : (splitTwoForm α₁ β₁ α₂ β₂).det = (det2 α₁ β₁ * det2 α₂ β₂) ^ 2 := by
      set A := splitTwoForm α₁ β₁ α₂ β₂
      have h02 : A 0 2 = α₁ 0 * α₂ 0 + β₁ 0 * β₂ 0 := by simp [A, splitTwoForm, coupleMat]
      have h03 : A 0 3 = α₁ 0 * α₂ 1 + β₁ 0 * β₂ 1 := by simp [A, splitTwoForm, coupleMat]
      have h12 : A 1 2 = α₁ 1 * α₂ 0 + β₁ 1 * β₂ 0 := by simp [A, splitTwoForm, coupleMat]
      have h13 : A 1 3 = α₁ 1 * α₂ 1 + β₁ 1 * β₂ 1 := by simp [A, splitTwoForm, coupleMat]
      have hdet_gen : ∀ (p q r s : ℝ),
          (Matrix.of ![
            ![0, 0, p, q],
            ![0, 0, r, s],
            ![-p, -r, 0, 0],
            ![-q, -s, 0, 0]] : Matrix (Fin 4) (Fin 4) ℝ).det = (p * s - q * r) ^ 2 := by
        intro p q r s
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove_zero,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        have h2 : (Fin.succAbove (2 : Fin 4) (0 : Fin 3)) = 0 := rfl
        have h3 : (Fin.succAbove (2 : Fin 4) (1 : Fin 3)) = 1 := rfl
        have h4 : (Fin.succAbove (2 : Fin 4) (2 : Fin 3)) = 3 := rfl
        have h5 : (Fin.succAbove (3 : Fin 4) (0 : Fin 3)) = 0 := rfl
        have h6 : (Fin.succAbove (3 : Fin 4) (1 : Fin 3)) = 1 := rfl
        have h7 : (Fin.succAbove (3 : Fin 4) (2 : Fin 3)) = 2 := rfl
        simp only [hs2, h2, h3, h4, h5, h6, h7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      have hA_eq : A = Matrix.of ![
          ![0, 0, A 0 2, A 0 3],
          ![0, 0, A 1 2, A 1 3],
          ![-A 0 2, -A 1 2, 0, 0],
          ![-A 0 3, -A 1 3, 0, 0]] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, splitTwoForm, coupleMat]
      rw [hA_eq, hdet_gen, h02, h03, h12, h13]
      simp only [det2]; ring
    have hnd : (splitTwoForm α₁ β₁ α₂ β₂).det ≠ 0 ↔ det2 α₁ β₁ ≠ 0 ∧ det2 α₂ β₂ ≠ 0 := by
      rw [hdet4, ne_eq, sq_eq_zero_iff, mul_eq_zero, not_or]
    exact ⟨hskew, hdetB, hpf, hdet4, hnd⟩
  · -- (2) Explicit realization on T^2 × T^2
    dsimp only
    constructor
    · have hmat : splitTwoForm ![1, 0] ![0, 1] ![1, 0] ![0, 1] =
          Matrix.of ![
            ![0, 0, 1, 0],
            ![0, 0, 0, 1],
            ![-1, 0, 0, 0],
            ![0, -1, 0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [splitTwoForm, coupleMat]
      rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove_zero,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
      have h2 : (Fin.succAbove (2 : Fin 4) (0 : Fin 3)) = 0 := rfl
      have h3 : (Fin.succAbove (2 : Fin 4) (1 : Fin 3)) = 1 := rfl
      have h4 : (Fin.succAbove (2 : Fin 4) (2 : Fin 3)) = 3 := rfl
      have h5 : (Fin.succAbove (3 : Fin 4) (0 : Fin 3)) = 0 := rfl
      have h6 : (Fin.succAbove (3 : Fin 4) (1 : Fin 3)) = 1 := rfl
      have h7 : (Fin.succAbove (3 : Fin 4) (2 : Fin 3)) = 2 := rfl
      simp only [hs2, h2, h3, h4, h5, h6, h7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · simp [pfaff4, splitTwoForm, coupleMat]
  · -- (3) Euler characteristic obstruction for genus g >= 2
    intro g hg; omega
  · -- (4) Koszul cup-product square
    intro c₁ c₂
    exact ⟨by ring, fun h1 h2 => mul_ne_zero (by norm_num) (mul_ne_zero h1 h2)⟩
  · -- (5) CP^2 # CP^2 intersection form
    intro a₁ a₂ h
    rcases h with h1 | h2
    · have : 0 < a₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg a₂]
    · have : 0 < a₂ ^ 2 := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg a₁]
