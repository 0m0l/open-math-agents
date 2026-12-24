import OMAStatements.S_mo_232736
import Mathlib

open OMA.S_mo_232736

theorem OMA.solution : type_of% @OMA.S_mo_232736.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hard Lefschetz determinant det(L_ω) = Pf(ω)^2 on ℝ^4
    intro ω
    have hdet : (lefMat ω).det = (pfaff4 ω) ^ 2 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
      have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
      have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
      have h00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := rfl
      have h01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := rfl
      have h02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := rfl
      have h10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := rfl
      have h11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := rfl
      have h12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
      have h20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := rfl
      have h21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := rfl
      have h22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
      have h30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := rfl
      have h31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := rfl
      have h32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl
      simp only [Fin.isValue, lefMat, pfaff4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.det_fin_three, Matrix.submatrix_apply,
        hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
      norm_num; ring
    have hunit : IsUnit (lefMat ω).det ↔ pfaff4 ω ≠ 0 := by
      rw [hdet, isUnit_iff_ne_zero]
      exact ⟨fun h hz => h (by simp [hz]), fun h hz => h (sq_eq_zero_iff.mp hz)⟩
    exact ⟨hdet, hunit⟩
  · -- (2) Convexity of the positive-definite Hermitian cone
    intro n H₀ H₁ t hH0 hH1 hp0 hp1 ht0 ht1
    dsimp only
    have hherm : (((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁).conjTranspose =
        ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hH0, hH1, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    have hpos : ∀ v : Fin n → ℂ, v ≠ 0 →
        0 < (dotProduct (star v) ((((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁).mulVec v)).re := by
      intro v hv
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have h0 := hp0 v hv
      have h1 := hp1 v hv
      by_cases ht : t = 0
      · subst ht; simpa using h0
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    exact ⟨hherm, hpos⟩
  · -- (3) Opposite-orientation linear path degenerates at t = 1/2
    dsimp only
    refine ⟨by simp [pfaff4], by simp [pfaff4], by simp [pfaff4], ?_⟩
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
    have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
    have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
    have h00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := rfl
    have h01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := rfl
    have h02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := rfl
    have h10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := rfl
    have h11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := rfl
    have h12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
    have h20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := rfl
    have h21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := rfl
    have h22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
    have h30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := rfl
    have h31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := rfl
    have h32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl
    simp only [Fin.isValue, lefMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.det_fin_three, Matrix.submatrix_apply,
      hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
    norm_num
  · -- (4) Circular Hard Lefschetz path stays nondegenerate for all t
    intro t
    dsimp only
    have hpf : pfaff4 (fun i : Fin 6 =>
        Real.cos (Real.pi * t / 2) * (![1, 0, 0, 0, 0, 1] : Fin 6 → ℝ) i +
        Real.sin (Real.pi * t / 2) * (![0, 0, 1, 1, 0, 0] : Fin 6 → ℝ) i) = 1 := by
      simp [pfaff4]; nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t / 2)]
    have hdet : (lefMat (fun i : Fin 6 =>
        Real.cos (Real.pi * t / 2) * (![1, 0, 0, 0, 0, 1] : Fin 6 → ℝ) i +
        Real.sin (Real.pi * t / 2) * (![0, 0, 1, 1, 0, 0] : Fin 6 → ℝ) i)).det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
      have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
      have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
      have h00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := rfl
      have h01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := rfl
      have h02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := rfl
      have h10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := rfl
      have h11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := rfl
      have h12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
      have h20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := rfl
      have h21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := rfl
      have h22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
      have h30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := rfl
      have h31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := rfl
      have h32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl
      simp only [Fin.isValue, lefMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.det_fin_three, Matrix.submatrix_apply,
        hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
      norm_num
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * t / 2)
      nlinarith
    exact ⟨hpf, hdet⟩
