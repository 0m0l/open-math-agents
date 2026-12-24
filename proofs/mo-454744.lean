import OMAStatements.S_mo_454744
import Mathlib

open OMA.S_mo_454744

theorem OMA.solution : type_of% @OMA.S_mo_454744.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · -- 1. Determinant d = 4ac - b^2 ≡ 0, 3 (mod 4) and minimal d ≥ 3
    intro a b c d
    have hd : d = 4 * a * c - b ^ 2 := by
      dsimp only [d, evenGram]; rw [Matrix.det_fin_two]; simp [Matrix.of_apply]; ring
    have hmod : d % 4 = 0 ∨ d % 4 = 3 := by
      rw [hd]
      have hb : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
        have h := Int.emod_two_eq_zero_or_one b
        rcases h with h0 | h1
        · left; obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
          rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
        · right; have hk : b = 2 * (b / 2) + 1 := by omega
          rw [hk, show (2 * (b / 2) + 1) ^ 2 = 4 * ((b / 2) ^ 2 + b / 2) + 1 by ring]; omega
      rw [show 4 * a * c = 4 * (a * c) by ring]
      rcases hb with h0 | h1 <;> omega
    refine ⟨hd, hmod, fun _ hpos ↦ ?_⟩
    rcases hmod with h0 | h3 <;> omega
  · -- 2. SL_2(ℤ) invariance of symmetry, evenness, and determinant
    intro a b c g hg Q'
    have hQsym : (evenGram a b c).transpose = evenGram a b c := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [evenGram]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Q']
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQsym, Matrix.mul_assoc]
    · dsimp only [Q', evenGram]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨a * g 0 0 ^ 2 + b * g 0 0 * g 1 0 + c * g 1 0 ^ 2, by ring⟩
    · dsimp only [Q', evenGram]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨a * g 0 1 ^ 2 + b * g 0 1 * g 1 1 + c * g 1 1 ^ 2, by ring⟩
    · dsimp only [Q']
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hg]; ring
  · -- 3. Infinitely many pairwise non-isomorphic Shioda-Inose lattices
    intro m n hm hn
    have hdm : (evenGram 1 0 m).det = 4 * (m : ℤ) := by
      dsimp only [evenGram]; rw [Matrix.det_fin_two]; simp [Matrix.of_apply]; ring
    have hdn : (evenGram 1 0 n).det = 4 * (n : ℤ) := by
      dsimp only [evenGram]; rw [Matrix.det_fin_two]; simp [Matrix.of_apply]; ring
    refine ⟨by rw [hdm]; omega, hdm, ?_, ?_, ?_, ?_⟩
    · rintro hne ⟨g, hg, heq⟩
      have hd := congrArg Matrix.det heq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hg, hdm, hdn] at hd
      exact hne (by omega)
    · dsimp only [evenGram]; rw [Matrix.det_fin_two]; simp [Matrix.of_apply]
    · dsimp only [evenGram]; rw [Matrix.det_fin_two]; simp [Matrix.of_apply]
    · dsimp only [evenGram]; rw [Matrix.det_fin_two]; simp [Matrix.of_apply]
