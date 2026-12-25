import OMAStatements.S_mo_489255
import Mathlib

open OMA.S_mo_489255

theorem OMA.solution : type_of% @OMA.S_mo_489255.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) SU(2) unitarity, det = 1, trace ∈ [-2, 2]
    intro α β hn
    dsimp only
    have hdet : (su2Mat α β).det = 1 := by
      rw [Matrix.det_fin_two]; unfold su2Mat
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hα : α * star α = (Complex.normSq α : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
      have hβ : β * star β = (Complex.normSq β : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
      calc α * star α - -star β * β = α * star α + β * star β := by ring
        _ = ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) := by rw [hα, hβ]; push_cast; rfl
        _ = 1 := by rw [hn]; simp
    have hunit : (su2Mat α β).conjTranspose * su2Mat α β = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, su2Mat]
      · apply Complex.ext <;> simp [Complex.normSq_apply] at hn ⊢ <;> linarith
      · ring
      · ring
      · apply Complex.ext <;> simp [Complex.normSq_apply] at hn ⊢ <;> linarith
    have htr : (su2Mat α β).trace = ((2 * α.re : ℝ) : ℂ) := by
      rw [Matrix.trace, Fin.sum_univ_two]; unfold su2Mat
      simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring
    have hsq : α.re ^ 2 ≤ 1 := by
      simp only [Complex.normSq_apply] at hn
      nlinarith [sq_nonneg α.im, Complex.normSq_nonneg β]
    exact ⟨hdet, hunit, htr, by nlinarith, by nlinarith⟩
  · -- (2) Fricke-Vogt and commutator trace identities
    intro A B hA hB
    rw [Matrix.det_fin_two] at hA hB
    have hfr : (A * B).trace + (A * adj2 B).trace = A.trace * B.trace := by
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
        adj2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hcomm : (A * B * adj2 A * adj2 B).trace =
        A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 := by
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
        adj2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpoly :
          (((A 0 0 * B 0 0 + A 0 1 * B 1 0) * A 1 1 + (A 0 0 * B 0 1 + A 0 1 * B 1 1) * -A 1 0) * B 1 1 +
            ((A 0 0 * B 0 0 + A 0 1 * B 1 0) * -A 0 1 + (A 0 0 * B 0 1 + A 0 1 * B 1 1) * A 0 0) * -B 1 0) +
          (((A 1 0 * B 0 0 + A 1 1 * B 1 0) * A 1 1 + (A 1 0 * B 0 1 + A 1 1 * B 1 1) * -A 1 0) * -B 0 1 +
            ((A 1 0 * B 0 0 + A 1 1 * B 1 0) * -A 0 1 + (A 1 0 * B 0 1 + A 1 1 * B 1 1) * A 0 0) * B 0 0) =
          (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (A 0 0 + A 1 1) ^ 2 +
            (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 + B 1 1) ^ 2 +
            (A 0 0 * B 0 0 + A 0 1 * B 1 0 + (A 1 0 * B 0 1 + A 1 1 * B 1 1)) ^ 2 -
            (A 0 0 + A 1 1) * (B 0 0 + B 1 1) *
              (A 0 0 * B 0 0 + A 0 1 * B 1 0 + (A 1 0 * B 0 1 + A 1 1 * B 1 1)) -
            2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by ring
      rw [hpoly, hA, hB]; ring
    have hred : A * B = B * A → (A * B * adj2 A * adj2 B).trace = 2 := fun hcom => by
      rw [hcom, Matrix.mul_assoc B A (adj2 A)]
      have hAA : A * adj2 A = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, adj2]
        · linear_combination hA
        · ring
        · ring
        · linear_combination hA
      have hBB : B * adj2 B = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, adj2]
        · linear_combination hB
        · ring
        · ring
        · linear_combination hB
      rw [hAA, Matrix.mul_one, hBB, Matrix.trace_one, Fintype.card_fin]; norm_num
    exact ⟨hfr, hcomm, hred⟩
  · -- (3) Pauli witness with tr([A, B]) = -2
    dsimp only
    have hd1 : (su2Mat 0 Complex.I).det = 1 := by
      rw [Matrix.det_fin_two]; unfold su2Mat; simp [Complex.I_mul_I]
    have hd2 : (su2Mat 0 1).det = 1 := by
      rw [Matrix.det_fin_two]; unfold su2Mat; simp
    have hu1 : (su2Mat 0 Complex.I).conjTranspose * su2Mat 0 Complex.I = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, su2Mat, Complex.I_mul_I]
    have hu2 : (su2Mat 0 1).conjTranspose * su2Mat 0 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, su2Mat]
    have htr : (su2Mat 0 Complex.I * su2Mat 0 1 * adj2 (su2Mat 0 Complex.I) * adj2 (su2Mat 0 1)).trace = -2 := by
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
        su2Mat, adj2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_zero, star_one, Complex.star_def, Complex.conj_I]
      norm_num [Complex.I_mul_I]
    exact ⟨hd1, hd2, hu1, hu2, htr⟩
  · -- (4) Conjugation invariance of trace
    intro A g h _ hhg
    rw [Matrix.trace_mul_comm (g * A) h, ← Matrix.mul_assoc h g A, hhg, Matrix.one_mul]
