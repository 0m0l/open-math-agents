import OMAStatements.S_mo_188769
import Mathlib

open Matrix OMA.S_mo_188769

theorem OMA.solution : type_of% @OMA.S_mo_188769.main := by
  constructor
  · let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := fromBlocks 0 1 (-1) 0
    have e : M = fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 * fromBlocks 1 1 0 1 := by
      simp [M, fromBlocks_multiply]
    have hdet : M.det = 1 := by
      rw [e, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
      simp
    let a : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ := ⟨M, hdet⟩
    refine ⟨a, ?_⟩
    have key : M * drho D1 = drho D2 * M := by
      simp only [M, drho, D1, D2, fromBlocks_multiply]
      simp
      intro i; fin_cases i <;> simp
    show (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) * drho D1 * ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = drho D2
    rw [key, Matrix.mul_assoc]
    have : (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) * ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    rw [show (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = a from rfl, this]
    simp
  · rintro ⟨b, hb⟩
    simp only [rho, drho, fromBlocks_multiply] at hb
    have h11 := congrArg Matrix.toBlocks₁₁ hb
    simp at h11
    have hd : (b : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := b.2
    have hba : (b : Matrix (Fin 3) (Fin 3) ℂ) * (b : Matrix (Fin 3) (Fin 3) ℂ).adjugate = 1 := by
      rw [mul_adjugate, hd]; simp
    have h1 : D2 - 1 = (b : Matrix (Fin 3) (Fin 3) ℂ) * (D1 - 1) * (b : Matrix (Fin 3) (Fin 3) ℂ).adjugate := by
      rw [mul_sub, sub_mul, mul_one, h11, hba]
    have h2 := congrArg Matrix.det h1
    rw [det_mul, det_mul] at h2
    have h3 : (D1 - 1).det = 0 := by
      have : D1 - 1 = diagonal ![0, 0, -3] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D1, diagonal] <;> norm_num
      rw [this, det_diagonal]; simp [Fin.prod_univ_succ]
    have h4 : (D2 - 1).det = 4 := by
      have : D2 - 1 = diagonal ![-2, -2, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D2, diagonal] <;> norm_num
      rw [this, det_diagonal]; simp [Fin.prod_univ_succ]; norm_num
    rw [h3, h4] at h2
    simp at h2
