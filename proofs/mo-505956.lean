import OMAStatements.S_mo_505956
import Mathlib
namespace OMA_H_O
open OMA.S_mo_505956 Matrix

theorem blk {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    M = fromBlocks (blkA M) (blkB M) (blkC M) (blkD M) := by
  ext (i|i) (j|j) <;> rfl

theorem gmul {g : ℕ} {M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ} {a b : ℂ}
    (h1 : isGSp g M₁ a) (h2 : isGSp g M₂ b) : isGSp g (M₁ * M₂) (a * b) := by
  unfold isGSp at *
  calc (M₁ * M₂).transpose * sympJ g ℂ * (M₁ * M₂)
      = M₂.transpose * (M₁.transpose * sympJ g ℂ * M₁) * M₂ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_smul, Matrix.smul_mul, h2, smul_smul]

theorem gdet {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ} {a : ℂ}
    (h : isGSp g M a) : M.det ^ 2 = a ^ (2 * g) := by
  have hJ : (sympJ g ℂ).det ≠ 0 := (Matrix.isUnit_det_J (Fin g) ℂ).ne_zero
  have h' := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, det_smul] at h'
  simp only [Fintype.card_sum, Fintype.card_fin] at h'
  apply mul_right_cancel₀ hJ
  rw [two_mul g, ← h']; ring

theorem gblk {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ} {a : ℂ}
    (h : isGSp g M a) :
      (blkA M).transpose * blkC M = (blkC M).transpose * blkA M ∧
      (blkB M).transpose * blkD M = (blkD M).transpose * blkB M ∧
      (blkA M).transpose * blkD M - (blkC M).transpose * blkB M = a • (1 : Matrix (Fin g) (Fin g) ℂ) := by
  unfold isGSp sympJ at h
  rw [blk M, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    smul_zero, smul_neg] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · exact (add_neg_eq_zero.mp h1).symm
  · exact (add_neg_eq_zero.mp h4).symm
  · rw [← neg_neg (a • (1 : Matrix (Fin g) (Fin g) ℂ)), ← h2]; abel

theorem num {g : ℕ} (A B A2 B2 C2 D2 Z : Matrix (Fin g) (Fin g) ℂ)
    (h : IsUnit (C2 * Z + D2).det) :
    (A * A2 + B * C2) * Z + (A * B2 + B * D2) =
      (A * ((A2 * Z + B2) * (C2 * Z + D2)⁻¹) + B) * (C2 * Z + D2) := by
  rw [Matrix.add_mul _ _ (C2 * Z + D2), Matrix.mul_assoc A, Matrix.mul_assoc (A2 * Z + B2),
    Matrix.nonsing_inv_mul _ h, Matrix.mul_one]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem coc {g : ℕ} (M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (Z : Matrix (Fin g) (Fin g) ℂ) (h : IsUnit (blkC M₂ * Z + blkD M₂).det) :
      siegelJ (M₁ * M₂) Z = siegelJ M₁ (siegelAct M₂ Z) * siegelJ M₂ Z ∧
      siegelAct (M₁ * M₂) Z = siegelAct M₁ (siegelAct M₂ Z) := by
  have a : blkA (M₁ * M₂) = blkA M₁ * blkA M₂ + blkB M₁ * blkC M₂ := by
    ext i j; simp [blkA, blkB, blkC, Matrix.mul_apply, Fintype.sum_sum_type]
  have b : blkB (M₁ * M₂) = blkA M₁ * blkB M₂ + blkB M₁ * blkD M₂ := by
    ext i j; simp [blkA, blkB, blkD, Matrix.mul_apply, Fintype.sum_sum_type]
  have c : blkC (M₁ * M₂) = blkC M₁ * blkA M₂ + blkD M₁ * blkC M₂ := by
    ext i j; simp [blkA, blkD, blkC, Matrix.mul_apply, Fintype.sum_sum_type]
  have d : blkD (M₁ * M₂) = blkC M₁ * blkB M₂ + blkD M₁ * blkD M₂ := by
    ext i j; simp [blkD, blkB, blkC, Matrix.mul_apply, Fintype.sum_sum_type]
  unfold siegelJ siegelAct
  rw [a, b, c, d, num _ _ _ _ _ _ _ h, num _ _ _ _ _ _ _ h]
  refine ⟨det_mul _ _, ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (blkC M₂ * Z + blkD M₂),
    Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

theorem scal (g : ℕ) (l : ℂ) (Z : Matrix (Fin g) (Fin g) ℂ) (hl : l ≠ 0) :
    siegelAct (l • 1) Z = Z ∧ siegelJ (l • 1) Z = l ^ g := by
  have a : blkA (l • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)) = l • 1 := by
    ext i j; simp [blkA, Matrix.one_apply]
  have b : blkB (l • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)) = 0 := by
    ext i j; simp [blkB]
  have c : blkC (l • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)) = 0 := by
    ext i j; simp [blkC]
  have d : blkD (l • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)) = l • 1 := by
    ext i j; simp [blkD, Matrix.one_apply]
  unfold siegelAct siegelJ
  rw [a, b, c, d]
  have i : (l • (1 : Matrix (Fin g) (Fin g) ℂ))⁻¹ = l⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul, hl]
  constructor
  · rw [Matrix.zero_mul, zero_add, add_zero, i]
    simp [smul_smul, hl]
  · simp [det_smul]
end OMA_H_O

open OMA.S_mo_505956 in
theorem OMA.solution : type_of% @OMA.S_mo_505956.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g M₁ M₂ a b h1 h2
    exact ⟨OMA_H_O.gmul h1 h2, OMA_H_O.gdet h1, OMA_H_O.gblk h1⟩
  · intro g M₁ M₂ Z h _
    exact OMA_H_O.coc M₁ M₂ Z h
  · intro g k M₁ M₂ a b f Z h _
    obtain ⟨h1, h2⟩ := OMA_H_O.coc M₁ M₂ Z h
    unfold gspSlash
    rw [h1, h2, mul_pow, mul_zpow]; ring
  · intro g k l f Z hl hk
    obtain ⟨h1, h2⟩ := OMA_H_O.scal g l Z hl
    refine ⟨?_, h1, h2, ?_⟩
    · unfold isGSp
      simp [Matrix.transpose_smul, smul_smul, pow_two]
    · unfold gspSlash
      rw [h1, h2]
      congr 1
      have e : 2 * (g * (g + 1) / 2) = g * (g + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self g).two_dvd
      have hle : g * (g + 1) ≤ k * g := by nlinarith
      rw [zpow_neg, zpow_natCast, ← pow_mul, ← pow_mul, ← div_eq_mul_inv,
        div_eq_iff (pow_ne_zero _ hl), ← pow_add]
      congr 1
      rw [mul_comm g k]
      omega
  · intro k k₁ k₂ p hp
    have hp0 : p ≠ 0 := by linarith
    refine ⟨by norm_num, by norm_num; ring, ?_, ?_⟩
    · rw [← zpow_add₀ hp0]; congr 1; ring
    · rw [zpow_eq_one_iff_right₀ (by linarith) (by linarith)]
      omega
