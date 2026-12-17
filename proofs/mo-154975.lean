import OMAStatements.S_mo_154975
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Quaternion

open scoped Matrix
open OMA.S_mo_154975

private def quatToMat (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

private lemma quatToMat_mul (p q : Quaternion ℝ) :
    quatToMat (p * q) = quatToMat p * quatToMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quatToMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue] <;>
    apply Complex.ext <;>
    simp <;>
    ring

private lemma quatToMat_det (q : Quaternion ℝ) :
    (quatToMat q).det = (q.normSq : ℂ) := by
  rw [Quaternion.normSq_def']
  simp only [quatToMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  apply Complex.ext <;> simp [sq] <;> ring

private lemma quatToMat_unitary (q : UnitQuaternions) :
    (quatToMat q.1)ᴴ * quatToMat q.1 = 1 := by
  have hq : q.1.re * q.1.re + q.1.imI * q.1.imI + q.1.imJ * q.1.imJ + q.1.imK * q.1.imK = 1 := by
    have h := q.2
    change q.1.normSq = 1 at h
    rw [Quaternion.normSq_def'] at h
    linarith [sq q.1.re, sq q.1.imI, sq q.1.imJ, sq q.1.imK]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quatToMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] <;>
    apply Complex.ext <;>
    simp <;>
    linarith

private lemma su2_entries (A : SU2) :
    A.1.1 1 1 = starRingEnd ℂ (A.1.1 0 0) ∧ A.1.1 1 0 = -(starRingEnd ℂ (A.1.1 0 1)) := by
  have hU : A.1.1ᴴ * A.1.1 = 1 := A.2
  have hadj : A.1.1 * Matrix.adjugate A.1.1 = 1 := by
    rw [Matrix.mul_adjugate, A.1.2, one_smul]
  have heq : A.1.1ᴴ = Matrix.adjugate A.1.1 := by
    calc A.1.1ᴴ = A.1.1ᴴ * (A.1.1 * Matrix.adjugate A.1.1) := by rw [hadj, Matrix.mul_one]
      _ = (A.1.1ᴴ * A.1.1) * Matrix.adjugate A.1.1 := by rw [Matrix.mul_assoc]
      _ = Matrix.adjugate A.1.1 := by rw [hU, Matrix.one_mul]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) heq
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue] at h00 h01
  constructor
  · exact h00.symm
  · have h2 := congrArg (starRingEnd ℂ) h01
    simpa using h2

private def matToQuat (A : Matrix (Fin 2) (Fin 2) ℂ) : Quaternion ℝ :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

private lemma matToQuat_normSq (A : SU2) : (matToQuat A.1.1).normSq = 1 := by
  obtain ⟨h11, h10⟩ := su2_entries A
  have hdet : A.1.1 0 0 * A.1.1 1 1 - A.1.1 0 1 * A.1.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.1.2
  rw [h11, h10] at hdet
  have hre := congrArg Complex.re hdet
  rw [Quaternion.normSq_def']
  simp only [matToQuat]
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
  nlinarith [sq (A.1.1 0 0).re, sq (A.1.1 0 0).im, sq (A.1.1 0 1).re, sq (A.1.1 0 1).im]

theorem OMA.solution : type_of% @OMA.S_mo_154975.main := by
  refine ⟨{
    toFun := fun q =>
      ⟨⟨quatToMat q.1, by rw [quatToMat_det, q.2]; simp⟩, quatToMat_unitary q⟩
    invFun := fun A => ⟨matToQuat A.1.1, matToQuat_normSq A⟩
    left_inv := fun q => by
      apply Subtype.ext
      ext <;> rfl
    right_inv := fun A => by
      apply Subtype.ext
      apply Subtype.ext
      obtain ⟨h11, h10⟩ := su2_entries A
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [quatToMat, matToQuat, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Fin.isValue] <;>
        apply Complex.ext <;>
        simp [h11, h10]
    map_mul' := fun p q => by
      apply Subtype.ext
      apply Subtype.ext
      exact quatToMat_mul p.1 q.1
  }⟩
