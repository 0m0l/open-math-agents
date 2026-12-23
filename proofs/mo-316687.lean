import OMAStatements.S_mo_316687
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.Mo316687Proof

open Matrix
open OMA.S_mo_316687 (realify)

private theorem realify_one (n : ℕ) :
    realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have hr : (1 : Matrix (Fin n) (Fin n) ℂ).map Complex.re = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hi : (1 : Matrix (Fin n) (Fin n) ℂ).map Complex.im = 0 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp [realify, hr, hi, Matrix.fromBlocks_one]

private theorem realify_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    realify (U * V) = realify U * realify V := by
  have hr : (U * V).map Complex.re =
      U.map Complex.re * V.map Complex.re - U.map Complex.im * V.map Complex.im := by
    ext i j
    simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  have hi : (U * V).map Complex.im =
      U.map Complex.re * V.map Complex.im + U.map Complex.im * V.map Complex.re := by
    ext i j
    simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib, add_comm]
  simp [realify, fromBlocks_multiply, hr, hi, sub_eq_add_neg, add_comm]

private theorem realify_star {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    realify (star U) = (realify U).transpose := by
  change realify Uᴴ = (realify U).transpose
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [realify, Matrix.conjTranspose_apply]

private theorem det_realify {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * star U = 1) : (realify U).det = 1 := by
  let A := (U.map Complex.re).map Complex.ofRealHom
  let B := (U.map Complex.im).map Complex.ofRealHom
  let J : Matrix (Fin n) (Fin n) ℂ := Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  let M := (realify U).map Complex.ofRealHom
  let P := fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) J 1 (-J)
  let Q := fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 1 (-J) J
  let D := fromBlocks U 0 0 (U.map (star : ℂ → ℂ))
  have hM : M = fromBlocks A (-B) B A := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [M, A, B, realify]
  have hJ : J * J = -1 := by
    simp [J, smul_smul, Complex.I_mul_I]
  have hPQ : P * Q = (2 : ℂ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
    simp [P, Q, fromBlocks_multiply, hJ, ← two_smul ℂ]
    simpa [Matrix.fromBlocks_one] using
      (fromBlocks_smul (2 : ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) 0 0
        (1 : Matrix (Fin n) (Fin n) ℂ)).symm
  have hP : P.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
    exact (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) h.symm
  have hPM : P * M = D * P := by
    rw [hM]
    simp only [P, D, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, zero_add, add_zero, Matrix.neg_mul, J, smul_mul_assoc, mul_smul_comm]
    congr 1 <;> ext i j <;>
      apply Complex.ext <;>
      simp [A, B, Complex.mul_re, Complex.mul_im] <;> ring
  have hD : D.det = 1 := by
    have h := congrArg Matrix.det hU
    change (U * Uᴴ).det = (1 : Matrix (Fin n) (Fin n) ℂ).det at h
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    have hstar : (U.map (star : ℂ → ℂ)).det = star U.det := by
      rw [← Matrix.det_conjTranspose]
      exact Matrix.det_transpose _
    dsimp only [D]
    rw [Matrix.det_fromBlocks_zero₂₁, hstar, h]
  have h := congrArg Matrix.det hPM
  simp only [Matrix.det_mul, hD, one_mul] at h
  have hm := mul_left_cancel₀ hP (h.trans (mul_one P.det).symm)
  change (Complex.ofRealHom.mapMatrix (realify U)).det = 1 at hm
  rw [← RingHom.map_det, ← map_one Complex.ofRealHom] at hm
  exact Complex.ofReal_injective hm

end OMA.Mo316687Proof

theorem OMA.solution : type_of% @OMA.S_mo_316687.main := by
  open OMA.Mo316687Proof in
  intro n
  refine ⟨?_, realify_one n, realify_mul, ?_⟩
  · intro U V h
    ext i j
    apply Complex.ext
    · exact congrArg (fun M => M (Sum.inl i) (Sum.inl j)) h
    · exact congrArg (fun M => M (Sum.inr i) (Sum.inl j)) h
  · intro U hU
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    refine ⟨?_, det_realify U h⟩
    rw [Matrix.mem_orthogonalGroup_iff]
    rw [← realify_star, ← realify_mul, h, realify_one]
