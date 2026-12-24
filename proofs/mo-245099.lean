import OMAStatements.S_mo_245099
import Mathlib

namespace OMA_H_S
open OMA.S_mo_245099 Matrix

lemma JT (n : ℕ) : (JMat n)ᵀ = -JMat n := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, JMat]
  have := i.isLt
  split_ifs <;> first | (exfalso; omega) | simp

lemma skew (n m : ℕ) (A : Matrix (Fin (2 * n)) (Fin m) ℝ) : (pullbackMat n A)ᵀ = -pullbackMat n A := by
  simp only [pullbackMat, transpose_mul, transpose_transpose, JT, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

lemma det2 (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin 2) ℝ) : det (pullbackMat n A) = (pullbackMat n A 0 1) ^ 2 := by
  have h := skew n 2 A
  have e : ∀ i j, pullbackMat n A j i = -pullbackMat n A i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa using this
  have h0 := e 0 0
  have h1 := e 1 1
  have h2 := e 0 1
  have a : pullbackMat n A 0 0 = 0 := by linarith
  have b : pullbackMat n A 1 1 = 0 := by linarith
  rw [det_fin_two, a, b, h2]; ring

lemma cont (n m : ℕ) : Continuous (fun A : Matrix (Fin (2 * n)) (Fin m) ℝ => pullbackMat n A) := by
  unfold pullbackMat
  exact (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id

lemma s4 (f : Fin (2*2) → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

end OMA_H_S

open OMA.S_mo_245099 Matrix OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_245099.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m A u v
    refine ⟨?_, skew n m A, ?_⟩
    · unfold stdOmega pullbackMat
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    · intro hm
      have h := congrArg det (skew n m A)
      rw [det_transpose, det_neg, Fintype.card_fin, hm.neg_one_pow] at h
      linarith
  · intro n k
    exact isOpen_ne_fun ((cont n (2*k)).matrix_det) continuous_const
  · intro n A
    refine ⟨det2 n A, ?_⟩
    rw [det2]; positivity
  · intro n γ hγ hd h0
    by_contra h1
    have hc : ContinuousOn (fun t => pullbackMat n (γ t) 0 1) (Set.Icc 0 1) :=
      ((cont n 2).matrix_elem 0 1).comp_continuousOn hγ
    have : (0:ℝ) ∈ Set.Icc (pullbackMat n (γ 1) 0 1) (pullbackMat n (γ 0) 0 1) := ⟨not_lt.1 h1, h0.le⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc this
    apply hd t ht
    rw [det2]
    simp only at he
    rw [he]; ring
  · intro t
    have hr : pullbackMat 2 (rotPath4 t) 0 1 = 1 := by
      simp only [pullbackMat, Matrix.mul_apply, transpose_apply, s4]
      simp [JMat, rotPath4, show (2 * 2) = 4 from rfl]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    refine ⟨?_, ?_, ?_, hr, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [linePath4, rotPath4]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [linePath4, rotPath4] <;> norm_num
    · have : linePath4 (1/2) = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [linePath4]
      rw [this, det2]
      simp [pullbackMat]
    · rw [det2, hr]; ring
