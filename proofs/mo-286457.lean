import OMAStatements.S_mo_286457

open OMA.S_mo_286457
open Matrix

namespace OMA.P_mo_286457

lemma rowForm_map {R F : Type*} [CommRing R] [CommRing F] (f : R →+* F)
    (A B : M R) (x : Fin 3 → R) :
    f (rowForm A B x) = rowForm (f.mapMatrix A) (f.mapMatrix B) (f ∘ x) := by
  have hm (U V : M R) :
      f.mapMatrix (-(U.transpose.adjugate * V.transpose)) =
      -((f.mapMatrix U).transpose.adjugate * (f.mapMatrix V).transpose) := by
    rw [map_neg, map_mul, f.map_adjugate]
    rfl
  unfold rowForm
  rw [f.map_det]
  congr 1
  ext i j
  fin_cases j
  · rfl
  · change f ((-(A.transpose.adjugate * B.transpose) *ᵥ x) i) = _
    rw [f.map_mulVec]
    change (f.mapMatrix (-(A.transpose.adjugate * B.transpose)) *ᵥ (f ∘ x)) i = _
    rw [hm]
    rfl
  · change f ((-(B.transpose.adjugate * A.transpose) *ᵥ x) i) = _
    rw [f.map_mulVec]
    change (f.mapMatrix (-(B.transpose.adjugate * A.transpose)) *ᵥ (f ∘ x)) i = _
    rw [hm]
    rfl

lemma s_symm (a c : ℚ) : (S a c).transpose = S a c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma t_symm (b d : ℚ) : (T b d).transpose = T b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma om_eq (a b c d : ℚ) : -((S a c).adjugate * T b d) = omega a b c d := by
  rw [S, T, Matrix.adjugate_fin_three_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma th_eq (a b c d : ℚ) : -((T b d).adjugate * S a c) = theta a b c d := by
  rw [S, T, Matrix.adjugate_fin_three_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [theta, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma transform (P Q U V : M ℚ) (h : P.det * Q.det = 1) :
    P * -((Q.transpose * U * P).adjugate * (Q.transpose * V * P)) =
    -(U.adjugate * V) * P := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  calc
    P * (P.adjugate * (U.adjugate * Q.transpose.adjugate) *
        (Q.transpose * V * P)) =
        (P * P.adjugate) * U.adjugate * (Q.transpose.adjugate * Q.transpose) *
          V * P := by simp only [Matrix.mul_assoc]
    _ = (P.det • (1 : M ℚ)) * U.adjugate * (Q.det • (1 : M ℚ)) * V * P := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.det_transpose]
    _ = U.adjugate * V * P := by
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        smul_smul]
      rw [mul_comm Q.det P.det, h, one_smul]

lemma mul_cols (P : M ℚ) (x y z : Fin 3 → ℚ) :
    P * cols x y z = cols (P *ᵥ x) (P *ᵥ y) (P *ᵥ z) := by
  ext i j
  fin_cases j <;> simp [cols, Matrix.mul_apply, Matrix.mulVec, dotProduct]

end OMA.P_mo_286457

open OMA.P_mo_286457

theorem OMA.solution : type_of% @OMA.S_mo_286457.main := by
  intro K _ _ e a b c d P Q A B he ho ht hp hA hB x
  let v : Fin 3 → ℚ := fun i => (x i : ℚ)
  let z := e.equivFun.symm (P *ᵥ v)
  have hz : (fun i => e.repr z i) = P *ᵥ v := by
    change e.equivFun z = P *ᵥ v
    exact e.equivFun.apply_symm_apply _
  have hAt : (A.map (Int.castRingHom ℚ)).transpose = Q.transpose * S a c * P := by
    rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      s_symm, Matrix.mul_assoc]
  have hBt : (B.map (Int.castRingHom ℚ)).transpose = Q.transpose * T b d * P := by
    rw [hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      t_symm, Matrix.mul_assoc]
  let C := -((A.map (Int.castRingHom ℚ)).transpose.adjugate *
      (B.map (Int.castRingHom ℚ)).transpose)
  let D := -((B.map (Int.castRingHom ℚ)).transpose.adjugate *
      (A.map (Int.castRingHom ℚ)).transpose)
  have hc : P * C = omega a b c d * P := by
    dsimp only [C]
    rw [hAt, hBt, transform P Q _ _ hp, om_eq]
  have hd : P * D = theta a b c d * P := by
    dsimp only [D]
    rw [hAt, hBt, transform P Q _ _ hp, th_eq]
  have hm : P * cols v (C *ᵥ v) (D *ᵥ v) = Algebra.leftMulMatrix e z := by
    rw [mul_cols, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc, hd,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ho, ← ht, ← hz]
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · simpa [cols, he]
    · change (Algebra.leftMulMatrix e (e 1) *ᵥ (fun i => e.repr z i)) i = _
      rw [Algebra.leftMulMatrix_mulVec_repr, mul_comm (e 1) z] <;> rfl
    · change (Algebra.leftMulMatrix e (e 2) *ᵥ (fun i => e.repr z i)) i = _
      rw [Algebra.leftMulMatrix_mulVec_repr, mul_comm (e 2) z] <;> rfl
  have hp0 : P.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    norm_num at hp
  change (Int.castRingHom ℚ) (rowForm A B x) = Algebra.norm ℚ z / P.det
  rw [rowForm_map]
  change (cols v (C *ᵥ v) (D *ᵥ v)).det = Algebra.norm ℚ z / P.det
  rw [Algebra.norm_eq_matrix_det e, ← hm, Matrix.det_mul]
  exact (eq_div_iff hp0).2 (mul_comm _ _)
