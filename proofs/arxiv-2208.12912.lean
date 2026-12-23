import OMAStatements.S_arxiv_2208_12912
import Mathlib

theorem OMA.cross_mulVec_adj (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    crossProduct (M.mulVec x) (M.mulVec y) = (Matrix.adjugate M).transpose.mulVec (crossProduct x y) := by
  ext i
  fin_cases i <;>
    simp [Matrix.adjugate_fin_three, crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12912.main := by
  intro R hR a _ θ v
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
  obtain ⟨hO, hdet⟩ := hR
  have h1 : R * R.transpose = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hO
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 : R.transpose * R = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hO
    simpa [Matrix.star_eq_conjTranspose] using this
  have hadj : Matrix.adjugate R = R.transpose := by
    calc Matrix.adjugate R = Matrix.adjugate R * (R * R.transpose) := by rw [h1, Matrix.mul_one]
      _ = (Matrix.adjugate R * R) * R.transpose := by rw [Matrix.mul_assoc]
      _ = R.transpose := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
  have hv : R.mulVec (R.transpose.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hc : R.mulVec (crossProduct a (R.transpose.mulVec v)) = crossProduct (R.mulVec a) v := by
    conv_rhs => rw [← hv]
    rw [OMA.cross_mulVec_adj, hadj, Matrix.transpose_transpose]
  have hd : dotProduct a (R.transpose.mulVec v) = dotProduct (R.mulVec a) v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold OMA.S_arxiv_2208_12912.rotate
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hv, hc, hd]
