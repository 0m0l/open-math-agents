import OMAStatements.S_mo_381579

open OMA.S_mo_381579

namespace OMA.P_mo_381579

open Matrix in
theorem qr (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q R : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ B = Q * R := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => B i j)
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis h f
  refine ⟨Matrix.of fun i k => b k i, Matrix.of fun k j => inner ℝ (b k) (f j), ?_, ?_, ?_⟩
  · ext k l
    have h1 := orthonormal_iff_ite.mp b.orthonormal k l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← h1]
    simp [dotProduct, mul_comm]
  · intro i j hij
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular h f hij
  · ext i j
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (b.sum_repr' (f j))
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h3 : (f j) i = B i j := rfl
    rw [← h3, ← h2]
    simp [mul_comm]

end OMA.P_mo_381579

theorem OMA.solution : type_of% @OMA.S_mo_381579.main := by
  intro n A σ
  exact OMA.P_mo_381579.qr n (A * σ.permMatrix ℝ)
