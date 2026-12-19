import OMAStatements.S_mo_375555
import Mathlib

/-!
The trace of `Aᵀ A` is the sum of squared column norms. `Aᵀ A` is positive semidefinite, so its
determinant is nonnegative; its rank equals the rank of `A`, at most `m`, so it is singular when
`m < n`. Orthogonal changes of source coordinates conjugate `Aᵀ A`, preserving trace and
determinant. The integral statements follow pointwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_375555.main := by
  have h2 : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ (A.transpose * A).det := by
    intro m n A
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_nonneg
  have h4 : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), m < n →
      (A.transpose * A).det = 0 := by
    intro m n A hmn
    by_contra h
    have hu : IsUnit (A.transpose * A) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    have h1 := Matrix.rank_of_isUnit _ hu
    rw [Matrix.rank_transpose_mul_self] at h1
    have h3 := Matrix.rank_le_card_height A
    simp only [Fintype.card_fin] at h1 h3
    omega
  refine ⟨?_, h2, ?_, h4, ?_, ?_, ?_⟩
  · intro m n A
    simp only [EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  · intro n A
    rw [Matrix.det_mul, Matrix.det_transpose]
    ring
  · intro m n A Q hQ
    have e : (A * Q).transpose * (A * Q) = Q.transpose * (A.transpose * A * Q) := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hd : Q.det * Q.det = 1 := by
      have h := congrArg Matrix.det hQ
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    rw [e]
    constructor
    · rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]
    · simp only [Matrix.det_mul, Matrix.det_transpose]
      linear_combination (A.transpose * A).det * hd
  · intro X _ μ m n A
    exact MeasureTheory.integral_nonneg fun x => h2 m n (A x)
  · intro X _ μ m n A hmn
    have h : (fun x => ((A x).transpose * A x).det) = fun _ => (0 : ℝ) :=
      funext fun x => h4 m n (A x) hmn
    rw [h]
    simp
