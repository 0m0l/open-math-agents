import OMAStatements.S_mo_463449
import Mathlib
namespace OMA_H_O
open Matrix
variable {N : ℕ}
noncomputable def D (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks A 0 0 (Aᴴᵀ)
noncomputable def R (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)
lemma D_mul (A B : Matrix (Fin N) (Fin N) ℂ) : D (A * B) = D A * D B := by
  simp [D, fromBlocks_multiply, conjTranspose_mul, transpose_mul]
lemma D_one : D (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  simp [D]
lemma D_star (A : Matrix (Fin N) (Fin N) ℂ) : D (star A) = star (D A) := by
  simp only [D, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero]
  congr 1
lemma re_mul (A B : Matrix (Fin N) (Fin N) ℂ) : (A * B).map Complex.re =
    A.map Complex.re * B.map Complex.re - A.map Complex.im * B.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Finset.sum_sub_distrib]
lemma im_mul (A B : Matrix (Fin N) (Fin N) ℂ) : (A * B).map Complex.im =
    A.map Complex.re * B.map Complex.im + A.map Complex.im * B.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_add_distrib]
lemma R_mul (A B : Matrix (Fin N) (Fin N) ℂ) : R (A * B) = R A * R B := by
  simp only [R, fromBlocks_multiply, re_mul, im_mul, Matrix.neg_mul, Matrix.mul_neg]
  congr 1 <;> abel
lemma R_one : R (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).map Complex.re = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h2 : (1 : Matrix (Fin N) (Fin N) ℂ).map Complex.im = 0 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp [R, h1, h2]
lemma R_star (A : Matrix (Fin N) (Fin N) ℂ) : R (star A) = star (R A) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [R, Matrix.star_apply]
end OMA_H_O
open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_463449.main := by
  intro N
  refine ⟨⟨MonoidHom.mk' (fun A => ⟨D A.1, ?_⟩) ?_, ?_, ?_⟩, ⟨MonoidHom.mk' (fun A => ⟨R A.1, ?_⟩) ?_, ?_⟩⟩
  · rw [Matrix.mem_unitaryGroup_iff, ← D_star, ← D_mul, Matrix.mem_unitaryGroup_iff.1 A.2, D_one]
  · intro A B
    exact Subtype.ext (D_mul A.1 B.1)
  · intro A B h
    have h' : D A.1 = D B.1 := congrArg Subtype.val h
    exact Subtype.ext (Matrix.fromBlocks_inj.1 h').1
  · intro A
    have h : A.1 * A.1.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.1 A.2
    have h2 : A.1.conjTranspose.transpose * A.1.transpose = 1 := by
      rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
    change D A.1 ∈ _
    rw [SymplecticGroup.mem_iff]
    simp [D, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h, h2]
  · rw [Matrix.mem_orthogonalGroup_iff]
    have := R_star A.1
    first
      | rw [← R_star, ← OMA_H_O.R_mul, Matrix.mem_unitaryGroup_iff.1 A.2, R_one]
      | (change R A.1 * star (R A.1) = 1
         rw [← R_star, ← OMA_H_O.R_mul, Matrix.mem_unitaryGroup_iff.1 A.2, R_one])
  · intro A B
    exact Subtype.ext (OMA_H_O.R_mul A.1 B.1)
  · intro A B h
    have h' : R A.1 = R B.1 := congrArg Subtype.val h
    obtain ⟨h1, -, h2, -⟩ := Matrix.fromBlocks_inj.1 h'
    apply Subtype.ext
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
