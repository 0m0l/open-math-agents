import Mathlib

/-!
# Finite-index normal subgroups of SO_6(Z) meet the double coset B e_{1,1} B
Source: https://mathoverflow.net/questions/343168

Let `J` be the 6x6 matrix with ones on the antidiagonal and let
`SO_6(Z) = {A in SL_6(Z) | A^T J A = J}`.  The asker asks whether, for every finite-index
normal subgroup `G` of `SO_6(Z)`, the intersection `G ∩ B e_{1,1} B` is non-empty, where
`B` is the Borel subgroup of upper triangular matrices of `SO_6(C)` and `e_{1,1}` is the
signed permutation matrix displayed in the question (the specialisation `x = y = 1`).

The claim below answers this in the affirmative: for every normal subgroup `G` of finite
index in `SO_6(Z)` there are `g ∈ G` and `b₁ b₂ ∈ B(C)` with `g = b₁ e_{1,1} b₂`.
(An upper triangular `b` with `bᵀ J b = J` has `det b = 1` automatically, because its diagonal
entries satisfy `b_ii * b_{7-i,7-i} = 1`; so `IsBorel` describes exactly the upper triangular
matrices of `SO_6(C)`.)
-/

namespace OMA.S_mo_343168

open Matrix

/-- The antidiagonal matrix `J_6`. -/
def Jmat (R : Type) [Zero R] [One R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => if (i : ℕ) + (j : ℕ) = 5 then 1 else 0

/-- `SO_6(Z)`: integer matrices of determinant one with `Aᵀ J A = J`. -/
def SO6Z : Subgroup (Matrix.SpecialLinearGroup (Fin 6) ℤ) where
  carrier := {A | (A : Matrix (Fin 6) (Fin 6) ℤ)ᵀ * Jmat ℤ * (A : Matrix (Fin 6) (Fin 6) ℤ)
    = Jmat ℤ}
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    calc _ = (B : Matrix (Fin 6) (Fin 6) ℤ)ᵀ * ((A : Matrix (Fin 6) (Fin 6) ℤ)ᵀ * Jmat ℤ
          * (A : Matrix (Fin 6) (Fin 6) ℤ)) * (B : Matrix (Fin 6) (Fin 6) ℤ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA, hB]
  one_mem' := by simp
  inv_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq] at *
    have h1 : (A : Matrix (Fin 6) (Fin 6) ℤ) * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 6) ℤ) :
        Matrix (Fin 6) (Fin 6) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    calc ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ)ᵀ * Jmat ℤ
          * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ)
        = ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ)ᵀ *
          ((A : Matrix (Fin 6) (Fin 6) ℤ)ᵀ * Jmat ℤ * (A : Matrix (Fin 6) (Fin 6) ℤ)) *
          ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) := by rw [hA]
      _ = (((A : Matrix (Fin 6) (Fin 6) ℤ) * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 6) ℤ) :
          Matrix (Fin 6) (Fin 6) ℤ))ᵀ) * Jmat ℤ * ((A : Matrix (Fin 6) (Fin 6) ℤ) *
          ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jmat ℤ := by rw [h1]; simp

/-- The matrix `e_{1,1}` of the question (the case `x = y = 1`). -/
def e11 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0]

/-- Upper triangular matrices of `SO_6(C)` (the Borel subgroup `B(C)`). -/
def IsBorel (b : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  b.BlockTriangular id ∧ bᵀ * Jmat ℂ * b = Jmat ℂ

theorem main : ∀ G : Subgroup SO6Z, G.Normal → G.index ≠ 0 →
    ∃ g ∈ G, ∃ b₁ b₂ : Matrix (Fin 6) (Fin 6) ℂ, IsBorel b₁ ∧ IsBorel b₂ ∧
      ((g : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ).map
        (Int.castRingHom ℂ) = b₁ * e11 * b₂ := by
  sorry

end OMA.S_mo_343168
