import OMAStatements.S_mo_256596
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open OMA.S_mo_256596
open scoped Kronecker Matrix InnerProductSpace

namespace OMA.P_mo_256596

theorem leibniz_eq {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    leibnizMatrix A B =
      A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change (if j = l then A i k else 0) + (if i = k then B j l else 0) =
    A i k * (1 : Matrix (Fin n) (Fin n) ℂ) j l +
      (1 : Matrix (Fin m) (Fin m) ℂ) i k * B j l
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem sub_kronecker {m n : ℕ} (A C : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (A - C) ⊗ₖ B = A ⊗ₖ B - C ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change (A i k - C i k) * B j l = A i k * B j l - C i k * B j l
  exact sub_mul _ _ _

theorem kronecker_sub {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B D : Matrix (Fin n) (Fin n) ℂ) :
    A ⊗ₖ (B - D) = A ⊗ₖ B - A ⊗ₖ D := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change A i k * (B j l - D j l) = A i k * B j l - A i k * D j l
  exact mul_sub _ _ _

theorem skew_leibniz {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, star (A j i) = -A i j)
    (hB : ∀ i j, star (B j i) = -B i j) :
    (leibnizMatrix A B)ᴴ = -leibnizMatrix A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change star ((if l = j then A k i else 0) + (if k = i then B l j else 0)) =
    -((if j = l then A i k else 0) + (if i = k then B j l else 0))
  by_cases h : j = l <;> by_cases h' : i = k <;>
    simp [eq_comm, h, h', hA, hB, star_add, neg_add] <;> abel

end OMA.P_mo_256596

open OMA.P_mo_256596

theorem OMA.solution : type_of% @OMA.S_mo_256596.main := by
  constructor
  · intro g _ _ m n ρV ρW hV hW hsV hsW
    constructor
    · intro x y
      simp only [leibniz_eq, hV, hW, sub_kronecker, kronecker_sub,
        add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
      abel
    · intro x f₁ f₂
      let M := leibnizMatrix (ρV x) (ρW x)
      have hM : Mᴴ = -M := skew_leibniz _ _ (hsV x) (hsW x)
      change dotProduct (star (M.mulVec f₁)) f₂ + dotProduct (star f₁) (M.mulVec f₂) = 0
      rw [Matrix.star_mulVec, hM, Matrix.vecMul_neg, neg_dotProduct,
        Matrix.dotProduct_mulVec, neg_add_cancel]
  · intro g _ _ V _ _ _ ρ hskew U hU
    refine ⟨?_, U.inf_orthogonal_eq_bot, U.sup_orthogonal_of_hasOrthogonalProjection⟩
    intro x v hv
    refine (U.mem_orthogonal _).2 (fun u hu => ?_)
    simpa only [Submodule.inner_right_of_mem_orthogonal (hU x u hu) hv, zero_add] using hskew x u v
