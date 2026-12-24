import OMAStatements.S_mo_301548
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_301548
open scoped Quaternion

def fwdBasis {K : Type*} [Field K] (a b u v : K) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b] a 1 (b * (u ^ 2 + u * v - a * v ^ 2)) where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, u, v⟩
  k := ⟨0, 1, 0, 0⟩ * ⟨0, 0, u, v⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by ext <;> simp <;> ring
  i_mul_j := rfl
  j_mul_i := by ext <;> simp

def bwdBasis {K : Type*} [Field K] (a b u v w : K) (hw : (u ^ 2 + u * v - a * v ^ 2) * w = 1) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b * (u ^ 2 + u * v - a * v ^ 2)] a 1 b where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, (u + v) * w, -v * w⟩
  k := ⟨0, 1, 0, 0⟩ * ⟨0, 0, (u + v) * w, -v * w⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by
    ext <;> simp <;>
      first | ring1 | linear_combination (b * ((u ^ 2 + u * v - a * v ^ 2) * w + 1)) * hw
  i_mul_j := rfl
  j_mul_i := by ext <;> simp

theorem m301_thm :
    ∀ (K : Type*) [Field K] [CharP K 2] (a b u v : K), b ≠ 0 →
      let N := u ^ 2 + u * v - a * v ^ 2
      N ≠ 0 → Nonempty (ℍ[K,a,1,b * N] ≃ₐ[K] ℍ[K,a,1,b]) := by
  intro K _ _ a b u v _ N hN
  have hw : (u ^ 2 + u * v - a * v ^ 2) * N⁻¹ = 1 := mul_inv_cancel₀ hN
  refine ⟨AlgEquiv.ofAlgHom (fwdBasis a b u v).liftHom (bwdBasis a b u v N⁻¹ hw).liftHom ?_ ?_⟩
  · ext <;> simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, fwdBasis,
      bwdBasis] <;>
      first | ring1 | linear_combination hw
  · ext <;> simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, fwdBasis,
      bwdBasis] <;>
      first | ring1 | linear_combination hw

end OMA.S_mo_301548

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := OMA.S_mo_301548.m301_thm
