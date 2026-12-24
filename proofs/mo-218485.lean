import OMAStatements.S_mo_218485
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Algebra.Group.Int.Units

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_218485.main := by
  constructor
  · intro n E phi
    let d := dotProductEquiv ℤ (Fin n)
    have hphi : ⇑phi = d ∘ E.vecMul := by
      funext x
      apply LinearMap.ext
      intro y
      exact dotProduct_mulVec x E y
    rw [hphi, ← Int.isUnit_iff, ← isUnit_iff_isUnit_det]
    constructor
    · intro h
      apply vecMul_surjective_iff_isUnit.mp
      intro v
      obtain ⟨x, hx⟩ := h.2 (d v)
      exact ⟨x, d.injective hx⟩
    · intro h
      exact d.bijective.comp ⟨vecMul_injective_of_isUnit h,
        vecMul_surjective_iff_isUnit.mpr h⟩
  · intro g J
    have ht : Jᵀ = -J := by
      simp [J, fromBlocks_transpose, fromBlocks_neg]
    refine ⟨ht, ?_, ?_, ?_, ⟨dotProductEquiv ℤ (Fin g ⊕ Fin g)⟩⟩
    · intro x
      have h : dotProduct x (J.mulVec x) = -dotProduct x (J.mulVec x) := by
        calc
          _ = dotProduct (Jᵀ.mulVec x) x := by rw [mulVec_transpose, dotProduct_mulVec]
          _ = _ := by rw [ht, neg_mulVec, neg_dotProduct, dotProduct_comm]
      omega
    · rw [← fromBlocks_one (l := Fin g) (m := Fin g) (α := ℤ)]
      simp [J, fromBlocks_multiply, fromBlocks_neg, -fromBlocks_one]
    · let U : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 1 0 1
      let L : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (-1) 1
      have hf : J = U * L * U := by
        simp [U, L, J, fromBlocks_multiply]
      rw [hf, det_mul, det_mul]
      simp [U, L, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
