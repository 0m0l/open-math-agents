import OMAStatements.S_mo_336687

/-!
Source: https://mathoverflow.net/questions/336687
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the classical projective duality that the Radon transform sheafifies,
in the exactly computable case of a smooth quadric; no derived categories. For
an invertible symmetric matrix A over a field, the tangent hyperplane to the
quadric x.Ax = 0 at x has coordinates A x. We prove that the set of tangent
hyperplanes is exactly the quadric of the inverse matrix (the discriminant
hypersurface of hyperplane sections), with unique tangency point, and that
taking the dual twice returns the original quadric.
-/

open OMA.S_mo_336687
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_336687.main := by
  intro K _ n A _ hA
  have e1 : ∀ v : Fin n → K, A⁻¹ *ᵥ (A *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  have e2 : ∀ v : Fin n → K, A *ᵥ (A⁻¹ *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · intro ξ
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [e1, dotProduct_comm]
      exact hx
    · intro h
      refine ⟨A⁻¹ *ᵥ ξ, ?_, (e2 ξ).symm⟩
      rw [e2, dotProduct_comm]
      exact h
  · intro x y h
    rw [← e1 x, ← e1 y, h]
  · intro x
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      rw [e2, dotProduct_comm]
      exact hξ
    · intro h
      refine ⟨A *ᵥ x, ?_, (e1 x).symm⟩
      rw [e1, dotProduct_comm]
      exact h
