import OMAStatements.S_mo_361770

-- Credit: @bigdegenenergy

namespace OMA.R_mo_361770_R1

open OMA.S_mo_361770 (Mat IsCCP IsNuclear IsExact)

/-- Finite coordinate algebras embed in the corresponding full matrix algebras,
which are nuclear. The target matrix size is fixed by the coordinate model. -/
def H1 : Prop :=
  ∀ n : ℕ, IsNuclear (Mat n) ∧
    ∃ d : (Fin n → ℂ) →⋆ₐ[ℂ] Mat n, Function.Injective d

/-- The remaining exact algebras: those with no finite complex coordinate model. -/
def H2 : Prop :=
  ∀ (A : Type) [CStarAlgebra A], IsExact A →
    (¬ ∃ n : ℕ, Nonempty (A ≃⋆ₐ[ℂ] (Fin n → ℂ))) →
    ∃ (B : Type) (_ : CStarAlgebra B), IsNuclear B ∧
      ∃ ι : A →⋆ₐ[ℂ] B, Function.Injective ι

/-- The matrix stage is exactly the original algebra, so two c.c.p. identity
maps give zero approximation error. The embedding is the diagonal representation. -/
theorem finiteCoordinateCase : H1 := by
  intro n
  have hid : IsCCP (ContinuousLinearMap.id ℂ (Mat n)) := by
    refine ⟨ContinuousLinearMap.norm_id_le, ?_⟩
    intro m Y
    refine ⟨Y, ?_⟩
    apply Matrix.ext
    intro i j
    rfl
  constructor
  · intro F ε hε
    refine ⟨n, ContinuousLinearMap.id ℂ (Mat n), ContinuousLinearMap.id ℂ (Mat n),
      hid, hid, ?_⟩
    intro a ha
    simpa only [ContinuousLinearMap.id_apply, id_eq, sub_self, norm_zero] using hε
  · let d : (Fin n → ℂ) →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      ⟨Matrix.diagonalAlgHom ℂ, fun a => by
        change Matrix.diagonal (star a) = (Matrix.diagonal a).conjTranspose
        exact (Matrix.diagonal_conjTranspose a).symm⟩
    let e : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Mat n := Matrix.toEuclideanCLM
    refine ⟨e.toStarAlgHom.comp d, ?_⟩
    intro a b hab
    apply Matrix.diagonal_injective
    apply e.injective
    exact hab

theorem main : H1 → H2 → type_of% @OMA.S_mo_361770.main := by
  intro h₁ h₂ A instA hA
  classical
  by_cases h : ∃ n : ℕ, Nonempty (A ≃⋆ₐ[ℂ] (Fin n → ℂ))
  · obtain ⟨n, ⟨e⟩⟩ := h
    obtain ⟨hn, d, hd⟩ := h₁ n
    exact ⟨Mat n, inferInstance, hn, d.comp e.toStarAlgHom, hd.comp e.injective⟩
  · exact h₂ A hA h

end OMA.R_mo_361770_R1
