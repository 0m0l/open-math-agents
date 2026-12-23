import OMAStatements.S_mo_496795

namespace OMA.P_mo_496795

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

private lemma main_proof : type_of% @OMA.S_mo_496795.main.{u} := by
  intro X n k
  refine ⟨{
    obj := fun m =>
      { g | ∃ f : Δ[n] ⊗ SSet.stdSimplex.obj m.unop ⟶ X,
          (SSet.horn n k).ι ▷ SSet.stdSimplex.obj m.unop ≫ f =
            uncurry (SSet.yonedaEquiv.symm g) }
    map := fun {m₁ m₂} φ g hg => by
      rcases hg with ⟨f, hf⟩
      refine ⟨(Δ[n] ◁ SSet.stdSimplex.map φ.unop) ≫ f, ?_⟩
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, hf,
        ← uncurry_natural_left, SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]
  }, fun m h => ?_⟩
  change (∃ f : Δ[n] ⊗ SSet.stdSimplex.obj m ⟶ X,
    (SSet.horn n k).ι ▷ SSet.stdSimplex.obj m ≫ f =
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry h)))) ↔ _
  simp

end OMA.P_mo_496795

theorem OMA.solution : type_of% @OMA.S_mo_496795.main :=
  OMA.P_mo_496795.main_proof
