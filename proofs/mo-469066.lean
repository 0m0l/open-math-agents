import OMAStatements.S_mo_469066

open OMA.S_mo_469066
open CategoryTheory Opposite Simplicial

namespace OMA.P_mo_469066

def X : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

def evalVertex (b : Bool) :
    (SSet.stdSimplex ⋙ coyoneda.obj (op X)) ⟶ coyoneda.obj (op ⦋0⦌) where
  app n := ↾fun f ↦ SSet.stdSimplex.objEquiv (f.app (op ⦋0⦌) b)
  naturality _ _ g := by
    rfl

def testMap : X ⟶ SSet.stdSimplex.obj ⦋1⦌ where
  app m := ↾fun b ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const m.unop ⦋1⦌ (if (show Bool from b) then 1 else 0))
  naturality _ _ g := by
    rfl

end OMA.P_mo_469066

open OMA.P_mo_469066

theorem OMA.solution : type_of% @OMA.S_mo_469066.main := by
  refine ⟨X, ⟨false⟩, evalVertex false, evalVertex true, ?_⟩
  intro h
  have he := congrArg (fun t : (SSet.stdSimplex ⋙ coyoneda.obj (op X)) ⟶
    coyoneda.obj (op ⦋0⦌) ↦ (t.app ⦋1⦌) testMap) h
  change SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 at he
  exact (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≠
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) he
