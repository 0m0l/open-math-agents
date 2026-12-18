import OMAStatements.S_mo_469066
import Mathlib

namespace OMA.MO469066

open CategoryTheory Opposite Simplicial

def tOf (x : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋0⦌)) :
    (SSet.stdSimplex ⋙ coyoneda.obj (op (SSet.stdSimplex.{0}.obj ⦋1⦌))) ⟶ coyoneda.obj (op ⦋0⦌) where
  app n := TypeCat.ofHom (fun f : SSet.stdSimplex.{0}.obj ⦋1⦌ ⟶ SSet.stdSimplex.{0}.obj n =>
    SSet.stdSimplex.objEquiv (f.app (op ⦋0⦌) x))
  naturality n n' g := by
    ext f
    rfl

end OMA.MO469066

open CategoryTheory Opposite Simplicial in
theorem OMA.solution : type_of% @OMA.S_mo_469066.main := by
  refine ⟨SSet.stdSimplex.obj ⦋1⦌, ⟨SSet.stdSimplex.obj₀Equiv.symm 0⟩,
    OMA.MO469066.tOf (SSet.stdSimplex.obj₀Equiv.symm 0),
    OMA.MO469066.tOf (SSet.stdSimplex.obj₀Equiv.symm 1), ?_⟩
  intro h
  have h0 : (OMA.MO469066.tOf (SSet.stdSimplex.obj₀Equiv.symm 0)).app ⦋1⦌ =
      (OMA.MO469066.tOf (SSet.stdSimplex.obj₀Equiv.symm 1)).app ⦋1⦌ :=
    congrArg (fun t => t.app ⦋1⦌) h
  have h1 := ConcreteCategory.congr_hom h0 (𝟙 (SSet.stdSimplex.{0}.obj ⦋1⦌))
  have h2 : SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin (1 + 1)) = SSet.stdSimplex.obj₀Equiv.{0}.symm 1 :=
    SSet.stdSimplex.objEquiv.injective h1
  have h3 := SSet.stdSimplex.obj₀Equiv.symm.injective h2
  exact absurd h3 (by decide)
