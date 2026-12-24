import OMAStatements.S_mo_335946
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_335946.Aux
open AlgebraicGeometry CategoryTheory Opposite

def transport {G H : OMA.S_mo_335946.PSh.{u}} (e : G ≅ H) (A : OMA.S_mo_335946.Chart G) :
    OMA.S_mo_335946.Chart H where
  mem S z := A.mem S (e.inv.app (op S) z)
  restrict := by
    intro S T f z hz
    have := A.restrict f hz
    rwa [← NatTrans.naturality_apply] at this

def isoOf {G H : OMA.S_mo_335946.PSh.{u}} (e : G ≅ H) (A : OMA.S_mo_335946.Chart G) :
    A.functor ≅ (transport e A).functor :=
  NatIso.ofComponents (fun S => Equiv.toIso
    { toFun := fun x => ⟨e.hom.app S x.1, by
        show A.mem _ (e.inv.app _ (e.hom.app _ x.1))
        simpa using x.2⟩
      invFun := fun y => ⟨e.inv.app S y.1, y.2⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun y => by apply Subtype.ext; simp })
    (by
      intro S T f
      ext x
      apply Subtype.ext
      change e.hom.app T (G.map f x.1) = H.map f (e.hom.app S x.1)
      rw [NatTrans.naturality_apply])

theorem aux : type_of% @OMA.S_mo_335946.main.{u} := by
  intro n k G H e A hA
  refine ⟨fun i => transport e (A i), ?_, fun i S z => Iff.rfl, fun i => ⟨isoOf e (A i), fun S x => rfl⟩⟩
  intro S z
  obtain ⟨U, hU, hiff⟩ := hA S (e.inv.app _ z)
  refine ⟨U, hU, fun i T f => ?_⟩
  show (A i).mem T (e.inv.app _ (H.map f.op z)) ↔ _
  rw [NatTrans.naturality_apply]
  exact hiff i T f

end OMA.S_mo_335946.Aux

theorem OMA.solution : type_of% @OMA.S_mo_335946.main := OMA.S_mo_335946.Aux.aux
