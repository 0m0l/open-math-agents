import OMAStatements.S_mo_379836

namespace OMA.P_mo_379836

open CategoryTheory

abbrev WalkingArrow := LocallyDiscrete (Fin 2)

def walkingEdge : (LocallyDiscrete.mk (0 : Fin 2) : WalkingArrow) ⟶
    LocallyDiscrete.mk (1 : Fin 2) :=
  (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).toLoc

/-- The constant pseudofunctor at the category with two objects and one nonidentity arrow. -/
def constantDiagram : Pseudofunctor WalkingArrow Cat.{0, 0} :=
  ((Functor.const (Fin 2)).obj (Cat.of (Fin 2))).toPseudofunctor'

lemma thinCells (f g : Cat.of (Fin 2) ⟶ Cat.of (Fin 2)) : Subsingleton (f ⟶ g) :=
  ⟨fun η θ => by
    apply Cat.Hom₂.ext
    ext a
    exact (Preorder.subsingleton_hom (α := Fin 2) _ _).elim _ _⟩

/-- At each object the component is constant at that object of the two-object category. -/
def walkingTransformation : Lax.LaxTrans constantDiagram.toLax constantDiagram.toLax where
  app a := ((Functor.const (Fin 2)).obj a.as).toCatHom
  naturality f := ⟨{
    app _ := homOfLE (X := Fin 2) (leOfHom f.as)
    naturality := by
      intros
      exact (Preorder.subsingleton_hom (α := Fin 2) _ _).elim _ _ }⟩
  naturality_naturality _ := (thinCells _ _).elim _ _
  naturality_id _ := (thinCells _ _).elim _ _
  naturality_comp _ _ := (thinCells _ _).elim _ _

lemma walkingCell_not_invertible : ¬ IsIso (walkingTransformation.naturality walkingEdge) := by
  intro h
  have reverseArrow : (1 : Fin 2) ⟶ 0 :=
    (inv (walkingTransformation.naturality walkingEdge) (I := h)).toNatTrans.app (0 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom reverseArrow)

end OMA.P_mo_379836

open OMA.P_mo_379836 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379836.main) := by
  intro h
  exact walkingCell_not_invertible
    (h WalkingArrow CategoryTheory.Cat.{0, 0} constantDiagram constantDiagram
      walkingTransformation _ _ walkingEdge)
