import OMAStatements.S_mo_486421
import Mathlib

-- Problem: mo-486421
-- Upstream: https://mathoverflow.net/questions/486421
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux486421

open CategoryTheory

universe u v w

theorem cart {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ Type w)
    {x y : G.Elementsᵒᵖ} (h : x ⟶ y) :
    (CategoryOfElements.π G).leftOp.IsStronglyCartesian
      ((CategoryOfElements.π G).leftOp.map h) h where
  toIsHomLift := Functor.IsHomLift.map h
  universal_property' := by
    intro a' g φ' hφ'
    have e := IsHomLift.eq_of_isHomLift (CategoryOfElements.π G).leftOp
      (g ≫ (CategoryOfElements.π G).leftOp.map h) φ'
    have e' : φ'.unop.1 = h.unop.1 ≫ g.op := by
      apply Quiver.Hom.unop_inj
      exact e.symm
    have hx : G.map g.op x.unop.2 = a'.unop.2 := by
      have h1 := φ'.unop.2
      have h2 := h.unop.2
      have h3 : G.map φ'.unop.1 = G.map h.unop.1 ≫ G.map g.op :=
        (congrArg G.map e').trans (G.map_comp _ _)
      have h4 : (G.map h.unop.1 ≫ G.map g.op) y.unop.2 = a'.unop.2 := h3 ▸ h1
      exact (congrArg (G.map g.op) h2).symm.trans h4
    refine ⟨Quiver.Hom.op (⟨g.op, hx⟩ : x.unop ⟶ a'.unop), ⟨?_, ?_⟩, ?_⟩
    · exact Functor.IsHomLift.map (p := (CategoryOfElements.π G).leftOp)
        (Quiver.Hom.op (⟨g.op, hx⟩ : x.unop ⟶ a'.unop))
    · apply Quiver.Hom.unop_inj
      apply Subtype.ext
      exact e'.symm
    · rintro χ ⟨hχ, -⟩
      have e2 := IsHomLift.eq_of_isHomLift (CategoryOfElements.π G).leftOp g χ
      apply Quiver.Hom.unop_inj
      apply Subtype.ext
      apply Quiver.Hom.unop_inj
      exact e2.symm

theorem fib {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ Type w) :
    (CategoryOfElements.π G).leftOp.IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a R f
  refine ⟨Opposite.op ⟨Opposite.op R, G.map f.op a.unop.2⟩,
    Quiver.Hom.op (⟨f.op, rfl⟩ : a.unop ⟶ ⟨Opposite.op R, G.map f.op a.unop.2⟩), ?_⟩
  exact cart G (Quiver.Hom.op (⟨f.op, rfl⟩ : a.unop ⟶ ⟨Opposite.op R, G.map f.op a.unop.2⟩))

end OMA.Aux486421

open CategoryTheory AlgebraicGeometry OMA.S_mo_486421 in
theorem OMA.solution : type_of% @OMA.S_mo_486421.main := by
  intro S X X' f Z _ F _
  exact ⟨OMA.Aux486421.fib (lifts F f), fun h => OMA.Aux486421.cart (lifts F f) h⟩
