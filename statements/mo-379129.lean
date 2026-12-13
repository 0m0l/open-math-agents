import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# The coarse-space mapping property after a gerbe

Source: https://mathoverflow.net/questions/379129/do-gerbes-induce-surjections-on-etale-fundamental-groups

We address the explicit coarse-space universal property question. On a site,
precomposing with a gerbe is a bijection on maps to any sheaf of sets.
The restriction maps and comparison maps are induced from the original
pseudofunctors and the original morphism of stacks.
-/

universe u v

namespace OMA.S_mo_379129

open CategoryTheory CategoryTheory.Bicategory Opposite

variable {C : Type u} [Category.{v} C]

abbrev StackDiagram (C : Type u) [Category.{v} C] :=
  LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v, max u v}

abbrev Fiber (F : StackDiagram C) (U : Cᵒᵖ) := F.obj (LocallyDiscrete.mk U)

abbrev restrict (F : StackDiagram C) {U V : Cᵒᵖ} (i : U ⟶ V) :=
  (F.map i.toLoc).toFunctor

abbrev applyStackMap {F G : StackDiagram C} (η : F.StrongTrans G) (U : Cᵒᵖ) :=
  (η.app (LocallyDiscrete.mk U)).toFunctor

/-- The comparison from first restricting and then applying the stack map. -/
abbrev restrictComparison {F G : StackDiagram C} (η : F.StrongTrans G)
    {U V : Cᵒᵖ} (i : U ⟶ V) (x : Fiber F U) :=
  (Cat.Hom.toNatIso (η.naturality i.toLoc)).app x

/-- Isomorphism classes of the objects of each fibre, with the restriction
maps induced by the actual restriction functors of the pseudofunctor. -/
def classes (F : StackDiagram C) : Cᵒᵖ ⥤ Type (max u v) where
  obj U := isomorphismClasses.obj (Fiber F U)
  map i := isomorphismClasses.map (F.map i.toLoc)
  map_id U := by
    rw [← isomorphismClasses.map_id]
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    exact Quotient.sound ⟨(Cat.Hom.toNatIso (F.mapId (LocallyDiscrete.mk U))).app x⟩
  map_comp i j := by
    rw [← isomorphismClasses.map_comp]
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    exact Quotient.sound ⟨(Cat.Hom.toNatIso (F.mapComp i.toLoc j.toLoc)).app x⟩

/-- The natural map on isomorphism classes induced by a morphism of stacks. -/
def classesMap {F G : StackDiagram C} (η : F.StrongTrans G) : classes F ⟶ classes G where
  app U := isomorphismClasses.map (η.app (LocallyDiscrete.mk U))
  naturality U V i := by
    change isomorphismClasses.map (F.map i.toLoc) ≫ isomorphismClasses.map (η.app (.mk V)) =
      isomorphismClasses.map (η.app (.mk U)) ≫ isomorphismClasses.map (G.map i.toLoc)
    rw [← isomorphismClasses.map_comp, ← isomorphismClasses.map_comp]
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    exact Quotient.sound ⟨restrictComparison η i x⟩

/-- The two local lifting clauses of the gerbe definition, using covering
sieves. The second clause lifts the specified target isomorphism after
conjugating by the restriction comparisons. -/
def GerbeMorphism (J : GrothendieckTopology C) {F G : StackDiagram C}
    (η : F.StrongTrans G) : Prop :=
  (∀ (U : C) (y : Fiber G (op U)), ∃ R : Sieve U, R ∈ J U ∧
    ∀ {V : C} (i : V ⟶ U), R i →
      ∃ x : Fiber F (op V),
        Nonempty ((applyStackMap η (op V)).obj x ≅ (restrict G i.op).obj y)) ∧
  (∀ (U : C) (x y : Fiber F (op U))
    (e : (applyStackMap η (op U)).obj x ≅ (applyStackMap η (op U)).obj y),
    ∃ R : Sieve U, R ∈ J U ∧ ∀ {V : C} (i : V ⟶ U), R i →
      ∃ a : (restrict F i.op).obj x ≅ (restrict F i.op).obj y,
        (applyStackMap η (op V)).mapIso a =
          restrictComparison η i.op x ≪≫ (restrict G i.op).mapIso e ≪≫
            (restrictComparison η i.op y).symm)

/-- A sheaf of sets viewed as a diagram of discrete groupoids. -/
def discreteDiagram (P : Cᵒᵖ ⥤ Type (max u v)) : StackDiagram C :=
  (P ⋙ typeToCat).toPseudofunctor'

theorem main :
    ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F G : StackDiagram C)
    [∀ U : Cᵒᵖ, IsGroupoid (Fiber F U)] [∀ U : Cᵒᵖ, IsGroupoid (Fiber G U)]
    (η : F.StrongTrans G), GerbeMorphism J η →
    (∀ Z : Sheaf J (Type (max u v)),
      Function.Bijective (fun t : G.StrongTrans (discreteDiagram Z.obj) => η.vcomp t)) ∧
    (∀ Z : Sheaf J (Type (max u v)),
      Function.Bijective (fun t : classes G ⟶ Z.obj => classesMap η ≫ t)) ∧
    (∀ (Y Z : Sheaf J (Type (max u v))) (p : classes G ⟶ Y.obj),
      Function.Bijective (fun t : Y ⟶ Z => p ≫ t.hom) →
      Function.Bijective (fun t : Y ⟶ Z => (classesMap η ≫ p) ≫ t.hom)) := by
  sorry

end OMA.S_mo_379129
