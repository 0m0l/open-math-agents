import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
Source: https://mathoverflow.net/questions/297888
Credit: @Kay0k1

Change the base to presentations by generators and equations. A map
of generators is allowed exactly when it takes solutions backwards.
The graph of an algebra imposes the equation term = named evaluation.
If algebra coequalizers exist this graph embedding is reflective, hence
the new monad is idempotent (in particular KZ) with equivalent algebras.

The local enrichment is tracked explicitly. Take rel to be the order
of 2-cells on each hom in a locally preordered 2-category. We require
monotone composition, a locally monotone monad, and order-epic algebra
coequalizers. Both the graph embedding and the adjunction hom bijections
preserve and reflect 2-cells. The hypotheses also apply to discrete
hom orders. This construction concerns strict algebras in this setting,
not arbitrary non-thin hom categories or pseudoalgebra coherence.
-/

namespace OMA.S_mo_297888

open CategoryTheory CategoryTheory.Limits

universe v u
variable {C : Type u} [Category.{v} C]

structure Presentation (T : CategoryTheory.Monad C) where
  X : C
  E : C
  s : E ⟶ T.obj X
  t : E ⟶ T.obj X

variable {T : CategoryTheory.Monad C}

def Solves (P : Presentation T) (B : T.Algebra) (f : P.X ⟶ B.A) : Prop :=
  P.s ≫ T.map f ≫ B.a = P.t ≫ T.map f ≫ B.a

def graph (B : T.Algebra) : Presentation T :=
  ⟨B.A, T.obj B.A, 𝟙 _, B.a ≫ T.η.app B.A⟩

instance : Category (Presentation T) where
  Hom P Q := {f : P.X ⟶ Q.X // ∀ (B : T.Algebra) (g : Q.X ⟶ B.A),
    Solves Q B g → Solves P B (f ≫ g)}
  id P := ⟨𝟙 _, fun B g h => by rw [Category.id_comp]; exact h⟩
  comp f g := ⟨f.val ≫ g.val, fun B h hh => by
    rw [Category.assoc]; exact f.property B _ (g.property B h hh)⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

theorem main :
    ∀ (C : Type u) [Category.{v} C] (T : CategoryTheory.Monad C)
      [HasCoequalizers T.Algebra]
      (rel : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) → Prop),
      (∀ {W X Y Z : C} (a : W ⟶ X) (f g : X ⟶ Y) (b : Y ⟶ Z),
        rel f g → rel (a ≫ f ≫ b) (a ≫ g ≫ b)) →
      (∀ {X Y : C} (f g : X ⟶ Y), rel f g → rel (T.map f) (T.map g)) →
      (∀ {X Y B : T.Algebra} (s t : X ⟶ Y) (f g : coequalizer s t ⟶ B),
        rel (coequalizer.π s t ≫ f).f (coequalizer.π s t ≫ g).f → rel f.f g.f) →
      ∃ (U : T.Algebra ⥤ Presentation T) (r : Reflective U),
        (∀ B, U.obj B = graph B) ∧ IsIso r.adj.toMonad.μ ∧
        (CategoryTheory.Monad.comparison r.adj).IsEquivalence ∧
        (∀ (B D : T.Algebra) (f g : B ⟶ D),
          rel (U.map f).val (U.map g).val ↔ rel f.f g.f) ∧
        (∀ (P : Presentation T) (B : T.Algebra) (f g : r.L.obj P ⟶ B),
          rel (r.adj.homEquiv P B f).val (r.adj.homEquiv P B g).val ↔ rel f.f g.f) := by
  sorry

end OMA.S_mo_297888
