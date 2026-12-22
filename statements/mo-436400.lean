import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
MO 436400: completion along the chosen point, in the framed sense.
On a test ring A take C = BG(A), D = BG(A_red), F reduction, x the
trivial torsor on the reduction. The homotopy pullback along x consists
of a torsor together with an isomorphism from its reduction to x.
All arrows in D are invertible, so this is exactly the costructured
arrow category below. Forgetting the framing gives the canonical map p.

We compute the entire homotopy fiber over any torsor P, including nontrivial
torsors. It is discrete up to equivalence, indexed by the trivializations
of P on the reduction. In particular over the trivial torsor it gives
G(A_red); e.g. for the additive group over an infinite field this is
infinite already at the ground field, ruling out finiteness in general.
This construction differs from completing along a residual gerbe.
-/

open CategoryTheory

namespace OMA.S_mo_436400

variable {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D]

abbrev projection (F : C ⥤ D) (x : D) := CostructuredArrow.proj F x

abbrev Lift (F : C ⥤ D) (x : D) (P : C) := StructuredArrow P (projection F x)

def frame {F : C ⥤ D} {x : D} {P : C} (a : Lift F x P) : F.obj P ⟶ x :=
  F.map a.hom ≫ a.right.hom

theorem main : ∀ (C D : Type) [Groupoid.{0} C] [Groupoid.{0} D]
    (F : C ⥤ D) (x : D) (P : C),
    Function.Surjective (frame : Lift F x P → (F.obj P ⟶ x)) ∧
    ∀ a b : Lift F x P, frame a = frame b ↔ ∃! f : a.right.left ⟶ b.right.left,
       a.hom ≫ f = b.hom ∧ F.map f ≫ b.right.hom = a.right.hom := by
  sorry

end OMA.S_mo_436400
