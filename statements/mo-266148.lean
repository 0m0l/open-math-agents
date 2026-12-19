import Mathlib

/-!
# Existence of “splitting objects” and algebraic closures (Q1)

Source: https://mathoverflow.net/questions/266148/existence-of-splitting-objects-and-algebraic-closures
Credit: @kent234535

The independent Q1 asks for conditions under which splitting objects yield an
algebraic closure. The ambient category here is the category of extensions of
a fixed object X. Closed targets are the extensions whose every point splits.
The hypotheses use a directed diagram of splitting objects for points of X,
finite sets of maps from each stage to a closed target, and eventual splitting
of every point lifted from the underlying set of the colimit.

For fields the stages are splitting fields of monic polynomials over the base,
indexed by divisibility inside an algebraic closure. Their maps into a closed
field are finite because the roots have finitely many possible images. Each
polynomial over a stage has coefficients algebraic over the base, and its
finitely many roots are likewise algebraic over the base, so a later stage
splits it. Another example is torsion-free abelian groups with embeddings:
a point (n, a) with n > 0 asks for divisibility by n, the underlying point
functor records both the integer and an element a, and the stage is (1/n)A in the rational
hull of A, and the directed union is the divisible hull.
-/

namespace OMA.S_mo_266148

open CategoryTheory CategoryTheory.Limits

universe u v w z

def GaloisAmong {D : Type u} [Category.{v} D] (P : D → Prop) (A : D) : Prop :=
  (∀ B, P B → Nonempty (A ⟶ B)) ∧
  ∀ B, P B → ∀ f g : A ⟶ B, ∃ σ : A ≅ A, σ.hom ≫ f = g

variable {C : Type u} [Category.{v} C] {X : C} (U : C ⥤ Type w)

def splitsAt (S : ∀ Y : C, U.obj Y → Prop) (x : U.obj X) (A : Under X) : Prop :=
  S A.right (U.map A.hom x)

def closed (S : ∀ Y : C, U.obj Y → Prop) (A : Under X) : Prop :=
  ∀ y : U.obj A.right, S A.right y

theorem main : ∀ {J : Type z} [Preorder J] [IsDirectedOrder J]
    (S : ∀ Y : C, U.obj Y → Prop) (points : J → U.obj X)
    (F : J ⥤ Under X) (c : Cocone F) (hc : IsColimit c)
    (mono : ∀ (A B : Under X) (f : A ⟶ B), Mono f)
    (stable : ∀ (A B : C) (f : A ⟶ B) y, S A y → S B (U.map f y))
    (stages : ∀ i, splitsAt U S (points i) (F.obj i) ∧
      GaloisAmong (splitsAt U S (points i)) (F.obj i))
    (finiteMaps : ∀ i B, closed U S B → Finite (F.obj i ⟶ B))
    (lift : ∀ y : U.obj c.pt.right, ∃ (i : J) (a : U.obj (F.obj i).right),
      U.map (c.ι.app i).right a = y)
    (eventual : ∀ (i : J) (a : U.obj (F.obj i).right), ∃ (j : J) (f : i ⟶ j),
      S (F.obj j).right (U.map (F.map f).right a)),
    closed U S c.pt ∧ GaloisAmong (closed U S) c.pt := by
  sorry

end OMA.S_mo_266148
