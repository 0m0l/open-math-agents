import Mathlib

/-!
# Relative gluing over two schemes

Source: https://mathoverflow.net/questions/440940
Credit: @samuelkahessay

The source asks for the data needed to glue W_{U,V} over two schemes
and for the connection with constructing the fiber product. Following
the relative gluing interpretation (Stacks Project, Tag 01LG), the
charts must become precisely the simultaneous inverse images of their
two opens. We give necessary and sufficient conditions.

A preorder of rectangles may use all pairs of basic opens or a smaller
family. We require common refinements only at point pairs with equal
images in Z. The transition maps form a diagram over X and Y. The
criterion tests each transition individually, without specifying extra
isomorphisms on every pairwise overlap. The glued object is a colimit.
If rectangles cover the compatible pairs, we also characterize exactly
when the resulting square is a pullback.
-/

namespace OMA.S_mo_440940

open CategoryTheory Limits AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {I : Type u} [Preorder I]

/-- The given W_{U,V}, their transition maps, and both compatible
projections. An image contained in an open means the projection factors
through that open subscheme. -/
structure Charts (f : X ⟶ Z) (g : Y ⟶ Z) (I : Type u) [Preorder I] where
  U : I → X.Opens
  V : I → Y.Opens
  D : I ⥤ Scheme.{u}
  a : D ⟶ (CategoryTheory.Functor.const I).obj X
  b : D ⟶ (CategoryTheory.Functor.const I).obj Y
  square : ∀ i, a.app i ≫ f = b.app i ≫ g
  lands : ∀ i (z : D.obj i), a.app i z ∈ U i ∧ b.app i z ∈ V i

variable (A : Charts f g I)

def Inside (i : I) (x : X) (y : Y) : Prop := x ∈ A.U i ∧ y ∈ A.V i

def Refines : Prop :=
  ∀ i j (x : X) (y : Y), f x = g y → Inside A i x y → Inside A j x y →
    ∃ k, k ≤ i ∧ k ≤ j ∧ Inside A k x y

def Covers : Prop :=
  ∀ (x : X) (y : Y), f x = g y → ∃ i, Inside A i x y

def Transition : Prop :=
  ∀ ⦃i j : I⦄ (h : i ⟶ j), IsOpenImmersion (A.D.map h) ∧
    ∀ z : A.D.obj j, z ∈ Set.range (A.D.map h) ↔ Inside A i (A.a.app j z) (A.b.app j z)

def Glued (c : Cocone A.D) (p : c.pt ⟶ X) (q : c.pt ⟶ Y) : Prop :=
  p ≫ f = q ≫ g ∧
  (∀ i, c.ι.app i ≫ p = A.a.app i ∧ c.ι.app i ≫ q = A.b.app i) ∧
  (∀ i, IsOpenImmersion (c.ι.app i) ∧
    ∀ z : c.pt, z ∈ Set.range (c.ι.app i) ↔ Inside A i (p z) (q z)) ∧
  ∀ z : c.pt, ∃ i, z ∈ Set.range (c.ι.app i)

/-- For a test scheme mapping into the indicated pair of opens over Z,
the corresponding chart represents the pair of maps uniquely. -/
def LocalProducts : Prop :=
  ∀ (i : I) (T : Scheme.{u}) (x : T ⟶ X) (y : T ⟶ Y), x ≫ f = y ≫ g →
    (∀ t : T, Inside A i (x t) (y t)) →
    ∃! l : T ⟶ A.D.obj i, l ≫ A.a.app i = x ∧ l ≫ A.b.app i = y

theorem main : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Z) (g : Y ⟶ Z)
    (I : Type u) [Preorder I] (A : Charts f g I),
    (Refines A → (Transition A ↔
      ∃ (c : Cocone A.D) (p : c.pt ⟶ X) (q : c.pt ⟶ Y), Glued A c p q ∧ Nonempty (IsColimit c))) ∧
    (Covers A → ∀ (c : Cocone A.D) (p : c.pt ⟶ X) (q : c.pt ⟶ Y),
      Glued A c p q → (IsPullback p q f g ↔ LocalProducts A)) := by
  sorry

end OMA.S_mo_440940
