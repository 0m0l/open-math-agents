import Mathlib

/-!
# Representing a small allegory in a tabular allegory?

Source: https://mathoverflow.net/questions/146493
Credit: @bufoproover

Does every small allegory A, in the sense of Freyd and Scedrov or Johnstone, admit
a fully faithful representation in a tabular allegory B? The source is especially
interested in the case where A and B are locally complete and distributive. In that
case the source describes taking B to be the systemic completion of a small
allegory and reformulates the question as asking for a fully faithful
representation of A in the allegory of relations of a topos T.

The source also asks: if Q is an involutive unital quantale whose underlying
poset is a frame and which satisfies the modular law, must there be a topos T
and an object X of T such that Q is the quantale of all relations on X?
The statement records the affirmative conjectures.

Composition is written in diagrammatic order: r ≫ s means first r, then s,
and quantale multiplication uses the same order. Write r° for converse.
The modular law is `(r ≫ s) ⊓ t ≤ (r ⊓ (t ≫ s°)) ≫ s`.
A map f satisfies `𝟙 ≤ f ≫ f°` and `f° ≫ f ≤ 𝟙` at the respective
objects. A tabulation of r from X to Y consists of maps f and g from a
common object W to X and Y, with `f° ≫ g = r` and
`(f ≫ f°) ⊓ (g ≫ g°) = 𝟙 W`. Tabularity means that every arrow has
such a tabulation. A fully faithful representation is a functor preserving
binary meets and converse and inducing bijections on all hom-sets. Local
completeness and distributivity mean that the hom-posets are frames and
composition preserves arbitrary joins in each variable, including empty joins.

A topos here is an elementary topos. A relation from X to Y is a subobject of
X × Y, ordered by subobject inclusion. The identity is the diagonal, converse
interchanges the factors, and composition takes the image of the map to the
outer product from the pullback over the middle object. In the quantale
formulation the representation is an order isomorphism onto the entire
subobject poset of X × X, preserving composition, identity and converse;
the order isomorphism also preserves all joins. In each formulation the source
is in an arbitrary universe u and the target category has objects and hom-types
in universe u + 1.
-/

namespace OMA.S_mo_146493

open CategoryTheory CategoryTheory.Limits

abbrev HomMeets (A : Type*) [Category A] :=
  ∀ X Y : A, SemilatticeInf (X ⟶ Y)

abbrev Converse (A : Type*) [Category A] :=
  ∀ X Y : A, (X ⟶ Y) → (Y ⟶ X)

variable {A : Type*} [Category A] {B : Type*} [Category B]

def homMeet (m : HomMeets A) {X Y : A} (r s : X ⟶ Y) : X ⟶ Y :=
  letI := m X Y
  r ⊓ s

def homLE (m : HomMeets A) {X Y : A} (r s : X ⟶ Y) : Prop :=
  letI := m X Y
  r ≤ s

def IsAllegory (m : HomMeets A) (c : Converse A) : Prop :=
  (∀ (X Y : A) (r : X ⟶ Y), c Y X (c X Y r) = r) ∧
  (∀ X : A, c X X (𝟙 X) = 𝟙 X) ∧
  (∀ (X Y Z : A) (r : X ⟶ Y) (s : Y ⟶ Z),
    c X Z (r ≫ s) = c Y Z s ≫ c X Y r) ∧
  (∀ (X Y : A) (r s : X ⟶ Y),
    homLE m r s → homLE m (c X Y r) (c X Y s)) ∧
  (∀ (X Y Z : A) (r r' : X ⟶ Y) (s s' : Y ⟶ Z),
    homLE m r r' → homLE m s s' → homLE m (r ≫ s) (r' ≫ s')) ∧
  (∀ (X Y Z : A) (r : X ⟶ Y) (s : Y ⟶ Z) (t : X ⟶ Z),
    homLE m (homMeet m (r ≫ s) t) (homMeet m r (t ≫ c Y Z s) ≫ s))

def IsAllegoryMap (m : HomMeets A) (c : Converse A) {X Y : A} (f : X ⟶ Y) : Prop :=
  homLE m (𝟙 X) (f ≫ c X Y f) ∧ homLE m (c X Y f ≫ f) (𝟙 Y)

def IsTabular (m : HomMeets A) (c : Converse A) : Prop :=
  ∀ (X Y : A) (r : X ⟶ Y),
    ∃ (W : A) (f : W ⟶ X) (g : W ⟶ Y),
      IsAllegoryMap m c f ∧ IsAllegoryMap m c g ∧
      c W X f ≫ g = r ∧ homMeet m (f ≫ c W X f) (g ≫ c W Y g) = 𝟙 W

def LocallyCompleteDistributive (m : HomMeets A) : Prop :=
  ∃ L : ∀ X Y : A, Order.Frame (X ⟶ Y),
    (∀ (X Y : A) (r s : X ⟶ Y),
      homLE m r s ↔ (letI := L X Y; r ≤ s)) ∧
    (∀ X Y Z : A,
      letI := L X Y
      letI := L Y Z
      letI := L X Z
      (∀ (r : X ⟶ Y) (S : Set (Y ⟶ Z)),
        r ≫ sSup S = sSup (Set.image (fun s => r ≫ s) S)) ∧
      (∀ (R : Set (X ⟶ Y)) (s : Y ⟶ Z),
        sSup R ≫ s = sSup (Set.image (fun r => r ≫ s) R)))

def IsFullyFaithfulRepresentation (m : HomMeets A) (c : Converse A)
    (n : HomMeets B) (d : Converse B) (F : A ⥤ B) : Prop :=
  F.Full ∧ F.Faithful ∧
  (∀ (X Y : A) (r s : X ⟶ Y),
    F.map (homMeet m r s) = homMeet n (F.map r) (F.map s)) ∧
  (∀ (X Y : A) (r : X ⟶ Y),
    F.map (c X Y r) = d (F.obj X) (F.obj Y) (F.map r))

def HasTabularRepresentation.{u} {C : Type u} [SmallCategory C]
    (m : HomMeets C) (c : Converse C) (requireComplete : Prop) : Prop :=
  ∃ (D : Type (u + 1)) (catD : Category.{u + 1} D),
    letI := catD
    ∃ (n : HomMeets D) (d : Converse D) (F : C ⥤ D),
      IsAllegory n d ∧ IsTabular n d ∧
      (requireComplete → LocallyCompleteDistributive n) ∧
      IsFullyFaithfulRepresentation m c n d F

def IsElementaryTopos (T : Type*) [Category T] [HasFiniteLimits T] : Prop :=
  HasSubobjectClassifier T ∧
    ∃ M : CartesianMonoidalCategory T,
      letI := M
      Nonempty (MonoidalClosed T)

abbrev InternalRel {T : Type*} [Category T] [HasFiniteLimits T] (X Y : T) :=
  Subobject (X ⨯ Y)

noncomputable def relId {T : Type*} [Category T] [HasFiniteLimits T]
    [HasImages T] (X : T) : InternalRel X X :=
  imageSubobject (prod.lift (𝟙 X) (𝟙 X))

noncomputable def relConverse {T : Type*} [Category T] [HasFiniteLimits T]
    {X Y : T} (r : InternalRel X Y) : InternalRel Y X :=
  let swap : Y ⨯ X ⟶ X ⨯ Y := prod.lift prod.snd prod.fst
  (Subobject.pullback swap).obj r

noncomputable def relComp {T : Type*} [Category T] [HasFiniteLimits T]
    [HasImages T] {X Y Z : T} (r : InternalRel X Y) (s : InternalRel Y Z) :
    InternalRel X Z :=
  let r₁ := Subobject.arrow r ≫ (prod.fst : X ⨯ Y ⟶ X)
  let r₂ := Subobject.arrow r ≫ (prod.snd : X ⨯ Y ⟶ Y)
  let s₁ := Subobject.arrow s ≫ (prod.fst : Y ⨯ Z ⟶ Y)
  let s₂ := Subobject.arrow s ≫ (prod.snd : Y ⨯ Z ⟶ Z)
  imageSubobject (prod.lift (pullback.fst r₂ s₁ ≫ r₁) (pullback.snd r₂ s₁ ≫ s₂))

def HasToposRepresentation.{u} {C : Type u} [SmallCategory C]
    (m : HomMeets C) (c : Converse C) : Prop :=
  ∃ (T : Type (u + 1)) (catT : Category.{u + 1} T),
    letI := catT
    ∃ (limT : HasFiniteLimits T) (imgT : HasImages T),
      letI := limT
      letI := imgT
      IsElementaryTopos T ∧
      ∃ (G : C → T) (h : ∀ X Y : C, (X ⟶ Y) → InternalRel (G X) (G Y)),
        (∀ X Y : C, Function.Bijective (h X Y)) ∧
        (∀ X : C, h X X (𝟙 X) = relId (G X)) ∧
        (∀ (X Y Z : C) (r : X ⟶ Y) (s : Y ⟶ Z),
          h X Z (r ≫ s) = relComp (h X Y r) (h Y Z s)) ∧
        (∀ (X Y : C) (r s : X ⟶ Y),
          h X Y (homMeet m r s) = h X Y r ⊓ h X Y s) ∧
        (∀ (X Y : C) (r : X ⟶ Y),
          h Y X (c X Y r) = relConverse (h X Y r))

def HasQuantaleToposRepresentation.{u} (Q : Type u)
    [PartialOrder Q] [Monoid Q] [Star Q] : Prop :=
  ∃ (T : Type (u + 1)) (catT : Category.{u + 1} T),
    letI := catT
    ∃ (limT : HasFiniteLimits T) (imgT : HasImages T),
      letI := limT
      letI := imgT
      IsElementaryTopos T ∧
      ∃ (X : T) (e : Q ≃o InternalRel X X),
        e 1 = relId X ∧
        (∀ r s : Q, e (r * s) = relComp (e r) (e s)) ∧
        (∀ r : Q, e (star r) = relConverse (e r))

theorem main :
    (∀ (C : Type*) [SmallCategory C] (m : HomMeets C) (c : Converse C),
      IsAllegory m c →
        HasTabularRepresentation m c False ∧
        (LocallyCompleteDistributive m →
          HasTabularRepresentation m c True ∧ HasToposRepresentation m c)) ∧
    (∀ (Q : Type*) [Order.Frame Q] [Monoid Q] [IsQuantale Q] [StarMul Q],
      Monotone (star : Q → Q) →
      (∀ r s t : Q, (r * s) ⊓ t ≤ (r ⊓ (t * star s)) * s) →
      HasQuantaleToposRepresentation Q) := by
  sorry

end OMA.S_mo_146493
