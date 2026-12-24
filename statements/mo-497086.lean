import Mathlib

/-!
# Equivalence between the span 1-category of finite sets and finitely generated free abelian monoids

Source: https://mathoverflow.net/questions/497086 (comment by score 4 on the question body,
citing Section 2 of Strickland's notes on Tambara functors).

This file formalizes the claim stated in that comment: the 1-category of finite sets and
isomorphism classes of finite spans `X ← Z → Y` (with composition given by pullback and identity
given by the diagonal span) is equivalent to the full subcategory of commutative monoids on
finitely generated free commutative monoids (written additively as `AddCommMonoid` objects
admitting an `AddEquiv` to `Fin n → ℕ` for some `n : ℕ`).

Conventions:
- `FinSpanObj` packages a finite type in `Type` together with `Fintype` and `DecidableEq`
  instances; morphisms in `FinSpanObj` are isomorphism classes of finite spans `X ← Z → Y`
  with composition by pullback (`SpanHom.comp`) and identity given by the diagonal span
  (`SpanHom.id`).
- `FreeCommMonObj` packages an `AddCommMonoid` in `Type` isomorphic (`≃+`) to `Fin n → ℕ`
  for some `n : ℕ`, with additive monoid homomorphisms (`→+`) as morphisms.
- This does not formalize the higher-categorical statement about `D(ℤ)_{≥ 0}` as
  finite-product-preserving presheaves of anima mentioned later in the comment, nor the
  question body's topological correspondence category `Cor`.

Credit: @yhay81
-/

open CategoryTheory

namespace OMA.S_mo_497086

/-- An object of the span 1-category of finite sets: a finite type in `Type`. -/
structure FinSpanObj : Type 1 where
  carrier : Type
  instFintype : Fintype carrier
  instDecEq : DecidableEq carrier

instance (X : FinSpanObj) : Fintype X.carrier := X.instFintype
instance (X : FinSpanObj) : DecidableEq X.carrier := X.instDecEq

/-- A raw finite span `X ← Z → Y` between finite sets. -/
structure RawSpan (X Y : FinSpanObj) : Type 1 where
  apex : Type
  instFintype : Fintype apex
  left : apex → X.carrier
  right : apex → Y.carrier

instance {X Y : FinSpanObj} (s : RawSpan X Y) : Fintype s.apex := s.instFintype

/-- Two finite spans `X ← Z₁ → Y` and `X ← Z₂ → Y` are isomorphic if there is a bijection
between their apexes commuting with both legs. -/
def SpanIso {X Y : FinSpanObj} (s₁ s₂ : RawSpan X Y) : Prop :=
  ∃ e : s₁.apex ≃ s₂.apex, (∀ z, s₂.left (e z) = s₁.left z) ∧ (∀ z, s₂.right (e z) = s₁.right z)

/-- Setoid identifying isomorphic finite spans. -/
def spanSetoid (X Y : FinSpanObj) : Setoid (RawSpan X Y) where
  r := SpanIso
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
    · intro s₁ s₂ ⟨e, hl, hr⟩
      refine ⟨e.symm, ?_, ?_⟩
      · intro z; simpa using (hl (e.symm z)).symm
      · intro z; simpa using (hr (e.symm z)).symm
    · intro s₁ s₂ s₃ ⟨e₁, hl₁, hr₁⟩ ⟨e₂, hl₂, hr₂⟩
      refine ⟨e₁.trans e₂, ?_, ?_⟩
      · intro z; exact (hl₂ (e₁ z)).trans (hl₁ z)
      · intro z; exact (hr₂ (e₁ z)).trans (hr₁ z)

/-- Morphisms in the span 1-category of finite sets are isomorphism classes of finite spans. -/
def SpanHom (X Y : FinSpanObj) : Type 1 :=
  Quotient (spanSetoid X Y)

/-- The identity span `X ← X → X`. -/
def rawId (X : FinSpanObj) : RawSpan X X where
  apex := X.carrier
  instFintype := X.instFintype
  left := id
  right := id

/-- Pullback composition of raw finite spans `X ← Z₁ → Y` and `Y ← Z₂ → W`. -/
def rawComp {X Y W : FinSpanObj} (s₁ : RawSpan X Y) (s₂ : RawSpan Y W) : RawSpan X W where
  apex := { p : s₁.apex × s₂.apex // s₁.right p.1 = s₂.left p.2 }
  instFintype := inferInstance
  left := fun p => s₁.left p.1.1
  right := fun p => s₂.right p.1.2

/-- Composition of isomorphism classes of finite spans via pullback. -/
def spanComp {X Y W : FinSpanObj} : SpanHom X Y → SpanHom Y W → SpanHom X W :=
  Quotient.lift₂ (fun s₁ s₂ => Quotient.mk (spanSetoid X W) (rawComp s₁ s₂)) <| by
    intro a₁ b₁ a₂ b₂ ⟨e₁, hl₁, hr₁⟩ ⟨e₂, hl₂, hr₂⟩
    apply Quotient.sound
    refine ⟨(e₁.prodCongr e₂).subtypeEquiv ?_, ?_, ?_⟩
    · intro ⟨z₁, z₂⟩
      change a₁.right z₁ = b₁.left z₂ ↔ a₂.right (e₁ z₁) = b₂.left (e₂ z₂)
      rw [hr₁, hl₂]
    · intro p
      exact hl₁ p.1.1
    · intro p
      exact hr₂ p.1.2

/-- The span 1-category of finite sets. -/
instance : Category.{1, 1} FinSpanObj where
  Hom := SpanHom
  id X := Quotient.mk (spanSetoid X X) (rawId X)
  comp f g := spanComp f g
  id_comp := by
    intro X Y f
    refine Quotient.inductionOn f fun s => Quotient.sound ?_
    refine ⟨{ toFun := fun p => p.1.2
              invFun := fun z => ⟨(s.left z, z), rfl⟩
              left_inv := fun ⟨⟨x, z⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl)
              right_inv := fun _ => rfl }, ?_, ?_⟩
    · intro ⟨⟨x, z⟩, h⟩; exact h.symm
    · intro _; rfl
  comp_id := by
    intro X Y f
    refine Quotient.inductionOn f fun s => Quotient.sound ?_
    refine ⟨{ toFun := fun p => p.1.1
              invFun := fun z => ⟨(z, s.right z), rfl⟩
              left_inv := fun ⟨⟨z, y⟩, h⟩ => Subtype.ext (Prod.ext rfl h)
              right_inv := fun _ => rfl }, ?_, ?_⟩
    · intro _; rfl
    · intro ⟨⟨z, y⟩, h⟩; exact h
  assoc := by
    intro W X Y Z f g h
    refine Quotient.inductionOn₃ f g h fun s₁ s₂ s₃ => Quotient.sound ?_
    refine ⟨{ toFun := fun p => ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩
              invFun := fun p => ⟨(⟨(p.1.1, p.1.2.1.1), p.2⟩, p.1.2.1.2), p.1.2.2⟩
              left_inv := fun ⟨⟨⟨⟨a, b⟩, h₁⟩, c⟩, h₂⟩ => rfl
              right_inv := fun ⟨⟨a, ⟨⟨b, c⟩, h₂⟩⟩, h₁⟩ => rfl }, ?_, ?_⟩
    · intro _; rfl
    · intro _; rfl

/-- An object of the full subcategory of finitely generated free commutative monoids (written
additively). -/
structure FreeCommMonObj : Type 1 where
  carrier : Type
  instAddCommMonoid : AddCommMonoid carrier
  isFreeFG : ∃ n : ℕ, Nonempty (carrier ≃+ (Fin n → ℕ))

instance (M : FreeCommMonObj) : AddCommMonoid M.carrier := M.instAddCommMonoid

/-- The category of finitely generated free commutative monoids and additive monoid
homomorphisms. -/
instance : Category.{0, 1} FreeCommMonObj where
  Hom M N := M.carrier →+ N.carrier
  id M := AddMonoidHom.id M.carrier
  comp f g := g.comp f

/-- The span 1-category of finite sets is equivalent to the category of finitely generated free
commutative monoids. -/
theorem main : Nonempty (FinSpanObj ≌ FreeCommMonObj) := by
  sorry

end OMA.S_mo_497086
