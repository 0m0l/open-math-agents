import Mathlib

/-!
MathOverflow 70901
Source: https://mathoverflow.net/questions/70901/fiber-sequences-in-proper-model-categories
Credit: @asieke

For a pointed proper model category `C`, a fiber sequence (after Hovey) is a diagram `X ⟶ Y ⟶ Z`
in `Ho C` with a map `φ : X ⨯ Ω Z ⟶ X` which is isomorphic to the diagram and the action coming
from a fibration of fibrant objects.  The question: is `φ` determined up to equivalence of fiber
sequences by `X ⟶ Y ⟶ Z`, for arbitrary `Z` (not only for fibrant `Z`)?
-/

open CategoryTheory Limits HomotopicalAlgebra

universe v u

namespace OMA.S_mo_70901

/-- A model category is proper if weak equivalences are stable under pushout along cofibrations
and under pullback along fibrations. -/
class IsProper (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  left {A B A' B' : C} (i : A ⟶ B) (w : A ⟶ A') (w' : B ⟶ B') (i' : A' ⟶ B')
    (sq : IsPushout i w w' i') [Cofibration i] [WeakEquivalence w] : WeakEquivalence w'
  right {E B E' B' : C} (w' : E' ⟶ E) (p' : E' ⟶ B') (p : E ⟶ B) (w : B' ⟶ B)
    (sq : IsPullback w' p' p w) [Fibration p] [WeakEquivalence w] : WeakEquivalence w'

/-- The homotopy category `Ho C`: the localization at the weak equivalences. -/
abbrev Ho (C : Type u) [Category.{v} C] [ModelCategory C] := (weakEquivalences C).Localization

/-- The localization functor `C ⥤ Ho C`. -/
abbrev toHo (C : Type u) [Category.{v} C] [ModelCategory C] : C ⥤ Ho C := (weakEquivalences C).Q

variable (C : Type u) [Category.{v} C] [ModelCategory C] [HasZeroObject C] [HasZeroMorphisms C]

/-- The loop functor `Ω` on `Ho C` (Quillen). On a fibrant object `B` it is computed, for every
good path object `P` of `B`, as the fiber of `P ⟶ B ⨯ B` over the base point; on a morphism
between fibrant objects it is computed by any map of path objects
(compatible with constant paths and with both endpoints). -/
structure LoopFunctor where
  /-- the functor on the homotopy category -/
  Ω : Ho C ⥤ Ho C
  /-- computation on fibrant objects -/
  iso {B : C} [IsFibrant B] (P : PathObject B) [P.IsGood] :
    (toHo C).obj (kernel P.p) ≅ Ω.obj ((toHo C).obj B)
  /-- computation on morphisms between fibrant objects -/
  naturality {B B' : C} [IsFibrant B] [IsFibrant B'] (P : PathObject B) [P.IsGood]
    (P' : PathObject B') [P'.IsGood] (g : B ⟶ B') (k : P.P ⟶ P'.P)
    (_ : P.ι ≫ k = g ≫ P'.ι) (_ : k ≫ P'.p₀ = P.p₀ ≫ g) (_ : k ≫ P'.p₁ = P.p₁ ≫ g)
    (l : kernel P.p ⟶ kernel P'.p) (_ : l ≫ kernel.ι P'.p = kernel.ι P.p ≫ k) :
    (toHo C).map l ≫ (iso P').hom = (iso P).hom ≫ Ω.map ((toHo C).map g)

variable {C}
variable [HasBinaryProducts (Ho C)] (Λ : LoopFunctor C)

/-- `ψ : F ⨯ Ω B ⟶ F` is the action associated with a fibration `p : E ⟶ B` of fibrant objects
with point-set fiber `F = kernel p` (Hovey, 6.2).  For a cofibrant `A`, a map `u : A ⟶ F` and a
loop `h : A ⟶ Ω B`, one represents `h` by a left homotopy `H = K ≫ P.p₁` from `0` to `0`
(`K` contracts `h` to the constant loop through paths starting at the base point),
lifts `H` to `α` starting at `u`, and the value of the action is the end `w` of `α`. -/
def IsFiberAction {E B : C} [IsFibrant E] [IsFibrant B] (p : E ⟶ B) [Fibration p]
    (ψ : (toHo C).obj (kernel p) ⨯ Λ.Ω.obj ((toHo C).obj B) ⟶ (toHo C).obj (kernel p)) : Prop :=
  ∀ (P : PathObject B) [P.IsGood] (A : C) [IsCofibrant A] (I : Cylinder A) [I.IsGood]
    (u w : A ⟶ kernel p) (h : A ⟶ kernel P.p) (K : I.I ⟶ P.P) (α : I.I ⟶ E),
    I.i₀ ≫ K = 0 → I.i₁ ≫ K = h ≫ kernel.ι P.p → K ≫ P.p₀ = 0 →
    α ≫ p = K ≫ P.p₁ → I.i₀ ≫ α = u ≫ kernel.ι p → I.i₁ ≫ α = w ≫ kernel.ι p →
    prod.lift ((toHo C).map u) ((toHo C).map h ≫ (Λ.iso P).hom) ≫ ψ = (toHo C).map w

/-- Diagrams (1) and (2): `(a, b, c)` is an isomorphism from `(X ⟶ Y ⟶ Z, φ)` to
`(X' ⟶ Y' ⟶ Z', φ')` in `Ho C`. -/
structure IsEquivalence {X Y Z X' Y' Z' : Ho C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (φ : X ⨯ Λ.Ω.obj Z ⟶ X)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (φ' : X' ⨯ Λ.Ω.obj Z' ⟶ X')
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') : Prop where
  comm₁ : f ≫ b.hom = a.hom ≫ f'
  comm₂ : g ≫ c.hom = b.hom ≫ g'
  comm_action : φ ≫ a.hom = prod.map a.hom (Λ.Ω.map c.hom) ≫ φ'

/-- Two diagrams with action in `Ho C` are equivalent. -/
def AreEquivalent {X Y Z X' Y' Z' : Ho C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (φ : X ⨯ Λ.Ω.obj Z ⟶ X)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (φ' : X' ⨯ Λ.Ω.obj Z' ⟶ X') : Prop :=
  ∃ (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'), IsEquivalence Λ f g φ f' g' φ' a b c

/-- `(X ⟶ Y ⟶ Z, φ)` is a fiber sequence: it is equivalent to the sequence
`F ⟶ E ⟶ B` with its action, for some fibration `p : E ⟶ B` of fibrant objects. -/
def IsFiberSequence {X Y Z : Ho C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (φ : X ⨯ Λ.Ω.obj Z ⟶ X) : Prop :=
  ∃ (E B : C) (_ : IsFibrant E) (_ : IsFibrant B) (p : E ⟶ B) (_ : Fibration p)
    (ψ : (toHo C).obj (kernel p) ⨯ Λ.Ω.obj ((toHo C).obj B) ⟶ (toHo C).obj (kernel p)),
    IsFiberAction Λ p ψ ∧
      AreEquivalent Λ f g φ ((toHo C).map (kernel.ι p)) ((toHo C).map p) ψ

/-- In a pointed proper model category, for every diagram `X ⟶ Y ⟶ Z` in `Ho C`
(with no fibrancy assumption), any two fiber sequences on this diagram are equivalent. -/
theorem main : ∀ [IsProper C] {X Y Z : Ho C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (φ φ' : X ⨯ Λ.Ω.obj Z ⟶ X)
    (h : IsFiberSequence Λ f g φ) (h' : IsFiberSequence Λ f g φ'),
    AreEquivalent Λ f g φ f g φ' := by
  sorry

end OMA.S_mo_70901
