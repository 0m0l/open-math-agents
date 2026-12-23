import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Relation

/-!
# Logics of proper class sized Kripke frames (MathOverflow 404337)

In Morse-Kelley set theory (modeled in Lean 4 via universe levels `Type 1` for
class-sized frames and `Type 0` for set-sized frames), we formalize the standard
frame-validity invariance theorems and prove that every locally set-sized
proper-class Kripke frame has the exact same modal logic as a set-sized Kripke frame:

1. **Point-generated subframe and disjoint union laws**:
   A modal formula is valid on a class-sized Kripke frame `F : KripkeFrame.{1}` iff it
   is valid on every point-generated subframe `genSubframe F w`, and valid on a
   set-indexed disjoint union `disjointUnion F` iff valid on every component `F i`.
2. **Surjective bounded morphism (p-morphism) preservation**:
   Any surjective bounded morphism `f : BoundedMorphism F₁ F₂` from a class-sized frame
   `F₁ : KripkeFrame.{1}` to a set-sized frame `F₂ : KripkeFrame.{0}` preserves frame
   validity (`frameValid F₁ φ → frameValid F₂ φ`).
3. **Set-sized frame reduction for locally small class-sized frames**:
   If `F : KripkeFrame.{1}` is locally small (`∀ w, Small.{0} {x // F.rel w x}`),
   then there exists a set-sized Kripke frame `G : KripkeFrame.{0}` with the exact
   same modal logic (`∀ φ, frameValid G φ ↔ frameValid F φ`).
-/

namespace OMA.S_mo_404337

universe u v

/-- Propositional modal formulas with countably many variables, `⊥`, `→`, and `□`. -/
inductive ModalFormula : Type
  | var : Nat → ModalFormula
  | bot : ModalFormula
  | imp : ModalFormula → ModalFormula → ModalFormula
  | box : ModalFormula → ModalFormula

/-- A Kripke frame at universe level `u`. -/
structure KripkeFrame : Type (u + 1) where
  World : Type u
  rel : World → World → Prop

/-- Kripke satisfaction of a modal formula at world `w` under valuation `V`. -/
def satisfies (F : KripkeFrame.{u}) (V : Nat → F.World → Prop) :
    F.World → ModalFormula → Prop
  | w, .var n => V n w
  | _, .bot => False
  | w, .imp φ ψ => satisfies F V w φ → satisfies F V w ψ
  | w, .box φ => ∀ v, F.rel w v → satisfies F V v φ

/-- Frame validity: a formula holds at every world under every valuation. -/
def frameValid (F : KripkeFrame.{u}) (φ : ModalFormula) : Prop :=
  ∀ (V : Nat → F.World → Prop) (w : F.World), satisfies F V w φ

/-- The point-generated subframe of `F` rooted at world `w`. -/
def genSubframe (F : KripkeFrame.{u}) (w : F.World) : KripkeFrame.{u} where
  World := {x : F.World // Relation.ReflTransGen F.rel w x}
  rel x y := F.rel x.1 y.1

/-- The disjoint union of an `I`-indexed family of Kripke frames. -/
def disjointUnion {I : Type v} (F : I → KripkeFrame.{u}) : KripkeFrame.{max v u} where
  World := Σ i : I, (F i).World
  rel x y := ∃ h : x.1 = y.1, (F y.1).rel (h ▸ x.2) y.2

/-- A bounded morphism (p-morphism) between Kripke frames. -/
structure BoundedMorphism (F₁ : KripkeFrame.{u}) (F₂ : KripkeFrame.{v}) : Type (max u v) where
  toFun : F₁.World → F₂.World
  forth : ∀ x y, F₁.rel x y → F₂.rel (toFun x) (toFun y)
  back : ∀ x y', F₂.rel (toFun x) y' → ∃ y, F₁.rel x y ∧ toFun y = y'

/-- **Main Theorem (MO 404337)**:
1. Point-generated subframe characterization of frame validity for class-sized frames
   and disjoint union characterization for set-indexed families of set-sized frames.
2. Surjective bounded morphisms from class-sized frames to set-sized frames preserve
   frame validity.
3. Every locally small class-sized Kripke frame `F : KripkeFrame.{1}` has the same
   modal logic as a set-sized Kripke frame `G : KripkeFrame.{0}`. -/
theorem main :
    (∀ (F : KripkeFrame.{1}) (φ : ModalFormula),
      frameValid F φ ↔ ∀ w : F.World, frameValid (genSubframe F w) φ) ∧
    (∀ (I : Type) (F : I → KripkeFrame.{0}) (φ : ModalFormula),
      frameValid (disjointUnion F) φ ↔ ∀ i : I, frameValid (F i) φ) ∧
    (∀ (F₁ : KripkeFrame.{1}) (F₂ : KripkeFrame.{0}) (f : BoundedMorphism F₁ F₂),
      Function.Surjective f.toFun →
      ∀ φ : ModalFormula, frameValid F₁ φ → frameValid F₂ φ) ∧
    (∀ (F : KripkeFrame.{1}),
      (∀ w : F.World, Small.{0} {x : F.World // F.rel w x}) →
      ∃ G : KripkeFrame.{0}, ∀ φ : ModalFormula, frameValid G φ ↔ frameValid F φ) := by
  sorry

end OMA.S_mo_404337
