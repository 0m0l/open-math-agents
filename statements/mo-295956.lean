import Mathlib.Order.CompleteLattice.Basic

/-!
Source: https://mathoverflow.net/questions/295956
Credit: @Kay0k1

The common presentation principle in the thin case. For a family of
generators g in a complete lattice, truth-valued presheaves on their
induced preorder are downward closed predicates. The realization takes
the join of all selected generators; the nerve records which generators
lie below an object. These form an adjunction.

We characterize fully faithful nerve with left exact realization:
join density and the frame distributivity law are necessary and sufficient.
In particular taking every object as a generator presents every frame
as a left exact localization. This concerns posetal categories, not
the enriched or triangulated presentation theorems.
-/

namespace OMA.S_mo_295956

variable {I L : Type} [CompleteLattice L]

def Down (g : I → L) (P : I → Prop) :=
  ∀ i j, g i ≤ g j → P j → P i

noncomputable def realize (g : I → L) (P : I → Prop) : L :=
  ⨆ i, ⨆ (_ : P i), g i

def nerve (g : I → L) (x : L) (i : I) := g i ≤ x

def FrameLaw (L : Type) [CompleteLattice L] :=
  ∀ (x : L) (s : Set L), x ⊓ sSup s = ⨆ y ∈ s, x ⊓ y

theorem main :
    ∀ (I L : Type) [CompleteLattice L] (g : I → L),
      (∀ P x, realize g P ≤ x ↔ ∀ i, P i → nerve g x i) ∧
      (((∀ x y, (∀ i, nerve g x i → nerve g y i) → x ≤ y) ∧
        realize g (fun _ => True) = ⊤ ∧
        ∀ P Q, Down g P → Down g Q →
          realize g (fun i => P i ∧ Q i) = realize g P ⊓ realize g Q) ↔
       ((∀ x, realize g (nerve g x) = x) ∧ FrameLaw L)) := by
  sorry

end OMA.S_mo_295956
