import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Smallest polyomino realizing all contacts among 23 colors

Source: https://oeis.org/A278299 (Alec Jones and Peter Kagey)
Catalogue: https://lefttosolve.com/p/smallest-polyomino-with-all-colour-contacts
Credit: @EugeneDraitsev

The proposed exact answer is 139. Cells are identified with their bottom-left
integer corners. Only a common unit side counts. The values of the coloring
outside the polyomino are irrelevant. We allow adjacent equal colors.
-/
namespace OMA.S_smallest_polyomino_with_all_colour_contacts

abbrev Cell := ℤ × ℤ

def Forward (u v : Cell) : Prop :=
  v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)

def Adj (u v : Cell) : Prop := Forward u v ∨ Forward v u

def Connected (P : Finset Cell) : Prop :=
  P.Nonempty ∧ ∀ u ∈ P, ∀ v ∈ P,
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ Adj x y) u v

def Realizes (P : Finset Cell) (c : Cell → Fin 23) : Prop :=
  ∀ i j : Fin 23, i < j → ∃ u ∈ P, ∃ v ∈ P, Adj u v ∧ c u = i ∧ c v = j

theorem main : (∃ (P : Finset Cell) (c : Cell → Fin 23),
    P.card = 139 ∧ Connected P ∧ Realizes P c) ∧
    ∀ (P : Finset Cell) (c : Cell → Fin 23), Connected P → Realizes P c →
      139 ≤ P.card := by
  sorry

end OMA.S_smallest_polyomino_with_all_colour_contacts
