import OMAStatements.S_arxiv_2609_36133

/-!
# Reduction of `arxiv-2609.36133`

For an open bounded plane set `G` of area `1`, the target asserts three independent facts about the slicing value:

1. `slicingValue G ≤ slicingValue unitDisc` — **maximality of the disc**: no such `G` beats the unit disc.
2. `slicingValue unitDisc = ENNReal.ofReal (2 / (3 * sqrt π) * (1 + log 4))` — the disc's slicing value has an **explicit
   closed form**, so the sharp constant is known.
3. `(slicingValue G = slicingValue unitDisc ↔ IsDisc G)` — **equality characterisation**: `G` attains the maximum exactly
   when it *is* a disc.

These are independent in kind: (1) is an inequality, (2) an evaluation of a constant, and (3) an if-and-only-if
characterising the extremisers. (1) alone does not say whether equality is attainable; (3) does not give the value; and
(2) supplies the constant without relating it to `G`. Together they are the full solution of the extremal problem, but each
piece is separately attackable and separately useful. The shared hypotheses are repeated in each `H` (the file lint allows
only the `H` definitions).
-/

namespace OMA.R_arxiv_2609_36133_R1

open Set MeasureTheory

open OMA.S_arxiv_2609_36133

/-- The disc is maximal. -/
def H1 : Prop :=
  ∀ G : Set Plane, IsOpen G → Bornology.IsBounded G → volume G = 1 →
    slicingValue G ≤ slicingValue unitDisc

/-- The disc's slicing value is explicit. -/
def H2 : Prop :=
  ∀ G : Set Plane, IsOpen G → Bornology.IsBounded G → volume G = 1 →
    slicingValue unitDisc = ENNReal.ofReal (2 / (3 * Real.sqrt Real.pi) * (1 + Real.log 4))

/-- Equality holds exactly for discs. -/
def H3 : Prop :=
  ∀ G : Set Plane, IsOpen G → Bornology.IsBounded G → volume G = 1 →
    (slicingValue G = slicingValue unitDisc ↔ IsDisc G)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_36133.main := by
  intro h1 h2 h3 G hG hb hv
  exact ⟨h1 G hG hb hv, h2 G hG hb hv, h3 G hG hb hv⟩

end OMA.R_arxiv_2609_36133_R1
