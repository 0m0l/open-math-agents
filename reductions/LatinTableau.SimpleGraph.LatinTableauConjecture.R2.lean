import FormalConjectures.Paper.LatinTableau
import Mathlib

-- Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R2 of the Latin Tableau Conjecture
-- Credit: @zxcipo753

/-!
# Distinct positive row-length split for the Latin Tableau Conjecture

Partitions finite Young diagrams by the number of distinct positive row lengths:

* `H1`: at most 3 distinct positive row lengths.
* `H2`: 4 or 5 distinct positive row lengths.
* `H3`: at least 6 distinct positive row lengths.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2

/-- Young diagrams with at most three distinct positive row lengths are CDS-colourable. -/
def H1 : Prop :=
  ∀ μ : YoungDiagram,
    (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card ≤ 3 →
      μ.toSimpleGraph.CDSColorable

/-- Young diagrams with four or five distinct positive row lengths are CDS-colourable. -/
def H2 : Prop :=
  ∀ μ : YoungDiagram,
    4 ≤ (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card →
    (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card ≤ 5 →
      μ.toSimpleGraph.CDSColorable

/-- Young diagrams with at least six distinct positive row lengths are CDS-colourable. -/
def H3 : Prop :=
  ∀ μ : YoungDiagram,
    6 ≤ (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card →
      μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → H3 → type_of% @LatinTableau.SimpleGraph.LatinTableauConjecture := by
  intro h1 h2 h3 μ
  by_cases hle3 : (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card ≤ 3
  · exact h1 μ hle3
  · by_cases hle5 : (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card ≤ 5
    · exact h2 μ (by omega) hle5
    · exact h3 μ (by omega)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2
