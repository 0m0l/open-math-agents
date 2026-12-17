import Mathlib

/-!
# A bijection for tableaux inside a rectangle

Piotr Śniady's MathOverflow question 270482 asks for a bijective proof of the
fixed-shape identity with Greta Panova. The factors below use the tableau and
subset interpretations in the question. The parameter `p` is the number of
cells of the chosen diagram.

Source: https://mathoverflow.net/questions/270482
Preprint: https://arxiv.org/abs/1705.07604v1
-/

namespace OMA.S_mo_270482

/-- The cells of a rectangle with `m` rows and `n` columns. -/
def rectangle (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).product (Finset.range n)

/-- Semistandard tableaux on an alphabet of size `k`, with entries indexed
from zero as in Mathlib. The bound applies to cells of the diagram. -/
def BoundedTableau (shape : YoungDiagram) (k : ℕ) :=
  {t : SemistandardYoungTableau shape // ∀ c ∈ shape.cells, t c.1 c.2 < k}

/-- A standard filling of a straight or skew shape uses every label once and
increases along rows and down columns. Both comparisons are made inside the
given set of cells. -/
def StandardTableau (cells : Finset (ℕ × ℕ)) :=
  {t : (↥cells ≃ Fin cells.card) //
    (∀ a b : ↥cells, a.val.1 = b.val.1 → a.val.2 < b.val.2 → t a < t b) ∧
    (∀ a b : ↥cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → t a < t b)}

/-- For each shape in the rectangle, the desired bijection relates the two
bounded semistandard tableaux and a rectangular standard tableau to a subset
of the rectangle and standard tableaux of the shape and its skew complement. -/
theorem main :
    ∀ (m n : ℕ), 0 < m → 0 < n → ∀ shape : YoungDiagram,
      shape.cells ⊆ rectangle m n →
      Nonempty
        ((BoundedTableau shape m × BoundedTableau shape.transpose n ×
            StandardTableau (rectangle m n)) ≃
          (↥((rectangle m n).powersetCard shape.card) × StandardTableau shape.cells ×
            StandardTableau (rectangle m n \ shape.cells))) := by
  sorry

end OMA.S_mo_270482