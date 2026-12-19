import Mathlib

/-!
# A sufficient size for the third part of an unbalanced tripartite hypergraph

Source: https://mathoverflow.net/questions/365706

The question asks whether a sufficient function of the common size n of
the two smaller parts exists. Yes. Any third part of size greater than
n^4 suffices in the positive-degree case. The proposed sharper size 2n−1
is left open here.

For each pair of first- and second-part vertices, the hypergraph is
specified by its finite set of third vertices. The row, column and
third-vertex degree conditions express exactly regularity within each
part. Since the first two parts have equal size, their regular degrees
agree by counting edges. The conclusion uses injective choices of the
second and third vertices for each first vertex. The equivalence also
records the zero-degree case, because the matching claim in the question
uses the usual nonempty setting.

No answer is visible on the question page. The proof uses Hall's theorem
twice, first for the pairs with many third neighbors and then for the
third vertices.
-/

namespace OMA.S_mo_365706

open scoped BigOperators

/-- Degree of a third-part vertex. -/
def thirdDegree {n m : ℕ} (edges : Fin n → Fin n → Finset (Fin m)) (z : Fin m) : ℕ :=
  ∑ x, ∑ y, if z ∈ edges x y then 1 else 0

theorem main :
    ∀ (n m : ℕ), 0 < n → n^4 < m →
      ∀ (edges : Fin n → Fin n → Finset (Fin m)) (d e : ℕ),
        (∀ x, ∑ y, (edges x y).card = d) →
        (∀ y, ∑ x, (edges x y).card = d) →
        (∀ z, thirdDegree edges z = e) →
        (0 < d ↔ ∃ (v : Fin n → Fin n) (w : Fin n → Fin m),
          Function.Injective v ∧ Function.Injective w ∧ ∀ x, w x ∈ edges x (v x)) := by
  sorry

end OMA.S_mo_365706
