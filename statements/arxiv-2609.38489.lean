import Mathlib

/-! Fedor Karpelevitch, *Certified exact bounds for adaptive quantitative group testing
with two defectives* (arXiv:2609.38489, Section 3.4). The paper constructs a strategy
for 328 items and asks whether this population size is maximal for eleven tests. -/

namespace OMA.S_arxiv_2609_38489

/-- The candidates are the still-possible unordered defective pairs. One adaptive
test chooses a set of items and returns how many of the two defectives it contains.
A budget of zero suffices exactly when at most one candidate remains. -/
def searchable (n : ℕ) : ℕ → Finset (Finset (Fin n)) → Prop
  | 0, candidates => candidates.card ≤ 1
  | k + 1, candidates =>
    ∃ test : Finset (Fin n), ∀ a : Fin 3,
      searchable n k (candidates.filter (fun pair => (pair ∩ test).card = a.val))

/-- The maximality question in its positive direction: is 328 the largest
population for which eleven adaptive tests always identify the defective pair? -/
theorem main :
    IsGreatest {n : ℕ | searchable n 11 ((Finset.univ : Finset (Fin n)).powersetCard 2)} 328 := by
  sorry

end OMA.S_arxiv_2609_38489
