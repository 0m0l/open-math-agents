import Mathlib

/-!
Source: https://mathoverflow.net/questions/137827
Credit: @Kay0k1

Geometric point criterion for products of elliptic reductions: trivial p-torsion is equivalent to trivial p-torsion on every factor. Abstract group model; not a criterion for arbitrary abelian varieties.
-/

namespace OMA.S_mo_137827

theorem main :
  ∀ (ι : Type) (E : ι → Type) [∀ i, AddCommGroup (E i)] (p : ℕ),
    (∀ x : (i : ι) → E i, p • x = 0 → x = 0) ↔
    ∀ i (x : E i), p • x = 0 → x = 0 := by
  sorry

end OMA.S_mo_137827
