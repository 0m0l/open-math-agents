import Mathlib

/-! Source: https://mathoverflow.net/questions/151399 -/

namespace OMA.S_mo_151399

open MvPolynomial

/-- The possible nonempty edges of a simple hypergraph on labelled vertices. -/
def possibleEdges (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.erase ∅

/-- The incidence vector of one edge. -/
noncomputable def incidence {n : ℕ} (e : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ e then 1 else 0

/-- The count of labelled non-uniform regular hypergraphs is a coefficient of an explicit product. -/
theorem main : ∀ (n r : ℕ),
    ((possibleEdges n).powerset.filter fun H =>
      ∀ v : Fin n, (H.filter fun e => v ∈ e).card = r).card =
      coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => r))
        (∏ e ∈ possibleEdges n, (monomial (incidence e) 1 + 1 : MvPolynomial (Fin n) ℕ)) := by sorry

end OMA.S_mo_151399
