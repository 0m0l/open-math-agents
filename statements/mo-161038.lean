import Mathlib

/-!
# Has this chain complex associated with a simplicial complex been studied before?

Source: https://mathoverflow.net/questions/161038
Credit: @bry789123-star

For a simplicial complex `K` the post takes the free abelian group `P(K)` on the simplices of
`K` and the map `I` sending a basis element `σ` to the sum of the terms `(-1)^(dim τ) τ` over
all simplices `τ` contained in `σ` (including `σ`), and calls `I` an involution.  Stated here:
`I (I x) = x` for all `x`, for an abstract simplicial complex in the standard sense (Mathlib's
`AbstractSimplicialComplex`), with `dim τ` = number of vertices of `τ` minus one.
The post's question (the homology of the 2-periodic complex `1 - I`, `1 + I`) is not stated.
-/

namespace OMA.S_mo_161038

open Classical in
/-- The map `I` on `P(K)`, the free abelian group on the simplices of `K`: the basis element
`σ` goes to the sum of `(-1)^(dim τ) τ` over all simplices `τ ⊆ σ` of `K`. -/
noncomputable def I {V : Type} (K : AbstractSimplicialComplex V) :
    (K.faces →₀ ℤ) →ₗ[ℤ] (K.faces →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun σ : K.faces =>
    ∑ τ ∈ σ.1.powerset.subtype (· ∈ K.faces), Finsupp.single τ ((-1 : ℤ) ^ (τ.1.card - 1))

theorem main : ∀ (V : Type) (K : AbstractSimplicialComplex V) (x : K.faces →₀ ℤ),
    I K (I K x) = x := by
  sorry

end OMA.S_mo_161038
