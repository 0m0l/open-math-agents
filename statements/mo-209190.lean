import Mathlib

/-!
# The rank function of a subspace arrangement is a polymatroid

Source: https://mathoverflow.net/questions/209190, the answer of score 4 (recalling a talk of
Ryan Kinser). Given a subspace arrangement `{V_i : i ∈ I}`, the answer defines the rank function
`rk : 2^I → ℤ`, `rk(A) = dim ∑_{i ∈ A} V_i`, and states that it satisfies `rk(∅) = 0`,
`rk(A) ≤ rk(B)` for `A ⊆ B`, and `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`, so that `(I, rk)`
is a polymatroid. These three properties are stated here.

Conventions: the subspaces are `Submodule K V` of a finite-dimensional vector space `V` over a
field `K`, indexed by a finite type `ι`; the sum `∑_{i ∈ A} V_i` is the supremum
`⨆ i ∈ A, V_ i` of submodules, and `dim` is `Module.finrank K`. The rank is taken in `ℤ` as in
the answer.

Credit: @yhay81

Not stated here: the open questions the answer lists (which further inequalities hold for
realizable polymatroids, and whether the cone of realizable polymatroids is polyhedral).
-/

namespace OMA.S_mo_209190

/-- The rank function of the arrangement `V_`: `rk A = dim ∑_{i ∈ A} V_i`. -/
noncomputable def rk {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (V_ : ι → Submodule K V) (A : Finset ι) : ℤ :=
  (Module.finrank K ↥(⨆ i ∈ A, V_ i) : ℤ)

/-- The rank function of a subspace arrangement satisfies the polymatroid axioms. -/
theorem main :
    ∀ (K V ι : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [Fintype ι] [DecidableEq ι] (V_ : ι → Submodule K V),
      rk V_ ∅ = 0 ∧
      (∀ A B : Finset ι, A ⊆ B → rk V_ A ≤ rk V_ B) ∧
      (∀ A B : Finset ι, rk V_ (A ∪ B) + rk V_ (A ∩ B) ≤ rk V_ A + rk V_ B) := by
  sorry

end OMA.S_mo_209190
