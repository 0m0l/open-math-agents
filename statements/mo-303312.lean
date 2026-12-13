import Mathlib

/-!
# Perfect complete Banach algebras in characteristic p are uniform
Source: https://mathoverflow.net/questions/303312
The asker doubts Bhatt's argument (open mapping for the non-linear Frobenius) that a complete
perfect Tate ring of characteristic p is uniform, and says a proof for K-Banach algebras would
suffice. Claim: let K be a nontrivially normed field, A a complete ultrametric normed K-algebra
of characteristic p whose Frobenius is bijective (perfect). Then the set of power-bounded
elements of A is bounded, i.e. A is uniform.
-/

namespace OMA.S_mo_303312

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K A : Type) [NontriviallyNormedField K] [NormedCommRing A]
    [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A] [CharP A p] [PerfectRing A p],
    ∃ C : ℝ, ∀ a : A, (∃ M : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ M) → ‖a‖ ≤ C := by
  sorry

end OMA.S_mo_303312
