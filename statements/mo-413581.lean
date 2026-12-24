import Mathlib

/-!
# Quotients of the braid algebra by a polynomial relation need not be finite
Source: https://mathoverflow.net/questions/413581

Coxeter: the quotient of the braid group `B_n` by `σ_i^k = 1` is finite only if `1/n + 1/k > 1/2`.
The asker expects that the mere "any braid simplifies to a combination of finitely many basis braids" survives
when the relation `σ_i^k = 1` is replaced by an arbitrary polynomial relation of degree `k` in `σ_i`.
We show that this expectation fails: for `n = 3` strands (generators `σ₁, σ₂` with
`σ₁σ₂σ₁ = σ₂σ₁σ₂`) and the degree 6 polynomial relation `σ_i^6 = 1` (the boundary case `1/3 + 1/6 = 1/2`
of Coxeter's inequality), the quotient algebra `k[B_3]/(σ_i^6 - 1)` is infinite dimensional over every field `k`,
so braids cannot be simplified to a finite basis. (The algebra is the monoid algebra of the group presented
by the braid relation and `σ_i^6 = 1`.)
-/

namespace OMA.S_mo_413581

/-- The generators `σ₁, σ₂` of `B_3`, as elements of the free group on two letters, with the braid relation
`σ₁σ₂σ₁ = σ₂σ₁σ₂` and the polynomial relations `σ_i^6 = 1`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹,
   FreeGroup.of 0 ^ 6, FreeGroup.of 1 ^ 6}

theorem main : ∀ (k : Type) [Field k],
    ¬ Module.Finite k (MonoidAlgebra k (PresentedGroup rels)) := by
  sorry

end OMA.S_mo_413581
