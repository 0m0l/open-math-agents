import Mathlib

/-!
# Decomposability and reduction of a p-adic group-ring module

Source: https://mathoverflow.net/questions/110910

The question quotes the following claim. For a prime `p`, a finite group `G`, and a
`ℤ_[p][G]`-module `M`, the module `M` is (in)decomposable if and only if
`M / p^k M` is (in)decomposable over `(ℤ / p^k ℤ)[G]` for some `k ≥ 1`.
The two readings of (in)decomposable give the two equivalences below.

The reduction is written as a module over `ℤ_[p][G]` by restriction of scalars.
Its action factors through the surjective coefficient reduction to `(ℤ / p^k ℤ)[G]`, so
the submodules and their direct sum decompositions are the same over either ring.
The quoted claim places no finite generation or freeness assumption on `M`.
-/

namespace OMA.S_mo_110910

/-- A direct sum of two nonzero submodules. -/
def Decomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ U V : Submodule R M, U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V

/-- A nonzero module with no direct sum decomposition into two nonzero submodules. -/
def Indecomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ¬ Decomposable R M

/-- The image of multiplication by the integer `p^k`. -/
def pPowerSubmodule (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (p k : ℕ) : Submodule R M :=
  LinearMap.range (p ^ k • (LinearMap.id : M →ₗ[R] M))

abbrev Reduction (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (p k : ℕ) :=
  M ⧸ pPowerSubmodule R M p k

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
      (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ_[p] G) M],
      (Decomposable (MonoidAlgebra ℤ_[p] G) M ↔
        ∃ k : ℕ, 0 < k ∧ Decomposable (MonoidAlgebra ℤ_[p] G)
          (Reduction (MonoidAlgebra ℤ_[p] G) M p k)) ∧
      (Indecomposable (MonoidAlgebra ℤ_[p] G) M ↔
        ∃ k : ℕ, 0 < k ∧ Indecomposable (MonoidAlgebra ℤ_[p] G)
          (Reduction (MonoidAlgebra ℤ_[p] G) M p k)) := by
  sorry

end OMA.S_mo_110910
