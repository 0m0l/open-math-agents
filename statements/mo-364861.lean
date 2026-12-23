import Mathlib

/-!
# Irreducible SU(n) representations of the Poincare homology sphere
Source: https://mathoverflow.net/questions/364861

The asker asks whether, for an integral homology 3-sphere `Y` and every `n`, there is always an
irreducible representation `π₁(Y) → SU(n)`, and suspects there may be a threshold beyond which
no irreducible representations exist.

The answer is no.  The Poincare homology sphere `Σ(2,3,5)` is an integral homology 3-sphere
whose fundamental group is the binary icosahedral group, with the standard presentation
`⟨a, b, c | a² = b³ = c⁵ = abc⟩` (defined below as a `PresentedGroup`).  We prove that for every
`n ≥ 8` every representation of this group into `SU(n)` is reducible: it has a nonzero proper
invariant subspace of `ℂⁿ`.  So the threshold suspected by the asker exists for `Σ(2,3,5)`.
(The sharp threshold is `7`: the irreducible representations of the binary icosahedral group
have dimensions `1, 2, 2, 3, 3, 4, 4, 5, 6`.)  The proof is Scott's inequality for the
adjoint action on matrices, combined with the lower bound `dim C(g) ≥ n² / k` for the
centralizer of a unitary `g` whose `k`-th power is scalar.
-/

namespace OMA.S_mo_364861

/-- The relators of the standard presentation `a² = b³ = c⁵ = abc` of `π₁(Σ(2,3,5))`. -/
def rels : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹,
   FreeGroup.of 1 ^ 3 * (FreeGroup.of 2 ^ 5)⁻¹,
   FreeGroup.of 2 ^ 5 * (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)⁻¹}

/-- The fundamental group of the Poincare homology sphere, `⟨a, b, c | a² = b³ = c⁵ = abc⟩`. -/
abbrev PoincareGroup : Type := PresentedGroup rels

theorem main : ∀ n : ℕ, 8 ≤ n →
    ∀ ρ : PoincareGroup →* Matrix.specialUnitaryGroup (Fin n) ℂ,
      ∃ W : Submodule ℂ (Fin n → ℂ), W ≠ ⊥ ∧ W ≠ ⊤ ∧
        ∀ g : PoincareGroup, ∀ v ∈ W, Matrix.mulVec (ρ g : Matrix (Fin n) (Fin n) ℂ) v ∈ W := by
  sorry

end OMA.S_mo_364861
