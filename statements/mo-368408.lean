import Mathlib

/-!
# Galois representation absolutely irreducible after restricting to open subgroup of finite index

Let E and F be finite extensions of Q_p, and let phi : Gal(Ebar/E) -> GL_n(F) be an
absolutely irreducible continuous representation. Assume that the restriction of phi to
every open subgroup of finite index is irreducible. Must the restriction of phi to every
open subgroup of finite index be absolutely irreducible?

Source: https://mathoverflow.net/questions/368408
-/

namespace OMA.S_mo_368408

/-- A matrix representation G -> GL_n(K) is irreducible if n > 0 and K^n has no proper nonzero
G-invariant K-subspace. -/
def IsIrreducibleRep {G K : Type*} [Group G] [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  0 < n ∧
  ∀ W : Submodule K (Fin n → K),
    (∀ g : G, ∀ v ∈ W, (ρ g : Matrix (Fin n) (Fin n) K).mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- A matrix representation G -> GL_n(F) is absolutely irreducible if its base change to
AlgebraicClosure F is irreducible. -/
def IsAbsolutelyIrreducibleRep {G F : Type*} [Group G] [Field F] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) F) : Prop :=
  IsIrreducibleRep
    ((Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F))).comp ρ)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (E F : Type) [Field E] [Algebra ℚ_[p] E] [Module.Finite ℚ_[p] E]
      [Field F] [Algebra ℚ_[p] F] [Module.Finite ℚ_[p] F]
      [TopologicalSpace F] [IsModuleTopology ℚ_[p] F]
      (n : ℕ)
      (φ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →*
        Matrix.GeneralLinearGroup (Fin n) F),
      Continuous φ →
      IsAbsolutelyIrreducibleRep φ →
      (∀ U : Subgroup (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E),
        IsOpen (U : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) →
        U.FiniteIndex →
        IsIrreducibleRep (φ.comp U.subtype)) →
      ∀ U : Subgroup (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E),
        IsOpen (U : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) →
        U.FiniteIndex →
        IsAbsolutelyIrreducibleRep (φ.comp U.subtype) := by
  sorry

end OMA.S_mo_368408
