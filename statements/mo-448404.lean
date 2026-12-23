import Mathlib

/-!
# Modern proof of a theorem of Dickson on finite representation type

Source: https://mathoverflow.net/questions/448404

The question states the following version of Dickson's Theorem 3.1 (Trans. Amer. Math. Soc. 135
(1969), 127-141) over an arbitrary field `K`:

Let `A` be a finite-dimensional algebra over a field `K`. Assume there is a finite-dimensional
indecomposable left `A`-module `M` with isomorphic indecomposable submodules `C, C'` with
`C ∩ C' = 0` such that `Ext^1_A(M, C) = 0` and, for every endomorphism `ψ` of `M`,
`ψ(C) ∩ ψ(C') = 0` and if `ψ` is nilpotent then `ψ(C) = 0 = ψ(C')`. Then `A` has infinite
representation type.

Note: as stated over an arbitrary field `K` (with the condition `ψ(C) ∩ ψ(C') = 0` rather than
requiring `K` algebraically closed or a stronger endomorphism condition), this statement is
false.
-/

namespace OMA.S_mo_448404

/-- A left `A`-module `M` is indecomposable if it is nontrivial and has no nontrivial direct sum
decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- Yoneda vanishing `Ext^1_A(M, C) = 0`: every short exact sequence `0 → C → E → M → 0` of left
`A`-modules splits. -/
def Ext1Vanishes (A : Type) [Ring A] (M C : Type) [AddCommGroup M] [Module A M]
    [AddCommGroup C] [Module A C] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module A E] (i : C →ₗ[A] E) (p : E →ₗ[A] M),
    Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
    ∃ s : M →ₗ[A] E, p.comp s = LinearMap.id

/-- A finite-dimensional `K`-algebra `A` has finite representation type if there are finitely many
finite-dimensional left `A`-modules such that every finite-dimensional indecomposable left
`A`-module is isomorphic to one of them. -/
def HasFiniteRepType (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ (n : ℕ) (S : Fin n → Type) (_ : ∀ i, AddCommGroup (S i))
    (_ : ∀ i, Module K (S i)) (_ : ∀ i, Module A (S i))
    (_ : ∀ i, IsScalarTower K A (S i)) (_ : ∀ i, FiniteDimensional K (S i)),
    ∀ (N : Type) [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]
      [FiniteDimensional K N],
      IsIndecomposable A N → ∃ i : Fin n, Nonempty (N ≃ₗ[A] S i)

/-- Dickson's Theorem 3.1 as stated in the question over an arbitrary field `K`. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
      (M : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
      [FiniteDimensional K M] (C C' : Submodule A M),
      IsIndecomposable A M →
      IsIndecomposable A C →
      IsIndecomposable A C' →
      Nonempty (C ≃ₗ[A] C') →
      C ⊓ C' = ⊥ →
      Ext1Vanishes A M C →
      (∀ ψ : Module.End A M,
        Submodule.map ψ C ⊓ Submodule.map ψ C' = ⊥ ∧
        (IsNilpotent ψ → Submodule.map ψ C = ⊥ ∧ Submodule.map ψ C' = ⊥)) →
      ¬ HasFiniteRepType K A := by
  sorry

end OMA.S_mo_448404
