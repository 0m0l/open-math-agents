import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Length

/-!
# Generalization of the second Brauer-Thrall conjecture for arbitrary Artin algebras

Source: https://mathoverflow.net/questions/397869

The second Brauer-Thrall conjecture (proved by Bautista and Nazarova-Roiter for
finite-dimensional algebras over an infinite field) states that if such an algebra
has infinitely many pairwise non-isomorphic finitely generated indecomposable
modules, then there are infinitely many natural numbers `n` for each of which there
exist infinitely many pairwise non-isomorphic indecomposable modules of length `n`.

The question asks whether requiring an arbitrary Artin algebra `A` (a ring that is
finitely generated as a module over a commutative Artinian ring `R`) to have
infinite cardinality is enough for this conclusion to hold.
-/

namespace OMA.S_mo_397869

/-- A module `M` over a ring `A` is indecomposable if it is nontrivial and admits
no nontrivial direct sum decomposition into complementary submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- An infinite family of pairwise non-isomorphic finitely generated indecomposable
`A`-modules. -/
def HasInfinitelyManyIndecomposables (A : Type) [Ring A] : Prop :=
  ∃ (M : ℕ → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module A (M i)),
    (∀ i, Module.Finite A (M i)) ∧
    (∀ i, IsIndecomposable A (M i)) ∧
    (∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j))

/-- There exist infinitely many pairwise non-isomorphic indecomposable `A`-modules
of finite length `n`. -/
def HasInfinitelyManyIndecomposablesOfLength (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ (M : ℕ → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module A (M i)),
    (∀ i, Module.length A (M i) = n) ∧
    (∀ i, IsIndecomposable A (M i)) ∧
    (∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j))

/-- Does the second Brauer-Thrall conclusion hold for every infinite Artin algebra
`A` of infinite representation type? -/
theorem main :
    ∀ (R A : Type) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
      [Module.Finite R A] [Infinite A],
      HasInfinitelyManyIndecomposables A →
      Set.Infinite {n : ℕ | HasInfinitelyManyIndecomposablesOfLength A n} := by
  sorry

end OMA.S_mo_397869
