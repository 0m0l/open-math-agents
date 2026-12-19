import Mathlib

/-!
# A bound on the number of loops of `End_A(M)` over representation-finite algebras

Source: https://mathoverflow.net/questions/336977

**Question.** Let `A` be a representation-finite finite dimensional algebra and `M` an
indecomposable `A`-module, so that `End_A(M)` is a local algebra. Is there a bound on the number
of loops of (the quiver of) `End_A(M)`? The poster found an example with 3 loops and would be
surprised to see more than 3.

The post has no answer on this point. `main` states the positive answer: there is a constant `N`
such that `End_A(M)` has at most `N` loops for every representation-finite algebra `A` and every
indecomposable `A`-module `M`. A disproof is a family of such pairs `(A, M)` with unboundedly
many loops. The other questions of the post (which algebras occur as `End_A(M)`, the case of
finite global dimension) are not part of `main`.

Formalization.
* `A` is a finite dimensional algebra over an algebraically closed field `K` (the setting of
  quivers). Modules are left modules, objects of `ModuleCat A`. `RepFinite A` says that there are
  finitely many finitely generated indecomposable `A`-modules up to isomorphism.
* `M` is finitely generated and indecomposable, and `B = Module.End A M`. As `B` is a local
  finite dimensional `K`-algebra with `B / J ≅ K` (`J` its Jacobson radical), its number of loops
  is `dim_K (J / J²)`, which by Nakayama's lemma is the least number of generators of `J` as a left
  ideal. So `End_A(M)` has at most `N` loops exactly when `Ring.jacobson B` is spanned, as a left
  ideal, by `N` elements (some of them may be zero).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_336977

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- Finitely many finitely generated indecomposable modules up to isomorphism. -/
def RepFinite (A : Type) [Ring A] : Prop :=
  ∃ (n : ℕ) (X : Fin n → ModuleCat.{0} A), ∀ M : ModuleCat.{0} A, Module.Finite A M →
    IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] X i)

/-- There is a uniform bound `N` such that, for every representation-finite finite dimensional
algebra `A` over an algebraically closed field and every indecomposable `A`-module `M`, the
Jacobson radical of `End_A(M)` is generated as a left ideal by `N` elements, i.e. `End_A(M)` has
at most `N` loops. -/
theorem main :
    ∃ N : ℕ, ∀ (K A : Type) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
      [FiniteDimensional K A], RepFinite A →
        ∀ M : ModuleCat.{0} A, Module.Finite A M → IsIndecomposable A M →
          ∃ x : Fin N → Module.End A M,
            Submodule.span (Module.End A M) (Set.range x) = Ring.jacobson (Module.End A M) := by
  sorry

end OMA.S_mo_336977
