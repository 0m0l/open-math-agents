import Mathlib

/-!
# Noetherian rings whose indecomposable modules have no self-extensions

Source: https://mathoverflow.net/questions/347836

**Question 3.** Call a ring `A` extfree in case every indecomposable (finitely generated)
`A`-module `M` satisfies `Ext^i_A(M, M) = 0` for all `i > 0`. For finite dimensional algebras one
can show that being extfree implies finite global dimension and finite representation type. Is
it more generally true that noetherian rings that are extfree have finite global dimension and
are of finite representation type?

The post has no answer to this question (its Question 1 was answered negatively by the poster,
and Question 2 asks for a classification). `main` states the positive answer; a disproof is an
extfree noetherian ring of infinite global dimension or of infinite representation type.

Formalization.
* `R` is noetherian on both sides: `IsNoetherianRing R` (left) and `IsNoetherianRing Rᵐᵒᵖ`
  (right). Modules are left modules, objects of `ModuleCat R`, and `Ext` is Mathlib's
  `Abelian.Ext` in `ModuleCat R`; a vanishing `Ext` group is a subsingleton.
* `ExtFree R`: every finitely generated indecomposable module `M` has `Ext^i(M, M) = 0` for all
  `i ≥ 1`.
* Finite global dimension: there is `n` with `Ext^{n+1}(M, N) = 0` for all modules `M`, `N`.
* `RepFinite R`: there are finitely many finitely generated indecomposable modules up to
  isomorphism.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_347836

open CategoryTheory

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule R M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- Every finitely generated indecomposable module `M` has `Ext^i(M, M) = 0` for all `i ≥ 1`. -/
def ExtFree (R : Type) [Ring R] : Prop :=
  ∀ M : ModuleCat.{0} R, Module.Finite R M → IsIndecomposable R M →
    ∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext.{0} M M i)

/-- `R` has finite (left) global dimension: `Ext^{n+1}` vanishes identically for some `n`. -/
def FiniteGlobalDim (R : Type) [Ring R] : Prop :=
  ∃ n : ℕ, ∀ M N : ModuleCat.{0} R, Subsingleton (Abelian.Ext.{0} M N (n + 1))

/-- Finitely many finitely generated indecomposable modules up to isomorphism. -/
def RepFinite (R : Type) [Ring R] : Prop :=
  ∃ (n : ℕ) (X : Fin n → ModuleCat.{0} R), ∀ M : ModuleCat.{0} R, Module.Finite R M →
    IsIndecomposable R M → ∃ i, Nonempty (M ≃ₗ[R] X i)

/-- An extfree (two-sided) noetherian ring has finite global dimension and finite representation
type. -/
theorem main :
    ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ], ExtFree R →
      FiniteGlobalDim R ∧ RepFinite R := by
  sorry

end OMA.S_mo_347836
