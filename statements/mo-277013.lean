import Mathlib

/-!
# Which Nakayama permutations occur for connected finite dimensional Hopf algebras?

Source: https://mathoverflow.net/questions/277013

**Question.** Let `A` be a connected finite dimensional Hopf algebra. Then `A` is selfinjective,
so there is a permutation `π` of the simple modules with `soc(Pᵢ) ≅ top(P_{π(i)})` for the
indecomposable projective `A`-modules `Pᵢ` (the Nakayama permutation). Can any permutation appear
as the permutation associated to such a Hopf algebra (and if yes, is there an explicit example)?

The post has no answer; the comments only record restrictions such as `(π τ)² = id` for the
duality `τ` on simple modules, which does not rule out any permutation type. `main` states the
positive answer: for every `n ≥ 1` and every permutation `σ` of `{1, …, n}` there are a field `K`
and a connected finite dimensional Hopf algebra over `K` with exactly `n` simple modules whose
Nakayama permutation is `σ` for a suitable labelling. A disproof is one permutation that never
occurs. The follow-up question (which permutations occur, if not all) is not part of `main`.

Formalization.
* Connected is meant in the algebra sense, as the author confirms in the comments (the quiver is
  connected; group algebras in positive characteristic are allowed): `A` is nonzero and its only
  central idempotents are `0` and `1`.
* Modules are left modules in `ModuleCat.{0} A`. `S : Fin n → ModuleCat A` lists the simple
  modules, pairwise non-isomorphic, every simple module being isomorphic to one of them.
  `P i` is a finitely generated indecomposable projective module with a nonzero map to `S i`,
  i.e. the projective cover of `S i`.
* `A` is selfinjective, so each `P i` is also injective and has a simple socle; hence a nonzero
  map `S j → P i` exists exactly when `soc(P i) ≅ S j`. The condition `∃ g : S (σ i) → P i`,
  `g ≠ 0` therefore says `soc(P i) ≅ S (σ i) = top(P (σ i))`, i.e. the Nakayama permutation is `σ`.
* Fields and algebras live in `Type`; `HopfAlgebra` is Mathlib's class.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_277013

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule R M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- `R` is connected (indecomposable as a ring): nonzero, with no central idempotents other than
`0` and `1`. -/
def IsConnectedRing (R : Type) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ c : R, IsIdempotentElem c → (∀ a : R, c * a = a * c) → c = 0 ∨ c = 1

/-- `σ` is the Nakayama permutation of `R` for a labelling `S` of the simple modules: with `P i` the
projective cover of `S i`, the socle of `P i` is `S (σ i)`. -/
def HasNakayamaPerm (R : Type) [Ring R] (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ S P : Fin n → ModuleCat.{0} R,
    (∀ i, IsSimpleModule R (S i)) ∧ (∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) ∧
    (∀ X : ModuleCat.{0} R, IsSimpleModule R X → ∃ i, Nonempty (X ≃ₗ[R] S i)) ∧
    (∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i) ∧ IsIndecomposable R (P i)) ∧
    (∀ i, ∃ f : P i →ₗ[R] S i, f ≠ 0) ∧
    ∀ i, ∃ g : S (σ i) →ₗ[R] P i, g ≠ 0

/-- Every permutation is the Nakayama permutation of some connected finite dimensional Hopf
algebra. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ σ : Equiv.Perm (Fin n),
      ∃ (K : Type) (_ : Field K) (A : Type) (_ : Ring A) (_ : HopfAlgebra K A),
        FiniteDimensional K A ∧ IsConnectedRing A ∧ HasNakayamaPerm A n σ := by
  sorry

end OMA.S_mo_277013
