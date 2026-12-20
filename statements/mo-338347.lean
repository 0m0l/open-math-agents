import Mathlib

/-!
# Auslander-Solberg algebras from the non-rigid modules of a Nakayama algebra

Source: https://mathoverflow.net/questions/338347

**Question.** Let `A` be a Nakayama algebra and let `M` be the direct sum of all indecomposable
`A`-modules `N` with `Ext¹_A(N, N) ≠ 0`. Computer experiments with QPA suggest the following: is
`B = End_A(M)` an Auslander-Solberg algebra, i.e. is `Gordim(B) ≤ 2 ≤ domdim(B)`?

The post has no answer. `main` states the positive answer for every Nakayama algebra over every
field; a disproof is a single Nakayama algebra for which `B` fails one of the two inequalities.

Formalization.
* `A` is a finite dimensional algebra over a field `K`; modules are left modules in
  `ModuleCat.{0}`, and `Ext` is `CategoryTheory.Abelian.Ext`.
* `IsNakayama A`: every finitely generated indecomposable `A`-module is uniserial (its submodules
  are totally ordered). For finite dimensional algebras this is equivalent to the usual definition
  (all indecomposable projective and injective modules are uniserial; Auslander-Reiten-Smalø,
  Representation theory of Artin algebras, Chapter VI.2).
* `M` is given as `Π i, N i` for a family `N : Fin r → ModuleCat A` listing every finitely
  generated indecomposable non-rigid module exactly once up to isomorphism (a Nakayama algebra is
  representation-finite, so there are finitely many). `B = Module.End A M`.
* `DomDimGE B n`: there is an exact sequence `0 → B → I₀ → ⋯ → I_{n-1}` of `B`-modules with every
  `Iⱼ` projective and injective (equivalently, the first `n` terms of the minimal injective
  coresolution of `B` are projective).
* `InjDimLE B m`: `Ext^{m+1}(X, B) = 0` for every module `X`, i.e. `id(B) ≤ m`. The Gorenstein
  dimension of the post is the injective dimension of the regular module; for algebras with
  `id ≤ 2 ≤ domdim` this condition is left-right symmetric (Iyama-Solberg), so left modules
  suffice.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_338347

open CategoryTheory

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule R M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- A module whose submodules are totally ordered by inclusion. -/
def IsUniserial (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ N₁ N₂ : Submodule R M, N₁ ≤ N₂ ∨ N₂ ≤ N₁

/-- Every finitely generated indecomposable module is uniserial. -/
def IsNakayama (R : Type) [Ring R] : Prop :=
  ∀ X : ModuleCat.{0} R, Module.Finite R X → IsIndecomposable R X → IsUniserial R X

/-- `Ext¹(N, N) ≠ 0`. -/
def NonRigid (R : Type) [Ring R] (N : ModuleCat.{0} R) : Prop :=
  ¬ Subsingleton (Abelian.Ext.{0} N N 1)

/-- The dominant dimension of `B` is at least `n`: there is an exact sequence
`0 → B → I₀ → ⋯ → I_{n-1}` with every `Iⱼ` projective and injective. -/
def DomDimGE (B : Type) [Ring B] (n : ℕ) : Prop :=
  ∃ (I : ℕ → ModuleCat.{0} B) (d : ∀ j : ℕ, I j →ₗ[B] I (j + 1)) (ι : B →ₗ[B] I 0),
    Function.Injective ι ∧ (2 ≤ n → Function.Exact ι (d 0)) ∧
      (∀ j : ℕ, j + 3 ≤ n → Function.Exact (d j) (d (j + 1))) ∧
      ∀ j : ℕ, j < n → Module.Projective B (I j) ∧ Module.Injective B (I j)

/-- The injective dimension of the regular module `B` is at most `m`. -/
def InjDimLE (B : Type) [Ring B] (m : ℕ) : Prop :=
  ∀ X : ModuleCat.{0} B, Subsingleton (Abelian.Ext.{0} X (ModuleCat.of B B) (m + 1))

/-- `B` is an Auslander-Solberg algebra: `Gordim(B) ≤ 2 ≤ domdim(B)`. -/
def IsAuslanderSolberg (B : Type) [Ring B] : Prop :=
  InjDimLE B 2 ∧ DomDimGE B 2

/-- For a Nakayama algebra `A`, the endomorphism algebra of the direct sum of all indecomposable
non-rigid `A`-modules is an Auslander-Solberg algebra. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A], IsNakayama A →
      ∀ (r : ℕ) (N : Fin r → ModuleCat.{0} A),
        (∀ i, Module.Finite A (N i) ∧ IsIndecomposable A (N i) ∧ NonRigid A (N i)) →
        (∀ i j, Nonempty (N i ≃ₗ[A] N j) → i = j) →
        (∀ X : ModuleCat.{0} A, Module.Finite A X → IsIndecomposable A X → NonRigid A X →
          ∃ i, Nonempty (X ≃ₗ[A] N i)) →
        IsAuslanderSolberg (Module.End A ((i : Fin r) → N i)) := by
  sorry

end OMA.S_mo_338347
