import Mathlib

/-!
# Unbounded difference of representation dimensions of derived equivalent algebras

Source: MathOverflow question 264844, https://mathoverflow.net/questions/264844

Let `A` and `B` be derived equivalent finite dimensional algebras with `n` simple modules (derived
equivalent algebras always have the same number of simple modules). The question asks whether the
difference of their representation dimensions can be arbitrarily large. `main` states the
positive answer with `n` fixed: there is a number `n` such that for every `N` there are derived
equivalent finite dimensional algebras `A` and `B`, both with exactly `n` simple modules up to
isomorphism, with `repdim A ≥ repdim B + N`. A disproof shows that for every `n` the difference
of the representation dimensions of derived equivalent algebras with `n` simple modules is
bounded. (For `n = 1` the difference is always `0`, since derived equivalent local algebras are
Morita equivalent, so the positive answer needs some `n ≥ 2`; since derived equivalence is
symmetric, `repdim A ≥ repdim B + N` covers both signs of the difference.)

Formalization.
* Algebras are finite dimensional over a field `K`, which may depend on `N`; modules are objects
  of `ModuleCat.{0} A` (left modules) and `Ext` is `CategoryTheory.Abelian.Ext`.
* `IsGenerator A M`: some finite direct sum `M^k` maps onto `A` (equivalently `A ∈ add M`).
  `IsCogenerator A M`: every nonzero element of every finitely generated module `X` survives
  some map `X → M` (equivalently `D A ∈ add M`).
* `GlDimLE R d`: `Ext^{d+1}(X, Y) = 0` for all `R`-modules, i.e. `gldim R ≤ d`.
  `RepDimLE A d`: some finitely generated generator-cogenerator `M` has
  `gldim End_A(M) ≤ d`, i.e. `repdim A ≤ d` (by Iyama the representation dimension is finite).
  `repdim A ≥ repdim B + N` is written as: some `d` has `repdim B ≤ d` and every `e` with
  `repdim A ≤ e` satisfies `d + N ≤ e`.
* `HasNSimples A n`: there are `n` pairwise non-isomorphic simple modules and every simple module
  is isomorphic to one of them.
* `DerivedEquivalent A B`: there is a triangulated equivalence between the derived categories
  `D(Mod A)` and `D(Mod B)` (built with `HasDerivedCategory.standard`). By the Morita theory of
  derived categories of Rickard and Keller this is equivalent to the existence of a tilting
  complex, i.e. to `D^b(mod A) ≃ D^b(mod B)` as triangulated categories. Ring-theoretic and
  `K`-linear derived equivalence give the same pairs up to changing the `K`-structure of `B`,
  which does not change `repdim B`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_264844

open CategoryTheory

def IsGenerator (A : Type) [Ring A] (M : ModuleCat.{0} A) : Prop :=
  ∃ k : ℕ, ∃ f : (Fin k → M) →ₗ[A] A, Function.Surjective f

def IsCogenerator (A : Type) [Ring A] (M : ModuleCat.{0} A) : Prop :=
  ∀ X : ModuleCat.{0} A, Module.Finite A X → ∀ x : X, x ≠ 0 → ∃ f : X →ₗ[A] M, f x ≠ 0

def GlDimLE (R : Type) [Ring R] (d : ℕ) : Prop :=
  ∀ X Y : ModuleCat.{0} R, Subsingleton (Abelian.Ext.{0} X Y (d + 1))

def RepDimLE (A : Type) [Ring A] (d : ℕ) : Prop :=
  ∃ M : ModuleCat.{0} A, Module.Finite A M ∧ IsGenerator A M ∧ IsCogenerator A M ∧
    GlDimLE (Module.End A M) d

def HasNSimples (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ S : Fin n → ModuleCat.{0} A, (∀ i, IsSimpleModule A (S i)) ∧
    (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ X : ModuleCat.{0} A, IsSimpleModule A X → ∃ i, Nonempty (X ≅ S i)

def DerivedEquivalent (A B : Type) [Ring A] [Ring B] : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  letI := HasDerivedCategory.standard (ModuleCat.{0} B)
  ∃ (F : DerivedCategory (ModuleCat.{0} A) ⥤ DerivedCategory (ModuleCat.{0} B))
    (_ : F.CommShift ℤ), F.IsTriangulated ∧ F.IsEquivalence

theorem main :
    ∃ n : ℕ, ∀ N : ℕ, ∃ (K A B : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A)
      (_ : Ring B) (_ : Algebra K B), FiniteDimensional K A ∧ FiniteDimensional K B ∧
        HasNSimples A n ∧ HasNSimples B n ∧ DerivedEquivalent A B ∧
          ∃ d : ℕ, RepDimLE B d ∧ ∀ e : ℕ, RepDimLE A e → d + N ≤ e := by
  sorry

end OMA.S_mo_264844
