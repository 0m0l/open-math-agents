import Mathlib

/-!
# Projective dimension one in the minimal injective coresolution of the regular module

Source: MathOverflow question 313007, https://mathoverflow.net/questions/313007

Let `A` be a finite dimensional algebra of finite global dimension and let
`0 → A → I₀ → I₁ → I₂ → ⋯` be the minimal injective coresolution of the regular module `A`.
The question asks:
1. Is there an example with `pd(I_i) = 1` for some `i > 1`? (The asker expects yes and notes
   that such an algebra must have global dimension at least `3`.)
2. Can `pd(I_i) = 1` happen for some `i > 1` when `pd(I₀) = 0`?
3. Can `pd(I_i) = 1` happen for some `i > 1` when `A` is a Nakayama algebra? (A computer search
   of the asker found no such Nakayama algebra.)
`main` states the expected answers: yes to 1, no to 2 and no to 3. A disproof refutes one of the
three parts.

Formalization.
* Algebras are finite dimensional over a field `K`; modules are objects of `ModuleCat.{0} A` (left
  modules) and `Ext` is `CategoryTheory.Abelian.Ext`. Since every part quantifies over all
  finite dimensional algebras, and the class of algebras of finite global dimension, the
  condition `pd(I₀) = 0` (dominant dimension at least `1`, a left-right symmetric condition) and
  the class of Nakayama algebras are closed under `A ↦ Aᵐᵒᵖ`, using left modules loses nothing.
* `PdLE A X d` says `Ext^{d+1}(X, Y) = 0` for all `Y`, i.e. `pd X ≤ d`; `FiniteGlobalDim A` says
  that `Ext^{d+1}` vanishes identically for some `d`.
* `IsMinInjCoresolution A I ι d` says that `0 → A → I 0 → I 1 → ⋯` (maps `ι` and `d j`) is exact,
  every `I j` is injective, and each image is an essential submodule of the next term (`range ι`
  in `I 0`, `range (d j)` in `I (j+1)`): this is exactly a minimal injective coresolution, i.e.
  each `I (j+1)` is an injective envelope of the `j`-th cosyzygy. It is unique up to isomorphism,
  so the parts quantify over all of them.
* A Nakayama algebra is one whose indecomposable finitely generated projective left modules and
  indecomposable finitely generated projective right modules (modules over `Aᵐᵒᵖ`) are uniserial,
  i.e. have a totally ordered lattice of submodules.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_313007

open CategoryTheory

def PdLE (A : Type) [Ring A] (X : ModuleCat.{0} A) (d : ℕ) : Prop :=
  ∀ Y : ModuleCat.{0} A, Subsingleton (Abelian.Ext.{0} X Y (d + 1))

def FiniteGlobalDim (A : Type) [Ring A] : Prop :=
  ∃ d : ℕ, ∀ X Y : ModuleCat.{0} A, Subsingleton (Abelian.Ext.{0} X Y (d + 1))

def IsEssential {A X : Type} [Ring A] [AddCommGroup X] [Module A X] (S : Submodule A X) : Prop :=
  ∀ N : Submodule A X, N ≠ ⊥ → N ⊓ S ≠ ⊥

def IsMinInjCoresolution (A : Type) [Ring A] (I : ℕ → ModuleCat.{0} A) (ι : A →ₗ[A] I 0)
    (d : ∀ j : ℕ, I j →ₗ[A] I (j + 1)) : Prop :=
  Function.Injective ι ∧ Function.Exact ι (d 0) ∧ (∀ j : ℕ, Function.Exact (d j) (d (j + 1))) ∧
    (∀ j : ℕ, Module.Injective A (I j)) ∧ IsEssential (LinearMap.range ι) ∧
      ∀ j : ℕ, IsEssential (LinearMap.range (d j))

def PdEqOne (A : Type) [Ring A] (X : ModuleCat.{0} A) : Prop :=
  PdLE A X 1 ∧ ¬ PdLE A X 0

def IsUniserial (R : Type) [Ring R] (X : ModuleCat.{0} R) : Prop :=
  ∀ N₁ N₂ : Submodule R X, N₁ ≤ N₂ ∨ N₂ ≤ N₁

def IsIndecomposable (R : Type) [Ring R] (X : ModuleCat.{0} R) : Prop :=
  Nontrivial X ∧ ∀ N₁ N₂ : Submodule R X, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

def ProjectivesUniserial (R : Type) [Ring R] : Prop :=
  ∀ P : ModuleCat.{0} R, Module.Finite R P → Module.Projective R P → IsIndecomposable R P →
    IsUniserial R P

def IsNakayama (A : Type) [Ring A] : Prop :=
  ProjectivesUniserial A ∧ ProjectivesUniserial Aᵐᵒᵖ

theorem main :
    (∃ (K A : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A), FiniteDimensional K A ∧
      FiniteGlobalDim A ∧ ∃ (I : ℕ → ModuleCat.{0} A) (ι : A →ₗ[A] I 0)
        (d : ∀ j : ℕ, I j →ₗ[A] I (j + 1)), IsMinInjCoresolution A I ι d ∧
          ∃ i : ℕ, 1 < i ∧ PdEqOne A (I i)) ∧
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A], FiniteDimensional K A →
      FiniteGlobalDim A → ∀ (I : ℕ → ModuleCat.{0} A) (ι : A →ₗ[A] I 0)
        (d : ∀ j : ℕ, I j →ₗ[A] I (j + 1)), IsMinInjCoresolution A I ι d → PdLE A (I 0) 0 →
          ∀ i : ℕ, 1 < i → ¬ PdEqOne A (I i)) ∧
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A], FiniteDimensional K A →
      IsNakayama A → FiniteGlobalDim A → ∀ (I : ℕ → ModuleCat.{0} A) (ι : A →ₗ[A] I 0)
        (d : ∀ j : ℕ, I j →ₗ[A] I (j + 1)), IsMinInjCoresolution A I ι d →
          ∀ i : ℕ, 1 < i → ¬ PdEqOne A (I i)) := by
  sorry

end OMA.S_mo_313007
