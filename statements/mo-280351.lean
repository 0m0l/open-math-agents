import Mathlib

/-!
# Eventually vanishing but nonzero `Ext` over symmetric algebras over finite fields

Source: MathOverflow question 280351, https://mathoverflow.net/questions/280351

Let `A` be a symmetric connected finite dimensional algebra over a field `k`. Call a pair `(X, M)`
of modules without projective direct summands cute if `Ext^l(X, M) ≠ 0` for some `l ≥ 1` but
`Ext^{l+i}(X, M) = 0` for all `i ≥ 1` (one may assume `M` indecomposable). The question asks:
1. Is there an easy construction of cute pairs?
2. Are there cute pairs when the field is finite (or any other field that consists only of roots
   of unity)?
Question 1 asks for a construction and is not part of `main`. `main` states the positive answer
to question 2 for the class of fields named there: there are a field `k` in which every nonzero
element is a root of unity (for example a finite field), a symmetric connected finite
dimensional `k`-algebra and a cute pair of modules over it. A disproof shows that over every such
field no symmetric connected finite dimensional algebra has a cute pair.

Formalization.
* `IsSymmetricAlgebra K A`: there is a `K`-linear form `λ : A → K` with `λ (a b) = λ (b a)` whose
  bilinear form `(a, b) ↦ λ (a b)` is nondegenerate; this is equivalent to `A ≅ D A` as
  `A`-bimodules. `IsConnected A`: `A` is nonzero and its only central idempotents are `0`
  and `1`.
* Modules are finitely generated objects of `ModuleCat.{0} A` (left modules) and `Ext` is
  `CategoryTheory.Abelian.Ext`. `NoProjSummand A X`: every direct summand of `X` that is a
  projective module is zero.
* The optional assumption that `M` is indecomposable is dropped: a cute pair `(X, M)` yields a
  cute pair `(X, M')` for an indecomposable summand `M'` of `M`, since `Ext` commutes with finite
  direct sums.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_280351

open CategoryTheory

def IsSymmetricAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ l : A →ₗ[K] K, (∀ a b : A, l (a * b) = l (b * a)) ∧ ∀ a : A, a ≠ 0 → ∃ b : A, l (a * b) ≠ 0

def IsConnected (A : Type) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → (∀ x : A, e * x = x * e) → e = 0 ∨ e = 1

def NoProjSummand (A : Type) [Ring A] (X : ModuleCat.{0} A) : Prop :=
  ∀ N₁ N₂ : Submodule A X, IsCompl N₁ N₂ → Module.Projective A N₁ → N₁ = ⊥

def IsCutePair (A : Type) [Ring A] (X M : ModuleCat.{0} A) : Prop :=
  Module.Finite A X ∧ Module.Finite A M ∧ NoProjSummand A X ∧ NoProjSummand A M ∧
    ∃ l : ℕ, 1 ≤ l ∧ Nontrivial (Abelian.Ext.{0} X M l) ∧
      ∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext.{0} X M (l + i))

theorem main :
    ∃ (K A : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A),
      (∀ x : K, x ≠ 0 → ∃ m : ℕ, 1 ≤ m ∧ x ^ m = 1) ∧ FiniteDimensional K A ∧
        IsSymmetricAlgebra K A ∧ IsConnected A ∧ ∃ X M : ModuleCat.{0} A, IsCutePair A X M := by
  sorry

end OMA.S_mo_280351
