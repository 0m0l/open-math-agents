import Mathlib

/-!
# Counting `K₀`-basis modules of type `A_n` with a one-dimensional self-extension space

Source: MathOverflow question 468966, https://mathoverflow.net/questions/468966

Let `B = B_n` be the path algebra over a field `K` of a quiver of type `A_n` with `n` vertices. A
`B`-module `M` is a basis of the Grothendieck group `K₀` if `M` has exactly `n` indecomposable
direct summands and their dimension vectors are linearly independent (so they form a basis of
`K₀(B) ≅ ℤ^n`). These modules are in bijection with parking functions, so there are `(n+1)^(n-1)`
of them up to isomorphism, and those with `Ext¹_B(M, M) = 0` are the basic tilting modules,
counted by the Catalan numbers. The question asks for the number of `K₀`-basis modules `M` with
`dim_K Ext¹_B(M, M) = 1`; the asker computed `1, 6, 27, 112, 450` (for `n = 2, …, 6`) and asked
whether this is OEIS A220101, `a(n) = 3 (n-1) / (2n-1) · binom(2n-1, n-2)`. `main` states that it
is: for every `n ≥ 1` the number is `a(n)`. (The follow-up asking for the number with
`dim_K Ext¹_B(M, M) = t` for general `t` asks for an unknown formula and is not part of `main`.)

Formalization.
* The path algebra of the linearly oriented quiver of type `A_n` is the algebra `UT K n` of upper
  triangular `n × n` matrices over `K` (the incidence algebra of the chain `1 < ⋯ < n`), a
  subalgebra of `Matrix (Fin n) (Fin n) K`. The count does not depend on the orientation (for
  type `A_n` every orientation gives the same numbers for `n ≤ 5`, which reproduce the values in
  the question), so the linear orientation is used.
* Modules are objects of `ModuleCat.{0} (UT K n)`; with `open ModuleCat` they carry the
  `K`-vector space structure obtained by restricting scalars, and `Ext` is
  `CategoryTheory.Abelian.Ext`, a `K`-vector space since `ModuleCat (UT K n)` is `K`-linear.
* `unit K n i` is the matrix unit `E_ii`, the primitive idempotent of vertex `i`; the dimension
  vector of a submodule `N` of `M` is `i ↦ dim_K (E_ii • N)`.
* `IsK0Basis K n M`: `M` is the internal direct sum of `n` indecomposable submodules whose
  dimension vectors are linearly independent over `ℚ` (equivalently over `ℤ`).
* `K0BasisClass K n` is the type of isomorphism classes of finitely generated `K₀`-basis modules
  `M` with `dim_K Ext¹(M, M) = 1`; `main` states that it is finite of cardinality `a(n)`, written
  without division as `(2n-1) · #classes = 3 (n-1) · binom(2n-1, n-2)`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_468966

open CategoryTheory ModuleCat

def UT (K : Type) [Field K] (n : ℕ) : Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | A.BlockTriangular id}
  mul_mem' ha hb := Matrix.BlockTriangular.mul ha hb
  add_mem' ha hb := Matrix.BlockTriangular.add ha hb
  algebraMap_mem' c := by
    rw [Matrix.algebraMap_eq_diagonal]
    exact Matrix.blockTriangular_diagonal _

def unit (K : Type) [Field K] (n : ℕ) (i : Fin n) : UT K n :=
  ⟨Matrix.single i i 1, by
    intro a b hab
    simp only [Matrix.single_apply]
    split_ifs with h
    · exact absurd hab (by rw [h.1.symm, h.2.symm]; exact lt_irrefl _)
    · rfl⟩

noncomputable def dimVec (K : Type) [Field K] (n : ℕ) (M : ModuleCat.{0} (UT K n))
    (N : Submodule (UT K n) M) : Fin n → ℚ :=
  fun i => (Module.finrank K (Submodule.span K ((fun x : M => unit K n i • x) '' (N : Set M))) : ℚ)

def IsIndecomposable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  N ≠ ⊥ ∧ ∀ N₁ N₂ : Submodule R M, N₁ ⊔ N₂ = N → N₁ ⊓ N₂ = ⊥ → N₁ = ⊥ ∨ N₂ = ⊥

def IsK0Basis (K : Type) [Field K] (n : ℕ) (M : ModuleCat.{0} (UT K n)) : Prop :=
  ∃ N : Fin n → Submodule (UT K n) M, DirectSum.IsInternal N ∧ (∀ i, IsIndecomposable (N i)) ∧
    LinearIndependent ℚ (fun i => dimVec K n M (N i))

def K0BasisModule (K : Type) [Field K] (n : ℕ) : Type 1 :=
  {M : ModuleCat.{0} (UT K n) // Module.Finite (UT K n) M ∧ IsK0Basis K n M ∧
    Module.finrank K (Abelian.Ext.{0} M M 1) = 1}

def isoSetoid (K : Type) [Field K] (n : ℕ) : Setoid (K0BasisModule K n) where
  r M N := Nonempty (M.1 ≅ N.1)
  iseqv := ⟨fun M => ⟨Iso.refl M.1⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

def K0BasisClass (K : Type) [Field K] (n : ℕ) : Type 1 :=
  Quotient (isoSetoid K n)

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      Finite (K0BasisClass K n) ∧
        (2 * n - 1) * Nat.card (K0BasisClass K n) =
          3 * (n - 1) * Nat.choose (2 * n - 1) (n - 2) := by
  sorry

end OMA.S_mo_468966
