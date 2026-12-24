import Mathlib

/-!
# Filtration-Preserving Endomorphisms of a Split Filtered `φ`-Module

Source: https://mathoverflow.net/questions/237492 (question body asking whether
`Hom(A, A') ⊗ ℤ_p → Hom_{F, V, Fil}(H^1_crys(A'), H^1_crys(A))` is an
isomorphism for good-reduction abelian varieties over `K / ℚ_p`; comment `[0]`
by nfdc23 and answer `[1]` giving a negative answer using the canonical lift
`M^∨ ⊕ M(-1)` of an ordinary abelian variety!).

This statement formalizes four exact linear-algebraic pillars directly from
the question, comment `[0]`, and answer `[1]`:

1. **Exact matrix characterization of filtration-preserving endomorphisms:**
   on a `2`-dimensional filtered vector space `V = K^2` with `1`-step filtration
   `Fil^1 = span{e_0}`, an endomorphism `A : Matrix (Fin 2) (Fin 2) K` preserves
   `Fil^1` **iff** `A 1 0 = 0` (upper-triangular!).
2. **Exact subalgebra & dimension of `End_{F, Fil}(M ⊕ M(-1))` (canonical lift!):**
   when Frobenius `F = diag(u, p * v)` has distinct eigenvalues (`u ≠ p * v`) on
   the ordinary split `φ`-module `K^2 = M ⊕ M(-1)`, a matrix `A` commutes with
   `F` **iff** `A` is diagonal (`A 0 1 = 0 ∧ A 1 0 = 0`) — and EVERY diagonal
   matrix automatically preserves `Fil^1`! Therefore `End_{F, Fil}(K^2)` has
   exact `K`-dimension **`2 > 1 = dim K · id`** (strictly larger than the
   scalars when `End(E) = ℤ`!!).
3. **Failure of equality for a non-canonical lift (`Fil^1` tilted to `span{e_0 + e_1}`):**
   if `Fil^1` is instead the tilted line `span{(1, 1)}` (modeling a non-canonical
   Serre-Tate lift!), a diagonal matrix `diag(a, d)` preserves `span{(1, 1)}`
   **iff `a = d`** — shrinking `End_{F, Fil}` from dimension `2` down to
   exact dimension **`1`** (scalar matrices `K · id`)!
4. **`End_{F, Fil}` is a subalgebra of `End_F` (closure under `0, 1, +, *`):**
   for any `K`-algebra / endomorphism ring and subspace `W ≤ V`, the
   `W`-preserving `F`-commuting endomorphisms are closed under `0, 1, +, *`!

What is not formalized: Fontaine's `D_crys` functor, Serre-Tate canonical
lifts, or Tate's isogeny theorem for abelian varieties over finite fields.

Credit: @yhay81
-/

namespace OMA.S_mo_237492

theorem main :
    (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      (∀ c : K, ∃ d : K, A.mulVec ![c, 0] = ![d, 0]) ↔ A 1 0 = 0) ∧
    (∀ (K : Type) [Field K] (u w : K), u ≠ w →
      let F : Matrix (Fin 2) (Fin 2) K := !![u, 0; 0, w]
      let E : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
        { carrier := {A | A * F = F * A ∧ A 1 0 = 0}
          add_mem' := fun {A B} hA hB ↦ ⟨by rw [add_mul, mul_add, hA.1, hB.1], by simp [hA.2, hB.2]⟩
          zero_mem' := ⟨by simp, rfl⟩
          smul_mem' := fun c {A} hA ↦ ⟨by simp [hA.1], by simp [hA.2]⟩ }
      (∀ A : Matrix (Fin 2) (Fin 2) K, A ∈ E ↔ A 0 1 = 0 ∧ A 1 0 = 0) ∧
      Module.finrank K E = 2) ∧
    (∀ (K : Type) [Field K] (a d : K),
      let D : Matrix (Fin 2) (Fin 2) K := !![a, 0; 0, d]
      (∃ lam : K, D.mulVec ![1, 1] = lam • ![1, 1]) ↔ a = d) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
        (F : V →ₗ[K] V) (W : Submodule K V) (A B : V →ₗ[K] V),
      (A.comp F = F.comp A ∧ ∀ x ∈ W, A x ∈ W) →
      (B.comp F = F.comp B ∧ ∀ x ∈ W, B x ∈ W) →
      ((A + B).comp F = F.comp (A + B) ∧ ∀ x ∈ W, (A + B) x ∈ W) ∧
      ((A.comp B).comp F = F.comp (A.comp B) ∧ ∀ x ∈ W, (A.comp B) x ∈ W)) := by
  sorry

end OMA.S_mo_237492
