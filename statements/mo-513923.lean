import Mathlib

/-!
# Infinite semibricks consisting of rigid bricks

Source: https://mathoverflow.net/questions/513923

Let `A` be a finite dimensional unital associative algebra over an algebraically closed field `k`,
and consider finitely generated left `A`-modules. A module `M` is a brick if `End_A(M) ≅ k`. A
(possibly infinite) set of modules is a semibrick if it consists of pairwise Hom-orthogonal bricks:
`Hom_A(M, N) = 0 = Hom_A(N, M)` for distinct members `M`, `N`. A module `X` is rigid if
`Ext¹_A(X, X) = 0`.

**Question 1.** Does there exist an algebra `A` which admits an infinite semibrick
`{M_i}_{i ∈ ℤ}` consisting entirely of rigid bricks?

`main` states yes. A disproof shows that over every such algebra each semibrick of rigid bricks
is finite. The second question of the post (whether such an `A` must be strictly wild) is not
part of `main`. Mousavand and Paquette (arXiv:2606.27063, Question 4.2) ask the related question
of whether every semibrick of pairwise Ext-orthogonal rigid bricks is finite.

Formalization. The family is indexed by `ℤ`. A brick is a nonzero module all of whose
endomorphisms are scalar multiplications by elements of `k`, which is `End_A(M) ≅ k`. Rigidity
is stated through Yoneda extensions: `Ext¹_A(X, X) = 0` exactly when every short exact sequence
`0 → X → E → X → 0` of `A`-modules splits, that is when the surjection `E → X` has an `A`-linear
section. Pairwise Hom-orthogonality for `i ≠ j` (in both orders) makes the members pairwise
non-isomorphic, since they are nonzero, so the semibrick is infinite.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_513923

def IsBrick (k A M : Type) [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M] :
    Prop :=
  Nontrivial M ∧ ∀ f : M →ₗ[A] M, ∃ c : k, ∀ x : M, f x = algebraMap k A c • x

def IsRigid (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module A E] (f : M →ₗ[A] E) (g : E →ₗ[A] M),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
      ∃ s : M →ₗ[A] E, g ∘ₗ s = LinearMap.id

theorem main : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (A : Type) (_ : Ring A)
    (_ : Algebra k A) (_ : FiniteDimensional k A) (M : ℤ → Type)
    (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module A (M i)),
      (∀ i, Module.Finite A (M i)) ∧ (∀ i, IsBrick k A (M i)) ∧ (∀ i, IsRigid A (M i)) ∧
        ∀ i j, i ≠ j → ∀ f : M i →ₗ[A] M j, f = 0 := by
  sorry

end OMA.S_mo_513923
