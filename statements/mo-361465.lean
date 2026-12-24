import Mathlib

/-!
# Categoricity of full second-order Peano arithmetic

Source: https://mathoverflow.net/questions/361465

The question asks for statements of second-order arithmetic undecided by the theory. As pointed out
in the top comment, under full second-order semantics (where the induction axiom quantifies over
all subsets of the domain), second-order Peano arithmetic is categorical—any two models are
uniquely isomorphic—and therefore semantically complete, admitting no undecided sentences.
-/

namespace OMA.S_mo_361465

/-- A model of full second-order Peano arithmetic `(M, zero, succ, add, mul)`. -/
structure FullPA (M : Type*) where
  zero : M
  succ : M → M
  add : M → M → M
  mul : M → M → M
  succ_ne_zero : ∀ x : M, succ x ≠ zero
  succ_injective : Function.Injective succ
  induction : ∀ P : Set M, zero ∈ P → (∀ x ∈ P, succ x ∈ P) → ∀ x : M, x ∈ P
  add_zero : ∀ x : M, add x zero = x
  add_succ : ∀ x y : M, add x (succ y) = succ (add x y)
  mul_zero : ∀ x : M, mul x zero = zero
  mul_succ : ∀ x y : M, mul x (succ y) = add (mul x y) x

/-- An isomorphism between two models of full second-order Peano arithmetic. -/
structure FullPAIso {M₁ M₂ : Type*} (A : FullPA M₁) (B : FullPA M₂) where
  toEquiv : M₁ ≃ M₂
  map_zero : toEquiv A.zero = B.zero
  map_succ : ∀ x, toEquiv (A.succ x) = B.succ (toEquiv x)
  map_add : ∀ x y, toEquiv (A.add x y) = B.add (toEquiv x) (toEquiv y)
  map_mul : ∀ x y, toEquiv (A.mul x y) = B.mul (toEquiv x) (toEquiv y)

/-- Dedekind's categoricity theorem: any two models of full second-order Peano arithmetic
are uniquely isomorphic (hence full second-order arithmetic is semantically complete). -/
theorem main :
    ∀ {M₁ M₂ : Type} (A : FullPA M₁) (B : FullPA M₂),
      Nonempty (FullPAIso A B) ∧
        ∀ f g : FullPAIso A B, ∀ x : M₁, f.toEquiv x = g.toEquiv x := by
  sorry

end OMA.S_mo_361465
