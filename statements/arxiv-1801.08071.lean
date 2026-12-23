import Mathlib

/-!
# The signed differential on graded Hom

Quinn Minnich and Ronald Umble, *An A-infinity-coalgebra Structure on a Closed
Compact Surface*, Proposition 1.
https://arxiv.org/abs/1801.08071

The graded pieces of the two modules give internal direct sums, with zero pieces
in negative degrees. The degree-p maps form a module, and the signed difference
of the two compositions defines a linear, square-zero differential of degree -1.
-/

namespace OMA.S_arxiv_1801_08071

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def degreeHom (A : ℤ → Submodule R V) (B : ℤ → Submodule R W) (p : ℤ) :
    Submodule R (V →ₗ[R] W) where
  carrier := {f | ∀ (i : ℤ) (x : V), x ∈ A i → f x ∈ B (i + p)}
  zero_mem' := fun i _ _ => (B (i + p)).zero_mem
  add_mem' hf hg := fun i x hx => (B (i + p)).add_mem (hf i x hx) (hg i x hx)
  smul_mem' r _ hf := fun i x hx => (B (i + p)).smul_mem r (hf i x hx)

theorem main :
    ∀ {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
      [AddCommGroup W] [Module R W]
      (A : ℤ → Submodule R V) (B : ℤ → Submodule R W)
      (_ : DirectSum.IsInternal A) (_ : DirectSum.IsInternal B)
      (_ : ∀ i < 0, A i = ⊥) (_ : ∀ i < 0, B i = ⊥)
      (dV : degreeHom A A (-1)) (dW : degreeHom B B (-1))
      (_ : (dV : V →ₗ[R] V).comp (dV : V →ₗ[R] V) = 0) (_ : (dW : W →ₗ[R] W).comp (dW : W →ₗ[R] W) = 0),
      ∃ δ : ∀ p : ℤ, degreeHom A B p →ₗ[R] degreeHom A B (p - 1),
        (∀ (p : ℤ) (f : degreeHom A B p),
          (δ p f : V →ₗ[R] W) =
            (f : V →ₗ[R] W).comp (dV : V →ₗ[R] V) -
              (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp (f : V →ₗ[R] W)) ∧
        (∀ p : ℤ, (δ (p - 1)).comp (δ p) = 0) := by
  sorry

end OMA.S_arxiv_1801_08071
