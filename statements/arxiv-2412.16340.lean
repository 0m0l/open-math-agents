import Mathlib

/-!
# Indecomposability of a minimal-period class and its square

John R. Harper and Lee Kennard, *Extending Adams’ theorem from singly generated
to periodic cohomology*, Lemma 3.1.
https://arxiv.org/abs/2412.16340

The proof uses the graded multiplication on mod-two cohomology. An element
induces periodicity if it is nonzero and multiplication by it is bijective
from each graded piece to the piece shifted by its degree.
-/

namespace OMA.S_arxiv_2412_16340

def Periodic {R : Type*} [CommRing R] {A : ℕ → AddSubgroup R}
    [SetLike.GradedMul A] {k : ℕ} (x : A k) : Prop :=
  (x : R) ≠ 0 ∧ ∀ n, Function.Bijective fun z : A n =>
    (⟨(x : R) * z, SetLike.mul_mem_graded x.property z.property⟩ : A (k + n))

theorem main : ∀ {R : Type*} [CommRing R] (A : ℕ → AddSubgroup R)
    [SetLike.GradedMul A] {k : ℕ} (x : A k), Periodic x →
    (∀ i, 0 < i → i < k → ∀ y : A i, ¬ Periodic y) →
    ∀ {i j : ℕ} (y : A i) (z : A j), 0 < i → i < k →
    ¬ ((i + j = k ∧ (y : R) * z = x) ∨ (i + j = k + k ∧ (y : R) * z = (x : R) ^ 2)) := by
  sorry

end OMA.S_arxiv_2412_16340
