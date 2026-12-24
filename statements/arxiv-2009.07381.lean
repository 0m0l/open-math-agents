import Mathlib

/-!
# Distinct points in the distraction of a monomial ideal

Burt Totaro, *Torus actions, Morse homology, and the Hilbert scheme of points on affine space*,
the assertion of d distinct rational points in the proof of Theorem 7.1.
https://arxiv.org/abs/2009.07381

The standard monomials of the original colength-d ideal are indexed by an
enumeration of their exponent vectors. Replacing each power of a variable by
the corresponding product of linear factors gives the distraction.
For d distinct parameters, the points obtained from those exponent vectors
are pairwise distinct common zeros of the new generators.
-/

namespace OMA.S_arxiv_2009_07381

open scoped BigOperators

def distractedGenerator {k : Type*} [Field k] {n d : ℕ}
    (a : Fin d → k) (M : Fin n → ℕ) (x : Fin n → k) : k :=
  ∏ j, ∏ l ∈ Finset.univ.filter (fun l : Fin d => l.val < M j), (x j - a l)

theorem main :
    ∀ {k : Type*} [Field k] [Infinite k] {n d r : ℕ}, 1 ≤ n →
      ∀ (M : Fin r → Fin n → ℕ) (_ : ∀ i j, M i j ≤ d)
        (L : Fin d ↪ (Fin n → Fin d)),
        (∀ E : Fin n → Fin d, E ∈ Set.range L ↔
          ∀ i, ∃ j, (E j).val < M i j) →
        ∀ (a : Fin d → k), Function.Injective a →
          ∃ points : Fin d ↪ (Fin n → k),
            (∀ l j, points l j = a (L l j)) ∧
            ∀ l i, distractedGenerator a (M i) (points l) = 0 := by
  sorry

end OMA.S_arxiv_2009_07381
