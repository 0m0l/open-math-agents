import Mathlib

/-!
# Interlacing prevents extraction of successive blocks in ℓ_p
Source: https://mathoverflow.net/questions/425515

The question asks whether every sufficiently long sequence satisfying the
displayed ℓ_p estimates admits the requested shorter sequence of normalized
successive coefficient blocks close to a block sequence of the reference
basis. The answer is no, even for the identity isomorphism on real ℓ_p,
with C = 2, b = 1, two output blocks, and error tolerance 1/4. The input
sequences are isometric to the finite ℓ_p bases, for every p > 1 and every
input length. The coordinates and input indices are zero based. The two
cutoffs specify the consecutive coefficient blocks, and the approximants
have finite nonempty supports in the required order.

The second comment on the source post gives the counterexample idea of
disjoint supports that interlace. This proof uses two copies of the
input coordinate block and gives each copy half of the pth power of
the norm. For any choice of the two output coefficient blocks, either
the first approximant misses the tail of its block or the second misses
the head of its block. The missed part alone has norm at least 1/2.
-/

namespace OMA.S_mo_425515

open scoped ENNReal

abbrev SequenceSpace (p : ℝ) := lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)

def blockIndices (D lo hi : ℕ) : Finset (Fin D) :=
  Finset.univ.filter fun i ↦ lo ≤ i.val ∧ i.val < hi

theorem main :
    ∀ p : ℝ, 1 < p → ∀ D : ℕ, ∃ u : Fin D → SequenceSpace p,
      (∀ a : Fin D → ℝ, ‖∑ i : Fin D, a i • u i‖ ^ p = ∑ i : Fin D, |a i| ^ p) ∧
      ¬ ∃ (r t : ℕ) (a : Fin D → ℝ) (z₀ z₁ : SequenceSpace p),
        0 < r ∧ r < t ∧ t ≤ D ∧
        (∑ i ∈ blockIndices D 0 r, |a i| ^ p) = 1 ∧
        (∑ i ∈ blockIndices D r t, |a i| ^ p) = 1 ∧
        (Function.support (fun k ↦ z₀ k)).Finite ∧ (Function.support (fun k ↦ z₁ k)).Finite ∧
        z₀ ≠ 0 ∧ z₁ ≠ 0 ∧
        (∀ j k : ℕ, z₀ j ≠ 0 → z₁ k ≠ 0 → j < k) ∧
        ‖(∑ i ∈ blockIndices D 0 r, a i • u i) - z₀‖ +
          ‖(∑ i ∈ blockIndices D r t, a i • u i) - z₁‖ ≤ 1 / 4 := by
  sorry

end OMA.S_mo_425515
