import Mathlib

/-!
# Closed connected subsets of a Hilbert space as countable unions of closed totally disconnected sets

Source: https://mathoverflow.net/questions/35585

Let `H` be an infinite-dimensional separable Hilbert space, and let `C ⊆ H` be a closed and
connected subset containing more than one point. The question asks whether `C` can ever be
written as a countable union of closed and totally disconnected subsets of `H`.

Conventions:
* `H` is formalized as an infinite-dimensional separable real Hilbert space
  (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]`,
  `¬ FiniteDimensional ℝ H`). Note that every separable infinite-dimensional complex Hilbert
  space also carries this real Hilbert space structure with the exact same topology and metric.
* Containing more than one point is expressed as `C.Nontrivial`.
* Being a countable union of closed and totally disconnected subsets is expressed as
  `∃ F : ℕ → Set H, (∀ n, IsClosed (F n) ∧ IsTotallyDisconnected (F n)) ∧ C = ⋃ n, F n`.
-/

namespace OMA.S_mo_35585

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H],
      ¬ FiniteDimensional ℝ H →
      ∃ C : Set H,
        IsClosed C ∧
        IsConnected C ∧
        C.Nontrivial ∧
        ∃ F : ℕ → Set H,
          (∀ n, IsClosed (F n) ∧ IsTotallyDisconnected (F n)) ∧
          C = ⋃ n, F n := by
  sorry

end OMA.S_mo_35585
