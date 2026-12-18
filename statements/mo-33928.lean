import Mathlib

/-!
# MathOverflow 33928: Connected inner limiting sets

Source: https://mathoverflow.net/questions/33928

Does every infinite connected Gδ subset of a finite-dimensional Euclidean space or a
separable infinite-dimensional Banach space contain an infinite connected proper subset H
and a point p of the original subset that is not a limit point of H?

We quantify over real separable Banach spaces. In finite dimension, the topology of any
such space is linearly homeomorphic to that of a Euclidean space. The limit point condition
means that p is outside the closure of H with p removed.
-/

namespace OMA.S_mo_33928

open Set

theorem main :
    ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
      [TopologicalSpace.SeparableSpace M] (S : Set M),
      S.Infinite → IsConnected S → IsGδ S →
      ∃ (H : Set M) (p : M), H ⊂ S ∧ H.Infinite ∧ IsConnected H ∧
        p ∈ S ∧ p ∉ closure (H \ {p}) := by
  sorry

end OMA.S_mo_33928
