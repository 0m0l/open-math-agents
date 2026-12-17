import Mathlib

/-!
# Closed convex norm minimization implies completeness
Source: https://mathoverflow.net/questions/461691

The question asks whether a real normed space is Banach if every nonempty
closed convex subset has a unique point of least norm. The answer is yes.
A point outside the space in its completion and a Hahn–Banach supporting
functional give a closed convex subset whose norm infimum is unattained.
The post mentions the affirmative inner-product case and supplies no
general answer. Lean uses CompleteSpace for the Banach condition and
quantifies over all nonempty closed convex sets.
-/

namespace OMA.S_mo_461691

universe u

theorem main :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      (∀ K : Set V, K.Nonempty → IsClosed K → Convex ℝ K →
        ∃! x : V, x ∈ K ∧ ∀ v ∈ K, ‖x‖ ≤ ‖v‖) →
      CompleteSpace V := by
  sorry

end OMA.S_mo_461691
