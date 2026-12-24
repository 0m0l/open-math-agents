import Mathlib

namespace OMA.S_mo_511201

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (V : Finset (EuclideanSpace ℝ (Fin d))), V.Nonempty →
    ∀ (adj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Prop),
      (∀ v, ¬ adj v v) →
      (∀ v ∈ V, ∀ w : EuclideanSpace ℝ (Fin d), w ≠ 0 →
        ∃ u ∈ V, adj v u ∧ 0 ≤ inner ℝ (u - v) w) →
      False := by
  sorry

end OMA.S_mo_511201
