import Mathlib

/-! For trivial real line bundles, a smooth path of open embeddings of the
base lifts between two given fiberwise-linear open embeddings exactly when
the two fiber multipliers have the same sign at each point. When this
holds the lift can be chosen fiberwise linear. Opposite signs obstruct a
lift even if arbitrary fiber-preserving open embeddings are allowed.

Source: https://mathoverflow.net/questions/179113
-/

namespace OMA.S_mo_179113

open Set Topology

theorem main :
    ∀ (E B : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup B] [NormedSpace ℝ B]
      (g : ℝ × E → B), ContDiff ℝ ⊤ g →
      (∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → IsOpenEmbedding fun x : E => g (t, x)) →
      ∀ a b : E → ℝ, ContDiff ℝ ⊤ a → ContDiff ℝ ⊤ b →
        (∀ x, a x ≠ 0 ∧ b x ≠ 0) →
      ((∃ F : ℝ × (E × ℝ) → B × ℝ,
        ContDiff ℝ ⊤ F ∧
        (∀ t ∈ Icc (0 : ℝ) 1, IsOpenEmbedding fun v : E × ℝ => F (t, v)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : E × ℝ, (F (t, v)).1 = g (t, v.1)) ∧
        (∀ v : E × ℝ, F (0, v) = (g (0, v.1), a v.1 * v.2)) ∧
        (∀ v : E × ℝ, F (1, v) = (g (1, v.1), b v.1 * v.2))) ↔
        ∀ x, 0 < a x * b x) := by sorry

end OMA.S_mo_179113
