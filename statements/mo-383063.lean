import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Prescribing the slices of a plane embedding

Source: https://mathoverflow.net/questions/383063 (John Samples)
Credit: @samuelkahessay

This is the stronger question in the final paragraph about X × N.
Given a continuum whose product with the convergent sequence embeds with
Hausdorff dimension one, can we prescribe the actual embeddings on all
slices, including the limit slice? Each prescribed image has dimension one.
The preceding isotopy question allows the maps on the slices to change.
-/

namespace OMA.S_mo_383063

open Set Topology

def levels : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
      (f : X × ↥levels → ℝ × ℝ), IsEmbedding f → dimH (range f) = 1 →
      ∀ g : ↥levels → X → ℝ × ℝ,
        (∀ t, IsEmbedding (g t)) → (∀ t, dimH (range (g t)) = 1) →
        ∃ G : X × ↥levels → ℝ × ℝ, IsEmbedding G ∧ ∀ x t, G (x, t) = g t x := by
  sorry

end OMA.S_mo_383063
