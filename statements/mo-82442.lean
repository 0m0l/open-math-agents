import Mathlib

/-!
# Whitney approximation on nonparacompact long-ray products
Source: https://mathoverflow.net/questions/82442/whitney-approximation-without-second-countable

The question asks for analogues of fine Whitney approximation when the
usual countability hypothesis is weakened. Let L be a nonempty ordered
smooth manifold with the order topology, no greatest point, bounded
countable sequences, suprema of nonempty bounded sets and σ-compact
open initial rays. The standard long ray with a compatible smooth
structure is an example. Let P be a nonempty separable σ-compact smooth
Hausdorff manifold. The product has neither paracompactness nor second
countability. Every continuous map into a real normed space has a smooth
approximation to any prescribed continuous positive pointwise tolerance.
On a terminal cylinder this approximation depends only on P.
-/

open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold

namespace OMA.S_mo_82442

theorem main : ∀ {L P F E D H K : Type*}
  [ConditionallyCompleteLinearOrder L] [TopologicalSpace L] [OrderTopology L]
  [Nonempty L] [NoMaxOrder L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace K] (J : ModelWithCorners ℝ D K)
  [ChartedSpace H L] [IsManifold I ∞ L]
  [TopologicalSpace P] [T2Space P] [ChartedSpace K P] [IsManifold J ∞ P]
  [SeparableSpace P] [SigmaCompactSpace P] [Nonempty P]
    (bounded : ∀ s : ℕ → L, BddAbove (range s))
    (initial : ∀ a : L, IsSigmaCompact (Iio a))
    {f : L × P → F} {ε : L × P → ℝ} (hf : Continuous f) (hε : Continuous ε)
    (he : ∀ x, 0 < ε x),
    (¬ ParacompactSpace (L × P)) ∧ (¬ SecondCountableTopology (L × P)) ∧
    ∃ (g : L × P → F) (h : P → F) (b : L),
      ContMDiff (I.prod J) 𝓘(ℝ,F) ∞ g ∧ ContMDiff J 𝓘(ℝ,F) ∞ h ∧
      (∀ x, dist (g x) (f x) < ε x) ∧ ∀ x, b ≤ x → ∀ y, g (x,y) = h y := by
  sorry

end OMA.S_mo_82442
