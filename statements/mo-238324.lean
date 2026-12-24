import Mathlib

open Metric

namespace OMA.S_mo_238324

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X Y : Type)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
      (T : X →L[𝕜] Y),
      (∀ ε > (0 : ℝ), ∃ S : X →L[𝕜] Y, ‖T - S‖ < ε ∧
        ∃ (k : ℕ) (v : Fin k → StrongDual 𝕜 (StrongDual 𝕜 Y)),
          ∀ ξ : StrongDual 𝕜 (StrongDual 𝕜 X), ∃ (c : Fin k → 𝕜) (y : Y),
            ξ.comp ((ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip S) =
              ∑ i, c i • v i + NormedSpace.inclusionInDoubleDual 𝕜 Y y) ↔
      (∀ ε > (0 : ℝ), ∃ G : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y),
        (∃ (k : ℕ) (v : Fin k → StrongDual 𝕜 (StrongDual 𝕜 Y)),
          ∀ ξ : StrongDual 𝕜 (StrongDual 𝕜 X), ∃ c : Fin k → 𝕜, G ξ = ∑ i, c i • v i) ∧
        (∀ x : X, ∃ y : Y,
          G (NormedSpace.inclusionInDoubleDual 𝕜 X x) = NormedSpace.inclusionInDoubleDual 𝕜 Y y) ∧
        ∀ ξ : StrongDual 𝕜 (StrongDual 𝕜 X),
          infDist (ξ.comp ((ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip T) - G ξ)
              (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 Y)) ≤
            ε * infDist ξ (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 X))) := by
  sorry

end OMA.S_mo_238324
