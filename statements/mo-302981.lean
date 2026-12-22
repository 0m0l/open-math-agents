import Mathlib

/-! # Categorical features of Hilbert spaces
Source: https://mathoverflow.net/questions/302981

The category of Hilbert spaces and bounded linear maps has dagger kernels.
The universal property is expressed directly in terms of bounded linear maps.
-/

namespace OMA.S_mo_302981

universe u v

theorem main :
    ∀ {𝕜 : Type u} [RCLike 𝕜]
    {H K : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (T : H →L[𝕜] K),
    ∃ (L : Type v) (_ : NormedAddCommGroup L) (_ : InnerProductSpace 𝕜 L)
      (_ : CompleteSpace L) (ι : L →L[𝕜] H),
      T.comp ι = 0 ∧ (ContinuousLinearMap.adjoint ι).comp ι = 1 ∧
      ∀ (X : Type v) [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
        (f : X →L[𝕜] H), T.comp f = 0 → ∃! g : X →L[𝕜] L, ι.comp g = f := by
  sorry

end OMA.S_mo_302981
