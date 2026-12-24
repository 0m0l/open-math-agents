import Mathlib

/-!
Source: https://mathoverflow.net/questions/286171
Credit: @Kay0k1

Finite discrete K and X, with completions modeled by dense embeddings into Hausdorff spaces. The pointwise comparison is a homeomorphism. This is the finite zero-truncated case only.
-/

namespace OMA.S_mo_286171

theorem main :
  ∀ (K X Y Z : Type) [Finite K] [Finite X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] (u : X → Y) (v : (K → X) → Z) (c : Z → K → Y),
    Function.Injective u → DenseRange u → Function.Injective v → DenseRange v →
    (∀ f k, c (v f) k = u (f k)) → ∃ e : Z ≃ₜ (K → Y), ⇑e = c := by
  sorry

end OMA.S_mo_286171
