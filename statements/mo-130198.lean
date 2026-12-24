import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Injectivity of the adjoint map equals density of range

Source: https://mathoverflow.net/questions/130198 (comment 2: asks whether embedding
`X' ⊂ Y'` requires density of `X` in `Y`).

For any continuous linear map `T : X →L[ℝ] Y` between real normed spaces, the adjoint map
`φ ↦ φ.comp T` from `StrongDual ℝ Y` to `StrongDual ℝ X` is injective if and only if
`Set.range T` is dense in `Y`.

Credit: @yhay81

Not stated here: compactness of embeddings between weighted Sobolev spaces or Schauder's
theorem on compact adjoints.
-/

namespace OMA.S_mo_130198

theorem main :
    ∀ (X Y : Type) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
      [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y),
      Function.Injective (fun φ : StrongDual ℝ Y => φ.comp T) ↔ Dense (Set.range T) := by
  sorry

end OMA.S_mo_130198
