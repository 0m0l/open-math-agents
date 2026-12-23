import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Basic

/-!
# Compact factorizations through sequence spaces and biduals

MathOverflow question 220190
https://mathoverflow.net/questions/220190
Credit: @deepqntm
-/

namespace OMA.S_mo_220190

open scoped ENNReal

/-- If the second adjoint factors through `ℓᵖ` with a compact first factor,
can the original operator be factored in the same way? The hypothesis uses
the action of the second adjoint on bidual elements evaluated at functionals. -/
theorem main :
    ∀ (𝕜 X Y : Type*) [RCLike 𝕜]
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
      (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      let Lp := ↥(lp (fun _ : ℕ => 𝕜) p)
      ∀ T : X →L[𝕜] Y,
        (∃ (S : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] Lp)
           (R : Lp →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)),
          IsCompactOperator S ∧ ∀ u φ, R (S u) φ = u (φ.comp T)) →
        ∃ (B : X →L[𝕜] Lp) (A : Lp →L[𝕜] Y),
          IsCompactOperator B ∧ A.comp B = T := by
  sorry

end OMA.S_mo_220190
