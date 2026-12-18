import Mathlib

/-!
# Operators into quotients of ℓr

Source: https://mathoverflow.net/questions/218553
-- Credit: @max-otc

For `1 ≤ r < p < ∞`, is every bounded linear operator from `ℓp` to a
quotient of `ℓr` compact?

We present a Banach quotient by a surjective bounded linear map `q` onto
a Banach space. By the open mapping theorem its codomain is isomorphic
as a Banach space to `ℓr / ker q`. Compactness means that the image of
the closed unit ball has compact closure.
-/

namespace OMA.S_mo_218553

open scoped ENNReal

abbrev Seq (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) := lp (fun _ : ℕ => 𝕜) p

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (r p : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ p)],
      r < p → p < ⊤ →
      ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (q : Seq 𝕜 r →L[𝕜] Y), Function.Surjective q →
        ∀ T : Seq 𝕜 p →L[𝕜] Y,
          IsCompact (closure (T '' Metric.closedBall 0 1)) := by
  sorry

end OMA.S_mo_218553
