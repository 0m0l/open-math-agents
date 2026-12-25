import Mathlib

/-!
Source: https://mathoverflow.net/questions/334436
Credit: @Kay0k1

Two unit atoms at distance one, p=q=s=1 and any positive alpha. On scales below one the truncated energy is exactly twice the image distance times the inverse-cutoff difference, forcing constant maps for bounded truncations. Only the exact truncation formula is formalized.
-/

namespace OMA.S_mo_334436

theorem main :
  ∀ (Y : Type) [MetricSpace Y] (x y : Y) (a b : ℝ), 0 < a → a ≤ b → b < 1 →
    (∫ t in a..b, (dist x y + dist y x) * (t ^ 2)⁻¹) =
      2 * dist x y * (a⁻¹ - b⁻¹) := by
  sorry

end OMA.S_mo_334436
