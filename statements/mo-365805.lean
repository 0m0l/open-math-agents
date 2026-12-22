import Mathlib

/-!
# A maximum of an integral

Source: https://mathoverflow.net/questions/365805
Credit: Sudharsan Rajendiran

For `R ∈ [0, 1]` and `s ∈ ℝ` let
`G(R, s) = (1 - R²) ∫₀¹ ∫₀^{2π} A(r, a) da dr`, where
`A = √(((1 + r²) cos(a + s) - 2 r R cos s)² + (1 - r²)² sin²(a + s)) / (1 + r² R² - 2 r R cos a)²`.
The asker observes (numerically) that, for `R ∈ [0, 1]`, `G` attains its maximum at `R = 0`,
but has no proof. We state this: `G(R, s) ≤ G(0, s)` for all `R ∈ [0, 1]` and all real `s`
(note `G(0, s)` does not depend on `s`). Geometrically this is the claim that
`sup_{z ∈ U} ∫_U |1/(z - w) + w/(1 - z̄ w)| du dv` is attained at `z = 0`, `U` the unit disk.

Conventions: the double integral is the iterated interval integral, outer variable `r` over
`[0, 1]` and inner variable `a` over `[0, 2π]`, exactly as written in the question (no extra
Jacobian factor). For `R < 1` the integrand is continuous on the compact domain.
-/

namespace OMA.S_mo_365805

open Real

/-- The integrand `A(R, s; r, a)` from the question. -/
noncomputable def A (R s r a : ℝ) : ℝ :=
  Real.sqrt (((1 + r ^ 2) * Real.cos (a + s) - 2 * r * R * Real.cos s) ^ 2
      + (1 - r ^ 2) ^ 2 * Real.sin (a + s) ^ 2)
    / (1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a) ^ 2

/-- `G(R, s) = (1 - R²) ∫₀¹ ∫₀^{2π} A da dr`. -/
noncomputable def G (R s : ℝ) : ℝ :=
  (1 - R ^ 2) * ∫ r in (0 : ℝ)..1, ∫ a in (0 : ℝ)..(2 * π), A R s r a

theorem main :
    ∀ R s : ℝ, 0 ≤ R → R ≤ 1 → G R s ≤ G 0 s := by
  sorry

end OMA.S_mo_365805
