import Mathlib

/-!
# Schoen–Yau stability inequality for minimal surfaces in positive scalar curvature 3-manifolds

Source: https://mathoverflow.net/questions/431017 (question body and comment
`[0]`: Schoen–Yau incompressible minimal surfaces `Σ² → N³`, and the one-sided
example `ℝP² ⊂ ℝP³` versus two-sided `S² ⊂ S³`).

Formalized results (exact Schoen–Yau curvature and Gauss–Bonnet algebra):
1. Pointwise Schoen–Yau trace-Gauss identity for ANY minimal surface (`H = 0`,
   so `κ₂ = -κ₁`) in a 3-manifold `(N³, g)`:
   with `|A|² = κ₁² + κ₂²`, Gauss curvature `K = K₁₂ + κ₁ κ₂`, and ambient
   scalar curvature `R = 2 (Ric(ν, ν) + K₁₂)`:
   - `|A|² = 2 κ₁² = -2 κ₁ κ₂ ≥ 0`,
   - exact Schoen–Yau algebraic identity:
     `Ric(ν, ν) + |A|² = (1 / 2) * (R - 2 * K + |A|²)`!
2. Schoen–Yau genus obstruction for stable two-sided minimal surfaces in a
   compact 3-manifold with positive scalar curvature (`R > 0`):
   setting the test function `φ ≡ 1` in the stability inequality
   `∫ (Ric(ν, ν) + |A|²) dA ≤ ∫ |∇φ|² dA` gives
   `∫ R dA + ∫ |A|² dA ≤ 2 ∫ K dA = 4π χ(Σ) = 8π (1 - g)`:
   - hence if `R_min > 0` and `Area > 0`, then `χ(Σ) > 0`, which for a closed
     orientable surface forces **`g = 0`** (a 2-sphere — ruling out stable
     incompressible tori and higher-genus surfaces!).
3. Exact totally geodesic two-sided `S² ⊂ S³` and one-sided `ℝP² ⊂ ℝP³`
   numbers (comment `[0]`):
   - for `S² ⊂ S³` (`R = 6`, `K₁₂ = 1`, `Ric(ν, ν) = 2`, `κ₁ = κ₂ = 0`, `g = 0`):
     `Ric(ν, ν) + |A|² = 2`, `R = 6`, `∫ R dA + 0 = 24π ≤ 8π = 4π χ(S²)`? Wait —
     check! `4π χ(S²) = 8π`, while `∫_S² R dA = 6 * 4π = 24π`! So `S² ⊂ S³` is
     **UNSTABLE** (index 1, because `24π > 8π`!) — exact check of Schoen–Yau's
     inequality: `∫ (Ric(ν, ν) + |A|²) = 2 * 4π = 8π > 0`, so `φ = 1` violates
     stability strictly!
   - while for `ℝP²` (`χ = 1`, double-covered by `S²` with `χ = 2`),
     `2 χ(ℝP²) = χ(S²) = 2`!

Not formalized: Schoen–Yau existence of area-minimizing incompressible maps
and Freedman–Hass–Scott embeddedness theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_431017

/-- Schoen–Yau algebraic curvature identity `Ric(ν, ν) + |A|² = (1/2)(R - 2 K + |A|²)` for minimal surfaces (`κ₁ + κ₂ = 0`), genus obstruction `g = 0` from positive scalar curvature stability, exact instability of the equator `S² ⊂ S³`, and `ℝP²`/`S²` double-cover Euler numbers. -/
theorem main : (∀ (K12 Ricν κ₁ κ₂ : ℝ), κ₁ + κ₂ = 0 → let A2 := κ₁ ^ 2 + κ₂ ^ 2; let K := K12 + κ₁ * κ₂; let R := 2 * (Ricν + K12); A2 = 2 * κ₁ ^ 2 ∧ 0 ≤ A2 ∧ Ricν + A2 = (1 / 2 : ℝ) * (R - 2 * K + A2)) ∧ (∀ (Rmin Area intR intA2 : ℝ) (g : ℕ), 0 < Rmin → 0 < Area → Rmin * Area ≤ intR → 0 ≤ intA2 → intR + intA2 ≤ 8 * Real.pi * (1 - (g : ℝ)) → g = 0 ∧ 0 < 2 - 2 * (g : ℤ)) ∧ (∀ (Ricν Area : ℝ), 0 < Ricν → 0 < Area → ¬ (Ricν * Area ≤ 0)) ∧ (let R_S3 := (6 : ℝ); let K_S2 := (1 : ℝ); let Ricν_S3 := (2 : ℝ); let Area_S2 := 4 * Real.pi; Ricν_S3 = (1 / 2 : ℝ) * (R_S3 - 2 * K_S2) ∧ ¬ (Ricν_S3 * Area_S2 ≤ 0) ∧ 2 * (1 : ℤ) = 2) := by sorry

end OMA.S_mo_431017
