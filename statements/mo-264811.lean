import Mathlib

/-!
# Interpolation space of mixed Lorentz–Lebesgue spaces

Source: https://mathoverflow.net/questions/264811

Take one time and one space dimension, with (q₀, p₀) = (3/2, 3/2),
(q₁, p₁) = (3, 3), r₀ = r₁ = ∞ and θ = 1/2. Both reciprocal
identities then give q = p = 2. The target mixed space is L²(L²),
since L^{2,2} coincides with L².

The spaces are represented by their jointly measurable real-valued
representatives. The distribution quasi-norm is used at the weak Lorentz
endpoints. Its finite elements and the interpolated space are unchanged
if one uses the equivalent Lorentz norm instead.
-/

namespace OMA.S_mo_264811

open Set MeasureTheory
open scoped ENNReal

/-- The p-th power of the spatial Lᵖ norm at time t. -/
noncomputable def sliceMoment (p : ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ‖f (t, x)‖ₑ ^ p

/-- The L^{p,∞}(Lᵖ) quasi-norm, with thresholds for the p-th power. -/
noncomputable def weakMixed (p : ℝ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ a : ℝ≥0∞, a * volume {t : ℝ | a < sliceMoment p f t}) ^ p⁻¹

/-- Peetre's K-functional for the two extended weak mixed quasi-norms. -/
noncomputable def mixedK (s : ℝ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ g : {g : ℝ × ℝ → ℝ // Measurable g},
    weakMixed (3 / 2) g.val + ENNReal.ofReal s * weakMixed 3 (f - g.val)

/-- The square of the real interpolation quasi-norm at θ = 1/2 and q = 2.
The integrand is the simplification of (s^{-1/2} K(s,f))² ds/s. -/
noncomputable def interpolationSquare (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), (mixedK s f / ENNReal.ofReal s) ^ (2 : ℕ)

/-- The square of the L²(L²) norm. -/
noncomputable def mixedSquare (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, sliceMoment 2 f t

theorem main :
    {f : ℝ × ℝ → ℝ | Measurable f ∧ interpolationSquare f < ∞} =
      {f : ℝ × ℝ → ℝ | Measurable f ∧ mixedSquare f < ∞} := by
  sorry

end OMA.S_mo_264811
