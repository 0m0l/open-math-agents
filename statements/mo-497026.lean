import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periods of Elliptic Curves (`mo-497026`)

This formalization answers MathOverflow 497026 (*Periods of elliptic curves*): for a complex
elliptic curve `E_ℂ ≅ ℂ / (ℤ + τ ℤ)` (`τ ∈ ℍ`) parametrized by Weierstrass's `℘`-function
`z ↦ (x, y) = (℘(z), ℘'(z))` satisfying `y² = 4x³ - g₂x - g₃`, the first de Rham cohomology is
spanned by `dx / y = dz` and `x dx / y = ℘(z) dz`. Along the homology basis loops
`γ₁(t) = τ / 2 + t` and `γ₂(t) = 1 / 2 + t τ` (`t ∈ [0, 1]`):

1. The holomorphic 1-form `dx / y = dz` has periods `∫_{γ₁} dx / y = 1` and `∫_{γ₂} dx / y = τ`.
2. The second-kind 1-form `x dx / y = ℘(z) dz` has exact quasi-periods:
   - `∫_{γ₁} x dx / y = ∫₀¹ ℘(τ/2 + t) dt = -G₂(τ) = -(π²/3) E₂(τ)`
     `= -(π²/3) + 8π² ∑_{n≥1} σ₁(n) qⁿ` (where `q = exp(2πiτ)`),
   - `∫_{γ₂} x dx / y = ∫₀¹ ℘(1/2 + tτ) τ dt = -τ G₂(τ) + 2πi = -(π²/3) τ E₂(τ) + 2πi`.
3. Together they satisfy **Legendre's period relation**:
   `1 · ∫_{γ₂} (x dx / y) - τ · ∫_{γ₁} (x dx / y) = 2πi`.
-/

namespace OMA.S_mo_497026

/-- The period pair `(1, τ)` spanning the lattice `ℤ + τ ℤ` for `τ` in the upper half-plane `ℍ`. -/
noncomputable def tauPeriodPair (τ : UpperHalfPlane) : PeriodPair where
  ω₁ := 1
  ω₂ := (τ : ℂ)
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) + (g 1 : ℂ) * (τ : ℂ) = 0 := by
      simpa [Fin.sum_univ_two, Complex.real_smul] using hg
    have him : g 1 * τ.im = 0 := by
      have h := congrArg Complex.im hsum
      simpa using h
    have hg1 : g 1 = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt τ.im_pos)
    have hg0 : g 0 = 0 := by
      have h := congrArg Complex.re hsum
      simp [hg1] at h
      exact h
    intro i
    fin_cases i
    · exact hg0
    · exact hg1

theorem main :
    ∀ τ : UpperHalfPlane,
      (∀ z : ℂ, z ∉ (tauPeriodPair τ).lattice →
        ((tauPeriodPair τ).derivWeierstrassP z) ^ 2 =
          4 * ((tauPeriodPair τ).weierstrassP z) ^ 3 -
            (tauPeriodPair τ).g₂ * (tauPeriodPair τ).weierstrassP z -
            (tauPeriodPair τ).g₃) ∧
      (∫ _ in (0 : ℝ)..1, (1 : ℂ)) = 1 ∧
      (∫ _ in (0 : ℝ)..1, (τ : ℂ)) = (τ : ℂ) ∧
      (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
        -EisensteinSeries.G2 τ ∧
      (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
        -((Real.pi : ℂ) ^ 2 / 3) * EisensteinSeries.E2 τ ∧
      (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
        -((Real.pi : ℂ) ^ 2 / 3) +
          8 * (Real.pi : ℂ) ^ 2 *
            ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) ^ (n : ℕ) ∧
      (∫ t in (0 : ℝ)..1,
        (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)) =
        -(τ : ℂ) * EisensteinSeries.G2 τ + 2 * Real.pi * Complex.I ∧
      (∫ t in (0 : ℝ)..1,
        (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)) =
        -((Real.pi : ℂ) ^ 2 / 3) * (τ : ℂ) * EisensteinSeries.E2 τ + 2 * Real.pi * Complex.I ∧
      (1 : ℂ) * (∫ t in (0 : ℝ)..1,
        (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)) -
        (τ : ℂ) * (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
        2 * Real.pi * Complex.I := by
  sorry

end OMA.S_mo_497026
