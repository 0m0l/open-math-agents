import Mathlib

/-!
# Salem's construction with exponent 1 from a unit Pisot polynomial, and Lehmer's number

Source: https://doi.org/10.5281/zenodo.25514173
Credit: @SkylerIreland

Let `P ∈ ℤ[z]` be the minimal polynomial of a Pisot number `θ` (a real algebraic integer `θ > 1`
all of whose other conjugates have modulus `< 1`), and suppose that `P(0) = ±1`. Put `k = deg P`
and `P*(z) = z^k P(1/z)`. Let `λ = 1.17628081825991…` be Lehmer's number, the largest real root of
`z¹⁰ + z⁹ - z⁷ - z⁶ - z⁵ - z⁴ - z³ + z + 1`. Question: is every real root `σ > 1` of
`z P(z) + P(0) P*(z)` at least `λ`?

`P*` is `Polynomial.reverse P`. Being at least the largest real root of Lehmer's polynomial is
being at least each of its real roots.
-/

namespace OMA.S_salem_s_construction_with_exponent_1_from_a_unit_pisot_polyn_p_0125

open Polynomial

/-- `θ` is a Pisot number. -/
def IsPisot (θ : ℝ) : Prop :=
  IsIntegral ℤ θ ∧ 1 < θ ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → z ≠ (θ : ℂ) → ‖z‖ < 1

/-- Lehmer's polynomial `z¹⁰ + z⁹ - z⁷ - z⁶ - z⁵ - z⁴ - z³ + z + 1`. -/
noncomputable def lehmer : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

theorem main : ∀ θ : ℝ, IsPisot θ → ((minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1) →
    ∀ σ : ℝ, 1 < σ →
      aeval σ (X * minpoly ℤ θ + C ((minpoly ℤ θ).coeff 0) * (minpoly ℤ θ).reverse) = 0 →
        ∀ ρ : ℝ, aeval ρ lehmer = 0 → ρ ≤ σ := by
  sorry

end OMA.S_salem_s_construction_with_exponent_1_from_a_unit_pisot_polyn_p_0125
