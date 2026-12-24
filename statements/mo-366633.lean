import Mathlib

/-!
# Euler Products, Dirichlet Series, and Quadratic Base Change of Elliptic Curve L-Functions

Source: https://mathoverflow.net/q/366633 (question body and comments on
effective Dirichlet series, local point counts, conductor, and root number).

Note: The question writes the local Euler factors without the `(-1)` exponents;
this statement uses the standard Hasse-Weil inverse Euler factors
`(1 - a_p N(p)^(-s) + N(p)^(1-2s))^(-1)` (good reduction) and
`(1 - a_p N(p)^(-s))^(-1)` (bad reduction).

This statement formalizes the exact local-to-global algebraic and analytic core:

1. Exact local Euler-factor to Dirichlet-series expansion (for `q >= 2`):
   - Good reduction: given Hasse bound `|a| <= 2*sqrt(q)` and `Re s > 3/2`,
     `∑' k, ecGoodCoeff q a k * q^(-k*s) = (1 - a*q^(-s) + q^(1-2s))^(-1)`,
     where `ecGoodCoeff q a` satisfies `c(0) = 1`, `c(1) = a`,
     `c(k+2) = a*c(k+1) - q*c(k)`.
   - Bad reduction: given `|a| <= 1` and `Re s > 0`,
     `∑' k, a^k * q^(-k*s) = (1 - a*q^(-s))^(-1)`.
2. Exact Frobenius trace identity over a quadratic extension `alpha + beta = a_p`,
   `alpha * beta = p` gives `a_{p^2} = alpha^2 + beta^2 = a_p^2 - 2*p`, and the
   unified local quadratic base-change factorization for all `chi in {-1, 0, 1}`
   (inert, ramified, and split primes):
   - Split (`chi = 1`): `(1 - a_p p^(-s) + p^(1-2s))^2`
   - Inert (`chi = -1`): `1 - (a_p^2 - 2*p) p^(-2s) + p^(2-4s)`
   - Ramified (`chi = 0`): `1 - a_p p^(-s) + p^(1-2s)`
   equals `(1 - a_p p^(-s) + p^(1-2s)) * (1 - chi*a_p p^(-s) + chi^2*p^(1-2s))`.
3. Concrete verification on `E : y^2 = x^3 - x` over `F_5` and `F_25 = F_5[t]/(t^2 - 2)`:
   `#E(F_5) = 8`, `a_5 = -2`, `#E(F_25) = 32`, `a_25 = -6 = a_5^2 - 2*5`.
4. Completed L-function base-change functional equation: if `Lambda_E(2 - s) = w_E * Lambda_E(s)`
   and `Lambda_twist(2 - s) = (chi_negN * w_E) * Lambda_twist(s)` with `w_E^2 = 1`,
   then `Lambda_K(s) = Lambda_E(s) * Lambda_twist(s)` satisfies
   `Lambda_K(2 - s) = chi_negN * Lambda_K(s)` with analytic-conductor factor
   `(N_E^(s/2)) * ((D_K^2 * N_E)^(s/2)) = (D_K^2 * N_E^2)^(s/2)`.

What is not formalized: Tate's algorithm, general elliptic curves over quadratic
fields not defined over `Q`, or Hilbert/Bianchi modular correspondence.

Credit: @yhay81
-/

namespace OMA.S_mo_366633

/-- Local Dirichlet coefficients at a good prime of norm `q` with trace `a`. -/
def ecGoodCoeff (q : ℕ) (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | k + 2 => a * ecGoodCoeff q a (k + 1) - (q : ℤ) * ecGoodCoeff q a k

/-- Local good-reduction Euler factor polynomial `1 - a q^(-s) + q^(1-2s)`. -/
noncomputable def ecGoodEuler (q : ℕ) (a : ℤ) (s : ℂ) : ℂ :=
  1 - (a : ℂ) * (q : ℂ) ^ (-s) + (q : ℂ) ^ ((1 : ℂ) - 2 * s)

/-- Local bad-reduction Euler factor polynomial `1 - a q^(-s)`. -/
noncomputable def ecBadEuler (q : ℕ) (a : ℤ) (s : ℂ) : ℂ :=
  1 - (a : ℂ) * (q : ℂ) ^ (-s)

/-- Projective point count of `y^2 = x^3 - x` over `F_5`. -/
def countE5 : ℕ :=
  1 + ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
    fun xy ↦ xy.2 * xy.2 = xy.1 * xy.1 * xy.1 - xy.1).card

/-- Projective point count of `y^2 = x^3 - x` over `F_25 = F_5[t]/(t^2 - 2)`. -/
def countE25 : ℕ :=
  let mul25 : (ZMod 5 × ZMod 5) → (ZMod 5 × ZMod 5) → (ZMod 5 × ZMod 5) :=
    fun u v ↦ (u.1 * v.1 + 2 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let sub25 : (ZMod 5 × ZMod 5) → (ZMod 5 × ZMod 5) → (ZMod 5 × ZMod 5) :=
    fun u v ↦ (u.1 - v.1, u.2 - v.2)
  1 + ((Finset.univ : Finset ((ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5))).filter
    fun xy ↦ mul25 xy.2 xy.2 = sub25 (mul25 (mul25 xy.1 xy.1) xy.1) xy.1).card

theorem main :
    (∀ (q : ℕ) (a : ℤ) (s : ℂ), 2 ≤ q → |(a : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) →
      (3 / 2 : ℝ) < s.re →
      ecGoodEuler q a s ≠ 0 ∧
      HasSum (fun k : ℕ ↦ (ecGoodCoeff q a k : ℂ) * (q : ℂ) ^ (-(k : ℂ) * s))
        (ecGoodEuler q a s)⁻¹) ∧
    (∀ (q : ℕ) (a : ℤ) (s : ℂ), 2 ≤ q → |(a : ℝ)| ≤ 1 → 0 < s.re →
      ecBadEuler q a s ≠ 0 ∧
      HasSum (fun k : ℕ ↦ ((a : ℂ) ^ k) * (q : ℂ) ^ (-(k : ℂ) * s))
        (ecBadEuler q a s)⁻¹) ∧
    (∀ (p : ℕ) (a : ℤ) (s : ℂ) (α β : ℂ), 2 ≤ p →
      α + β = (a : ℂ) → α * β = (p : ℂ) →
      α ^ 2 + β ^ 2 = (a : ℂ) ^ 2 - 2 * (p : ℂ) ∧
      ecGoodEuler p a s * (1 - (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ ((1 : ℂ) - 2 * s)) =
        ecGoodEuler p a s ^ 2 ∧
      ecGoodEuler p a s * (1 + (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ ((1 : ℂ) - 2 * s)) =
        ecGoodEuler (p ^ 2) (a ^ 2 - 2 * (p : ℤ)) s ∧
      ∀ (χ : ℤ), (χ = 1 ∨ χ = 0 ∨ χ = -1) →
        ecGoodEuler p a s *
          (1 - (χ : ℂ) * (a : ℂ) * (p : ℂ) ^ (-s) + (χ : ℂ) ^ 2 * (p : ℂ) ^ ((1 : ℂ) - 2 * s)) =
        if χ = 1 then ecGoodEuler p a s ^ 2
        else if χ = 0 then ecGoodEuler p a s
        else ecGoodEuler (p ^ 2) (a ^ 2 - 2 * (p : ℤ)) s) ∧
    (countE5 = 8 ∧ (5 : ℤ) + 1 - (countE5 : ℤ) = -2 ∧
      countE25 = 32 ∧ (25 : ℤ) + 1 - (countE25 : ℤ) = (-2 : ℤ) ^ 2 - 2 * 5 ∧
      (∀ t : ZMod 5, t * t ≠ 2)) ∧
    (∀ (LE LT : ℂ → ℂ) (wE chiNegN : ℂ) (NE DK : ℝ) (s : ℂ),
      0 < NE → 0 < DK → wE ^ 2 = 1 →
      LE (2 - s) = wE * LE s →
      LT (2 - s) = chiNegN * wE * LT s →
      (LE * LT) (2 - s) = chiNegN * (LE * LT) s ∧
      ((NE : ℂ) ^ (s / 2)) * (((DK ^ 2 * NE : ℝ) : ℂ) ^ (s / 2)) =
        (((DK ^ 2 * NE ^ 2 : ℝ) : ℂ) ^ (s / 2))) := by
  sorry

end OMA.S_mo_366633
