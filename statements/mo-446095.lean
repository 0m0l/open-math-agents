import Mathlib

/-!
# The PBW coordinates of the generators in the h-adic finite dual of Uₕ(𝔰𝔩₂)

Source: https://mathoverflow.net/questions/446095/

The ordered PBW monomials are `F ^ r * H ^ s * E ^ t` as in Chari–Pressley,
§6.4.7. Each coordinate functional is specified on every ordered monomial.
The finite-dual realization uses the h-adic closure of the matrix coefficients
of finite free representations (Chari–Pressley, §7.1.4 and §7.1.5). Finite sums of matrix
coefficients may be written as a single contraction on a direct sum.
-/

namespace OMA.S_mo_446095

open scoped BigOperators

abbrev Series := PowerSeries ℂ
abbrev Square (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R

/-- `sinh(h) / h` with constant coefficient 1. -/
noncomputable def sinhDenominator : Series :=
  PowerSeries.mk fun k => if Even k then (1 : ℂ) / ((k + 1).factorial : ℂ) else 0

/-- `sinh(hH) / sinh(h)`, formed by first dividing both series by h. -/
noncomputable def quantumBracket {d : ℕ} (H : Square d Series) : Square d Series :=
  fun i j =>
    (PowerSeries.mk fun k =>
      ∑ l ∈ Finset.range (k + 1),
        if Even l then
          PowerSeries.coeff (k - l) ((H ^ (l + 1)) i j) / ((l + 1).factorial : ℂ)
        else 0) * sinhDenominator⁻¹

/-- A finite free representation of the defining h-adic presentation. -/
structure Representation (d : ℕ) where
  E : Square d Series
  F : Square d Series
  H : Square d Series
  hE : H * E - E * H = 2 • E
  hF : H * F - F * H = -(2 • F)
  eF : E * F - F * E = quantumBracket H

/-- Contraction with a coefficient matrix gives an arbitrary linear combination
of individual matrix entries of the representation. -/
noncomputable def coefficient {d : ℕ} (ρ : Representation d) (B : Square d Series)
    (r s t : ℕ) : Series :=
  ∑ i, ∑ j, B i j * (ρ.F ^ r * ρ.H ^ s * ρ.E ^ t) i j

/-- Membership in the h-adic closure of the finite free matrix coefficients. -/
def InFiniteDual (a : ℕ → ℕ → ℕ → Series) : Prop :=
  ∀ n : ℕ, ∃ (d : ℕ) (ρ : Representation d) (B : Square d Series),
    ∀ r s t k : ℕ, k < n →
      PowerSeries.coeff k (coefficient ρ B r s t) = PowerSeries.coeff k (a r s t)

noncomputable def pbwCoordinate (r₀ s₀ t₀ r s t : ℕ) : Series :=
  if r = r₀ ∧ s = s₀ ∧ t = t₀ then 1 else 0

/-- None of the three full PBW coordinate functionals corresponds to an
element of Fₕ(SL₂) under the finite-dual isomorphism. -/
theorem main :
    ¬ InFiniteDual (pbwCoordinate 0 0 1) ∧
    ¬ InFiniteDual (pbwCoordinate 1 0 0) ∧
    ¬ InFiniteDual (pbwCoordinate 0 1 0) := by
  sorry

end OMA.S_mo_446095
