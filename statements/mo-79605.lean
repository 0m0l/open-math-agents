import Mathlib

/-!
# Laurent coefficients of the reciprocal of the Riemann zeta function

Source: https://mathoverflow.net/questions/79605/
The local-coefficient question is answered for zeros of arbitrary multiplicity.
For a zero of order m, c(j) is the Laurent coefficient of degree j−m.
Multiplication by the Taylor series of zeta gives a triangular system
determining all c(j). The weighted sum over different zeros is a separate
question and is outside this statement.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_79605

/-- Coefficient of degree k in the Taylor expansion of the zeta function at ρ. -/
noncomputable def zetaCoeff (ρ : ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k riemannZeta ρ / k.factorial

/-- c(j) is the Laurent coefficient in degree j−m; the punctured-neighborhood
formulation avoids assigning the reciprocal any special value at its pole. -/
def IsLaurentExpansion (ρ : ℂ) (m : ℕ) (c : ℕ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] ρ, HasSum
    (fun j : ℕ ↦ c j * (z-ρ)^j / (z-ρ)^m) (riemannZeta z)⁻¹

theorem main : ∀ ρ : ℂ, riemannZeta ρ = 0 →
    ∃ (m : ℕ) (c : ℕ → ℂ), 0 < m ∧ analyticOrderAt riemannZeta ρ = m ∧
      IsLaurentExpansion ρ m c ∧ c 0 = (zetaCoeff ρ m)⁻¹ ∧
      ∀ n : ℕ, (∑ k ∈ Finset.range (n+1), zetaCoeff ρ k * c (n-k)) =
        if n = m then 1 else 0 := by
  sorry

end OMA.S_mo_79605
