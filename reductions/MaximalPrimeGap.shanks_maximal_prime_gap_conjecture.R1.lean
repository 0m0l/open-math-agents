import FormalConjectures.Wikipedia.MaximalPrimeGap

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1 of Shanks's asymptotic conjecture for maximal prime gaps
-- Credit: @green-notes
-- Decomposes Shanks's asymptotic G(x) ~ (log x)^2 into its upper-bound (Cramer-Shanks limsup <= 1) and lower-bound (liminf >= 1) halves.

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in Filter.atTop, (sup_primeGap x : ℝ) ≤ (1 + ε) * (Real.log x) ^ 2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in Filter.atTop, (1 - ε) * (Real.log x) ^ 2 ≤ (sup_primeGap x : ℝ)

theorem main : H1 → H2 → type_of% @MaximalPrimeGap.shanks_maximal_prime_gap_conjecture := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h1 c hc, h2 c hc] with x hupper hlower
  have hsq : 0 ≤ (Real.log x) ^ 2 := sq_nonneg (Real.log x)
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1
