import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1

-- Reduction OeisA63880.unique_primitive_108.R1.H2.R1.H3.R1 of step OeisA63880.unique_primitive_108.R1.H2.R1.H3
-- Credit: @Tister

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1

/-- The `3`-adic exponent cannot vanish in an odd `10/7` sigma/usigma ratio instance. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 7 * σ 1 m = 10 * usigma m → m.factorization 3 ≠ 0

/-- The `3`-adic exponent cannot be one in an odd `10/7` sigma/usigma ratio instance. -/
def H2 : Prop := ∀ m : ℕ, Odd m → 7 * σ 1 m = 10 * usigma m → m.factorization 3 ≠ 1

/-- The `3`-adic exponent cannot be two in an odd `10/7` sigma/usigma ratio instance. -/
def H3 : Prop := ∀ m : ℕ, Odd m → 7 * σ 1 m = 10 * usigma m → m.factorization 3 ≠ 2

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1.H3 := by
  intro h0 h1 h2 d q ho hd hpow hcard heq h7 h10 hq hqd he
  have hd0 : d ≠ 0 := by
    obtain ⟨k, hk⟩ := ho
    omega
  have e0 := h0 d ho heq
  have e1 := h1 d ho heq
  have e2 := h2 d ho heq
  have le : 3 ≤ d.factorization 3 := by omega
  have h27 : (3 : ℕ)^3 ∣ d :=
    (show Nat.Prime 3 by norm_num).pow_dvd_iff_le_factorization hd0 |>.mpr le
  obtain ⟨k, hk⟩ := h27
  exact hd ⟨9 * k, by rw [hk]; ring⟩

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1
