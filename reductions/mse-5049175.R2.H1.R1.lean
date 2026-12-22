import OMAReductions.R_mse_5049175_R2

namespace OMA.R_mse_5049175_R2_H1_R1

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R2

/-- For every even index `n > 10`, the Faulhaber polynomial `f 2` divides `f n` in `ℚ[X]`. -/
def H1 : Prop := ∀ number : ℕ, 10 < number → Even number → f 2 ∣ f number

/-- For every even index `n > 10` with `n ≡ 2 (mod 4)` (where `B_n > 0` and the reduced
quotient `f n / f 2` has degree divisible by `4`), any cofactor of `f 2` in `f n` is
irreducible over `ℚ`. -/
def H2 : Prop := ∀ number : ℕ, 10 < number → number % 4 = 2 →
  ∀ factor : ℚ[X], f number = f 2 * factor → Irreducible factor

/-- For every even index `n > 10` with `n ≡ 0 (mod 4)` (where `B_n < 0` and the reduced
quotient `f n / f 2` has degree `≡ 2 (mod 4)`), any cofactor of `f 2` in `f n` is
irreducible over `ℚ`. -/
def H3 : Prop := ∀ number : ℕ, 10 < number → number % 4 = 0 →
  ∀ factor : ℚ[X], f number = f 2 * factor → Irreducible factor

theorem main : H1 → H2 → H3 → OMA.R_mse_5049175_R2.H1 := by
  intro hdiv hmod2 hmod0 number hgt heven
  obtain ⟨factor, hfactor⟩ := hdiv number hgt heven
  refine ⟨factor, ?_, hfactor⟩
  obtain ⟨k, hk⟩ := heven
  have hcases : number % 4 = 2 ∨ number % 4 = 0 := by omega
  rcases hcases with h2 | h0
  · exact hmod2 number hgt h2 factor hfactor
  · exact hmod0 number hgt h0 factor hfactor

end OMA.R_mse_5049175_R2_H1_R1
