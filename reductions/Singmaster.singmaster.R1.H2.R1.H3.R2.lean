import OMAReductions.R_Singmaster_singmaster_R1_H2_R1
import Mathlib

-- Credit: @famininoo
-- Analytic interfaces: Mohammad Razeghi's formalization of MRSTT, with attribution
-- and licenses retained in the individual proof files.
-- https://github.com/razeghi71/SingmasterBounds/tree/6bbbb9385706b1188192799e5a863deb31f4d0e1
-- The existing fixed-window input follows from the general mixed-phase estimate.
-- We expose the stronger reusable estimate because the published MRSTT formal
-- transfer uses several scales and power savings, not just that special case.

namespace OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R2
open Real Filter Finset
open scoped Asymptotics

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
      ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (X N M a b : ℝ) (j : ℕ), 2 ≤ X → 2 ≤ j →
        (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ) →
        |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
        |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
        X ≤ a → a ≤ b → b ≤ X + X / Real.log X ^ (100 : ℝ) →
        ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * (π : ℂ) * Complex.I * ((N / n + M / (n : ℝ) ^ j : ℝ) : ℂ))‖ ≤
          C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log X ^ (B * A) +
            X / Real.log X ^ A)

def H2 : Prop :=
  (∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
    fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10))) →
  (∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (X N M a b : ℝ) (j : ℕ), 2 ≤ X → 2 ≤ j →
      (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      X ≤ a → a ≤ b → b ≤ X + X / Real.log X ^ (100 : ℝ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * (π : ℂ) * Complex.I * ((N / n + M / (n : ℝ) ^ j : ℝ) : ℂ))‖ ≤
        C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log X ^ (B * A) +
          X / Real.log X ^ A)) →
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ P₀ : ℝ, ∀ (P N M : ℝ) (j : ℕ), P₀ ≤ P → 1 ≤ j →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    ‖(((Finset.Icc ⌈P⌉₊ ⌊P + P / Real.log P ^ (100 : ℝ)⌋₊).filter Nat.Prime).card : ℂ)⁻¹ * ∑ p ∈ ((Finset.Icc ⌈P⌉₊ ⌊P + P / Real.log P ^ (100 : ℝ)⌋₊).filter Nat.Prime), Complex.exp (2 * (π : ℂ) * Complex.I * ((N / p + M / (p : ℝ) ^ j : ℝ) : ℂ)) -
        ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ *
          ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), Complex.exp (2 * (π : ℂ) * Complex.I * ((N / t + M / t ^ j : ℝ) : ℂ))‖ ≤
      1 / Real.log P ^ (99 : ℝ)

def H3 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ P₀ : ℝ, ∀ (P N M : ℝ) (j : ℕ), P₀ ≤ P → 1 ≤ j →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    ‖(((Finset.Icc ⌈P⌉₊ ⌊P + P / Real.log P ^ (100 : ℝ)⌋₊).filter Nat.Prime).card : ℂ)⁻¹ * ∑ p ∈ ((Finset.Icc ⌈P⌉₊ ⌊P + P / Real.log P ^ (100 : ℝ)⌋₊).filter Nat.Prime), Complex.exp (2 * (π : ℂ) * Complex.I * ((N / p + M / (p : ℝ) ^ j : ℝ) : ℂ)) -
        ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ *
          ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), Complex.exp (2 * (π : ℂ) * Complex.I * ((N / t + M / t ^ j : ℝ) : ℂ))‖ ≤
      1 / Real.log P ^ (99 : ℝ)) →
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 1 < t → ∃ A : Finset (ℕ × ℕ), A.card ≤ 2 ∧
    ∀ p ∈ Singmaster.solutions t, exp (log (p.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (p.2 : ℝ) → 2 * p.2 ≤ p.1 → p ∈ A
 
theorem main : H1 → H2 → H3 → OMA.R_Singmaster_singmaster_R1_H2_R1.H3 := by
  intro hfull transfer bound hprime _
  exact bound (transfer hprime hfull)

end OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R2
