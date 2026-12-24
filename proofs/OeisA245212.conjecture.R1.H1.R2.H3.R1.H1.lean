import OMAReductions.R_OeisA245212_conjecture_R1_H1_R2_H3_R1

-- Step OeisA245212.conjecture.R1.H1.R2.H3.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R2.H3.R1
-- Credit: @nithinlw
-- H1 := ∀ h : ℕ, 0 < h → (∑ d ∈ h.divisors, d * d.divisors.card) < 2 * (h * σ 0 h) →     σ 1 h < 4 * h

namespace OMA.S4H

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem card_anti (n : ℕ) : n.divisorsAntidiagonal.card = n.divisors.card := by
  rw [← Nat.map_div_right_divisors, card_map]

theorem idid (n : ℕ) :
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) * ArithmeticFunction.id) n = n * σ 0 n := by
  rw [mul_apply, sigma_zero_apply, ← card_anti, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  simp [ArithmeticFunction.id_apply, hx.1]

theorem moment_eq (n : ℕ) :
    (∑ d ∈ n.divisors, d * d.divisors.card) =
      ((ArithmeticFunction.id : ArithmeticFunction ℕ) * σ 1) n := by
  have h1 : (σ 1 : ArithmeticFunction ℕ) = ArithmeticFunction.zeta * ArithmeticFunction.id := by
    rw [← zeta_mul_pow_eq_sigma, pow_one_eq_id]
  have : (ArithmeticFunction.id : ArithmeticFunction ℕ) * σ 1 =
      ((ArithmeticFunction.id : ArithmeticFunction ℕ) * ArithmeticFunction.id) * ArithmeticFunction.zeta := by
    rw [h1]; ring
  rw [this, mul_zeta_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [idid, sigma_zero_apply]

theorem sigma_submul (a b : ℕ) : σ 1 (a * b) ≤ σ 1 a * σ 1 b := by
  simp only [sigma_one_apply]
  rw [Nat.divisors_mul, sum_mul_sum, Finset.mul_def, ← sum_product']
  exact sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

theorem main (h : ℕ) (hpos : 0 < h)
    (hf : (∑ d ∈ h.divisors, d * d.divisors.card) < 2 * (h * σ 0 h)) : σ 1 h < 4 * h := by
  by_contra hc
  rw [not_lt] at hc
  rw [moment_eq] at hf
  have e1 : ((ArithmeticFunction.id : ArithmeticFunction ℕ) * σ 1) h =
      ∑ x ∈ h.divisorsAntidiagonal, x.1 * σ 1 x.2 := by
    rw [mul_apply]; rfl
  have e2 : ((ArithmeticFunction.id : ArithmeticFunction ℕ) * σ 1) h =
      ∑ x ∈ h.divisorsAntidiagonal, σ 1 x.1 * x.2 := by
    rw [mul_comm, mul_apply]; rfl
  have key : ∀ x ∈ h.divisorsAntidiagonal, 4 * h ≤ x.1 * σ 1 x.2 + σ 1 x.1 * x.2 := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hs := sigma_submul x.1 x.2
    rw [hx.1] at hs
    have hPQ : h * σ 1 h ≤ (x.1 * σ 1 x.2) * (σ 1 x.1 * x.2) := by
      have : (x.1 * σ 1 x.2) * (σ 1 x.1 * x.2) = (x.1 * x.2) * (σ 1 x.1 * σ 1 x.2) := by ring
      rw [this, hx.1]; exact Nat.mul_le_mul_left _ hs
    generalize x.1 * σ 1 x.2 = P at hPQ ⊢
    generalize σ 1 x.1 * x.2 = Q at hPQ ⊢
    have h4 : 4 * h * h ≤ P * Q := le_trans (by nlinarith) hPQ
    nlinarith [sq_nonneg ((P : ℤ) - Q), sq_nonneg ((P : ℤ) + Q - 4 * h)]
  have hsum := sum_le_sum key
  rw [sum_add_distrib, ← e1, ← e2, sum_const, card_anti, smul_eq_mul] at hsum
  rw [sigma_zero_apply] at hf
  nlinarith

end OMA.S4H

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R2_H3_R1.H1 := by
  intro h hpos hf
  exact OMA.S4H.main h hpos hf
