import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of Vinogradov–Korobov Dyadic Exponential Sum Bound
(`Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1`)

Splits the dyadic exponential sum bound `2 ≤ N ≤ |τ|^2` into:
1. `H1`: Pure Vinogradov–Korobov / VMVT range `2 ≤ N ≤ |τ|^(2/3)`.
2. `H2`: Elementary van der Corput / Kusmin–Landau range `|τ|^(2/3) ≤ N ≤ |τ|^2`.
-/

open Finset Real
open scoped BigOperators

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Vinogradov–Korobov dyadic exponential sum bound in the small/medium range `N ≤ |τ|^(2/3)`. -/
def H1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (τ : ℝ) (N M : ℕ), 3 ≤ |τ| → 2 ≤ N → N ≤ M → M ≤ 2 * N → (N : ℝ) ≤ |τ| ^ (2 / 3 : ℝ) →
      ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
        C * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)

/-- Elementary van der Corput / Kusmin–Landau dyadic exponential sum bound for `|τ|^(2/3) ≤ N ≤ |τ|^2`. -/
def H2 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (τ : ℝ) (N M : ℕ), 3 ≤ |τ| → 2 ≤ N → N ≤ M → M ≤ 2 * N →
      |τ| ^ (2 / 3 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ |τ| ^ 2 →
      ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
        C * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)

theorem main :
    H1 → H2 →
      OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨c₁, C₁, hc₁, hC₁, h1⟩ ⟨c₂, C₂, hc₂, hC₂, h2⟩
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_max_of_lt_left hC₁, ?_⟩
  intro τ N M hτ hN hNM hM2N hNτ
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hdiv_nn : 0 ≤ (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2 := by positivity
  by_cases hle : (N : ℝ) ≤ |τ| ^ (2 / 3 : ℝ)
  · have hb := h1 τ N M hτ hN hNM hM2N hle
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hexp : Real.exp (-c₁ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2) ≤
        Real.exp (-min c₁ c₂ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hmin : min c₁ c₂ ≤ c₁ := min_le_left _ _
      have : -(c₁ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) ≤
          -(min c₁ c₂ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hmin hdiv_nn)
      linarith [show -c₁ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2 =
          -(c₁ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) by ring,
        show -min c₁ c₂ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2 =
          -(min c₁ c₂ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) by ring]
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg N)) hexp
      (Real.exp_pos _).le (by positivity))
  · push Not at hle
    have hb := h2 τ N M hτ hN hNM hM2N hle.le hNτ
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hexp : Real.exp (-c₂ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2) ≤
        Real.exp (-min c₁ c₂ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hmin : min c₁ c₂ ≤ c₂ := min_le_right _ _
      have : -(c₂ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) ≤
          -(min c₁ c₂ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hmin hdiv_nn)
      linarith [show -c₂ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2 =
          -(c₂ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) by ring,
        show -min c₁ c₂ * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2 =
          -(min c₁ c₂ * ((Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) by ring]
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg N)) hexp
      (Real.exp_pos _).le (by positivity))

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
