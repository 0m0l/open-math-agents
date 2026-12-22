import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2.R1.H2
-- Credit: @tsik2011-dev

/-!
# Quadruply-exponential scale reduction (`m = 3 ^ (4 ^ t)`) and block-submultiplicativity for Erdos142

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1.H2` into:
1. `H1`: trivial bound `r 4 N ≤ N` and tiling block-submultiplicativity
   `∀ q N : ℕ, 0 < N → r 4 (q * N) ≤ q * r 4 N`.
2. `H2`: stretched-exponential upper bound for `r 4 (3 ^ (4 ^ t))` along `t ≥ t₀` (`1 ≤ t₀`).

Any dyadic scale `2 ^ j` (`j ≥ 1`) with `j ≥ 2 * t₀` satisfies `4 ^ t ≤ 2 ^ j ≤ 2 * 4 ^ t` for
`t = j / 2 ≥ t₀`, while finitely many small scales `j < 2 * t₀` are absorbed by adjusting `C`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2

open Erdos142 Real

/-- Trivial cardinality bound `r 4 N ≤ N` and tiling block-submultiplicativity. -/
def H1 : Prop :=
  (∀ N : ℕ, r 4 N ≤ N) ∧ (∀ q N : ℕ, 0 < N → r 4 (q * N) ≤ q * r 4 N)

/-- Stretched-exponential upper bound along quadruply-exponential ternary scales `3 ^ (4 ^ t)`. -/
def H2 : Prop :=
  ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ t : ℕ, t₀ ≤ t →
      (r 4 (3 ^ (4 ^ t)) : ℝ) ≤ C * (3 : ℝ) ^ (4 ^ t) * Real.exp (-c * ((4 ^ t : ℕ) : ℝ) ^ ε)

/-- Transfer stretched-exponential bounds from `3 ^ (4 ^ t)` (`t ≥ t₀`) to `3 ^ (2 ^ j)` (`j ≥ 1`). -/
theorem transfer_from_quadruply_spaced :
    H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨t₀, ht₀, C, c, ε, hC, hc, hε, hquad⟩ := h2
  let c' : ℝ := c / (2 : ℝ) ^ ε
  have hc' : 0 < c' := by positivity
  let C' : ℝ := max C (Real.exp (c' * ((2 ^ (2 * t₀) : ℕ) : ℝ) ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', c', ε, hC', hc', hε, fun j hj => ?_⟩
  by_cases hlt : j < 2 * t₀
  · have hr_le : (r 4 (3 ^ (2 ^ j)) : ℝ) ≤ (3 : ℝ) ^ (2 ^ j) := by
      exact_mod_cast h1.1 (3 ^ (2 ^ j))
    have hpow2 : 2 ^ j ≤ 2 ^ (2 * t₀) := Nat.pow_le_pow_right (by norm_num) hlt.le
    have hrpow : ((2 ^ j : ℕ) : ℝ) ^ ε ≤ ((2 ^ (2 * t₀) : ℕ) : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow2) hε.le
    have hexp_le :
        Real.exp (c' * ((2 ^ j : ℕ) : ℝ) ^ ε) ≤ Real.exp (c' * ((2 ^ (2 * t₀) : ℕ) : ℝ) ^ ε) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow hc'.le)
    have hC_ge : Real.exp (c' * ((2 ^ j : ℕ) : ℝ) ^ ε) ≤ C' :=
      hexp_le.trans (le_max_right _ _)
    have hadd0 : c' * ((2 ^ j : ℕ) : ℝ) ^ ε + -c' * ((2 ^ j : ℕ) : ℝ) ^ ε = 0 := by ring
    have hcancel :
        Real.exp (c' * ((2 ^ j : ℕ) : ℝ) ^ ε) * Real.exp (-c' * ((2 ^ j : ℕ) : ℝ) ^ ε) = 1 := by
      rw [← Real.exp_add, hadd0, Real.exp_zero]
    calc
      (r 4 (3 ^ (2 ^ j)) : ℝ)
          ≤ (3 : ℝ) ^ (2 ^ j) := hr_le
      _ = 1 * (3 : ℝ) ^ (2 ^ j) := (one_mul _).symm
      _ = (Real.exp (c' * ((2 ^ j : ℕ) : ℝ) ^ ε) * Real.exp (-c' * ((2 ^ j : ℕ) : ℝ) ^ ε)) *
            (3 : ℝ) ^ (2 ^ j) := by rw [hcancel]
      _ ≤ (C' * Real.exp (-c' * ((2 ^ j : ℕ) : ℝ) ^ ε)) * (3 : ℝ) ^ (2 ^ j) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C' * (3 : ℝ) ^ (2 ^ j) * Real.exp (-c' * ((2 ^ j : ℕ) : ℝ) ^ ε) := by ring
  · set t : ℕ := j / 2
    have ht_ge : t₀ ≤ t := by omega
    have h2t_le : 2 * t ≤ j := by omega
    have hj_le : j ≤ 2 * t + 1 := by omega
    have h4t_eq : 4 ^ t = 2 ^ (2 * t) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h4t_le : 4 ^ t ≤ 2 ^ j := h4t_eq ▸ Nat.pow_le_pow_right (by norm_num) h2t_le
    have h2j_le : 2 ^ j ≤ 2 * 4 ^ t := by
      calc 2 ^ j ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) hj_le
        _ = 2 * 2 ^ (2 * t) := by rw [pow_succ']
        _ = 2 * 4 ^ t := by rw [h4t_eq]
    have hmul3 : 3 ^ (2 ^ j - 4 ^ t) * 3 ^ (4 ^ t) = 3 ^ (2 ^ j) := by
      rw [← pow_add, Nat.sub_add_cancel h4t_le]
    have hsub :
        (r 4 (3 ^ (2 ^ j)) : ℝ) ≤
          ((3 ^ (2 ^ j - 4 ^ t) : ℕ) : ℝ) * (r 4 (3 ^ (4 ^ t)) : ℝ) := by
      exact_mod_cast hmul3 ▸ h1.2 (3 ^ (2 ^ j - 4 ^ t)) (3 ^ (4 ^ t)) (pow_pos (by norm_num) (4 ^ t))
    have hquad_t := hquad t ht_ge
    have hpow3 : ((3 ^ (2 ^ j - 4 ^ t) : ℕ) : ℝ) * (3 : ℝ) ^ (4 ^ t) = (3 : ℝ) ^ (2 ^ j) := by
      push_cast
      rw [← pow_add, Nat.sub_add_cancel h4t_le]
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hdiv : ((2 ^ j : ℕ) : ℝ) / 2 ≤ ((4 ^ t : ℕ) : ℝ) := by
      have hle : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((4 ^ t : ℕ) : ℝ) := by exact_mod_cast h2j_le
      linarith
    have hrpow : (((2 ^ j : ℕ) : ℝ) / 2) ^ ε ≤ ((4 ^ t : ℕ) : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hdiv hε.le
    rw [Real.div_rpow h2j_pos.le (by norm_num) ε] at hrpow
    have hexp :
        Real.exp (-c * ((4 ^ t : ℕ) : ℝ) ^ ε) ≤ Real.exp (-c' * ((2 ^ j : ℕ) : ℝ) ^ ε) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
      have heq : c * (((2 ^ j : ℕ) : ℝ) ^ ε / (2 : ℝ) ^ ε) = c' * ((2 ^ j : ℕ) : ℝ) ^ ε := by
        dsimp [c']
        ring
      linarith
    have hCC' : C ≤ C' := le_max_left _ _
    calc
      (r 4 (3 ^ (2 ^ j)) : ℝ)
          ≤ ((3 ^ (2 ^ j - 4 ^ t) : ℕ) : ℝ) * (r 4 (3 ^ (4 ^ t)) : ℝ) := hsub
      _ ≤ ((3 ^ (2 ^ j - 4 ^ t) : ℕ) : ℝ) *
            (C * (3 : ℝ) ^ (4 ^ t) * Real.exp (-c * ((4 ^ t : ℕ) : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hquad_t (by positivity)
      _ = C * (((3 ^ (2 ^ j - 4 ^ t) : ℕ) : ℝ) * (3 : ℝ) ^ (4 ^ t)) *
            Real.exp (-c * ((4 ^ t : ℕ) : ℝ) ^ ε) := by ring
      _ = C * (3 : ℝ) ^ (2 ^ j) * Real.exp (-c * ((4 ^ t : ℕ) : ℝ) ^ ε) := by rw [hpow3]
      _ ≤ C' * (3 : ℝ) ^ (2 ^ j) * Real.exp (-c' * ((2 ^ j : ℕ) : ℝ) ^ ε) := by
          refine mul_le_mul ?_ hexp (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hCC' (by positivity)

theorem main :
    H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1.H2 :=
  transfer_from_quadruply_spaced

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2
