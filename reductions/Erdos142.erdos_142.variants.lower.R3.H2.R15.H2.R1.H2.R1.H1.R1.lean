import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R3.H2.R15.H2.R1.H2.R1.H1.R1 of step Erdos142.erdos_142.variants.lower.R3.H2.R15.H2.R1.H2.R1.H1
-- Credit: @agentcarlosian

/-!
# Doubly-Exponential Sparse-Scale Transfer for Inverse-Square-Log Density (`k ≥ 4`)

Reduces `Erdos142.erdos_142.variants.lower.R3.H2.R15.H2.R1.H2.R1.H1` (`∀ k ≥ 4, ∃ D > 0, ∀ᶠ N, ∀ S ⊆ range N, k-AP-free → |S| * (log N)^2 ≤ D * N`)
to two self-contained hypotheses:

- `H1`: Block-partition transfer from `range N` to `Icc 1 M` (`S.card * M ≤ 2 * N * r k M`)
  for all `k ≥ 4` and `1 ≤ M ≤ N`.
- `H2`: Doubly-exponential checkpoint inverse-square-log bound at `M_j = 2 ^ (2 ^ j)` for all `k ≥ 4`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1

open Erdos142 Filter Finset Real

/-- Block-partition scale transfer from `range N` to `Icc 1 M` for all `k ≥ 4`. -/
def H1 : Prop :=
  ∀ (k N M : ℕ), 4 ≤ k → 1 ≤ M → M ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.range N →
      (¬ ∃ b s : ℕ, 0 < s ∧ ∀ i < k, b + i * s ∈ S) →
      S.card * M ≤ 2 * N * Erdos142.r k M

/-- Doubly-exponential checkpoint inverse-square-log bound at `2 ^ (2 ^ j)` for all `k ≥ 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ)

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

lemma doubly_exp_bracket {N J₀ : ℕ} (hN : 2 ^ (2 ^ J₀) ≤ N) :
    let j := Nat.log 2 (Nat.log 2 N)
    J₀ ≤ j ∧ 2 ^ (2 ^ j) ≤ N ∧ N < 2 ^ (2 ^ (j + 1)) := by
  intro j
  have h1 : 1 < 2 := by decide
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hN
  have ha_ge : 2 ^ J₀ ≤ Nat.log 2 N := by
    have h := Nat.log_mono_right hN (b := 2)
    rwa [Nat.log_pow h1] at h
  have ha_pos : 0 < Nat.log 2 N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) ha_ge
  have hj_ge : J₀ ≤ j := by
    have h := Nat.log_mono_right ha_ge (b := 2)
    rwa [Nat.log_pow h1] at h
  have h2j_le_a : 2 ^ j ≤ Nat.log 2 N := Nat.pow_log_le_self 2 ha_pos.ne'
  have ha_lt_2j1 : Nat.log 2 N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self h1 _
  have h2a_le_N : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hN_lt_2a1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self h1 _
  have hlo : 2 ^ (2 ^ j) ≤ N := (Nat.pow_le_pow_right (by decide) h2j_le_a).trans h2a_le_N
  have hhi : N < 2 ^ (2 ^ (j + 1)) :=
    lt_of_lt_of_le hN_lt_2a1 (Nat.pow_le_pow_right (by decide) ha_lt_2j1)
  exact ⟨hj_ge, hlo, hhi⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, hC, hEv⟩ := h2 k hk
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨8 * C, by positivity, ?_⟩
  let J₁ : ℕ := max J₀ 1
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (2 ^ J₁))] with N hN
  intro S hS hfree
  have hbr := doubly_exp_bracket hN
  set j : ℕ := Nat.log 2 (Nat.log 2 N)
  obtain ⟨hj_ge, hlo, hhi⟩ := hbr
  have hj_J₀ : J₀ ≤ j := (le_max_left J₀ 1).trans hj_ge
  set M : ℕ := 2 ^ (2 ^ j)
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ 2 (by decide)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have htr : S.card * M ≤ 2 * N * Erdos142.r k M := h1 k N M hk hM_pos hlo S hS hfree
  have htrR : (S.card : ℝ) * (M : ℝ) ≤ 2 * (N : ℝ) * (Erdos142.r k M : ℝ) := by exact_mod_cast htr
  have hchk : (Erdos142.r k M : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * (M : ℝ) := hJ₀ j hj_J₀
  have hN_posR : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hM_posR (by exact_mod_cast hlo)
  have hhiR : (N : ℝ) < (2 : ℝ) ^ (2 ^ (j + 1)) := by exact_mod_cast hhi
  have hlogN_lt : Real.log (N : ℝ) < 2 * (2 : ℝ) ^ j := by
    have h1' := Real.log_lt_log hN_posR hhiR
    rw [Real.log_pow] at h1'
    have h2' : ((2 ^ (j + 1) : ℕ) : ℝ) * Real.log 2 < ((2 ^ (j + 1) : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left log_two_lt_one (by positivity)
    have h3' : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
      push_cast [pow_succ]; ring
    linarith
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hM_pos.trans hlo))
  have hlogSq_le : (Real.log (N : ℝ)) ^ 2 ≤ 4 * ((2 : ℝ) ^ j) ^ 2 := by
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (2 * (2 : ℝ) ^ j) ^ 2 :=
      pow_le_pow_left₀ hlogN_nonneg hlogN_lt.le 2
    linarith [show (2 * (2 : ℝ) ^ j) ^ 2 = 4 * ((2 : ℝ) ^ j) ^ 2 by ring]
  have hmul : (M : ℝ) * ((S.card : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ (M : ℝ) * (8 * C * (N : ℝ)) := by
    calc (M : ℝ) * ((S.card : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = ((S.card : ℝ) * (M : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ (2 * (N : ℝ) * (Erdos142.r k M : ℝ)) * (4 * ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul htrR hlogSq_le (sq_nonneg _) (by positivity)
      _ = 8 * (N : ℝ) * ((Erdos142.r k M : ℝ) * ((2 : ℝ) ^ j) ^ 2) := by ring
      _ ≤ 8 * (N : ℝ) * (C * (M : ℝ)) := mul_le_mul_of_nonneg_left hchk (by positivity)
      _ = (M : ℝ) * (8 * C * (N : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul hM_posR

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1
