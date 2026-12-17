import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1
import Mathlib

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H1_R1

open Finset Real Filter BigOperators

private lemma pow_exp_lower (n : ℕ) :
    (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
  have h : 2 ≤ exp (1 : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h n

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a e : ℕ, 0 < e ∧ ∀ i < 5, a + i * e ∈ S) →
    (2 : ℝ) ≤ ((S.card : ℝ) / (4 * (N : ℝ))) ^ 4 * (2 * (N : ℝ)) →
    ∃ (P₀ : ℕ) (_ : Fact P₀.Prime) (ξ : ZMod P₀ → ZMod P₀ → ZMod P₀), 5 ≤ P₀ ∧ 2 * N < P₀ ∧ P₀ ≤ 4 * N ∧
      let E : Finset (ZMod P₀) := S.image (fun x : ℕ => (x : ZMod P₀))
      let α : ℝ := (E.card : ℝ) / (P₀ : ℝ)
      let f : ZMod P₀ → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      E.card = S.card ∧
      (¬ ∃ a d : ZMod P₀, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod P₀) * d ∈ E) ∧
      (P₀ : ℝ) ^ 4 * (α ^ 5 / 8) ^ 16 ≤ ∑ u : ZMod P₀, ∑ v : ZMod P₀,
        ‖∑ x : ZMod P₀, ((f x * f (x+u) * f (x+v) * f (x+u+v) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ u v).val : ℕ) : ℂ) / (P₀ : ℂ))‖ ^ 2

def H2 : Prop :=
  ∃ (α ν c L K₀ T₀ B₀ : ℝ), 0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < L ∧ 0 < K₀ ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S) →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T₀ < p → B₀ ≤ Real.log (Real.log (N : ℝ)) - K₀ * p ^ (1 - (ν - α) / 2) →
        (∃ (P₀ : ℕ) (_ : Fact P₀.Prime) (ξ : ZMod P₀ → ZMod P₀ → ZMod P₀), 5 ≤ P₀ ∧ 2 * N < P₀ ∧ P₀ ≤ 4 * N ∧
      let E : Finset (ZMod P₀) := S.image (fun x : ℕ => (x : ZMod P₀))
      let α : ℝ := (E.card : ℝ) / (P₀ : ℝ)
      let f : ZMod P₀ → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      E.card = S.card ∧
      (¬ ∃ a d : ZMod P₀, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod P₀) * d ∈ E) ∧
      (P₀ : ℝ) ^ 4 * (α ^ 5 / 8) ^ 16 ≤ ∑ u : ZMod P₀, ∑ v : ZMod P₀,
        ‖∑ x : ZMod P₀, ((f x * f (x+u) * f (x+v) * f (x+u+v) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ u v).val : ℕ) : ℂ) / (P₀ : ℂ))‖ ^ 2) →
        ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧ M < N ∧
          (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
          let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
          let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
          0 < U.card ∧ u + c * p ^ ν ≤ p ∧
            Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * p ^ α

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1.H1 := by
  intro embed inc
  obtain ⟨α, ν, c, L, K, T, B, ha, hav, hv, hc, hL, hK, step⟩ := inc
  refine ⟨α, ν, c, L, max K 8, max T 2, max B 8, ha, hav, hv, hc, hL,
    hK.trans_le (le_max_left _ _), ?_⟩
  intro N S hN hS hpos hfree p hp hb
  let β := 1 - (ν - α) / 2
  change max T 2 < p at hp
  change max B 8 ≤ log (log (N : ℝ)) - max K 8 * p ^ β at hb
  have hp2 := (le_max_right T 2).trans_lt hp
  have hpow : sqrt p ≤ p ^ β := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    dsimp [β]; linarith
  have hmul := mul_le_mul_of_nonneg_right (le_max_right K 8) (Real.rpow_nonneg (by linarith : 0 ≤ p) β)
  have hbudget : 6 * sqrt p ≤ log (log (N : ℝ)) := by linarith [le_max_right B 8, sqrt_nonneg p]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hpos
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpeq : p = log (2 * (N : ℝ) / S.card) :=
    max_eq_right ((lt_max_iff.mp hp2).resolve_left (lt_irrefl _)).le
  have hlarge : 9 * p ≤ log (N : ℝ) := by
    have he := exp_le_exp.mpr hbudget
    rw [exp_log hlN, show 6 * sqrt p = 3 * sqrt p + 3 * sqrt p by ring, exp_add] at he
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 3 * sqrt p)
      (show 3 * sqrt p ≤ exp (3 * sqrt p) by linarith [add_one_le_exp (3 * sqrt p)])
    nlinarith [sq_sqrt (by linarith : 0 ≤ p)]
  have hN3 : 3 ≤ N := by
    exact_mod_cast (show (3 : ℝ) ≤ N by linarith [log_le_sub_one_of_pos hn])
  have hscale : 2 ≤ ((S.card : ℝ) / (4 * N)) ^ 4 * (2 * N) := by
    have hd : (S.card : ℝ) / (4 * N) = exp (-p) / 2 := by
      rw [exp_neg, hpeq, exp_log (by positivity)]
      field_simp
      <;> ring
    have he : 16 ≤ exp (log (N : ℝ) - 4 * p) :=
      (show (16 : ℝ) ≤ exp 4 by convert pow_exp_lower 4 using 1 <;> norm_num).trans
        (exp_le_exp.mpr (by linarith))
    rw [sub_eq_add_neg, exp_add, exp_log hn, show -(4 * p) = (4 : ℕ) * (-p) by push_cast; ring,
      Real.exp_nat_mul] at he
    rw [hd]
    linarith
  apply step N S hN hS hpos hfree ((le_max_left T 2).trans_lt hp)
  · linarith [le_max_left B 8, mul_le_mul_of_nonneg_right (le_max_left K 8) (Real.rpow_nonneg (by linarith : 0 ≤ p) β)]
  · exact embed N S hN3 hS hfree hscale

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H1_R1
