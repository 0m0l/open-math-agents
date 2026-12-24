import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  refine ⟨6, by norm_num, ?_⟩
  intro x hx E hE q hq hqx
  let S := E.filter (fun p => p ∣ q)
  have hs : S ⊆ q.primeFactors := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hE p hp'.1, hp'.2, hq.ne'⟩
  have hd : (∏ p ∈ S, p) ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd q)
  have hl : 2 ^ S.card ≤ q := by
    calc
      2 ^ S.card ≤ ∏ p ∈ S, p :=
        Finset.pow_card_le_prod S id 2 (fun p hp => (hE p (Finset.mem_filter.mp hp).1).two_le)
      _ ≤ q := Nat.le_of_dvd hq hd
  have hlR : (2 : ℝ) ^ S.card ≤ (q : ℝ) := by exact_mod_cast hl
  have hlog : (S.card : ℝ) * Real.log 2 ≤ 3 * x := by
    calc
      _ = Real.log ((2 : ℝ) ^ S.card) := (Real.log_pow _ _).symm
      _ ≤ Real.log (Real.exp (3 * x)) :=
        Real.log_le_log (by positivity) (hlR.trans hqx)
      _ = _ := Real.log_exp _
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc : (0 : ℝ) ≤ S.card := by positivity
  change (S.card : ℝ) ≤ 6 * x
  have h := mul_le_mul_of_nonneg_left hlog2 hc
  linarith only [h, hlog]
