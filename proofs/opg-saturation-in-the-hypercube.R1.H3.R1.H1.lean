import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1
import Mathlib

open Filter
open scoped Topology
open OMA.S_opg_saturation_in_the_hypercube

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro hyp h3 m hm
  have hc : CauchySeq (fun d : ℕ => (sat (hypercube d) (hypercube m) : ℝ) / 2 ^ d) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨D, hD⟩ := hyp h3 m (k + 1) hm (by omega)
    refine ⟨D, fun n hn => ?_⟩
    have key := hD D n le_rfl hn
    try dsimp only
    rw [Real.dist_eq]
    generalize sat (hypercube D) (hypercube m) = a at key ⊢
    generalize sat (hypercube n) (hypercube m) = b at key ⊢
    obtain ⟨j, rfl⟩ : ∃ j, n = D + j := ⟨n - D, by omega⟩
    rw [Nat.add_sub_cancel_left] at key
    have hpow : (2 : ℝ) ^ (D + j) = 2 ^ j * 2 ^ D := by rw [pow_add]; ring
    have hdist : |(b : ℝ) - 2 ^ j * a| ≤ (Nat.dist (2 ^ j * a) b : ℝ) := by
      rcases le_total (2 ^ j * a) b with h | h
      · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
        push_cast
        have h' : ((2 ^ j * a : ℕ) : ℝ) ≤ b := by exact_mod_cast h
        push_cast at h'
        rw [abs_of_nonneg (by linarith)]
      · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
        push_cast
        have h' : (b : ℝ) ≤ ((2 ^ j * a : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        rw [abs_of_nonpos (by linarith)]
        ring_nf
        exact le_rfl
    have hP : (0 : ℝ) < 2 ^ (D + j) := by positivity
    have e : (b : ℝ) / 2 ^ (D + j) - a / 2 ^ D = ((b : ℝ) - 2 ^ j * a) / 2 ^ (D + j) := by
      rw [hpow]
      field_simp
    rw [e, abs_div, abs_of_pos hP, div_lt_iff₀ hP]
    have keyR : ((k : ℝ) + 1) * (Nat.dist (2 ^ j * a) b : ℝ) ≤ 2 ^ (D + j) := by
      exact_mod_cast key
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk' : 1 < ε * ((k : ℝ) + 1) := by
      rw [div_lt_iff₀ hk1] at hk
      linarith
    have h2 : (1 : ℝ) * 2 ^ (D + j) < ε * ((k : ℝ) + 1) * 2 ^ (D + j) :=
      mul_lt_mul_of_pos_right hk' hP
    have h3' : ((k : ℝ) + 1) * (Nat.dist (2 ^ j * a) b : ℝ) < ((k : ℝ) + 1) * (ε * 2 ^ (D + j)) := by
      nlinarith
    have h4 := lt_of_mul_lt_mul_left h3' hk1.le
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L, hL⟩
