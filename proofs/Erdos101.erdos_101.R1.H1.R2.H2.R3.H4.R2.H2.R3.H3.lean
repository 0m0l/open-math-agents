import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3
import Mathlib

/-! Heavy vertices: the degree sum is `4 |A|`, vertices of degree below `2δn` contribute at most
`2δn · |S| ≤ 2δn²`, so heavy vertices carry at least `2δn²`; each degree is at most `n`, so there
are at least `2δn` heavy vertices. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H3 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H3
  intro δ hδ n S A hSn hsum hdeg hA
  intro H
  set d : _ → ℝ := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ) with hd
  have hsumR : ∑ p ∈ S, d p = 4 * (A.card : ℝ) := by
    simp only [hd]; exact_mod_cast hsum
  have hSn' : (S.card : ℝ) ≤ n := by exact_mod_cast hSn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hsplit : ∑ p ∈ H, d p + ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p
      = ∑ p ∈ S, d p := Finset.sum_filter_add_sum_filter_not S _ _
  have hlow : ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p ≤
      (S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p)).card * (2 * δ * n) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    exact le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2)
  have hcardle : ((S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p)).card : ℝ) ≤ n :=
    le_trans (by exact_mod_cast Finset.card_filter_le _ _) hSn'
  have hlow2 : ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p ≤ n * (2 * δ * n) :=
    le_trans hlow (mul_le_mul_of_nonneg_right hcardle (by positivity))
  have hsumH : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, d p := by nlinarith
  refine ⟨?_, hsumH⟩
  have hup : ∑ p ∈ H, d p ≤ (H.card : ℝ) * n := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    have := hdeg p (Finset.mem_filter.mp hp).1
    exact le_trans (by simp only [hd]; exact_mod_cast this) hSn'
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have : 2 * δ * (n : ℝ) * n ≤ (H.card : ℝ) * n := by nlinarith
    exact le_of_mul_le_mul_right this hpos
