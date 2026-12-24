import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

open Real

-- The tail of the zeta(2) series beyond n = 1.
lemma zeta_two_tail :
    ∑' n : ℕ, ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have hz := hasSum_zeta_two
  have h := hz.summable.tsum_eq_add_tsum_ite 1
  rw [hz.tsum_eq] at h
  norm_num at h ⊢
  linarith

-- Lower bound for the L-function on the line Re s = 2.
lemma lower (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = 2 := by simp [hs]
  have hre1 : 1 < s.re := by rw [hre]; norm_num
  have hS : Summable (LSeries.term (fun n : ℕ => χ n) s) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre1
  have hL : χ.LFunction s = ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre1]
    rfl
  have hsplit := hS.tsum_eq_add_tsum_ite 1
  have h1 : LSeries.term (fun n : ℕ => χ n) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  set R : ℂ := ∑' n : ℕ, ite (n = 1) 0 (LSeries.term (fun n : ℕ => χ n) s n) with hR
  have hpt : ∀ n : ℕ, ‖ite (n = 1) 0 (LSeries.term (fun n : ℕ => χ n) s n)‖ ≤
      ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn1 : n = 1
    · simp [hn1]
    · rw [if_neg hn1, if_neg hn1, LSeries.norm_term_eq, hre]
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [if_neg hn0]
        have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
          apply Real.rpow_pos_of_pos
          exact_mod_cast Nat.pos_of_ne_zero hn0
        have hc : ‖χ (n : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have heq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by
          exact_mod_cast Real.rpow_natCast (n : ℝ) 2
        rw [heq] at hpos ⊢
        exact div_le_div_of_nonneg_right hc hpos.le
  have hzs : Summable (fun n : ℕ => ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hasSum_zeta_two.summable
    · split_ifs <;> positivity
    · split_ifs
      · positivity
      · exact le_rfl
  have hns : Summable (fun n : ℕ => ‖ite (n = 1) 0 (LSeries.term (fun n : ℕ => χ n) s n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt hzs
  have hRle : ‖R‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [hR, ← zeta_two_tail]
    exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hpt hzs)
  rw [hL, hsplit, h1]
  have htri : ‖(1 : ℂ)‖ - ‖R‖ ≤ ‖(1 : ℂ) + R‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-R)
    simpa [sub_neg_eq_add] using this
  rw [norm_one] at htri
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  refine ⟨2 - Real.pi ^ 2 / 6, ?_, ?_⟩
  · have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  · intro d _ χ t
    exact OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.lower d χ t
