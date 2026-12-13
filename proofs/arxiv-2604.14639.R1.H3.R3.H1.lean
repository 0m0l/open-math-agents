import OMAReductions.R_arxiv_2604_14639_R1_H3_R3
import Mathlib

open OMA.S_arxiv_2604_14639

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R3.H1 := by
  intro l a m _ b c _ s _ _
  have d : 0 < (a:ℝ)^l := by positivity
  have e : (2:ℝ) ≤ 2^l := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ l by omega))
  have f : 1 < x m l a 1 := by
    have g : (a:ℝ)^l < ((m:ℝ)*a)^l := by
      apply pow_lt_pow_left₀ _ (by positivity) (by omega); nlinarith [show (2:ℝ) ≤ m by exact_mod_cast c,show (0:ℝ) < a by exact_mod_cast b]
    simp [x,Finset.sum_range_succ]; apply (one_lt_div (by positivity)).2; linarith
  by_cases g : s=0
  · simpa [g,x] using f
  by_cases i : s=m
  · have j : x m l a m = 1 := by
      unfold x; apply div_self; apply ne_of_gt
      apply Finset.sum_pos'; · intros; positivity
      · exact ⟨0,by simp,by simp⟩
    simpa [i,j] using f
  have p : m=3 := by omega
  have k : s=2 := by omega
  subst m; subst s
  have n : 1 + (3:ℝ)^l*((2:ℝ)^l-2) > 0 := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 3^l) (sub_nonneg.mpr e)]
  have o : ((a:ℝ)^2)^l = ((a:ℝ)^l)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  norm_num [x,Finset.sum_range_succ,mul_pow,o,Nat.choose]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_pos (show 0 < (2:ℝ)^l-1 by linarith) d, mul_pos n (sq_pos_of_pos d)]
