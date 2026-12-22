import OMAStatements.S_arxiv_2605_21769
import Mathlib

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_21769.main := by
  intro n hn l hl1 hl0
  have hu : 0 < 1 + l := by linarith
  have hune : (1 + l) ≠ 0 := ne_of_gt hu
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set A : ℝ := (n : ℝ) - 1 + l / (1 + l) with hAdef
  set B : ℝ := (n : ℝ) + 1 - 3 * l / (1 + l) with hBdef
  have hg : ∀ p, OMA.S_arxiv_2605_21769.gamma0 n l p = A * p ^ 2 - B * p - 2 := fun p => rfl
  have hB : 0 < B := by
    have : 3 * l / (1 + l) < 0 := div_neg_of_neg_of_pos (by linarith) hu
    simp only [hBdef]; linarith
  have hAu : A * (1 + l) = (n : ℝ) * (1 + l) - 1 := by
    simp only [hAdef]; field_simp; ring
  have h1 : OMA.S_arxiv_2605_21769.gamma0 n l 1 = -4 / (1 + l) := by
    unfold OMA.S_arxiv_2605_21769.gamma0
    field_simp; ring
  have h1neg : A - B - 2 < 0 := by
    have := hg 1
    rw [h1] at this
    have h4 : -4 / (1 + l) < 0 := div_neg_of_neg_of_pos (by norm_num) hu
    nlinarith
  refine ⟨h1, ?_, ?_⟩
  · intro hl p hp
    have hnl : (n : ℝ) * (1 + l) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hl hnpos.le
      have h2 : (n : ℝ) * (-1 + 1 / (n : ℝ)) = -(n : ℝ) + 1 := by
        rw [mul_add, mul_one_div_cancel hnpos.ne']; ring
      nlinarith
    have hA : A ≤ 0 := by
      by_contra hc
      push_neg at hc
      nlinarith
    rw [hg]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg p), mul_pos hB (by linarith : (0:ℝ) < p)]
  · intro hl
    have hnl : 1 < (n : ℝ) * (1 + l) := by
      have := mul_lt_mul_of_pos_left hl hnpos
      have h2 : (n : ℝ) * (-1 + 1 / (n : ℝ)) = -(n : ℝ) + 1 := by
        rw [mul_add, mul_one_div_cancel hnpos.ne']; ring
      nlinarith
    have hA : 0 < A := by
      by_contra hc
      push_neg at hc
      nlinarith
    have hD : 0 ≤ B ^ 2 + 8 * A := by positivity
    set s := Real.sqrt (B ^ 2 + 8 * A) with hs
    have hs2 : s ^ 2 = B ^ 2 + 8 * A := Real.sq_sqrt hD
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    set q := (B + s) / (2 * A) with hqdef
    have hqA : 2 * A * q = B + s := by
      simp only [hqdef]; field_simp
    have hq0 : 0 < q := by
      simp only [hqdef]; positivity
    have hqroot : A * q ^ 2 - B * q - 2 = 0 := by
      have : A * (A * q ^ 2 - B * q - 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have ht : (A * q - B) * q = 2 := by nlinarith
    have htpos : 0 < A * q - B := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hq0.le]
    have hfac : ∀ p, A * p ^ 2 - B * p - 2 = (p - q) * (A * p + (A * q - B)) := by
      intro p; nlinarith
    refine ⟨q, ⟨hq0, by rw [hg]; exact hqroot, ?_⟩, ?_, ?_⟩
    · intro r hr hr0
      rw [hg, hfac] at hr0
      rcases mul_eq_zero.mp hr0 with h | h
      · linarith
      · linarith [mul_pos hA hr]
    · have h1f := hfac 1
      by_contra hc; push_neg at hc
      have ha : (0:ℝ) ≤ 1 - q := by linarith
      have hb : (0:ℝ) ≤ A * 1 + (A * q - B) := by
        rw [mul_one]; exact (add_pos hA htpos).le
      have h0 : (0:ℝ) ≤ (1 - q) * (A * 1 + (A * q - B)) := mul_nonneg ha hb
      rw [← h1f] at h0
      have h1e : A * 1 ^ 2 - B * 1 - 2 = A - B - 2 := by ring
      rw [h1e] at h0
      exact absurd h1neg (not_lt.mpr h0)
    · intro p hp hpq
      rw [hg, hfac]
      apply mul_neg_of_neg_of_pos
      · linarith
      · linarith [mul_pos hA (by linarith : (0:ℝ) < p)]
