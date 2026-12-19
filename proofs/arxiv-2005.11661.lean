import OMAStatements.S_arxiv_2005_11661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_11661.main := by
  intro ν η ξ₁ ξ₂ hν hη hξ lam h
  set a : ℝ := η * ξ₁ ^ 2 + ν * ξ₂ ^ 2 with ha
  set b : ℝ := ν * η * ξ₁ ^ 2 * ξ₂ ^ 2 + ξ₁ ^ 2 / (ξ₁ ^ 2 + ξ₂ ^ 2) with hb
  have ha0 : 0 < a := by
    by_cases h1 : ξ₁ = 0
    · have h2 : ξ₂ ≠ 0 := by
        intro h2; exact hξ (by rw [h1, h2])
      have : 0 < ξ₂ ^ 2 := by positivity
      have : 0 ≤ ξ₁ ^ 2 := sq_nonneg _
      rw [ha]; nlinarith
    · have : 0 < ξ₁ ^ 2 := by positivity
      have : 0 ≤ ξ₂ ^ 2 := sq_nonneg _
      rw [ha]; nlinarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
  set x := lam.re
  set y := lam.im
  have e1 : x ^ 2 - y ^ 2 + a * x + b = 0 := by linear_combination hre
  have e2 : y * (2 * x + a) = 0 := by linear_combination him
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · rcases mul_eq_zero.mp e2 with hy | hx
    · rw [hy] at e1
      have hu : (2 * x + a) ^ 2 ≤ a ^ 2 / 4 := by nlinarith
      nlinarith
    · linarith
  · have hy : y = 0 := by
      rcases mul_eq_zero.mp e2 with hy | hx
      · exact hy
      · exfalso
        have hx' : x = -a / 2 := by linarith
        rw [hx'] at e1
        nlinarith [sq_nonneg y]
    refine ⟨hy, ?_⟩
    rw [hy] at e1
    have hu : a ^ 2 / 4 < (2 * x + a) ^ 2 := by nlinarith
    rcases le_or_gt 0 (2 * x + a) with hpos | hneg
    · right
      have h1 : a / 2 < 2 * x + a := by nlinarith
      refine ⟨by linarith, ?_⟩
      rw [le_div_iff₀ ha0]
      nlinarith [sq_nonneg x]
    · left
      have h1 : 2 * x + a < -(a / 2) := by nlinarith
      linarith
