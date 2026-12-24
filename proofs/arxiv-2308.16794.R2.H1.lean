import OMAReductions.R_arxiv_2308_16794_R2
import Mathlib

private theorem factor (a x : ℝ) (ha : 0 < a) (hb : a < 1 / 2) (hx : 0 ≤ x) :
    (x+1-a)/(x+a) < (2*x+1-a)/(2*x+a) * ((2*x+2-a)/(2*x+1+a)) := by
  field_simp
  have t := mul_pos (mul_pos ha (show 0 < 1-a by linarith)) (show 0 < 1-2*a by linarith)
  linarith only [t]

theorem OMA.solution : OMA.R_arxiv_2308_16794_R2.H1 := by
  intro a L ha hb init step
  have pos (n : ℕ) : 0 < L n := by
    induction n with
    | zero => rw [init]; norm_num
    | succ n ih =>
      rw [step]
      have h : 0 < (n : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity
  let r := 1 - (1-2*a)/(2-a)
  have base : L 1 = r * L (2*1) := by
    change L 1 = r * L (1+1)
    rw [step 1]
    unfold r
    push_cast
    have h : 0 < 2-a := by linarith
    field_simp
    ring
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨base.le, by omega⟩
  | succ n hn ih =>
    have h : L (n+1) < r * L (2*(n+1)) := by
      have q := factor a n ha hb (Nat.cast_nonneg n)
      have m := mul_lt_mul_of_pos_left q (pos n)
      have pn : 0 < 2*(n : ℝ)+1-a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have pm : 0 < 2*(n : ℝ)+2-a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have b := mul_le_mul_of_nonneg_right ih.1 (show
        0 ≤ (2*(n : ℝ)+1-a)/(2*n+a) * ((2*n+2-a)/(2*n+1+a)) by positivity)
      rw [show 2*(n+1) = 2*n+1+1 by omega, step (2*n+1), step (2*n), step n]
      push_cast
      have main := lt_of_lt_of_le m b
      rw [mul_div_assoc]
      apply lt_of_lt_of_eq main
      unfold r
      ring
    exact ⟨h.le, fun _ => h⟩
