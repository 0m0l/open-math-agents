import OMAStatements.S_mo_223775
import Mathlib
open OMA.S_mo_223775
private lemma productBound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=1) : a*b*c ≤ 1/27 := by
  have H := mul_nonneg (sq_nonneg (a-b)) hc
  have I := mul_nonneg (sq_nonneg (3*c-1)) (show 0 ≤ 4-3*c by linarith)
  rw [show b=1-c-a by linarith] at H ⊢
  nlinarith
private lemma ls (x : Fin 3 → ℝ) : len x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
private lemma ln0 (x : Fin 3 → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _
private lemma dotbd (x y : Fin 3 → ℝ) : |x 0*y 0+x 1*y 1+x 2*y 2| ≤ len x * len y := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (ln0 x) (ln0 y))
  rw [sq_abs, mul_pow, ls x, ls y]
  nlinarith only [sq_nonneg (x 0*y 1-x 1*y 0), sq_nonneg (x 0*y 2-x 2*y 0), sq_nonneg (x 1*y 2-x 2*y 1)]
private lemma bound (x y z : Fin 3 → ℝ) (h : len x + len y + len z = 1) : |Matrix.det (Matrix.of ![x,y,z])| / 6 ≤ 1/162 := by
  let w : Fin 3 → ℝ := ![y 1*z 2-y 2*z 1,y 2*z 0-y 0*z 2,y 0*z 1-y 1*z 0]
  have W : len w ≤ len y * len z := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (ln0 y) (ln0 z))
    rw [mul_pow, ls w, ls y, ls z]
    simp [w, Matrix.cons_val_two]
    nlinarith only [sq_nonneg (y 0*z 0+y 1*z 1+y 2*z 2)]
  have D := (dotbd x w).trans (mul_le_mul_of_nonneg_left W (ln0 x))
  rw [← mul_assoc] at D
  have P := D.trans (productBound _ _ _ (ln0 x) (ln0 y) (ln0 z) h)
  have e : Matrix.det (Matrix.of ![x,y,z]) = x 0*w 0+x 1*w 1+x 2*w 2 := by simp [Matrix.det_fin_three,w, Matrix.cons_val_two]; ring
  rw [e]; linarith only [P]

theorem OMA.solution : type_of% @OMA.S_mo_223775.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D h
    have e : Matrix.det (Matrix.of ![B-A,C-A,D-A]) = Matrix.det (Matrix.of ![B-A,C-B,D-C]) := by
      simp [Matrix.det_fin_three, Pi.sub_apply]; ring
    rw [e]; exact bound _ _ _ h
  · refine ⟨0, ![1/3,0,0], ![1/3,1/3,0], ![1/3,1/3,1/3], ?_⟩
    norm_num [len, Matrix.det_fin_three, Matrix.cons_val_two, Real.sqrt_div]
  · intro O A B C h; exact bound _ _ _ h
  · refine ⟨0, ![1/3,0,0], ![0,1/3,0], ![0,0,1/3], ?_⟩
    norm_num [len, Matrix.det_fin_three, Matrix.cons_val_two, Real.sqrt_div]
