import OMAReductions.R_arxiv_2108_02185_R1_H3_R1
import Mathlib
open MeasureTheory Finset OMA.S_arxiv_2108_02185

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1_H3_R1.H1 := by
  intro n d x i hx a b c e p q det hq he
  have coeff : a*q - c*p ≠ 0 := by
    intro hz
    have H := sub_eq_zero.mp hz
    have h : (a:ℝ)*(q:ℝ) = (c:ℝ)*(p:ℝ) := congrArg Subtype.val H
    have z : (a:ℝ) * x i * q = (c:ℝ) * x i * p := by
      linear_combination x i * h
    have bq : b*q = e*p := by
      apply Subtype.ext
      change (b:ℝ)*q = (e:ℝ)*p
      linarith only [he,z]
    apply det
    apply mul_right_cancel₀ hq
    linear_combination e * H - c * bq
  have bad : ((a*q-c*p:_) : ℝ) * x i = ((e*p-b*q:_) : ℝ) := by
    change ((a:ℝ)*q-(c:ℝ)*p)*x i = (e:ℝ)*p-(b:ℝ)*q
    linarith only [he]
  have tr := hx.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp)
  apply tr
  apply IsAlgebraic.of_mul
    (mem_nonZeroDivisors_of_ne_zero (show ((a*q-c*p:_) : ℝ) ≠ 0 from
      fun t => coeff (Subtype.ext t))) (isAlgebraic_algebraMap (a*q-c*p))
  rw [bad]
  exact isAlgebraic_algebraMap (e*p-b*q)
