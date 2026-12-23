import OMAReductions.R_arxiv_2010_14320_R1_H4_R1
import Mathlib
open Polynomial Finset

private theorem drop_coeff (k : ℕ) (p : ℂ[X]) (m : ℕ) :
    (divX^[k] p).coeff m = p.coeff (m+k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih, show m + 1 + k = m + (k+1) by omega]

private theorem split_factor (k : ℕ) (p : ℂ[X]) (b : ℂ) :
    divX^[k] ((X+C b)*p) =
      (X+C b)*divX^[k] p + C ((X*p).coeff k) := by
  ext m
  rw [drop_coeff,add_mul,coeff_add,coeff_C_mul,coeff_add,add_mul,coeff_add,
    coeff_C_mul,drop_coeff]
  cases m with
  | zero => simp [add_comm]
  | succ m =>
    rw [show m+1+k = m+k+1 by omega,coeff_X_mul,coeff_X_mul,drop_coeff]
    simp

private theorem commute_derivative (k : ℕ) (p : ℂ[X]) :
    derivative (divX^[k] p) + C (k:ℂ)*divX (divX^[k] p) = divX^[k] (derivative p) := by
  ext m
  rw [coeff_add,coeff_derivative,coeff_C_mul,coeff_divX,drop_coeff,drop_coeff,
    coeff_derivative,show m+1+k = m+k+1 by omega]
  push_cast
  ring

theorem OMA.solution : OMA.R_arxiv_2010_14320_R1_H4_R1.H2 := by
  intro n k u z p B w hw hn
  let R := fun i => ∏ j ∈ (range n).erase i, (X + C (u-z j))
  have der : derivative p = ∑ i ∈ range n, R i := by
    unfold p R
    rw [derivative_prod_finset]
    simp
  have eq : divX^[k] (derivative p) = ∑ i ∈ range n, divX^[k] (R i) := by
    rw [der]
    ext m
    simp only [drop_coeff,finsetSum_coeff]
  have drop : (B.eval w - B.coeff 0) / w = (divX B).eval w := by
    have h := congrArg (eval w) (divX_mul_X_add B)
    rw [eval_add,eval_mul,eval_X,eval_C] at h
    exact (div_eq_iff hw).mpr (by linear_combination -h)
  rw [drop, ← eval_C (x := w) (a := (k:ℂ)), ← eval_mul, ← eval_add]
  unfold B
  rw [commute_derivative,eq,eval_finsetSum]
  refine sum_congr rfl ?_
  intro i hi
  have fac : p = (X+C (u-z i))*R i := (mul_prod_erase _ _ hi).symm
  rw [fac,split_factor]
  simp only [eval_add,eval_mul,eval_X,eval_C]
  symm
  apply (div_eq_iff (sub_ne_zero.mpr (hn i hi))).mpr
  ring
