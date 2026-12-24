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

theorem OMA.solution : OMA.R_arxiv_2010_14320_R1_H4_R1.H1 := by
  intro n k u z p B
  constructor
  · unfold B
    rw [drop_coeff,zero_add]
  intro i hi
  let R := ∏ j ∈ (range n).erase i, (X + C (u-z j))
  have upd (w : ℂ) : p (Function.update z i w) = (X+C (u-w))*R := by
    have eq : (∏ j ∈ (range n).erase i, (X + C (u-Function.update z i w j))) = R :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    unfold p
    rw [← mul_prod_erase _ _ hi,eq,Function.update_self]
  have hv := upd (z i)
  rw [Function.update_eq_self] at hv
  have h0 : B.coeff 0 = (p z).coeff k := by unfold B; rw [drop_coeff,zero_add]
  rw [h0]
  unfold B
  rw [hv,split_factor,eval_add,eval_mul,eval_add,eval_X,eval_C,eval_C,upd,upd]
  simp only [add_mul,coeff_add,coeff_C_mul]
  ring
