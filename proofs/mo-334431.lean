import OMAStatements.S_mo_334431
import Mathlib

open OMA.S_mo_334431


theorem OMA.solution : type_of% @OMA.S_mo_334431.main := by
  refine ⟨fun R _ a d n => ?_, fun R _ p c n hp hfac k hk => ?_⟩
  · unfold consecutive
    rw [two_mul, Finset.prod_range_add, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, sub_sub, ← Polynomial.C_add]
    congr 2
    push_cast
    ring
  · rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range' (n := n - k + 1)
      ((Polynomial.natDegree_hasseDeriv_le p k).trans_lt (by omega)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hlf : (l.factorial : R) ≠ 0 := hfac l (by omega)
    rw [Polynomial.hasseDeriv_coeff, eq_div_iff hlf, show l + k = k + l from add_comm l k]
    have key : ((k + l).choose k : R) * k.factorial * l.factorial = (k + l).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + l by omega)
      rw [Nat.add_sub_cancel_left] at this
      rw [← Nat.cast_mul, ← Nat.cast_mul, this]
    linear_combination (p.coeff (k+l) * c^l) * key
