import OMAStatements.S_arxiv_2310_19404
import Mathlib

open Polynomial

private lemma trigFact (k : ℕ) (j : Fin (k+1)) (x : ℝ) :
    Real.sin (Real.arctan x) ^ j.val * Real.cos (Real.arctan x) ^ (k-j.val) = x^j.val * Real.cos (Real.arctan x)^k := by
  have hc : Real.cos (Real.arctan x) ≠ 0 := by rw [Real.cos_arctan]; positivity
  have ht := Real.tan_arctan x
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc] at ht
  rw [ht, mul_pow, mul_assoc, ← pow_add]
  congr 2
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404.main := by
  intro k
  rw [linearIndependent_iff']
  intro s g h i hi
  let p : ℝ[X] := ∑ j ∈ s, monomial j.val (g j)
  have hp : p = 0 := by
    apply Polynomial.funext
    intro x
    have e := congrFun h (Real.arctan x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, trigFact, ← mul_assoc, ← Finset.sum_mul] at e
    have hc : Real.cos (Real.arctan x)^k ≠ 0 := by rw [Real.cos_arctan]; positivity
    simpa [p, eval_finset_sum, eval_monomial] using (mul_eq_zero.mp e).resolve_right hc
  have e := congrArg (fun q : ℝ[X] => q.coeff i.val) hp
  simpa [p, finset_sum_coeff, coeff_monomial, Fin.ext_iff.symm, hi] using e
