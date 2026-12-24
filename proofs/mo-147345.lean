import OMAStatements.S_mo_147345
import Mathlib

/-- the total mass has derivative `∑ j (∑ i H i j) p j = 0`, hence is constant -/
theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hH hd hp t
  have hdiff : Differentiable ℝ (fun t => ∑ i : Fin n, p t i) :=
    Differentiable.fun_sum (fun i _ => hd i)
  refine is_const_of_deriv_eq_zero hdiff ?_ t 0
  intro s
  rw [deriv_fun_sum (fun i _ => (hd i) s)]
  simp only [hp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hH, zero_mul, Finset.sum_const_zero]
