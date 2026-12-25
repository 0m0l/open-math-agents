import OMAStatements.S_mo_133642

/-!
Source: https://mathoverflow.net/questions/133642
Credit: @Kay0k1

Scalar logarithmic ODE on the universal cover z = exp w: the solution exp(a w) has deck multiplier exp(2 pi i a), and the degree p pullback raises that multiplier to its p-th power. This models the monodromy power law, not the full local Galois or Tannakian correspondence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133642.main := by
  intro a w p
  refine ⟨?_, ?_, ?_⟩
  · simpa [mul_comm] using ((hasDerivAt_id' w).const_mul a).cexp
  · rw [mul_add, Complex.exp_add]
  · rw [mul_add, mul_add, Complex.exp_add, ← Complex.exp_nat_mul]
    congr 2 <;> ring
