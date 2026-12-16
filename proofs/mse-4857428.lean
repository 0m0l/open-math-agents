import OMAStatements.S_mse_4857428

/-! Euler's gamma sequences have a common nonzero factorial factor.
Canceling it with the division identities gives the required quotient at
every index. The earlier Lean proof is due to @Kay0k1.
-/

open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mse_4857428.main := by
  intro z θ hz _
  dsimp only
  let w := Complex.exp ((θ : ℂ) * Complex.I) * z
  refine ((Complex.GammaSeq_tendsto_Gamma w).div
    (Complex.GammaSeq_tendsto_Gamma z) (Complex.Gamma_ne_zero hz)).congr (fun n => ?_)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change Complex.GammaSeq w n / Complex.GammaSeq z n = _
  rw [Complex.GammaSeq, Complex.GammaSeq]
  rw [div_div_div_comm, mul_div_mul_right _ _ hf, div_div_eq_mul_div]
