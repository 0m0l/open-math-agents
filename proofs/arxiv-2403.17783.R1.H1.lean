import OMAReductions.R_arxiv_2403_17783_R1

theorem OMA.solution : OMA.R_arxiv_2403_17783_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C, ?_⟩
  intro n hn G hG S x hS
  set s := Nat.card (MulAction.stabilizer G x)
  have h' : ((S.card : ℝ)) ^ 2 ≤ (C : ℝ) * (s : ℝ) ^ 2 * (n : ℝ) := by
    exact_mod_cast hC n hn G hG S x hS
  simpa [Real.sqrt_mul, Real.sqrt_sq] using le_trans (le_abs_self _) (Real.abs_le_sqrt h')
