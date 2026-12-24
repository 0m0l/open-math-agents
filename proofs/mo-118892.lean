import OMAStatements.S_mo_118892
/-!
Source: https://mathoverflow.net/questions/118892
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Descent of the transfer identity for a finite split central factor. Lift the stable orbital integral and every weighted ordinary orbital integral to a product with the same finite nonempty central fibre. Prove equivalence of the two identities by summing and cancelling the fibre volume. This isolates the split counting-measure case only. It does not construct a simply connected cover or reverse endoscopy.
-/

theorem OMA.solution : type_of% @OMA.S_mo_118892.main := by
  intro Z I _ _ _ S Δ O
  have nz : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [mul_left_comm (Δ _) (Fintype.card Z : ℂ)]
  rw [← Finset.mul_sum, mul_right_inj' nz]
