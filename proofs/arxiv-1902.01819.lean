import OMAStatements.S_arxiv_1902_01819

-- Problem: Polynomial Invariants, Knot Homologies, and Higher Twist Numbers of Weaving Knots $W(3,n)$
-- Upstream: formal-conjectures statements/arxiv-1902.01819.lean:0 (declaration OMA.S_arxiv_1902_01819.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1902_01819 Polynomial in
theorem son16_inv (q : ℚ) (hq : q ≠ 0) : ∀ n : ℕ,
    aeval q (Coef n 0) = q ^ (2 * n) * aeval q⁻¹ (Coef n 0) ∧
    aeval q (Coef n 1) = -(q ^ (2 * n) / q) * aeval q⁻¹ (Coef n 1) ∧
    aeval q (Coef n 2) = -(q ^ (2 * n) / q) * aeval q⁻¹ (Coef n 2) ∧
    aeval q (Coef n 3) = (q ^ (2 * n) / q ^ 2) * aeval q⁻¹ (Coef n 3) ∧
    aeval q (Coef n 4) = (q ^ (2 * n) / q ^ 2) * aeval q⁻¹ (Coef n 4) ∧
    aeval q (Coef n 5) = -(q ^ (2 * n) / q ^ 3) * aeval q⁻¹ (Coef n 5) := by
  intro n
  induction n with
  | zero =>
    simp [Coef]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
    have e : q ^ (2 * (n + 1)) = q ^ (2 * n) * q ^ 2 := by ring
    rw [e]
    simp only [Coef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      map_add, map_sub, map_mul, map_neg, map_pow, map_one, aeval_X]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [h0, h1, h2, h3, h4, h5]; field_simp; try ring)

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819.main := by
  intro n hn q hq
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := son16_inv q hq n
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : q ^ (2 * (k + 1) - 1) = q ^ (2 * (k + 1)) / q := by
    rw [eq_div_iff hq, ← pow_succ, show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]
  have e2 : q ^ (2 * (k + 1) - 2) = q ^ (2 * (k + 1)) / q ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hq), ← pow_add, show 2 * (k + 1) - 2 + 2 = 2 * (k + 1) by omega]
  rw [e1, e2]
  exact ⟨h0, h1, h2, h3, h4⟩
