import OMAStatements.S_mo_308394

/-!
Source: https://mathoverflow.net/questions/308394
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the abelian-group step behind question 1 (Harder: finite K-groups are rationally trivial). A finite abelian group has zero rationalization, while the finitely generated group Z has nonzero rationalization; so finiteness kills the rational group but finite generation (finite rational dimension) alone does not. No K-theory of varieties is formalized and the Parshin conjecture itself is not addressed.
-/

open OMA.S_mo_308394

theorem OMA.solution : type_of% @OMA.S_mo_308394.main := by
  constructor
  · intro A _ _ x
    have := Fintype.ofFinite A
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      have hn : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hq : q = (Fintype.card A : ℤ) • (q / Fintype.card A) := by
        rw [zsmul_eq_mul]; push_cast; field_simp
      rw [hq, ← TensorProduct.smul_tmul, natCast_zsmul, card_nsmul_eq_zero, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  · refine ⟨(1:ℤ) ⊗ₜ[ℤ] (1:ℚ), fun h => ?_⟩
    have := congrArg (TensorProduct.lid ℤ ℚ) h
    simp at this
