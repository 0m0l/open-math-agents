import OMAStatements.S_mo_260730
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_260730.main := by
  intro h
  have h3 : ((3 : ℕ) : AlgebraicClosure (ZMod 3)) = 0 := CharP.cast_eq_zero _ 3
  have h3' : (3 : AlgebraicClosure (ZMod 3)) = 0 := by exact_mod_cast h3
  obtain ⟨g, hg, H⟩ := h (AlgebraicClosure (ZMod 3))
    (X 0 ^ 3 + X 1 ^ 3 * X 2) ⟨2, by
      intro hc
      have := congrArg (eval ![0, 1, 0]) hc
      simp [Derivation.leibniz_pow, Derivation.leibniz, pderiv_X] at this⟩
  obtain ⟨t, ht⟩ : ∃ t, g.eval t ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hg (Polynomial.funext (by simpa using hc))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (by norm_num : 0 < 3)
  obtain ⟨i, hi⟩ := H ![s, 0, 0] (by simp [hs, ht])
  fin_cases i <;> simp [Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, h3'] at hi
