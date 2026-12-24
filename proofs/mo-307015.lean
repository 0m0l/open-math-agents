import OMAStatements.S_mo_307015

/-!
Source: https://mathoverflow.net/questions/307015
Credit: @Kay0k1

For abelian Lie algebras the adjoint cochain differential vanishes. On degree zero, any bilinear multiplication natural under scalar doubling is zero, excluding a natural unital Gerstenhaber product on nonzero adjoint cohomology. Not an obstruction to nonunital zero products.
-/

open OMA.S_mo_307015

theorem OMA.solution : type_of% @OMA.S_mo_307015.main := by
  intro V _ _ _ m h
  have hz (x y : V) : m x y = 0 := by
    have k := h x y
    simp only [map_add, LinearMap.add_apply] at k
    have hh : (2 : ℚ) • m x y = 0 := by
      rw [two_smul]
      exact add_left_cancel (show m x y + m x y + (m x y + m x y) = m x y + m x y + 0 from by simpa using k)
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨hz, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact hx ((he x).symm.trans (hz e x))
