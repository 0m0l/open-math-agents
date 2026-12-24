import OMAStatements.S_mo_441712

/-!
Source: https://mathoverflow.net/questions/441712
Credit: @Kay0k1

Planar rectangle with corners: a diagonal affine outward field has exactly one zero in the interior and positive Jacobian determinant, hence signed nondegenerate index sum one. No general index theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441712.main := by
  intro a b c d u v hab hcd hu hv
  constructor
  · refine ⟨((a+b)/2, (c+d)/2), ?_, ?_⟩
    · dsimp
      refine ⟨by linarith, by linarith, by linarith, by linarith, by ring, by ring⟩
    · rintro ⟨x,y⟩ ⟨_,_,_,_,hx,hy⟩
      dsimp at hx hy
      have h := (mul_eq_zero.mp hx).resolve_left hu.ne'
      have k := (mul_eq_zero.mp hy).resolve_left hv.ne'
      apply Prod.ext <;> dsimp <;> linarith
  · exact if_pos (by positivity)
