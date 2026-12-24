import OMAStatements.S_mo_380916

/-!
Source: https://mathoverflow.net/questions/380916
Credit: @Kay0k1

Conic embedding of the projective line: unique fiberwise decomposition of all relations on x^(2q), x^q y^q, y^(2q) into the two adjacent degree-q syzygies for every positive q, including all Frobenius powers. This is the splitting calculation, not a general stability theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380916.main := by
  intro K _ x y q _ h X Y a b c e
  rcases h with hx | hy
  · have u : X ≠ 0 := pow_ne_zero q hx
    refine ⟨((b+Y*(c/X))/X,c/X), ?_, ?_⟩
    · dsimp
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> first | ring1 | linear_combination e | linear_combination -e
    · rintro ⟨s,t⟩ ⟨_,hb,hc⟩
      dsimp at *
      apply Prod.ext <;> dsimp <;> rw [hc] <;> first | rw [hb]; field_simp; ring | field_simp
  · have u : Y ≠ 0 := pow_ne_zero q hy
    refine ⟨(-a/Y,(X*(-a/Y)-b)/Y), ?_, ?_⟩
    · dsimp
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> first | ring1 | linear_combination e
    · rintro ⟨s,t⟩ ⟨ha,hb,_⟩
      dsimp at *
      apply Prod.ext <;> dsimp <;> rw [ha] <;> first | rw [hb]; field_simp; ring | field_simp
