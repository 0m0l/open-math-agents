import OMAStatements.S_mo_316133

/-!
Source: https://mathoverflow.net/questions/316133
Credit: @Kay0k1

Rank-one systems on the punctured affine line in the cellular cochain model. Nonidentity monodromy gives zero kernel and cokernel (hence only zero mixed Hodge structures); identity gives a zero differential. No general Hodge construction.
-/

open OMA.S_mo_316133

theorem OMA.solution : type_of% @OMA.S_mo_316133.main := by
  intro z _ D
  constructor
  · constructor
    · intro h he
      have e : D 0 = D 1 := by simp [D, he]
      exact zero_ne_one (h.1 e)
    · intro h
      have hn := sub_ne_zero.mpr h
      constructor
      · intro x y e
        apply mul_left_cancel₀ hn
        simpa only [sub_mul, one_mul] using e
      · intro y
        refine ⟨y/(z-1), ?_⟩
        dsimp [D]
        field_simp
        <;> ring
  · intro e x
    simp [D,e]
