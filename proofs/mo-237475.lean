import OMAStatements.S_mo_237475

open OMA.S_mo_237475 in
theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  unfold OMA.S_mo_237475.bracket OMA.S_mo_237475.pairing OMA.S_mo_237475.Left OMA.S_mo_237475.Right
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; ext i; fin_cases i <;> simp <;> ring
  · intro q a b; ext i; fin_cases i <;> simp <;> ring
  · intro a b; ext i; fin_cases i <;> simp <;> ring
  · intro a b c; ext i; fin_cases i <;> simp
  · refine ⟨![1,0,0,0,0,0], ![0,1,0,0,0,0], ?_⟩
    intro h
    have := congrFun h 2
    simp at this
  · intro a b c; simp; ring
  · intro q a b; simp; ring
  · intro a b; ring
  · intro a b c; simp; ring
  · rintro a b ⟨ha3, ha4, ha5⟩ ⟨hb3, hb4, hb5⟩; simp [ha5, hb5]
  · rintro a b ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩; simp [ha0, ha1, hb0, hb1]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], by simp, by simp, ?_⟩
    ext i; fin_cases i <;> simp
  · intro a ⟨⟨h3,h4,h5⟩,⟨h0,h1,h2⟩⟩
    ext i; fin_cases i <;> simp [*]
  · intro a
    constructor
    · intro h
      have h0 := h ![1,0,0,0,0,0] (by simp)
      have h1 := h ![0,1,0,0,0,0] (by simp)
      have h2 := h ![0,0,1,0,0,0] (by simp)
      simp at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h3,h4,h5⟩ b ⟨hb3,hb4,hb5⟩
      simp [h3,h4,h5,hb3,hb4,hb5]
  · intro a
    constructor
    · intro h
      have h0 := h ![0,0,0,1,0,0] (by simp)
      have h1 := h ![0,0,0,0,1,0] (by simp)
      have h2 := h ![0,0,0,0,0,1] (by simp)
      simp at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h3,h4,h5⟩ b ⟨hb0,hb1,hb2⟩
      simp [h3,h4,h5,hb0,hb1,hb2]
