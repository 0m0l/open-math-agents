import OMAStatements.S_mo_228131

/-!
Source: https://mathoverflow.net/questions/228131
Credit: @Kay0k1

Degreewise comparison for two real form complexes with compatible augmentations and contractions onto constants, as in a contractible noncompact model. A cochain comparison is surjective and injective modulo boundaries on cycles. No construction of PA contraction or general equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228131.main := by
  intro A B _ _ d δ f p q i j h k ha hb di fi qf qd fd
  constructor
  · intro b z
    exact ⟨i (q b), di _, k b, by rw [fi]; exact hb b z⟩
  · intro a z
    constructor
    · rintro ⟨y,hy⟩
      have t : p a = 0 := by rw [← qf, hy, qd]
      exact ⟨h a, by simpa [t] using ha a z⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f x, fd x⟩
