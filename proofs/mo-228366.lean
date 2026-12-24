import OMAStatements.S_mo_228366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228366.main := by
  intro X _ _ _
  refine ⟨?_, ?_⟩
  · intro h
    have : Finite X := finite_of_compact_of_discrete
    exact not_finite X
  · intro A B C _ _ _ d e
    classical
    constructor
    · intro h x y
      constructor
      · intro hy
        have hb : ∀ x', e x' ((Pi.single x y : ∀ x, B x) x') = 0 := by
          intro x'
          by_cases hx : x' = x
          · subst hx
            simpa using hy
          · simp [hx]
        obtain ⟨a, ha⟩ := (h (Pi.single x y)).1 hb
        exact ⟨a x, by simpa using ha x⟩
      · rintro ⟨z, rfl⟩
        have ha : ∀ x', d x' ((Pi.single x z : ∀ x, A x) x') = (Pi.single x (d x z) : ∀ x, B x) x' := by
          intro x'
          by_cases hx : x' = x
          · subst hx
            simp
          · simp [hx]
        have := (h (Pi.single x (d x z))).2 ⟨Pi.single x z, ha⟩ x
        simpa using this
    · intro h b
      constructor
      · intro hb
        choose a ha using fun x => (h x (b x)).1 (hb x)
        exact ⟨a, ha⟩
      · rintro ⟨a, ha⟩ x
        exact (h x _).2 ⟨a x, ha x⟩
