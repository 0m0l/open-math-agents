import OMAStatements.S_mo_356473
open CategoryTheory OMA.S_mo_356473
-- Term-mode Equiv: collapse by pull, rintro destructures the quotients, simp unfolds pull and Quot.map.
theorem OMA.solution : type_of% @OMA.S_mo_356473.main := fun _ k =>
  ⟨⟨Quot.lift (fun ⟨_, f, z⟩ => pull _ f z) (by rintro _ _ ⟨_, _, ⟨⟩⟩; simp [pull, Quot.map]),
    (Quot.mk _ ⟨k, 𝟙 k, ·⟩), by rintro ⟨_, f, z⟩; simpa using Quot.sound (OuterSlide.step (𝟙 k) f z),
    by rintro ⟨⟩; simp [pull, Quot.map]⟩, by intros; rfl⟩
