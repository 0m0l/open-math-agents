import OMAStatements.S_mo_348099

open CategoryTheory

-- Derive r1 ≫ b = f ≫ r2 and s1 ≫ f = b ≫ s2, then generalize b := s1 ≫ f ≫ r2 so simp can cancel it.
theorem OMA.solution : type_of% @OMA.S_mo_348099.main := by
  rintro _ _ _ _ _ _ _ _ f p q u v c rfl k rfl l
  have L : p ≫ q ≫ f ≫ u = f ≫ u := by simpa [l] using c =≫ u
  have R : q ≫ f = (q ≫ f ≫ u) ≫ v := by simpa [reassoc_of% k] using q ≫= c
  generalize q ≫ f ≫ u = b at *
  refine ⟨fun _ => ⟨u ≫ inv b ≫ q, by simp [← reassoc_of% L], by simp [R]⟩, fun ⟨g, x, y⟩ => ⟨v ≫ g ≫ p, ?_, ?_⟩⟩ <;> simp [← reassoc_of% R, reassoc_of% x, k, L, reassoc_of% y, l]
