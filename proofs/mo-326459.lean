import OMAStatements.S_mo_326459
open OMA.S_mo_326459
-- Term-mode: F by pattern matching, injectivity by simpa, surjectivity via an explicit preimage, Nonempty from Surjective.nonempty.
theorem OMA.solution : type_of% @OMA.S_mo_326459.main := fun d l J Z p hl hh hp a ha b hb c hc e he => ⟨fun ⟨⟨v, u⟩, h⟩ => ⟨(v + p b - p e, u), by simp [h, hp b hb]; abel⟩, fun _ => rfl, (fun B => ⟨B, fun _ => B.2.nonempty⟩) ⟨fun ⟨⟨v, u⟩, _⟩ ⟨⟨v', u'⟩, _⟩ h => by simpa using h, fun ⟨⟨v, u⟩, h1, h2⟩ => have hz := hh v (by simpa [h1] using sub_mem hc (add_mem ha (hl u))); ⟨⟨(v + p e - p b, u), by simpa [hz] using h1, by simp [hz, ← sub_eq_sub_iff_sub_eq_sub.1 h2]⟩, by simp⟩⟩⟩
