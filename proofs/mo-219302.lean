import OMAStatements.S_mo_219302

-- Counterexample K_{2,3}: the parity graph on Fin 5 (comap of the complete graph under x mod 2).
-- Girth 4, diameter 2, max degree 3, but 5 vertices differ from nEven 4 3 = 6, so the last equivalence fails.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219302.main) := fun h =>
  absurd (h (Fin 5) (.comap (·.1 % 2) ⊤) 4 2 _ _ ⟨2, rfl⟩
    ⟨⟨by decide, Fin.ofNat _, fun a _ b _ e => by simp_all [Fin.ext_iff]; omega,
      fun i h => by simp; omega, by decide⟩,
     fun k ⟨hk, f, _, e, l⟩ => hk.lt_of_ne (by rintro rfl; have := e 0; have := e 1; simp at *; omega)⟩
    ⟨fun x y => let ⟨z, k, hk, e, w⟩ := (by decide : ∀ x y : Fin 5, ∃ z, ∃ k ≤ 2, [x, z].getD k y = y ∧
        ∀ i < k, ([x, z].getD i y).1 % 2 ≠ ([x, z].getD (i + 1) y).1 % 2) x y
      ⟨k, hk, ([x, z].getD · y), rfl, e, w⟩,
     fun d w => by obtain ⟨_|_|k, hk, f, h0, e, a⟩ := w 0 2 <;> simp_all; omega⟩ rfl rfl).2.2.2.2.2 (by decide)
