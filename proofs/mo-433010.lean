import OMAStatements.S_mo_433010

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hS : chars = {g : A → ZMod 2 | (∀ a b, g (a+b) = g a + g b) ∧ ∀ a b, g (a*b) = g a * g b} := by
    ext g
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f.map_add, f.map_mul⟩
    · rintro ⟨h1, h2⟩
      refine ⟨{ toFun := g, map_zero' := ?_, map_add' := h1, map_mul' := h2 }, rfl⟩
      have := h1 0 0
      simpa using this
  have hc : IsClosed chars := by
    rw [hS]
    simp only [Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨hc, hc.isCompact, ?_⟩
  intro f g h
  ext a
  have h' : f a = 0 ↔ g a = 0 := Set.ext_iff.mp h a
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hx (f a) with h1 | h1 <;> rcases hx (g a) with h2 | h2 <;> simp_all
