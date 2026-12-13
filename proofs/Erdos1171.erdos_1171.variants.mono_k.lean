import FormalConjectures.ErdosProblems.«1171»

/-! Transport the coloring along the order isomorphism between the two universe copies of `ω₁ ^ 2`.
A color not below `j` is never used, so its clique has at most one vertex, not three. -/

open Ordinal Cardinal
abbrev W := (ω_ 1 ^ 2).ToType
theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k l h c
  let ⟨r⟩ : Nonempty ((· < · : W.{u_1} → _) ≃r (· < · : W.{u_2} → _)) := lift_type_eq.{_, _, 0}.1 (by simp [sq])
  obtain ⟨A, m, t⟩ | ⟨i, A, m, t⟩ := h (Fin.castLE (by omega) <| c <| ·.map r)
  on_goal 2 =>
    by_cases q : i < j
    refine .inr ⟨⟨i, q⟩, r '' A, ?_, ?_⟩
  refine .inl ⟨r '' A, ?_, ?_⟩
  any_goals
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩ n
    exact Fin.ext congr($(m x a y b (by grind)).1)
  · rw [← Ordinal.lift_inj.{u_1}, ← lift_type_eq (r := (· < · : A → _)) |>.2 ⟨⟨r.1.image A, r.2⟩⟩]
    simp [t]
  · simpa [t] using mk_image_eq_lift r A r.injective
  · let := t ▸ mk_le_one_iff_set_subsingleton.2 fun x a y b => by
      grind [m x a y b]
    simp at this
