import OMAStatements.S_mo_208887

namespace OMA.S_mo_208887

theorem d294_main : ∀ D : ChangData, AD := by
  intro _ A
  unfold Determinate WinsI WinsII
  by_cases h : A.Nonempty
  · obtain ⟨x, hx⟩ := h
    exact Or.inl ⟨fun l => x l.length, x, hx, fun n => by simp [hist]⟩
  · refine Or.inr ⟨fun _ => 0, fun _ => 0, fun hx => h ⟨_, hx⟩, fun n => rfl⟩

end OMA.S_mo_208887

theorem OMA.solution : type_of% @OMA.S_mo_208887.main := OMA.S_mo_208887.d294_main
