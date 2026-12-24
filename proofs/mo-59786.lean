import OMAStatements.S_mo_59786

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_59786.main := fun C _ =>
  let e : (nerve C).obj (Opposite.op (.mk 0)) ≃ C :=
    ⟨fun F => F.obj 0, ComposableArrows.mk₀, fun _ => ComposableArrows.ext₀ rfl, fun _ => rfl⟩
  ⟨⟨e⟩, fun h ⟨_, hx⟩ => let ⟨f⟩ := hx 0; h ((small_congr (f.trans e)).mp inferInstance)⟩
