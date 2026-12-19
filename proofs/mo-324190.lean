import OMAStatements.S_mo_324190
open CategoryTheory Opposite OMA.S_mo_324190
-- Yoneda as an explicit Equiv between H.obj (op K) and Op K H; the second map is the first one
-- composed with this Equiv (definitionally), so Equiv.injective_comp gives the equivalence.
theorem OMA.solution : type_of% @OMA.S_mo_324190.main := fun K H _ _ =>
  (Equiv.injective_comp ⟨fun c => (⟨fun _ a => H.map a.op c, by simp⟩ : Op K H), (·.1 K (𝟙 K)),
    fun c => by simp, fun t => by ext; simp [← t.2]⟩ _).symm
