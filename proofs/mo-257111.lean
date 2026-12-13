import OMAStatements.S_mo_257111

open OMA.S_mo_257111 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257111.main) := by
  intro h
  let F : (ℤ → Unit) → Set (ℤ → ℤ) := fun _ => {g | Function.Injective g}
  have invariant (x : ℤ → Unit) : F (shift x) = shift '' F x := by
    ext g
    change Function.Injective g ↔ ∃ y, Function.Injective y ∧ shift y = g
    constructor
    · intro hg
      refine ⟨fun i => g (i - 1), ?_, by funext i; simp [shift]⟩
      intro i j e
      have := hg e
      omega
    · rintro ⟨y, hy, rfl⟩ i j e
      have := hy e
      omega
  obtain ⟨f, hf, equivariant⟩ := h Unit ℤ F (fun _ => ⟨id, fun _ _ h => h⟩) invariant
  let x : ℤ → Unit := fun _ => ()
  have hx : shift x = x := rfl
  have he : f x 0 = f x 1 := by
    simpa [hx, shift] using congrFun (equivariant x) 0
  exact (by decide : (0 : ℤ) ≠ 1) ((hf x) he)
