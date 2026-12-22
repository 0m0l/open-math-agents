import OMAStatements.S_mo_152038

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_152038.main := by
  intro hfact
  let X : Grpd.{0, 0} := Grpd.of (SingleObj (Equiv.Perm Bool))
  let Y : Grpd.{0, 0} := Grpd.of (SingleObj Unit)
  let f : X ⟶ Y := (Functor.const X).obj (SingleObj.star Unit)
  obtain ⟨Z, i, p, hi, hp, _⟩ := hfact X Y f
  have _ : p.Faithful := hp.faithful
  let u : X ⟶ X := 𝟙 X
  let v : X ⟶ X := (Functor.const X).obj (SingleObj.star (Equiv.Perm Bool))
  have heq : u ≫ i = v ≫ i := by
    apply CategoryTheory.Functor.ext
    · intro x y g
      have hsub : ∀ a b : i.obj x ⟶ i.obj y, a = b := fun a b =>
        p.map_injective (Subsingleton.elim (α := Unit) _ _)
      exact hsub _ _
    · intro x
      cases x
      rfl
  have huv : u = v := (cancel_mono i).mp heq
  have hmap := congrArg (fun (F : X ⟶ X) =>
    F.map (X := SingleObj.star (Equiv.Perm Bool)) (Y := SingleObj.star (Equiv.Perm Bool))
      (Equiv.swap false true)) huv
  have hne : Equiv.swap false true ≠ (1 : Equiv.Perm Bool) := by
    intro h
    have := congrArg (fun e : Equiv.Perm Bool => e false) h
    simp at this
  exact hne hmap
