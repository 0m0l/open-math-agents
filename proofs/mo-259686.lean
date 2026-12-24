import OMAStatements.S_mo_259686

theorem OMA.solution : type_of% @OMA.S_mo_259686.main := by
  intro X
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (h X (fun _ => Unit)).2 (fun x => ⟨x, ()⟩)
    have e (x : X) : p.1 = x := congrArg Sigma.fst (congrFun hp x)
    exact ⟨⟨p.1⟩, ⟨fun x y => (e x).symm.trans (e y)⟩⟩
  · rintro ⟨⟨a⟩, hs⟩ ι Y
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun f => ⟨(f a).1, fun _ => (f a).2⟩, ?_, ?_⟩
    · rintro ⟨i, g⟩
      change (⟨i, fun _ : X => g a⟩ : Σ j : ι, X → Y j) = ⟨i, g⟩
      exact congrArg (Sigma.mk i) (funext fun x => congrArg g (hs.elim a x))
    · intro f
      funext x
      exact congrArg f (hs.elim a x)
