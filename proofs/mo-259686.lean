import OMAStatements.S_mo_259686

/-!
Proof for MathOverflow 259686: `Hom(X, -)` preserves coproducts in `Type` iff `X` is a
singleton (`Nonempty X ∧ Subsingleton X`).
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_259686.main := by
  intro X
  constructor
  · intro hconn
    have hsurj := (hconn X (fun _ => PUnit)).2
    obtain ⟨⟨x0, f⟩, hf⟩ := hsurj (fun x : X => ⟨x, PUnit.unit⟩)
    refine ⟨⟨x0⟩, ⟨fun a b => ?_⟩⟩
    have ha : x0 = a := congrArg Sigma.fst (congrFun hf a)
    have hb : x0 = b := congrArg Sigma.fst (congrFun hf b)
    exact ha.symm.trans hb
  · rintro ⟨⟨x0⟩, hsub⟩ ι Y
    constructor
    · rintro ⟨i₁, f₁⟩ ⟨i₂, f₂⟩ h
      have h0 := congrFun h x0
      have hi : i₁ = i₂ := congrArg Sigma.fst h0
      subst hi
      congr 1
      funext x
      have hx : x = x0 := hsub.elim x x0
      subst hx
      exact eq_of_heq (Sigma.mk.inj h0).2
    · intro g
      refine ⟨⟨(g x0).1, fun x => (hsub.elim x0 x) ▸ (g x0).2⟩, ?_⟩
      funext x
      have hx : x0 = x := hsub.elim x0 x
      subst hx
      rfl
