import OMAStatements.S_mo_415363

-- Credit: @menelikbaye-digitalmethod

open CategoryTheory Opposite OMA.S_mo_415363

universe u

private abbrev point (Z : (Type u)ᵒᵖ) (z : Z.unop) : Z ⟶ op (PUnit : Type u) :=
  (TypeCat.ofHom (fun _ : PUnit => z)).op

private def evalPoint (Z : (Type u)ᵒᵖ) : (Z ⟶ op (PUnit : Type u)) ≃ Z.unop where
  toFun a := a.unop PUnit.unit
  invFun := point Z
  left_inv a := by
    apply Quiver.Hom.unop_inj
    ext t
    cases t
    rfl
  right_inv _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_415363.main := by
  constructor
  · intro C _ X h
    let S := Σ A : C, A ⟶ X
    obtain ⟨Y, _, i, _⟩ := h X (Set S) (fun _ => 𝟙 X)
    exact Function.cantor_injective (fun t => (⟨Y, i.symm t⟩ : S))
      (fun _ _ e => i.symm.injective (Sigma.mk.inj_iff.mp e).2.eq)
  · intro A B f'
    let f : A ⟶ op B := (TypeCat.ofHom (fun b => evalPoint A (f' b))).op
    refine ⟨op B, f, evalPoint (op B), ?_, ?_⟩
    · intro a
      apply (evalPoint A).injective
      rfl
    · intro Z g v' h
      let v : op B ⟶ Z := (TypeCat.ofHom (fun z => evalPoint (op B) (v' (point Z z)))).op
      refine ⟨v, ⟨?_, ?_⟩, ?_⟩
      · apply Quiver.Hom.unop_inj
        ext z
        exact congrArg (evalPoint A) (h (point Z z))
      · intro a
        obtain ⟨z, rfl⟩ := (evalPoint Z).symm.surjective a
        apply (evalPoint (op B)).injective
        rfl
      · intro v₁ hv
        apply Quiver.Hom.unop_inj
        ext z
        exact (congrArg (evalPoint (op B)) (hv.2 (point Z z))).symm
