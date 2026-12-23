import OMAStatements.S_mo_99908

open OMA.S_mo_99908
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_99908.main := by
  intro A _ B _ _ _ τ _ hA hB
  letI : PreservesLimitsOfShape WalkingCospan (Comma.fst (𝟭 B) τ) := by
    constructor

    intro K
    exact preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit K (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)
  letI : PreservesLimitsOfShape WalkingCospan (Comma.snd (𝟭 B) τ) := by
    constructor

    intro K
    exact preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit K (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)
  constructor
  intro X
  obtain ⟨p⟩ := hA.presentation X.right
  obtain ⟨q⟩ := hB.presentation X.left
  let J : Comma (𝟭 B) τ :=
    { left := τ.obj p.J ⨯ q.J
      right := p.J
      hom := prod.fst }
  have hJ : Injective J := by
    constructor
    intro U V g f hf
    haveI : Mono f.left := (Comma.fst (𝟭 B) τ).map_mono f
    haveI : Mono f.right := (Comma.snd (𝟭 B) τ).map_mono f
    obtain ⟨r, hr⟩ := Injective.factors g.right f.right
    obtain ⟨s, hs⟩ := Injective.factors (g.left ≫ (prod.snd : J.left ⟶ q.J)) f.left
    let h : V ⟶ J :=
      { left := prod.lift (V.hom ≫ τ.map r) s
        right := r
        w := by
          change prod.lift (V.hom ≫ τ.map r) s ≫ prod.fst = V.hom ≫ τ.map r
          exact prod.lift_fst _ _ }
    refine ⟨h, Comma.hom_ext _ _ ?_ ?_⟩
    · change f.left ≫ prod.lift (V.hom ≫ τ.map r) s = g.left
      apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, ← Category.assoc]
        have hw := f.w
        change f.left ≫ V.hom = U.hom ≫ τ.map f.right at hw
        rw [hw, Category.assoc, ← τ.map_comp, hr]
        exact g.w.symm
      · rw [Category.assoc, prod.lift_snd]
        exact hs
    · exact hr
  let m : X ⟶ J :=
    { left := prod.lift (X.hom ≫ τ.map p.f) q.f
      right := p.f
      w := by
        change prod.lift (X.hom ≫ τ.map p.f) q.f ≫ prod.fst = X.hom ≫ τ.map p.f
        exact prod.lift_fst _ _ }
  refine ⟨{ J := J, injective := hJ, f := m, mono := ?_ }⟩
  haveI : Mono m.left := by
    change Mono (prod.lift (X.hom ≫ τ.map p.f) q.f)
    infer_instance
  haveI : Mono m.right := p.mono
  constructor
  intro Z a b hab
  apply Comma.hom_ext
  · apply (cancel_mono m.left).1
    exact congrArg CommaMorphism.left hab
  · apply (cancel_mono m.right).1
    exact congrArg CommaMorphism.right hab
