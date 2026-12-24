import OMAStatements.S_mo_483338

open OMA.S_mo_483338

namespace OMA.P_mo_483338

/-! ### Part 1: Explicit Bijection `(Cat, ×)-Cat ≃ 2-Cat` -/

private def catEnrichedToTwoCat {Ob : Type 0} (E : CatEnrichedOn Ob) : TwoCatOn Ob where
  Hom1 X Y := (E.HomCat X Y).Obj
  Hom2 f g := (E.HomCat _ _).Hom f g
  id1 := E.idObj
  comp1 := E.compObj
  id1_comp1 := E.idObj_compObj
  comp1_id1 := E.compObj_idObj
  assoc1 := E.assocObj
  id2 f := (E.HomCat _ _).id f
  vcomp := (E.HomCat _ _).comp
  id2_vcomp := (E.HomCat _ _).id_comp
  vcomp_id2 := (E.HomCat _ _).comp_id
  vassoc := (E.HomCat _ _).assoc
  hcomp := E.compMap
  hcomp_id2 := E.compMap_id
  interchange := E.compMap_comp
  id1_hcomp := E.idObj_compMap
  hcomp_id1 := E.compMap_idObj
  hassoc := E.assocMap

private def twoCatToCatEnriched {Ob : Type 0} (T : TwoCatOn Ob) : CatEnrichedOn Ob where
  HomCat X Y :=
    { Obj := T.Hom1 X Y
      Hom := T.Hom2
      id := T.id2
      comp := T.vcomp
      id_comp := T.id2_vcomp
      comp_id := T.vcomp_id2
      assoc := T.vassoc }
  idObj := T.id1
  compObj := T.comp1
  compMap := T.hcomp
  compMap_id := T.hcomp_id2
  compMap_comp := T.interchange
  idObj_compObj := T.id1_comp1
  compObj_idObj := T.comp1_id1
  assocObj := T.assoc1
  idObj_compMap := T.id1_hcomp
  compMap_idObj := T.hcomp_id1
  assocMap := T.hassoc

private theorem catEnriched_equiv_twoCat (Ob : Type 0) :
    ∃ (toTwo : CatEnrichedOn Ob → TwoCatOn Ob) (fromTwo : TwoCatOn Ob → CatEnrichedOn Ob),
      (∀ E, fromTwo (toTwo E) = E) ∧ (∀ T, toTwo (fromTwo T) = T) := by
  refine ⟨catEnrichedToTwoCat, twoCatToCatEnriched, ?_, ?_⟩
  · intro E
    cases E
    rfl
  · intro T
    cases T
    rfl

/-! ### Part 2: Cartesian Square `[1] × [1]` vs. Crans–Gray Square `[1] ⊗ [1]` -/

private def CartHom1 (X Y : Bool × Bool) : Type 0 :=
  PLift ((X.1 = true → Y.1 = true) ∧ (X.2 = true → Y.2 = true))

private def sqCart : TwoCat where
  Obj := Bool × Bool
  Hom1 := CartHom1
  Hom2 _ _ := PUnit
  id1 _ := PLift.up ⟨fun h => h, fun h => h⟩
  comp1 g f := PLift.up ⟨fun h => g.down.1 (f.down.1 h), fun h => g.down.2 (f.down.2 h)⟩
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  assoc1 _ _ _ := rfl
  id2 _ := PUnit.unit
  vcomp _ _ := PUnit.unit
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vassoc _ _ _ := rfl
  hcomp _ _ := PUnit.unit
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  id1_hcomp _ := HEq.rfl
  hcomp_id1 _ := HEq.rfl
  hassoc _ _ _ := HEq.rfl

private inductive GrayHom1 : Bool × Bool → Bool × Bool → Type 0
  | id (X : Bool × Bool) : GrayHom1 X X
  | h0 : GrayHom1 (false, false) (true, false)
  | h1 : GrayHom1 (false, true) (true, true)
  | v0 : GrayHom1 (false, false) (false, true)
  | v1 : GrayHom1 (true, false) (true, true)
  | diagTop : GrayHom1 (false, false) (true, true)
  | diagBot : GrayHom1 (false, false) (true, true)

private def grayComp1 : {X Y Z : Bool × Bool} → GrayHom1 Y Z → GrayHom1 X Y → GrayHom1 X Z
  | _, _, _, GrayHom1.id _, f => f
  | _, _, _, g, GrayHom1.id _ => g
  | _, _, _, GrayHom1.v1, GrayHom1.h0 => GrayHom1.diagTop
  | _, _, _, GrayHom1.h1, GrayHom1.v0 => GrayHom1.diagBot

private theorem grayComp1_id {X Y : Bool × Bool} (f : GrayHom1 X Y) :
    grayComp1 f (GrayHom1.id X) = f := by
  cases f <;> rfl

private theorem grayComp1_assoc {W X Y Z : Bool × Bool}
    (h : GrayHom1 Y Z) (g : GrayHom1 X Y) (f : GrayHom1 W X) :
    grayComp1 (grayComp1 h g) f = grayComp1 h (grayComp1 g f) := by
  cases h <;> cases g <;> cases f <;> rfl

private def sqGray : TwoCat where
  Obj := Bool × Bool
  Hom1 := GrayHom1
  Hom2 _ _ := PUnit
  id1 := GrayHom1.id
  comp1 := grayComp1
  id1_comp1 _ := rfl
  comp1_id1 := grayComp1_id
  assoc1 := grayComp1_assoc
  id2 _ := PUnit.unit
  vcomp _ _ := PUnit.unit
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vassoc _ _ _ := rfl
  hcomp _ _ := PUnit.unit
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  id1_hcomp _ := HEq.rfl
  hcomp_id1 _ := HEq.rfl
  hassoc _ _ _ := HEq.rfl

private def grayToCart1 : {X Y : Bool × Bool} → GrayHom1 X Y → CartHom1 X Y
  | _, _, GrayHom1.id _ => PLift.up ⟨fun h => h, fun h => h⟩
  | _, _, GrayHom1.h0 => PLift.up ⟨fun _ => rfl, fun h => h⟩
  | _, _, GrayHom1.h1 => PLift.up ⟨fun _ => rfl, fun h => h⟩
  | _, _, GrayHom1.v0 => PLift.up ⟨fun h => h, fun _ => rfl⟩
  | _, _, GrayHom1.v1 => PLift.up ⟨fun h => h, fun _ => rfl⟩
  | _, _, GrayHom1.diagTop => PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
  | _, _, GrayHom1.diagBot => PLift.up ⟨fun _ => rfl, fun _ => rfl⟩

private def qGrayToCart : Strict2Functor sqGray sqCart where
  obj X := X
  map1 := grayToCart1
  map2 _ := PUnit.unit
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_hcomp _ _ := HEq.rfl

private theorem grayToCart1_surj (X Y : Bool × Bool) (f : CartHom1 X Y) :
    ∃ f' : GrayHom1 X Y, grayToCart1 f' = f := by
  rcases X with ⟨x1, x2⟩
  rcases Y with ⟨y1, y2⟩
  rcases f with ⟨⟨h1, h2⟩⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  · exact ⟨GrayHom1.id (false, false), rfl⟩
  · exact ⟨GrayHom1.v0, rfl⟩
  · exact ⟨GrayHom1.h0, rfl⟩
  · exact ⟨GrayHom1.diagTop, rfl⟩
  · exact False.elim (Bool.noConfusion (h2 rfl))
  · exact ⟨GrayHom1.id (false, true), rfl⟩
  · exact False.elim (Bool.noConfusion (h2 rfl))
  · exact ⟨GrayHom1.h1, rfl⟩
  · exact False.elim (Bool.noConfusion (h1 rfl))
  · exact False.elim (Bool.noConfusion (h1 rfl))
  · exact ⟨GrayHom1.id (true, false), rfl⟩
  · exact ⟨GrayHom1.v1, rfl⟩
  · exact False.elim (Bool.noConfusion (h1 rfl))
  · exact False.elim (Bool.noConfusion (h1 rfl))
  · exact False.elim (Bool.noConfusion (h2 rfl))
  · exact ⟨GrayHom1.id (true, true), rfl⟩

private theorem sqGray_vs_sqCart :
    ∃ (SqGray SqCart : TwoCat) (q : Strict2Functor SqGray SqCart),
      (∃ g : SqCart.Obj → SqGray.Obj,
        (∀ X, g (q.obj X) = X) ∧ (∀ Y, q.obj (g Y) = Y)) ∧
      (∀ (X Y : SqGray.Obj) (f : SqCart.Hom1 (q.obj X) (q.obj Y)),
        ∃ f' : SqGray.Hom1 X Y, q.map1 f' = f) ∧
      IsLocalEquiv SqGray SqCart q ∧
      ¬ IsStrict2Iso SqGray SqCart q := by
  refine ⟨sqGray, sqCart, qGrayToCart, ⟨fun X => X, fun _ => rfl, fun _ => rfl⟩,
    grayToCart1_surj, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro X Y g
      rcases grayToCart1_surj X Y g with ⟨f, hf⟩
      refine ⟨f, PUnit.unit, PUnit.unit, rfl, rfl⟩
    · intro X Y f₁ f₂ β
      cases β
      exact ⟨PUnit.unit, rfl, fun α' _ => by cases α'; rfl⟩
  · intro hIso
    have hInj := hIso.2.1 (false, false) (true, true) GrayHom1.diagTop GrayHom1.diagBot rfl
    cases hInj

/-! ### Part 3: Full and Faithful Change of Base for Enriched Categories -/

private theorem heq_smallCat_comp {C : SmallCat}
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    {g₁ : C.Hom Y₁ Z₁} {g₂ : C.Hom Y₂ Z₂}
    {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂}
    (hg : HEq g₁ g₂) (hf : HEq f₁ f₂) :
    HEq (C.comp g₁ f₁) (C.comp g₂ f₂) := by
  cases hX; cases hY; cases hZ
  cases eq_of_heq hg
  cases eq_of_heq hf
  exact HEq.rfl

private theorem heq_smallFunctor_map {C D : SmallCat} (F : SmallFunctor C D)
    {X₁ Y₁ X₂ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂}
    (hf : HEq f₁ f₂) :
    HEq (F.map f₁) (F.map f₂) := by
  cases hX; cases hY
  cases eq_of_heq hf
  exact HEq.rfl

private abbrev changeOfBaseCat {V W : StrictMonCat} (F : LaxMonFunctor V W)
    (A : VCat V) : VCat W where
  Ob := A.Ob
  Hom X Y := F.F.obj (A.Hom X Y)
  id X := W.C.comp (F.F.map (A.id X)) F.eps
  comp {X Y Z} := W.C.comp (F.F.map (@A.comp X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y))
  id_comp {X Y} := by
    have h1 :
        W.C.comp
          (W.C.comp (F.F.map (@A.comp X Y Y)) (F.mu (A.Hom Y Y) (A.Hom X Y)))
          (W.tensorHom (W.C.comp (F.F.map (A.id Y)) F.eps) (W.C.id (F.F.obj (A.Hom X Y)))) =
        W.C.comp
          (F.F.map (V.C.comp (@A.comp X Y Y) (V.tensorHom (A.id Y) (V.C.id (A.Hom X Y)))))
          (W.C.comp (F.mu V.unit (A.Hom X Y)) (W.tensorHom F.eps (W.C.id (F.F.obj (A.Hom X Y))))) := by
      rw [W.C.assoc, ← W.C.id_comp (W.C.id (F.F.obj (A.Hom X Y))),
          ← W.tensor_comp, ← W.C.assoc (F.mu (A.Hom Y Y) (A.Hom X Y)),
          ← F.F.map_id (A.Hom X Y), ← F.mu_nat (A.id Y) (V.C.id (A.Hom X Y)),
          ← W.C.assoc, ← W.C.assoc, ← F.F.map_comp, W.C.assoc,
          F.F.map_id (A.Hom X Y), W.C.id_comp]
    have hMap :
        HEq (F.F.map (V.C.comp (@A.comp X Y Y) (V.tensorHom (A.id Y) (V.C.id (A.Hom X Y)))))
            (W.C.id (F.F.obj (A.Hom X Y))) := by
      have hm := heq_smallFunctor_map F.F (V.unit_tensor (A.Hom X Y)) rfl (@A.id_comp X Y)
      rw [F.F.map_id (A.Hom X Y)] at hm
      exact hm
    have hComp :=
      heq_smallCat_comp
        (W.unit_tensor (F.F.obj (A.Hom X Y)))
        (congrArg F.F.obj (V.unit_tensor (A.Hom X Y)))
        rfl
        hMap
        (F.left_unital (A.Hom X Y))
    rw [W.C.id_comp] at hComp
    exact HEq.trans (heq_of_eq h1) hComp
  comp_id {X Y} := by
    have h1 :
        W.C.comp
          (W.C.comp (F.F.map (@A.comp X X Y)) (F.mu (A.Hom X Y) (A.Hom X X)))
          (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) (W.C.comp (F.F.map (A.id X)) F.eps)) =
        W.C.comp
          (F.F.map (V.C.comp (@A.comp X X Y) (V.tensorHom (V.C.id (A.Hom X Y)) (A.id X))))
          (W.C.comp (F.mu (A.Hom X Y) V.unit) (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) F.eps)) := by
      rw [W.C.assoc, ← W.C.id_comp (W.C.id (F.F.obj (A.Hom X Y))),
          ← W.tensor_comp, ← W.C.assoc (F.mu (A.Hom X Y) (A.Hom X X)),
          ← F.F.map_id (A.Hom X Y), ← F.mu_nat (V.C.id (A.Hom X Y)) (A.id X),
          ← W.C.assoc, ← W.C.assoc, ← F.F.map_comp, W.C.assoc,
          F.F.map_id (A.Hom X Y), W.C.id_comp]
    have hMap :
        HEq (F.F.map (V.C.comp (@A.comp X X Y) (V.tensorHom (V.C.id (A.Hom X Y)) (A.id X))))
            (W.C.id (F.F.obj (A.Hom X Y))) := by
      have hm := heq_smallFunctor_map F.F (V.tensor_unit (A.Hom X Y)) rfl (@A.comp_id X Y)
      rw [F.F.map_id (A.Hom X Y)] at hm
      exact hm
    have hComp :=
      heq_smallCat_comp
        (W.tensor_unit (F.F.obj (A.Hom X Y)))
        (congrArg F.F.obj (V.tensor_unit (A.Hom X Y)))
        rfl
        hMap
        (F.right_unital (A.Hom X Y))
    rw [W.C.id_comp] at hComp
    exact HEq.trans (heq_of_eq h1) hComp
  assoc {W₀ X Y Z} := by
    have hLHS :
        W.C.comp
          (W.C.comp (F.F.map (@A.comp W₀ X Z)) (F.mu (A.Hom X Z) (A.Hom W₀ X)))
          (W.tensorHom
            (W.C.comp (F.F.map (@A.comp X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y)))
            (W.C.id (F.F.obj (A.Hom W₀ X)))) =
        W.C.comp
          (F.F.map (V.C.comp (@A.comp W₀ X Z) (V.tensorHom (@A.comp X Y Z) (V.C.id (A.Hom W₀ X)))))
          (W.C.comp (F.mu (V.tensorObj (A.Hom Y Z) (A.Hom X Y)) (A.Hom W₀ X))
            (W.tensorHom (F.mu (A.Hom Y Z) (A.Hom X Y)) (W.C.id (F.F.obj (A.Hom W₀ X))))) := by
      rw [W.C.assoc, ← W.C.id_comp (W.C.id (F.F.obj (A.Hom W₀ X))),
          ← W.tensor_comp, ← W.C.assoc (F.mu (A.Hom X Z) (A.Hom W₀ X)),
          ← F.F.map_id (A.Hom W₀ X), ← F.mu_nat (@A.comp X Y Z) (V.C.id (A.Hom W₀ X)),
          ← W.C.assoc, ← W.C.assoc, ← F.F.map_comp, W.C.assoc,
          F.F.map_id (A.Hom W₀ X), W.C.id_comp]
    have hRHS :
        W.C.comp
          (W.C.comp (F.F.map (@A.comp W₀ Y Z)) (F.mu (A.Hom Y Z) (A.Hom W₀ Y)))
          (W.tensorHom
            (W.C.id (F.F.obj (A.Hom Y Z)))
            (W.C.comp (F.F.map (@A.comp W₀ X Y)) (F.mu (A.Hom X Y) (A.Hom W₀ X)))) =
        W.C.comp
          (F.F.map (V.C.comp (@A.comp W₀ Y Z) (V.tensorHom (V.C.id (A.Hom Y Z)) (@A.comp W₀ X Y))))
          (W.C.comp (F.mu (A.Hom Y Z) (V.tensorObj (A.Hom X Y) (A.Hom W₀ X)))
            (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z))) (F.mu (A.Hom X Y) (A.Hom W₀ X)))) := by
      rw [W.C.assoc, ← W.C.id_comp (W.C.id (F.F.obj (A.Hom Y Z))),
          ← W.tensor_comp, ← W.C.assoc (F.mu (A.Hom Y Z) (A.Hom W₀ Y)),
          ← F.F.map_id (A.Hom Y Z), ← F.mu_nat (V.C.id (A.Hom Y Z)) (@A.comp W₀ X Y),
          ← W.C.assoc, ← W.C.assoc, ← F.F.map_comp, W.C.assoc,
          F.F.map_id (A.Hom Y Z), W.C.id_comp]
    have hMap :=
      heq_smallFunctor_map F.F
        (V.tensor_assoc (A.Hom Y Z) (A.Hom X Y) (A.Hom W₀ X))
        rfl
        (@A.assoc W₀ X Y Z)
    have hCoh := F.assoc_coh (A.Hom Y Z) (A.Hom X Y) (A.Hom W₀ X)
    have hMid :=
      heq_smallCat_comp
        (W.tensor_assoc (F.F.obj (A.Hom Y Z)) (F.F.obj (A.Hom X Y)) (F.F.obj (A.Hom W₀ X)))
        (congrArg F.F.obj (V.tensor_assoc (A.Hom Y Z) (A.Hom X Y) (A.Hom W₀ X)))
        rfl
        hMap
        hCoh
    exact HEq.trans (heq_of_eq hLHS) (HEq.trans hMid (heq_of_eq hRHS).symm)

private def changeOfBaseFun {V W : StrictMonCat} (F : LaxMonFunctor V W)
    {A B : VCat V} (Φ : VFunctor A B) :
    VFunctor (changeOfBaseCat F A) (changeOfBaseCat F B) where
  obj := Φ.obj
  map := F.F.map Φ.map
  map_id X := by
    dsimp [changeOfBaseCat]
    rw [← W.C.assoc, ← F.F.map_comp, Φ.map_id]
  map_comp {X Y Z} := by
    dsimp [changeOfBaseCat]
    rw [← W.C.assoc, ← F.F.map_comp, Φ.map_comp, F.F.map_comp, W.C.assoc, F.mu_nat, ← W.C.assoc]

private theorem vFunctor_ext {V : StrictMonCat} {A B : VCat V} {Φ₁ Φ₂ : VFunctor A B}
    (hObj : Φ₁.obj = Φ₂.obj)
    (hMap : ∀ (X Y : A.Ob), HEq (@Φ₁.map X Y) (@Φ₂.map X Y)) : Φ₁ = Φ₂ := by
  cases Φ₁ with
  | mk o1 m1 _ _ =>
    cases Φ₂ with
    | mk o2 m2 _ _ =>
      dsimp only at hObj hMap
      cases hObj
      have hm : @m1 = @m2 := by
        funext X Y
        exact eq_of_heq (hMap X Y)
      cases hm
      rfl

private theorem changeOfBase_full_faithful
    (V W : StrictMonCat) (F : LaxMonFunctor V W)
    (hFaith : ∀ {A B : V.C.Obj} (f₁ f₂ : V.C.Hom A B), F.F.map f₁ = F.F.map f₂ → f₁ = f₂)
    (hFull : ∀ {A B : V.C.Obj} (g : W.C.Hom (F.F.obj A) (F.F.obj B)),
      ∃ f : V.C.Hom A B, F.F.map f = g)
    (hMuEpi : ∀ A B : V.C.Obj, IsEpi W.C (F.mu A B))
    (hEpsEpi : IsEpi W.C F.eps) :
    ∃ (onCat : VCat V → VCat W),
      ∀ (A B : VCat V),
        ∃ (onFun : VFunctor A B → VFunctor (onCat A) (onCat B)),
          (∀ Φ₁ Φ₂, onFun Φ₁ = onFun Φ₂ → Φ₁ = Φ₂) ∧
          (∀ Ψ : VFunctor (onCat A) (onCat B), ∃ Φ : VFunctor A B, onFun Φ = Ψ) := by
  refine ⟨changeOfBaseCat F, fun A B => ⟨changeOfBaseFun F, ?_, ?_⟩⟩
  · intro Φ₁ Φ₂ hEq
    have hObj : Φ₁.obj = Φ₂.obj := congrArg (VFunctor.obj (A := changeOfBaseCat F A) (B := changeOfBaseCat F B)) hEq
    apply vFunctor_ext hObj
    intro X Y
    cases Φ₁ with
    | mk o1 m1 hi1 hc1 =>
      cases Φ₂ with
      | mk o2 m2 hi2 hc2 =>
        dsimp only at hObj
        cases hObj
        have hM : F.F.map (@m1 X Y) = F.F.map (@m2 X Y) := by
          have hHeq : ∀ {Ψ₁ Ψ₂ : VFunctor (changeOfBaseCat F A) (changeOfBaseCat F B)},
              Ψ₁ = Ψ₂ → HEq (@Ψ₁.map X Y) (@Ψ₂.map X Y) := fun h => by
            cases h; exact HEq.rfl
          exact eq_of_heq (hHeq hEq)
        exact heq_of_eq (hFaith _ _ hM)
  · intro Ψ
    let m : ∀ {X Y : A.Ob}, V.C.Hom (A.Hom X Y) (B.Hom (Ψ.obj X) (Ψ.obj Y)) :=
      fun {X Y} => Classical.choose (hFull (@Ψ.map X Y))
    have hm : ∀ {X Y : A.Ob}, F.F.map (@m X Y) = @Ψ.map X Y :=
      fun {X Y} => Classical.choose_spec (hFull (@Ψ.map X Y))
    refine ⟨{
      obj := Ψ.obj
      map := @m
      map_id := fun X => by
        apply hFaith
        apply hEpsEpi
        rw [F.F.map_comp, W.C.assoc, hm]
        exact Ψ.map_id X
      map_comp := fun {X Y Z} => by
        apply hFaith
        apply hMuEpi (A.Hom Y Z) (A.Hom X Y)
        rw [F.F.map_comp, W.C.assoc, hm, F.F.map_comp, W.C.assoc,
            F.mu_nat (@m Y Z) (@m X Y), hm, hm, ← W.C.assoc,
            W.C.assoc (@Ψ.map X Z), ← W.C.assoc (F.F.map (@B.comp (Ψ.obj X) (Ψ.obj Y) (Ψ.obj Z)))]
        exact @Ψ.map_comp X Y Z
    }, ?_⟩
    apply vFunctor_ext
    · rfl
    · intro X Y
      exact heq_of_eq (@hm X Y)

/-! ### Part 4: Strictification Adjunction `L ⊣ R` and Non-Strict Gray-Category `G₀` -/

private inductive Cell2Rel (G : GrayModel) : G.Cell2 → G.Cell2 → Prop
  | inter (a b c d : G.Cell2) :
      Cell2Rel G (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d))
        (G.hcomp2 (G.vcomp2 a c) (G.vcomp2 b d))
  | hcong_l {a a' : G.Cell2} (b : G.Cell2) :
      Cell2Rel G a a' → Cell2Rel G (G.hcomp2 a b) (G.hcomp2 a' b)
  | hcong_r (a : G.Cell2) {b b' : G.Cell2} :
      Cell2Rel G b b' → Cell2Rel G (G.hcomp2 a b) (G.hcomp2 a b')
  | vcong_l {a a' : G.Cell2} (b : G.Cell2) :
      Cell2Rel G a a' → Cell2Rel G (G.vcomp2 a b) (G.vcomp2 a' b)
  | vcong_r (a : G.Cell2) {b b' : G.Cell2} :
      Cell2Rel G b b' → Cell2Rel G (G.vcomp2 a b) (G.vcomp2 a b')

private def Q2 (G : GrayModel) : Type 0 :=
  Quot (Cell2Rel G)

private def q2Mk {G : GrayModel} (a : G.Cell2) : Q2 G :=
  Quot.mk (Cell2Rel G) a

private def hcomp2Q (G : GrayModel) : Q2 G → Q2 G → Q2 G :=
  Quot.lift
    (fun a => Quot.lift (fun b => q2Mk (G.hcomp2 a b))
      (fun _ _ h => Quot.sound (Cell2Rel.hcong_r a h)))
    (fun _ _ h => by
      funext y
      induction y using Quot.ind with
      | _ b => exact Quot.sound (Cell2Rel.hcong_l b h))

private def vcomp2Q (G : GrayModel) : Q2 G → Q2 G → Q2 G :=
  Quot.lift
    (fun a => Quot.lift (fun b => q2Mk (G.vcomp2 a b))
      (fun _ _ h => Quot.sound (Cell2Rel.vcong_r a h)))
    (fun _ _ h => by
      funext y
      induction y using Quot.ind with
      | _ b => exact Quot.sound (Cell2Rel.vcong_l b h))

private theorem strict_interchange_Q2 (G : GrayModel) (u v w z : Q2 G) :
    vcomp2Q G (hcomp2Q G u v) (hcomp2Q G w z) =
      hcomp2Q G (vcomp2Q G u w) (vcomp2Q G v z) := by
  induction u using Quot.ind with
  | _ a =>
    induction v using Quot.ind with
    | _ b =>
      induction w using Quot.ind with
      | _ c =>
        induction z using Quot.ind with
        | _ d => exact Quot.sound (Cell2Rel.inter a b c d)

private inductive RawCell3 (G : GrayModel) : Q2 G → Q2 G → Type 0
  | ofG {a b : G.Cell2} (x : G.Cell3 a b) : RawCell3 G (q2Mk a) (q2Mk b)
  | id3 (u : Q2 G) : RawCell3 G u u
  | comp3 {u v w : Q2 G} : RawCell3 G v w → RawCell3 G u v → RawCell3 G u w
  | hcomp3 {u u' v v' : Q2 G} :
      RawCell3 G u u' → RawCell3 G v v' → RawCell3 G (hcomp2Q G u v) (hcomp2Q G u' v')
  | vcomp3 {u u' v v' : Q2 G} :
      RawCell3 G u u' → RawCell3 G v v' → RawCell3 G (vcomp2Q G u v) (vcomp2Q G u' v')

private inductive Cell3Rel (G : GrayModel) : {u v : Q2 G} → RawCell3 G u v → RawCell3 G u v → Prop
  | id_comp {u v : Q2 G} (x : RawCell3 G u v) :
      Cell3Rel G (RawCell3.comp3 (RawCell3.id3 v) x) x
  | comp_id {u v : Q2 G} (x : RawCell3 G u v) :
      Cell3Rel G (RawCell3.comp3 x (RawCell3.id3 u)) x
  | assoc {u v w z : Q2 G} (k : RawCell3 G w z) (y : RawCell3 G v w) (x : RawCell3 G u v) :
      Cell3Rel G (RawCell3.comp3 (RawCell3.comp3 k y) x) (RawCell3.comp3 k (RawCell3.comp3 y x))
  | hcomp_id (u v : Q2 G) :
      Cell3Rel G (RawCell3.hcomp3 (RawCell3.id3 u) (RawCell3.id3 v)) (RawCell3.id3 (hcomp2Q G u v))
  | vcomp_id (u v : Q2 G) :
      Cell3Rel G (RawCell3.vcomp3 (RawCell3.id3 u) (RawCell3.id3 v)) (RawCell3.id3 (vcomp2Q G u v))
  | hcomp_comp {u u' u'' v v' v'' : Q2 G}
      (x₂ : RawCell3 G u' u'') (x₁ : RawCell3 G u u')
      (y₂ : RawCell3 G v' v'') (y₁ : RawCell3 G v v') :
      Cell3Rel G
        (RawCell3.comp3 (RawCell3.hcomp3 x₂ y₂) (RawCell3.hcomp3 x₁ y₁))
        (RawCell3.hcomp3 (RawCell3.comp3 x₂ x₁) (RawCell3.comp3 y₂ y₁))
  | vcomp_comp {u u' u'' v v' v'' : Q2 G}
      (x₂ : RawCell3 G u' u'') (x₁ : RawCell3 G u u')
      (y₂ : RawCell3 G v' v'') (y₁ : RawCell3 G v v') :
      Cell3Rel G
        (RawCell3.comp3 (RawCell3.vcomp3 x₂ y₂) (RawCell3.vcomp3 x₁ y₁))
        (RawCell3.vcomp3 (RawCell3.comp3 x₂ x₁) (RawCell3.comp3 y₂ y₁))
  | ofG_id (a : G.Cell2) :
      Cell3Rel G (RawCell3.ofG (G.id3 a)) (RawCell3.id3 (q2Mk a))
  | ofG_comp {a b c : G.Cell2} (y : G.Cell3 b c) (x : G.Cell3 a b) :
      Cell3Rel G (RawCell3.ofG (G.comp3 y x)) (RawCell3.comp3 (RawCell3.ofG y) (RawCell3.ofG x))
  | ofG_hcomp {a a' b b' : G.Cell2} (x : G.Cell3 a a') (y : G.Cell3 b b') :
      Cell3Rel G (RawCell3.ofG (G.hcomp3 x y)) (RawCell3.hcomp3 (RawCell3.ofG x) (RawCell3.ofG y))
  | ofG_vcomp {a a' b b' : G.Cell2} (x : G.Cell3 a a') (y : G.Cell3 b b') :
      Cell3Rel G (RawCell3.ofG (G.vcomp3 x y)) (RawCell3.vcomp3 (RawCell3.ofG x) (RawCell3.ofG y))
  | ofG_interchange (a b c d : G.Cell2) :
      Cell3Rel G (RawCell3.ofG (G.interchange a b c d))
        (Eq.rec (motive := fun z _ => RawCell3 G (q2Mk (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d))) z)
          (RawCell3.id3 _) (Quot.sound (Cell2Rel.inter a b c d)))
  | comp_cong_l {u v w : Q2 G} {y₁ y₂ : RawCell3 G v w} (x : RawCell3 G u v) :
      Cell3Rel G y₁ y₂ → Cell3Rel G (RawCell3.comp3 y₁ x) (RawCell3.comp3 y₂ x)
  | comp_cong_r {u v w : Q2 G} (y : RawCell3 G v w) {x₁ x₂ : RawCell3 G u v} :
      Cell3Rel G x₁ x₂ → Cell3Rel G (RawCell3.comp3 y x₁) (RawCell3.comp3 y x₂)
  | hcomp_cong_l {u u' v v' : Q2 G} {x₁ x₂ : RawCell3 G u u'} (y : RawCell3 G v v') :
      Cell3Rel G x₁ x₂ → Cell3Rel G (RawCell3.hcomp3 x₁ y) (RawCell3.hcomp3 x₂ y)
  | hcomp_cong_r {u u' v v' : Q2 G} (x : RawCell3 G u u') {y₁ y₂ : RawCell3 G v v'} :
      Cell3Rel G y₁ y₂ → Cell3Rel G (RawCell3.hcomp3 x y₁) (RawCell3.hcomp3 x y₂)
  | vcomp_cong_l {u u' v v' : Q2 G} {x₁ x₂ : RawCell3 G u u'} (y : RawCell3 G v v') :
      Cell3Rel G x₁ x₂ → Cell3Rel G (RawCell3.vcomp3 x₁ y) (RawCell3.vcomp3 x₂ y)
  | vcomp_cong_r {u u' v v' : Q2 G} (x : RawCell3 G u u') {y₁ y₂ : RawCell3 G v v'} :
      Cell3Rel G y₁ y₂ → Cell3Rel G (RawCell3.vcomp3 x y₁) (RawCell3.vcomp3 x y₂)

private def Q3 (G : GrayModel) (u v : Q2 G) : Type 0 :=
  Quot (@Cell3Rel G u v)

private def q3Mk {G : GrayModel} {u v : Q2 G} (x : RawCell3 G u v) : Q3 G u v :=
  Quot.mk (@Cell3Rel G u v) x

private def q3Comp (G : GrayModel) {u v w : Q2 G} : Q3 G v w → Q3 G u v → Q3 G u w :=
  Quot.lift
    (fun y => Quot.lift (fun x => q3Mk (RawCell3.comp3 y x))
      (fun _ _ h => Quot.sound (Cell3Rel.comp_cong_r y h)))
    (fun _ _ h => by
      funext x
      induction x using Quot.ind with
      | _ rx => exact Quot.sound (Cell3Rel.comp_cong_l rx h))

private def q3HComp (G : GrayModel) {u u' v v' : Q2 G} :
    Q3 G u u' → Q3 G v v' → Q3 G (hcomp2Q G u v) (hcomp2Q G u' v') :=
  Quot.lift
    (fun x => Quot.lift (fun y => q3Mk (RawCell3.hcomp3 x y))
      (fun _ _ h => Quot.sound (Cell3Rel.hcomp_cong_r x h)))
    (fun _ _ h => by
      funext y
      induction y using Quot.ind with
      | _ ry => exact Quot.sound (Cell3Rel.hcomp_cong_l ry h))

private def q3VComp (G : GrayModel) {u u' v v' : Q2 G} :
    Q3 G u u' → Q3 G v v' → Q3 G (vcomp2Q G u v) (vcomp2Q G u' v') :=
  Quot.lift
    (fun x => Quot.lift (fun y => q3Mk (RawCell3.vcomp3 x y))
      (fun _ _ h => Quot.sound (Cell3Rel.vcomp_cong_r x h)))
    (fun _ _ h => by
      funext y
      induction y using Quot.ind with
      | _ ry => exact Quot.sound (Cell3Rel.vcomp_cong_l ry h))

private theorem eqRec_heq {α : Type 0} {P : α → Type 0} {a b : α} (h : a = b) (x : P a) :
    HEq (Eq.rec (motive := fun t _ => P t) x h) x := by
  cases h
  exact HEq.rfl

private theorem id3_heq {H : GrayModel} {a b : H.Cell2} (h : a = b) :
    HEq (H.id3 a) (H.id3 b) := by
  cases h
  exact HEq.rfl

private theorem eqRec_comp_left {G : GrayModel} {u v : Q2 G} (h : u = v) :
    q3Comp G
      (Eq.rec (motive := fun t _ => Q3 G t u) (q3Mk (RawCell3.id3 u)) h)
      (Eq.rec (motive := fun t _ => Q3 G u t) (q3Mk (RawCell3.id3 u)) h) =
    q3Mk (RawCell3.id3 u) := by
  cases h
  exact Quot.sound (Cell3Rel.id_comp (RawCell3.id3 u))

private theorem eqRec_comp_right {G : GrayModel} {u v : Q2 G} (h : u = v) :
    q3Comp G
      (Eq.rec (motive := fun t _ => Q3 G u t) (q3Mk (RawCell3.id3 u)) h)
      (Eq.rec (motive := fun t _ => Q3 G t u) (q3Mk (RawCell3.id3 u)) h) =
    q3Mk (RawCell3.id3 v) := by
  cases h
  exact Quot.sound (Cell3Rel.id_comp (RawCell3.id3 u))

private theorem q3Mk_eqRec {G : GrayModel} {u v : Q2 G} (h : u = v) (x : RawCell3 G u u) :
    q3Mk (Eq.rec (motive := fun t _ => RawCell3 G u t) x h) =
    Eq.rec (motive := fun t _ => Q3 G u t) (q3Mk x) h := by
  cases h
  rfl

private abbrev strictifyBase (G : GrayModel) : GrayModel where
  Cell2 := Q2 G
  Cell3 := Q3 G
  id3 u := q3Mk (RawCell3.id3 u)
  comp3 := q3Comp G
  id3_comp3 x := by
    induction x using Quot.ind with
    | _ rx => exact Quot.sound (Cell3Rel.id_comp rx)
  comp3_id3 x := by
    induction x using Quot.ind with
    | _ rx => exact Quot.sound (Cell3Rel.comp_id rx)
  assoc3 z y x := by
    induction z using Quot.ind with
    | _ rz =>
      induction y using Quot.ind with
      | _ ry =>
        induction x using Quot.ind with
        | _ rx => exact Quot.sound (Cell3Rel.assoc rz ry rx)
  hcomp2 := hcomp2Q G
  vcomp2 := vcomp2Q G
  hcomp3 := q3HComp G
  vcomp3 := q3VComp G
  hcomp3_id u v := Quot.sound (Cell3Rel.hcomp_id u v)
  vcomp3_id u v := Quot.sound (Cell3Rel.vcomp_id u v)
  hcomp3_comp x₂ x₁ y₂ y₁ := by
    induction x₂ using Quot.ind with
    | _ rx₂ =>
      induction x₁ using Quot.ind with
      | _ rx₁ =>
        induction y₂ using Quot.ind with
        | _ ry₂ =>
          induction y₁ using Quot.ind with
          | _ ry₁ => exact Quot.sound (Cell3Rel.hcomp_comp rx₂ rx₁ ry₂ ry₁)
  vcomp3_comp x₂ x₁ y₂ y₁ := by
    induction x₂ using Quot.ind with
    | _ rx₂ =>
      induction x₁ using Quot.ind with
      | _ rx₁ =>
        induction y₂ using Quot.ind with
        | _ ry₂ =>
          induction y₁ using Quot.ind with
          | _ ry₁ => exact Quot.sound (Cell3Rel.vcomp_comp rx₂ rx₁ ry₂ ry₁)
  interchange u v w z :=
    Eq.rec
      (motive := fun t _ => Q3 G (vcomp2Q G (hcomp2Q G u v) (hcomp2Q G w z)) t)
      (q3Mk (RawCell3.id3 _))
      (strict_interchange_Q2 G u v w z)
  interchangeInv u v w z :=
    Eq.rec
      (motive := fun t _ => Q3 G t (vcomp2Q G (hcomp2Q G u v) (hcomp2Q G w z)))
      (q3Mk (RawCell3.id3 _))
      (strict_interchange_Q2 G u v w z)
  interchange_left u v w z := eqRec_comp_left (strict_interchange_Q2 G u v w z)
  interchange_right u v w z := eqRec_comp_right (strict_interchange_Q2 G u v w z)

private abbrev strictify (G : GrayModel) : Strict3Model where
  base := strictifyBase G
  strict_interchange_obj := strict_interchange_Q2 G
  strict_interchange_cell u v w z :=
    eqRec_heq (P := fun t => Q3 G (vcomp2Q G (hcomp2Q G u v) (hcomp2Q G w z)) t)
      (strict_interchange_Q2 G u v w z) (q3Mk (RawCell3.id3 _))

private def strictifyUnit (G : GrayModel) : GrayHom G (strictify G).base where
  map2 := q2Mk
  map3 x := q3Mk (RawCell3.ofG x)
  map3_id a := Quot.sound (Cell3Rel.ofG_id a)
  map3_comp y x := Quot.sound (Cell3Rel.ofG_comp y x)
  map2_hcomp _ _ := rfl
  map2_vcomp _ _ := rfl
  map3_hcomp x y := heq_of_eq (Quot.sound (Cell3Rel.ofG_hcomp x y))
  map3_vcomp x y := heq_of_eq (Quot.sound (Cell3Rel.ofG_vcomp x y))
  map3_interchange a b c d := by
    dsimp [strictify, strictifyBase]
    have hEq := Quot.sound (Cell3Rel.ofG_interchange a b c d)
    have hLift := q3Mk_eqRec (Quot.sound (Cell2Rel.inter a b c d))
      (RawCell3.id3 (q2Mk (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d))))
    exact heq_of_eq (hEq.trans hLift)

private theorem grayHom_ext {G H : GrayModel} {f₁ f₂ : GrayHom G H}
    (h2 : ∀ a, f₁.map2 a = f₂.map2 a)
    (h3 : ∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (f₁.map3 x) (f₂.map3 x)) :
    f₁ = f₂ := by
  cases f₁ with
  | mk m2_1 m3_1 _ _ _ _ _ _ _ =>
    cases f₂ with
    | mk m2_2 m3_2 _ _ _ _ _ _ _ =>
      have hm2 : m2_1 = m2_2 := funext h2
      cases hm2
      have hm3 : @m3_1 = @m3_2 := by
        funext a b x
        exact eq_of_heq (h3 x)
      cases hm3
      rfl

private theorem heq_cell3_comp {H : GrayModel}
    {a₁ b₁ c₁ a₂ b₂ c₂ : H.Cell2}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {y₁ : H.Cell3 b₁ c₁} {y₂ : H.Cell3 b₂ c₂}
    {x₁ : H.Cell3 a₁ b₁} {x₂ : H.Cell3 a₂ b₂}
    (hy : HEq y₁ y₂) (hx : HEq x₁ x₂) :
    HEq (H.comp3 y₁ x₁) (H.comp3 y₂ x₂) := by
  cases ha; cases hb; cases hc
  cases eq_of_heq hy; cases eq_of_heq hx
  exact HEq.rfl

private theorem heq_cell3_hcomp {H : GrayModel}
    {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' : H.Cell2}
    (ha : a₁ = a₂) (ha' : a₁' = a₂') (hb : b₁ = b₂) (hb' : b₁' = b₂')
    {x₁ : H.Cell3 a₁ a₁'} {x₂ : H.Cell3 a₂ a₂'}
    {y₁ : H.Cell3 b₁ b₁'} {y₂ : H.Cell3 b₂ b₂'}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (H.hcomp3 x₁ y₁) (H.hcomp3 x₂ y₂) := by
  cases ha; cases ha'; cases hb; cases hb'
  cases eq_of_heq hx; cases eq_of_heq hy
  exact HEq.rfl

private theorem heq_cell3_vcomp {H : GrayModel}
    {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' : H.Cell2}
    (ha : a₁ = a₂) (ha' : a₁' = a₂') (hb : b₁ = b₂) (hb' : b₁' = b₂')
    {x₁ : H.Cell3 a₁ a₁'} {x₂ : H.Cell3 a₂ a₂'}
    {y₁ : H.Cell3 b₁ b₁'} {y₂ : H.Cell3 b₂ b₂'}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (H.vcomp3 x₁ y₁) (H.vcomp3 x₂ y₂) := by
  cases ha; cases ha'; cases hb; cases hb'
  cases eq_of_heq hx; cases eq_of_heq hy
  exact HEq.rfl

private theorem map2_respects_cell2Rel {G : GrayModel} {S : Strict3Model}
    (f : GrayHom G S.base) {a b : G.Cell2} (h : Cell2Rel G a b) :
    f.map2 a = f.map2 b := by
  induction h with
  | inter a b c d =>
      rw [f.map2_vcomp, f.map2_hcomp, f.map2_hcomp,
          f.map2_hcomp, f.map2_vcomp, f.map2_vcomp]
      exact S.strict_interchange_obj (f.map2 a) (f.map2 b) (f.map2 c) (f.map2 d)
  | hcong_l b _ ih =>
      rw [f.map2_hcomp, f.map2_hcomp, ih]
  | hcong_r a _ ih =>
      rw [f.map2_hcomp, f.map2_hcomp, ih]
  | vcong_l b _ ih =>
      rw [f.map2_vcomp, f.map2_vcomp, ih]
  | vcong_r a _ ih =>
      rw [f.map2_vcomp, f.map2_vcomp, ih]

private def liftMap2 {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base) :
    Q2 G → S.base.Cell2 :=
  Quot.lift f.map2 (fun _ _ h => map2_respects_cell2Rel f h)

private theorem liftMap2_hcomp {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    (u v : Q2 G) :
    liftMap2 f (hcomp2Q G u v) = S.base.hcomp2 (liftMap2 f u) (liftMap2 f v) := by
  induction u using Quot.ind with
  | _ a =>
    induction v using Quot.ind with
    | _ b => exact f.map2_hcomp a b

private theorem liftMap2_vcomp {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    (u v : Q2 G) :
    liftMap2 f (vcomp2Q G u v) = S.base.vcomp2 (liftMap2 f u) (liftMap2 f v) := by
  induction u using Quot.ind with
  | _ a =>
    induction v using Quot.ind with
    | _ b => exact f.map2_vcomp a b

private def liftRaw3 {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base) :
    {u v : Q2 G} → RawCell3 G u v → S.base.Cell3 (liftMap2 f u) (liftMap2 f v)
  | _, _, RawCell3.ofG x => f.map3 x
  | _, _, RawCell3.id3 u => S.base.id3 (liftMap2 f u)
  | _, _, RawCell3.comp3 y x => S.base.comp3 (liftRaw3 f y) (liftRaw3 f x)
  | _, _, RawCell3.hcomp3 x y =>
      Eq.rec (motive := fun t _ => S.base.Cell3 t _)
        (Eq.rec (motive := fun t' _ => S.base.Cell3 _ t')
          (S.base.hcomp3 (liftRaw3 f x) (liftRaw3 f y))
          (liftMap2_hcomp f _ _).symm)
        (liftMap2_hcomp f _ _).symm
  | _, _, RawCell3.vcomp3 x y =>
      Eq.rec (motive := fun t _ => S.base.Cell3 t _)
        (Eq.rec (motive := fun t' _ => S.base.Cell3 _ t')
          (S.base.vcomp3 (liftRaw3 f x) (liftRaw3 f y))
          (liftMap2_vcomp f _ _).symm)
        (liftMap2_vcomp f _ _).symm

private theorem liftRaw3_hcomp_heq {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    {u u' v v' : Q2 G} (x : RawCell3 G u u') (y : RawCell3 G v v') :
    HEq (liftRaw3 f (RawCell3.hcomp3 x y)) (S.base.hcomp3 (liftRaw3 f x) (liftRaw3 f y)) := by
  dsimp only [liftRaw3]
  refine HEq.trans (eqRec_heq (P := fun t => S.base.Cell3 t _) (liftMap2_hcomp f u v).symm _) ?_
  exact eqRec_heq (P := fun t' => S.base.Cell3 _ t') (liftMap2_hcomp f u' v').symm _

private theorem liftRaw3_vcomp_heq {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    {u u' v v' : Q2 G} (x : RawCell3 G u u') (y : RawCell3 G v v') :
    HEq (liftRaw3 f (RawCell3.vcomp3 x y)) (S.base.vcomp3 (liftRaw3 f x) (liftRaw3 f y)) := by
  dsimp only [liftRaw3]
  refine HEq.trans (eqRec_heq (P := fun t => S.base.Cell3 t _) (liftMap2_vcomp f u v).symm _) ?_
  exact eqRec_heq (P := fun t' => S.base.Cell3 _ t') (liftMap2_vcomp f u' v').symm _

private theorem liftRaw3_eqRec {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    {u v : Q2 G} (h : u = v) (x : RawCell3 G u u) :
    HEq (liftRaw3 f (Eq.rec (motive := fun t _ => RawCell3 G u t) x h)) (liftRaw3 f x) := by
  cases h
  exact HEq.rfl

private theorem liftRaw3_respects_rel {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    {u v : Q2 G} {x y : RawCell3 G u v} (h : Cell3Rel G x y) :
    liftRaw3 f x = liftRaw3 f y := by
  induction h with
  | id_comp x => exact S.base.id3_comp3 (liftRaw3 f x)
  | comp_id x => exact S.base.comp3_id3 (liftRaw3 f x)
  | assoc k y x => exact S.base.assoc3 (liftRaw3 f k) (liftRaw3 f y) (liftRaw3 f x)
  | hcomp_id u v =>
      apply eq_of_heq
      refine HEq.trans (liftRaw3_hcomp_heq f (RawCell3.id3 u) (RawCell3.id3 v)) ?_
      dsimp only [liftRaw3]
      rw [S.base.hcomp3_id]
      have hObj := liftMap2_hcomp f u v
      generalize hA : liftMap2 f (hcomp2Q G u v) = A at hObj ⊢
      cases hObj
      exact HEq.rfl
  | vcomp_id u v =>
      apply eq_of_heq
      refine HEq.trans (liftRaw3_vcomp_heq f (RawCell3.id3 u) (RawCell3.id3 v)) ?_
      dsimp only [liftRaw3]
      rw [S.base.vcomp3_id]
      have hObj := liftMap2_vcomp f u v
      generalize hA : liftMap2 f (vcomp2Q G u v) = A at hObj ⊢
      cases hObj
      exact HEq.rfl
  | hcomp_comp x₂ x₁ y₂ y₁ =>
      apply eq_of_heq
      have hL : HEq (liftRaw3 f (RawCell3.comp3 (RawCell3.hcomp3 x₂ y₂) (RawCell3.hcomp3 x₁ y₁)))
          (S.base.comp3 (S.base.hcomp3 (liftRaw3 f x₂) (liftRaw3 f y₂))
            (S.base.hcomp3 (liftRaw3 f x₁) (liftRaw3 f y₁))) :=
        heq_cell3_comp (liftMap2_hcomp f _ _) (liftMap2_hcomp f _ _) (liftMap2_hcomp f _ _)
          (liftRaw3_hcomp_heq f x₂ y₂) (liftRaw3_hcomp_heq f x₁ y₁)
      have hR : HEq (liftRaw3 f (RawCell3.hcomp3 (RawCell3.comp3 x₂ x₁) (RawCell3.comp3 y₂ y₁)))
          (S.base.hcomp3 (S.base.comp3 (liftRaw3 f x₂) (liftRaw3 f x₁))
            (S.base.comp3 (liftRaw3 f y₂) (liftRaw3 f y₁))) :=
        liftRaw3_hcomp_heq f (RawCell3.comp3 x₂ x₁) (RawCell3.comp3 y₂ y₁)
      exact HEq.trans hL (HEq.trans (heq_of_eq (S.base.hcomp3_comp _ _ _ _)) hR.symm)
  | vcomp_comp x₂ x₁ y₂ y₁ =>
      apply eq_of_heq
      have hL : HEq (liftRaw3 f (RawCell3.comp3 (RawCell3.vcomp3 x₂ y₂) (RawCell3.vcomp3 x₁ y₁)))
          (S.base.comp3 (S.base.vcomp3 (liftRaw3 f x₂) (liftRaw3 f y₂))
            (S.base.vcomp3 (liftRaw3 f x₁) (liftRaw3 f y₁))) :=
        heq_cell3_comp (liftMap2_vcomp f _ _) (liftMap2_vcomp f _ _) (liftMap2_vcomp f _ _)
          (liftRaw3_vcomp_heq f x₂ y₂) (liftRaw3_vcomp_heq f x₁ y₁)
      have hR : HEq (liftRaw3 f (RawCell3.vcomp3 (RawCell3.comp3 x₂ x₁) (RawCell3.comp3 y₂ y₁)))
          (S.base.vcomp3 (S.base.comp3 (liftRaw3 f x₂) (liftRaw3 f x₁))
            (S.base.comp3 (liftRaw3 f y₂) (liftRaw3 f y₁))) :=
        liftRaw3_vcomp_heq f (RawCell3.comp3 x₂ x₁) (RawCell3.comp3 y₂ y₁)
      exact HEq.trans hL (HEq.trans (heq_of_eq (S.base.vcomp3_comp _ _ _ _)) hR.symm)
  | ofG_id a => exact f.map3_id a
  | ofG_comp y x => exact f.map3_comp y x
  | ofG_hcomp x y =>
      apply eq_of_heq
      exact HEq.trans (f.map3_hcomp x y) (liftRaw3_hcomp_heq f (RawCell3.ofG x) (RawCell3.ofG y)).symm
  | ofG_vcomp x y =>
      apply eq_of_heq
      exact HEq.trans (f.map3_vcomp x y) (liftRaw3_vcomp_heq f (RawCell3.ofG x) (RawCell3.ofG y)).symm
  | ofG_interchange a b c d =>
      apply eq_of_heq
      have h1 : HEq (f.map3 (G.interchange a b c d))
          (S.base.id3 (S.base.vcomp2 (S.base.hcomp2 (f.map2 a) (f.map2 b))
            (S.base.hcomp2 (f.map2 c) (f.map2 d)))) :=
        HEq.trans (f.map3_interchange a b c d)
          (S.strict_interchange_cell (f.map2 a) (f.map2 b) (f.map2 c) (f.map2 d))
      have h2 : HEq (liftRaw3 f
          (Eq.rec (motive := fun z _ => RawCell3 G (q2Mk (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d))) z)
            (RawCell3.id3 _) (Quot.sound (Cell2Rel.inter a b c d))))
          (S.base.id3 (f.map2 (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d)))) :=
        liftRaw3_eqRec f (Quot.sound (Cell2Rel.inter a b c d)) (RawCell3.id3 _)
      have hObj : S.base.vcomp2 (S.base.hcomp2 (f.map2 a) (f.map2 b))
            (S.base.hcomp2 (f.map2 c) (f.map2 d)) =
          f.map2 (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d)) := by
        rw [f.map2_vcomp, f.map2_hcomp, f.map2_hcomp]
      have hId := id3_heq hObj
      exact HEq.trans h1 (HEq.trans hId h2.symm)
  | comp_cong_l x _ ih =>
      dsimp only [liftRaw3]
      rw [ih]
  | comp_cong_r y _ ih =>
      dsimp only [liftRaw3]
      rw [ih]
  | hcomp_cong_l y _ ih =>
      dsimp only [liftRaw3]
      rw [ih]
  | hcomp_cong_r x _ ih =>
      dsimp only [liftRaw3]
      rw [ih]
  | vcomp_cong_l y _ ih =>
      dsimp only [liftRaw3]
      rw [ih]
  | vcomp_cong_r x _ ih =>
      dsimp only [liftRaw3]
      rw [ih]

private def liftGrayHom {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base) :
    GrayHom (strictify G).base S.base where
  map2 := liftMap2 f
  map3 := Quot.lift (liftRaw3 f) (fun _ _ h => liftRaw3_respects_rel f h)
  map3_id _ := rfl
  map3_comp y x := by
    induction y using Quot.ind with
    | _ ry =>
      induction x using Quot.ind with
      | _ rx => rfl
  map2_hcomp := liftMap2_hcomp f
  map2_vcomp := liftMap2_vcomp f
  map3_hcomp x y := by
    induction x using Quot.ind with
    | _ rx =>
      induction y using Quot.ind with
      | _ ry => exact liftRaw3_hcomp_heq f rx ry
  map3_vcomp x y := by
    induction x using Quot.ind with
    | _ rx =>
      induction y using Quot.ind with
      | _ ry => exact liftRaw3_vcomp_heq f rx ry
  map3_interchange u v w z := by
    have hLiftEq : ∀ {a b : Q2 G} (h : a = b) (x : Q3 G a a),
        HEq (Quot.lift (liftRaw3 f) (fun _ _ hr => liftRaw3_respects_rel f hr)
              (Eq.rec (motive := fun t _ => Q3 G a t) x h))
            (Quot.lift (liftRaw3 f) (fun _ _ hr => liftRaw3_respects_rel f hr) x) := by
      intro a b h x; cases h; exact HEq.rfl
    have hL := hLiftEq (strict_interchange_Q2 G u v w z) (q3Mk (RawCell3.id3 _))
    have hObj : liftMap2 f (vcomp2Q G (hcomp2Q G u v) (hcomp2Q G w z)) =
        S.base.vcomp2 (S.base.hcomp2 (liftMap2 f u) (liftMap2 f v))
          (S.base.hcomp2 (liftMap2 f w) (liftMap2 f z)) := by
      rw [liftMap2_vcomp, liftMap2_hcomp, liftMap2_hcomp]
    have hId := id3_heq hObj
    exact HEq.trans hL (HEq.trans hId
      (S.strict_interchange_cell (liftMap2 f u) (liftMap2 f v) (liftMap2 f w) (liftMap2 f z)).symm)

private theorem strictify_adjunction (G : GrayModel) :
    ∃ (LG : Strict3Model) (η : GrayHom G LG.base),
      ∀ (S : Strict3Model) (f : GrayHom G S.base),
        ∃ (f' : GrayHom LG.base S.base),
          (∀ a, f'.map2 (η.map2 a) = f.map2 a) ∧
          (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (f'.map3 (η.map3 x)) (f.map3 x)) ∧
          (∀ (g' : GrayHom LG.base S.base),
            (∀ a, g'.map2 (η.map2 a) = f.map2 a) →
            (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (g'.map3 (η.map3 x)) (f.map3 x)) →
            g' = f') := by
  refine ⟨strictify G, strictifyUnit G, fun S f => ⟨liftGrayHom f, fun _ => rfl, fun _ => HEq.rfl, ?_⟩⟩
  intro g' h2 h3
  have hMap2 : ∀ u : Q2 G, g'.map2 u = (liftGrayHom f).map2 u := by
    intro u
    induction u using Quot.ind with
    | _ a => exact h2 a
  apply grayHom_ext hMap2
  intro u v qx
  induction qx using Quot.ind with
  | _ rx =>
    induction rx with
    | ofG x => exact h3 x
    | id3 u =>
        exact HEq.trans (heq_of_eq (g'.map3_id u))
          (HEq.trans (id3_heq (hMap2 u)) (heq_of_eq ((liftGrayHom f).map3_id u)).symm)
    | comp3 ry rx ihy ihx =>
        exact HEq.trans (heq_of_eq (g'.map3_comp (q3Mk ry) (q3Mk rx)))
          (HEq.trans (heq_cell3_comp (hMap2 _) (hMap2 _) (hMap2 _) ihy ihx)
            (heq_of_eq ((liftGrayHom f).map3_comp (q3Mk ry) (q3Mk rx))).symm)
    | hcomp3 rx ry ihx ihy =>
        have hgh := g'.map3_hcomp (q3Mk rx) (q3Mk ry)
        have hfh := (liftGrayHom f).map3_hcomp (q3Mk rx) (q3Mk ry)
        exact HEq.trans hgh (HEq.trans (heq_cell3_hcomp (hMap2 _) (hMap2 _) (hMap2 _) (hMap2 _) ihx ihy) hfh.symm)
    | vcomp3 rx ry ihx ihy =>
        have hgv := g'.map3_vcomp (q3Mk rx) (q3Mk ry)
        have hfv := (liftGrayHom f).map3_vcomp (q3Mk rx) (q3Mk ry)
        exact HEq.trans hgv (HEq.trans (heq_cell3_vcomp (hMap2 _) (hMap2 _) (hMap2 _) (hMap2 _) ihx ihy) hfv.symm)

private theorem bool_xor_interchange (x₂ x₁ y₂ y₁ : Bool) :
    xor (xor x₂ y₂) (xor x₁ y₁) = xor (xor x₂ x₁) (xor y₂ y₁) := by
  cases x₂ <;> cases x₁ <;> cases y₂ <;> cases y₁ <;> rfl

private abbrev nonStrictGray : GrayModel where
  Cell2 := PUnit
  Cell3 _ _ := Bool
  id3 _ := false
  comp3 := xor
  id3_comp3 x := Bool.false_xor x
  comp3_id3 x := Bool.xor_false x
  assoc3 z y x := Bool.xor_assoc z y x
  hcomp2 _ _ := PUnit.unit
  vcomp2 _ _ := PUnit.unit
  hcomp3 := xor
  vcomp3 := xor
  hcomp3_id _ _ := rfl
  vcomp3_id _ _ := rfl
  hcomp3_comp := bool_xor_interchange
  vcomp3_comp := bool_xor_interchange
  interchange _ _ _ _ := true
  interchangeInv _ _ _ _ := true
  interchange_left _ _ _ _ := rfl
  interchange_right _ _ _ _ := rfl

private theorem nonStrictGray_not_strict :
    ∃ G₀ : GrayModel,
      ¬ ∃ (S : Strict3Model) (f : GrayHom G₀ S.base) (g : GrayHom S.base G₀),
        (∀ a, g.map2 (f.map2 a) = a) ∧
        (∀ {a b : G₀.Cell2} (x : G₀.Cell3 a b), HEq (g.map3 (f.map3 x)) x) := by
  refine ⟨nonStrictGray, ?_⟩
  rintro ⟨S, f, g, _, hgf⟩
  have h1 : HEq (f.map3 (nonStrictGray.interchange PUnit.unit PUnit.unit PUnit.unit PUnit.unit))
      (S.base.id3 (S.base.vcomp2 (S.base.hcomp2 (f.map2 PUnit.unit) (f.map2 PUnit.unit))
        (S.base.hcomp2 (f.map2 PUnit.unit) (f.map2 PUnit.unit)))) :=
    HEq.trans (f.map3_interchange PUnit.unit PUnit.unit PUnit.unit PUnit.unit)
      (S.strict_interchange_cell (f.map2 PUnit.unit) (f.map2 PUnit.unit)
        (f.map2 PUnit.unit) (f.map2 PUnit.unit))
  have hObj : S.base.vcomp2 (S.base.hcomp2 (f.map2 PUnit.unit) (f.map2 PUnit.unit))
      (S.base.hcomp2 (f.map2 PUnit.unit) (f.map2 PUnit.unit)) = f.map2 PUnit.unit := by
    rw [← f.map2_hcomp, ← f.map2_vcomp]
  have h2 : f.map3 (a := PUnit.unit) (b := PUnit.unit) true = S.base.id3 (f.map2 PUnit.unit) :=
    eq_of_heq (HEq.trans h1 (id3_heq hObj))
  have h3 : g.map3 (f.map3 (a := PUnit.unit) (b := PUnit.unit) true) = false := by
    rw [h2, g.map3_id]
  have h4 : g.map3 (f.map3 (a := PUnit.unit) (b := PUnit.unit) true) = true :=
    eq_of_heq (hgf (a := PUnit.unit) (b := PUnit.unit) true)
  exact Bool.noConfusion (h4.symm.trans h3)

end OMA.P_mo_483338

theorem OMA.solution : type_of% @OMA.S_mo_483338.main :=
  ⟨OMA.P_mo_483338.catEnriched_equiv_twoCat,
   OMA.P_mo_483338.sqGray_vs_sqCart,
   OMA.P_mo_483338.changeOfBase_full_faithful,
   ⟨OMA.P_mo_483338.strictify_adjunction,
    OMA.P_mo_483338.nonStrictGray_not_strict⟩⟩
