/-
Constructive proof for MathOverflow #351992.
-/

import OMAStatements.S_mo_351992

open OMA.S_mo_351992

private theorem coDayElem_ext {C : MonoidalCat} {F G : SetFunctor C.toSmallCat} {c : C.Obj}
    {x y : CoDayElem F G c} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem setNatTrans_ext {C : SmallCat} {F G : SetFunctor C}
    {η θ : SetNatTrans F G} (h : η.app = θ.app) : η = θ := by
  cases η
  cases θ
  cases h
  rfl

private def coDayUniversalEquiv (C : MonoidalCat) (H F G : SetFunctor C.toSmallCat) :
    SetNatTrans H (coDay F G) ≃ OplaxBimap H F G where
  toFun η :=
    { app := fun a b x => (η.app (C.tensorObj a b) x).val a b (C.id _)
      nat := fun f g x => by
        have hnat := congrArg (fun e => e.val _ _ (C.id _))
          (η.naturality (C.tensorHom f g) x)
        dsimp [coDay] at hnat
        rw [hnat, C.comp_id]
        have hco := (η.app _ x).nat f g (C.id _)
        rw [C.id_comp] at hco
        exact hco }
  invFun β :=
    { app := fun c x =>
        { val := fun a b h => β.app a b (H.map h x)
          nat := fun f g h => by
            rw [H.map_comp]
            exact β.nat f g (H.map h x) }
      naturality := fun f x => by
        apply coDayElem_ext
        funext a b h
        dsimp [coDay]
        rw [H.map_comp] }
  left_inv η := by
    apply setNatTrans_ext
    funext c x
    apply coDayElem_ext
    funext a b h
    have hnat := congrArg (fun e => e.val a b (C.id _)) (η.naturality h x)
    dsimp [coDay] at hnat
    rw [hnat, C.comp_id]
  right_inv β := by
    cases β
    simp only [OplaxBimap.mk.injEq]
    funext a b x
    rw [H.map_id]

private def coDayComonoidEquiv (C : MonoidalCat) (F : SetFunctor C.toSmallCat) :
    CoDayComonoid F ≃ SetOplaxMonoidal F where
  toFun M :=
    let β := (coDayUniversalEquiv C F F F) M.comul
    { comul := β.app
      comul_nat := β.nat
      counit := M.counit
      coassoc := fun a b c x => by
        have hnat := congrArg (fun e => e.val (C.tensorObj a b) c (C.id _))
          (M.comul.naturality (C.assocInv a b c) x)
        dsimp [coDay] at hnat
        rw [C.comp_id] at hnat
        have hco := M.coassoc a b c x
        simpa [β, coDayUniversalEquiv, hnat] using hco
      left_counit := fun a x => by
        have hnat := congrArg (fun e => e.val C.unitObj a (C.id _))
          (M.comul.naturality (C.leftUnitorInv a) x)
        dsimp [coDay] at hnat
        rw [C.comp_id] at hnat
        have hlc := M.left_counit a x
        simpa [β, coDayUniversalEquiv, hnat] using hlc
      right_counit := fun a x => by
        have hnat := congrArg (fun e => e.val a C.unitObj (C.id _))
          (M.comul.naturality (C.rightUnitorInv a) x)
        dsimp [coDay] at hnat
        rw [C.comp_id] at hnat
        have hrc := M.right_counit a x
        simpa [β, coDayUniversalEquiv, hnat] using hrc }
  invFun O :=
    let β : OplaxBimap F F F := ⟨O.comul, O.comul_nat⟩
    { comul := (coDayUniversalEquiv C F F F).symm β
      counit := O.counit
      coassoc := fun a b c x => by
        simpa [β, coDayUniversalEquiv, F.map_id] using O.coassoc a b c x
      left_counit := fun a x => by
        simpa [β, coDayUniversalEquiv] using O.left_counit a x
      right_counit := fun a x => by
        simpa [β, coDayUniversalEquiv] using O.right_counit a x }
  left_inv M := by
    cases M with
    | mk comul counit coassoc left_counit right_counit =>
      simp only [CoDayComonoid.mk.injEq, and_true]
      exact (coDayUniversalEquiv C F F F).left_inv comul
  right_inv O := by
    cases O with
    | mk comul comul_nat counit coassoc left_counit right_counit =>
      simp only [SetOplaxMonoidal.mk.injEq, and_true]
      funext a b x
      dsimp [coDayUniversalEquiv]
      rw [F.map_id]

private def oplaxOpEquiv (C D : MonoidalCat)
    (F : CatFunctor C.toSmallCat D.toSmallCat) :
    OplaxMonoidal F ≃ LaxMonoidal (C := C.op) (D := D.op) F.op where
  toFun O :=
    { mul := O.comul
      mul_nat := fun f g => (O.comul_nat f g).symm
      one := O.counit
      assoc := fun a b c =>
        (D.assoc _ _ _).trans ((O.coassoc a b c).trans (D.assoc _ _ _).symm)
      left_unit := fun a =>
        (D.assoc _ _ _).trans (O.left_counit a)
      right_unit := fun a =>
        (D.assoc _ _ _).trans (O.right_counit a) }
  invFun L :=
    { comul := L.mul
      comul_nat := fun f g => (L.mul_nat f g).symm
      counit := L.one
      coassoc := fun a b c =>
        (D.assoc _ _ _).symm.trans ((L.assoc a b c).trans (D.assoc _ _ _))
      left_counit := fun a =>
        (D.assoc _ _ _).symm.trans (L.left_unit a)
      right_counit := fun a =>
        (D.assoc _ _ _).symm.trans (L.right_unit a) }
  left_inv O := by
    cases O
    rfl
  right_inv L := by
    cases L
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_351992.main :=
  ⟨fun C H F G => ⟨coDayUniversalEquiv C H F G⟩,
   fun C F => ⟨coDayComonoidEquiv C F⟩,
   fun C D F => ⟨oplaxOpEquiv C D F⟩⟩
