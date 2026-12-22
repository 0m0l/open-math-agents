import OMAStatements.S_mo_409862

namespace OMA.S_mo_409862_Proof

open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_409862

/-- A two-object walking arrow category `0 → 1`. -/
inductive TwoObj : Type
  | zero
  | one
  deriving DecidableEq

def TwoObj.le : TwoObj → TwoObj → Prop
  | .zero, _ => True
  | .one, .one => True
  | .one, .zero => False

lemma TwoObj.le_refl (x : TwoObj) : TwoObj.le x x := by
  cases x <;> trivial

lemma TwoObj.le_trans {x y z : TwoObj} (hxy : TwoObj.le x y) (hyz : TwoObj.le y z) :
    TwoObj.le x z := by
  cases x <;> cases y <;> cases z <;> simp_all [TwoObj.le]

lemma TwoObj.le_antisymm {x y : TwoObj} (hxy : TwoObj.le x y) (hyx : TwoObj.le y x) :
    x = y := by
  cases x <;> cases y <;> simp_all [TwoObj.le]

instance : SmallCategory TwoObj where
  Hom x y := PLift (TwoObj.le x y)
  id x := ⟨TwoObj.le_refl x⟩
  comp f g := ⟨TwoObj.le_trans f.down g.down⟩

instance (x y : TwoObj) : Subsingleton (x ⟶ y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- `TwoObj` has all finite limits (indeed, all small limits, as a complete lattice). -/
instance : HasFiniteLimits TwoObj := by
  classical
  refine ⟨fun J _ _ => ⟨fun F => ?_⟩⟩
  let pt : TwoObj := if ∃ j : J, F.obj j = .zero then .zero else .one
  let c : Cone F :=
    { pt := pt
      π :=
        { app := fun j => ⟨by
            dsimp only [pt]
            split_ifs with h
            · trivial
            · cases hj : F.obj j
              · exact False.elim (h ⟨j, hj⟩)
              · trivial⟩
          naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  refine ⟨⟨c,
    { lift := fun s => ⟨by
        dsimp only [c, pt]
        split_ifs with h
        · rcases h with ⟨j, hj⟩
          have hle := (s.π.app j).down
          rw [hj] at hle
          cases hs : s.pt <;> simp_all [TwoObj.le]
        · cases s.pt <;> trivial⟩
      fac := fun _ _ => Subsingleton.elim _ _
      uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩

/-- `TwoObj` has all finite colimits (indeed, all small colimits, as a complete lattice). -/
instance : HasFiniteColimits TwoObj := by
  classical
  refine ⟨fun J _ _ => ⟨fun F => ?_⟩⟩
  let pt : TwoObj := if ∃ j : J, F.obj j = .one then .one else .zero
  let c : Cocone F :=
    { pt := pt
      ι :=
        { app := fun j => ⟨by
            dsimp only [pt]
            split_ifs with h
            · cases F.obj j <;> trivial
            · cases hj : F.obj j
              · trivial
              · exact False.elim (h ⟨j, hj⟩)⟩
          naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  refine ⟨⟨c,
    { desc := fun s => ⟨by
        dsimp only [c, pt]
        split_ifs with h
        · rcases h with ⟨j, hj⟩
          have hle := (s.ι.app j).down
          rw [hj] at hle
          cases hs : s.pt <;> simp_all [TwoObj.le]
        · trivial⟩
      fac := fun _ _ => Subsingleton.elim _ _
      uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩

/-- The model structure on `TwoObj` with `W = all`, `Cof = all`, `Fib = isomorphisms`. -/
instance : ModelCategory TwoObj where
  categoryWithWeakEquivalences := ⟨⊤⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithFibrations := ⟨MorphismProperty.isomorphisms TwoObj⟩
  cm1a := inferInstance
  cm1b := inferInstance
  cm2 := by
    change (⊤ : MorphismProperty TwoObj).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := ⟨fun _ _ => trivial⟩
  cm3b := by
    change (MorphismProperty.isomorphisms TwoObj).IsStableUnderRetracts
    infer_instance
  cm3c := ⟨fun _ _ => trivial⟩
  cm4a := fun {A B X Y} i p _ _ hp => by
    have hpIso : IsIso p := hp.mem
    exact ⟨fun {f g} _ => ⟨⟨⟨g ≫ inv p, Subsingleton.elim _ _, by simp⟩⟩⟩⟩
  cm4b := fun {A B X Y} i p _ hp _ => by
    have hpIso : IsIso p := hp.mem
    exact ⟨fun {f g} _ => ⟨⟨⟨g ≫ inv p, Subsingleton.elim _ _, by simp⟩⟩⟩⟩
  cm5a := ⟨fun {X Y} f => ⟨{
    Z := Y
    i := f
    p := 𝟙 Y
    hi := ⟨trivial, trivial⟩
    hp := show IsIso (𝟙 Y) from inferInstance
    fac := Category.comp_id f }⟩⟩
  cm5b := ⟨fun {X Y} f => ⟨{
    Z := Y
    i := f
    p := 𝟙 Y
    hi := trivial
    hp := ⟨show IsIso (𝟙 Y) from inferInstance, trivial⟩
    fac := Category.comp_id f }⟩⟩

lemma TwoObj.eq_of_isIso {x y : TwoObj} (f : x ⟶ y) [IsIso f] : x = y :=
  TwoObj.le_antisymm f.down (inv f).down

/-- Discrete category on `TwoObj`. -/
def DiscTwo : Type := TwoObj

instance : SmallCategory DiscTwo where
  Hom x y := PLift (x = y)
  id x := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

lemma spanHom_eq {x z : SpanCat TwoObj} (f : x ⟶ z) : x.obj = z.obj := by
  refine Quotient.inductionOn f (fun s => ?_)
  have hL : IsIso s.left := s.left_trivFib.1
  have hR : IsIso s.right := s.right_fib
  have hx : s.apex = x.obj := @TwoObj.eq_of_isIso _ _ s.left hL
  have hz : s.apex = z.obj := @TwoObj.eq_of_isIso _ _ s.right hR
  exact hx.symm.trans hz

/-- Functor sending `SpanCat TwoObj` to the discrete category `DiscTwo`. -/
def spanToDisc : SpanCat TwoObj ⥤ DiscTwo where
  obj x := x.obj
  map f := ⟨spanHom_eq f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma spanToDisc_inverts : (spanWeakEquivalences TwoObj).IsInvertedBy spanToDisc := by
  intro x y f _
  refine ⟨⟨⟨(spanHom_eq f).symm⟩, rfl, rfl⟩⟩

lemma localized_twoObj_nonempty_hom
    (X Y : (weakEquivalences TwoObj).Localization) : Nonempty (X ⟶ Y) := by
  let x : TwoObj := X.as.obj
  let y : TwoObj := Y.as.obj
  have hX : X = (weakEquivalences TwoObj).Q.obj x := rfl
  have hY : Y = (weakEquivalences TwoObj).Q.obj y := rfl
  rw [hX, hY]
  let fx : x ⟶ TwoObj.one := ⟨by cases x <;> trivial⟩
  let fy : y ⟶ TwoObj.one := ⟨by cases y <;> trivial⟩
  exact ⟨(weakEquivalences TwoObj).Q.map fx ≫
    (Localization.Construction.wIso (W := weakEquivalences TwoObj) fy trivial).inv⟩

end OMA.S_mo_409862_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409862.main) := by
  intro hmain
  open CategoryTheory HomotopicalAlgebra OMA.S_mo_409862 OMA.S_mo_409862_Proof in
  obtain ⟨E⟩ := hmain TwoObj
  let A : (spanWeakEquivalences TwoObj).Localization :=
    (spanWeakEquivalences TwoObj).Q.obj ⟨TwoObj.zero⟩
  let B : (spanWeakEquivalences TwoObj).Localization :=
    (spanWeakEquivalences TwoObj).Q.obj ⟨TwoObj.one⟩
  obtain ⟨u⟩ := localized_twoObj_nonempty_hom (E.inverse.obj A) (E.inverse.obj B)
  let φ : A ⟶ B := (E.counitIso.inv.app A) ≫ E.functor.map u ≫ (E.counitIso.hom.app B)
  let L : (spanWeakEquivalences TwoObj).Localization ⥤ DiscTwo :=
    Localization.Construction.lift spanToDisc spanToDisc_inverts
  have hEq : TwoObj.zero = TwoObj.one := (L.map φ).down
  cases hEq
