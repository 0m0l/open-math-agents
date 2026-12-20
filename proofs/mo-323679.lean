import OMAStatements.S_mo_323679
import Mathlib.Init

/-!
# Proof of MathOverflow 323679: What category of toposes is monadic over the 2-category of groupoids?

All four parts of `OMA.S_mo_323679.main` are proved constructively (zero `Classical.choice`):
1. Universal (2,1)-category obstruction for 2-monads over `Gpd2Cat` (strict, pseudo-morphism,
   and 2-equivalence invariance).
2. Non-2-monadicity of `ToposGeom2Cat` via the Sierpinski presheaf topos `PSh(2)` and its
   non-invertible specialization 2-cell between geometric points.
3. Positive 2-monadic example: strict 2-equivalence `EM2Cat pointedGpdMonad ≃ PointedGpd2Cat`,
   non-triviality on `EmptyGpd`, and canonical geometric points `evalPoint` for all pointed
   groupoids.
4. 1-categorical Beck conservativity of `emForget M` vs failure of conservativity for
   `coreFunctor : SmallCat1 → Gpd1` on `1 ⊔ 1 ↪ 2`.
-/

namespace OMA.P_mo_323679

open OMA.S_mo_323679

universe u

/-! ## Part 1: Universal (2,1)-Category Obstruction for 2-Monads over `Gpd2Cat` -/

private theorem natTrans_ext {C D : SmallCat} {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      have hab : a = b := funext h
      subst hab; rfl

private theorem gpd2Cat_isTwoOne : IsTwoOneCat Gpd2Cat := by
  intro A B f g α
  let β : NatTrans g.down f.down :=
    { app := fun X => B.inv (α.down.app X)
      naturality := fun {X Y} u => by
        have hnat := α.down.naturality u
        calc
          B.toCat.comp (f.down.map u) (B.inv (α.down.app X))
              = B.toCat.comp (B.toCat.id (f.down.obj Y))
                  (B.toCat.comp (f.down.map u) (B.inv (α.down.app X))) :=
                (B.toCat.id_comp _).symm
          _ = B.toCat.comp (B.toCat.comp (B.inv (α.down.app Y)) (α.down.app Y))
                  (B.toCat.comp (f.down.map u) (B.inv (α.down.app X))) := by
                rw [B.inv_comp]
          _ = B.toCat.comp (B.inv (α.down.app Y))
                  (B.toCat.comp (B.toCat.comp (α.down.app Y) (f.down.map u))
                    (B.inv (α.down.app X))) := by
                rw [B.toCat.assoc, B.toCat.assoc]
          _ = B.toCat.comp (B.inv (α.down.app Y))
                  (B.toCat.comp (B.toCat.comp (g.down.map u) (α.down.app X))
                    (B.inv (α.down.app X))) := by
                rw [← hnat]
          _ = B.toCat.comp (B.inv (α.down.app Y))
                  (B.toCat.comp (g.down.map u)
                    (B.toCat.comp (α.down.app X) (B.inv (α.down.app X)))) := by
                rw [B.toCat.assoc]
          _ = B.toCat.comp (B.inv (α.down.app Y))
                  (B.toCat.comp (g.down.map u) (B.toCat.id (g.down.obj X))) := by
                rw [B.comp_inv]
          _ = B.toCat.comp (B.inv (α.down.app Y)) (g.down.map u) := by
                rw [B.toCat.comp_id] }
  refine ⟨ULift.up β, ?_, ?_⟩
  · apply congrArg ULift.up
    exact natTrans_ext (fun X => B.inv_comp (α.down.app X))
  · apply congrArg ULift.up
    exact natTrans_ext (fun X => B.comp_inv (α.down.app X))

private theorem cast_vcomp_two {K : TwoCat.{u}} {X Y : K.Obj}
    {p₁ p₂ q₁ q₂ r₁ r₂ : K.Hom X Y}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂)
    (β : K.TwoCell q₂ r₂) (α : K.TwoCell p₂ q₂) :
    K.vcomp (cast (by rw [hq, hr]) β : K.TwoCell q₁ r₁)
            (cast (by rw [hp, hq]) α : K.TwoCell p₁ q₁) =
      cast (by rw [hp, hr]) (K.vcomp β α) := by
  subst hp; subst hq; subst hr; rfl

private theorem cast_id2_two {K : TwoCat.{u}} {X Y : K.Obj} {p q : K.Hom X Y}
    (h : p = q) : (cast (by rw [h]) (K.id2 q) : K.TwoCell p p) = K.id2 p := by
  subst h; rfl

private theorem em2Cat_isTwoOne {K : TwoCat.{u}} (hK : IsTwoOneCat K) (T : TwoMonad K) :
    IsTwoOneCat (EM2Cat T) := by
  intro A B f g α
  obtain ⟨β₀, hleft, hright⟩ := hK α.cell
  have hcomm : K.whiskerR β₀ A.act =
      cast (by rw [g.comm, f.comm]) (K.whiskerL B.act (T.T.map2 β₀)) := by
    let γ : K.TwoCell (K.comp1 g.hom A.act) (K.comp1 f.hom A.act) :=
      cast (by rw [g.comm, f.comm]) (K.whiskerL B.act (T.T.map2 β₀))
    have hαγ : K.vcomp (K.whiskerR α.cell A.act) γ = K.id2 (K.comp1 g.hom A.act) := by
      dsimp [γ]
      rw [α.comm2]
      rw [cast_vcomp_two g.comm f.comm g.comm
        (K.whiskerL B.act (T.T.map2 α.cell)) (K.whiskerL B.act (T.T.map2 β₀))]
      rw [← K.whiskerL_vcomp, ← T.T.map2_vcomp, hright, T.T.map2_id, K.whiskerL_id2]
      exact cast_id2_two g.comm
    have hβα : K.vcomp (K.whiskerR β₀ A.act) (K.whiskerR α.cell A.act) =
        K.id2 (K.comp1 f.hom A.act) := by
      rw [← K.whiskerR_vcomp, hleft, K.whiskerR_id2]
    calc
      K.whiskerR β₀ A.act
          = K.vcomp (K.whiskerR β₀ A.act) (K.id2 (K.comp1 g.hom A.act)) :=
            (K.vcomp_id2 _).symm
      _ = K.vcomp (K.whiskerR β₀ A.act) (K.vcomp (K.whiskerR α.cell A.act) γ) := by
            rw [← hαγ]
      _ = K.vcomp (K.vcomp (K.whiskerR β₀ A.act) (K.whiskerR α.cell A.act)) γ :=
            (K.vcomp_assoc _ _ _).symm
      _ = K.vcomp (K.id2 (K.comp1 f.hom A.act)) γ := by
            rw [hβα]
      _ = γ := K.id2_vcomp γ
  refine ⟨⟨β₀, hcomm⟩, ?_, ?_⟩
  · cases f; cases g; dsimp [EM2Cat] at hleft ⊢; simp only [hleft]
  · cases f; cases g; dsimp [EM2Cat] at hright ⊢; simp only [hright]

private theorem emPsCell_inv (T : TwoMonad Gpd2Cat) (A B : EM2Alg T)
    (f g : EMPsHom A B) (α : EMPsCell f g) :
    ∃ β : EMPsCell g f,
      Gpd2Cat.vcomp β.cell α.cell = Gpd2Cat.id2 f.hom ∧
      Gpd2Cat.vcomp α.cell β.cell = Gpd2Cat.id2 g.hom := by
  obtain ⟨β₀, hleft, hright⟩ := gpd2Cat_isTwoOne α.cell
  have hcomm :
      Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act) g.coh =
        Gpd2Cat.vcomp f.coh (Gpd2Cat.whiskerL B.act (T.T.map2 β₀)) := by
    have h1 : Gpd2Cat.vcomp (Gpd2Cat.whiskerL B.act (T.T.map2 α.cell))
        (Gpd2Cat.whiskerL B.act (T.T.map2 β₀)) =
        Gpd2Cat.id2 (Gpd2Cat.comp1 B.act (T.T.map1 g.hom)) := by
      rw [← Gpd2Cat.whiskerL_vcomp, ← T.T.map2_vcomp, hright, T.T.map2_id, Gpd2Cat.whiskerL_id2]
    have h2 : Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act) (Gpd2Cat.whiskerR α.cell A.act) =
        Gpd2Cat.id2 (Gpd2Cat.comp1 f.hom A.act) := by
      rw [← Gpd2Cat.whiskerR_vcomp, hleft, Gpd2Cat.whiskerR_id2]
    calc
      Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act) g.coh
          = Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act)
              (Gpd2Cat.vcomp g.coh (Gpd2Cat.id2 (Gpd2Cat.comp1 B.act (T.T.map1 g.hom)))) := by
            rw [Gpd2Cat.vcomp_id2]
      _ = Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act)
              (Gpd2Cat.vcomp g.coh
                (Gpd2Cat.vcomp (Gpd2Cat.whiskerL B.act (T.T.map2 α.cell))
                  (Gpd2Cat.whiskerL B.act (T.T.map2 β₀)))) := by
            rw [← h1]
      _ = Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act)
              (Gpd2Cat.vcomp
                (Gpd2Cat.vcomp g.coh (Gpd2Cat.whiskerL B.act (T.T.map2 α.cell)))
                (Gpd2Cat.whiskerL B.act (T.T.map2 β₀))) := by
            rw [Gpd2Cat.vcomp_assoc]
      _ = Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act)
              (Gpd2Cat.vcomp
                (Gpd2Cat.vcomp (Gpd2Cat.whiskerR α.cell A.act) f.coh)
                (Gpd2Cat.whiskerL B.act (T.T.map2 β₀))) := by
            rw [← α.comm2]
      _ = Gpd2Cat.vcomp
              (Gpd2Cat.vcomp (Gpd2Cat.whiskerR β₀ A.act) (Gpd2Cat.whiskerR α.cell A.act))
              (Gpd2Cat.vcomp f.coh (Gpd2Cat.whiskerL B.act (T.T.map2 β₀))) := by
            rw [Gpd2Cat.vcomp_assoc, ← Gpd2Cat.vcomp_assoc]
      _ = Gpd2Cat.vcomp (Gpd2Cat.id2 (Gpd2Cat.comp1 f.hom A.act))
              (Gpd2Cat.vcomp f.coh (Gpd2Cat.whiskerL B.act (T.T.map2 β₀))) := by
            rw [h2]
      _ = Gpd2Cat.vcomp f.coh (Gpd2Cat.whiskerL B.act (T.T.map2 β₀)) :=
            Gpd2Cat.id2_vcomp _
  exact ⟨⟨β₀, hcomm⟩, hleft, hright⟩

private theorem twoEquiv_reflects_isTwoOne {K L : TwoCat.{u}}
    (e : TwoEquiv K L) (hL : IsTwoOneCat L) : IsTwoOneCat K := by
  intro X Y f g α
  obtain ⟨γ, hγL, hγR⟩ := hL (e.toFun.map2 α)
  obtain ⟨β, hβ⟩ := (e.toFF (X := X) (Y := Y) (f := g) (g := f)).2 γ
  refine ⟨β, ?_, ?_⟩
  · apply (e.toFF (X := X) (Y := Y) (f := f) (g := f)).1
    rw [e.toFun.map2_vcomp, hβ, hγL, e.toFun.map2_id]
  · apply (e.toFF (X := X) (Y := Y) (f := g) (g := g)).1
    rw [e.toFun.map2_vcomp, hβ, hγR, e.toFun.map2_id]

/-! ## Part 2 & Part 3 Shared Construction: Evaluation Geometric Point `evalPoint` -/

private theorem pshHom_ext {C : SmallCat} {F G : Presheaf C} {α β : PShHom F G}
    (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      have hab : a = b := funext fun X => funext (h X)
      subst hab; rfl

/-- Constant presheaf on `UnitCat` with value `S : Type 0`. -/
private def unitPSh (S : Type 0) : Presheaf UnitCat where
  obj := fun _ => S
  map := fun _ x => x
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Canonical geometric point `evalPoint C c : PSh(UnitCat) → PSh(C)` induced by an object `c : C.Obj`.
    Its inverse image evaluates a presheaf at `c`, and its direct image is right Kan extension
    `S ↦ (X ↦ C.Hom X c → S)`. -/
private def evalPoint (C : SmallCat) (c : C.Obj) : GeomMorphP UnitCat C where
  invImg :=
    { obj := fun F => unitPSh (F.obj c)
      map := fun u => ⟨fun _ x => u.app c x, fun _ _ => rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  dirImg :=
    { obj := fun Y =>
        { obj := fun X => C.Hom c X → Y.obj PUnit.unit
          map := fun f k h => k (C.comp f h)
          map_id := fun _ k => funext fun h => congrArg k (C.id_comp h)
          map_comp := fun g f k => funext fun h => congrArg k (C.assoc g f h) }
      map := fun v =>
        { app := fun _ k h => v.app PUnit.unit (k h)
          nat := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  homEquivTo := fun {F _} φ =>
    { app := fun _ x h => φ.app PUnit.unit (F.map h x)
      nat := fun f y => funext fun h => congrArg (φ.app PUnit.unit) (F.map_comp f h y).symm }
  homEquivInv := fun {_ Y} ψ =>
    { app := fun _ x => ψ.app c x (C.id c)
      nat := fun {u₁ u₂} f x => by
        cases u₁; cases u₂; cases f
        exact (Y.map_id PUnit.unit (ψ.app c x (C.id c))).symm }
  homEquiv_left := fun {F _} φ => pshHom_ext fun u x => by
    cases u
    exact congrArg (φ.app PUnit.unit) (F.map_id c x)
  homEquiv_right := fun ψ => pshHom_ext fun X x => funext fun h => by
    have hnat := congrFun (ψ.nat h x) (C.id c)
    exact hnat.trans (congrArg (ψ.app X x) (C.comp_id h))
  homEquiv_nat := fun u f v => pshHom_ext fun X x => funext fun h => by
    dsimp [pshComp]
    exact congrArg (fun z => v.app PUnit.unit (f.app PUnit.unit z)) (u.nat h x)
  presTerm := ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩
  presProd := fun _ _ => ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩
  presEq := fun _ _ => ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩

/-! ## Part 2: Non-2-Monadicity of `ToposGeom2Cat` via Sierpinski Topos `PSh(2)` -/

/-- Morphisms in the walking arrow category `2` (`false → true`). -/
private def ArrowHom : Bool → Bool → Type 0
  | false, false => PUnit
  | true, true => PUnit
  | false, true => PUnit
  | true, false => Empty

/-- The walking arrow category `2` (`false → true`). -/
private def ArrowCat : SmallCat where
  Obj := Bool
  Hom := ArrowHom
  id := fun b => match b with | false => PUnit.unit | true => PUnit.unit
  comp := fun {X Y Z} g f =>
    match X, Y, Z, g, f with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, _ => PUnit.unit
    | false, true, true, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
    | true, false, _, _, f => Empty.elim f
    | _, true, false, g, _ => Empty.elim g
  id_comp := fun {X Y} f => by
    cases X <;> cases Y
    · cases f; rfl
    · cases f; rfl
    · exact Empty.elim f
    · cases f; rfl
  comp_id := fun {X Y} f => by
    cases X <;> cases Y
    · cases f; rfl
    · cases f; rfl
    · exact Empty.elim f
    · cases f; rfl
  assoc := fun {W X Y Z} h g f => by
    cases W <;> cases X <;> cases Y <;> cases Z
    · rfl
    · rfl
    · exact Empty.elim h
    · rfl
    · exact Empty.elim g
    · exact Empty.elim g
    · exact Empty.elim h
    · rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · exact Empty.elim g
    · exact Empty.elim h
    · rfl

/-- The specialization 2-cell `p₁* ⇒ p₀*` between the two geometric points of `PSh(2)`. -/
private def sierpinskiSpec :
    ToposGeom2Cat.TwoCell (evalPoint ArrowCat true) (evalPoint ArrowCat false) where
  app := fun X =>
    { app := fun _ x => X.map (X := false) (Y := true) PUnit.unit x
      nat := fun _ _ => rfl }
  nat := fun u => pshHom_ext fun _ x => u.nat (X := false) (Y := true) PUnit.unit x

/-- The representable/open presheaf `O` on `2` with `O(false) = PUnit` and `O(true) = Empty`. -/
private def sierpinskiOpenPSh : Presheaf ArrowCat where
  obj := fun b => match b with | false => PUnit | true => Empty
  map := fun {X Y} f y =>
    match X, Y, f, y with
    | false, false, _, _ => PUnit.unit
    | false, true, _, y => Empty.elim y
    | true, true, _, y => Empty.elim y
    | true, false, f, _ => Empty.elim f
  map_id := fun X x => by
    cases X
    · cases x; rfl
    · exact Empty.elim x
  map_comp := fun {X Y Z} g f z => by
    cases Z
    · cases X <;> cases Y
      · rfl
      · exact Empty.elim g
      · exact Empty.elim f
      · exact Empty.elim g
    · exact Empty.elim z

private theorem toposGeom2Cat_not_isTwoOne : ¬ IsTwoOneCat ToposGeom2Cat := by
  intro hTwoOne
  obtain ⟨inv, _, _⟩ := hTwoOne sierpinskiSpec
  exact Empty.elim ((inv.app sierpinskiOpenPSh).app PUnit.unit PUnit.unit)

private theorem toposGeom2Cat_not_twoEquiv_em (T : TwoMonad Gpd2Cat) :
    ¬ Nonempty (TwoEquiv ToposGeom2Cat (EM2Cat T)) := by
  intro ⟨e⟩
  exact toposGeom2Cat_not_isTwoOne
    (twoEquiv_reflects_isTwoOne e (em2Cat_isTwoOne gpd2Cat_isTwoOne T))

/-! ## Part 3: Positive 2-Monadic Example `EM2Cat pointedGpdMonad ≃ PointedGpd2Cat` -/

private theorem functor_ext {C D : SmallCat} {F₁ F₂ : Functor C D}
    (ho : F₁.obj = F₂.obj)
    (hm : ∀ (X Y : C.Obj) (f : C.Hom X Y), HEq (F₁.map f) (F₂.map f)) : F₁ = F₂ := by
  cases F₁; cases F₂; dsimp at ho hm; subst ho
  have hmfun : _ = _ := funext fun X => funext fun Y => funext fun f => eq_of_heq (hm X Y f)
  subst hmfun; rfl

private theorem pointedGpdCell_ext {P Q : PointedGpd} {f g : PointedGpdHom P Q}
    {α β : PointedGpdCell f g} (h : ∀ X, α.natTrans.app X = β.natTrans.app X) : α = β := by
  cases α with
  | mk n1 _ =>
    cases β with
    | mk n2 _ =>
      have hn : n1 = n2 := natTrans_ext h
      subst hn; rfl

/-- Forward 2-functor `EM2Cat pointedGpdMonad → PointedGpd2Cat`, extracting `pt := act(none)`. -/
private def emToPointed : TwoFunctor (EM2Cat pointedGpdMonad) PointedGpd2Cat where
  obj := fun A => ⟨A.carrier, A.act.down.obj none⟩
  map1 := fun {A B} f =>
    ULift.up
      { functor := f.hom.down
        map_pt := congrFun (congrArg (fun F => F.down.obj) f.comm) none }
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun {A B} {f g} α =>
    ULift.up
      { natTrans := α.cell.down
        app_pt := by
          have h1 : HEq (α.cell.down.app (A.act.down.obj none))
              ((Gpd2Cat.whiskerR α.cell A.act).down.app none) := HEq.rfl
          have h2 : HEq ((Gpd2Cat.whiskerR α.cell A.act).down.app none)
              ((Gpd2Cat.whiskerL B.act (pointedGpdMonad.T.map2 α.cell)).down.app none) := by
            have hcast : ∀ {F₁ F₂ G₁ G₂ : Gpd2Cat.Hom (optionGpd A.carrier) B.carrier}
                (hF : F₁ = F₂) (hG : G₁ = G₂) (δ : Gpd2Cat.TwoCell F₂ G₂),
                HEq ((cast (by rw [hF, hG]) δ : Gpd2Cat.TwoCell F₁ G₁).down.app none)
                    (δ.down.app none) := by
              intro F₁ F₂ G₁ G₂ hF hG δ; subst hF; subst hG; exact HEq.rfl
            rw [α.comm2]
            exact hcast f.comm g.comm _
          have h3 : (Gpd2Cat.whiskerL B.act (pointedGpdMonad.T.map2 α.cell)).down.app none =
              B.carrier.toCat.id (B.act.down.obj none) := by
            exact B.act.down.map_id none
          have h4 : HEq (α.cell.down.app (A.act.down.obj none))
              (B.carrier.toCat.id (B.act.down.obj none)) :=
            h1.trans (h2.trans (heq_of_eq h3))
          exact eq_of_heq (h4.trans (cast_heq _ _).symm) }
  map2_id := fun {_ _} _ => rfl
  map2_vcomp := fun {_ _} {_ _ _} _ _ => rfl
  map2_whiskerL := fun {_ _ _} _ {_ _} _ => rfl
  map2_whiskerR := fun {_ _ _} {_ _} _ _ => rfl

/-- Action functor `optionGpd P.gpd → P.gpd` sending `none ↦ P.pt` and `some X ↦ X`. -/
private def pointedAct (P : PointedGpd) : Functor (optionGpd P.gpd).toCat P.gpd.toCat where
  obj := fun X => match X with | none => P.pt | some x => x
  map := fun {X Y} f =>
    match X, Y, f with
    | none, none, _ => P.gpd.toCat.id P.pt
    | some _, some _, f => f
    | none, some _, f => Empty.elim f
    | some _, none, f => Empty.elim f
  map_id := fun X => by cases X <;> rfl
  map_comp := fun {X Y Z} g f => by
    cases X <;> cases Y <;> cases Z
    · exact (P.gpd.toCat.id_comp _).symm
    · exact Empty.elim g
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · rfl

/-- Inverse 2-functor `PointedGpd2Cat → EM2Cat pointedGpdMonad`. -/
private def pointedToEM : TwoFunctor PointedGpd2Cat (EM2Cat pointedGpdMonad) where
  obj := fun P =>
    { carrier := P.gpd
      act := ULift.up (pointedAct P)
      unit := rfl
      assoc := by
        apply congrArg ULift.up
        refine functor_ext (funext fun X => by cases X with | none => rfl | some x => cases x <;> rfl) ?_
        intro X Y f
        cases X <;> cases Y
        · cases f; exact HEq.rfl
        · exact Empty.elim f
        · exact Empty.elim f
        · rename_i x y; cases x <;> cases y
          · cases f; exact HEq.rfl
          · exact Empty.elim f
          · exact Empty.elim f
          · exact HEq.rfl }
  map1 := fun {P Q} f =>
    { hom := ULift.up f.down.functor
      comm := by
        apply congrArg ULift.up
        refine functor_ext (funext fun X => by cases X with | none => exact f.down.map_pt | some _ => rfl) ?_
        intro X Y u
        cases X <;> cases Y
        · cases u
          have h1 : f.down.functor.map (P.gpd.toCat.id P.pt) =
              Q.gpd.toCat.id (f.down.functor.obj P.pt) := f.down.functor.map_id P.pt
          have h2 : ∀ (x y : Q.gpd.toCat.Obj) (h : x = y),
              HEq (Q.gpd.toCat.id x) (Q.gpd.toCat.id y) := by
            intro x y h; subst h; exact HEq.rfl
          exact (heq_of_eq h1).trans (h2 _ _ f.down.map_pt)
        · exact Empty.elim u
        · exact Empty.elim u
        · exact HEq.rfl }
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun {P Q} {f g} α =>
    { cell := ULift.up α.down.natTrans
      comm2 := by
        have hcast : ∀ {F₁ F₂ G₁ G₂ : Gpd2Cat.Hom (optionGpd P.gpd) Q.gpd}
            (hF : F₁ = F₂) (hG : G₁ = G₂)
            (δ₁ : Gpd2Cat.TwoCell F₁ G₁) (δ₂ : Gpd2Cat.TwoCell F₂ G₂),
            (∀ X : Option P.gpd.toCat.Obj, HEq (δ₁.down.app X) (δ₂.down.app X)) →
            δ₁ = cast (by rw [hF, hG]) δ₂ := by
          intro F₁ F₂ G₁ G₂ hF hG δ₁ δ₂ hδ
          subst hF; subst hG
          cases δ₁ with
          | up d1 =>
            cases δ₂ with
            | up d2 =>
              exact congrArg ULift.up (natTrans_ext fun X => eq_of_heq (hδ X))
        have hcomm : ∀ (h : PointedGpdHom P Q),
            Gpd2Cat.comp1 (ULift.up h.functor) (ULift.up (pointedAct P)) =
              Gpd2Cat.comp1 (ULift.up (pointedAct Q))
                (pointedGpdMonad.T.map1 (ULift.up h.functor)) := by
          intro h; apply congrArg ULift.up
          refine functor_ext (funext fun X => by cases X with | none => exact h.map_pt | some _ => rfl) ?_
          intro X Y u
          cases X <;> cases Y
          · cases u
            have h1 : h.functor.map (P.gpd.toCat.id P.pt) =
                Q.gpd.toCat.id (h.functor.obj P.pt) := h.functor.map_id P.pt
            have h2 : ∀ (x y : Q.gpd.toCat.Obj) (he : x = y),
                HEq (Q.gpd.toCat.id x) (Q.gpd.toCat.id y) := by
              intro x y he; subst he; exact HEq.rfl
            exact (heq_of_eq h1).trans (h2 _ _ h.map_pt)
          · exact Empty.elim u
          · exact Empty.elim u
          · exact HEq.rfl
        refine hcast (hcomm f.down) (hcomm g.down) _ _ fun X => ?_
        cases X with
        | none =>
          change HEq (α.down.natTrans.app P.pt) (Q.gpd.toCat.id Q.pt)
          rw [α.down.app_pt]
          exact cast_heq _ _
        | some _ => exact HEq.rfl }
  map2_id := fun {_ _} _ => rfl
  map2_vcomp := fun {_ _} {_ _ _} _ _ => rfl
  map2_whiskerL := fun {_ _ _} _ {_ _} _ => rfl
  map2_whiskerR := fun {_ _ _} {_ _} _ _ => rfl

private theorem pointedToEM_emToPointed_obj (A : EM2Alg pointedGpdMonad) :
    pointedToEM.obj (emToPointed.obj A) = A := by
  cases A with
  | mk G act hunit hassoc =>
    dsimp [pointedToEM, emToPointed]
    have hact : ULift.up (pointedAct ⟨G, act.down.obj none⟩) = act := by
      cases act with
      | up a =>
        apply congrArg ULift.up
        have hsomeObj : ∀ x : G.toCat.Obj, a.obj (some x) = x := fun x =>
          congrFun (congrArg (fun F => F.down.obj) hunit) x
        have hobj : (pointedAct ⟨G, a.obj none⟩).obj = a.obj :=
          funext fun X => by
            cases X with
            | none => rfl
            | some x => exact (hsomeObj x).symm
        refine functor_ext hobj fun X Y u => ?_
        cases X <;> cases Y
        · cases u
          exact heq_of_eq (a.map_id none).symm
        · exact Empty.elim u
        · exact Empty.elim u
        · rename_i x y
          have hmap : ∀ {F₁ F₂ : Functor G.toCat G.toCat} (hF : F₁ = F₂)
              (x y : G.toCat.Obj) (u : G.toCat.Hom x y), HEq (F₁.map u) (F₂.map u) := by
            intro F₁ F₂ hF x y u; subst hF; exact HEq.rfl
          have hF : (Gpd2Cat.comp1 (ULift.up a) (pointedGpdMonad.eta G)).down =
              (Gpd2Cat.id1 G).down := congrArg ULift.down hunit
          exact (hmap hF x y u).symm
    have hmk : ∀ {a₁ a₂ : Gpd2Cat.Hom (pointedGpdMonad.T.obj G) G} (h : a₁ = a₂)
        {u₁ u₂ c₁ c₂}, EM2Alg.mk G a₁ u₁ c₁ = EM2Alg.mk G a₂ u₂ c₂ := by
      intro a₁ a₂ h _ _ _ _; subst h; rfl
    exact hmk hact

private theorem objEquiv_of_eq {K : TwoCat.{u}} {X Y : K.Obj} (h : X = Y) : ObjEquiv X Y := by
  subst h
  have haux : ∀ {p q : K.Hom X X} (hp : p = q),
      ∃ α : K.TwoCell p q, IsTwoIso α := by
    intro p q hp; subst hp
    exact ⟨K.id2 p, K.id2 p, K.id2_vcomp _, K.id2_vcomp _⟩
  exact ⟨K.id1 X, K.id1 X, haux (K.id1_comp1 (K.id1 X)), haux (K.id1_comp1 (K.id1 X))⟩

private theorem pointed_lift_cell {P Q : PointedGpd2Cat.Obj}
    {A B : (EM2Cat pointedGpdMonad).Obj}
    (hA : pointedToEM.obj P = A) (hB : pointedToEM.obj Q = B)
    (f g : (EM2Cat pointedGpdMonad).Hom A B)
    (β : PointedGpd2Cat.TwoCell (emToPointed.map1 f) (emToPointed.map1 g)) :
    ∃ α : (EM2Cat pointedGpdMonad).TwoCell f g, emToPointed.map2 α = β := by
  subst hA; subst hB
  exact ⟨pointedToEM.map2 β, rfl⟩

private theorem pointed_lift_hom {P Q : PointedGpd2Cat.Obj}
    {A B : (EM2Cat pointedGpdMonad).Obj}
    (hA : pointedToEM.obj P = A) (hB : pointedToEM.obj Q = B)
    (h : PointedGpd2Cat.Hom (emToPointed.obj A) (emToPointed.obj B)) :
    ∃ f : (EM2Cat pointedGpdMonad).Hom A B, emToPointed.map1 f = h := by
  subst hA; subst hB
  exact ⟨pointedToEM.map1 h, rfl⟩

private def pointedGpd_twoEquiv : TwoEquiv (EM2Cat pointedGpdMonad) PointedGpd2Cat where
  toFun := emToPointed
  invFun := pointedToEM
  toFF := by
    intro A B f g
    constructor
    · intro α₁ α₂ h
      have hc : α₁.cell = α₂.cell :=
        congrArg ULift.up (congrArg PointedGpdCell.natTrans (congrArg ULift.down h))
      cases α₁; cases α₂; cases hc; rfl
    · intro β
      exact pointed_lift_cell (pointedToEM_emToPointed_obj A) (pointedToEM_emToPointed_obj B) f g β
  invFF := by
    intro P Q f g
    constructor
    · intro α₁ α₂ h
      apply congrArg ULift.up
      apply pointedGpdCell_ext
      intro X
      exact congrArg (fun δ => δ.cell.down.app X) h
    · intro β
      exact ⟨emToPointed.map2 β, rfl⟩
  toEssSurj1 := by
    intro A B h
    obtain ⟨f, hf⟩ := pointed_lift_hom (pointedToEM_emToPointed_obj A) (pointedToEM_emToPointed_obj B) h
    refine ⟨f, cast (by rw [hf]) (PointedGpd2Cat.id2 h), ?_⟩
    subst hf
    exact ⟨PointedGpd2Cat.id2 _, PointedGpd2Cat.id2_vcomp _, PointedGpd2Cat.id2_vcomp _⟩
  invEssSurj1 := by
    intro P Q h
    refine ⟨emToPointed.map1 h, (EM2Cat pointedGpdMonad).id2 h, ?_⟩
    exact ⟨(EM2Cat pointedGpdMonad).id2 h,
      (EM2Cat pointedGpdMonad).id2_vcomp _,
      (EM2Cat pointedGpdMonad).id2_vcomp _⟩
  unitObj := fun A => objEquiv_of_eq (pointedToEM_emToPointed_obj A)
  counitObj := fun P => objEquiv_of_eq rfl

/-- The empty groupoid, witnessing that `pointedGpdMonad.eta` is not an isomorphism. -/
private def EmptyGpd : Groupoid where
  toCat :=
    { Obj := Empty
      Hom := fun x _ => Empty.elim x
      id := fun x => Empty.elim x
      comp := fun {x _ _} _ _ => Empty.elim x
      id_comp := fun {x _} _ => Empty.elim x
      comp_id := fun {x _} _ => Empty.elim x
      assoc := fun {w _ _ _} _ _ _ => Empty.elim w }
  inv := fun {x _} _ => Empty.elim x
  inv_comp := fun {x _} _ => Empty.elim x
  comp_inv := fun {x _} _ => Empty.elim x

private theorem pointedGpdMonad_nontrivial :
    ∃ G : Groupoid, ¬ IsIso (C := Gpd1) (pointedGpdMonad.eta G) := by
  refine ⟨EmptyGpd, ?_⟩
  intro ⟨g, _, _⟩
  exact Empty.elim (g.down.obj none)

/-! ## Part 4: 1-Categorical Beck Conservativity Obstruction for `coreFunctor` -/

private theorem emForget_isConservative_aux {C : Cat.{1}} {M : Monad1 C}
    {A B : EMAlg M} (f : EMHom A B) (g : C.Hom B.carrier A.carrier)
    (hgf : C.comp g f.hom = C.id A.carrier) (hfg : C.comp f.hom g = C.id B.carrier) :
    IsIso (C := EMCat M) f := by
  have hcomm : C.comp g B.act = C.comp A.act (M.T.map g) := by
    calc
      C.comp g B.act
          = C.comp g (C.comp B.act (C.id (M.T.obj B.carrier))) := by rw [C.comp_id]
      _ = C.comp g (C.comp B.act (M.T.map (C.id B.carrier))) := by rw [M.T.map_id]
      _ = C.comp g (C.comp B.act (M.T.map (C.comp f.hom g))) := by rw [← hfg]
      _ = C.comp g (C.comp B.act (C.comp (M.T.map f.hom) (M.T.map g))) := by rw [M.T.map_comp]
      _ = C.comp g (C.comp (C.comp B.act (M.T.map f.hom)) (M.T.map g)) :=
            congrArg (C.comp g) (C.assoc B.act (M.T.map f.hom) (M.T.map g)).symm
      _ = C.comp g (C.comp (C.comp f.hom A.act) (M.T.map g)) := by rw [← f.comm]
      _ = C.comp (C.comp (C.comp g f.hom) A.act) (M.T.map g) := by rw [← C.assoc, ← C.assoc]
      _ = C.comp (C.comp (C.id A.carrier) A.act) (M.T.map g) := by rw [hgf]
      _ = C.comp A.act (M.T.map g) := by rw [C.id_comp]
  refine ⟨⟨g, hcomm⟩, ?_, ?_⟩
  · have hmk : ∀ {h₁ h₂ : C.Hom A.carrier A.carrier} {c₁ c₂},
        h₁ = h₂ → EMHom.mk h₁ c₁ = EMHom.mk h₂ c₂ := by
      intro h₁ h₂ _ _ hh; subst hh; rfl
    exact hmk hgf
  · have hmk : ∀ {h₁ h₂ : C.Hom B.carrier B.carrier} {c₁ c₂},
        h₁ = h₂ → EMHom.mk h₁ c₁ = EMHom.mk h₂ c₂ := by
      intro h₁ h₂ _ _ hh; subst hh; rfl
    exact hmk hfg

private theorem emForget_isConservative (C : Cat.{1}) (M : Monad1 C) :
    IsConservative (emForget M) :=
  fun f ⟨g, hgf, hfg⟩ => emForget_isConservative_aux f g hgf hfg

/-- Morphisms in the discrete 2-object category `1 ⊔ 1` (`Bool`). -/
private def DiscreteBoolHom : Bool → Bool → Type 0
  | false, false => PUnit
  | true, true => PUnit
  | false, true => Empty
  | true, false => Empty

/-- The discrete 2-object category `1 ⊔ 1`. -/
private def DiscreteBoolCat : SmallCat where
  Obj := Bool
  Hom := DiscreteBoolHom
  id := fun b => match b with | false => PUnit.unit | true => PUnit.unit
  comp := fun {X Y Z} g f =>
    match X, Y, Z, g, f with
    | false, false, false, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
    | false, true, _, _, f => Empty.elim f
    | true, false, _, _, f => Empty.elim f
    | false, false, true, g, _ => Empty.elim g
    | true, true, false, g, _ => Empty.elim g
  id_comp := fun {X Y} f => by
    cases X <;> cases Y
    · cases f; rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · cases f; rfl
  comp_id := fun {X Y} f => by
    cases X <;> cases Y
    · cases f; rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · cases f; rfl
  assoc := fun {W X Y Z} h g f => by
    cases W <;> cases X <;> cases Y <;> cases Z
    · rfl
    · exact Empty.elim h
    · exact Empty.elim g
    · exact Empty.elim g
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · exact Empty.elim g
    · exact Empty.elim h
    · rfl

/-- The inclusion functor `1 ⊔ 1 ↪ 2`. -/
private def boolInclArrow : Functor DiscreteBoolCat ArrowCat where
  obj := fun b => b
  map := fun {X Y} f =>
    match X, Y, f with
    | false, false, _ => PUnit.unit
    | true, true, _ => PUnit.unit
    | false, true, f => Empty.elim f
    | true, false, f => Empty.elim f
  map_id := fun b => by cases b <;> rfl
  map_comp := fun {X Y Z} g f => by
    cases X <;> cases Y <;> cases Z
    · rfl
    · exact Empty.elim g
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · rfl

/-- The inverse on groupoid cores `coreGpd(2) → coreGpd(1 ⊔ 1)`. -/
private def coreArrowToBool :
    Functor (coreGpd ArrowCat).toCat (coreGpd DiscreteBoolCat).toCat where
  obj := fun b => b
  map := fun {X Y} e =>
    match X, Y, e with
    | false, false, _ => (coreGpd DiscreteBoolCat).toCat.id false
    | true, true, _ => (coreGpd DiscreteBoolCat).toCat.id true
    | false, true, e => Empty.elim e.invHom
    | true, false, e => Empty.elim e.toHom
  map_id := fun b => by cases b <;> rfl
  map_comp := fun {X Y Z} g f => by
    cases X <;> cases Y <;> cases Z
    · rfl
    · exact Empty.elim g.invHom
    · exact Empty.elim f.invHom
    · exact Empty.elim f.invHom
    · exact Empty.elim f.toHom
    · exact Empty.elim f.toHom
    · exact Empty.elim g.toHom
    · rfl

private theorem coreFunctor_not_conservative : ¬ IsConservative coreFunctor := by
  intro hCons
  have hCoreIso : IsIso (C := Gpd1) (coreFunctor.map (ULift.up boolInclArrow)) := by
    refine ⟨ULift.up coreArrowToBool, ?_, ?_⟩
    · apply congrArg ULift.up
      refine functor_ext rfl fun X Y e => ?_
      cases X <;> cases Y
      · cases e with | mk t i hl hr => cases t; cases i; exact HEq.rfl
      · exact Empty.elim e.toHom
      · exact Empty.elim e.toHom
      · cases e with | mk t i hl hr => cases t; cases i; exact HEq.rfl
    · apply congrArg ULift.up
      refine functor_ext rfl fun X Y e => ?_
      cases X <;> cases Y
      · cases e with | mk t i hl hr => cases t; cases i; exact HEq.rfl
      · exact Empty.elim e.invHom
      · exact Empty.elim e.toHom
      · cases e with | mk t i hl hr => cases t; cases i; exact HEq.rfl
  obtain ⟨inv, hleft, _⟩ := hCons (ULift.up boolInclArrow) hCoreIso
  have hfalse : inv.down.obj false = false :=
    congrFun (congrArg (fun F => F.down.obj) hleft) false
  have htrue : inv.down.obj true = true :=
    congrFun (congrArg (fun F => F.down.obj) hleft) true
  have hhom : DiscreteBoolHom (inv.down.obj false) (inv.down.obj true) :=
    inv.down.map (X := false) (Y := true) PUnit.unit
  rw [hfalse, htrue] at hhom
  exact Empty.elim hhom

end OMA.P_mo_323679

/-! ## Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_323679.main :=
  ⟨⟨OMA.P_mo_323679.gpd2Cat_isTwoOne,
    fun T => OMA.P_mo_323679.em2Cat_isTwoOne OMA.P_mo_323679.gpd2Cat_isTwoOne T,
    OMA.P_mo_323679.emPsCell_inv,
    fun _ T ⟨e⟩ =>
      OMA.P_mo_323679.twoEquiv_reflects_isTwoOne e
        (OMA.P_mo_323679.em2Cat_isTwoOne OMA.P_mo_323679.gpd2Cat_isTwoOne T)⟩,
   ⟨OMA.P_mo_323679.toposGeom2Cat_not_isTwoOne,
    OMA.P_mo_323679.toposGeom2Cat_not_twoEquiv_em⟩,
   ⟨⟨OMA.P_mo_323679.pointedGpd_twoEquiv⟩,
    OMA.P_mo_323679.pointedGpdMonad_nontrivial,
    fun P => ⟨OMA.P_mo_323679.evalPoint P.gpd.toCat P.pt⟩⟩,
   ⟨OMA.P_mo_323679.emForget_isConservative,
    OMA.P_mo_323679.coreFunctor_not_conservative⟩⟩
