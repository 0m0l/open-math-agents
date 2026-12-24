import OMAStatements.S_mo_323679

open OMA.S_mo_323679

namespace OMA.P_mo_323679

universe v w w₁ w₂

/-! ## Generic helpers -/

theorem eqCastOfHeq {α β : Sort v} {a : α} {b : β} (e : β = α) (h : HEq a b) : a = cast e b :=
  eq_of_heq (h.trans (cast_heq e b).symm)

theorem appHeq {α : Sort v} {β : α → Sort w} (f : ∀ a, β a) {a b : α} (h : a = b) :
    HEq (f a) (f b) := by
  subst h; rfl

theorem functorExt {C : Cat.{w₁}} {D : Cat.{w₂}} {F₁ F₂ : S_mo_323679.Functor C D}
    (ho : F₁.obj = F₂.obj)
    (hm : ∀ (X Y : C.Obj) (u : C.Hom X Y), HEq (F₁.map u) (F₂.map u)) : F₁ = F₂ := by
  cases F₁; cases F₂; dsimp at ho hm; subst ho
  have hmeq : ∀ X Y u, _ = _ := fun X Y u => eq_of_heq (hm X Y u)
  have hmfun : _ = _ := funext fun X => funext fun Y => funext (hmeq X Y)
  subst hmfun; rfl

theorem fmapHeq {C : Cat.{w₁}} {D : Cat.{w₂}} {F₁ F₂ : S_mo_323679.Functor C D} (h : F₁ = F₂)
    {X Y : C.Obj} (u : C.Hom X Y) : HEq (F₁.map u) (F₂.map u) := by
  subst h; rfl

theorem mapCongrHeq {C : Cat.{w₁}} {D : Cat.{w₂}} (F : S_mo_323679.Functor C D)
    {X X' Y Y' : C.Obj} (hx : X = X') (hy : Y = Y') {u : C.Hom X Y} {u' : C.Hom X' Y'}
    (h : HEq u u') : HEq (F.map u) (F.map u') := by
  subst hx; subst hy
  have := eq_of_heq h
  subst this; rfl

theorem idHeq (C : Cat.{w}) {x y : C.Obj} (h : x = y) : HEq (C.id x) (C.id y) := by
  subst h; rfl

theorem natExt {G H : Groupoid} {p q : S_mo_323679.Functor G.toCat H.toCat}
    {δ₁ δ₂ : NatTrans p q} (h : δ₁.app = δ₂.app) :
    (ULift.up.{1} δ₁ : ULift.{1} (NatTrans p q)) = ULift.up δ₂ := by
  obtain ⟨a₁, n₁⟩ := δ₁
  obtain ⟨a₂, n₂⟩ := δ₂
  change a₁ = a₂ at h
  subst h; rfl

theorem castApp {G H : Groupoid} {F₁ F₂ G₁ G₂ : Gpd2Cat.Hom G H} (hF : F₁ = F₂) (hG : G₁ = G₂)
    (δ₂ : Gpd2Cat.TwoCell F₂ G₂) (δ₁ : Gpd2Cat.TwoCell F₁ G₁)
    (h : δ₁ = cast (by rw [hF, hG]) δ₂) (X : G.toCat.Obj) :
    HEq (δ₁.down.app X) (δ₂.down.app X) := by
  subst hF; subst hG; subst h; rfl

theorem castOfApp {G H : Groupoid} {F₁ F₂ G₁ G₂ : Gpd2Cat.Hom G H} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {δ₁ : Gpd2Cat.TwoCell F₁ G₁} {δ₂ : Gpd2Cat.TwoCell F₂ G₂}
    (h : ∀ X : G.toCat.Obj, HEq (δ₁.down.app X) (δ₂.down.app X)) :
    δ₁ = cast (by rw [hF, hG]) δ₂ := by
  subst hF; subst hG
  cases δ₁ with
  | up d1 =>
    cases δ₂ with
    | up d2 =>
      cases d1; cases d2
      have ha : _ = _ := funext fun X => eq_of_heq (h X)
      subst ha; rfl

theorem em2CellExt {K : TwoCat.{w}} {M : TwoMonad K} {A B : EM2Alg M} {f g : EM2Hom A B}
    {c₁ c₂ : EM2Cell f g} (h : c₁.cell = c₂.cell) : c₁ = c₂ := by
  obtain ⟨x₁, p₁⟩ := c₁
  obtain ⟨x₂, p₂⟩ := c₂
  change x₁ = x₂ at h
  subst h; rfl

theorem emHomExt {C : Cat.{w}} {M : Monad1 C} {A B : EMAlg M} {h₁ h₂ : EMHom A B}
    (h : h₁.hom = h₂.hom) : h₁ = h₂ := by
  obtain ⟨a, p⟩ := h₁
  obtain ⟨b, q⟩ := h₂
  change a = b at h
  subst h; rfl

theorem pcellExt {P Q : PointedGpd} {p q : PointedGpdHom P Q}
    {δ₁ δ₂ : ULift.{1} (PointedGpdCell p q)} (h : δ₁.down.natTrans = δ₂.down.natTrans) :
    δ₁ = δ₂ := by
  obtain ⟨⟨n₁, p₁⟩⟩ := δ₁
  obtain ⟨⟨n₂, p₂⟩⟩ := δ₂
  change n₁ = n₂ at h
  subst h; rfl

theorem pshHomExt {C : SmallCat} {F G : Presheaf C} {α β : PShHom F G} (h : α.app = β.app) :
    α = β := by
  obtain ⟨a₁, n₁⟩ := α
  obtain ⟨a₂, n₂⟩ := β
  change a₁ = a₂ at h
  subst h; rfl

/-! ## Part 1: (2,1)-categories -/

theorem gpdInvNat (H : Groupoid) {p q r s : H.toCat.Obj} (u : H.toCat.Hom p q)
    (v : H.toCat.Hom r s) (a : H.toCat.Hom p r) (b : H.toCat.Hom q s)
    (h : H.toCat.comp b u = H.toCat.comp v a) :
    H.toCat.comp a (H.inv u) = H.toCat.comp (H.inv v) b := by
  calc H.toCat.comp a (H.inv u)
      = H.toCat.comp (H.toCat.comp (H.inv v) v) (H.toCat.comp a (H.inv u)) := by
        rw [H.inv_comp, H.toCat.id_comp]
    _ = H.toCat.comp (H.inv v) (H.toCat.comp (H.toCat.comp v a) (H.inv u)) := by
        simp only [H.toCat.assoc]
    _ = H.toCat.comp (H.inv v) (H.toCat.comp (H.toCat.comp b u) (H.inv u)) := by rw [h]
    _ = H.toCat.comp (H.inv v) b := by rw [H.toCat.assoc, H.comp_inv, H.toCat.comp_id]

def gpdInv {G H : Groupoid} {F₁ F₂ : S_mo_323679.Functor G.toCat H.toCat} (α : NatTrans F₁ F₂) :
    NatTrans F₂ F₁ where
  app := fun X => H.inv (α.app X)
  naturality := fun f => gpdInvNat H _ _ _ _ (α.naturality f)

theorem gInvL {G H : Groupoid} {F₁ F₂ : Gpd2Cat.Hom G H} (α : Gpd2Cat.TwoCell F₁ F₂) :
    Gpd2Cat.vcomp (ULift.up (gpdInv α.down)) α = Gpd2Cat.id2 F₁ :=
  natExt (funext fun X => H.inv_comp (α.down.app X))

theorem gInvR {G H : Groupoid} {F₁ F₂ : Gpd2Cat.Hom G H} (α : Gpd2Cat.TwoCell F₁ F₂) :
    Gpd2Cat.vcomp α (ULift.up (gpdInv α.down)) = Gpd2Cat.id2 F₂ :=
  natExt (funext fun X => H.comp_inv (α.down.app X))

theorem gpdTwoOne : IsTwoOneCat Gpd2Cat := by
  intro G H F₁ F₂ α
  exact ⟨ULift.up (gpdInv α.down), gInvL α, gInvR α⟩

theorem invCast (K : TwoCat.{w}) {X Y : K.Obj} {P₁ P₂ Q₁ Q₂ : K.Hom X Y} (hP : P₁ = P₂)
    (hQ : Q₁ = Q₂) (x₁ : K.TwoCell P₁ Q₁) (x₂ : K.TwoCell P₂ Q₂) (y₁ : K.TwoCell Q₁ P₁)
    (y₂ : K.TwoCell Q₂ P₂) (hx : x₁ = cast (by rw [hP, hQ]) x₂)
    (h1 : K.vcomp y₁ x₁ = K.id2 P₁) (h2 : K.vcomp x₂ y₂ = K.id2 Q₂) :
    y₁ = cast (by rw [hP, hQ]) y₂ := by
  subst hP; subst hQ
  rw [cast_eq] at hx ⊢
  rw [hx] at h1
  calc y₁ = K.vcomp y₁ (K.id2 Q₁) := (K.vcomp_id2 y₁).symm
    _ = K.vcomp y₁ (K.vcomp x₂ y₂) := by rw [h2]
    _ = K.vcomp (K.vcomp y₁ x₂) y₂ := (K.vcomp_assoc _ _ _).symm
    _ = y₂ := by rw [h1, K.id2_vcomp]

theorem psLemma (K : TwoCat.{w}) {X Y : K.Obj} {P Q P' Q' : K.Hom X Y} {x : K.TwoCell P Q}
    {y : K.TwoCell Q P} {x' : K.TwoCell P' Q'} {y' : K.TwoCell Q' P'} {cf : K.TwoCell P' P}
    {cg : K.TwoCell Q' Q} (h : K.vcomp x cf = K.vcomp cg x') (hyx : K.vcomp y x = K.id2 P)
    (hxy' : K.vcomp x' y' = K.id2 Q') : K.vcomp y cg = K.vcomp cf y' := by
  calc K.vcomp y cg = K.vcomp y (K.vcomp cg (K.id2 Q')) := by rw [K.vcomp_id2]
    _ = K.vcomp y (K.vcomp cg (K.vcomp x' y')) := by rw [hxy']
    _ = K.vcomp y (K.vcomp (K.vcomp x cf) y') := by rw [← K.vcomp_assoc cg x' y', ← h]
    _ = K.vcomp (K.vcomp y x) (K.vcomp cf y') := by
        rw [K.vcomp_assoc x cf y', K.vcomp_assoc y x]
    _ = K.vcomp cf y' := by rw [hyx, K.id2_vcomp]

theorem emTwoOne (M : TwoMonad Gpd2Cat) : IsTwoOneCat (EM2Cat M) := by
  intro A B f g α
  refine ⟨EM2Cell.mk (ULift.up (gpdInv α.cell.down)) ?_, em2CellExt (gInvL α.cell),
    em2CellExt (gInvR α.cell)⟩
  exact invCast Gpd2Cat f.comm g.comm _ _ _ _ α.comm2
    ((Gpd2Cat.whiskerR_vcomp _ _ A.act).symm.trans
      ((congrArg (fun z => Gpd2Cat.whiskerR z A.act) (gInvL α.cell)).trans
        (Gpd2Cat.whiskerR_id2 _ _)))
    ((Gpd2Cat.whiskerL_vcomp B.act _ _).symm.trans
      ((congrArg (fun z => Gpd2Cat.whiskerL B.act z) ((M.T.map2_vcomp _ _).symm.trans
        ((congrArg (fun z => M.T.map2 z) (gInvR α.cell)).trans (M.T.map2_id _)))).trans
        (Gpd2Cat.whiskerL_id2 _ _)))

theorem psInv (M : TwoMonad Gpd2Cat) {A B : EM2Alg M} {f g : EMPsHom A B} (α : EMPsCell f g) :
    ∃ β : EMPsCell g f,
      Gpd2Cat.vcomp β.cell α.cell = Gpd2Cat.id2 f.hom ∧
      Gpd2Cat.vcomp α.cell β.cell = Gpd2Cat.id2 g.hom := by
  refine ⟨EMPsCell.mk (ULift.up (gpdInv α.cell.down)) ?_, gInvL α.cell, gInvR α.cell⟩
  exact psLemma Gpd2Cat α.comm2
    ((Gpd2Cat.whiskerR_vcomp _ _ A.act).symm.trans
      ((congrArg (fun z => Gpd2Cat.whiskerR z A.act) (gInvL α.cell)).trans
        (Gpd2Cat.whiskerR_id2 _ _)))
    ((Gpd2Cat.whiskerL_vcomp B.act _ _).symm.trans
      ((congrArg (fun z => Gpd2Cat.whiskerL B.act z) ((M.T.map2_vcomp _ _).symm.trans
        ((congrArg (fun z => M.T.map2 z) (gInvR α.cell)).trans (M.T.map2_id _)))).trans
        (Gpd2Cat.whiskerL_id2 _ _)))

theorem twoOneOfFF {K : TwoCat.{w₁}} {L : TwoCat.{w₂}} (F : TwoFunctor K L)
    (hF : IsLocallyFF2 F) (hL : IsTwoOneCat L) : IsTwoOneCat K := by
  intro X Y f g α
  obtain ⟨β', h1, h2⟩ := hL (F.map2 α)
  obtain ⟨β, hβ⟩ := (@hF X Y g f).2 β'
  subst hβ
  refine ⟨β, (@hF X Y f f).1 _ _ ?_, (@hF X Y g g).1 _ _ ?_⟩
  · rw [F.map2_vcomp, h1, F.map2_id]
  · rw [F.map2_vcomp, h2, F.map2_id]

/-! ## Part 2: the topos 2-category is not (2,1) -/

def NM : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => Nat
  id := fun _ => (0 : Nat)
  comp := fun (g : Nat) (f : Nat) => g + f
  id_comp := fun (f : Nat) => Nat.zero_add f
  comp_id := fun (f : Nat) => Nat.add_zero f
  assoc := fun (h : Nat) (g : Nat) (f : Nat) => Nat.add_assoc h g f

def PNat' : Presheaf NM where
  obj := fun _ => Nat
  map := fun (f : Nat) (x : Nat) => x + f
  map_id := fun _ (x : Nat) => Nat.add_zero x
  map_comp := fun (g : Nat) (f : Nat) (z : Nat) => (Nat.add_assoc z g f).symm

def alphaN : GeomNatTransP (ToposGeom2Cat.id1 NM) (ToposGeom2Cat.id1 NM) where
  app := fun X =>
    { app := fun U x => X.map (X := U) (Y := U) (1 : Nat) x
      nat := fun {U V} f y => by
        have e1 := X.map_comp (X := U) (Y := U) (Z := V) f (1 : Nat) y
        have e2 := X.map_comp (X := U) (Y := V) (Z := V) (1 : Nat) f y
        have e3 : NM.comp (X := U) (Y := U) (Z := V) f (1 : Nat) =
            NM.comp (X := U) (Y := V) (Z := V) (1 : Nat) f := Nat.add_comm f 1
        exact e1.symm.trans ((congrArg (fun k => X.map k y) e3).trans e2) }
  nat := fun u => pshHomExt (funext fun U => funext fun x => u.nat (X := U) (Y := U) (1 : Nat) x)

theorem toposNot : ¬ IsTwoOneCat ToposGeom2Cat := by
  intro h
  obtain ⟨β, -, h2⟩ := h (X := NM) (Y := NM) (f := ToposGeom2Cat.id1 NM)
    (g := ToposGeom2Cat.id1 NM) alphaN
  have h3 := congrArg (fun γ : GeomNatTransP (ToposGeom2Cat.id1 NM) (ToposGeom2Cat.id1 NM) =>
    (γ.app PNat').app PUnit.unit (0 : Nat)) h2
  have h4 : Nat.succ ((β.app PNat').app PUnit.unit (0 : Nat)) = 0 := h3
  exact Nat.succ_ne_zero _ h4

/-! ## Part 3: pointed groupoids -/

def emptyGpd : Groupoid where
  toCat :=
    { Obj := Empty
      Hom := fun _ _ => Empty
      id := fun X => X.elim
      comp := fun g _ => g
      id_comp := fun {X} _ => X.elim
      comp_id := fun {X} _ => X.elim
      assoc := fun {W} _ _ _ => W.elim }
  inv := fun {X} _ => X.elim
  inv_comp := fun {X} _ => X.elim
  comp_inv := fun {X} _ => X.elim

def evalGM (C : SmallCat) (c : C.Obj) : GeomMorphP UnitCat C where
  invImg :=
    { obj := fun F =>
        { obj := fun _ => F.obj c
          map := fun _ x => x
          map_id := fun _ _ => rfl
          map_comp := fun _ _ _ => rfl }
      map := fun u => { app := fun _ x => u.app c x, nat := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  dirImg :=
    { obj := fun S =>
        { obj := fun d => C.Hom c d → S.obj PUnit.unit
          map := fun g k h => k (C.comp g h)
          map_id := fun _ k => funext fun h => congrArg k (C.id_comp h)
          map_comp := fun g f z => funext fun h => congrArg z (C.assoc g f h) }
      map := fun v => { app := fun _ k h => v.app PUnit.unit (k h), nat := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  homEquivTo := fun {X Y} f =>
    { app := fun _ x h => f.app PUnit.unit (X.map h x)
      nat := fun g y => funext fun h => congrArg (f.app PUnit.unit) (X.map_comp g h y).symm }
  homEquivInv := fun {X Y} g =>
    { app := fun _ x => g.app c x (C.id c)
      nat := fun _ _ => (Y.map_id _ _).symm }
  homEquiv_left := fun {X Y} f => pshHomExt (funext fun U => funext fun x => by
    show f.app PUnit.unit (X.map (C.id c) x) = f.app U x
    rw [X.map_id]
    cases U; rfl)
  homEquiv_right := fun {X Y} g => pshHomExt (funext fun d => funext fun x => funext fun h => by
    show g.app c (X.map h x) (C.id c) = g.app d x h
    rw [g.nat h x]
    show g.app d x (C.comp h (C.id c)) = g.app d x h
    rw [C.comp_id])
  homEquiv_nat := fun {X₁ X₂ Y₁ Y₂} u f v => pshHomExt (funext fun d => funext fun x =>
    funext fun h => congrArg (fun z => v.app PUnit.unit (f.app PUnit.unit z)) (u.nat h x))
  presTerm := ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, ⟨fun _ x => x, fun _ _ => rfl⟩, rfl, rfl⟩⟩
  presProd := fun _ _ =>
    ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, ⟨fun _ x => x, fun _ _ => rfl⟩, rfl, rfl⟩⟩
  presEq := fun _ _ =>
    ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, ⟨fun _ x => x, fun _ _ => rfl⟩, rfl, rfl⟩⟩

theorem unitObj (A : EM2Alg pointedGpdMonad) (x : A.carrier.toCat.Obj) :
    A.act.down.obj (some x) = x :=
  congrFun (congrArg (fun F => F.down.obj) A.unit) x

theorem unitMap (A : EM2Alg pointedGpdMonad) {x y : A.carrier.toCat.Obj}
    (u : A.carrier.toCat.Hom x y) : HEq (A.act.down.map (X := some x) (Y := some y) u) u :=
  fmapHeq (congrArg ULift.down A.unit) u

theorem cellPt {A B : EM2Alg pointedGpdMonad} {f g : EM2Hom A B} (c : EM2Cell f g) :
    HEq (c.cell.down.app (A.act.down.obj none)) (B.carrier.toCat.id (B.act.down.obj none)) :=
  (castApp f.comm g.comm _ _ c.comm2 none).trans (heq_of_eq (B.act.down.map_id none))

def mkCell {A B : EM2Alg pointedGpdMonad} {f g : EM2Hom A B}
    (n : NatTrans f.hom.down g.hom.down)
    (hpt : HEq (n.app (A.act.down.obj none)) (B.carrier.toCat.id (B.act.down.obj none))) :
    EM2Cell f g :=
  EM2Cell.mk (ULift.up n) (by
    apply castOfApp f.comm g.comm
    intro X
    cases X with
    | none => exact hpt.trans (heq_of_eq (B.act.down.map_id none)).symm
    | some x => exact (appHeq n.app (unitObj A x)).trans (unitMap B (n.app x)).symm)

def mkHom {A B : EM2Alg pointedGpdMonad}
    (h : S_mo_323679.Functor A.carrier.toCat B.carrier.toCat)
    (hpt : h.obj (A.act.down.obj none) = B.act.down.obj none) : EM2Hom A B :=
  EM2Hom.mk (ULift.up h) (by
    apply congrArg ULift.up
    refine functorExt (funext fun X => ?_) ?_
    · cases X with
      | none => exact hpt
      | some x => exact (congrArg h.obj (unitObj A x)).trans (unitObj B (h.obj x)).symm
    · intro X Y u
      cases X <;> cases Y
      · cases u
        exact ((heq_of_eq (congrArg h.map (A.act.down.map_id none))).trans
          (heq_of_eq (h.map_id _))).trans
          ((idHeq _ hpt).trans (heq_of_eq (B.act.down.map_id none)).symm)
      · exact Empty.elim u
      · exact Empty.elim u
      · rename_i x y
        exact (mapCongrHeq h (unitObj A x) (unitObj A y) (unitMap A u)).trans
          (unitMap B (h.map u)).symm)

def ptAct (G : Groupoid) (p : G.toCat.Obj) :
    S_mo_323679.Functor (optionGpd G).toCat G.toCat where
  obj := fun X => match X with | none => p | some x => x
  map := fun {X Y} f =>
    match X, Y, f with
    | none, none, _ => G.toCat.id p
    | some _, some _, f => f
    | none, some _, f => Empty.elim f
    | some _, none, f => Empty.elim f
  map_id := fun X => by cases X with | none => rfl | some X => rfl
  map_comp := fun {X Y Z} g f => by
    cases X <;> cases Y <;> cases Z
    · exact (G.toCat.id_comp _).symm
    · exact Empty.elim g
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · rfl

theorem ptActAssoc (G : Groupoid) (p : G.toCat.Obj) :
    Gpd2Cat.comp1 (ULift.up (ptAct G p)) (pointedGpdMonad.mu G) =
      Gpd2Cat.comp1 (ULift.up (ptAct G p)) (pointedGpdMonad.T.map1 (ULift.up (ptAct G p))) := by
  apply congrArg ULift.up
  refine functorExt (funext fun X => by
    cases X with | none => rfl | some x => cases x <;> rfl) ?_
  intro X Y u
  cases X <;> cases Y
  · cases u; exact HEq.rfl
  · exact Empty.elim u
  · exact Empty.elim u
  · rename_i x y; cases x <;> cases y
    · cases u; exact HEq.rfl
    · exact Empty.elim u
    · exact Empty.elim u
    · exact HEq.rfl

theorem actEq (A : EM2Alg pointedGpdMonad) :
    (ULift.up (ptAct A.carrier (A.act.down.obj none)) :
      Gpd2Cat.Hom (pointedGpdMonad.T.obj A.carrier) A.carrier) = A.act := by
  show ULift.up _ = ULift.up A.act.down
  apply congrArg ULift.up
  refine functorExt (funext fun X => ?_) ?_
  · cases X with
    | none => rfl
    | some x => exact (unitObj A x).symm
  · intro X Y u
    cases X <;> cases Y
    · cases u; exact (heq_of_eq (A.act.down.map_id none)).symm
    · exact Empty.elim u
    · exact Empty.elim u
    · exact (unitMap A u).symm

theorem algExt {A B : EM2Alg pointedGpdMonad} (hc : A.carrier = B.carrier)
    (ha : HEq A.act B.act) : A = B := by
  obtain ⟨c₁, a₁, u₁, s₁⟩ := A
  obtain ⟨c₂, a₂, u₂, s₂⟩ := B
  change c₁ = c₂ at hc
  subst hc
  have := eq_of_heq ha
  subst this; rfl

def Phi : TwoFunctor (EM2Cat pointedGpdMonad) PointedGpd2Cat where
  obj := fun A => ⟨A.carrier, A.act.down.obj none⟩
  map1 := fun {A B} f => ULift.up ⟨f.hom.down, congrArg (fun F => F.down.obj none) f.comm⟩
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun {A B} {f g} c => ULift.up ⟨c.cell.down, eqCastOfHeq _ (cellPt c)⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_whiskerL := fun {_ _ _} _ {_ _} _ => rfl
  map2_whiskerR := fun {_ _ _} {_ _} _ _ => rfl

def Psi : TwoFunctor PointedGpd2Cat (EM2Cat pointedGpdMonad) where
  obj := fun P => ⟨P.gpd, ULift.up (ptAct P.gpd P.pt), rfl, ptActAssoc P.gpd P.pt⟩
  map1 := fun {P Q} f => mkHom f.down.functor f.down.map_pt
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun {P Q} {f g} c =>
    mkCell c.down.natTrans ((heq_of_eq c.down.app_pt).trans (cast_heq _ _))
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_whiskerL := fun {_ _ _} _ {_ _} _ => rfl
  map2_whiskerR := fun {_ _ _} {_ _} _ _ => rfl

theorem psiPhi (A : EM2Alg pointedGpdMonad) : Psi.obj (Phi.obj A) = A :=
  algExt rfl (heq_of_eq (actEq A))

theorem oeReflE (A : EM2Alg pointedGpdMonad) : ObjEquiv (K := EM2Cat pointedGpdMonad) A A :=
  ⟨(EM2Cat pointedGpdMonad).id1 A, (EM2Cat pointedGpdMonad).id1 A,
    ⟨(EM2Cat pointedGpdMonad).id2 ((EM2Cat pointedGpdMonad).id1 A),
      (EM2Cat pointedGpdMonad).id2 ((EM2Cat pointedGpdMonad).id1 A),
      (EM2Cat pointedGpdMonad).id2_vcomp _, (EM2Cat pointedGpdMonad).id2_vcomp _⟩,
    ⟨(EM2Cat pointedGpdMonad).id2 ((EM2Cat pointedGpdMonad).id1 A),
      (EM2Cat pointedGpdMonad).id2 ((EM2Cat pointedGpdMonad).id1 A),
      (EM2Cat pointedGpdMonad).id2_vcomp _, (EM2Cat pointedGpdMonad).id2_vcomp _⟩⟩

theorem oeReflP (P : PointedGpd) : ObjEquiv (K := PointedGpd2Cat) P P :=
  ⟨PointedGpd2Cat.id1 P, PointedGpd2Cat.id1 P,
    ⟨PointedGpd2Cat.id2 (PointedGpd2Cat.id1 P), PointedGpd2Cat.id2 (PointedGpd2Cat.id1 P),
      PointedGpd2Cat.id2_vcomp _, PointedGpd2Cat.id2_vcomp _⟩,
    ⟨PointedGpd2Cat.id2 (PointedGpd2Cat.id1 P), PointedGpd2Cat.id2 (PointedGpd2Cat.id1 P),
      PointedGpd2Cat.id2_vcomp _, PointedGpd2Cat.id2_vcomp _⟩⟩

theorem oeOfEq {K : TwoCat.{w}} {X Y : K.Obj} (h : X = Y) (hr : ObjEquiv Y Y) : ObjEquiv X Y := by
  subst h; exact hr

def theEquiv : TwoEquiv (EM2Cat pointedGpdMonad) PointedGpd2Cat where
  toFun := Phi
  invFun := Psi
  toFF := by
    intro A B f g
    refine ⟨fun α₁ α₂ h => ?_, fun β =>
      ⟨mkCell β.down.natTrans ((heq_of_eq β.down.app_pt).trans (cast_heq _ _)), rfl⟩⟩
    have h' : α₁.cell.down = α₂.cell.down := congrArg (fun z => z.down.natTrans) h
    exact em2CellExt (congrArg ULift.up h')
  invFF := by
    intro P Q f g
    refine ⟨fun α₁ α₂ h => ?_, fun β =>
      ⟨ULift.up ⟨β.cell.down, eqCastOfHeq _ (cellPt β)⟩, rfl⟩⟩
    have h' : α₁.down.natTrans = α₂.down.natTrans := congrArg (fun z => z.cell.down) h
    exact pcellExt h'
  toEssSurj1 := by
    intro A B h
    exact ⟨mkHom h.down.functor h.down.map_pt, PointedGpd2Cat.id2 h, PointedGpd2Cat.id2 h,
      PointedGpd2Cat.id2_vcomp _, PointedGpd2Cat.id2_vcomp _⟩
  invEssSurj1 := by
    intro P Q h
    exact ⟨ULift.up ⟨h.hom.down, congrArg (fun F => F.down.obj none) h.comm⟩,
      (EM2Cat pointedGpdMonad).id2 h, (EM2Cat pointedGpdMonad).id2 h,
      (EM2Cat pointedGpdMonad).id2_vcomp _, (EM2Cat pointedGpdMonad).id2_vcomp _⟩
  unitObj := fun A => oeOfEq (psiPhi A) (oeReflE A)
  counitObj := fun P => oeReflP P

/-! ## Part 4: conservativity -/

theorem invComm (C : Cat.{1}) (M : Monad1 C) (X Y : EMAlg M) (f : EMHom X Y)
    (g : C.Hom Y.carrier X.carrier) (hgf : C.comp g f.hom = C.id X.carrier)
    (hfg : C.comp f.hom g = C.id Y.carrier) :
    C.comp g Y.act = C.comp X.act (M.T.map g) := by
  calc C.comp g Y.act = C.comp g (C.comp Y.act (C.id _)) := by rw [C.comp_id]
    _ = C.comp g (C.comp Y.act (M.T.map (C.comp f.hom g))) := by rw [hfg, M.T.map_id]
    _ = C.comp g (C.comp (C.comp Y.act (M.T.map f.hom)) (M.T.map g)) := by
        rw [M.T.map_comp, C.assoc]
    _ = C.comp g (C.comp (C.comp f.hom X.act) (M.T.map g)) := by rw [f.comm]
    _ = C.comp (C.comp g f.hom) (C.comp X.act (M.T.map g)) := by simp only [C.assoc]
    _ = C.comp X.act (M.T.map g) := by rw [hgf, C.id_comp]

theorem emConservative (C : Cat.{1}) (M : Monad1 C) : IsConservative (emForget M) := by
  intro X Y f hf
  obtain ⟨g, hgf, hfg⟩ := hf
  exact ⟨EMHom.mk g (invComm C M X Y f g hgf hfg), emHomExt hgf, emHomExt hfg⟩

def C2 : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun g f => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def D2 : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = true → b = true)
  id := fun _ => ⟨fun h => h⟩
  comp := fun g f => ⟨fun h => g.down (f.down h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def F2 : S_mo_323679.Functor C2 D2 where
  obj := fun b => b
  map := fun f => ⟨fun h => f.down.symm.trans h⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem boolEqOfIso {a b : Bool} (e : CatIso D2 a b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (PLift.down e.invHom rfl) (by decide)
  · exact absurd (PLift.down e.toHom rfl) (by decide)
  · rfl

def G2 : S_mo_323679.Functor (coreGpd D2).toCat (coreGpd C2).toCat where
  obj := fun b => b
  map := fun {X Y} (e : CatIso D2 X Y) =>
    (CatIso.mk ⟨boolEqOfIso e⟩ ⟨(boolEqOfIso e).symm⟩ rfl rfl : CatIso C2 X Y)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem coreIso : IsIso (C := Gpd1) (coreFunctor.map (X := C2) (Y := D2) (ULift.up F2)) :=
  ⟨ULift.up G2, rfl, rfl⟩

theorem F2NotIso : ¬ IsIso (C := SmallCat1) (ULift.up F2 : SmallCat1.Hom C2 D2) := by
  rintro ⟨G, h1, -⟩
  have hb : ∀ b : Bool, G.down.obj b = b := fun b =>
    congrFun (congrArg (fun H => H.down.obj) h1) b
  have m := PLift.down (G.down.map (X := false) (Y := true) (PLift.up (fun _ => rfl)))
  rw [hb, hb] at m
  exact absurd m (by decide)

theorem coreNotCons : ¬ IsConservative coreFunctor := fun h =>
  F2NotIso (h (X := C2) (Y := D2) (ULift.up F2) coreIso)

end OMA.P_mo_323679

open OMA.P_mo_323679

theorem OMA.solution : type_of% @OMA.S_mo_323679.main := by
  refine ⟨⟨gpdTwoOne, fun T => emTwoOne T, fun T A B f g α => psInv T α,
      fun K T ⟨e⟩ => twoOneOfFF e.toFun e.toFF (emTwoOne T)⟩,
    ⟨toposNot, fun T ⟨e⟩ => toposNot (twoOneOfFF e.toFun e.toFF (emTwoOne T))⟩,
    ⟨⟨theEquiv⟩, ⟨emptyGpd, fun ⟨g, _, _⟩ => Empty.elim (g.down.obj none)⟩,
      fun P => ⟨evalGM P.gpd.toCat P.pt⟩⟩,
    ⟨fun C M => emConservative C M, coreNotCons⟩⟩
