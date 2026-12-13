import Mathlib.Logic.Basic

namespace OMA.S_mo_477553

/-!
Formalization of MathOverflow 477553:
Adjoints to inclusion/forgetful pseudofunctors from topoi to Cat.

Following Mike Shulman and Paul Taylor's resolution:
1. No forgetful pseudofunctor from a bicategory of topoi (elementary or Grothendieck,
   via logical, direct-image, or inverse-image 1-cells) into `Cat` admits a right
   pseudoadjoint, because every topos has a terminal object while `Cat` contains the
   empty category.
2. On all small categories `C`, the forgetful pseudofunctor from Grothendieck topoi
   and inverse-image functors admits a partial left pseudoadjoint sending `C` to the
   presheaf topos `Psh (freeLexCat C)` via the double Yoneda embedding:
   - `freeLexCat C` is the closure of `C` under finite limits in `[C, Type]^op`
     (constructed concretely as finite diagrams in `C` with morphisms between their
     colimit copresheaves), which is small, has all finite limits, and satisfies the
     universal property of the free finite-limit completion of `C`.
   - Diaconescu's theorem gives the universal property of `Psh D` over any small
     category `D` with finite limits: geometric morphisms `Psh S -> Psh D` correspond
     uniquely up to natural isomorphism to finite-limit-preserving functors `D -> Psh S`.
-/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure SmallFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Terminal object witness in a small category. -/
structure IsTerminal (C : SmallCat) (T : C.Obj) where
  to : ∀ X, C.Hom X T
  uniq : ∀ X (f : C.Hom X T), f = to X

/-- Binary product witness in a small category. -/
structure IsBinProd (C : SmallCat) (X Y P : C.Obj) where
  fst : C.Hom P X
  snd : C.Hom P Y
  lift : ∀ {Z}, C.Hom Z X → C.Hom Z Y → C.Hom Z P
  fst_lift : ∀ {Z} (f : C.Hom Z X) (g : C.Hom Z Y), C.comp fst (lift f g) = f
  snd_lift : ∀ {Z} (f : C.Hom Z X) (g : C.Hom Z Y), C.comp snd (lift f g) = g
  uniq : ∀ {Z} (h : C.Hom Z P), h = lift (C.comp fst h) (C.comp snd h)

/-- Equalizer witness in a small category. -/
structure IsEqualizer (C : SmallCat) {X Y : C.Obj} (f g : C.Hom X Y) (E : C.Obj) where
  ι : C.Hom E X
  cond : C.comp f ι = C.comp g ι
  lift : ∀ {Z} (h : C.Hom Z X), C.comp f h = C.comp g h → C.Hom Z E
  ι_lift : ∀ {Z} (h : C.Hom Z X) (hh : C.comp f h = C.comp g h), C.comp ι (lift h hh) = h
  uniq : ∀ {Z} (k : C.Hom Z E) (hh : C.comp f (C.comp ι k) = C.comp g (C.comp ι k)),
    k = lift (C.comp ι k) hh

/-- A small category equipped with chosen finite limits (terminal, binary products, equalizers). -/
structure HasFinLim (C : SmallCat) where
  term : C.Obj
  isTerm : IsTerminal C term
  prod : C.Obj → C.Obj → C.Obj
  isProd : ∀ X Y, IsBinProd C X Y (prod X Y)
  eqObj : ∀ {X Y}, C.Hom X Y → C.Hom X Y → C.Obj
  isEq : ∀ {X Y} (f g : C.Hom X Y), IsEqualizer C f g (eqObj f g)

/-- A presheaf on a small category `C`, i.e., an object of `[C^op, Type]`. -/
structure PshObj (C : SmallCat) where
  val : C.Obj → Type
  map : ∀ {X Y}, C.Hom X Y → val Y → val X
  map_id : ∀ {X} (x : val X), map (C.id X) x = x
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y) (x : val Z),
    map (C.comp g f) x = map f (map g x)

/-- A morphism of presheaves on `C`. -/
structure PshMor {C : SmallCat} (P Q : PshObj C) where
  app : ∀ X, P.val X → Q.val X
  nat : ∀ {X Y} (f : C.Hom X Y) (x : P.val Y),
    app X (P.map f x) = Q.map f (app Y x)

/-- Identity morphism of presheaves. -/
def pshId {C : SmallCat} (P : PshObj C) : PshMor P P where
  app _ x := x
  nat _ _ := rfl

/-- Composition of presheaf morphisms. -/
def pshComp {C : SmallCat} {P Q R : PshObj C} (g : PshMor Q R) (f : PshMor P Q) : PshMor P R where
  app X x := g.app X (f.app X x)
  nat u x := by
    rw [f.nat, g.nat]

/-- An isomorphism of presheaves. -/
structure PshIso {C : SmallCat} (P Q : PshObj C) where
  hom : PshMor P Q
  inv : PshMor Q P
  hom_inv : pshComp hom inv = pshId Q
  inv_hom : pshComp inv hom = pshId P

/-- Terminal presheaf. -/
def pshTerm (C : SmallCat) : PshObj C where
  val _ := PUnit
  map _ _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Binary product of presheaves. -/
def pshProd {C : SmallCat} (P Q : PshObj C) : PshObj C where
  val X := P.val X × Q.val X
  map f p := (P.map f p.1, Q.map f p.2)
  map_id p := by
    cases p
    simp [P.map_id, Q.map_id]
  map_comp g f p := by
    cases p
    simp [P.map_comp, Q.map_comp]

/-- First projection from a presheaf product. -/
def pshFst {C : SmallCat} (P Q : PshObj C) : PshMor (pshProd P Q) P where
  app _ p := p.1
  nat _ _ := rfl

/-- Second projection from a presheaf product. -/
def pshSnd {C : SmallCat} (P Q : PshObj C) : PshMor (pshProd P Q) Q where
  app _ p := p.2
  nat _ _ := rfl

/-- Equalizer of two parallel presheaf morphisms. -/
def pshEq {C : SmallCat} {P Q : PshObj C} (α β : PshMor P Q) : PshObj C where
  val X := { x : P.val X // α.app X x = β.app X x }
  map f x := ⟨P.map f x.1, by rw [α.nat, β.nat, x.2]⟩
  map_id x := by
    cases x
    simp [P.map_id]
  map_comp g f x := by
    cases x
    simp [P.map_comp]

/-- Canonical inclusion of a presheaf equalizer. -/
def pshEqIncl {C : SmallCat} {P Q : PshObj C} (α β : PshMor P Q) : PshMor (pshEq α β) P where
  app _ x := x.1
  nat _ _ := rfl

/-- A functor from a small category `C` to the presheaf topos `Psh S`. -/
structure DiagFunc (C S : SmallCat) where
  obj : C.Obj → PshObj S
  map : ∀ {X Y}, C.Hom X Y → PshMor (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = pshId (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = pshComp (map g) (map f)

/-- A natural isomorphism between functors `C -> Psh S`. -/
structure DiagNatIso {C S : SmallCat} (F G : DiagFunc C S) where
  app : ∀ X, PshIso (F.obj X) (G.obj X)
  nat : ∀ {X Y} (f : C.Hom X Y),
    pshComp (app Y).hom (F.map f) = pshComp (G.map f) (app X).hom

/-- A functor between presheaf topoi `Psh D -> Psh S`. -/
structure PshFunc (D S : SmallCat) where
  obj : PshObj D → PshObj S
  map : ∀ {P Q}, PshMor P Q → PshMor (obj P) (obj Q)
  map_id : ∀ P, map (pshId P) = pshId (obj P)
  map_comp : ∀ {P Q R} (g : PshMor Q R) (f : PshMor P Q),
    map (pshComp g f) = pshComp (map g) (map f)

/-- A natural isomorphism between functors `Psh D -> Psh S`. -/
structure PshNatIso {D S : SmallCat} (F G : PshFunc D S) where
  app : ∀ P, PshIso (F.obj P) (G.obj P)
  nat : ∀ {P Q} (u : PshMor P Q),
    pshComp (app Q).hom (F.map u) = pshComp (G.map u) (app P).hom

/-- Precomposition of a presheaf functor `Psh D -> Psh S` with `F : C -> Psh D`. -/
def compPshDiag {C D S : SmallCat} (Φ : PshFunc D S) (F : DiagFunc C D) : DiagFunc C S where
  obj X := Φ.obj (F.obj X)
  map f := Φ.map (F.map f)
  map_id X := by rw [F.map_id, Φ.map_id]
  map_comp g f := by rw [F.map_comp, Φ.map_comp]

/-- Precomposition of `F : D -> Psh S` with a small functor `J : C -> D`. -/
def compDiagSmall {C D S : SmallCat} (F : DiagFunc D S) (J : SmallFunctor C D) : DiagFunc C S where
  obj X := F.obj (J.obj X)
  map f := F.map (J.map f)
  map_id X := by rw [J.map_id, F.map_id]
  map_comp g f := by rw [J.map_comp, F.map_comp]

/-- A functor `C -> Psh S` preserves finite limits (terminal, binary products, equalizers). -/
structure DiagPreservesFinLim {C S : SmallCat} (hC : HasFinLim C) (F : DiagFunc C S) where
  termIso : PshIso (F.obj hC.term) (pshTerm S)
  prodIso : ∀ X Y,
    ∃ iso : PshIso (F.obj (hC.prod X Y)) (pshProd (F.obj X) (F.obj Y)),
      ∀ s x, iso.hom.app s x =
        ((F.map (hC.isProd X Y).fst).app s x, (F.map (hC.isProd X Y).snd).app s x)
  eqIso : ∀ {X Y} (f g : C.Hom X Y),
    ∃ iso : PshIso (F.obj (hC.eqObj f g)) (pshEq (F.map f) (F.map g)),
      ∀ s x, (iso.hom.app s x).1 = (F.map (hC.isEq f g).ι).app s x

/-- A functor `Psh D -> Psh S` preserves finite limits. -/
structure PshPreservesFinLim {D S : SmallCat} (Φ : PshFunc D S) where
  termIso : PshIso (Φ.obj (pshTerm D)) (pshTerm S)
  prodIso : ∀ P Q,
    ∃ iso : PshIso (Φ.obj (pshProd P Q)) (pshProd (Φ.obj P) (Φ.obj Q)),
      ∀ s x, iso.hom.app s x =
        ((Φ.map (pshFst P Q)).app s x, (Φ.map (pshSnd P Q)).app s x)
  eqIso : ∀ {P Q} (α β : PshMor P Q),
    ∃ iso : PshIso (Φ.obj (pshEq α β)) (pshEq (Φ.map α) (Φ.map β)),
      ∀ s x, (iso.hom.app s x).1 = (Φ.map (pshEqIncl α β)).app s x

/-- A geometric morphism `Psh S -> Psh D`: an adjoint pair `inv ⊣ dir` whose inverse image
    preserves finite limits. -/
structure GeomMor (S D : SmallCat) where
  inv : PshFunc D S
  dir : PshFunc S D
  adjTo : ∀ {P : PshObj D} {X : PshObj S}, PshMor (inv.obj P) X → PshMor P (dir.obj X)
  adjFrom : ∀ {P : PshObj D} {X : PshObj S}, PshMor P (dir.obj X) → PshMor (inv.obj P) X
  adj_left_inv : ∀ {P X} (f : PshMor (inv.obj P) X), adjFrom (adjTo f) = f
  adj_right_inv : ∀ {P X} (g : PshMor P (dir.obj X)), adjTo (adjFrom g) = g
  adj_nat_left : ∀ {P' P X} (u : PshMor P' P) (f : PshMor (inv.obj P) X),
    adjTo (pshComp f (inv.map u)) = pshComp (adjTo f) u
  adj_nat_right : ∀ {P X X'} (f : PshMor (inv.obj P) X) (v : PshMor X X'),
    adjTo (pshComp v f) = pshComp (dir.map v) (adjTo f)
  inv_finLim : PshPreservesFinLim inv

/-- The representable presheaf `Hom(-, X)` on a small category `D`. -/
def yonedaObj (D : SmallCat) (X : D.Obj) : PshObj D where
  val Y := D.Hom Y X
  map f h := D.comp h f
  map_id h := D.comp_id h
  map_comp g f h := (D.assoc h g f).symm

/-- The Yoneda embedding `D -> Psh D`. -/
def yoneda (D : SmallCat) : DiagFunc D D where
  obj X := yonedaObj D X
  map f := {
    app := fun _ h => D.comp f h
    nat := fun u h => (D.assoc f h u).symm
  }
  map_id X := by
    have h : (fun (Y : D.Obj) (h : D.Hom Y X) => D.comp (D.id X) h) = (fun _ h => h) := by
      funext Y h
      exact D.id_comp h
    exact PshMor.mk.injEq .. |>.mpr h
  map_comp g f := by
    have h : (fun (Y : D.Obj) (h : D.Hom Y _) => D.comp (D.comp g f) h) =
        (fun Y h => D.comp g (D.comp f h)) := by
      funext Y h
      exact D.assoc g f h
    exact PshMor.mk.injEq .. |>.mpr h

/-- A covariant presheaf (copresheaf) on a small category `C`. -/
structure CoPshObj (C : SmallCat) where
  val : C.Obj → Type
  map : ∀ {X Y}, C.Hom X Y → val X → val Y
  map_id : ∀ {X} (x : val X), map (C.id X) x = x
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y) (x : val X),
    map (C.comp g f) x = map g (map f x)

/-- A natural transformation of copresheaves on `C`. -/
structure CoPshMor {C : SmallCat} (P Q : CoPshObj C) where
  app : ∀ X, P.val X → Q.val X
  nat : ∀ {X Y} (f : C.Hom X Y) (x : P.val X),
    app Y (P.map f x) = Q.map f (app X x)

/-- A finite diagram in a small category `C`. -/
structure FinDiag (C : SmallCat) where
  n : Nat
  m : Nat
  src : Fin m → Fin n
  tgt : Fin m → Fin n
  obj : Fin n → C.Obj
  edge : ∀ e : Fin m, C.Hom (obj (src e)) (obj (tgt e))

/-- Generating relation for the colimit copresheaf of representables along a finite diagram. -/
inductive RealizeRel {C : SmallCat} (D : FinDiag C) (X : C.Obj) :
    (Σ v : Fin D.n, C.Hom (D.obj v) X) → (Σ v : Fin D.n, C.Hom (D.obj v) X) → Prop
  | edge (e : Fin D.m) (g : C.Hom (D.obj (D.tgt e)) X) :
      RealizeRel D X ⟨D.src e, C.comp g (D.edge e)⟩ ⟨D.tgt e, g⟩

/-- Realization of a finite diagram as a copresheaf `C -> Type` (its finite limit in `[C, Type]^op`). -/
def realize {C : SmallCat} (D : FinDiag C) : CoPshObj C where
  val X := Quot (RealizeRel D X)
  map f := @Quot.lift _ (RealizeRel D _) _ (fun p => Quot.mk (RealizeRel D _) ⟨p.1, C.comp f p.2⟩) (by
    intro a b h
    cases h with
    | edge e g =>
      change Quot.mk (RealizeRel D _) ⟨D.src e, C.comp f (C.comp g (D.edge e))⟩ =
        Quot.mk (RealizeRel D _) ⟨D.tgt e, C.comp f g⟩
      rw [← C.assoc]
      exact Quot.sound (RealizeRel.edge e (C.comp f g)))
  map_id x := by
    induction x using Quot.ind with
    | _ p =>
      change Quot.mk (RealizeRel D _) ⟨p.1, C.comp (C.id _) p.2⟩ = Quot.mk (RealizeRel D _) p
      rw [C.id_comp]
  map_comp g f x := by
    induction x using Quot.ind with
    | _ p =>
      change Quot.mk (RealizeRel D _) ⟨p.1, C.comp (C.comp g f) p.2⟩ =
        Quot.mk (RealizeRel D _) ⟨p.1, C.comp g (C.comp f p.2)⟩
      rw [C.assoc]

/-- The free finite-limit completion `freeLexCat C` as the small full subcategory of
    `[C, Type]^op` spanned by finite limits of representables. -/
def freeLexCat (C : SmallCat) : SmallCat where
  Obj := FinDiag C
  Hom D₁ D₂ := CoPshMor (realize D₂) (realize D₁)
  id D := {
    app := fun _ x => x
    nat := fun _ _ => rfl
  }
  comp g f := {
    app := fun X x => f.app X (g.app X x)
    nat := fun u x => by rw [g.nat, f.nat]
  }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The 1-vertex, 0-edge finite diagram representing `c : C.Obj`. -/
abbrev repDiag (C : SmallCat) (c : C.Obj) : FinDiag C where
  n := 1
  m := 0
  src := Fin.elim0
  tgt := Fin.elim0
  obj := fun _ => c
  edge := Fin.elim0

/-- Action of `coYoneda` on morphisms at stage `Z`. -/
def coYonedaApp {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) (Z : C.Obj) :
    (realize (repDiag C Y)).val Z → (realize (repDiag C X)).val Z :=
  Quot.lift
    (fun (p : Σ _ : Fin 1, C.Hom Y Z) => Quot.mk (RealizeRel (repDiag C X) Z) ⟨p.1, C.comp p.2 f⟩)
    (fun _ _ h => match h with | RealizeRel.edge e _ => Fin.elim0 e)

/-- The co-Yoneda embedding `C -> freeLexCat C` sending an object to the 1-vertex diagram. -/
def coYoneda (C : SmallCat) : SmallFunctor C (freeLexCat C) where
  obj c := repDiag C c
  map {X Y} f := {
    app := coYonedaApp f
    nat := fun u x => by
      induction x using Quot.ind with
      | _ p =>
        change Quot.mk (RealizeRel (repDiag C X) _) ⟨p.1, C.comp (C.comp u p.2) f⟩ =
          Quot.mk (RealizeRel (repDiag C X) _) ⟨p.1, C.comp u (C.comp p.2 f)⟩
        rw [C.assoc]
  }
  map_id c := by
    have h : coYonedaApp (C.id c) = (fun _ x => x) := by
      funext Z x
      induction x using Quot.ind with
      | _ p =>
        change Quot.mk (RealizeRel (repDiag C c) Z) ⟨p.1, C.comp p.2 (C.id c)⟩ =
          Quot.mk (RealizeRel (repDiag C c) Z) p
        rw [C.comp_id]
    exact CoPshMor.mk.injEq .. |>.mpr h
  map_comp {X Y Z} g f := by
    have h : coYonedaApp (C.comp g f) = (fun W x => coYonedaApp f W (coYonedaApp g W x)) := by
      funext W x
      induction x using Quot.ind with
      | _ p =>
        change Quot.mk (RealizeRel (repDiag C X) W) ⟨p.1, C.comp p.2 (C.comp g f)⟩ =
          Quot.mk (RealizeRel (repDiag C X) W) ⟨p.1, C.comp (C.comp p.2 g) f⟩
        rw [C.assoc]
    exact CoPshMor.mk.injEq .. |>.mpr h

/-- The double Yoneda embedding `C -> Psh (freeLexCat C)`. -/
def doubleYoneda (C : SmallCat) : DiagFunc C (freeLexCat C) :=
  compDiagSmall (yoneda (freeLexCat C)) (coYoneda C)

/-- Canonical extension of a functor `G : C -> Psh S` to `freeLexCat C -> Psh S`. -/
def lexExt {C S : SmallCat} (G : DiagFunc C S) : DiagFunc (freeLexCat C) S where
  obj D := {
    val := fun s => CoPshMor (realize D) {
      val := fun c => (G.obj c).val s
      map := fun f x => (G.map f).app s x
      map_id := fun x => by rw [G.map_id]; rfl
      map_comp := fun g f x => by rw [G.map_comp]; rfl
    }
    map := fun u η => {
      app := fun c z => (G.obj c).map u (η.app c z)
      nat := fun f z => by rw [η.nat]; exact ((G.map f).nat u (η.app _ z)).symm
    }
    map_id := fun η => by
      cases η
      congr
      funext c z
      exact (G.obj c).map_id _
    map_comp := fun v u η => by
      cases η
      congr
      funext c z
      exact (G.obj c).map_comp v u _
  }
  map φ := {
    app := fun _ η => {
      app := fun c z => η.app c (φ.app c z)
      nat := fun f z => by rw [φ.nat, η.nat]
    }
    nat := fun _ _ => rfl
  }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Generating relation for the coend tensor product `P ⊗_D F` at stage `s ∈ S`. -/
inductive TensorRel {D S : SmallCat} (P : PshObj D) (F : DiagFunc D S) (s : S.Obj) :
    (Σ d : D.Obj, P.val d × (F.obj d).val s) → (Σ d : D.Obj, P.val d × (F.obj d).val s) → Prop
  | step {d d' : D.Obj} (f : D.Hom d d') (x : P.val d') (y : (F.obj d).val s) :
      TensorRel P F s ⟨d, P.map f x, y⟩ ⟨d', x, (F.map f).app s y⟩

/-- Action of `diaconescuInv F` on presheaf morphisms at stage `s`. -/
def diaconescuMapApp {D S : SmallCat} (F : DiagFunc D S) {P Q : PshObj D} (α : PshMor P Q)
    (s : S.Obj) : Quot (TensorRel P F s) → Quot (TensorRel Q F s) :=
  @Quot.lift _ (TensorRel P F s) _
    (fun p => Quot.mk (TensorRel Q F s) ⟨p.1, α.app p.1 p.2.1, p.2.2⟩)
    (by
      intro a b h
      cases h with
      | step f x y =>
        change Quot.mk (TensorRel Q F s) ⟨_, α.app _ (P.map f x), y⟩ =
          Quot.mk (TensorRel Q F s) ⟨_, α.app _ x, (F.map f).app s y⟩
        rw [α.nat]
        exact Quot.sound (TensorRel.step f (α.app _ x) y))

/-- Diaconescu's inverse-image extension `Psh D -> Psh S` of `F : D -> Psh S`,
    defined by the coend tensor product `(P ⊗_D F)(s) = (Σ d, P(d) × F(d)(s)) / ~`. -/
def diaconescuInv {D S : SmallCat} (F : DiagFunc D S) : PshFunc D S where
  obj P := {
    val := fun s => Quot (TensorRel P F s)
    map := fun u => @Quot.lift _ (TensorRel P F _) _
      (fun p => Quot.mk (TensorRel P F _) ⟨p.1, p.2.1, (F.obj p.1).map u p.2.2⟩)
      (by
        intro a b h
        cases h with
        | step f x y =>
          change Quot.mk (TensorRel P F _) ⟨_, P.map f x, (F.obj _).map u y⟩ =
            Quot.mk (TensorRel P F _) ⟨_, x, (F.obj _).map u ((F.map f).app _ y)⟩
          rw [← (F.map f).nat]
          exact Quot.sound (TensorRel.step f x ((F.obj _).map u y)))
    map_id := fun z => by
      induction z using Quot.ind with
      | _ p =>
        change Quot.mk (TensorRel P F _) ⟨p.1, p.2.1, (F.obj p.1).map (S.id _) p.2.2⟩ =
          Quot.mk (TensorRel P F _) p
        rw [(F.obj p.1).map_id]
    map_comp := fun v u z => by
      induction z using Quot.ind with
      | _ p =>
        change Quot.mk (TensorRel P F _) ⟨p.1, p.2.1, (F.obj p.1).map (S.comp v u) p.2.2⟩ =
          Quot.mk (TensorRel P F _) ⟨p.1, p.2.1, (F.obj p.1).map u ((F.obj p.1).map v p.2.2)⟩
        rw [(F.obj p.1).map_comp]
  }
  map {P Q} α := {
    app := diaconescuMapApp F α
    nat := fun _ z => by
      induction z using Quot.ind with
      | _ p => rfl
  }
  map_id P := by
    have h : diaconescuMapApp F (pshId P) = (fun _ z => z) := by
      funext s z
      induction z using Quot.ind with
      | _ p => rfl
    exact PshMor.mk.injEq .. |>.mpr h
  map_comp {P Q R} β α := by
    have h : diaconescuMapApp F (pshComp β α) =
        (fun s z => diaconescuMapApp F β s (diaconescuMapApp F α s z)) := by
      funext s z
      induction z using Quot.ind with
      | _ p => rfl
    exact PshMor.mk.injEq .. |>.mpr h

/-- Main theorem for MO 477553:
    (1) Non-existence of right pseudoadjoints to topos forgetful functors into `Cat`.
    (2) Universal property of the free finite-limit completion `freeLexCat C` via co-Yoneda.
    (3) Diaconescu's theorem for small lex categories and presheaf topoi.
    (4) Partial left pseudoadjoint `C ↦ Psh (freeLexCat C)` to the inverse-image forgetful
        pseudofunctor via the double Yoneda embedding. -/
theorem main :
    -- (1) No forgetful pseudofunctor from topoi (whose underlying categories each have a
    --     terminal object) into `Cat` admits a right pseudoadjoint.
    (∀ (T : Type 1) (Hom : T → T → Type 1) (idT : ∀ E, Hom E E)
       (UObj : T → Type 1) (hasTerm : ∀ E, UObj E)
       (R : SmallCat → T),
       (∀ (E : T) (C : SmallCat), Hom E (R C) → (UObj E → C.Obj)) → False) ∧
    -- (2) Free finite-limit completion `freeLexCat C` in `[C, Type]^op`:
    --     `coYoneda C` is fully faithful, `freeLexCat C` has all finite limits, and
    --     every `G : C -> Psh S` extends uniquely (up to natural isomorphism) to a
    --     finite-limit-preserving functor `freeLexCat C -> Psh S`.
    (∀ (C : SmallCat),
       (∀ X Y : C.Obj,
          ∃ inv : (freeLexCat C).Hom ((coYoneda C).obj X) ((coYoneda C).obj Y) → C.Hom X Y,
            (∀ f, inv ((coYoneda C).map f) = f) ∧
            (∀ g, (coYoneda C).map (inv g) = g)) ∧
       ∃ hLex : HasFinLim (freeLexCat C),
         ∀ (S : SmallCat) (G : DiagFunc C S),
           Nonempty (DiagPreservesFinLim hLex (lexExt G)) ∧
           Nonempty (DiagNatIso (compDiagSmall (lexExt G) (coYoneda C)) G) ∧
           (∀ (K : DiagFunc (freeLexCat C) S),
              DiagPreservesFinLim hLex K →
              DiagNatIso (compDiagSmall K (coYoneda C)) G →
              Nonempty (DiagNatIso K (lexExt G)))) ∧
    -- (3) Diaconescu's theorem: for any small lex category `D`, `yoneda D` is fully faithful
    --     and lex; every lex functor `F : D -> Psh S` extends to a geometric morphism
    --     `Psh S -> Psh D` with inverse image `diaconescuInv F`; and conversely every
    --     geometric morphism `g : Psh S -> Psh D` restricts to a lex functor `g.inv ∘ yoneda D`
    --     and is recovered up to natural isomorphism as `diaconescuInv (g.inv ∘ yoneda D)`.
    (∀ (D : SmallCat) (hD : HasFinLim D),
       (∀ X Y : D.Obj,
          ∃ inv : PshMor ((yoneda D).obj X) ((yoneda D).obj Y) → D.Hom X Y,
            (∀ f, inv ((yoneda D).map f) = f) ∧
            (∀ g, (yoneda D).map (inv g) = g)) ∧
       Nonempty (DiagPreservesFinLim hD (yoneda D)) ∧
       (∀ (S : SmallCat) (F : DiagFunc D S),
          DiagPreservesFinLim hD F →
          ∃ g : GeomMor S D,
            g.inv = diaconescuInv F ∧
            Nonempty (DiagNatIso (compPshDiag g.inv (yoneda D)) F)) ∧
       (∀ (S : SmallCat) (g : GeomMor S D),
          Nonempty (DiagPreservesFinLim hD (compPshDiag g.inv (yoneda D))) ∧
          Nonempty (PshNatIso g.inv (diaconescuInv (compPshDiag g.inv (yoneda D)))))) ∧
    -- (4) Partial left pseudoadjoint `C ↦ Psh (freeLexCat C)` via double Yoneda:
    --     every functor `G : C -> Psh S` factors through `doubleYoneda C` along a geometric
    --     morphism `Psh S -> Psh (freeLexCat C)`, uniquely up to natural isomorphism.
    (∀ (C S : SmallCat) (G : DiagFunc C S),
       (∃ g : GeomMor S (freeLexCat C),
          Nonempty (DiagNatIso (compPshDiag g.inv (doubleYoneda C)) G)) ∧
       (∀ (g₁ g₂ : GeomMor S (freeLexCat C)),
          DiagNatIso (compPshDiag g₁.inv (doubleYoneda C)) G →
          DiagNatIso (compPshDiag g₂.inv (doubleYoneda C)) G →
          Nonempty (PshNatIso g₁.inv g₂.inv))) := by
  sorry

end OMA.S_mo_477553
