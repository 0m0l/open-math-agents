import Mathlib

open scoped unitInterval Topology

noncomputable section

namespace OMA.S_mo_343201

/-- A pointed topological space. -/
structure PTop where
  carrier : Type
  [top : TopologicalSpace carrier]
  pt : carrier

instance instTopPTop (X : PTop) : TopologicalSpace X.carrier := X.top

/-- A basepoint-preserving continuous map between pointed topological spaces. -/
structure PMap (X Y : PTop) where
  toFun : X.carrier → Y.carrier
  continuous_toFun : Continuous toFun
  map_pt : toFun X.pt = Y.pt

/-- Underlying unpointed continuous map of a pointed continuous map. -/
def PMap.toContinuousMap {X Y : PTop} (f : PMap X Y) : C(X.carrier, Y.carrier) :=
  ⟨f.toFun, f.continuous_toFun⟩

/-- Compact-open topology on pointed continuous maps, induced from `C(X.carrier, Y.carrier)`. -/
instance instTopPMap (X Y : PTop) : TopologicalSpace (PMap X Y) :=
  TopologicalSpace.induced PMap.toContinuousMap ContinuousMap.compactOpen

/-- Identity pointed continuous map. -/
def PMap.id (X : PTop) : PMap X X :=
  ⟨_root_.id, continuous_id, rfl⟩

/-- Composition of pointed continuous maps. -/
def PMap.comp {X Y Z : PTop} (g : PMap Y Z) (f : PMap X Y) : PMap X Z :=
  ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    (congrArg g.toFun f.map_pt).trans g.map_pt⟩

/-- Constant pointed map to the basepoint. -/
def PMap.constPt (X Y : PTop) : PMap X Y :=
  ⟨fun _ => Y.pt, continuous_const, rfl⟩

/-- Generating relation for the smash product `X ∧ Y`. -/
inductive smashRel (X Y : PTop) : X.carrier × Y.carrier → X.carrier × Y.carrier → Prop
  | left (x : X.carrier) : smashRel X Y (x, Y.pt) (X.pt, Y.pt)
  | right (y : Y.carrier) : smashRel X Y (X.pt, y) (X.pt, Y.pt)

/-- Setoid defining the smash product `X ∧ Y`. -/
def smashSetoid (X Y : PTop) : Setoid (X.carrier × Y.carrier) :=
  Relation.EqvGen.setoid (smashRel X Y)

/-- Smash product `X ∧ Y` of pointed topological spaces, with the quotient topology. -/
def smash (X Y : PTop) : PTop where
  carrier := Quotient (smashSetoid X Y)
  top := inferInstance
  pt := Quotient.mk (smashSetoid X Y) (X.pt, Y.pt)

/-- Quotient projection into the smash product `X ∧ Y`. -/
def smashMk (X Y : PTop) (x : X.carrier) (y : Y.carrier) : (smash X Y).carrier :=
  Quotient.mk (smashSetoid X Y) (x, y)

/-- Smash product of two pointed continuous maps. -/
def smashMap {X X' Y Y' : PTop} (f : PMap X X') (g : PMap Y Y') :
    PMap (smash X Y) (smash X' Y') :=
  let raw : X.carrier × Y.carrier → (smash X' Y').carrier :=
    fun p => smashMk X' Y' (f.toFun p.1) (g.toFun p.2)
  let hraw : ∀ a b, (smashSetoid X Y).r a b → raw a = raw b := fun _ _ h =>
    Relation.EqvGen.rec
      (fun _ _ hr => match hr with
        | .left x =>
          (congrArg (smashMk X' Y' (f.toFun x)) g.map_pt).trans
            ((Quotient.sound (Relation.EqvGen.rel _ _ (smashRel.left (f.toFun x)))).trans
              ((congrArg (fun a => smashMk X' Y' a Y'.pt) f.map_pt.symm).trans
                (congrArg (smashMk X' Y' (f.toFun X.pt)) g.map_pt.symm)))
        | .right y =>
          (congrArg (fun a => smashMk X' Y' a (g.toFun y)) f.map_pt).trans
            ((Quotient.sound (Relation.EqvGen.rel _ _ (smashRel.right (g.toFun y)))).trans
              ((congrArg (fun a => smashMk X' Y' a Y'.pt) f.map_pt.symm).trans
                (congrArg (smashMk X' Y' (f.toFun X.pt)) g.map_pt.symm))))
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h
  ⟨Quotient.lift raw hraw,
    Continuous.quotient_lift (f := raw)
      (continuous_quotient_mk'.comp
        ((f.continuous_toFun.comp continuous_fst).prodMk (g.continuous_toFun.comp continuous_snd)))
      hraw,
    (congrArg (fun a => smashMk X' Y' a (g.toFun Y.pt)) f.map_pt).trans
      (congrArg (smashMk X' Y' X'.pt) g.map_pt)⟩

/-- Slice map `X → X ∧ Y`, `x ↦ x ∧ y`. -/
def smashRightSlice (X Y : PTop) (y : Y.carrier) : PMap X (smash X Y) where
  toFun x := smashMk X Y x y
  continuous_toFun := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  map_pt := Quotient.sound (Relation.EqvGen.rel _ _ (smashRel.right y))

/-- The pointed circle `S¹` with basepoint `1 : Circle`. -/
def S1 : PTop where
  carrier := Circle
  top := inferInstance
  pt := (1 : Circle)

instance instLocallyCompactS1 : LocallyCompactSpace S1.carrier :=
  inferInstanceAs (LocallyCompactSpace Circle)

/-- Auxiliary inner map `(A ∧ B) → (A ∧ S¹) ∧ B` for fixed `t : S¹`. -/
def smashSwapInner (A B : PTop) (t : S1.carrier) :
    (smash A B).carrier → (smash (smash A S1) B).carrier :=
  let raw : A.carrier × B.carrier → (smash (smash A S1) B).carrier :=
    fun p => smashMk (smash A S1) B (smashMk A S1 p.1 t) p.2
  Quotient.lift raw fun _ _ h =>
    Relation.EqvGen.rec
      (fun _ _ hr => match hr with
        | .left a =>
          (Quotient.sound (s := smashSetoid (smash A S1) B)
            (Relation.EqvGen.rel _ _ (smashRel.left (smashMk A S1 a t)))).trans
            (Quotient.sound (s := smashSetoid (smash A S1) B)
              (Relation.EqvGen.rel _ _ (smashRel.left (smashMk A S1 A.pt t)))).symm
        | .right b =>
          (congrArg (fun u => smashMk (smash A S1) B u b)
            (Quotient.sound (s := smashSetoid A S1)
              (Relation.EqvGen.rel (A.pt, t) (A.pt, S1.pt) (smashRel.right t)))).trans
            ((Quotient.sound (s := smashSetoid (smash A S1) B)
              (Relation.EqvGen.rel _ _ (smashRel.right b))).trans
              ((Quotient.sound (s := smashSetoid (smash A S1) B)
                (Relation.EqvGen.rel _ _
                  (smashRel.left (smashMk A S1 A.pt t)))).symm)))
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h

/-- Canonical swap map `(A ∧ B) ∧ S¹ → (A ∧ S¹) ∧ B`. -/
def smashAssocSwap (A B : PTop) : PMap (smash (smash A B) S1) (smash (smash A S1) B) :=
  let raw : (smash A B).carrier × S1.carrier → (smash (smash A S1) B).carrier :=
    fun p => smashSwapInner A B p.2 p.1
  let hraw : ∀ a b, (smashSetoid (smash A B) S1).r a b → raw a = raw b := fun _ _ h =>
    Relation.EqvGen.rec
      (fun _ _ hr => match hr with
        | .left q => Quotient.inductionOn q fun ab =>
            (congrArg (fun u => smashMk (smash A S1) B u ab.2)
              (Quotient.sound (s := smashSetoid A S1)
                (Relation.EqvGen.rel _ _ (smashRel.left ab.1)))).trans
              (Quotient.sound (s := smashSetoid (smash A S1) B)
                (Relation.EqvGen.rel _ _ (smashRel.right ab.2)))
        | .right t =>
            congrArg (fun u => smashMk (smash A S1) B u B.pt)
              (Quotient.sound (s := smashSetoid A S1)
                (Relation.EqvGen.rel (A.pt, t) (A.pt, S1.pt) (smashRel.right t))))
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h
  ⟨Quotient.lift raw hraw,
    Continuous.quotient_lift (f := raw)
      (Topology.IsQuotientMap.continuous_lift_prod_left
        (isQuotientMap_quotient_mk' (s := smashSetoid A B))
        (g := raw)
        (continuous_quotient_mk'.comp
          ((continuous_quotient_mk'.comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst))))
      hraw,
    rfl⟩

/-- A reduced continuous functor `T : Top_* → Top_*`. -/
structure ContinuousFunctor where
  obj : PTop → PTop
  map : ∀ {X Y : PTop}, PMap X Y → PMap (obj X) (obj Y)
  map_id : ∀ (X : PTop), map (PMap.id X) = PMap.id (obj X)
  map_comp : ∀ {X Y Z : PTop} (g : PMap Y Z) (f : PMap X Y),
    map (g.comp f) = (map g).comp (map f)
  map_constPt : ∀ (X Y : PTop), map (PMap.constPt X Y) = PMap.constPt (obj X) (obj Y)
  continuous_param : ∀ {A : Type} [TopologicalSpace A] {X Y : PTop} (H : A → PMap X Y),
    Continuous (fun p : A × X.carrier => (H p.1).toFun p.2) →
    Continuous (fun p : A × (obj X).carrier => (map (H p.1)).toFun p.2)
  continuous_map : ∀ (X Y : PTop) [T2Space X.carrier],
    Continuous (fun f : PMap X Y => map f)

/-- The canonical assembly map `α_{X,Y} : (TX) ∧ Y → T(X ∧ Y)` adjoint to
`Y → (X ∧ Y)^X → T(X ∧ Y)^{TX}`. -/
def ContinuousFunctor.alpha (T : ContinuousFunctor) (X Y : PTop) :
    PMap (smash (T.obj X) Y) (T.obj (smash X Y)) :=
  let raw : (T.obj X).carrier × Y.carrier → (T.obj (smash X Y)).carrier :=
    fun p => (T.map (smashRightSlice X Y p.2)).toFun p.1
  let hSlicePt : smashRightSlice X Y Y.pt = PMap.constPt X (smash X Y) :=
    ((fun a b => match a, b with
      | ⟨f, cf, mf⟩, ⟨g, cg, mg⟩ => fun (h : f = g) =>
        @Eq.rec _ f (fun g _ => ∀ cg mg, PMap.mk f cf mf = PMap.mk g cg mg)
          (fun _ _ => rfl) g h cg mg) :
      ∀ (a b : PMap X (smash X Y)), a.toFun = b.toFun → a = b)
      (smashRightSlice X Y Y.pt) (PMap.constPt X (smash X Y))
      (funext fun x => Quotient.sound (s := smashSetoid X Y)
        (Relation.EqvGen.rel _ _ (smashRel.left x)))
  let hraw : ∀ a b, (smashSetoid (T.obj X) Y).r a b → raw a = raw b := fun _ _ h =>
    Relation.EqvGen.rec
      (fun _ _ hr => match hr with
        | .left z =>
          (congrFun (congrArg PMap.toFun
            ((congrArg T.map hSlicePt).trans (T.map_constPt X (smash X Y)))) z).trans
            (T.map (smashRightSlice X Y Y.pt)).map_pt.symm
        | .right y =>
          (T.map (smashRightSlice X Y y)).map_pt.trans
            (T.map (smashRightSlice X Y Y.pt)).map_pt.symm)
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h
  ⟨Quotient.lift raw hraw,
    Continuous.quotient_lift (f := raw)
      ((T.continuous_param (smashRightSlice X Y)
        (continuous_quotient_mk'.comp (continuous_snd.prodMk continuous_fst))).comp
        continuous_swap)
      hraw,
    (T.map (smashRightSlice X Y Y.pt)).map_pt⟩

/-- A sequential spectrum `E` with structure maps `σ_n : E_n ∧ S¹ → E_{n+1}`. -/
structure Spectrum where
  space : ℕ → PTop
  structMap : ∀ n : ℕ, PMap (smash (space n) S1) (space (n + 1))

/-- A morphism of spectra. -/
structure SpectrumMap (E F : Spectrum) where
  level : ∀ n : ℕ, PMap (E.space n) (F.space n)
  comm : ∀ n : ℕ, (level (n + 1)).comp (E.structMap n) =
    (F.structMap n).comp (smashMap (level n) (PMap.id S1))

/-- The spectrum `TE` obtained by applying a continuous functor `T` levelwise to `E`. -/
def applyFunctor (T : ContinuousFunctor) (E : Spectrum) : Spectrum where
  space n := T.obj (E.space n)
  structMap n := (T.map (E.structMap n)).comp (T.alpha (E.space n) S1)

/-- Functoriality of `applyFunctor T` on morphisms of spectra. -/
def applyFunctorMap (T : ContinuousFunctor) {E F : Spectrum} (φ : SpectrumMap E F) :
    SpectrumMap (applyFunctor T E) (applyFunctor T F) where
  level n := T.map (φ.level n)
  comm n :=
    let L := (T.map (φ.level (n + 1))).comp ((applyFunctor T E).structMap n)
    let R := ((applyFunctor T F).structMap n).comp (smashMap (T.map (φ.level n)) (PMap.id S1))
    let hfun : L.toFun = R.toFun := funext fun q => Quotient.inductionOn q fun p =>
      match p with
      | (z, t) =>
        let lhs_step :
            (T.map (φ.level (n + 1))).toFun
              ((T.map (E.structMap n)).toFun ((T.map (smashRightSlice (E.space n) S1 t)).toFun z))
            = (T.map (((φ.level (n + 1)).comp (E.structMap n)).comp
                (smashRightSlice (E.space n) S1 t))).toFun z :=
          (congrFun (congrArg PMap.toFun (T.map_comp _ _).symm) _).trans
            (congrFun (congrArg PMap.toFun (T.map_comp _ _).symm) z)
        let A1 := ((F.structMap n).comp (smashMap (φ.level n) (PMap.id S1))).comp
            (smashRightSlice (E.space n) S1 t)
        let A2 := ((F.structMap n).comp (smashRightSlice (F.space n) S1 t)).comp (φ.level n)
        let hA : A1 = A2 :=
          ((fun a b => match a, b with
            | ⟨f, cf, mf⟩, ⟨g, cg, mg⟩ => fun (h : f = g) =>
              @Eq.rec _ f (fun g _ => ∀ cg mg, PMap.mk f cf mf = PMap.mk g cg mg)
                (fun _ _ => rfl) g h cg mg) :
            ∀ (a b : PMap (E.space n) (F.space (n + 1))), a.toFun = b.toFun → a = b)
            A1 A2 rfl
        let mid_eq :
            ((φ.level (n + 1)).comp (E.structMap n)).comp (smashRightSlice (E.space n) S1 t) = A2 :=
          (congrArg (fun u => u.comp (smashRightSlice (E.space n) S1 t)) (φ.comm n)).trans hA
        let rhs_step :
            (T.map A2).toFun z =
            (T.map (F.structMap n)).toFun
              ((T.map (smashRightSlice (F.space n) S1 t)).toFun ((T.map (φ.level n)).toFun z)) :=
          (congrFun (congrArg PMap.toFun (T.map_comp _ _)) z).trans
            (congrFun (congrArg PMap.toFun (T.map_comp _ _)) _)
        lhs_step.trans ((congrFun (congrArg (fun u => (T.map u).toFun) mid_eq) z).trans rhs_step)
    ((fun a b => match a, b with
      | ⟨f, cf, mf⟩, ⟨g, cg, mg⟩ => fun (h : f = g) =>
        @Eq.rec _ f (fun g _ => ∀ cg mg, PMap.mk f cf mf = PMap.mk g cg mg)
          (fun _ _ => rfl) g h cg mg) :
      ∀ (a b : PMap (smash (T.obj (E.space n)) S1) (T.obj (F.space (n + 1)))),
        a.toFun = b.toFun → a = b)
      L R hfun

/-- The spectrum `E ∧ X` obtained by smashing a spectrum `E` with a pointed space `X`. -/
def smashSpace (E : Spectrum) (X : PTop) : Spectrum where
  space n := smash (E.space n) X
  structMap n := (smashMap (E.structMap n) (PMap.id X)).comp (smashAssocSwap (E.space n) X)

/-- Functoriality of `smashSpace E` in the pointed space `X`. -/
def smashSpaceMap (E : Spectrum) {X Y : PTop} (f : PMap X Y) :
    SpectrumMap (smashSpace E X) (smashSpace E Y) where
  level n := smashMap (PMap.id (E.space n)) f
  comm n :=
    let L := (smashMap (PMap.id (E.space (n + 1))) f).comp ((smashSpace E X).structMap n)
    let R := ((smashSpace E Y).structMap n).comp
      (smashMap (smashMap (PMap.id (E.space n)) f) (PMap.id S1))
    let hfun : L.toFun = R.toFun := funext fun q => Quotient.inductionOn q fun p =>
      match p with
      | (q1, _) => Quotient.inductionOn q1 fun ab =>
          match ab with
          | (_, _) => rfl
    ((fun a b => match a, b with
      | ⟨u, cu, mu⟩, ⟨v, cv, mv⟩ => fun (h : u = v) =>
        @Eq.rec _ u (fun v _ => ∀ cv mv, PMap.mk u cu mu = PMap.mk v cv mv)
          (fun _ _ => rfl) v h cv mv) :
      ∀ (a b : PMap (smash (smash (E.space n) X) S1) (smash (E.space (n + 1)) Y)),
        a.toFun = b.toFun → a = b)
      L R hfun

/-- The canonical assembly morphism of spectra `(TE) ∧ X → T(E ∧ X)`. -/
def assemblyMap (T : ContinuousFunctor) (E : Spectrum) (X : PTop) :
    SpectrumMap (smashSpace (applyFunctor T E) X) (applyFunctor T (smashSpace E X)) where
  level n := T.alpha (E.space n) X
  comm n :=
    let L := (T.alpha (E.space (n + 1)) X).comp ((smashSpace (applyFunctor T E) X).structMap n)
    let R := ((applyFunctor T (smashSpace E X)).structMap n).comp
      (smashMap (T.alpha (E.space n) X) (PMap.id S1))
    let hfun : L.toFun = R.toFun := funext fun q => Quotient.inductionOn q fun p =>
      match p with
      | (q1, t) => Quotient.inductionOn q1 fun zx =>
          match zx with
          | (z, x) =>
            let lhs_step :
                (T.map (smashRightSlice (E.space (n + 1)) X x)).toFun
                  ((T.map (E.structMap n)).toFun
                    ((T.map (smashRightSlice (E.space n) S1 t)).toFun z)) =
                (T.map (((smashRightSlice (E.space (n + 1)) X x).comp (E.structMap n)).comp
                  (smashRightSlice (E.space n) S1 t))).toFun z :=
              (congrFun (congrArg PMap.toFun (T.map_comp _ _).symm) _).trans
                (congrFun (congrArg PMap.toFun (T.map_comp _ _).symm) z)
            let B1 := ((smashRightSlice (E.space (n + 1)) X x).comp (E.structMap n)).comp
              (smashRightSlice (E.space n) S1 t)
            let B2 := (((smashSpace E X).structMap n).comp
              (smashRightSlice (smash (E.space n) X) S1 t)).comp
              (smashRightSlice (E.space n) X x)
            let mid_eq : B1 = B2 :=
              ((fun a b => match a, b with
                | ⟨u, cu, mu⟩, ⟨v, cv, mv⟩ => fun (h : u = v) =>
                  @Eq.rec _ u (fun v _ => ∀ cv mv, PMap.mk u cu mu = PMap.mk v cv mv)
                    (fun _ _ => rfl) v h cv mv) :
                ∀ (a b : PMap (E.space n) (smash (E.space (n + 1)) X)),
                  a.toFun = b.toFun → a = b)
                B1 B2 rfl
            let rhs_step :
                (T.map B2).toFun z =
                (T.map ((smashSpace E X).structMap n)).toFun
                  ((T.map (smashRightSlice (smash (E.space n) X) S1 t)).toFun
                    ((T.map (smashRightSlice (E.space n) X x)).toFun z)) :=
              (congrFun (congrArg PMap.toFun (T.map_comp _ _)) z).trans
                (congrFun (congrArg PMap.toFun (T.map_comp _ _)) _)
            lhs_step.trans
              ((congrFun (congrArg (fun u => (T.map u).toFun) mid_eq) z).trans rhs_step)
    ((fun a b => match a, b with
      | ⟨u, cu, mu⟩, ⟨v, cv, mv⟩ => fun (h : u = v) =>
        @Eq.rec _ u (fun v _ => ∀ cv mv, PMap.mk u cu mu = PMap.mk v cv mv)
          (fun _ _ => rfl) v h cv mv) :
      ∀ (a b : PMap (smash (smash (T.obj (E.space n)) X) S1) (T.obj (smash (E.space (n + 1)) X))),
        a.toFun = b.toFun → a = b)
      L R hfun

/-- Postcomposition of a generalized loop with a pointed continuous map. -/
def genLoopMap {X Y : PTop} (φ : PMap X Y) (m : ℕ)
    (f : GenLoop (Fin m) X.carrier X.pt) : GenLoop (Fin m) Y.carrier Y.pt :=
  ⟨φ.toContinuousMap.comp f.1,
    fun y hy => (congrArg φ.toFun (f.2 y hy)).trans φ.map_pt⟩

/-- Induced map on homotopy groups `π_m`. -/
def homotopyGroupMap {X Y : PTop} (φ : PMap X Y) (m : ℕ) :
    HomotopyGroup (Fin m) X.carrier X.pt → HomotopyGroup (Fin m) Y.carrier Y.pt :=
  Quotient.lift (fun f => Quotient.mk (GenLoop.Homotopic.setoid (Fin m) Y.pt) (genLoopMap φ m f))
    fun f g (h : GenLoop.Homotopic f g) => Quotient.sound (h.map
      fun (H : f.1.HomotopyRel g.1 (Cube.boundary (Fin m))) =>
        ⟨⟨⟨fun p => φ.toFun (H.toContinuousMap p),
            φ.continuous_toFun.comp H.toContinuousMap.continuous⟩,
          fun x => congrArg φ.toFun (H.map_zero_left x),
          fun x => congrArg φ.toFun (H.map_one_left x)⟩,
          fun t x hx => congrArg φ.toFun (H.prop' t x hx)⟩)

/-- One-step stabilization on generalized loops using `E.structMap n : E_n ∧ S¹ → E_{n+1}`. -/
def stabLoop (E : Spectrum) (n m : ℕ)
    (f : GenLoop (Fin m) (E.space n).carrier (E.space n).pt) :
    GenLoop (Fin (m + 1)) (E.space (n + 1)).carrier (E.space (n + 1)).pt :=
  ⟨⟨fun x => (E.structMap n).toFun
      (smashMk (E.space n) S1 (f (Fin.init x))
        (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)))),
    (E.structMap n).continuous_toFun.comp (continuous_quotient_mk'.comp
      ((f.1.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
        (Circle.exp.continuous.comp
          (continuous_const.mul (continuous_subtype_val.comp (continuous_apply (Fin.last m)))))))⟩,
    fun x hx => match hx with
      | ⟨i, hi⟩ => Fin.lastCases
          (fun hlast =>
            let hcirc : Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)) = S1.pt :=
              Or.elim hlast
                (fun h0 =>
                  (congrArg (fun r : ℝ => Circle.exp (2 * Real.pi * r))
                    (congrArg Subtype.val h0)).trans
                    ((congrArg Circle.exp (mul_zero (2 * Real.pi))).trans Circle.exp_zero))
                (fun h1 =>
                  (congrArg (fun r : ℝ => Circle.exp (2 * Real.pi * r))
                    (congrArg Subtype.val h1)).trans
                    ((congrArg Circle.exp (mul_one (2 * Real.pi))).trans Circle.exp_two_pi))
            (congrArg (fun c : Circle => (E.structMap n).toFun
              (smashMk (E.space n) S1 (f (Fin.init x)) c)) hcirc).trans
              ((congrArg (E.structMap n).toFun
                (Quotient.sound (s := smashSetoid (E.space n) S1)
                  (Relation.EqvGen.rel _ _ (smashRel.left (f (Fin.init x)))))).trans
                (E.structMap n).map_pt))
          (fun j hj =>
            let c : S1.carrier := Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ))
            (congrArg (fun a => (E.structMap n).toFun (smashMk (E.space n) S1 a c))
              (f.2 (Fin.init x) ⟨j, hj⟩)).trans
              ((congrArg (E.structMap n).toFun
                (Quotient.sound (s := smashSetoid (E.space n) S1)
                  (Relation.EqvGen.rel ((E.space n).pt, c) ((E.space n).pt, S1.pt)
                    (smashRel.right c)))).trans
                (E.structMap n).map_pt))
          i hi⟩

/-- One-step stabilization map `π_m(E_n) → π_{m+1}(E_{n+1})`. -/
def stabMap (E : Spectrum) (n m : ℕ) :
    HomotopyGroup (Fin m) (E.space n).carrier (E.space n).pt →
    HomotopyGroup (Fin (m + 1)) (E.space (n + 1)).carrier (E.space (n + 1)).pt :=
  Quotient.lift
    (fun f => Quotient.mk (GenLoop.Homotopic.setoid (Fin (m + 1)) (E.space (n + 1)).pt)
      (stabLoop E n m f))
    fun f g (h : GenLoop.Homotopic f g) => Quotient.sound (h.map
      fun (H : f.1.HomotopyRel g.1 (Cube.boundary (Fin m))) =>
        ⟨⟨⟨fun p => (E.structMap n).toFun
            (smashMk (E.space n) S1 (H.toContinuousMap (p.1, Fin.init p.2))
              (Circle.exp (2 * Real.pi * (p.2 (Fin.last m) : ℝ)))),
          (E.structMap n).continuous_toFun.comp (continuous_quotient_mk'.comp
            ((H.toContinuousMap.continuous.comp (continuous_fst.prodMk
              (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd))).prodMk
              (Circle.exp.continuous.comp (continuous_const.mul
                (continuous_subtype_val.comp ((continuous_apply (Fin.last m)).comp
                  continuous_snd))))))⟩,
          fun x => congrArg (fun a => (E.structMap n).toFun
            (smashMk (E.space n) S1 a (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)))))
            (H.map_zero_left (Fin.init x)),
          fun x => congrArg (fun a => (E.structMap n).toFun
            (smashMk (E.space n) S1 a (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)))))
            (H.map_one_left (Fin.init x))⟩,
          fun t x hx => match hx with
            | ⟨i, hi⟩ => Fin.lastCases
                (fun hlast =>
                  let hcirc : Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)) = S1.pt :=
                    Or.elim hlast
                      (fun h0 =>
                        (congrArg (fun r : ℝ => Circle.exp (2 * Real.pi * r))
                          (congrArg Subtype.val h0)).trans
                          ((congrArg Circle.exp (mul_zero (2 * Real.pi))).trans Circle.exp_zero))
                      (fun h1 =>
                        (congrArg (fun r : ℝ => Circle.exp (2 * Real.pi * r))
                          (congrArg Subtype.val h1)).trans
                          ((congrArg Circle.exp (mul_one (2 * Real.pi))).trans Circle.exp_two_pi))
                  let s1 : (E.structMap n).toFun
                      (smashMk (E.space n) S1 (H.toContinuousMap (t, Fin.init x))
                        (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)))) =
                      (E.structMap n).toFun (smash (E.space n) S1).pt :=
                    (congrArg (fun c : Circle => (E.structMap n).toFun
                      (smashMk (E.space n) S1 (H.toContinuousMap (t, Fin.init x)) c)) hcirc).trans
                      (congrArg (E.structMap n).toFun
                        (Quotient.sound (s := smashSetoid (E.space n) S1)
                          (Relation.EqvGen.rel _ _
                            (smashRel.left (H.toContinuousMap (t, Fin.init x))))))
                  let s2 : (E.structMap n).toFun
                      (smashMk (E.space n) S1 (f (Fin.init x))
                        (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)))) =
                      (E.structMap n).toFun (smash (E.space n) S1).pt :=
                    (congrArg (fun c : Circle => (E.structMap n).toFun
                      (smashMk (E.space n) S1 (f (Fin.init x)) c)) hcirc).trans
                      (congrArg (E.structMap n).toFun
                        (Quotient.sound (s := smashSetoid (E.space n) S1)
                          (Relation.EqvGen.rel _ _
                            (smashRel.left (f (Fin.init x))))))
                  s1.trans s2.symm)
                (fun j hj =>
                  congrArg (fun a => (E.structMap n).toFun
                    (smashMk (E.space n) S1 a (Circle.exp (2 * Real.pi * (x (Fin.last m) : ℝ)))))
                    (H.prop' t (Fin.init x) ⟨j, hj⟩))
                i hi⟩)

/-- A representative of a class in the `k`-th stable homotopy group `π_k(E)`. -/
structure PiRep (E : Spectrum) (k : ℤ) where
  n : ℕ
  m : ℕ
  hnm : (m : ℤ) = (n : ℤ) + k
  cls : HomotopyGroup (Fin m) (E.space n).carrier (E.space n).pt

/-- Generating relation for the colimit defining `π_k(E) = colim_n π_{n+k}(E_n)`. -/
inductive stablePiRel (E : Spectrum) (k : ℤ) : PiRep E k → PiRep E k → Prop
  | step (r : PiRep E k) (h' : ((r.m + 1 : ℕ) : ℤ) = ((r.n + 1 : ℕ) : ℤ) + k) :
      stablePiRel E k r ⟨r.n + 1, r.m + 1, h', stabMap E r.n r.m r.cls⟩

/-- Setoid defining `π_k(E)`. -/
def stablePiSetoid (E : Spectrum) (k : ℤ) : Setoid (PiRep E k) :=
  Relation.EqvGen.setoid (stablePiRel E k)

/-- The `k`-th stable homotopy group `π_k(E) = colim_n π_{n+k}(E_n)`. -/
def stablePi (E : Spectrum) (k : ℤ) : Type :=
  Quotient (stablePiSetoid E k)

/-- The basepoint (zero) element of `π_k(E)`. -/
def stablePiZero (E : Spectrum) (k : ℤ) : stablePi E k :=
  Quotient.mk (stablePiSetoid E k)
    ⟨(-k).toNat, k.toNat,
      sub_eq_iff_eq_add'.mp (Int.toNat_sub_toNat_neg k),
      Quotient.mk (GenLoop.Homotopic.setoid (Fin k.toNat) (E.space (-k).toNat).pt) GenLoop.const⟩

/-- Induced map `π_k(E) → π_k(F)` of a morphism of spectra. -/
def stablePiMap {E F : Spectrum} (φ : SpectrumMap E F) (k : ℤ) :
    stablePi E k → stablePi F k :=
  let raw : PiRep E k → stablePi F k := fun r =>
    Quotient.mk (stablePiSetoid F k)
      ⟨r.n, r.m, r.hnm, homotopyGroupMap (φ.level r.n) r.m r.cls⟩
  Quotient.lift raw fun _ _ h =>
    Relation.EqvGen.rec (r := stablePiRel E k)
      (fun r _ hr => stablePiRel.rec (motive := fun b _ => raw r = raw b)
        (fun h' =>
          match r, h' with
          | ⟨rn, rm, rhnm, rcls⟩, h' =>
            let rF : PiRep F k := ⟨rn, rm, rhnm, homotopyGroupMap (φ.level rn) rm rcls⟩
            let mkF := Quotient.mk (GenLoop.Homotopic.setoid (Fin (rm + 1)) (F.space (rn + 1)).pt)
            (Quotient.sound (s := stablePiSetoid F k)
              (Relation.EqvGen.rel _ _ (stablePiRel.step rF h'))).trans
              (congrArg (fun c => Quotient.mk (stablePiSetoid F k) ⟨rn + 1, rm + 1, h', c⟩)
                (Quotient.inductionOn (motive := fun c =>
                    stabMap F rn rm (homotopyGroupMap (φ.level rn) rm c) =
                    homotopyGroupMap (φ.level (rn + 1)) (rm + 1) (stabMap E rn rm c))
                  rcls fun f =>
                  congrArg mkF (GenLoop.ext
                    (stabLoop F rn rm (genLoopMap (φ.level rn) rm f))
                    (genLoopMap (φ.level (rn + 1)) (rm + 1) (stabLoop E rn rm f))
                    fun x =>
                      (congrFun (congrArg PMap.toFun (φ.comm rn))
                        (smashMk (E.space rn) S1 (f (Fin.init x))
                          (Circle.exp (2 * Real.pi * (x (Fin.last rm) : ℝ))))).symm))))
        hr)
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h

/-- A morphism of spectra is a stable equivalence (`π_*`-isomorphism) if it induces a bijection
on `π_k` for all `k : ℤ`. -/
def IsStableEquiv {E F : Spectrum} (φ : SpectrumMap E F) : Prop :=
  ∀ k : ℤ, Function.Bijective (stablePiMap φ k)

/-- Generating relation for the countable wedge sum `⋁_{j : ℕ} X_j`. -/
inductive wedgeRel (X : ℕ → PTop) :
    (Σ j : ℕ, (X j).carrier) → (Σ j : ℕ, (X j).carrier) → Prop
  | base (j : ℕ) : wedgeRel X ⟨j, (X j).pt⟩ ⟨0, (X 0).pt⟩

/-- Setoid defining the countable wedge sum `⋁_{j : ℕ} X_j`. -/
def wedgeSetoid (X : ℕ → PTop) : Setoid (Σ j : ℕ, (X j).carrier) :=
  Relation.EqvGen.setoid (wedgeRel X)

/-- Countable wedge sum `⋁_{j : ℕ} X_j` of pointed spaces, with the quotient topology. -/
def wedge (X : ℕ → PTop) : PTop where
  carrier := Quotient (wedgeSetoid X)
  top := inferInstance
  pt := Quotient.mk (wedgeSetoid X) ⟨0, (X 0).pt⟩

/-- Raw projection `(Σ i, X_i) → X_j` collapsing all summands `i ≠ j` to the basepoint. -/
def wedgeProjRaw (X : ℕ → PTop) (j : ℕ) (p : Σ i : ℕ, (X i).carrier) : (X j).carrier :=
  if h : p.1 = j then h ▸ p.2 else (X j).pt

/-- Projection `⋁_{i : ℕ} X_i → X_j` collapsing all summands `i ≠ j` to `(X j).pt`. -/
def wedgeProj (X : ℕ → PTop) (j : ℕ) : PMap (wedge X) (X j) :=
  let hbase : ∀ i : ℕ, wedgeProjRaw X j ⟨i, (X i).pt⟩ = (X j).pt := fun i =>
    if h : i = j then
      (dif_pos h).trans (match j, h with | _, rfl => rfl)
    else
      dif_neg h
  let hraw : ∀ a b, (wedgeSetoid X).r a b → wedgeProjRaw X j a = wedgeProjRaw X j b :=
    fun _ _ h => Relation.EqvGen.rec
      (fun _ _ hr => match hr with
        | .base i => (hbase i).trans (hbase 0).symm)
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h
  ⟨Quotient.lift (wedgeProjRaw X j) hraw,
    Continuous.quotient_lift (f := wedgeProjRaw X j)
      (continuous_sigma fun i =>
        if h : i = j then
          @Eq.rec ℕ i (fun k _ => Continuous (fun x : (X i).carrier => wedgeProjRaw X k ⟨i, x⟩))
            (continuous_id.congr fun x =>
              (dif_pos (rfl : i = i) : wedgeProjRaw X i ⟨i, x⟩ = x).symm)
            j h
        else
          continuous_const.congr fun _ => (dif_neg h).symm)
      hraw,
    hbase 0⟩

/-- Necessary wedge-axiom finiteness condition for `X ↦ π_*(T(E ∧ X))` to be a homology theory
on CW complexes: for any countable wedge `⋁_{j : ℕ} X_j` of pointed CW complexes, every class
in `π_k(T(E ∧ ⋁_j X_j))` has only finitely many nonzero components under the projections
`⋁_i X_i → X_j`. -/
def SatisfiesWedgeAxiom (T : ContinuousFunctor) (E : Spectrum) : Prop :=
  ∀ (X : ℕ → PTop),
    (∀ j : ℕ, Nonempty (Topology.CWComplex (Set.univ : Set (X j).carrier))) →
    ∀ (k : ℤ) (z : stablePi (applyFunctor T (smashSpace E (wedge X))) k),
      {j : ℕ | stablePiMap (applyFunctorMap T (smashSpaceMap E (wedgeProj X j))) k z ≠
        stablePiZero (applyFunctor T (smashSpace E (X j))) k}.Finite

/-- MathOverflow 343201 asks whether for every continuous functor `T : Top_* → Top_*` and
spectrum `E`:
1. the canonical morphism `(TE) ∧ X → T(E ∧ X)` is a stable equivalence for every CW complex `X`;
2. the functor `X ↦ π_*(T(E ∧ X))` defines a homology theory on CW complexes (in particular,
   satisfies the wedge axiom). -/
theorem main :
    (∀ (T : ContinuousFunctor) (E : Spectrum) (X : PTop),
      Nonempty (Topology.CWComplex (Set.univ : Set X.carrier)) →
      IsStableEquiv (assemblyMap T E X)) ∨
    (∀ (T : ContinuousFunctor) (E : Spectrum), SatisfiesWedgeAxiom T E) := by
  sorry

end OMA.S_mo_343201
