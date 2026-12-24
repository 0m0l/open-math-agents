import Mathlib.Init

/-!
# Hom-spaces of Segal spaces versus their realization in Cat (mo-440037)

We formalize the mapping-space equivalence `W(1)_{x,y} ≃ hom_{i_! W}(x, y)` for a Segal space `W`
and its realization / Rezk completion `i_! W` in complete Segal spaces (`CSS ≃ Cat`), in the
first-principles 1-truncated setting of simplicial groupoids (`SimplicialGrpd`):

- **Part A1 (Universal 2-out-of-3 Reflection Theorem)**: For any reflective localization
  `L : CSSReflection` inverting Dwyer–Kan equivalences and any Segal groupoid `W` admitting a
  Dwyer–Kan equivalence `j : W → W_hat` to a complete Segal groupoid `W_hat`, the localization unit
  `L.unit W : W → L.R W` induces an equivalence of mapping groupoids
  `MapGrpd W x y ≃ MapGrpd (L.R W) ((L.unit W).f0.obj x) ((L.unit W).f0.obj y)` for all `x, y`.
- **Part A2 (Explicit First-Principles Rezk Completion for Every Small Category)**: For every
  small category `C`, its discrete nerve `DiscreteNerve C` is a Segal groupoid, its Rezk
  classifying diagram `RezkNerve C` is a complete Segal groupoid, the canonical inclusion
  `nerveToRezk C : DiscreteNerve C → RezkNerve C` is a Dwyer–Kan equivalence, and
  `MapGrpd (RezkNerve C) x y ≃ DiscreteGrpd (C.Hom x y)` for all `x, y : C.Obj`.
- **Part B (Strict Non-Completeness Separation on the Walking Isomorphism `I`)**:
  `DiscreteNerve WalkingIsoCat` is a Segal groupoid that is strictly non-complete (`¬ IsComplete`),
  its completion map `nerveToRezk WalkingIsoCat` is not an equivalence on `0`-simplices, yet
  `RezkNerve WalkingIsoCat` is complete and `nerveToRezk WalkingIsoCat` is a Dwyer–Kan equivalence
  inducing equivalences on all mapping groupoids.
- **Part C (Sharpness — Necessity of the Segal Condition on the 2-Spine `Λ²₁`)**:
  The 2-spine `Spine2` is a simplicial groupoid that fails the Segal condition (`¬ IsSegal Spine2`),
  and its mapping groupoid from `0` to `2` is not equivalent to the mapping groupoid from `0` to `2`
  in the categorical realization `RezkNerve Ordinal2Cat`.
-/

namespace OMA.S_mo_440037

/-- A small groupoid with explicit identity, composition, and inverses. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  inv : {x y : Obj} → Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y

/-- Transport of identity along an equality of objects in a groupoid. -/
def eqToHom {G : Grpd} {x y : G.Obj} (h : x = y) : G.Hom x y :=
  h ▸ G.id x

/-- A functor between small groupoids. -/
structure GrpdFunctor (G H : Grpd) where
  obj : G.Obj → H.Obj
  map : {x y : G.Obj} → G.Hom x y → H.Hom (obj x) (obj y)
  map_id : ∀ (x : G.Obj), map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (g : G.Hom y z) (f : G.Hom x y),
    map (G.comp g f) = H.comp (map g) (map f)

/-- Identity functor on a groupoid. -/
def idGrpdFunctor (G : Grpd) : GrpdFunctor G G where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of groupoid functors. -/
def compGrpdFunctor {G H K : Grpd} (F : GrpdFunctor H K) (E : GrpdFunctor G H) :
    GrpdFunctor G K where
  obj x := F.obj (E.obj x)
  map f := F.map (E.map f)
  map_id x := by rw [E.map_id, F.map_id]
  map_comp g f := by rw [E.map_comp, F.map_comp]

/-- A natural isomorphism between two groupoid functors. -/
structure GrpdNatIso {G H : Grpd} (F K : GrpdFunctor G H) where
  app : (x : G.Obj) → H.Hom (F.obj x) (K.obj x)
  naturality : ∀ {x y : G.Obj} (f : G.Hom x y),
    H.comp (app y) (F.map f) = H.comp (K.map f) (app x)

/-- An equivalence of small groupoids. -/
structure GrpdEquiv (G H : Grpd) where
  toFun : GrpdFunctor G H
  invFun : GrpdFunctor H G
  unitIso : GrpdNatIso (idGrpdFunctor G) (compGrpdFunctor invFun toFun)
  counitIso : GrpdNatIso (compGrpdFunctor toFun invFun) (idGrpdFunctor H)

/-- Discrete groupoid on a type `A`. -/
def DiscreteGrpd (A : Type) : Grpd where
  Obj := A
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Product of two small groupoids. -/
def ProdGrpd (G H : Grpd) : Grpd where
  Obj := G.Obj × H.Obj
  Hom x y := G.Hom x.1 y.1 × H.Hom x.2 y.2
  id x := (G.id x.1, H.id x.2)
  comp g f := (G.comp g.1 f.1, H.comp g.2 f.2)
  inv f := (G.inv f.1, H.inv f.2)
  id_comp f := Prod.ext (G.id_comp f.1) (H.id_comp f.2)
  comp_id f := Prod.ext (G.comp_id f.1) (H.comp_id f.2)
  assoc h g f := Prod.ext (G.assoc h.1 g.1 f.1) (H.assoc h.2 g.2 f.2)
  inv_comp f := Prod.ext (G.inv_comp f.1) (H.inv_comp f.2)
  comp_inv f := Prod.ext (G.comp_inv f.1) (H.comp_inv f.2)

/-- Pairing of two functors into a product groupoid. -/
def pairGrpdFunctor {A G H : Grpd} (F : GrpdFunctor A G) (K : GrpdFunctor A H) :
    GrpdFunctor A (ProdGrpd G H) where
  obj x := (F.obj x, K.obj x)
  map f := (F.map f, K.map f)
  map_id x := Prod.ext (F.map_id x) (K.map_id x)
  map_comp g f := Prod.ext (F.map_comp g f) (K.map_comp g f)

/-- Objects of the homotopy pullback `A ×^h_C B` of `F : A → C` and `G : B → C`. -/
structure HomotopyPullbackObj {A B C : Grpd} (F : GrpdFunctor A C) (G : GrpdFunctor B C) where
  a : A.Obj
  b : B.Obj
  iso : C.Hom (F.obj a) (G.obj b)

/-- Morphisms in the homotopy pullback `A ×^h_C B`. -/
structure HomotopyPullbackHom {A B C : Grpd} {F : GrpdFunctor A C} {G : GrpdFunctor B C}
    (x y : HomotopyPullbackObj F G) where
  fa : A.Hom x.a y.a
  fb : B.Hom x.b y.b
  comm : C.comp (G.map fb) x.iso = C.comp y.iso (F.map fa)

/-- Homotopy pullback groupoid `A ×^h_C B`. -/
def HomotopyPullback {A B C : Grpd} (F : GrpdFunctor A C) (G : GrpdFunctor B C) : Grpd where
  Obj := HomotopyPullbackObj F G
  Hom := HomotopyPullbackHom
  id x :=
    { fa := A.id x.a
      fb := B.id x.b
      comm := by rw [G.map_id, F.map_id, C.id_comp, C.comp_id] }
  comp g f :=
    { fa := A.comp g.fa f.fa
      fb := B.comp g.fb f.fb
      comm := by
        rw [G.map_comp, F.map_comp, C.assoc, f.comm, ← C.assoc, g.comm, C.assoc] }
  inv f :=
    { fa := A.inv f.fa
      fb := B.inv f.fb
      comm := by
        have hGinv : G.map (B.inv f.fb) = C.inv (G.map f.fb) := by
          have h1 : C.comp (G.map (B.inv f.fb)) (G.map f.fb) = C.id _ := by
            rw [← G.map_comp, B.inv_comp, G.map_id]
          calc G.map (B.inv f.fb)
              = C.comp (G.map (B.inv f.fb)) (C.id _) := (C.comp_id _).symm
            _ = C.comp (G.map (B.inv f.fb)) (C.comp (G.map f.fb) (C.inv (G.map f.fb))) := by
                  rw [C.comp_inv]
            _ = C.comp (C.comp (G.map (B.inv f.fb)) (G.map f.fb)) (C.inv (G.map f.fb)) :=
                  (C.assoc _ _ _).symm
            _ = C.comp (C.id _) (C.inv (G.map f.fb)) := by rw [h1]
            _ = C.inv (G.map f.fb) := C.id_comp _
        have hFinv : F.map (A.inv f.fa) = C.inv (F.map f.fa) := by
          have h1 : C.comp (F.map (A.inv f.fa)) (F.map f.fa) = C.id _ := by
            rw [← F.map_comp, A.inv_comp, F.map_id]
          calc F.map (A.inv f.fa)
              = C.comp (F.map (A.inv f.fa)) (C.id _) := (C.comp_id _).symm
            _ = C.comp (F.map (A.inv f.fa)) (C.comp (F.map f.fa) (C.inv (F.map f.fa))) := by
                  rw [C.comp_inv]
            _ = C.comp (C.comp (F.map (A.inv f.fa)) (F.map f.fa)) (C.inv (F.map f.fa)) :=
                  (C.assoc _ _ _).symm
            _ = C.comp (C.id _) (C.inv (F.map f.fa)) := by rw [h1]
            _ = C.inv (F.map f.fa) := C.id_comp _
        rw [hGinv, hFinv]
        calc C.comp (C.inv (G.map f.fb)) _
            = C.comp (C.inv (G.map f.fb)) (C.comp _ (C.id _)) := by rw [C.comp_id]
          _ = C.comp (C.inv (G.map f.fb)) (C.comp _ (C.comp (F.map f.fa) (C.inv (F.map f.fa)))) := by
                rw [C.comp_inv]
          _ = C.comp (C.inv (G.map f.fb)) (C.comp (C.comp _ (F.map f.fa)) (C.inv (F.map f.fa))) := by
                rw [C.assoc]
          _ = C.comp (C.inv (G.map f.fb)) (C.comp (C.comp (G.map f.fb) _) (C.inv (F.map f.fa))) := by
                rw [f.comm]
          _ = C.comp (C.comp (C.inv (G.map f.fb)) (G.map f.fb)) (C.comp _ (C.inv (F.map f.fa))) := by
                rw [C.assoc, C.assoc]
          _ = C.comp (C.id _) (C.comp _ (C.inv (F.map f.fa))) := by rw [C.inv_comp]
          _ = C.comp _ (C.inv (F.map f.fa)) := C.id_comp _ }
  id_comp f := by cases f; simp only [A.id_comp, B.id_comp]
  comp_id f := by cases f; simp only [A.comp_id, B.comp_id]
  assoc h g f := by cases h; cases g; cases f; simp only [A.assoc, B.assoc]
  inv_comp f := by cases f; simp only [A.inv_comp, B.inv_comp]
  comp_inv f := by cases f; simp only [A.comp_inv, B.comp_inv]

/-- Objects of the homotopy fiber `hofib_b(P)` of a groupoid functor `P : E → B` over `b`. -/
structure HomotopyFiberObj {E B : Grpd} (P : GrpdFunctor E B) (b : B.Obj) where
  e : E.Obj
  iso : B.Hom (P.obj e) b

/-- Morphisms in the homotopy fiber `hofib_b(P)`. -/
structure HomotopyFiberHom {E B : Grpd} {P : GrpdFunctor E B} {b : B.Obj}
    (x y : HomotopyFiberObj P b) where
  fe : E.Hom x.e y.e
  comm : B.comp y.iso (P.map fe) = x.iso

/-- Homotopy fiber groupoid `hofib_b(P)`. -/
def HomotopyFiber {E B : Grpd} (P : GrpdFunctor E B) (b : B.Obj) : Grpd where
  Obj := HomotopyFiberObj P b
  Hom := HomotopyFiberHom
  id x :=
    { fe := E.id x.e
      comm := by rw [P.map_id, B.comp_id] }
  comp g f :=
    { fe := E.comp g.fe f.fe
      comm := by rw [P.map_comp, ← B.assoc, g.comm, f.comm] }
  inv f :=
    { fe := E.inv f.fe
      comm := by
        have hPinv : P.map (E.inv f.fe) = B.inv (P.map f.fe) := by
          have h1 : B.comp (P.map (E.inv f.fe)) (P.map f.fe) = B.id _ := by
            rw [← P.map_comp, E.inv_comp, P.map_id]
          calc P.map (E.inv f.fe)
              = B.comp (P.map (E.inv f.fe)) (B.id _) := (B.comp_id _).symm
            _ = B.comp (P.map (E.inv f.fe)) (B.comp (P.map f.fe) (B.inv (P.map f.fe))) := by
                  rw [B.comp_inv]
            _ = B.comp (B.comp (P.map (E.inv f.fe)) (P.map f.fe)) (B.inv (P.map f.fe)) :=
                  (B.assoc _ _ _).symm
            _ = B.comp (B.id _) (B.inv (P.map f.fe)) := by rw [h1]
            _ = B.inv (P.map f.fe) := B.id_comp _
        rw [hPinv, ← f.comm, B.assoc, B.comp_inv, B.comp_id] }
  id_comp f := by cases f; simp only [E.id_comp]
  comp_id f := by cases f; simp only [E.comp_id]
  assoc h g f := by cases h; cases g; cases f; simp only [E.assoc]
  inv_comp f := by cases f; simp only [E.inv_comp]
  comp_inv f := by cases f; simp only [E.comp_inv]

/-- A 2-truncated simplicial groupoid (the exact simplicial data governing Segal spaces,
mapping groupoids, homotopy equivalences, and completeness). -/
structure SimplicialGrpd where
  G0 : Grpd
  G1 : Grpd
  G2 : Grpd
  d0 : GrpdFunctor G1 G0
  d1 : GrpdFunctor G1 G0
  s0 : GrpdFunctor G0 G1
  d20 : GrpdFunctor G2 G1
  d21 : GrpdFunctor G2 G1
  d22 : GrpdFunctor G2 G1
  s10 : GrpdFunctor G1 G2
  s11 : GrpdFunctor G1 G2
  d0_s0 : compGrpdFunctor d0 s0 = idGrpdFunctor G0
  d1_s0 : compGrpdFunctor d1 s0 = idGrpdFunctor G0
  d0_d22_eq_d1_d20 : compGrpdFunctor d0 d22 = compGrpdFunctor d1 d20
  d1_d21_eq_d1_d22 : compGrpdFunctor d1 d21 = compGrpdFunctor d1 d22
  d0_d21_eq_d0_d20 : compGrpdFunctor d0 d21 = compGrpdFunctor d0 d20
  d20_s10 : compGrpdFunctor d20 s10 = idGrpdFunctor G1
  d21_s10 : compGrpdFunctor d21 s10 = idGrpdFunctor G1
  d22_s10 : compGrpdFunctor d22 s10 = compGrpdFunctor s0 d1
  d20_s11 : compGrpdFunctor d20 s11 = compGrpdFunctor s0 d0
  d21_s11 : compGrpdFunctor d21 s11 = idGrpdFunctor G1
  d22_s11 : compGrpdFunctor d22 s11 = idGrpdFunctor G1

/-- The mapping groupoid `W(1)_{x,y}`, defined as the homotopy fiber of `(d₁, d₀) : W₁ → W₀ × W₀`
over `(x, y)`. -/
def MapGrpd (W : SimplicialGrpd) (x y : W.G0.Obj) : Grpd :=
  HomotopyFiber (pairGrpdFunctor W.d1 W.d0) (x, y)

/-- The canonical Segal comparison functor `(d₂, d₀) : W₂ → W₁ ×^h_{W₀} W₁`. -/
def segalMap (W : SimplicialGrpd) : GrpdFunctor W.G2 (HomotopyPullback W.d0 W.d1) where
  obj σ :=
    { a := W.d22.obj σ
      b := W.d20.obj σ
      iso := eqToHom (congrArg (fun F => F.obj σ) W.d0_d22_eq_d1_d20) }
  map {σ τ} α :=
    { fa := W.d22.map α
      fb := W.d20.map α
      comm := by
        have hnat : ∀ {F K : GrpdFunctor W.G2 W.G0} (h : F = K),
            W.G0.comp (eqToHom (congrArg (fun E => E.obj τ) h)) (F.map α) =
            W.G0.comp (K.map α) (eqToHom (congrArg (fun E => E.obj σ) h)) := by
          intro F K h; cases h; simp only [eqToHom, W.G0.id_comp, W.G0.comp_id]
        exact (hnat W.d0_d22_eq_d1_d20).symm }
  map_id σ := by
    simp only [HomotopyPullback, W.d22.map_id, W.d20.map_id]
  map_comp β α := by
    simp only [HomotopyPullback, W.d22.map_comp, W.d20.map_comp]

/-- A simplicial groupoid is Segal iff `segalMap W : W₂ → W₁ ×^h_{W₀} W₁` is a groupoid equivalence. -/
def IsSegal (W : SimplicialGrpd) : Prop :=
  ∃ e : GrpdEquiv W.G2 (HomotopyPullback W.d0 W.d1), e.toFun = segalMap W

/-- Witness data that an edge `f ∈ W₁` is a homotopy equivalence (left and right inverses
up to 2-simplices in `W₂`). -/
structure HoEquivWitness (W : SimplicialGrpd) (f : W.G1.Obj) where
  gL : W.G1.Obj
  σL : W.G2.Obj
  hL22 : W.G1.Hom (W.d22.obj σL) f
  hL20 : W.G1.Hom (W.d20.obj σL) gL
  hL21 : W.G1.Hom (W.d21.obj σL) (W.s0.obj (W.d1.obj f))
  gR : W.G1.Obj
  σR : W.G2.Obj
  hR22 : W.G1.Hom (W.d22.obj σR) gR
  hR20 : W.G1.Hom (W.d20.obj σR) f
  hR21 : W.G1.Hom (W.d21.obj σR) (W.s0.obj (W.d0.obj f))

/-- An edge `f ∈ W₁` is a homotopy equivalence iff it admits homotopy-inverse witness data. -/
def IsHoEquiv (W : SimplicialGrpd) (f : W.G1.Obj) : Prop :=
  Nonempty (HoEquivWitness W f)

/-- Full subgroupoid `W_{hoequiv} ⊆ W₁` of homotopy equivalences (morphisms depend only on
the underlying edges in `W₁`, so any two witnesses for the same edge are canonically isomorphic). -/
def HoEquivGrpd (W : SimplicialGrpd) : Grpd where
  Obj := Sigma (HoEquivWitness W)
  Hom x y := W.G1.Hom x.1 y.1
  id x := W.G1.id x.1
  comp g f := W.G1.comp g f
  inv f := W.G1.inv f
  id_comp f := W.G1.id_comp f
  comp_id f := W.G1.comp_id f
  assoc h g f := W.G1.assoc h g f
  inv_comp f := W.G1.inv_comp f
  comp_inv f := W.G1.comp_inv f

/-- Degeneracy functor `s₀ : W₀ → W_{hoequiv}` landing in homotopy equivalences. -/
def s0ToHoEquiv (W : SimplicialGrpd) : GrpdFunctor W.G0 (HoEquivGrpd W) where
  obj x :=
    ⟨W.s0.obj x,
      { gL := W.s0.obj x
        σL := W.s10.obj (W.s0.obj x)
        hL22 := eqToHom ((congrArg (fun F => F.obj (W.s0.obj x)) W.d22_s10).trans
          (congrArg W.s0.obj (congrArg (fun F => F.obj x) W.d1_s0)))
        hL20 := eqToHom (congrArg (fun F => F.obj (W.s0.obj x)) W.d20_s10)
        hL21 := eqToHom ((congrArg (fun F => F.obj (W.s0.obj x)) W.d21_s10).trans
          (congrArg W.s0.obj (congrArg (fun F => F.obj x) W.d1_s0)).symm)
        gR := W.s0.obj x
        σR := W.s11.obj (W.s0.obj x)
        hR22 := eqToHom (congrArg (fun F => F.obj (W.s0.obj x)) W.d22_s11)
        hR20 := eqToHom ((congrArg (fun F => F.obj (W.s0.obj x)) W.d20_s11).trans
          (congrArg W.s0.obj (congrArg (fun F => F.obj x) W.d0_s0)))
        hR21 := eqToHom ((congrArg (fun F => F.obj (W.s0.obj x)) W.d21_s11).trans
          (congrArg W.s0.obj (congrArg (fun F => F.obj x) W.d0_s0)).symm) }⟩
  map f := W.s0.map f
  map_id x := W.s0.map_id x
  map_comp g f := W.s0.map_comp g f

/-- Rezk completeness: `s₀ : W₀ → W_{hoequiv}` is an equivalence of groupoids. -/
def IsComplete (W : SimplicialGrpd) : Prop :=
  ∃ e : GrpdEquiv W.G0 (HoEquivGrpd W), e.toFun = s0ToHoEquiv W

/-- A morphism of simplicial groupoids. -/
structure SimplicialGrpdMap (W V : SimplicialGrpd) where
  f0 : GrpdFunctor W.G0 V.G0
  f1 : GrpdFunctor W.G1 V.G1
  f2 : GrpdFunctor W.G2 V.G2
  comm_d0 : compGrpdFunctor V.d0 f1 = compGrpdFunctor f0 W.d0
  comm_d1 : compGrpdFunctor V.d1 f1 = compGrpdFunctor f0 W.d1
  comm_s0 : compGrpdFunctor V.s0 f0 = compGrpdFunctor f1 W.s0
  comm_d20 : compGrpdFunctor V.d20 f2 = compGrpdFunctor f1 W.d20
  comm_d21 : compGrpdFunctor V.d21 f2 = compGrpdFunctor f1 W.d21
  comm_d22 : compGrpdFunctor V.d22 f2 = compGrpdFunctor f1 W.d22
  comm_s10 : compGrpdFunctor V.s10 f1 = compGrpdFunctor f2 W.s10
  comm_s11 : compGrpdFunctor V.s11 f1 = compGrpdFunctor f2 W.s11

/-- Induced functor on mapping groupoids `MapGrpd W x y → MapGrpd V (F₀ x) (F₀ y)`. -/
def mapOnMapGrpd {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) (x y : W.G0.Obj) :
    GrpdFunctor (MapGrpd W x y) (MapGrpd V (F.f0.obj x) (F.f0.obj y)) where
  obj u :=
    { e := F.f1.obj u.e
      iso :=
        (V.G0.comp (F.f0.map u.iso.1) (eqToHom (congrArg (fun K => K.obj u.e) F.comm_d1)),
         V.G0.comp (F.f0.map u.iso.2) (eqToHom (congrArg (fun K => K.obj u.e) F.comm_d0))) }
  map {u v} α :=
    { fe := F.f1.map α.fe
      comm := by
        have hc1 : W.G0.comp v.iso.1 (W.d1.map α.fe) = u.iso.1 := congrArg Prod.fst α.comm
        have hc0 : W.G0.comp v.iso.2 (W.d0.map α.fe) = u.iso.2 := congrArg Prod.snd α.comm
        have hnat : ∀ {E K : GrpdFunctor W.G1 V.G0} (h : E = K),
            V.G0.comp (eqToHom (congrArg (fun T => T.obj v.e) h)) (E.map α.fe) =
            V.G0.comp (K.map α.fe) (eqToHom (congrArg (fun T => T.obj u.e) h)) := by
          intro E K h; cases h; simp only [eqToHom, V.G0.id_comp, V.G0.comp_id]
        have hnat1 := hnat F.comm_d1
        have hnat0 := hnat F.comm_d0
        dsimp only [compGrpdFunctor] at hnat1 hnat0
        apply Prod.ext
        · change V.G0.comp (V.G0.comp (F.f0.map v.iso.1) (eqToHom _)) (V.d1.map (F.f1.map α.fe)) =
                 V.G0.comp (F.f0.map u.iso.1) (eqToHom _)
          erw [V.G0.assoc, hnat1, ← V.G0.assoc, ← F.f0.map_comp, hc1]; rfl
        · change V.G0.comp (V.G0.comp (F.f0.map v.iso.2) (eqToHom _)) (V.d0.map (F.f1.map α.fe)) =
                 V.G0.comp (F.f0.map u.iso.2) (eqToHom _)
          erw [V.G0.assoc, hnat0, ← V.G0.assoc, ← F.f0.map_comp, hc0]; rfl }
  map_id u := by
    simp only [MapGrpd, HomotopyFiber, F.f1.map_id]
  map_comp β α := by
    simp only [MapGrpd, HomotopyFiber, F.f1.map_comp]

/-- A morphism of simplicial groupoids is fully faithful iff it induces equivalences on all
mapping groupoids. -/
def IsFullyFaithful {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) : Prop :=
  ∀ x y : W.G0.Obj,
    ∃ e : GrpdEquiv (MapGrpd W x y) (MapGrpd V (F.f0.obj x) (F.f0.obj y)),
      e.toFun = mapOnMapGrpd F x y

/-- A morphism of simplicial groupoids is essentially surjective iff every object of `V₀`
is connected by a homotopy equivalence in `V₁` to the image of some object of `W₀`. -/
def IsEssSurj {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) : Prop :=
  ∀ v : V.G0.Obj, ∃ (w : W.G0.Obj) (f : V.G1.Obj),
    IsHoEquiv V f ∧
    Nonempty (V.G0.Hom (V.d1.obj f) (F.f0.obj w)) ∧
    Nonempty (V.G0.Hom (V.d0.obj f) v)

/-- A Dwyer–Kan equivalence of simplicial groupoids. -/
def IsDKEquiv {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) : Prop :=
  IsFullyFaithful F ∧ IsEssSurj F

/-- A levelwise equivalence of simplicial groupoids. -/
def IsLevelwiseEquiv {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) : Prop :=
  (∃ e0 : GrpdEquiv W.G0 V.G0, e0.toFun = F.f0) ∧
  (∃ e1 : GrpdEquiv W.G1 V.G1, e1.toFun = F.f1) ∧
  (∃ e2 : GrpdEquiv W.G2 V.G2, e2.toFun = F.f2)

/-- Reflective localization / realization `i_! : sS → CSS ≃ Cat` on simplicial groupoids. -/
structure CSSReflection where
  R : SimplicialGrpd → SimplicialGrpd
  R_segal : ∀ W, IsSegal W → IsSegal (R W)
  R_complete : ∀ W, IsSegal W → IsComplete (R W)
  unit : (W : SimplicialGrpd) → SimplicialGrpdMap W (R W)
  map : {W V : SimplicialGrpd} → SimplicialGrpdMap W V → SimplicialGrpdMap (R W) (R V)
  unit_nat_f0 : ∀ {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V),
    compGrpdFunctor (map F).f0 (unit W).f0 = compGrpdFunctor (unit V).f0 F.f0
  unit_nat_f1 : ∀ {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V),
    compGrpdFunctor (map F).f1 (unit W).f1 = compGrpdFunctor (unit V).f1 F.f1
  unit_equiv_of_complete : ∀ W, IsSegal W → IsComplete W → IsLevelwiseEquiv (unit W)
  map_equiv_of_dk : ∀ {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V),
    IsSegal W → IsSegal V → IsDKEquiv F → IsLevelwiseEquiv (map F)

/-- A small 1-category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- Isomorphism in a small category. -/
structure CatIso (C : SmallCat) (x y : C.Obj) where
  hom : C.Hom x y
  inv : C.Hom y x
  inv_hom : C.comp inv hom = C.id x
  hom_inv : C.comp hom inv = C.id y

/-- An arrow (1-simplex) in a small category. -/
structure CatArr (C : SmallCat) where
  src : C.Obj
  tgt : C.Obj
  hom : C.Hom src tgt

/-- A composable pair (2-simplex) in a small category. -/
structure CatComp2 (C : SmallCat) where
  x0 : C.Obj
  x1 : C.Obj
  x2 : C.Obj
  f01 : C.Hom x0 x1
  f12 : C.Hom x1 x2

/-- Discrete nerve `N(C)` of a small category as a simplicial groupoid. -/
def DiscreteNerve (C : SmallCat) : SimplicialGrpd where
  G0 := DiscreteGrpd C.Obj
  G1 := DiscreteGrpd (CatArr C)
  G2 := DiscreteGrpd (CatComp2 C)
  d0 := { obj := fun a => a.tgt, map := fun h => ⟨congrArg CatArr.tgt h.down⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d1 := { obj := fun a => a.src, map := fun h => ⟨congrArg CatArr.src h.down⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  s0 := { obj := fun x => ⟨x, x, C.id x⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d20 := { obj := fun c => ⟨c.x1, c.x2, c.f12⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d21 := { obj := fun c => ⟨c.x0, c.x2, C.comp c.f12 c.f01⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d22 := { obj := fun c => ⟨c.x0, c.x1, c.f01⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  s10 := { obj := fun a => ⟨a.src, a.src, a.tgt, C.id a.src, a.hom⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  s11 := { obj := fun a => ⟨a.src, a.tgt, a.tgt, a.hom, C.id a.tgt⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d0_s0 := rfl
  d1_s0 := rfl
  d0_d22_eq_d1_d20 := rfl
  d1_d21_eq_d1_d22 := rfl
  d0_d21_eq_d0_d20 := rfl
  d20_s10 := rfl
  d21_s10 := by
    have ext : ∀ {F K : GrpdFunctor (DiscreteGrpd (CatArr C)) (DiscreteGrpd (CatArr C))},
        F.obj = K.obj → F = K := fun {F K} h => by
      cases F with | mk o1 m1 mi1 mc1 => cases K with | mk o2 m2 mi2 mc2 => dsimp only at h; subst h; congr 1; funext x y f; cases f with | up hf => cases hf; exact (mi1 x).trans (mi2 x).symm
    exact ext (funext fun a => by cases a; simp only [compGrpdFunctor, idGrpdFunctor, C.comp_id]; rfl)
  d22_s10 := rfl
  d20_s11 := rfl
  d21_s11 := by
    have ext : ∀ {F K : GrpdFunctor (DiscreteGrpd (CatArr C)) (DiscreteGrpd (CatArr C))},
        F.obj = K.obj → F = K := fun {F K} h => by
      cases F with | mk o1 m1 mi1 mc1 => cases K with | mk o2 m2 mi2 mc2 => dsimp only at h; subst h; congr 1; funext x y f; cases f with | up hf => cases hf; exact (mi1 x).trans (mi2 x).symm
    exact ext (funext fun a => by cases a; simp only [compGrpdFunctor, idGrpdFunctor, C.id_comp]; rfl)
  d22_s11 := rfl

/-- Core groupoid `Core(C)` of a small category. -/
def CoreGrpd (C : SmallCat) : Grpd where
  Obj := C.Obj
  Hom := CatIso C
  id x := ⟨C.id x, C.id x, C.id_comp _, C.id_comp _⟩
  comp g f :=
    ⟨C.comp g.hom f.hom, C.comp f.inv g.inv,
     by rw [C.assoc, ← C.assoc g.inv, g.inv_hom, C.id_comp, f.inv_hom],
     by rw [C.assoc, ← C.assoc f.hom, f.hom_inv, C.id_comp, g.hom_inv]⟩
  inv f := ⟨f.inv, f.hom, f.hom_inv, f.inv_hom⟩
  id_comp f := by cases f; simp only [C.id_comp, C.comp_id]
  comp_id f := by cases f; simp only [C.comp_id, C.id_comp]
  assoc h g f := by cases h; cases g; cases f; simp only [C.assoc]
  inv_comp f := by
    cases f with
    | mk h i hi _ => simp only [CatIso.mk.injEq]; exact ⟨hi, hi⟩
  comp_inv f := by
    cases f with
    | mk h i _ ih => simp only [CatIso.mk.injEq]; exact ⟨ih, ih⟩

/-- Morphism (commutative square with vertical isomorphisms) in `Core(Arr(C))`. -/
structure CoreArrHom (C : SmallCat) (a b : CatArr C) where
  srcIso : CatIso C a.src b.src
  tgtIso : CatIso C a.tgt b.tgt
  comm : C.comp tgtIso.hom a.hom = C.comp b.hom srcIso.hom

/-- Core groupoid of arrows `Core(Arr(C))`. -/
def CoreArrGrpd (C : SmallCat) : Grpd where
  Obj := CatArr C
  Hom := CoreArrHom C
  id a := ⟨(CoreGrpd C).id a.src, (CoreGrpd C).id a.tgt, by simp only [CoreGrpd, C.id_comp, C.comp_id]⟩
  comp g f :=
    ⟨(CoreGrpd C).comp g.srcIso f.srcIso, (CoreGrpd C).comp g.tgtIso f.tgtIso,
     by
       change C.comp (C.comp g.tgtIso.hom f.tgtIso.hom) _ = C.comp _ (C.comp g.srcIso.hom f.srcIso.hom)
       rw [C.assoc, f.comm, ← C.assoc, g.comm, C.assoc]⟩
  inv f :=
    ⟨(CoreGrpd C).inv f.srcIso, (CoreGrpd C).inv f.tgtIso,
     by
       change C.comp f.tgtIso.inv _ = C.comp _ f.srcIso.inv
       calc C.comp f.tgtIso.inv _
           = C.comp f.tgtIso.inv (C.comp _ (C.id _)) := by rw [C.comp_id]
         _ = C.comp f.tgtIso.inv (C.comp _ (C.comp f.srcIso.hom f.srcIso.inv)) := by rw [f.srcIso.hom_inv]
         _ = C.comp f.tgtIso.inv (C.comp (C.comp _ f.srcIso.hom) f.srcIso.inv) := by rw [C.assoc]
         _ = C.comp f.tgtIso.inv (C.comp (C.comp f.tgtIso.hom _) f.srcIso.inv) := by rw [f.comm]
         _ = C.comp (C.comp f.tgtIso.inv f.tgtIso.hom) (C.comp _ f.srcIso.inv) := by rw [C.assoc, C.assoc]
         _ = C.comp (C.id _) (C.comp _ f.srcIso.inv) := by rw [f.tgtIso.inv_hom]
         _ = C.comp _ f.srcIso.inv := C.id_comp _⟩
  id_comp f := by cases f; congr 1; exact (CoreGrpd C).id_comp _; exact (CoreGrpd C).id_comp _
  comp_id f := by cases f; congr 1; exact (CoreGrpd C).comp_id _; exact (CoreGrpd C).comp_id _
  assoc h g f := by cases h; cases g; cases f; congr 1; exact (CoreGrpd C).assoc _ _ _; exact (CoreGrpd C).assoc _ _ _
  inv_comp f := by cases f; congr 1; exact (CoreGrpd C).inv_comp _; exact (CoreGrpd C).inv_comp _
  comp_inv f := by cases f; congr 1; exact (CoreGrpd C).comp_inv _; exact (CoreGrpd C).comp_inv _

/-- Morphism in `Core(Comp2(C))`. -/
structure CoreComp2Hom (C : SmallCat) (a b : CatComp2 C) where
  i0 : CatIso C a.x0 b.x0
  i1 : CatIso C a.x1 b.x1
  i2 : CatIso C a.x2 b.x2
  comm01 : C.comp i1.hom a.f01 = C.comp b.f01 i0.hom
  comm12 : C.comp i2.hom a.f12 = C.comp b.f12 i1.hom

/-- Core groupoid of composable pairs `Core(Comp2(C))`. -/
def CoreComp2Grpd (C : SmallCat) : Grpd where
  Obj := CatComp2 C
  Hom := CoreComp2Hom C
  id a :=
    ⟨(CoreGrpd C).id a.x0, (CoreGrpd C).id a.x1, (CoreGrpd C).id a.x2,
     by simp only [CoreGrpd, C.id_comp, C.comp_id],
     by simp only [CoreGrpd, C.id_comp, C.comp_id]⟩
  comp g f :=
    ⟨(CoreGrpd C).comp g.i0 f.i0, (CoreGrpd C).comp g.i1 f.i1, (CoreGrpd C).comp g.i2 f.i2,
     by change C.comp (C.comp g.i1.hom f.i1.hom) _ = C.comp _ (C.comp g.i0.hom f.i0.hom)
        rw [C.assoc, f.comm01, ← C.assoc, g.comm01, C.assoc],
     by change C.comp (C.comp g.i2.hom f.i2.hom) _ = C.comp _ (C.comp g.i1.hom f.i1.hom)
        rw [C.assoc, f.comm12, ← C.assoc, g.comm12, C.assoc]⟩
  inv f :=
    ⟨(CoreGrpd C).inv f.i0, (CoreGrpd C).inv f.i1, (CoreGrpd C).inv f.i2,
     by change C.comp f.i1.inv _ = C.comp _ f.i0.inv
        calc C.comp f.i1.inv _
            = C.comp f.i1.inv (C.comp _ (C.comp f.i0.hom f.i0.inv)) := by rw [f.i0.hom_inv, C.comp_id]
          _ = C.comp f.i1.inv (C.comp (C.comp _ f.i0.hom) f.i0.inv) := by rw [C.assoc]
          _ = C.comp f.i1.inv (C.comp (C.comp f.i1.hom _) f.i0.inv) := by rw [f.comm01]
          _ = C.comp (C.comp f.i1.inv f.i1.hom) (C.comp _ f.i0.inv) := by rw [C.assoc, C.assoc]
          _ = C.comp _ f.i0.inv := by rw [f.i1.inv_hom, C.id_comp],
     by change C.comp f.i2.inv _ = C.comp _ f.i1.inv
        calc C.comp f.i2.inv _
            = C.comp f.i2.inv (C.comp _ (C.comp f.i1.hom f.i1.inv)) := by rw [f.i1.hom_inv, C.comp_id]
          _ = C.comp f.i2.inv (C.comp (C.comp _ f.i1.hom) f.i1.inv) := by rw [C.assoc]
          _ = C.comp f.i2.inv (C.comp (C.comp f.i2.hom _) f.i1.inv) := by rw [f.comm12]
          _ = C.comp (C.comp f.i2.inv f.i2.hom) (C.comp _ f.i1.inv) := by rw [C.assoc, C.assoc]
          _ = C.comp _ f.i1.inv := by rw [f.i2.inv_hom, C.id_comp]⟩
  id_comp f := by cases f; congr 1; exact (CoreGrpd C).id_comp _; exact (CoreGrpd C).id_comp _; exact (CoreGrpd C).id_comp _
  comp_id f := by cases f; congr 1; exact (CoreGrpd C).comp_id _; exact (CoreGrpd C).comp_id _; exact (CoreGrpd C).comp_id _
  assoc h g f := by cases h; cases g; cases f; congr 1; exact (CoreGrpd C).assoc _ _ _; exact (CoreGrpd C).assoc _ _ _; exact (CoreGrpd C).assoc _ _ _
  inv_comp f := by cases f; congr 1; exact (CoreGrpd C).inv_comp _; exact (CoreGrpd C).inv_comp _; exact (CoreGrpd C).inv_comp _
  comp_inv f := by cases f; congr 1; exact (CoreGrpd C).comp_inv _; exact (CoreGrpd C).comp_inv _; exact (CoreGrpd C).comp_inv _

/-- Rezk classifying diagram `N^{Rezk}(C)` of a small category `C`. -/
def RezkNerve (C : SmallCat) : SimplicialGrpd where
  G0 := CoreGrpd C
  G1 := CoreArrGrpd C
  G2 := CoreComp2Grpd C
  d0 := { obj := fun a => a.tgt, map := fun α => α.tgtIso, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d1 := { obj := fun a => a.src, map := fun α => α.srcIso, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  s0 :=
    { obj := fun x => ⟨x, x, C.id x⟩
      map := fun i => ⟨i, i, by rw [C.comp_id, C.id_comp]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  d20 :=
    { obj := fun c => ⟨c.x1, c.x2, c.f12⟩
      map := fun α => ⟨α.i1, α.i2, α.comm12⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  d21 :=
    { obj := fun c => ⟨c.x0, c.x2, C.comp c.f12 c.f01⟩
      map := fun α =>
        ⟨α.i0, α.i2, by rw [← C.assoc, α.comm12, C.assoc, α.comm01, ← C.assoc]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  d22 :=
    { obj := fun c => ⟨c.x0, c.x1, c.f01⟩
      map := fun α => ⟨α.i0, α.i1, α.comm01⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  s10 :=
    { obj := fun a => ⟨a.src, a.src, a.tgt, C.id a.src, a.hom⟩
      map := fun α => ⟨α.srcIso, α.srcIso, α.tgtIso, by rw [C.comp_id, C.id_comp], α.comm⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  s11 :=
    { obj := fun a => ⟨a.src, a.tgt, a.tgt, a.hom, C.id a.tgt⟩
      map := fun α => ⟨α.srcIso, α.tgtIso, α.tgtIso, α.comm, by rw [C.comp_id, C.id_comp]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  d0_s0 := rfl
  d1_s0 := rfl
  d0_d22_eq_d1_d20 := rfl
  d1_d21_eq_d1_d22 := rfl
  d0_d21_eq_d0_d20 := rfl
  d20_s10 := rfl
  d21_s10 := by
    have ext : ∀ {F K : GrpdFunctor (CoreArrGrpd C) (CoreArrGrpd C)} (hobj : F.obj = K.obj),
        (∀ a b α, (CoreArrGrpd C).comp (eqToHom (congrFun hobj b)) (F.map α) =
                  (CoreArrGrpd C).comp (K.map α) (eqToHom (congrFun hobj a))) → F = K := by
      intro F K hobj hmap; cases F; cases K; dsimp only at hobj hmap; subst hobj
      congr 1; funext a b α; have h := hmap a b α
      simp only [eqToHom, (CoreArrGrpd C).id_comp, (CoreArrGrpd C).comp_id] at h; exact h
    exact ext
      (funext fun a => by cases a; simp only [compGrpdFunctor, idGrpdFunctor, C.comp_id]; rfl)
      (fun a b α => by
      have hsrc : ∀ (x : CatArr C) (h : CatArr.mk x.src x.tgt (C.comp x.hom (C.id x.src)) = x),
          (@eqToHom (CoreArrGrpd C) _ _ h).srcIso = (CoreGrpd C).id x.src := fun x h => by
        cases x with | mk s t f =>
        have hf : C.comp f (C.id s) = f := C.comp_id f
        generalize C.comp f (C.id s) = f' at h hf
        subst hf; rfl
      have htgt : ∀ (x : CatArr C) (h : CatArr.mk x.src x.tgt (C.comp x.hom (C.id x.src)) = x),
          (@eqToHom (CoreArrGrpd C) _ _ h).tgtIso = (CoreGrpd C).id x.tgt := fun x h => by
        cases x with | mk s t f =>
        have hf : C.comp f (C.id s) = f := C.comp_id f
        generalize C.comp f (C.id s) = f' at h hf
        subst hf; rfl
      dsimp only [CoreArrGrpd, compGrpdFunctor, idGrpdFunctor]
      congr 1
      · erw [hsrc b, hsrc a, (CoreGrpd C).id_comp, (CoreGrpd C).comp_id]
      · erw [htgt b, htgt a, (CoreGrpd C).id_comp, (CoreGrpd C).comp_id])
  d22_s10 := rfl
  d20_s11 := rfl
  d21_s11 := by
    have ext : ∀ {F K : GrpdFunctor (CoreArrGrpd C) (CoreArrGrpd C)} (hobj : F.obj = K.obj),
        (∀ a b α, (CoreArrGrpd C).comp (eqToHom (congrFun hobj b)) (F.map α) =
                  (CoreArrGrpd C).comp (K.map α) (eqToHom (congrFun hobj a))) → F = K := by
      intro F K hobj hmap; cases F; cases K; dsimp only at hobj hmap; subst hobj
      congr 1; funext a b α; have h := hmap a b α
      simp only [eqToHom, (CoreArrGrpd C).id_comp, (CoreArrGrpd C).comp_id] at h; exact h
    exact ext
      (funext fun a => by cases a; simp only [compGrpdFunctor, idGrpdFunctor, C.id_comp]; rfl)
      (fun a b α => by
      have hsrc : ∀ (x : CatArr C) (h : CatArr.mk x.src x.tgt (C.comp (C.id x.tgt) x.hom) = x),
          (@eqToHom (CoreArrGrpd C) _ _ h).srcIso = (CoreGrpd C).id x.src := fun x h => by
        cases x with | mk s t f =>
        have hf : C.comp (C.id t) f = f := C.id_comp f
        generalize C.comp (C.id t) f = f' at h hf
        subst hf; rfl
      have htgt : ∀ (x : CatArr C) (h : CatArr.mk x.src x.tgt (C.comp (C.id x.tgt) x.hom) = x),
          (@eqToHom (CoreArrGrpd C) _ _ h).tgtIso = (CoreGrpd C).id x.tgt := fun x h => by
        cases x with | mk s t f =>
        have hf : C.comp (C.id t) f = f := C.id_comp f
        generalize C.comp (C.id t) f = f' at h hf
        subst hf; rfl
      dsimp only [CoreArrGrpd, compGrpdFunctor, idGrpdFunctor]
      congr 1
      · erw [hsrc b, hsrc a, (CoreGrpd C).id_comp, (CoreGrpd C).comp_id]
      · erw [htgt b, htgt a, (CoreGrpd C).id_comp, (CoreGrpd C).comp_id])
  d22_s11 := rfl

/-- Canonical inclusion `N(C) → N^{Rezk}(C)` from the discrete nerve to the Rezk nerve. -/
def nerveToRezk (C : SmallCat) : SimplicialGrpdMap (DiscreteNerve C) (RezkNerve C) where
  f0 := { obj := fun x => x, map := fun h => eqToHom h.down, map_id := fun _ => rfl, map_comp := fun g f => by cases f.down; cases g.down; exact ((CoreGrpd C).id_comp _).symm }
  f1 := { obj := fun a => a, map := fun h => eqToHom h.down, map_id := fun _ => rfl, map_comp := fun g f => by cases f.down; cases g.down; exact ((CoreArrGrpd C).id_comp _).symm }
  f2 := { obj := fun c => c, map := fun h => eqToHom h.down, map_id := fun _ => rfl, map_comp := fun g f => by cases f.down; cases g.down; exact ((CoreComp2Grpd C).id_comp _).symm }
  comm_d0 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)
  comm_d1 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)
  comm_s0 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)
  comm_d20 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)
  comm_d21 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)
  comm_d22 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)
  comm_s10 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)
  comm_s11 := by
    have ext : ∀ {G H : Grpd} {F K : GrpdFunctor G H} (h : F.obj = K.obj),
        (∀ a b (f : G.Hom a b), H.comp (eqToHom (congrFun h b)) (F.map f) = H.comp (K.map f) (eqToHom (congrFun h a))) → F = K := by
      intro G H F K h hm; cases F; cases K; dsimp only at h hm; subst h; congr 1; funext a b f; have t := hm a b f; simp only [eqToHom, H.id_comp, H.comp_id] at t; exact t
    exact ext rfl (fun _ _ h => by cases h.down; rfl)

/-- The walking isomorphism `I = {false ≅ true}` (indiscrete groupoid on `Bool`). -/
def WalkingIsoCat : SmallCat where
  Obj := Bool
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The ordinal category `[2] = (0 → 1 → 2)`. -/
def Ordinal2Cat : SmallCat where
  Obj := Fin 3
  Hom i j := PLift (i.val ≤ j.val)
  id i := ⟨Nat.le_refl i.val⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Edges of the 2-spine `Λ²₁ = Δ¹ ∪_{Δ⁰} Δ¹` (identities plus `0 → 1` and `1 → 2`, no `0 → 2`). -/
structure Spine2Edge where
  src : Fin 3
  tgt : Fin 3
  le : src.val ≤ tgt.val
  step : tgt.val ≤ src.val + 1

/-- Degenerate 2-simplices of the 2-spine `Λ²₁`. -/
structure Spine2Tri where
  x0 : Fin 3
  x1 : Fin 3
  x2 : Fin 3
  le01 : x0.val ≤ x1.val
  le12 : x1.val ≤ x2.val
  degen : x0 = x1 ∨ x1 = x2
  step02 : x2.val ≤ x0.val + 1

/-- The 2-spine `Λ²₁` as a discrete simplicial groupoid. -/
def Spine2 : SimplicialGrpd where
  G0 := DiscreteGrpd (Fin 3)
  G1 := DiscreteGrpd Spine2Edge
  G2 := DiscreteGrpd Spine2Tri
  d0 := { obj := fun e => e.tgt, map := fun h => ⟨congrArg Spine2Edge.tgt h.down⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d1 := { obj := fun e => e.src, map := fun h => ⟨congrArg Spine2Edge.src h.down⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  s0 := { obj := fun x => ⟨x, x, Nat.le_refl _, Nat.le_succ _⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d20 := { obj := fun t => ⟨t.x1, t.x2, t.le12, by have := t.le01; have := t.step02; omega⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d21 := { obj := fun t => ⟨t.x0, t.x2, Nat.le_trans t.le01 t.le12, t.step02⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d22 := { obj := fun t => ⟨t.x0, t.x1, t.le01, by have := t.le12; have := t.step02; omega⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  s10 := { obj := fun e => ⟨e.src, e.src, e.tgt, Nat.le_refl _, e.le, Or.inl rfl, e.step⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  s11 := { obj := fun e => ⟨e.src, e.tgt, e.tgt, e.le, Nat.le_refl _, Or.inr rfl, e.step⟩, map := fun h => ⟨by cases h.down; rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  d0_s0 := rfl
  d1_s0 := rfl
  d0_d22_eq_d1_d20 := rfl
  d1_d21_eq_d1_d22 := rfl
  d0_d21_eq_d0_d20 := rfl
  d20_s10 := rfl
  d21_s10 := rfl
  d22_s10 := rfl
  d20_s11 := rfl
  d21_s11 := rfl
  d22_s11 := rfl

theorem main :
    (∀ (L : CSSReflection) (W W_hat : SimplicialGrpd) (j : SimplicialGrpdMap W W_hat),
      IsSegal W → IsSegal W_hat → IsComplete W_hat → IsDKEquiv j →
      IsFullyFaithful (L.unit W)) ∧
    (∀ (C : SmallCat),
      IsSegal (DiscreteNerve C) ∧
      IsSegal (RezkNerve C) ∧
      IsComplete (RezkNerve C) ∧
      IsDKEquiv (nerveToRezk C) ∧
      (∀ x y : C.Obj, Nonempty (GrpdEquiv (MapGrpd (RezkNerve C) x y) (DiscreteGrpd (C.Hom x y))))) ∧
    (IsSegal (DiscreteNerve WalkingIsoCat) ∧
     ¬ IsComplete (DiscreteNerve WalkingIsoCat) ∧
     IsComplete (RezkNerve WalkingIsoCat) ∧
     ¬ (∃ e : GrpdEquiv (DiscreteNerve WalkingIsoCat).G0 (RezkNerve WalkingIsoCat).G0,
          e.toFun = (nerveToRezk WalkingIsoCat).f0) ∧
     IsDKEquiv (nerveToRezk WalkingIsoCat)) ∧
    (¬ IsSegal Spine2 ∧
     ¬ Nonempty (GrpdEquiv
         (MapGrpd Spine2 ⟨0, by omega⟩ ⟨2, by omega⟩)
         (MapGrpd (RezkNerve Ordinal2Cat) ⟨0, by omega⟩ ⟨2, by omega⟩))) := by
  sorry

end OMA.S_mo_440037
