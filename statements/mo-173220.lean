import Mathlib.Init

/-!
# MathOverflow 173220: When Does a Sheaf of Categories Represent a Homotopy Sheaf?

A sheaf of categories on a Grothendieck site (or topological space) is a category object
in sheaves of sets, which yields a simplicial sheaf via the nerve construction.
This file formalizes from first principles:
1. Small 1-categories, functors, natural isomorphisms, equivalences, gauntness,
   groupoids, and isofibrations.
2. Simplicial sets, the nerve functor, the walking isomorphism J = N(I), and Joyal
   (categorical) equivalences on nerves via J-homotopies.
3. Meet-semilattice Grothendieck sites, sheaves of sets, sheaves of categories,
   the Cech descent category, homotopy descent, and strictifiability of descent cocycles.
4. The main characterization theorem, checkable sufficient conditions (gauntness and
   one-leg isofibration on binary covers), and sharpness witnesses in both directions.
-/

namespace OMA.S_mo_173220

/-! ### 1. Small 1-Categories, Functors, Natural Isomorphisms, and Isofibrations -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

def castHom {C : SmallCat} {x y : C.Obj} (h : x = y) : C.Hom x y :=
  h ▸ C.id x

structure CatIso (C : SmallCat) (x y : C.Obj) where
  hom : C.Hom x y
  inv : C.Hom y x
  hom_inv : C.comp hom inv = C.id x
  inv_hom : C.comp inv hom = C.id y

structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z),
    map (C.comp f g) = D.comp (map f) (map g)

def idFunctor (C : SmallCat) : CatFunctor C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def compFunctor {C D E : SmallCat} (F : CatFunctor C D) (G : CatFunctor D E) :
    CatFunctor C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

structure NatIso {C D : SmallCat} (F G : CatFunctor C D) where
  app : ∀ x : C.Obj, CatIso D (F.obj x) (G.obj x)
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y),
    D.comp (F.map f) (app y).hom = D.comp (app x).hom (G.map f)

structure CatEquivData {C D : SmallCat} (F : CatFunctor C D) where
  inv : CatFunctor D C
  unit : NatIso (compFunctor F inv) (idFunctor C)
  counit : NatIso (compFunctor inv F) (idFunctor D)

def IsEquivFunctor {C D : SmallCat} (F : CatFunctor C D) : Prop :=
  Nonempty (CatEquivData F)

def IsFullyFaithful {C D : SmallCat} (F : CatFunctor C D) : Prop :=
  ∀ (x y : C.Obj),
    (∀ f g : C.Hom x y, F.map f = F.map g → f = g) ∧
    (∀ h : D.Hom (F.obj x) (F.obj y), ∃ f : C.Hom x y, F.map f = h)

def IsGaunt (C : SmallCat) : Prop :=
  ∀ {x y : C.Obj} (e : CatIso C x y), ∃ h : x = y, e.hom = castHom h

def IsGroupoid (C : SmallCat) : Prop :=
  ∀ {x y : C.Obj} (f : C.Hom x y), ∃ g : C.Hom y x,
    C.comp f g = C.id x ∧ C.comp g f = C.id y

structure IsoFibrationData {C D : SmallCat} (F : CatFunctor C D) where
  liftObj : ∀ (x : C.Obj) (y : D.Obj), CatIso D (F.obj x) y → C.Obj
  liftIso : ∀ (x : C.Obj) (y : D.Obj) (e : CatIso D (F.obj x) y),
    CatIso C x (liftObj x y e)
  liftObj_eq : ∀ (x : C.Obj) (y : D.Obj) (e : CatIso D (F.obj x) y),
    F.obj (liftObj x y e) = y
  liftIso_eq : ∀ (x : C.Obj) (y : D.Obj) (e : CatIso D (F.obj x) y),
    D.comp (F.map (liftIso x y e).hom) (castHom (liftObj_eq x y e)) = e.hom

def IsIsoFibration {C D : SmallCat} (F : CatFunctor C D) : Prop :=
  Nonempty (IsoFibrationData F)

/-! ### 2. Simplicial Sets, Nerves, and Joyal Equivalences -/

structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def simplexId (n : Nat) : SimplexHom n n where
  toFun i := i
  mono h := h

def simplexComp {k m n : Nat} (f : SimplexHom k m) (g : SimplexHom m n) :
    SimplexHom k n where
  toFun i := g.toFun (f.toFun i)
  mono h := g.mono (f.mono h)

structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (simplexId n) x = x
  map_comp : ∀ {k m n : Nat} (f : SimplexHom k m) (g : SimplexHom m n) (x : obj n),
    map (simplexComp f g) x = map f (map g x)

structure SSetHom (X Y : SSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (f : SimplexHom m n) (x : X.obj n),
    app m (X.map f x) = Y.map f (app n x)

def sSetId (X : SSet) : SSetHom X X where
  app _ x := x
  naturality _ _ := rfl

def sSetComp {X Y Z : SSet} (f : SSetHom X Y) (g : SSetHom Y Z) : SSetHom X Z where
  app n x := g.app n (f.app n x)
  naturality u x := by rw [f.naturality, g.naturality]

def sSetProd (X Y : SSet) : SSet where
  obj n := X.obj n × Y.obj n
  map f p := (X.map f p.1, Y.map f p.2)
  map_id n p := by
    cases p
    simp [X.map_id, Y.map_id]
  map_comp f g p := by
    cases p
    simp [X.map_comp, Y.map_comp]

structure NerveSimplex (C : SmallCat) (n : Nat) where
  vert : Fin (n + 1) → C.Obj
  edge : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → C.Hom (vert i) (vert j)
  edge_id : ∀ (i : Fin (n + 1)), edge i i (Nat.le_refl i.val) = C.id (vert i)
  edge_comp : ∀ (i j k : Fin (n + 1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    C.comp (edge i j hij) (edge j k hjk) = edge i k (Nat.le_trans hij hjk)

def nerve (C : SmallCat) : SSet where
  obj n := NerveSimplex C n
  map f s :=
    { vert := fun i => s.vert (f.toFun i)
      edge := fun i j hij => s.edge (f.toFun i) (f.toFun j) (f.mono hij)
      edge_id := fun i => s.edge_id (f.toFun i)
      edge_comp := fun i j k hij hjk =>
        s.edge_comp (f.toFun i) (f.toFun j) (f.toFun k) (f.mono hij) (f.mono hjk) }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def nerveMap {C D : SmallCat} (F : CatFunctor C D) : SSetHom (nerve C) (nerve D) where
  app _ s :=
    { vert := fun i => F.obj (s.vert i)
      edge := fun i j hij => F.map (s.edge i j hij)
      edge_id := fun i => by rw [s.edge_id, F.map_id]
      edge_comp := fun i j k hij hjk => by rw [← F.map_comp, s.edge_comp] }
  naturality _ _ := rfl

/-- The walking isomorphism category I = {false <-> true}. -/
def walkingIsoCat : SmallCat where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The simplicial interval J = N(I) for Joyal categorical homotopy. -/
def walkingIsoSSet : SSet := nerve walkingIsoCat

/-- Constant n-simplex at an endpoint b in J = N(I). -/
def walkingIsoEndpoint (b : Bool) (n : Nat) : walkingIsoSSet.obj n where
  vert _ := b
  edge _ _ _ := ()
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := rfl

/-- A J-homotopy between simplicial maps f, g : X -> Y. -/
structure JHomotopy {X Y : SSet} (f g : SSetHom X Y) where
  homotopy : SSetHom (sSetProd X walkingIsoSSet) Y
  at_false : ∀ (n : Nat) (x : X.obj n),
    homotopy.app n (x, walkingIsoEndpoint false n) = f.app n x
  at_true : ∀ (n : Nat) (x : X.obj n),
    homotopy.app n (x, walkingIsoEndpoint true n) = g.app n x

/-- Joyal categorical equivalence between quasicategories (in particular nerves)
    via a J-homotopy inverse. -/
structure JoyalEquivData {X Y : SSet} (f : SSetHom X Y) where
  inv : SSetHom Y X
  unit : JHomotopy (sSetComp f inv) (sSetId X)
  counit : JHomotopy (sSetComp inv f) (sSetId Y)

def IsJoyalEquiv {X Y : SSet} (f : SSetHom X Y) : Prop :=
  Nonempty (JoyalEquivData f)

/-! ### 3. Meet-Semilattice Sites, Sheaves of Sets, and Sheaves of Categories -/

structure MeetSite where
  OpenSet : Type
  le : OpenSet → OpenSet → Prop
  meet : OpenSet → OpenSet → OpenSet
  le_refl : ∀ u, le u u
  le_trans : ∀ {u v w}, le u v → le v w → le u w
  le_antisymm : ∀ {u v}, le u v → le v u → u = v
  meet_le_left : ∀ u v, le (meet u v) u
  meet_le_right : ∀ u v, le (meet u v) v
  le_meet : ∀ {w u v}, le w u → le w v → le w (meet u v)
  Cov : OpenSet → Type
  covIdx : ∀ {u}, Cov u → Type
  covObj : ∀ {u} (c : Cov u), covIdx c → OpenSet
  covLe : ∀ {u} (c : Cov u) (i : covIdx c), le (covObj c i) u

structure PresheafOfSets (S : MeetSite) where
  sect : S.OpenSet → Type
  res : ∀ {u v : S.OpenSet}, S.le v u → sect u → sect v
  res_id : ∀ (u : S.OpenSet) (x : sect u), res (S.le_refl u) x = x
  res_comp : ∀ {u v w : S.OpenSet} (h1 : S.le v u) (h2 : S.le w v) (x : sect u),
    res h2 (res h1 x) = res (S.le_trans h2 h1) x

structure MatchingFamily {S : MeetSite} (P : PresheafOfSets S)
    {u : S.OpenSet} (c : S.Cov u) where
  fam : ∀ i : S.covIdx c, P.sect (S.covObj c i)
  compat : ∀ (i j : S.covIdx c),
    P.res (S.meet_le_left (S.covObj c i) (S.covObj c j)) (fam i) =
    P.res (S.meet_le_right (S.covObj c i) (S.covObj c j)) (fam j)

structure SheafCond {S : MeetSite} (P : PresheafOfSets S) where
  glue : ∀ {u : S.OpenSet} (c : S.Cov u), MatchingFamily P c → P.sect u
  glue_res : ∀ {u : S.OpenSet} (c : S.Cov u) (m : MatchingFamily P c) (i : S.covIdx c),
    P.res (S.covLe c i) (glue c m) = m.fam i
  glue_unique : ∀ {u : S.OpenSet} (c : S.Cov u) (x y : P.sect u),
    (∀ i : S.covIdx c, P.res (S.covLe c i) x = P.res (S.covLe c i) y) → x = y

structure PresheafOfCat (S : MeetSite) where
  cat : S.OpenSet → SmallCat
  res : ∀ {u v : S.OpenSet}, S.le v u → CatFunctor (cat u) (cat v)
  res_id_obj : ∀ (u : S.OpenSet) (x : (cat u).Obj),
    (res (S.le_refl u)).obj x = x
  res_id_map : ∀ (u : S.OpenSet) {x y : (cat u).Obj} (f : (cat u).Hom x y),
    (cat u).comp ((res (S.le_refl u)).map f) (castHom (res_id_obj u y)) =
    (cat u).comp (castHom (res_id_obj u x)) f
  res_comp_obj : ∀ {u v w : S.OpenSet} (h1 : S.le v u) (h2 : S.le w v) (x : (cat u).Obj),
    (res h2).obj ((res h1).obj x) = (res (S.le_trans h2 h1)).obj x
  res_comp_map : ∀ {u v w : S.OpenSet} (h1 : S.le v u) (h2 : S.le w v)
    {x y : (cat u).Obj} (f : (cat u).Hom x y),
    (cat w).comp ((res h2).map ((res h1).map f)) (castHom (res_comp_obj h1 h2 y)) =
    (cat w).comp (castHom (res_comp_obj h1 h2 x)) ((res (S.le_trans h2 h1)).map f)

def objPresheaf {S : MeetSite} (F : PresheafOfCat S) : PresheafOfSets S where
  sect u := (F.cat u).Obj
  res h x := (F.res h).obj x
  res_id u x := F.res_id_obj u x
  res_comp h1 h2 x := F.res_comp_obj h1 h2 x

structure TotalMor (C : SmallCat) where
  src : C.Obj
  tgt : C.Obj
  mor : C.Hom src tgt

def morPresheaf {S : MeetSite} (F : PresheafOfCat S) : PresheafOfSets S where
  sect u := TotalMor (F.cat u)
  res h m :=
    { src := (F.res h).obj m.src
      tgt := (F.res h).obj m.tgt
      mor := (F.res h).map m.mor }
  res_id u m := by
    have mk_eq : ∀ {C : SmallCat} {x1 y1 x2 y2 : C.Obj} {f : C.Hom x1 y1} {g : C.Hom x2 y2}
        (hx : x1 = x2) (hy : y1 = y2),
        C.comp f (castHom hy) = C.comp (castHom hx) g →
        TotalMor.mk x1 y1 f = TotalMor.mk x2 y2 g := by
      intro C x1 y1 x2 y2 f g hx hy hm
      cases hx; cases hy
      simp [castHom, C.id_comp, C.comp_id] at hm
      rw [hm]
    exact mk_eq (F.res_id_obj u m.src) (F.res_id_obj u m.tgt) (F.res_id_map u m.mor)
  res_comp h1 h2 m := by
    have mk_eq : ∀ {C : SmallCat} {x1 y1 x2 y2 : C.Obj} {f : C.Hom x1 y1} {g : C.Hom x2 y2}
        (hx : x1 = x2) (hy : y1 = y2),
        C.comp f (castHom hy) = C.comp (castHom hx) g →
        TotalMor.mk x1 y1 f = TotalMor.mk x2 y2 g := by
      intro C x1 y1 x2 y2 f g hx hy hm
      cases hx; cases hy
      simp [castHom, C.id_comp, C.comp_id] at hm
      rw [hm]
    exact mk_eq (F.res_comp_obj h1 h2 m.src) (F.res_comp_obj h1 h2 m.tgt)
      (F.res_comp_map h1 h2 m.mor)

/-- A sheaf of categories on a meet-semilattice site: a presheaf of categories whose
    presheaf of objects and presheaf of morphisms are both sheaves of sets. -/
structure SheafOfCat (S : MeetSite) extends PresheafOfCat S where
  objSheaf : SheafCond (objPresheaf toPresheafOfCat)
  morSheaf : SheafCond (morPresheaf toPresheafOfCat)

/-! ### 4. Cech Descent Category, Homotopy Descent, and Strictifiability -/

def tripleOverlap (S : MeetSite) {u : S.OpenSet} (c : S.Cov u)
    (i j k : S.covIdx c) : S.OpenSet :=
  S.meet (S.meet (S.covObj c i) (S.covObj c j)) (S.covObj c k)

structure DescObj {S : MeetSite} (F : PresheafOfCat S)
    {u : S.OpenSet} (c : S.Cov u) where
  obj : ∀ i : S.covIdx c, (F.cat (S.covObj c i)).Obj
  phi : ∀ (i j : S.covIdx c),
    CatIso (F.cat (S.meet (S.covObj c i) (S.covObj c j)))
      ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (obj i))
      ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj (obj j))
  phi_diag : ∀ i : S.covIdx c,
    (phi i i).hom = (F.cat (S.meet (S.covObj c i) (S.covObj c i))).id _
  phi_cocycle : ∀ (i j k : S.covIdx c),
    let w := tripleOverlap S c i j k
    let le_ij : S.le w (S.meet (S.covObj c i) (S.covObj c j)) := S.meet_le_left _ _
    let le_jk : S.le w (S.meet (S.covObj c j) (S.covObj c k)) :=
      S.le_meet (S.le_trans (S.meet_le_left _ _) (S.meet_le_right _ _)) (S.meet_le_right _ _)
    let le_ik : S.le w (S.meet (S.covObj c i) (S.covObj c k)) :=
      S.le_meet (S.le_trans (S.meet_le_left _ _) (S.meet_le_left _ _)) (S.meet_le_right _ _)
    let Cw := F.cat w
    let fij := (F.res le_ij).map (phi i j).hom
    let fjk := (F.res le_jk).map (phi j k).hom
    let fik := (F.res le_ik).map (phi i k).hom
    let ci : (F.res le_ij).obj
        ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (obj i)) =
      (F.res le_ik).obj
        ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c k))).obj (obj i)) :=
      (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
    let cj : (F.res le_ij).obj
        ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj (obj j)) =
      (F.res le_jk).obj
        ((F.res (S.meet_le_left (S.covObj c j) (S.covObj c k))).obj (obj j)) :=
      (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
    let ck : (F.res le_jk).obj
        ((F.res (S.meet_le_right (S.covObj c j) (S.covObj c k))).obj (obj k)) =
      (F.res le_ik).obj
        ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c k))).obj (obj k)) :=
      (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
    Cw.comp (Cw.comp fij (castHom cj)) (Cw.comp fjk (castHom ck)) =
    Cw.comp (castHom ci) fik

structure DescHom {S : MeetSite} {F : PresheafOfCat S}
    {u : S.OpenSet} {c : S.Cov u} (X Y : DescObj F c) where
  mor : ∀ i : S.covIdx c, (F.cat (S.covObj c i)).Hom (X.obj i) (Y.obj i)
  compat : ∀ (i j : S.covIdx c),
    let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
    Cij.comp ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map (mor i)) (Y.phi i j).hom =
    Cij.comp (X.phi i j).hom ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map (mor j))

def DescCat {S : MeetSite} (F : PresheafOfCat S)
    {u : S.OpenSet} (c : S.Cov u) : SmallCat where
  Obj := DescObj F c
  Hom X Y := DescHom X Y
  id X :=
    { mor := fun i => (F.cat (S.covObj c i)).id (X.obj i)
      compat := fun i j => by
        dsimp
        rw [(F.res _).map_id, (F.res _).map_id, (F.cat _).id_comp, (F.cat _).comp_id] }
  comp f g :=
    { mor := fun i => (F.cat (S.covObj c i)).comp (f.mor i) (g.mor i)
      compat := fun i j => by
        dsimp
        rw [(F.res _).map_comp, (F.res _).map_comp]
        rw [(F.cat _).comp_assoc, g.compat i j, ← (F.cat _).comp_assoc, f.compat i j,
          (F.cat _).comp_assoc] }
  id_comp f := by
    cases f
    dsimp
    congr
    funext i
    exact (F.cat _).id_comp _
  comp_id f := by
    cases f
    dsimp
    congr
    funext i
    exact (F.cat _).comp_id _
  comp_assoc f g h := by
    cases f; cases g; cases h
    dsimp
    congr
    funext i
    exact (F.cat _).comp_assoc _ _ _

def descComparison {S : MeetSite} (F : PresheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) : CatFunctor (F.cat u) (DescCat F c) where
  obj x :=
    { obj := fun i => (F.res (S.covLe c i)).obj x
      phi := fun i j =>
        let h : (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj
            ((F.res (S.covLe c i)).obj x) =
          (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj
            ((F.res (S.covLe c j)).obj x) :=
          (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
        { hom := castHom h
          inv := castHom h.symm
          hom_inv := by
            have aux : ∀ {C : SmallCat} {a b : C.Obj} (e : a = b),
                C.comp (castHom e) (castHom e.symm) = C.id a := by
              intro C a b e; cases e; exact C.id_comp _
            exact aux h
          inv_hom := by
            have aux : ∀ {C : SmallCat} {a b : C.Obj} (e : a = b),
                C.comp (castHom e.symm) (castHom e) = C.id b := by
              intro C a b e; cases e; exact C.id_comp _
            exact aux h }
      phi_diag := fun i => by
        dsimp
        have h : ((F.res_comp_obj (S.covLe c i)
            (S.meet_le_left (S.covObj c i) (S.covObj c i)) x).trans
            (F.res_comp_obj (S.covLe c i)
            (S.meet_le_right (S.covObj c i) (S.covObj c i)) x).symm) = rfl := rfl
        rw [h]
        rfl
      phi_cocycle := fun i j k => by
        dsimp
        have map_cast : ∀ {C D : SmallCat} (G : CatFunctor C D) {a b : C.Obj} (e : a = b),
            G.map (castHom e) = castHom (congrArg G.obj e) := by
          intro C D G a b e; cases e; exact G.map_id a
        have comp_cast : ∀ {C : SmallCat} {a b d : C.Obj} (e1 : a = b) (e2 : b = d),
            C.comp (castHom e1) (castHom e2) = castHom (e1.trans e2) := by
          intro C a b d e1 e2; cases e1; cases e2; exact C.id_comp _
        rw [map_cast, map_cast, map_cast, comp_cast, comp_cast, comp_cast, comp_cast] }
  map f :=
    { mor := fun i => (F.res (S.covLe c i)).map f
      compat := fun i j => by
        dsimp
        have comp_cast : ∀ {C : SmallCat} {a b d : C.Obj} (e1 : a = b) (e2 : b = d),
            C.comp (castHom e1) (castHom e2) = castHom (e1.trans e2) := by
          intro C a b d e1 e2; cases e1; cases e2; exact C.id_comp _
        have conj_eq : ∀ {C : SmallCat} {a1 b1 a2 b2 m1 m2 : C.Obj}
            (f1 : C.Hom a1 b1) (f2 : C.Hom a2 b2) (g : C.Hom m1 m2)
            (ha1 : a1 = m1) (hb1 : b1 = m2) (ha2 : a2 = m1) (hb2 : b2 = m2),
            C.comp f1 (castHom hb1) = C.comp (castHom ha1) g →
            C.comp f2 (castHom hb2) = C.comp (castHom ha2) g →
            C.comp f1 (castHom (hb1.trans hb2.symm)) =
            C.comp (castHom (ha1.trans ha2.symm)) f2 := by
          intro C a1 b1 a2 b2 m1 m2 f1 f2 g ha1 hb1 ha2 hb2 h1 h2
          cases ha1; cases hb1; cases ha2; cases hb2
          simp [castHom, C.id_comp, C.comp_id] at h1 h2 ⊢
          rw [h1, h2]
        exact conj_eq _ _ _ _ _ _ _
          (F.res_comp_map (S.covLe c i) (S.meet_le_left (S.covObj c i) (S.covObj c j)) f)
          (F.res_comp_map (S.covLe c j) (S.meet_le_right (S.covObj c i) (S.covObj c j)) f) }
  map_id x := by
    dsimp [DescCat]
    congr
    funext i
    exact (F.res _).map_id x
  map_comp f g := by
    dsimp [DescCat]
    congr
    funext i
    exact (F.res _).map_comp f g

/-- A sheaf of categories satisfies homotopy descent (represents a homotopy sheaf in
    the Joyal model structure) if every Cech comparison map induces a Joyal equivalence
    on nerves. -/
def SatisfiesHomotopyDescent {S : MeetSite} (F : SheafOfCat S) : Prop :=
  ∀ (u : S.OpenSet) (c : S.Cov u),
    IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c))

/-- Explicit strictification data for a cover: every descent datum can be split by
    local isomorphisms into a strictly matching family of objects. -/
structure StrictificationData {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) where
  strictFam : DescObj F.toPresheafOfCat c → MatchingFamily (objPresheaf F.toPresheafOfCat) c
  splitIso : ∀ (X : DescObj F.toPresheafOfCat c) (i : S.covIdx c),
    CatIso (F.cat (S.covObj c i)) ((strictFam X).fam i) (X.obj i)
  splitCompat : ∀ (X : DescObj F.toPresheafOfCat c) (i j : S.covIdx c),
    let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
    Cij.comp ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map (splitIso X i).hom)
      (X.phi i j).hom =
    Cij.comp (castHom ((strictFam X).compat i j))
      ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map (splitIso X j).hom)

def HasStrictification {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) : Prop :=
  Nonempty (StrictificationData F u c)

/-- A cover c of u is a binary cover by v0 and v1. -/
structure BinaryCoverData (S : MeetSite) {u : S.OpenSet} (c : S.Cov u)
    (v0 v1 : S.OpenSet) where
  toBool : S.covIdx c → Bool
  ofBool : Bool → S.covIdx c
  left_inv : ∀ i, ofBool (toBool i) = i
  right_inv : ∀ b, toBool (ofBool b) = b
  obj_false : S.covObj c (ofBool false) = v0
  obj_true : S.covObj c (ofBool true) = v1

def IsBinaryCover (S : MeetSite) {u : S.OpenSet} (c : S.Cov u)
    (v0 v1 : S.OpenSet) : Prop :=
  Nonempty (BinaryCoverData S c v0 v1)

/-! ### 5. Main Theorem -/

/-- Complete characterization of when a sheaf of categories satisfies homotopy descent
    (represents a homotopy sheaf in the Joyal model structure):
    (1) Joyal equivalences on nerves coincide with equivalences of 1-categories.
    (2) Every sheaf of categories has automatically fully faithful Cech descent.
    (3) A sheaf of categories satisfies homotopy descent iff every descent datum is
        strictifiable (cocycle-splittable) on every cover.
    (4) Checkable sufficient condition A: every sheaf of gaunt (rigid) categories
        satisfies homotopy descent.
    (5) Checkable sufficient condition B: on any binary cover {v0, v1}, if at least one
        restriction functor to v0 /\ v1 is an isofibration, homotopy descent holds.
    (6) Sharpness in both directions:
        (a) There exists a sheaf of groupoids (sectionwise Kan complex) failing homotopy
            descent.
        (b) There exists a sheaf of categories satisfying homotopy descent on a site with
            a binary cover {v0, v1} whose overlap category is non-gaunt and neither
            restriction functor is an isofibration. -/
theorem main :
    (∀ (C D : SmallCat) (F : CatFunctor C D),
      IsJoyalEquiv (nerveMap F) ↔ IsEquivFunctor F) ∧
    (∀ (S : MeetSite) (F : SheafOfCat S) (u : S.OpenSet) (c : S.Cov u),
      IsFullyFaithful (descComparison F.toPresheafOfCat u c)) ∧
    (∀ (S : MeetSite) (F : SheafOfCat S),
      SatisfiesHomotopyDescent F ↔
      (∀ (u : S.OpenSet) (c : S.Cov u), HasStrictification F u c)) ∧
    (∀ (S : MeetSite) (F : SheafOfCat S),
      (∀ u : S.OpenSet, IsGaunt (F.cat u)) → SatisfiesHomotopyDescent F) ∧
    (∀ (S : MeetSite) (F : SheafOfCat S) (u v0 v1 : S.OpenSet) (c : S.Cov u),
      IsBinaryCover S c v0 v1 →
      (IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∨
       IsIsoFibration (F.res (S.meet_le_right v0 v1))) →
      IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c))) ∧
    ((∃ (S : MeetSite) (F : SheafOfCat S),
      (∀ u : S.OpenSet, IsGroupoid (F.cat u)) ∧ ¬ SatisfiesHomotopyDescent F) ∧
     (∃ (S : MeetSite) (F : SheafOfCat S) (u v0 v1 : S.OpenSet) (c : S.Cov u),
      IsBinaryCover S c v0 v1 ∧
      SatisfiesHomotopyDescent F ∧
      ¬ IsGaunt (F.cat (S.meet v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_right v0 v1)))) := by
  sorry

end OMA.S_mo_173220
