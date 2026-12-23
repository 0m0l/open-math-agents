import Mathlib.Logic.Equiv.Defs

/-!
# Weak Colimits of Weak and Strict Presheaves in Groupoids (mo-42030)

Let `C` be a small category. Consider the 2-category `StrPSh C` of strict
presheaves `C^op -> Grpd` with strict natural transformations and modifications,
and the 2-category `PsPSh C` of weak presheaves (pseudofunctors) `C^op -> Grpd`
with pseudonatural (weak) transformations and modifications.

The canonical inclusion 2-functor `incl : StrPSh C -> PsPSh C` is faithful on
1-cells, fully faithful on 2-cells, and NOT full on 1-cells (witnessed on the
walking arrow `0 -> 1` by the delooping groupoid `B(Z/2Z)`).

Despite not being full on 1-cells, `incl` preserves all weak colimits
(bicolimits) of diagrams of strict presheaves: for every small diagram `J` and
strict diagram `F : J -> StrPSh C`, the pointwise Grothendieck-localized
bicolimit is a strict presheaf simultaneously serving as a weak colimit in both
`StrPSh C` and `PsPSh C`, and consequently every weak colimit in `StrPSh C` is
preserved by `incl`.
-/

namespace OMA.S_mo_42030

/-! ### Small Categories and Groupoids -/

structure SmallCat where
  Obj : Type
  Mor : Obj → Obj → Type
  id : (x : Obj) → Mor x x
  comp : {x y z : Obj} → Mor x y → Mor y z → Mor x z
  id_comp : {x y : Obj} → (f : Mor x y) → comp (id x) f = f
  comp_id : {x y : Obj} → (f : Mor x y) → comp f (id y) = f
  assoc : {w x y z : Obj} → (f : Mor w x) → (g : Mor x y) → (h : Mor y z) →
    comp (comp f g) h = comp f (comp g h)

structure Grpd extends SmallCat where
  inv : {x y : Obj} → Mor x y → Mor y x
  comp_inv : {x y : Obj} → (f : Mor x y) → comp f (inv f) = id x
  inv_comp : {x y : Obj} → (f : Mor x y) → comp (inv f) f = id y

def eqToMor {G : Grpd} {x y : G.Obj} (h : x = y) : G.Mor x y :=
  h ▸ G.id x

structure GrpdFun (G H : Grpd) where
  obj : G.Obj → H.Obj
  map : {x y : G.Obj} → G.Mor x y → H.Mor (obj x) (obj y)
  map_id : (x : G.Obj) → map (G.id x) = H.id (obj x)
  map_comp : {x y z : G.Obj} → (f : G.Mor x y) → (g : G.Mor y z) →
    map (G.comp f g) = H.comp (map f) (map g)

abbrev GrpdFun.idFun (G : Grpd) : GrpdFun G G where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

abbrev GrpdFun.compFun {G H K : Grpd} (F : GrpdFun G H) (E : GrpdFun H K) : GrpdFun G K where
  obj := fun x => E.obj (F.obj x)
  map := fun f => E.map (F.map f)
  map_id := fun x => by rw [F.map_id, E.map_id]
  map_comp := fun f g => by rw [F.map_comp, E.map_comp]

abbrev eqToMor_trans {G : Grpd} {x y z : G.Obj} (h1 : x = y) (h2 : y = z) :
    G.comp (eqToMor h1) (eqToMor h2) = eqToMor (h1.trans h2) := by
  cases h1; cases h2; exact G.id_comp _

abbrev eqToMor_map {G H : Grpd} (F : GrpdFun G H) {x y : G.Obj} (h : x = y) :
    F.map (eqToMor h) = eqToMor (congrArg F.obj h) := by
  cases h; exact F.map_id _

structure GrpdNat {G H : Grpd} (F E : GrpdFun G H) where
  app : (x : G.Obj) → H.Mor (F.obj x) (E.obj x)
  nat : {x y : G.Obj} → (f : G.Mor x y) →
    H.comp (F.map f) (app y) = H.comp (app x) (E.map f)

/-! ### 2-Category of Strict Presheaves in Groupoids -/

structure StrPSh (C : SmallCat) where
  obj : C.Obj → Grpd
  map : {c' c : C.Obj} → C.Mor c' c → GrpdFun (obj c) (obj c')
  map_id_obj : (c : C.Obj) → (x : (obj c).Obj) → (map (C.id c)).obj x = x
  map_id_mor : (c : C.Obj) → {x y : (obj c).Obj} → (φ : (obj c).Mor x y) →
    (obj c).comp ((map (C.id c)).map φ) (eqToMor (map_id_obj c y)) =
    (obj c).comp (eqToMor (map_id_obj c x)) φ
  map_comp_obj : {c'' c' c : C.Obj} → (f : C.Mor c'' c') → (g : C.Mor c' c) →
    (x : (obj c).Obj) → (map (C.comp f g)).obj x = (map f).obj ((map g).obj x)
  map_comp_mor : {c'' c' c : C.Obj} → (f : C.Mor c'' c') → (g : C.Mor c' c) →
    {x y : (obj c).Obj} → (φ : (obj c).Mor x y) →
    (obj c'').comp ((map (C.comp f g)).map φ) (eqToMor (map_comp_obj f g y)) =
    (obj c'').comp (eqToMor (map_comp_obj f g x)) ((map f).map ((map g).map φ))

structure StrNat {C : SmallCat} (P Q : StrPSh C) where
  comp : (c : C.Obj) → GrpdFun (P.obj c) (Q.obj c)
  nat_obj : {c' c : C.Obj} → (f : C.Mor c' c) → (x : (P.obj c).Obj) →
    (Q.map f).obj ((comp c).obj x) = (comp c').obj ((P.map f).obj x)
  nat_mor : {c' c : C.Obj} → (f : C.Mor c' c) → {x y : (P.obj c).Obj} →
    (φ : (P.obj c).Mor x y) →
    (Q.obj c').comp ((Q.map f).map ((comp c).map φ)) (eqToMor (nat_obj f y)) =
    (Q.obj c').comp (eqToMor (nat_obj f x)) ((comp c').map ((P.map f).map φ))

structure StrMod {C : SmallCat} {P Q : StrPSh C} (α β : StrNat P Q) where
  atObj : (c : C.Obj) → GrpdNat (α.comp c) (β.comp c)
  mod_nat : {c' c : C.Obj} → (f : C.Mor c' c) → (x : (P.obj c).Obj) →
    (Q.obj c').comp ((Q.map f).map ((atObj c).app x)) (eqToMor (β.nat_obj f x)) =
    (Q.obj c').comp (eqToMor (α.nat_obj f x)) ((atObj c').app ((P.map f).obj x))

/-! ### 2-Category of Weak Presheaves (Pseudofunctors) in Groupoids -/

structure PsPSh (C : SmallCat) where
  obj : C.Obj → Grpd
  map : {c' c : C.Obj} → C.Mor c' c → GrpdFun (obj c) (obj c')
  unitIso : (c : C.Obj) → (x : (obj c).Obj) →
    (obj c).Mor ((map (C.id c)).obj x) x
  unitIso_nat : (c : C.Obj) → {x y : (obj c).Obj} → (φ : (obj c).Mor x y) →
    (obj c).comp ((map (C.id c)).map φ) (unitIso c y) =
    (obj c).comp (unitIso c x) φ
  compIso : {c'' c' c : C.Obj} → (f : C.Mor c'' c') → (g : C.Mor c' c) →
    (x : (obj c).Obj) →
    (obj c'').Mor ((map (C.comp f g)).obj x) ((map f).obj ((map g).obj x))
  compIso_nat : {c'' c' c : C.Obj} → (f : C.Mor c'' c') → (g : C.Mor c' c) →
    {x y : (obj c).Obj} → (φ : (obj c).Mor x y) →
    (obj c'').comp ((map (C.comp f g)).map φ) (compIso f g y) =
    (obj c'').comp (compIso f g x) ((map f).map ((map g).map φ))

structure PsNat {C : SmallCat} (P Q : PsPSh C) where
  comp : (c : C.Obj) → GrpdFun (P.obj c) (Q.obj c)
  coh : {c' c : C.Obj} → (f : C.Mor c' c) → (x : (P.obj c).Obj) →
    (Q.obj c').Mor ((Q.map f).obj ((comp c).obj x)) ((comp c').obj ((P.map f).obj x))
  coh_nat : {c' c : C.Obj} → (f : C.Mor c' c) → {x y : (P.obj c).Obj} →
    (φ : (P.obj c).Mor x y) →
    (Q.obj c').comp ((Q.map f).map ((comp c).map φ)) (coh f y) =
    (Q.obj c').comp (coh f x) ((comp c').map ((P.map f).map φ))
  coh_id : (c : C.Obj) → (x : (P.obj c).Obj) →
    (Q.obj c).comp (coh (C.id c) x) ((comp c).map (P.unitIso c x)) =
    Q.unitIso c ((comp c).obj x)
  coh_comp : {c'' c' c : C.Obj} → (f : C.Mor c'' c') → (g : C.Mor c' c) →
    (x : (P.obj c).Obj) →
    (Q.obj c'').comp (coh (C.comp f g) x) ((comp c'').map (P.compIso f g x)) =
    (Q.obj c'').comp (Q.compIso f g ((comp c).obj x))
      ((Q.obj c'').comp ((Q.map f).map (coh g x)) (coh f ((P.map g).obj x)))

structure PsMod {C : SmallCat} {P Q : PsPSh C} (α β : PsNat P Q) where
  atObj : (c : C.Obj) → GrpdNat (α.comp c) (β.comp c)
  mod_coh : {c' c : C.Obj} → (f : C.Mor c' c) → (x : (P.obj c).Obj) →
    (Q.obj c').comp ((Q.map f).map ((atObj c).app x)) (β.coh f x) =
    (Q.obj c').comp (α.coh f x) ((atObj c').app ((P.map f).obj x))

/-! ### Canonical Inclusion 2-Functor StrPSh C -> PsPSh C -/

abbrev inclObj {C : SmallCat} (P : StrPSh C) : PsPSh C where
  obj := P.obj
  map := P.map
  unitIso := fun c x => eqToMor (P.map_id_obj c x)
  unitIso_nat := P.map_id_mor
  compIso := fun f g x => eqToMor (P.map_comp_obj f g x)
  compIso_nat := P.map_comp_mor

abbrev inclNat {C : SmallCat} {P Q : StrPSh C} (α : StrNat P Q) :
    PsNat (inclObj P) (inclObj Q) where
  comp := α.comp
  coh := fun f x => eqToMor (α.nat_obj f x)
  coh_nat := α.nat_mor
  coh_id := fun c x => by
    change (Q.obj c).comp (eqToMor _) ((α.comp c).map (eqToMor _)) = eqToMor _
    rw [eqToMor_map, eqToMor_trans]
  coh_comp := fun f g x => by
    change (Q.obj _).comp (eqToMor _) ((α.comp _).map (eqToMor _)) =
      (Q.obj _).comp (eqToMor _)
        ((Q.obj _).comp ((Q.map f).map (eqToMor _)) (eqToMor _))
    rw [eqToMor_map, eqToMor_trans, eqToMor_map, eqToMor_trans, eqToMor_trans]

def inclMod {C : SmallCat} {P Q : StrPSh C} {α β : StrNat P Q} (μ : StrMod α β) :
    PsMod (inclNat α) (inclNat β) where
  atObj := μ.atObj
  mod_coh := μ.mod_nat

/-! ### Diagrams, Pseudococones, and Weak Colimits (Bicolimits) -/

structure StrDiag (J C : SmallCat) where
  obj : J.Obj → StrPSh C
  map : {j j' : J.Obj} → J.Mor j j' → StrNat (obj j) (obj j')
  map_id_obj : (j : J.Obj) → (c : C.Obj) → (x : ((obj j).obj c).Obj) →
    ((map (J.id j)).comp c).obj x = x
  map_id_mor : (j : J.Obj) → (c : C.Obj) → {x y : ((obj j).obj c).Obj} →
    (φ : ((obj j).obj c).Mor x y) →
    ((obj j).obj c).comp (((map (J.id j)).comp c).map φ) (eqToMor (map_id_obj j c y)) =
    ((obj j).obj c).comp (eqToMor (map_id_obj j c x)) φ
  map_comp_obj : {j j' j'' : J.Obj} → (u : J.Mor j j') → (v : J.Mor j' j'') →
    (c : C.Obj) → (x : ((obj j).obj c).Obj) →
    ((map (J.comp u v)).comp c).obj x = ((map v).comp c).obj (((map u).comp c).obj x)
  map_comp_mor : {j j' j'' : J.Obj} → (u : J.Mor j j') → (v : J.Mor j' j'') →
    (c : C.Obj) → {x y : ((obj j).obj c).Obj} → (φ : ((obj j).obj c).Mor x y) →
    ((obj j'').obj c).comp (((map (J.comp u v)).comp c).map φ)
      (eqToMor (map_comp_obj u v c y)) =
    ((obj j'').obj c).comp (eqToMor (map_comp_obj u v c x))
      (((map v).comp c).map (((map u).comp c).map φ))

abbrev StrNat.compNat {C : SmallCat} {P Q R : StrPSh C}
    (α : StrNat P Q) (β : StrNat Q R) : StrNat P R where
  comp := fun c => GrpdFun.compFun (α.comp c) (β.comp c)
  nat_obj := fun f x =>
    (β.nat_obj f ((α.comp _).obj x)).trans (congrArg (β.comp _).obj (α.nat_obj f x))
  nat_mor := fun {_ _} f {_ _} φ => by
    rw [← eqToMor_trans (β.nat_obj f _) (congrArg (β.comp _).obj (α.nat_obj f _)),
        ← eqToMor_map (β.comp _) (α.nat_obj f _), ← (R.obj _).assoc, β.nat_mor f ((α.comp _).map φ),
        (R.obj _).assoc, ← (β.comp _).map_comp, α.nat_mor f φ, (β.comp _).map_comp,
        ← (R.obj _).assoc, eqToMor_map (β.comp _) (α.nat_obj f _), eqToMor_trans]

abbrev PsNat.compNat {C : SmallCat} {P Q R : PsPSh C}
    (α : PsNat P Q) (β : PsNat Q R) : PsNat P R where
  comp := fun c => GrpdFun.compFun (α.comp c) (β.comp c)
  coh := fun f x =>
    (R.obj _).comp (β.coh f ((α.comp _).obj x)) ((β.comp _).map (α.coh f x))
  coh_nat := fun {_ _} f {_ _} φ => by
    rw [← (R.obj _).assoc, β.coh_nat f ((α.comp _).map φ),
        (R.obj _).assoc, ← (β.comp _).map_comp, α.coh_nat f φ,
        (β.comp _).map_comp, ← (R.obj _).assoc]
  coh_id := fun c x => by
    rw [(R.obj c).assoc, ← (β.comp c).map_comp, α.coh_id c x, β.coh_id c ((α.comp c).obj x)]
  coh_comp := fun f g x => by
    rw [(R.obj _).assoc, ← (β.comp _).map_comp, α.coh_comp f g x,
        (β.comp _).map_comp, (β.comp _).map_comp, ← (R.obj _).assoc,
        β.coh_comp f g ((α.comp _).obj x)]
    rw [(R.obj _).assoc, (R.obj _).assoc]
    congr 1
    rw [(R.map f).map_comp, (R.obj _).assoc]
    congr 1
    rw [← (R.obj _).assoc, ← β.coh_nat f (α.coh g x), (R.obj _).assoc]

structure StrPsCocone {J C : SmallCat} (F : StrDiag J C) (G : StrPSh C) where
  leg : (j : J.Obj) → StrNat (F.obj j) G
  coh : {j j' : J.Obj} → (u : J.Mor j j') → StrMod (StrNat.compNat (F.map u) (leg j')) (leg j)
  coh_id : (j : J.Obj) → (c : C.Obj) → (x : ((F.obj j).obj c).Obj) →
    ((coh (J.id j)).atObj c).app x =
    eqToMor (congrArg ((leg j).comp c).obj (F.map_id_obj j c x))
  coh_comp : {j j' j'' : J.Obj} → (u : J.Mor j j') → (v : J.Mor j' j'') →
    (c : C.Obj) → (x : ((F.obj j).obj c).Obj) →
    (G.obj c).comp
      (eqToMor (congrArg ((leg j'').comp c).obj (F.map_comp_obj u v c x)))
      ((G.obj c).comp
        (((coh v).atObj c).app (((F.map u).comp c).obj x))
        (((coh u).atObj c).app x)) =
    ((coh (J.comp u v)).atObj c).app x

structure StrPsCoconeMod {J C : SmallCat} {F : StrDiag J C} {G : StrPSh C}
    (θ η : StrPsCocone F G) where
  atLeg : (j : J.Obj) → StrMod (θ.leg j) (η.leg j)
  compat : {j j' : J.Obj} → (u : J.Mor j j') → (c : C.Obj) →
    (x : ((F.obj j).obj c).Obj) →
    (G.obj c).comp (((atLeg j').atObj c).app (((F.map u).comp c).obj x))
      (((η.coh u).atObj c).app x) =
    (G.obj c).comp (((θ.coh u).atObj c).app x) (((atLeg j).atObj c).app x)

structure PsPsCocone {J C : SmallCat} (F : StrDiag J C) (G : PsPSh C) where
  leg : (j : J.Obj) → PsNat (inclObj (F.obj j)) G
  coh : {j j' : J.Obj} → (u : J.Mor j j') →
    PsMod (PsNat.compNat (inclNat (F.map u)) (leg j')) (leg j)
  coh_id : (j : J.Obj) → (c : C.Obj) → (x : ((F.obj j).obj c).Obj) →
    ((coh (J.id j)).atObj c).app x =
    eqToMor (congrArg ((leg j).comp c).obj (F.map_id_obj j c x))
  coh_comp : {j j' j'' : J.Obj} → (u : J.Mor j j') → (v : J.Mor j' j'') →
    (c : C.Obj) → (x : ((F.obj j).obj c).Obj) →
    (G.obj c).comp
      (eqToMor (congrArg ((leg j'').comp c).obj (F.map_comp_obj u v c x)))
      ((G.obj c).comp
        (((coh v).atObj c).app (((F.map u).comp c).obj x))
        (((coh u).atObj c).app x)) =
    ((coh (J.comp u v)).atObj c).app x

structure PsPsCoconeMod {J C : SmallCat} {F : StrDiag J C} {G : PsPSh C}
    (θ η : PsPsCocone F G) where
  atLeg : (j : J.Obj) → PsMod (θ.leg j) (η.leg j)
  compat : {j j' : J.Obj} → (u : J.Mor j j') → (c : C.Obj) →
    (x : ((F.obj j).obj c).Obj) →
    (G.obj c).comp (((atLeg j').atObj c).app (((F.map u).comp c).obj x))
      (((η.coh u).atObj c).app x) =
    (G.obj c).comp (((θ.coh u).atObj c).app x) (((atLeg j).atObj c).app x)

def inclCocone {J C : SmallCat} {F : StrDiag J C} {W : StrPSh C}
    (κ : StrPsCocone F W) : PsPsCocone F (inclObj W) where
  leg := fun j => inclNat (κ.leg j)
  coh := fun u =>
    { atObj := (κ.coh u).atObj
      mod_coh := fun f x => by
        dsimp only
        rw [eqToMor_map, eqToMor_trans]
        exact (κ.coh u).mod_nat f x }
  coh_id := κ.coh_id
  coh_comp := κ.coh_comp

/-! ### Restriction Along a Cocone and Weak Colimit (Bicolimit) Universal Property -/

abbrev restrictStr {J C : SmallCat} {F : StrDiag J C} {W G : StrPSh C}
    (κ : StrPsCocone F W) (α : StrNat W G) : StrPsCocone F G where
  leg := fun j => StrNat.compNat (κ.leg j) α
  coh := fun u =>
    { atObj := fun c =>
        { app := fun x => (α.comp c).map (((κ.coh u).atObj c).app x)
          nat := fun φ => by
            rw [← (α.comp c).map_comp, ← (α.comp c).map_comp]
            exact congrArg (α.comp c).map (((κ.coh u).atObj c).nat φ) }
      mod_nat := fun f x => by
        rw [← eqToMor_trans (α.nat_obj f _) (congrArg (α.comp _).obj ((κ.leg _).nat_obj f x)),
            ← eqToMor_map (α.comp _) ((κ.leg _).nat_obj f x), ← (G.obj _).assoc,
            α.nat_mor f (((κ.coh u).atObj _).app x), (G.obj _).assoc,
            ← (α.comp _).map_comp, (κ.coh u).mod_nat f x, (α.comp _).map_comp,
            ← (G.obj _).assoc, eqToMor_map (α.comp _) ((StrNat.compNat (F.map u) (κ.leg _)).nat_obj f x),
            eqToMor_trans] }
  coh_id := fun j c x => by
    dsimp only
    rw [κ.coh_id j c x, eqToMor_map]
  coh_comp := fun u v c x => by
    dsimp only
    rw [← κ.coh_comp u v c x, (α.comp c).map_comp, (α.comp c).map_comp, eqToMor_map]

def restrictStrMod {J C : SmallCat} {F : StrDiag J C} {W G : StrPSh C}
    (κ : StrPsCocone F W) {α β : StrNat W G} (μ : StrMod α β) :
    StrPsCoconeMod (restrictStr κ α) (restrictStr κ β) where
  atLeg := fun j =>
    { atObj := fun c =>
        { app := fun x => (μ.atObj c).app (((κ.leg j).comp c).obj x)
          nat := fun φ => (μ.atObj c).nat (((κ.leg j).comp c).map φ) }
      mod_nat := fun f x => by
        rw [← eqToMor_trans (β.nat_obj f _) (congrArg (β.comp _).obj ((κ.leg j).nat_obj f x)),
            ← eqToMor_map (β.comp _) ((κ.leg j).nat_obj f x), ← (G.obj _).assoc,
            μ.mod_nat f (((κ.leg j).comp _).obj x), (G.obj _).assoc,
            ← (μ.atObj _).nat (eqToMor ((κ.leg j).nat_obj f x)),
            ← (G.obj _).assoc, eqToMor_map (α.comp _) ((κ.leg j).nat_obj f x), eqToMor_trans] }
  compat := fun u c x => ((μ.atObj c).nat (((κ.coh u).atObj c).app x)).symm

abbrev restrictPs {J C : SmallCat} {F : StrDiag J C} {W G : PsPSh C}
    (κ : PsPsCocone F W) (α : PsNat W G) : PsPsCocone F G where
  leg := fun j => PsNat.compNat (κ.leg j) α
  coh := fun u =>
    { atObj := fun c =>
        { app := fun x => (α.comp c).map (((κ.coh u).atObj c).app x)
          nat := fun φ => by
            rw [← (α.comp c).map_comp, ← (α.comp c).map_comp]
            exact congrArg (α.comp c).map (((κ.coh u).atObj c).nat φ) }
      mod_coh := fun f x => by
        rw [← (G.obj _).assoc, α.coh_nat f (((κ.coh u).atObj _).app x),
            (G.obj _).assoc, ← (α.comp _).map_comp, (κ.coh u).mod_coh f x,
            (α.comp _).map_comp, ← (G.obj _).assoc]
        congr 1
        rw [(α.comp _).map_comp, ← (G.obj _).assoc] }
  coh_id := fun j c x => by
    change (α.comp c).map (((κ.coh (J.id j)).atObj c).app x) = eqToMor _
    rw [κ.coh_id j c x, eqToMor_map]
  coh_comp := fun u v c x => by
    change (G.obj c).comp (eqToMor _)
        ((G.obj c).comp ((α.comp c).map (((κ.coh v).atObj c).app _))
          ((α.comp c).map (((κ.coh u).atObj c).app x))) =
      (α.comp c).map (((κ.coh (J.comp u v)).atObj c).app x)
    rw [← κ.coh_comp u v c x, (α.comp c).map_comp, (α.comp c).map_comp, eqToMor_map]

def restrictPsMod {J C : SmallCat} {F : StrDiag J C} {W G : PsPSh C}
    (κ : PsPsCocone F W) {α β : PsNat W G} (μ : PsMod α β) :
    PsPsCoconeMod (restrictPs κ α) (restrictPs κ β) where
  atLeg := fun j =>
    { atObj := fun c =>
        { app := fun x => (μ.atObj c).app (((κ.leg j).comp c).obj x)
          nat := fun φ => (μ.atObj c).nat (((κ.leg j).comp c).map φ) }
      mod_coh := fun f x => by
        rw [← (G.obj _).assoc, μ.mod_coh f (((κ.leg j).comp _).obj x),
            (G.obj _).assoc, ← (μ.atObj _).nat ((κ.leg j).coh f x), ← (G.obj _).assoc] }
  compat := fun u c x => ((μ.atObj c).nat (((κ.coh u).atObj c).app x)).symm

/-- A strict presheaf W with strict pseudococone κ is a weak colimit (bicolimit)
    of F in StrPSh C when restriction along κ is an equivalence of Hom-categories
    (essentially surjective on 1-cells and bijective on 2-cells) for every target G. -/
def IsWeakColimitStr {J C : SmallCat} (F : StrDiag J C)
    (W : StrPSh C) (κ : StrPsCocone F W) : Prop :=
  ∀ (G : StrPSh C),
    (∀ (θ : StrPsCocone F G),
      ∃ (α : StrNat W G), Nonempty (StrPsCoconeMod (restrictStr κ α) θ)) ∧
    (∀ (α β : StrNat W G), Function.Bijective (restrictStrMod κ (α := α) (β := β)))

/-- A weak presheaf W with pseudococone κ is a weak colimit (bicolimit)
    of F in PsPSh C when restriction along κ is an equivalence of Hom-categories
    for every weak presheaf target G. -/
def IsWeakColimitPs {J C : SmallCat} (F : StrDiag J C)
    (W : PsPSh C) (κ : PsPsCocone F W) : Prop :=
  ∀ (G : PsPSh C),
    (∀ (θ : PsPsCocone F G),
      ∃ (α : PsNat W G), Nonempty (PsPsCoconeMod (restrictPs κ α) θ)) ∧
    (∀ (α β : PsNat W G), Function.Bijective (restrictPsMod κ (α := α) (β := β)))

/-! ### Concrete Non-Degenerate Base Category: The Walking Arrow (0 -> 1) -/

def walkArrow : SmallCat where
  Obj := Bool
  Mor := fun a b => PLift (a = b ∨ (a = false ∧ b = true))
  id := fun _ => ⟨Or.inl rfl⟩
  comp := fun {x y z} f g =>
    ⟨match x, y, z, f.down, g.down with
     | false, false, false, _, _ => Or.inl rfl
     | false, false, true, _, _ => Or.inr ⟨rfl, rfl⟩
     | false, true, true, _, _ => Or.inr ⟨rfl, rfl⟩
     | true, true, true, _, _ => Or.inl rfl
     | true, false, _, Or.inl h, _ => Bool.noConfusion h
     | true, false, _, Or.inr h, _ => Bool.noConfusion h.1
     | _, true, false, _, Or.inl h => Bool.noConfusion h
     | _, true, false, _, Or.inr h => Bool.noConfusion h.2⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Main theorem for mo-42030:
    1. The inclusion StrPSh C -> PsPSh C is faithful on 1-cells and fully faithful
       on 2-cells, yet NOT full on 1-cells (witnessed on walkArrow).
    2. For every small diagram F : J -> StrPSh C, there exists a strict presheaf L
       with a strict pseudococone κ that is simultaneously a weak colimit in both
       StrPSh C and PsPSh C.
    3. Consequently, the inclusion StrPSh C -> PsPSh C preserves ALL weak colimits
       of diagrams of strict presheaves.
    4. Concrete non-degenerate witness: there exists a diagram over walkArrow whose
       weak colimit in StrPSh (and PsPSh) has two distinct objects connected by a
       non-trivial morphism. -/
theorem main :
    (∀ (C : SmallCat) (P Q : StrPSh C) (α β : StrNat P Q),
      inclNat α = inclNat β → α = β) ∧
    (∀ (C : SmallCat) (P Q : StrPSh C) (α β : StrNat P Q),
      Function.Bijective (inclMod (α := α) (β := β))) ∧
    (∃ (P Q : StrPSh walkArrow) (α : PsNat (inclObj P) (inclObj Q)),
      ∀ (β : StrNat P Q), inclNat β ≠ α) ∧
    (∀ (J C : SmallCat) (F : StrDiag J C),
      ∃ (L : StrPSh C) (κ : StrPsCocone F L),
        IsWeakColimitStr F L κ ∧ IsWeakColimitPs F (inclObj L) (inclCocone κ)) ∧
    (∀ (J C : SmallCat) (F : StrDiag J C) (W : StrPSh C) (κ : StrPsCocone F W),
      IsWeakColimitStr F W κ → IsWeakColimitPs F (inclObj W) (inclCocone κ)) ∧
    (∃ (F : StrDiag walkArrow walkArrow) (L : StrPSh walkArrow)
      (κ : StrPsCocone F L) (x y : (L.obj false).Obj),
      IsWeakColimitStr F L κ ∧ IsWeakColimitPs F (inclObj L) (inclCocone κ) ∧
      x ≠ y ∧ Nonempty ((L.obj false).Mor x y)) := by
  sorry

end OMA.S_mo_42030
