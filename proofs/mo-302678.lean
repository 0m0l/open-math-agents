import OMAStatements.S_mo_302678
import Mathlib

-- Problem: mo-302678
-- Upstream: https://mathoverflow.net/questions/302678
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_302678

open OMA.S_mo_302678

universe u v w

variable {K : Strict2Cat.{u,v,w}}

def CE {A B : K.Obj} {f g f' g' : K.Hom A B}
    (a : K.TwoCell f g) (b : K.TwoCell f' g') : Prop :=
  f = f' ∧ g = g' ∧ HEq a b

theorem ce_rfl {A B : K.Obj} {f g : K.Hom A B} (a : K.TwoCell f g) : CE a a :=
  ⟨rfl, rfl, HEq.rfl⟩

theorem ce_eq {A B : K.Obj} {f g : K.Hom A B} {a b : K.TwoCell f g} (h : a = b) :
    CE a b := h ▸ ce_rfl a

theorem ce_get {A B : K.Obj} {f g : K.Hom A B} {a b : K.TwoCell f g} (h : CE a b) :
    a = b := eq_of_heq h.2.2

theorem ce_symm {A B : K.Obj} {f g f' g' : K.Hom A B}
    {a : K.TwoCell f g} {b : K.TwoCell f' g'} (h : CE a b) : CE b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem ce_trans {A B : K.Obj} {f g f' g' f'' g'' : K.Hom A B}
    {a : K.TwoCell f g} {b : K.TwoCell f' g'} {c : K.TwoCell f'' g''}
    (h : CE a b) (h' : CE b c) : CE a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

instance {A B : K.Obj} {f g f' g' f'' g'' : K.Hom A B} :
    Trans (@CE K A B f g f' g') (@CE K A B f' g' f'' g'') (@CE K A B f g f'' g'') :=
  ⟨ce_trans⟩

theorem ce_id {A B : K.Obj} {f g : K.Hom A B} (h : f = g) :
    CE (eqToTwoCell K h) (K.id2 f) := by
  cases h
  exact ce_rfl _

theorem ce_id' {A B : K.Obj} {f g : K.Hom A B} (h : f = g) :
    CE (eqToTwoCell K h) (K.id2 g) := by
  cases h
  exact ce_rfl _

theorem ce_vcomp {A B : K.Obj} {f g h f' g' h' : K.Hom A B}
    {a : K.TwoCell f g} {b : K.TwoCell g h}
    {a' : K.TwoCell f' g'} {b' : K.TwoCell g' h'}
    (ha : CE a a') (hb : CE b b') :
    CE (K.vcomp a b) (K.vcomp a' b') := by
  rcases ha with ⟨rfl, rfl, ha⟩
  rcases hb with ⟨-, rfl, hb⟩
  cases eq_of_heq ha
  cases eq_of_heq hb
  exact ce_rfl _

theorem ce_L {A B C : K.Obj} (f : K.Hom A B) {g h g' h' : K.Hom B C}
    {a : K.TwoCell g h} {a' : K.TwoCell g' h'} (ha : CE a a') :
    CE (K.whiskerL f a) (K.whiskerL f a') := by
  rcases ha with ⟨rfl, rfl, ha⟩
  cases eq_of_heq ha
  exact ce_rfl _

theorem ce_R {A B C : K.Obj} (f : K.Hom B C) {g h g' h' : K.Hom A B}
    {a : K.TwoCell g h} {a' : K.TwoCell g' h'} (ha : CE a a') :
    CE (K.whiskerR a f) (K.whiskerR a' f) := by
  rcases ha with ⟨rfl, rfl, ha⟩
  cases eq_of_heq ha
  exact ce_rfl _

theorem ce_L' {A B C : K.Obj} {f f' : K.Hom A B} (hf : f = f')
    {g h : K.Hom B C} (a : K.TwoCell g h) :
    CE (K.whiskerL f a) (K.whiskerL f' a) := by
  cases hf
  exact ce_rfl _

theorem ce_R' {A B C : K.Obj} {f f' : K.Hom B C} (hf : f = f')
    {g h : K.Hom A B} (a : K.TwoCell g h) :
    CE (K.whiskerR a f) (K.whiskerR a f') := by
  cases hf
  exact ce_rfl _

theorem ce_post {A B : K.Obj} {f g h : K.Hom A B} (a : K.TwoCell f g) (e : g = h) :
    CE (K.vcomp a (eqToTwoCell K e)) a := by
  cases e
  exact ce_eq (K.vcomp_id2 a)

theorem ce_pre {A B : K.Obj} {f g h : K.Hom A B} (a : K.TwoCell g h) (e : f = g) :
    CE (K.vcomp (eqToTwoCell K e) a) a := by
  cases e
  exact ce_eq (K.id2_vcomp a)

theorem ce_L_id {A B : K.Obj} {f g : K.Hom A B} (a : K.TwoCell f g) :
    CE (K.whiskerL (K.id1 A) a) a := by
  exact ce_trans (ce_symm (ce_post _ _))
    (ce_trans (ce_eq (K.whiskerL_id1 a)) (ce_pre _ _))

theorem ce_R_id {A B : K.Obj} {f g : K.Hom A B} (a : K.TwoCell f g) :
    CE (K.whiskerR a (K.id1 B)) a := by
  exact ce_trans (ce_symm (ce_post _ _))
    (ce_trans (ce_eq (K.whiskerR_id1 a)) (ce_pre _ _))

theorem ce_LL {A B C D : K.Obj} (f : K.Hom A B) (g : K.Hom B C)
    {h i : K.Hom C D} (a : K.TwoCell h i) :
    CE (K.whiskerL (K.comp1 f g) a) (K.whiskerL f (K.whiskerL g a)) := by
  exact ce_trans (ce_symm (ce_post _ _))
    (ce_trans (ce_eq (K.whiskerL_comp1 f g a)) (ce_pre _ _))

theorem ce_RR {A B C D : K.Obj} {f g : K.Hom A B} (a : K.TwoCell f g)
    (h : K.Hom B C) (i : K.Hom C D) :
    CE (K.whiskerR a (K.comp1 h i)) (K.whiskerR (K.whiskerR a h) i) := by
  exact ce_trans (ce_symm (ce_post _ _))
    (ce_trans (ce_eq (K.whiskerR_comp1 a h i)) (ce_pre _ _))

theorem ce_LR {A B C D : K.Obj} (f : K.Hom A B) {g h : K.Hom B C}
    (a : K.TwoCell g h) (i : K.Hom C D) :
    CE (K.whiskerL f (K.whiskerR a i)) (K.whiskerR (K.whiskerL f a) i) := by
  exact ce_trans (ce_symm (ce_post _ _))
    (ce_trans (ce_eq (K.whiskerL_whiskerR f a i)) (ce_pre _ _))

end OMA.Aux_mo_302678

namespace OMA.Aux_mo_302678

open OMA.S_mo_302678

universe u v w

variable {K : Strict2Cat.{u,v,w}} {A B X : K.Obj}

def unitAt (d : Adjunction K A B) (y : K.Hom A X) :
    K.TwoCell y (K.comp1 d.f (K.comp1 d.u y)) :=
  K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
    (K.vcomp (K.whiskerR d.unit y) (eqToTwoCell K (K.assoc1 d.f d.u y)))

def counitAt (d : Adjunction K A B) (k : K.Hom B X) :
    K.TwoCell (K.comp1 d.u (K.comp1 d.f k)) k :=
  K.vcomp (eqToTwoCell K (K.assoc1 d.u d.f k).symm)
    (K.vcomp (K.whiskerR d.counit k) (eqToTwoCell K (K.id1_comp1 k)))

theorem ce_unit (d : Adjunction K A B) (y : K.Hom A X) :
    CE (unitAt d y) (K.whiskerR d.unit y) :=
  ce_trans (ce_pre _ _) (ce_post _ _)

theorem ce_counit (d : Adjunction K A B) (k : K.Hom B X) :
    CE (counitAt d k) (K.whiskerR d.counit k) :=
  ce_trans (ce_pre _ _) (ce_post _ _)

theorem unit_nat (d : Adjunction K A B) {y z : K.Hom A X} (a : K.TwoCell y z) :
    K.vcomp a (unitAt d z) =
      K.vcomp (unitAt d y) (K.whiskerL d.f (K.whiskerL d.u a)) := by
  apply ce_get
  calc
    CE (K.vcomp a (unitAt d z))
      (K.vcomp (K.whiskerL (K.id1 A) a) (K.whiskerR d.unit z)) :=
        ce_vcomp (ce_symm (ce_L_id a)) (ce_unit d z)
    CE _ (K.vcomp (K.whiskerR d.unit y) (K.whiskerL (K.comp1 d.f d.u) a)) :=
        ce_eq (K.interchange d.unit a).symm
    CE _ (K.vcomp (unitAt d y) (K.whiskerL d.f (K.whiskerL d.u a))) :=
        ce_vcomp (ce_symm (ce_unit d y)) (ce_LL _ _ _)

theorem counit_nat (d : Adjunction K A B) {y z : K.Hom B X} (a : K.TwoCell y z) :
    K.vcomp (K.whiskerL d.u (K.whiskerL d.f a)) (counitAt d z) =
      K.vcomp (counitAt d y) a := by
  apply ce_get
  calc
    CE (K.vcomp (K.whiskerL d.u (K.whiskerL d.f a)) (counitAt d z))
      (K.vcomp (K.whiskerL (K.comp1 d.u d.f) a) (K.whiskerR d.counit z)) :=
        ce_vcomp (ce_symm (ce_LL _ _ _)) (ce_counit d z)
    CE _ (K.vcomp (K.whiskerR d.counit y) (K.whiskerL (K.id1 B) a)) :=
        ce_eq (K.interchange d.counit a).symm
    CE _ (K.vcomp (counitAt d y) a) :=
        ce_vcomp (ce_symm (ce_counit d y)) (ce_L_id _)

theorem triF (d : Adjunction K A B) (k : K.Hom B X) :
    K.vcomp (unitAt d (K.comp1 d.f k)) (K.whiskerL d.f (counitAt d k)) =
      K.id2 (K.comp1 d.f k) := by
  apply ce_get
  calc
    CE (K.vcomp (unitAt d (K.comp1 d.f k)) (K.whiskerL d.f (counitAt d k)))
      (K.vcomp (K.whiskerR (K.whiskerR d.unit d.f) k)
        (K.whiskerR (K.vcomp (eqToTwoCell K (K.assoc1 d.f d.u d.f))
          (K.whiskerL d.f d.counit)) k)) :=
        ce_vcomp
          (ce_trans (ce_unit _ _) (ce_RR _ _ _))
          (ce_trans (ce_L _ (ce_counit _ _))
            (ce_trans (ce_LR _ _ _) (ce_R _ (ce_symm (ce_pre _ _)))))
    CE _ (K.whiskerR (K.vcomp (K.whiskerR d.unit d.f)
        (K.vcomp (eqToTwoCell K (K.assoc1 d.f d.u d.f)) (K.whiskerL d.f d.counit))) k) :=
        ce_eq (K.whiskerR_vcomp _ _ _).symm
    CE _ (K.whiskerR (K.vcomp (eqToTwoCell K (K.id1_comp1 d.f))
        (eqToTwoCell K (K.comp1_id1 d.f).symm)) k) :=
        ce_R k (ce_eq d.triL)
    CE _ (K.whiskerR (K.id2 d.f) k) :=
        ce_R k (ce_trans (ce_pre _ _) (ce_id _))
    CE _ (K.id2 (K.comp1 d.f k)) := ce_eq (K.whiskerR_id2 _ _)

theorem triU (d : Adjunction K A B) (k : K.Hom A X) :
    K.vcomp (K.whiskerL d.u (unitAt d k)) (counitAt d (K.comp1 d.u k)) =
      K.id2 (K.comp1 d.u k) := by
  apply ce_get
  calc
    CE (K.vcomp (K.whiskerL d.u (unitAt d k)) (counitAt d (K.comp1 d.u k)))
      (K.vcomp (K.whiskerR (K.whiskerL d.u d.unit) k)
        (K.whiskerR (K.vcomp (eqToTwoCell K (K.assoc1 d.u d.f d.u).symm)
          (K.whiskerR d.counit d.u)) k)) :=
        ce_vcomp
          (ce_trans (ce_L _ (ce_unit _ _)) (ce_LR _ _ _))
          (ce_trans (ce_counit _ _)
            (ce_trans (ce_RR _ _ _) (ce_R _ (ce_symm (ce_pre _ _)))))
    CE _ (K.whiskerR (K.vcomp (K.whiskerL d.u d.unit)
        (K.vcomp (eqToTwoCell K (K.assoc1 d.u d.f d.u).symm) (K.whiskerR d.counit d.u))) k) :=
        ce_eq (K.whiskerR_vcomp _ _ _).symm
    CE _ (K.whiskerR (K.vcomp (eqToTwoCell K (K.comp1_id1 d.u))
        (eqToTwoCell K (K.id1_comp1 d.u).symm)) k) :=
        ce_R k (ce_eq d.triR)
    CE _ (K.whiskerR (K.id2 d.u) k) :=
        ce_R k (ce_trans (ce_pre _ _) (ce_id _))
    CE _ (K.id2 (K.comp1 d.u k)) := ce_eq (K.whiskerR_id2 _ _)

end OMA.Aux_mo_302678

namespace OMA.Aux_mo_302678

open OMA.S_mo_302678

universe u v w

variable {K : Strict2Cat.{u,v,w}} {A B X : K.Obj}

def adjEquiv (d : Adjunction K A B) (y : K.Hom A X) (k : K.Hom B X) :
    K.TwoCell (K.comp1 d.u y) k ≃ K.TwoCell y (K.comp1 d.f k) where
  toFun a := K.vcomp (unitAt d y) (K.whiskerL d.f a)
  invFun b := K.vcomp (K.whiskerL d.u b) (counitAt d k)
  left_inv a := by
    change K.vcomp (K.whiskerL d.u (K.vcomp (unitAt d y) (K.whiskerL d.f a)))
      (counitAt d k) = a
    rw [K.whiskerL_vcomp, K.vassoc, counit_nat, ← K.vassoc, triU, K.id2_vcomp]
  right_inv b := by
    change K.vcomp (unitAt d y)
      (K.whiskerL d.f (K.vcomp (K.whiskerL d.u b) (counitAt d k))) = b
    rw [K.whiskerL_vcomp, ← K.vassoc, ← unit_nat, K.vassoc, triF, K.vcomp_id2]

def leftExt (d : Adjunction K A B) (y : K.Hom A X) :
    IsLeftExt K y d.f (K.comp1 d.u y) where
  equiv := adjEquiv d y
  natural a b := by
    change K.vcomp (unitAt d y) (K.whiskerL d.f (K.vcomp a b)) =
      K.vcomp (K.vcomp (unitAt d y) (K.whiskerL d.f a)) (K.whiskerL d.f b)
    rw [K.whiskerL_vcomp, K.vassoc]

def rightExt (d : Adjunction K A B) (y : K.Hom B X) :
    IsRightExt K y d.u (K.comp1 d.f y) where
  equiv k := (adjEquiv d k y).symm
  natural a b := by
    change K.vcomp (K.whiskerL d.u (K.vcomp b a)) (counitAt d y) =
      K.vcomp (K.whiskerL d.u b) (K.vcomp (K.whiskerL d.u a) (counitAt d y))
    rw [K.whiskerL_vcomp, K.vassoc]

def leftIso {y : K.Hom A X} {f : K.Hom A B} {e e' : K.Hom B X}
    (L : IsLeftExt K y f e) (L' : IsLeftExt K y f e') : TwoIso K e e' where
  hom := (L.equiv e').symm (L'.equiv e' (K.id2 e'))
  inv := (L'.equiv e).symm (L.equiv e (K.id2 e))
  hom_inv := by
    apply (L.equiv e).injective
    rw [L.natural, Equiv.apply_symm_apply]
    rw [← L'.natural, K.id2_vcomp, Equiv.apply_symm_apply]
  inv_hom := by
    apply (L'.equiv e').injective
    rw [L'.natural, Equiv.apply_symm_apply]
    rw [← L.natural, K.id2_vcomp, Equiv.apply_symm_apply]

def rightIso {y : K.Hom B X} {g : K.Hom B A} {e e' : K.Hom A X}
    (R : IsRightExt K y g e) (R' : IsRightExt K y g e') : TwoIso K e e' where
  hom := (R'.equiv e).symm (R.equiv e (K.id2 e))
  inv := (R.equiv e').symm (R'.equiv e' (K.id2 e'))
  hom_inv := by
    apply (R.equiv e).injective
    rw [R.natural, Equiv.apply_symm_apply]
    rw [← R'.natural, K.vcomp_id2, Equiv.apply_symm_apply]
  inv_hom := by
    apply (R'.equiv e').injective
    rw [R'.natural, Equiv.apply_symm_apply]
    rw [← R.natural, K.vcomp_id2, Equiv.apply_symm_apply]

def isoTrans {g h i : K.Hom A B} (a : TwoIso K g h) (b : TwoIso K h i) :
    TwoIso K g i where
  hom := K.vcomp a.hom b.hom
  inv := K.vcomp b.inv a.inv
  hom_inv := by
    rw [K.vassoc, ← K.vassoc b.hom, b.hom_inv, K.id2_vcomp, a.hom_inv]
  inv_hom := by
    rw [K.vassoc, ← K.vassoc a.inv, a.inv_hom, K.id2_vcomp, b.inv_hom]

def mateIso (Y : AmbidextrousYoneda K) {g h : K.Hom A (Y.P B)}
    (i : TwoIso K g h) : TwoIso K (Y.mate g) (Y.mate h) where
  hom := Y.mate2 i.inv
  inv := Y.mate2 i.hom
  hom_inv := by rw [← Y.mate2_vcomp, i.hom_inv, Y.mate2_id]
  inv_hom := by rw [← Y.mate2_vcomp, i.inv_hom, Y.mate2_id]

theorem mateExt (Y : AmbidextrousYoneda K) (d : Adjunction K A B)
    (eL : K.Hom B (Y.P A)) (eR : K.Hom A (Y.Psharp B))
    (L : IsLeftExt K (Y.y A) d.f eL) (R : IsRightExt K (Y.ySharp B) d.u eR) :
    Nonempty (TwoIso K (Y.mate eL) eR) := by
  have i := mateIso Y (leftIso L (Y.yoneda_leftExt d.f))
  have hi : Y.mate (K.comp1 (Y.y B) (Y.Pmap d.f)) = K.comp1 d.f (Y.ySharp B) := by
    rw [Y.mate_postcomp, Y.mate_y]
  exact ⟨isoTrans (hi ▸ i) (rightIso (rightExt d (Y.ySharp B)) R)⟩

end OMA.Aux_mo_302678

namespace OMA.Aux_mo_302678

open OMA.S_mo_302678

def trivialK : Strict2Cat.{1,0,0} where
  Obj := ULift.{1} Bool
  Hom _ _ := Unit
  TwoCell _ _ := Unit
  id1 _ := ()
  comp1 _ _ := ()
  id1_comp1 _ := Subsingleton.elim _ _
  comp1_id1 _ := Subsingleton.elim _ _
  assoc1 _ _ _ := rfl
  id2 _ := ()
  vcomp _ _ := ()
  id2_vcomp _ := Subsingleton.elim _ _
  vcomp_id2 _ := Subsingleton.elim _ _
  vassoc _ _ _ := rfl
  whiskerL := by intros; exact ()
  whiskerR _ _ := ()
  whiskerL_id2 _ _ := rfl
  whiskerR_id2 _ _ := rfl
  whiskerL_vcomp := by intros; rfl
  whiskerR_vcomp _ _ _ := rfl
  interchange _ _ := rfl
  whiskerL_id1 _ := rfl
  whiskerR_id1 _ := rfl
  whiskerL_comp1 := by intros; rfl
  whiskerR_comp1 _ _ _ := rfl
  whiskerL_whiskerR := by intros; rfl

def trivialY : AmbidextrousYoneda trivialK where
  P A := A
  Psharp A := A
  Pmap _ := ()
  y _ := ()
  ySharp _ := ()
  mate := Equiv.refl Unit
  mate2 := Equiv.refl Unit
  mate2_id _ := rfl
  mate2_vcomp _ _ := rfl
  mate_y _ := rfl
  mate_postcomp _ _ := rfl
  yoneda_leftExt _ :=
    { equiv := fun _ => Equiv.refl Unit
      natural := fun _ _ => rfl }

def trivialAdj (A B : trivialK.Obj) : Adjunction trivialK A B where
  f := ()
  u := ()
  unit := ()
  counit := ()
  triL := rfl
  triR := rfl

end OMA.Aux_mo_302678

theorem OMA.solution : type_of% @OMA.S_mo_302678.main := by
  open OMA.Aux_mo_302678 in
  refine ⟨?_, ?_, ?_⟩
  · intro K A B X adj y y'
    exact ⟨⟨leftExt adj y⟩, ⟨rightExt adj y'⟩⟩
  · intro K Y A B adj eL eR L R
    exact mateExt Y adj eL eR L R
  · refine ⟨trivialK, trivialY, ⟨false⟩, ⟨true⟩, trivialAdj _ _, ?_⟩
    intro h
    have h' : false = true := congrArg ULift.down h
    cases h'
