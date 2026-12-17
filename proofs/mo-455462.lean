import OMAStatements.S_mo_455462

open OMA.S_mo_455462
namespace Descent
universe u

theorem equiv {X Y : Grpd.{u}} (F : GrpdFunctor X Y)
    (back : ∀ {a b}, Y.Hom (F.obj a) (F.obj b) → X.Hom a b)
    (sec : ∀ {a b} (h : Y.Hom (F.obj a) (F.obj b)), F.map (back h) = h)
    (inj : ∀ {a b} {h k : X.Hom a b}, F.map h = F.map k → h = k)
    (lift : ∀ y, Σ x, Y.Hom (F.obj x) y) : IsGrpdEquiv F := by
  let d := fun y => (lift y).1
  let e : ∀ y, Y.Hom (F.obj (d y)) y := fun y => (lift y).2
  let m : ∀ {a b}, Y.Hom a b → X.Hom (d a) (d b) :=
    fun {a b} h => back (Y.comp (Y.inv (e b)) (Y.comp h (e a)))
  have hm : ∀ {a b} (h : Y.Hom a b),
      F.map (m h) = Y.comp (Y.inv (e b)) (Y.comp h (e a)) := fun _ => sec _
  let D : GrpdFunctor Y X := {
    obj := d
    map := m
    map_id := by
      intro a
      apply inj
      rw [hm, Y.id_comp, Y.inv_comp, F.map_id]
    map_comp := by
      intro a b c g f
      apply inj
      rw [hm, F.map_comp, hm, hm, Y.comp_assoc, Y.comp_assoc,
        Y.comp_assoc, ← Y.comp_assoc (e b), Y.comp_inv, Y.id_comp] }
  have nat : ∀ {a b} (h : Y.Hom a b),
      Y.comp (e b) (F.map (m h)) = Y.comp h (e a) := by
    intro a b h
    rw [hm, ← Y.comp_assoc, Y.comp_inv, Y.id_comp]
  refine ⟨⟨F, D, ⟨fun x => back (e (F.obj x)), ?_⟩, ⟨e, fun h => nat h⟩⟩, rfl⟩
  intro a b h
  apply inj
  erw [F.map_comp, F.map_comp, sec, sec (e (F.obj a))]
  exact nat (F.map h)

section
variable {A B : Grpd.{u}} (f g : GrpdFunctor A B)
  (Q : GrpdFunctor A coreType.{u}) (P : GrpdFunctor B coreType.{u})
  (s : NatIso Q (GrpdFunctor.comp P f)) (t : NatIso Q (GrpdFunctor.comp P g))

abbrev total := HoCoequalizer (grothLift f Q P s) (grothLift g Q P t)
abbrev inc := hoCoeqIncl (grothLift f Q P s) (grothLift g Q P t)
abbrev proj := grothCoeqProj f g Q P s t
abbrev Fib (z : GrothObj P) (b : B.Obj) :=
  Σ x : P.obj b, (total f g Q P s t).Hom z ⟨b,x⟩

def step {a b : B.Obj} (h : B.Hom a b) (x : P.obj a) :
    (Groth P).Hom ⟨a,x⟩ ⟨b,(P.map h).down.toFun x⟩ := ⟨h,rfl⟩

def jump (a : GrothObj Q) :
    (total f g Q P s t).Hom ((grothLift f Q P s).obj a) ((grothLift g Q P t).obj a) :=
  Quot.mk _ (HoPath.fwd (f := grothLift f Q P s) (g := grothLift g Q P t) a (.nil _))

variable {f g Q P}

def reindex {X Y : Type u} (e : TypeEquiv X Y) {M : Y → Type u} {N : Type u}
    (k : ∀ x, M (e.toFun x) → N) (y : Y) (v : M y) : N :=
  k (e.invFun y) ((e.right_inv y).symm ▸ v)

theorem beta {X Y : Type u} (e : TypeEquiv X Y) {M : Y → Type u} {N : Type u}
    (k : ∀ x, M (e.toFun x) → N) (x : X) (v : M (e.toFun x)) :
    reindex e k _ v = k x v := by
  unfold reindex
  suffices ∀ w (h : e.toFun w = e.toFun x), w = x → k w (h.symm ▸ v) = k x v from
    this _ (e.right_inv _) (e.left_inv x)
  intro w h hw
  subst w
  rfl

def act {z : GrothObj P} {b c : B.Obj} (p : HoPath f g b c) :
    Fib f g Q P s t z b → Fib f g Q P s t z c :=
  match p with
  | .nil _ => fun v => v
  | .hom h p => fun v => act p ⟨_, (total f g Q P s t).comp
      ((inc f g Q P s t).map (step P h v.1)) v.2⟩
  | .fwd a p => fun v => reindex (s.app a).down
      (M := fun x => (total f g Q P s t).Hom z ⟨f.obj a,x⟩)
      (fun x h => act p ⟨_, (total f g Q P s t).comp (jump f g Q P s t ⟨a,x⟩) h⟩) v.1 v.2
  | .bwd a p => fun v => reindex (t.app a).down
      (M := fun x => (total f g Q P s t).Hom z ⟨g.obj a,x⟩)
      (fun x h => act p ⟨_, (total f g Q P s t).comp
        ((total f g Q P s t).inv (jump f g Q P s t ⟨a,x⟩)) h⟩) v.1 v.2

variable {z : GrothObj P} {b c : B.Obj}

theorem ah {i j : GrothObj P} (u : GrothHom i j) (p : HoPath f g j.1 c)
    (h : (total f g Q P s t).Hom z i) :
    act s t (.hom u.base p) (z := z) ⟨i.2,h⟩ =
      act s t p ⟨j.2,(total f g Q P s t).comp ((inc f g Q P s t).map u) h⟩ := by
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  rcases u with ⟨u,hu⟩
  change (P.map u).down.toFun x = y at hu
  dsimp only at hu p u
  cases hu
  rfl

theorem af (i : GrothObj Q) (p : HoPath f g (g.obj i.1) c)
    (h : (total f g Q P s t).Hom z ((grothLift f Q P s).obj i)) :
    act s t (.fwd i.1 p) (z := z) ⟨(s.app i.1).down.toFun i.2,h⟩ =
      act s t p ⟨(t.app i.1).down.toFun i.2,(total f g Q P s t).comp
        (jump f g Q P s t i) h⟩ := by
  rw [act]
  dsimp only
  erw [beta]

theorem ab (i : GrothObj Q) (p : HoPath f g (f.obj i.1) c)
    (h : (total f g Q P s t).Hom z ((grothLift g Q P t).obj i)) :
    act s t (.bwd i.1 p) (z := z) ⟨(t.app i.1).down.toFun i.2,h⟩ =
      act s t p ⟨(s.app i.1).down.toFun i.2,(total f g Q P s t).comp
        ((total f g Q P s t).inv (jump f g Q P s t i)) h⟩ := by
  rw [act]
  dsimp only
  erw [beta]

theorem splitFib {X : Type u} (e : TypeEquiv X (P.obj b)) (v : Fib f g Q P s t z b) :
    ∃ (x : X) (h : (total f g Q P s t).Hom z ⟨b,e.toFun x⟩), v = ⟨e.toFun x,h⟩ := by
  rcases v with ⟨y,h⟩
  obtain ⟨x,hx⟩ : ∃ x, e.toFun x = y := ⟨_,e.right_inv y⟩
  cases hx
  exact ⟨x,h,rfl⟩

theorem jnat {i j : GrothObj Q} (u : GrothHom i j) :
    (total f g Q P s t).comp (jump f g Q P s t j)
      ((inc f g Q P s t).map ((grothLift f Q P s).map u)) =
    (total f g Q P s t).comp ((inc f g Q P s t).map ((grothLift g Q P t).map u))
      (jump f g Q P s t i) :=
  Quot.sound (HoPathRel.nat (f := grothLift f Q P s) (g := grothLift g Q P t)
    (a₁ := i) (a₂ := j) u (.nil _))

set_option maxHeartbeats 1500000 in
theorem sound {p q : HoPath f g b c} (r : HoPathRel f g p q)
    (v : Fib f g Q P s t z b) : act s t p v = act s t q v := by
  let T := total f g Q P s t
  let I := inc f g Q P s t
  induction r with
  | refl => rfl
  | symm _ ih => exact (ih v).symm
  | trans _ _ ih ik => exact (ih v).trans (ik v)
  | @hom_id b c p =>
    refine (ah s t (i := ⟨b,v.1⟩) (j := ⟨b,v.1⟩) ((Groth P).id _) p v.2).trans ?_
    erw [I.map_id, T.id_comp]
  | @hom_comp a b c d u w p =>
    let i : GrothObj P := ⟨a,v.1⟩
    let j : GrothObj P := ⟨b,(P.map u).down.toFun v.1⟩
    let k : GrothObj P := ⟨c,(P.map w).down.toFun j.2⟩
    let U : GrothHom i j := step P u v.1
    let W : GrothHom j k := step P w j.2
    refine (ah s t U (.hom w p) v.2).trans ((ah s t W p _).trans ?_)
    refine Eq.trans ?_ (ah s t (i := i) (j := k) ((Groth P).comp W U) p v.2).symm
    erw [I.map_comp, T.comp_assoc]
    rfl
  | fwd_bwd a p =>
    obtain ⟨x,h,rfl⟩ := splitFib s t (s.app a).down v
    refine (af s t ⟨a,x⟩ _ h).trans ((ab s t ⟨a,x⟩ p _).trans ?_)
    erw [← T.comp_assoc, T.inv_comp, T.id_comp]
  | bwd_fwd a p =>
    obtain ⟨x,h,rfl⟩ := splitFib s t (t.app a).down v
    refine (ab s t ⟨a,x⟩ _ h).trans ((af s t ⟨a,x⟩ p _).trans ?_)
    erw [← T.comp_assoc, T.comp_inv, T.id_comp]
  | @nat a b u c p =>
    obtain ⟨x,h,rfl⟩ := splitFib s t (s.app a).down v
    let i : GrothObj Q := ⟨a,x⟩
    let j : GrothObj Q := ⟨b,(Q.map u).down.toFun x⟩
    let U : GrothHom i j := step Q u x
    refine (ah s t (i := (grothLift f Q P s).obj i) (j := (grothLift f Q P s).obj j)
      ((grothLift f Q P s).map U) (.fwd b p) h).trans ((af s t j p _).trans ?_)
    refine Eq.trans ?_ ((af s t i (.hom (g.map u) p) h).trans
      (ah s t (i := (grothLift g Q P t).obj i) (j := (grothLift g Q P t).obj j)
        ((grothLift g Q P t).map U) p _)).symm
    erw [← T.comp_assoc, jnat s t U, T.comp_assoc]
    rfl
  | cong_hom u _ ih =>
    rw [act, act]
    exact ih _
  | cong_fwd a _ ih =>
    obtain ⟨x,h,rfl⟩ := splitFib s t (s.app a).down v
    exact (af s t ⟨a,x⟩ _ h).trans ((ih _).trans (af s t ⟨a,x⟩ _ h).symm)
  | cong_bwd a _ ih =>
    obtain ⟨x,h,rfl⟩ := splitFib s t (t.app a).down v
    exact (ab s t ⟨a,x⟩ _ h).trans ((ih _).trans (ab s t ⟨a,x⟩ _ h).symm)

def run (z : GrothObj P) (p : (HoCoequalizer f g).Hom z.1 b) :
    Fib f g Q P s t z b :=
  Quot.lift (fun q => act s t q (z := z) ⟨z.2,(total f g Q P s t).id z⟩)
    (fun _ _ h => sound s t h _) p

theorem over (p : HoPath f g b c) (v : Fib f g Q P s t z b) :
    (proj f g Q P s t).map (act s t p v).2 =
    (HoCoequalizer f g).comp (Quot.mk _ p) ((proj f g Q P s t).map v.2) := by
  let D := proj f g Q P s t
  let C := HoCoequalizer f g
  induction p with
  | nil => exact (C.id_comp _).symm
  | hom u p ih =>
    rw [act]
    dsimp only
    erw [ih]
    dsimp only
    erw [D.map_comp, ← C.comp_assoc]
    rfl
  | fwd a p ih =>
    obtain ⟨x,h,rfl⟩ := splitFib s t (s.app a).down v
    erw [af s t ⟨a,x⟩ p h, ih]
    dsimp only
    erw [D.map_comp, ← C.comp_assoc]
    rfl
  | bwd a p ih =>
    obtain ⟨x,h,rfl⟩ := splitFib s t (t.app a).down v
    erw [ab s t ⟨a,x⟩ p h, ih]
    dsimp only
    erw [D.map_comp, ← C.comp_assoc]
    rfl

theorem lifted {i j : (Groth P).Obj}
    (p : HoPath (grothLift f Q P s) (grothLift g Q P t) i j)
    (h : (total f g Q P s t).Hom z i) :
    act s t (z := z) (p.mapStrict (f' := f) (g' := g)
      (grothProj Q) (grothProj P) (fun _ => rfl) (fun _ => rfl)) ⟨i.2,h⟩ =
      ⟨j.2,(total f g Q P s t).comp (Quot.mk _ p) h⟩ := by
  let T := total f g Q P s t
  induction p with
  | nil => exact congrArg (fun k => Sigma.mk _ k) (T.id_comp h).symm
  | @hom i j k u p ih =>
    refine (ah s t (i := i) (j := j) u _ h).trans ((ih _).trans ?_)
    erw [← T.comp_assoc]
    rfl
  | fwd a p ih =>
    refine (af s t a _ h).trans ((ih _).trans ?_)
    erw [← T.comp_assoc]
    rfl
  | bwd a p ih =>
    refine (ab s t a _ h).trans ((ih _).trans ?_)
    erw [← T.comp_assoc]
    rfl

theorem projects (z : GrothObj P) (p : (HoCoequalizer f g).Hom z.1 b) :
    (proj f g Q P s t).map (run s t z p).2 = p := by
  induction p using Quot.ind with
  | _ p =>
    refine (over s t p (z := z) ⟨z.2,(total f g Q P s t).id z⟩).trans ?_
    exact (HoCoequalizer f g).comp_id _

theorem recovers {i j : GrothObj P} (p : (total f g Q P s t).Hom i j) :
    run s t (b := j.1) i ((proj f g Q P s t).map p) = ⟨j.2,p⟩ := by
  induction p using Quot.ind with
  | _ p =>
    refine (lifted s t p (z := i) ((total f g Q P s t).id i)).trans ?_
    exact congrArg (fun k => Sigma.mk _ k) ((total f g Q P s t).comp_id _)

end

theorem pbext {X Y Z : Grpd.{u}} {F : GrpdFunctor X Z} {D : GrpdFunctor Y Z}
    {a b : HoPullbackObj F D} {h k : HoPullbackHom a b}
    (p : h.fst = k.fst) (q : h.snd = k.snd) : h = k := by
  cases h
  cases k
  congr 1

theorem square {X Y Z : Grpd.{u}} {R : GrpdFunctor X coreType.{u}}
    (U : GrpdFunctor (Groth R) Y) (F : GrpdFunctor X Z) (D : GrpdFunctor Y Z)
    (e : NatIso (F.comp (grothProj R)) (D.comp U))
    (full : ∀ (i j : GrothObj R) (u : X.Hom i.1 j.1) (v : Y.Hom (U.obj i) (U.obj j)),
      Z.comp (D.map v) (e.app i) = Z.comp (e.app j) (F.map u) →
      ∃ h : GrothHom i j, h.base = u ∧ U.map h = v)
    (ess : ∀ a : HoPullbackObj F D, Σ i : GrothObj R,
      HoPullbackHom (HoPullbackObj.mk i.1 (U.obj i) (e.app i)) a) :
    IsHoCartesian U (grothProj R) F D e := by
  let K := hoSquareCompare U (grothProj R) F D e
  have eqn : ∀ {i j : GrothObj R} (h : HoPullbackHom (K.obj i) (K.obj j)),
      (R.map h.fst).down.toFun i.2 = j.2 := by
    intro i j h
    obtain ⟨k,hk,_⟩ := full i j h.fst h.snd h.comm
    exact hk ▸ k.eq
  refine equiv K (fun h => ⟨h.fst,eqn h⟩) ?_ ?_ ess
  · intro i j h
    obtain ⟨⟨u,hu⟩,rfl,hv⟩ := full i j h.fst h.snd h.comm
    exact pbext rfl hv
  · intro i j h k hk
    have hh := congrArg (fun l : HoPullbackHom (K.obj i) (K.obj j) => l.fst) hk
    change h.base = k.base at hh
    cases h
    cases k
    cases hh
    rfl

section
variable {A B : Grpd.{u}} (f g : GrpdFunctor A B)
  (Q : GrpdFunctor A coreType.{u}) (P : GrpdFunctor B coreType.{u})
  (s : NatIso Q (GrpdFunctor.comp P f)) (t : NatIso Q (GrpdFunctor.comp P g))

theorem input : IsHoCartesian (grothLift f Q P s) (grothProj Q) f (grothProj P)
    (NatIso.refl _) := by
  apply square
  · intro i j u v hv
    change B.comp v.base (B.id _) = B.comp (B.id _) (f.map u) at hv
    rw [B.comp_id, B.id_comp] at hv
    have hu := v.eq
    change (P.map v.base).down.toFun ((s.app i.1).down.toFun i.2) =
      (s.app j.1).down.toFun j.2 at hu
    rw [hv] at hu
    have h := congrArg (fun e => e.down.toFun i.2) (s.naturality u)
    change (s.app j.1).down.toFun ((Q.map u).down.toFun i.2) =
      (P.map (f.map u)).down.toFun ((s.app i.1).down.toFun i.2) at h
    have he := congrArg (s.app j.1).down.invFun (h.trans hu)
    rw [(s.app j.1).down.left_inv, (s.app j.1).down.left_inv] at he
    refine ⟨⟨u,he⟩,rfl,?_⟩
    have ext : ∀ {a b : GrothObj P} (l r : GrothHom a b), l.base = r.base → l = r := by
      intro a b l r h
      cases l
      cases r
      congr 1
    exact ext _ v hv.symm
  · intro a
    let x := (P.map a.iso).down.invFun a.snd.2
    let i : GrothObj Q := ⟨a.fst,(s.app a.fst).down.invFun x⟩
    refine ⟨i,A.id a.fst,⟨a.iso,?_⟩,?_⟩
    · change (P.map a.iso).down.toFun ((s.app a.fst).down.toFun
        ((s.app a.fst).down.invFun x)) = a.snd.2
      erw [(s.app a.fst).down.right_inv]
      exact (P.map a.iso).down.right_inv _
    · change B.comp a.iso (B.id _) = B.comp a.iso (f.map (A.id _))
      rw [f.map_id]

theorem output : IsHoCartesian (inc f g Q P s t) (grothProj P) (hoCoeqIncl f g)
    (proj f g Q P s t) (NatIso.refl _) := by
  let C := HoCoequalizer f g
  let D := proj f g Q P s t
  let T := total f g Q P s t
  apply square
  · intro i j u v hv
    change C.comp (D.map v) (C.id _) = C.comp (C.id _) ((hoCoeqIncl f g).map u) at hv
    rw [C.comp_id, C.id_comp] at hv
    have h := recovers s t (i := i) (j := j) v
    erw [hv] at h
    let k := step P u i.2
    have hk := recovers s t (i := i) (j := ⟨j.1,(P.map u).down.toFun i.2⟩)
      ((inc f g Q P s t).map k)
    have he := hk.symm.trans h
    have hx := (Sigma.mk.inj he).1
    refine ⟨⟨u,hx⟩,rfl,?_⟩
    have hl := recovers s t (i := i) (j := j) ((inc f g Q P s t).map ⟨u,hx⟩)
    exact eq_of_heq (Sigma.mk.inj (hl.symm.trans h)).2
  · intro a
    let v := run s t (b := a.fst) a.snd (C.inv a.iso)
    refine ⟨⟨a.fst,v.1⟩,B.id _,T.inv v.2,?_⟩
    change C.comp (D.map (T.inv v.2)) (C.id _) =
      C.comp a.iso ((hoCoeqIncl f g).map (B.id _))
    have h := D.map_comp v.2 (T.inv v.2)
    have hv : D.map v.2 = C.inv a.iso := projects s t _ _
    erw [T.comp_inv, D.map_id, hv] at h
    have hh := congrArg (fun k => C.comp a.iso k) h
    erw [C.comp_id, ← C.comp_assoc, C.comp_inv, C.id_comp] at hh
    erw [(hoCoeqIncl f g).map_id, hh]
    rfl
end

theorem preserve {C D : Cat.{u}} {L : CatFunctor C D} {R : CatFunctor D C}
    (a : Adjunction L R) {X Y Z : C.Obj} {f g : C.Hom X Y} {q : C.Hom Y Z}
    (hq : IsCoequalizerCat f g q) : IsCoequalizerCat (L.map f) (L.map g) (L.map q) := by
  constructor
  · rw [← L.map_comp, ← L.map_comp, hq.1]
  intro T h he
  let up := fun {U : C.Obj} (k : D.Hom (L.obj U) T) => C.comp (R.map k) (a.unit U)
  let down := fun {U : C.Obj} (k : C.Hom U (R.obj T)) => D.comp (a.counit T) (L.map k)
  have nat : ∀ {U V} (k : D.Hom (L.obj V) T) (l : C.Hom U V),
      C.comp (up k) l = up (D.comp k (L.map l)) := by
    intro U V k l
    unfold up
    rw [R.map_comp, C.comp_assoc, C.comp_assoc, a.unit_nat]
  have du : ∀ {U} (k : D.Hom (L.obj U) T), down (up k) = k := by
    intro U k
    unfold down up
    rw [L.map_comp, ← D.comp_assoc, a.counit_nat, D.comp_assoc, a.left_triangle, D.comp_id]
  obtain ⟨k,hk,uniq⟩ := hq.2 _ (up h) (by rw [nat, nat, he])
  refine ⟨down k, ?_, ?_⟩
  · unfold down
    rw [D.comp_assoc, ← L.map_comp, hk]
    exact du h
  · intro l hl
    have hu := uniq (up l) (by rw [nat, hl])
    rw [← hu, du]

end Descent

open Descent

theorem OMA.solution : type_of% @OMA.S_mo_455462.main := by
  refine ⟨fun _ _ f g Q P s t => ⟨input f Q P s, input g Q P t, output f g Q P s t⟩,
    ⟨fun _ _ _ f g Q P s t i => output (f i) (g i) (Q i) (P i) (s i) (t i), ?_⟩,
    output (GrpdFunctor.id punitGrpd) (GrpdFunctor.id punitGrpd) boolFiber boolFiber
      (NatIso.refl boolFiber) boolNotNatIso, ?_, ?_, ?_⟩
  · intro C D L R a pb A B Q A' B' Q' f g q f' g' q' pB pQ h h' hp
    exact ⟨preserve a h, preserve a h', pb _ _ _ _ hp⟩
  · exact ⟨fun _ => rfl, fun p => p.1.2, fun _ => rfl, fun _ => ⟨rfl,rfl⟩⟩
  · exact ⟨fun _ => rfl, fun p => !p.1.2, Bool.not_not, fun p => ⟨rfl,Bool.not_not _⟩⟩
  · rintro ⟨c,k,h,_⟩
    have he : setCoeqIncl (fun b : Bool => b) Bool.not false =
        setCoeqIncl (fun b : Bool => b) Bool.not true := Quot.sound ⟨false,rfl,rfl⟩
    have bad : false = true := (h false).symm.trans
      ((congrArg k (Subtype.ext (congrArg (fun y => (PUnit.unit,y)) he))).trans (h true))
    cases bad
