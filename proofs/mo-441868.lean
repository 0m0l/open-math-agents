import OMAStatements.S_mo_441868

open OMA.S_mo_441868

namespace OMA.P_mo_441868

universe u v w

theorem nt_ext {C : Cat.{u}} {D : Cat.{v}} {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α with
  | mk a na =>
    cases β with
    | mk b nb =>
      have hab : a = b := funext h
      subst hab
      rfl

theorem mono_c {C : Cat.{u}} {x y z : C.Obj} (r : C.Hom y x) (s : C.Hom x y)
    (h : C.comp r s = C.id x) {f g : C.Hom z x} (e : C.comp s f = C.comp s g) : f = g := by
  rw [← C.id_comp f, ← C.id_comp g, ← h, C.assoc, C.assoc, e]

theorem epi_c {C : Cat.{u}} {x y z : C.Obj} (r : C.Hom x y) (s : C.Hom y x)
    (h : C.comp r s = C.id y) {f g : C.Hom y z} (e : C.comp f r = C.comp g r) : f = g := by
  rw [← C.comp_id f, ← C.comp_id g, ← h, ← C.assoc, ← C.assoc, e]

theorem hi_a {C : Cat.{u}} {x y : C.Obj} (e : Iso C x y) {z : C.Obj} (f : C.Hom z y) :
    C.comp e.hom (C.comp e.inv f) = f := by rw [← C.assoc, e.hom_inv, C.id_comp]

theorem ih_a {C : Cat.{u}} {x y : C.Obj} (e : Iso C x y) {z : C.Obj} (f : C.Hom z x) :
    C.comp e.inv (C.comp e.hom f) = f := by rw [← C.assoc, e.inv_hom, C.id_comp]

theorem comp_map' {C : Cat.{u}} {D : Cat.{v}} {E : Cat.{w}} (G : Functor D E) (F : Functor C D)
    {x y : C.Obj} (f : C.Hom x y) : (Functor.comp G F).map f = G.map (F.map f) := rfl

theorem id_map' (C : Cat.{u}) {x y : C.Obj} (f : C.Hom x y) : (Functor.id C).map f = f := rfl

theorem inv_nat {C : Cat.{u}} {D : Cat.{v}} {F G : Functor C D} (α : NatTrans F G)
    (β : ∀ x, D.Hom (G.obj x) (F.obj x))
    (h1 : ∀ x, D.comp (α.app x) (β x) = D.id (G.obj x))
    (h2 : ∀ x, D.comp (β x) (α.app x) = D.id (F.obj x)) {x y : C.Obj} (f : C.Hom x y) :
    D.comp (F.map f) (β x) = D.comp (β y) (G.map f) := by
  erw [← D.id_comp (D.comp (F.map f) (β x)), ← h2 y, D.assoc, ← D.assoc (α.app y),
    ← α.naturality f, D.assoc, h1 x, D.comp_id]

def natIsoOf {C : Cat.{u}} {D : Cat.{v}} {F G : Functor C D} (α : NatTrans F G)
    (β : ∀ x, D.Hom (G.obj x) (F.obj x))
    (h1 : ∀ x, D.comp (α.app x) (β x) = D.id (G.obj x))
    (h2 : ∀ x, D.comp (β x) (α.app x) = D.id (F.obj x)) : NatIso F G where
  hom := α
  inv := NatTrans.mk β (fun f => inv_nat α β h1 h2 f)
  hom_inv := h1
  inv_hom := h2

theorem adj_T1 {X : Cat.{u}} {Y : Cat.{v}} {L : Functor X Y} {R : Functor Y X} (a : Adjunction L R)
    {x : X.Obj} {y : Y.Obj} (d : X.Hom x (R.obj y)) :
    X.comp (R.map (Y.comp (a.counit.app y) (L.map d))) (a.unit.app x) = d := by
  have n : X.comp (R.map (L.map d)) (a.unit.app x) = X.comp (a.unit.app (R.obj y)) d :=
    a.unit.naturality d
  erw [R.map_comp, X.assoc, n, ← X.assoc, a.right_triangle, X.id_comp]

theorem adj_T2 {X : Cat.{u}} {Y : Cat.{v}} {L : Functor X Y} {R : Functor Y X} (a : Adjunction L R)
    {x : X.Obj} {y : Y.Obj} (k : Y.Hom (L.obj x) y) :
    Y.comp (a.counit.app y) (L.map (X.comp (R.map k) (a.unit.app x))) = k := by
  have n : Y.comp k (a.counit.app (L.obj x)) = Y.comp (a.counit.app y) (L.map (R.map k)) :=
    a.counit.naturality k
  erw [L.map_comp, ← Y.assoc, ← n, Y.assoc, a.left_triangle, Y.comp_id]

-- Part 5 ---------------------------------------------------------------

theorem plift_eq {P : Prop} (a b : PLift P) : a = b := by
  cases a; cases b; rfl

def C0 : Cat.{0} where
  Obj := PUnit
  Hom := fun _ _ => PLift True
  id := fun _ => ⟨trivial⟩
  comp := fun _ _ => ⟨trivial⟩
  id_comp := fun _ => plift_eq _ _
  comp_id := fun _ => plift_eq _ _
  assoc := fun _ _ _ => plift_eq _ _

def D0 : Cat.{0} where
  Obj := Bool
  Hom := fun a b => PLift (a = true → b = true)
  id := fun _ => ⟨fun h => h⟩
  comp := fun g f => ⟨fun h => g.down (f.down h)⟩
  id_comp := fun _ => plift_eq _ _
  comp_id := fun _ => plift_eq _ _
  assoc := fun _ _ _ => plift_eq _ _

theorem d0_eq {a b : Bool} (f g : D0.Hom a b) : f = g := plift_eq f g
theorem c0_eq {a b : C0.Obj} (f g : C0.Hom a b) : f = g := plift_eq f g

def hC0 : HasFiniteProducts C0 where
  term := PUnit.unit
  termHom := fun _ => ⟨trivial⟩
  term_uniq := fun _ _ => c0_eq _ _
  prod := fun _ _ => PUnit.unit
  fst := fun _ _ => ⟨trivial⟩
  snd := fun _ _ => ⟨trivial⟩
  pair := fun _ _ => ⟨trivial⟩
  fst_pair := fun _ _ => c0_eq _ _
  snd_pair := fun _ _ => c0_eq _ _
  pair_uniq := fun _ _ _ _ _ => c0_eq _ _

def hD0 : HasFiniteProducts D0 where
  term := true
  termHom := fun _ => ⟨fun _ => rfl⟩
  term_uniq := fun _ _ => d0_eq _ _
  prod := fun x y => x && y
  fst := fun x y => ⟨by cases x <;> cases y <;> decide⟩
  snd := fun x y => ⟨by cases x <;> cases y <;> decide⟩
  pair := fun {w x y} f g => ⟨fun h => by rw [PLift.down f h, PLift.down g h]; rfl⟩
  fst_pair := fun _ _ => d0_eq _ _
  snd_pair := fun _ _ => d0_eq _ _
  pair_uniq := fun _ _ _ _ _ => d0_eq _ _

def p0 : Functor C0 D0 where
  obj := fun _ => true
  map := fun _ => ⟨fun h => h⟩
  map_id := fun _ => d0_eq _ _
  map_comp := fun _ _ => d0_eq _ _

theorem hp0 : PreservesFiniteProducts p0 :=
  ⟨fun _ _ _ => ⟨⟨fun _ => rfl⟩, fun _ => d0_eq _ _⟩,
   fun _ _ _ _ _ _ _ _ _ => ⟨⟨fun _ => rfl⟩, d0_eq _ _, d0_eq _ _, fun _ _ _ => d0_eq _ _⟩⟩

theorem set_plift_eq {X : Type} {P : Prop} (f g : SetCat.Hom X (PLift P)) : f = g := by
  cases f with
  | up f => cases g with
    | up g => exact congrArg ULift.up (funext fun x => plift_eq _ _)

theorem set_term_plift {P : Prop} (hP : P) : IsTerminal SetCat (PLift P) :=
  fun _ => ⟨ULift.up (fun _ => PLift.up hP), fun _ => set_plift_eq _ _⟩

theorem set_term_hom_eq {X T : Type} (hT : IsTerminal SetCat T) (f g : SetCat.Hom X T) :
    f = g := by
  obtain ⟨k, hk⟩ := hT X
  exact (hk f).trans (hk g).symm

theorem set_empty_eq {T : Type} (f g : SetCat.Hom (PLift (false = true)) T) : f = g := by
  cases f with
  | up f => cases g with
    | up g => exact congrArg ULift.up (funext fun x => absurd (PLift.down x) (by decide))

def G0 : Functor D0 SetCat where
  obj := fun b => PLift (b = true)
  map := fun f => ULift.up (fun h => PLift.up (PLift.down f (PLift.down h)))
  map_id := fun _ => set_plift_eq _ _
  map_comp := fun _ _ => set_plift_eq _ _

def G1 : Functor D0 SetCat where
  obj := fun _ => PLift True
  map := fun _ => ULift.up (fun h => h)
  map_id := fun _ => set_plift_eq _ _
  map_comp := fun _ _ => set_plift_eq _ _

def F0 : Functor C0 SetCat where
  obj := fun _ => PLift True
  map := fun _ => ULift.up (fun h => h)
  map_id := fun _ => set_plift_eq _ _
  map_comp := fun _ _ => set_plift_eq _ _

theorem G0_pres : PreservesFiniteProducts G0 := by
  refine ⟨fun t ht => ?_, fun x y q π₁ π₂ hq => ?_⟩
  · obtain ⟨f, -⟩ := ht true
    exact set_term_plift (PLift.down f rfl)
  · have key : x = true → y = true → q = true := by
      intro hx hy
      obtain ⟨u, -, -, -⟩ := hq true ⟨fun _ => hx⟩ ⟨fun _ => hy⟩
      exact PLift.down u rfl
    intro W f g
    exact ⟨ULift.up (fun w => PLift.up (key (PLift.down (ULift.down f w))
      (PLift.down (ULift.down g w)))), set_plift_eq _ _, set_plift_eq _ _,
      fun _ _ _ => set_plift_eq _ _⟩

theorem G1_pres : PreservesFiniteProducts G1 :=
  ⟨fun _ _ => set_term_plift trivial,
   fun _ _ _ _ _ _ _ _ _ => ⟨ULift.up (fun _ => ⟨trivial⟩), set_plift_eq _ _, set_plift_eq _ _,
     fun _ _ _ => set_plift_eq _ _⟩⟩

theorem F0_pres : PreservesFiniteProducts F0 :=
  ⟨fun _ _ => set_term_plift trivial,
   fun _ _ _ _ _ _ _ _ _ => ⟨ULift.up (fun _ => ⟨trivial⟩), set_plift_eq _ _, set_plift_eq _ _,
     fun _ _ _ => set_plift_eq _ _⟩⟩

def G0P : ProdPresFunctor D0 SetCat := ⟨G0, G0_pres⟩
def G1P : ProdPresFunctor D0 SetCat := ⟨G1, G1_pres⟩
def F0P : ProdPresFunctor C0 SetCat := ⟨F0, F0_pres⟩

def Lan0 : Functor (FunTimes C0 SetCat) (FunTimes D0 SetCat) where
  obj := fun _ => G0P
  map := fun _ => NatTrans.id G0
  map_id := fun _ => rfl
  map_comp := fun _ _ => nt_ext (fun _ => set_plift_eq _ _)

theorem d0_term : IsTerminal D0 true := fun _ => ⟨⟨fun _ => rfl⟩, fun _ => d0_eq _ _⟩

noncomputable def termElt {T : Type} (hT : IsTerminal SetCat T) : T :=
  ULift.down (Classical.choose (hT PUnit)) PUnit.unit

noncomputable def cuApp (G : ProdPresFunctor D0 SetCat) :
    ∀ b : Bool, SetCat.Hom (PLift (b = true)) (G.toFunctor.obj b)
  | true => ULift.up (fun _ => termElt (G.preserves.1 true d0_term))
  | false => ULift.up (fun h => absurd (PLift.down h) (by decide))

noncomputable def cuNat (G : ProdPresFunctor D0 SetCat) : NatTrans G0 G.toFunctor where
  app := cuApp G
  naturality := by
    intro x y f
    cases x <;> cases y
    · exact set_empty_eq _ _
    · exact set_empty_eq _ _
    · exact absurd (PLift.down f rfl) (by decide)
    · exact set_term_hom_eq (G.preserves.1 true d0_term) _ _

noncomputable def adj0 : Adjunction Lan0 (precompTimes p0 hp0 SetCat) where
  unit := NatTrans.mk (fun F => NatTrans.mk (fun _ => ULift.up (fun _ => PLift.up rfl))
      (fun _ => set_plift_eq _ _))
    (fun _ => nt_ext (fun _ => set_plift_eq _ _))
  counit := NatTrans.mk (fun G => cuNat G) (fun {G G'} _ => nt_ext (fun b => by
      cases b
      · exact set_empty_eq _ _
      · exact set_term_hom_eq (G'.preserves.1 true d0_term) _ _))
  left_triangle := fun _ => nt_ext (fun _ => set_plift_eq _ _)
  right_triangle := fun G => nt_ext (fun _ => set_term_hom_eq (G.preserves.1 true d0_term) _ _)

def fG : NatTrans G0 G1 where
  app := fun _ => ULift.up (fun _ => ⟨trivial⟩)
  naturality := fun _ => set_plift_eq _ _

theorem lan0_not_cocart : ¬ IsCocartesianFibration Lan0 := by
  intro h
  obtain ⟨a2, e, g, -, -⟩ := h F0P G1P fG
  exact Bool.false_ne_true (PLift.down (ULift.down (NatTrans.app e.inv false) ⟨trivial⟩))

theorem p0_not_cart : ¬ Nonempty (CartesianFibration p0) := by
  intro ⟨cf⟩
  exact Bool.false_ne_true (PLift.down (cf.liftIso false PUnit.unit ⟨fun _ => rfl⟩).hom rfl)

theorem part5 : ∃ (C0 D0 : Cat.{0}) (_ : HasFiniteProducts C0) (_ : HasFiniteProducts D0)
       (p0 : Functor C0 D0) (hp0 : PreservesFiniteProducts p0)
       (Lan0 : Functor (FunTimes C0 SetCat) (FunTimes D0 SetCat)),
      ¬ Nonempty (CartesianFibration p0) ∧
      Nonempty (Adjunction Lan0 (precompTimes p0 hp0 SetCat)) ∧
      ¬ IsCocartesianFibration Lan0 :=
  ⟨C0, D0, hC0, hD0, p0, hp0, Lan0, p0_not_cart, ⟨adj0⟩, lan0_not_cocart⟩


-- Part 1 ---------------------------------------------------------------

structure RSec {C : Cat.{u}} {D : Cat.{v}} (p : Functor C D) where
  tObj : D.Obj → C.Obj
  iso : ∀ d, Iso D (p.obj (tObj d)) d
  faith : ∀ {c : C.Obj} {d : D.Obj} (w1 w2 : C.Hom c (tObj d)), p.map w1 = p.map w2 → w1 = w2
  full : ∀ {c : C.Obj} {d : D.Obj} (v : D.Hom (p.obj c) (p.obj (tObj d))), ∃ w, p.map w = v

noncomputable def rsecOf {C : Cat.{u}} {D : Cat.{v}} (hC : HasFiniteProducts C) (p : Functor C D)
    (hp : PreservesFiniteProducts p) (cf : CartesianFibration p) : RSec p :=
  have hT : IsTerminal C hC.term := fun x => ⟨hC.termHom x, fun g => hC.term_uniq x g⟩
  have hpT : IsTerminal D (p.obj hC.term) := hp.1 _ hT
  { tObj := fun d => cf.liftObj d hC.term (Classical.choose (hpT d))
    iso := fun d => cf.liftIso d hC.term (Classical.choose (hpT d))
    faith := by
      intro c d w1 w2 h
      have hc := cf.lift_cartesian d hC.term (Classical.choose (hpT d))
      obtain ⟨w, -, -, hw⟩ := hc c (C.comp (cf.liftHom d hC.term _) w1) (p.map w1)
        (p.map_comp _ _).symm
      have e1 := hw w1 rfl rfl
      have e2 := hw w2 ((hC.term_uniq c _).trans (hC.term_uniq c _).symm) h.symm
      rw [e1, e2]
    full := by
      intro c d v
      have hc := cf.lift_cartesian d hC.term (Classical.choose (hpT d))
      obtain ⟨f, hf⟩ := hpT (p.obj c)
      obtain ⟨w, -, hw2, -⟩ := hc c (hC.termHom c) v ((hf _).trans (hf _).symm)
      exact ⟨w, hw2⟩ }

noncomputable def RSec.lift {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p)
    {c : C.Obj} {d : D.Obj} (v : D.Hom (p.obj c) (p.obj (S.tObj d))) : C.Hom c (S.tObj d) :=
  Classical.choose (S.full v)

theorem RSec.lift_spec {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p)
    {c : C.Obj} {d : D.Obj} (v : D.Hom (p.obj c) (p.obj (S.tObj d))) : p.map (S.lift v) = v :=
  Classical.choose_spec (S.full v)

noncomputable def RSec.t {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p) :
    Functor D C where
  obj := S.tObj
  map := fun {d d'} h => S.lift (D.comp (S.iso d').inv (D.comp h (S.iso d).hom))
  map_id := fun d => S.faith _ _ (by
    erw [S.lift_spec, p.map_id, D.id_comp]; exact (S.iso d).inv_hom)
  map_comp := fun {x y z} g f => S.faith _ _ (by
    erw [p.map_comp, S.lift_spec, S.lift_spec, S.lift_spec]
    simp only [Cat.assoc, hi_a])

theorem RSec.pt_map {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p) {d d' : D.Obj}
    (h : D.Hom d d') :
    p.map (S.t.map h) = D.comp (S.iso d').inv (D.comp h (S.iso d).hom) := S.lift_spec _

noncomputable def RSec.adj {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p) :
    Adjunction p S.t where
  unit := NatTrans.mk (fun c => S.lift (S.iso (p.obj c)).inv) (fun {x y} f => S.faith _ _ (by
    erw [p.map_comp, p.map_comp, S.pt_map, S.lift_spec, S.lift_spec, D.assoc, D.assoc,
      Iso.hom_inv, D.comp_id]; rfl))
  counit := NatTrans.mk (fun d => (S.iso d).hom) (fun {x y} h => by
    erw [comp_map' p S.t h, S.pt_map, hi_a]; rfl)
  left_triangle := fun x => by
    erw [S.lift_spec]; exact (S.iso _).hom_inv
  right_triangle := fun y => S.faith _ _ (by
    erw [p.map_comp, S.pt_map, S.lift_spec, p.map_id, D.assoc, D.assoc, ih_a, Iso.hom_inv])

noncomputable def RSec.niso {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p) :
    NatIso (Functor.comp p S.t) (Functor.id D) :=
  natIsoOf S.adj.counit (fun d => (S.iso d).inv) (fun d => (S.iso d).hom_inv)
    (fun d => (S.iso d).inv_hom)

theorem RSec.ff {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p) :
    IsFullyFaithful S.t := by
  intro x y
  refine ⟨fun f g h => ?_, fun h => ?_⟩
  · have e := congrArg (fun k => p.map k) h
    simp only [RSec.pt_map] at e
    have e2 := mono_c (S.iso y).hom (S.iso y).inv (S.iso y).hom_inv e
    exact epi_c (S.iso x).hom (S.iso x).inv (S.iso x).hom_inv e2
  · refine ⟨D.comp (S.iso y).hom (D.comp (p.map h) (S.iso x).inv), S.faith _ _ ?_⟩
    erw [RSec.pt_map, D.assoc, ih_a, D.assoc, Iso.inv_hom, D.comp_id]

theorem RSec.pres {C : Cat.{u}} {D : Cat.{v}} {p : Functor C D} (S : RSec p) :
    PreservesFiniteProducts S.t := by
  refine ⟨fun s hs x => ?_, fun x y q π₁ π₂ hq w f g => ?_⟩
  · obtain ⟨m, hm⟩ := hs (p.obj x)
    refine ⟨S.lift (D.comp (S.iso s).inv m), fun g => S.faith _ _ ?_⟩
    erw [S.lift_spec, ← hm (D.comp (S.iso s).hom (p.map g)), ih_a]
  · obtain ⟨m, hm1, hm2, hmu⟩ := hq (p.obj w) (D.comp (S.iso x).hom (p.map f))
      (D.comp (S.iso y).hom (p.map g))
    refine ⟨S.lift (D.comp (S.iso q).inv m), S.faith _ _ ?_, S.faith _ _ ?_,
      fun v hv1 hv2 => S.faith _ _ ?_⟩
    · erw [p.map_comp, RSec.pt_map, RSec.lift_spec, D.assoc, D.assoc, hi_a, hm1, ih_a]
    · erw [p.map_comp, RSec.pt_map, RSec.lift_spec, D.assoc, D.assoc, hi_a, hm2, ih_a]
    · have e1 : p.map (C.comp (S.t.map π₁) v) = p.map f := congrArg p.map hv1
      have e2 : p.map (C.comp (S.t.map π₂) v) = p.map g := congrArg p.map hv2
      erw [p.map_comp, RSec.pt_map, D.assoc, D.assoc] at e1
      erw [p.map_comp, RSec.pt_map, D.assoc, D.assoc] at e2
      have h1 : D.comp π₁ (D.comp (S.iso q).hom (p.map v)) = D.comp (S.iso x).hom (p.map f) := by
        erw [← e1, hi_a]; rfl
      have h2 : D.comp π₂ (D.comp (S.iso q).hom (p.map v)) = D.comp (S.iso y).hom (p.map g) := by
        erw [← e2, hi_a]; rfl
      erw [S.lift_spec, ← hmu _ h1 h2, ih_a]

theorem part1 : ∀ (C D : Cat.{0}), HasFiniteProducts C → HasFiniteProducts D →
      ∀ (p : Functor C D), PreservesFiniteProducts p → CartesianFibration p →
      ∃ (t : Functor D C),
        Nonempty (Adjunction p t) ∧
        Nonempty (NatIso (Functor.comp p t) (Functor.id D)) ∧
        IsFullyFaithful t ∧
        PreservesFiniteProducts t := by
  intro C D hC _ p hp cf
  exact ⟨(rsecOf hC p hp cf).t, ⟨(rsecOf hC p hp cf).adj⟩, ⟨(rsecOf hC p hp cf).niso⟩,
    (rsecOf hC p hp cf).ff, (rsecOf hC p hp cf).pres⟩

-- Part 2 ---------------------------------------------------------------

def precompAdj {C D : Cat.{0}} {E : Cat.{u}} {p : Functor C D} {t : Functor D C}
    (hp : PreservesFiniteProducts p) (ht : PreservesFiniteProducts t) (adj : Adjunction p t) :
    Adjunction (precompTimes t ht E) (precompTimes p hp E) where
  unit := NatTrans.mk (fun F => NatTrans.mk (fun c => F.toFunctor.map (adj.unit.app c))
      (fun {c c'} f => by
        show E.comp (F.toFunctor.map (t.map (p.map f))) (F.toFunctor.map (adj.unit.app c)) =
          E.comp (F.toFunctor.map (adj.unit.app c')) (F.toFunctor.map f)
        erw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
        exact congrArg (fun k => F.toFunctor.map k) (adj.unit.naturality f)))
    (fun {F F'} α => nt_ext (fun c => (NatTrans.naturality α (adj.unit.app c)).symm))
  counit := NatTrans.mk (fun G => NatTrans.mk (fun d => G.toFunctor.map (adj.counit.app d))
      (fun {d d'} h => by
        show E.comp (G.toFunctor.map h) (G.toFunctor.map (adj.counit.app d)) =
          E.comp (G.toFunctor.map (adj.counit.app d')) (G.toFunctor.map (p.map (t.map h)))
        erw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
        exact congrArg (fun k => G.toFunctor.map k) (adj.counit.naturality h)))
    (fun {G G'} β => nt_ext (fun d => (NatTrans.naturality β (adj.counit.app d)).symm))
  left_triangle := fun F => nt_ext (fun d => by
    show E.comp (F.toFunctor.map (t.map (adj.counit.app d)))
      (F.toFunctor.map (adj.unit.app (t.obj d))) = E.id _
    erw [← F.toFunctor.map_comp]
    erw [adj.right_triangle, F.toFunctor.map_id])
  right_triangle := fun G => nt_ext (fun c => by
    show E.comp (G.toFunctor.map (adj.counit.app (p.obj c)))
      (G.toFunctor.map (p.map (adj.unit.app c))) = E.id _
    erw [← G.toFunctor.map_comp]
    erw [adj.left_triangle, G.toFunctor.map_id])

def precompIso {C D : Cat.{0}} {E : Cat.{u}} {p : Functor C D} {t : Functor D C}
    (hp : PreservesFiniteProducts p) (ht : PreservesFiniteProducts t) (adj : Adjunction p t)
    (ni : NatIso (Functor.comp p t) (Functor.id D)) (hni : ni.hom = adj.counit) :
    NatIso (Functor.comp (precompTimes t ht E) (precompTimes p hp E))
      (Functor.id (FunTimes D E)) :=
  natIsoOf (precompAdj (E := E) hp ht adj).counit
    (fun G => NatTrans.mk (fun d => G.toFunctor.map (ni.inv.app d)) (fun {d d'} h => by
        show E.comp (G.toFunctor.map (p.map (t.map h))) (G.toFunctor.map (ni.inv.app d)) =
          E.comp (G.toFunctor.map (ni.inv.app d')) (G.toFunctor.map h)
        erw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
        exact congrArg (fun k => G.toFunctor.map k) (ni.inv.naturality h)))
    (fun G => nt_ext (fun d => by
      show E.comp (G.toFunctor.map (adj.counit.app d)) (G.toFunctor.map (ni.inv.app d)) = E.id _
      erw [← G.toFunctor.map_comp, ← hni]
      erw [ni.hom_inv, G.toFunctor.map_id]))
    (fun G => nt_ext (fun d => by
      show E.comp (G.toFunctor.map (ni.inv.app d)) (G.toFunctor.map (adj.counit.app d)) = E.id _
      erw [← G.toFunctor.map_comp, ← hni]
      erw [ni.inv_hom, G.toFunctor.map_id]))

theorem part2 : ∀ (C D : Cat.{0}) (E : Cat.{u}),
      HasFiniteProducts C → HasFiniteProducts D →
      ∀ (p : Functor C D) (hp : PreservesFiniteProducts p), CartesianFibration p →
      ∃ (Lan : Functor (FunTimes C E) (FunTimes D E)),
        Nonempty (Adjunction Lan (precompTimes p hp E)) ∧
        Nonempty (NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E))) := by
  intro C D E hC _ p hp cf
  let S := rsecOf hC p hp cf
  exact ⟨precompTimes S.t S.pres E, ⟨precompAdj hp S.pres S.adj⟩,
    ⟨precompIso hp S.pres S.adj S.niso rfl⟩⟩


-- Part 3 ---------------------------------------------------------------

theorem s1_i {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (φ : NatIso (Functor.comp U R) (Functor.id B)) (x : B.Obj) :
    φ.hom.app (U.obj (R.obj x)) = U.map (R.map (φ.hom.app x)) :=
  mono_c (φ.inv.app x) (φ.hom.app x) (φ.inv_hom x) (φ.hom.naturality (φ.hom.app x))

theorem s1_ii {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) (x : B.Obj) :
    a2.counit.app (U.obj (R.obj x)) = U.map (R.map (a2.counit.app x)) := by
  have n1 : B.comp (φ.hom.app x) (a2.counit.app (U.obj (R.obj x))) =
      B.comp (a2.counit.app x) (U.map (R.map (φ.hom.app x))) :=
    a2.counit.naturality (φ.hom.app x)
  have n2 : B.comp (a2.counit.app x) (φ.hom.app (U.obj (R.obj x))) =
      B.comp (φ.hom.app x) (U.map (R.map (a2.counit.app x))) :=
    φ.hom.naturality (a2.counit.app x)
  apply mono_c (φ.inv.app x) (φ.hom.app x) (φ.inv_hom x)
  erw [n1, ← s1_i φ x, n2]
  all_goals rfl

theorem s1_iii {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) (x : B.Obj) :
    B.comp (U.map (a2.unit.app (R.obj x))) (a2.counit.app (U.obj (R.obj x))) =
      B.id (U.obj (R.obj (U.obj (R.obj x)))) := by
  have n : A.comp (R.map (U.map (R.map (a2.counit.app x))))
      (a2.unit.app (R.obj (U.obj (R.obj x)))) =
      A.comp (a2.unit.app (R.obj x)) (R.map (a2.counit.app x)) :=
    a2.unit.naturality (R.map (a2.counit.app x))
  erw [s1_ii a2 φ x, ← U.map_comp, ← n, U.map_comp, ← s1_ii a2 φ x,
    ← s1_ii a2 φ (U.obj (R.obj x))]
  exact a2.left_triangle (R.obj (U.obj (R.obj x)))

def kap {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) (x : B.Obj) :
    B.Hom x (U.obj (R.obj x)) :=
  B.comp (φ.hom.app (U.obj (R.obj x))) (B.comp (U.map (a2.unit.app (R.obj x))) (φ.inv.app x))

theorem s1_K {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) (x : B.Obj) :
    B.comp (a2.counit.app x) (φ.hom.app (U.obj (R.obj x))) =
      B.comp (φ.hom.app x) (a2.counit.app (U.obj (R.obj x))) := by
  erw [s1_ii a2 φ x]; exact φ.hom.naturality (a2.counit.app x)

theorem s1_ek {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) (x : B.Obj) :
    B.comp (a2.counit.app x) (kap a2 φ x) = B.id x := by
  unfold kap
  erw [← B.assoc, s1_K a2 φ x, B.assoc, ← B.assoc (a2.counit.app _), a2.left_triangle,
    B.id_comp]
  exact φ.hom_inv x

theorem s1_ke {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) (x : B.Obj) :
    B.comp (kap a2 φ x) (a2.counit.app x) = B.id (U.obj (R.obj x)) := by
  have hb : B.comp (φ.inv.app x) (a2.counit.app x) =
      B.comp (a2.counit.app (U.obj (R.obj x))) (φ.inv.app (U.obj (R.obj x))) := by
    apply epi_c (φ.hom.app (U.obj (R.obj x))) (φ.inv.app (U.obj (R.obj x))) (φ.hom_inv _)
    erw [B.assoc, s1_K a2 φ x, ← B.assoc, φ.inv_hom x, B.id_comp, B.assoc,
      φ.inv_hom (U.obj (R.obj x)), B.comp_id]
    all_goals rfl
  unfold kap
  erw [B.assoc, B.assoc, hb, ← B.assoc (U.map _), s1_iii a2 φ x, B.id_comp]
  exact φ.hom_inv _

theorem ueta_kap {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) (a : A.Obj) :
    U.map (a2.unit.app a) = kap a2 φ (U.obj a) :=
  mono_c (kap a2 φ (U.obj a)) (a2.counit.app (U.obj a)) (s1_ke a2 φ (U.obj a))
    ((a2.left_triangle a).trans (s1_ek a2 φ (U.obj a)).symm)

theorem kap_nat {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) {y z : B.Obj}
    (f : B.Hom y z) :
    B.comp (kap a2 φ z) f = B.comp (U.map (R.map f)) (kap a2 φ y) := by
  have nat' : B.comp f (a2.counit.app y) = B.comp (a2.counit.app z) (U.map (R.map f)) :=
    a2.counit.naturality f
  apply mono_c (kap a2 φ z) (a2.counit.app z) (s1_ke a2 φ z)
  erw [← B.assoc, s1_ek a2 φ z, B.id_comp, ← B.assoc, ← nat', B.assoc, s1_ek a2 φ y, B.comp_id]
  all_goals rfl

def psi {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {L R : Functor B A}
    (a1 : Adjunction L U) (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B))
    (b : B.Obj) : B.Hom (U.obj (L.obj b)) b :=
  B.comp (a2.counit.app b) (B.comp (U.map (a1.counit.app (R.obj b))) (U.map (L.map (kap a2 φ b))))

theorem psi_eta {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {L R : Functor B A}
    (a1 : Adjunction L U) (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B))
    (b : B.Obj) : B.comp (psi a1 a2 φ b) (a1.unit.app b) = B.id b := by
  have n : B.comp (U.map (L.map (kap a2 φ b))) (a1.unit.app b) =
      B.comp (a1.unit.app (U.obj (R.obj b))) (kap a2 φ b) := a1.unit.naturality (kap a2 φ b)
  unfold psi
  erw [B.assoc, B.assoc, n, ← B.assoc (U.map (a1.counit.app (R.obj b))), a1.right_triangle,
    B.id_comp]
  exact s1_ek a2 φ b

theorem eta_epi {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {L R : Functor B A}
    (a1 : Adjunction L U) (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B))
    {b X : B.Obj} (g g' : B.Hom (U.obj (L.obj b)) X)
    (h : B.comp g (a1.unit.app b) = B.comp g' (a1.unit.app b)) : g = g' := by
  have key : ∀ k : B.Hom (U.obj (L.obj b)) X, k = B.comp (a2.counit.app X)
      (U.map (A.comp (a1.counit.app (R.obj X))
        (L.map (B.comp (kap a2 φ X) (B.comp k (a1.unit.app b)))))) := by
    intro k
    have ha : B.comp (U.map (A.comp (R.map k) (a2.unit.app (L.obj b)))) (a1.unit.app b) =
        B.comp (kap a2 φ X) (B.comp k (a1.unit.app b)) := by
      erw [U.map_comp, ueta_kap a2 φ (L.obj b), ← kap_nat a2 φ k, B.assoc]
      all_goals rfl
    erw [← ha, adj_T2 a1 (A.comp (R.map k) (a2.unit.app (L.obj b)))]
    exact (adj_T2 a2 k).symm
  exact (key g).trans ((congrArg (fun k0 => B.comp (a2.counit.app X)
      (U.map (A.comp (a1.counit.app (R.obj X)) (L.map (B.comp (kap a2 φ X) k0))))) h).trans
    (key g').symm)

theorem eta_psi {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {L R : Functor B A}
    (a1 : Adjunction L U) (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B))
    (b : B.Obj) : B.comp (a1.unit.app b) (psi a1 a2 φ b) = B.id (U.obj (L.obj b)) :=
  eta_epi a1 a2 φ _ _ (by erw [B.assoc, psi_eta a1 a2 φ b, B.comp_id, B.id_comp])

theorem U_pres_po {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {R : Functor B A}
    (a2 : Adjunction U R) : PreservesPushouts U := by
  intro a b c q f g inl inr hpo
  obtain ⟨hcomm, huniv⟩ := hpo
  refine ⟨by erw [← U.map_comp, ← U.map_comp, hcomm], fun w u v huv => ?_⟩
  have nb : A.comp (R.map (U.map f)) (a2.unit.app a) = A.comp (a2.unit.app b) f :=
    a2.unit.naturality f
  have nc : A.comp (R.map (U.map g)) (a2.unit.app a) = A.comp (a2.unit.app c) g :=
    a2.unit.naturality g
  have e : A.comp (A.comp (R.map u) (a2.unit.app b)) f =
      A.comp (A.comp (R.map v) (a2.unit.app c)) g := by
    erw [A.assoc, A.assoc, ← nb, ← nc, ← A.assoc, ← A.assoc, ← R.map_comp, ← R.map_comp, huv]
  obtain ⟨h, h1, h2, hu⟩ := huniv (R.obj w) _ _ e
  have nu : B.comp u (a2.counit.app (U.obj b)) = B.comp (a2.counit.app w) (U.map (R.map u)) :=
    a2.counit.naturality u
  have nv : B.comp v (a2.counit.app (U.obj c)) = B.comp (a2.counit.app w) (U.map (R.map v)) :=
    a2.counit.naturality v
  refine ⟨B.comp (a2.counit.app w) (U.map h), ?_, ?_, fun h' hh1 hh2 => ?_⟩
  · erw [B.assoc, ← U.map_comp, h1, U.map_comp, ← B.assoc, ← nu, B.assoc, a2.left_triangle,
      B.comp_id]
  · erw [B.assoc, ← U.map_comp, h2, U.map_comp, ← B.assoc, ← nv, B.assoc, a2.left_triangle,
      B.comp_id]
  · have nq1 : A.comp (R.map (U.map inl)) (a2.unit.app b) = A.comp (a2.unit.app q) inl :=
      a2.unit.naturality inl
    have nq2 : A.comp (R.map (U.map inr)) (a2.unit.app c) = A.comp (a2.unit.app q) inr :=
      a2.unit.naturality inr
    have hk : A.comp (R.map h') (a2.unit.app q) = h := hu _
      (by erw [A.assoc, ← nq1, ← A.assoc, ← R.map_comp, hh1] <;> rfl)
      (by erw [A.assoc, ← nq2, ← A.assoc, ← R.map_comp, hh2] <;> rfl)
    have ne' : B.comp h' (a2.counit.app (U.obj q)) =
        B.comp (a2.counit.app w) (U.map (R.map h')) := a2.counit.naturality h'
    erw [← hk, U.map_comp, ← B.assoc, ← ne', B.assoc, a2.left_triangle, B.comp_id]

theorem cocart {A : Cat.{u}} {B : Cat.{v}} {U : Functor A B} {L R : Functor B A}
    (hpo : ∀ {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom a c),
      ∃ q inl inr, IsPushout A f g q inl inr)
    (a1 : Adjunction L U) (a2 : Adjunction U R) (φ : NatIso (Functor.comp U R) (Functor.id B)) :
    IsCocartesianFibration U := by
  intro x1 b2 f
  obtain ⟨P, inl, inr, hcomm, huniv⟩ :=
    hpo (a := L.obj (U.obj x1)) (b := x1) (c := L.obj b2) (a1.counit.app x1) (L.map f)
  obtain ⟨Ucomm, Uuniv⟩ := U_pres_po a2 _ _ _ _ ⟨hcomm, huniv⟩
  have nf : B.comp (U.map (L.map f)) (a1.unit.app (U.obj x1)) = B.comp (a1.unit.app b2) f :=
    a1.unit.naturality f
  have hrt : B.comp (U.map (a1.counit.app x1)) (a1.unit.app (U.obj x1)) = B.id (U.obj x1) :=
    a1.right_triangle x1
  have hc : B.comp f (U.map (a1.counit.app x1)) =
      B.comp (psi a1 a2 φ b2) (U.map (L.map f)) := by
    apply eta_epi a1 a2 φ
    erw [B.assoc, hrt, B.comp_id, B.assoc, nf, ← B.assoc, psi_eta a1 a2 φ b2, B.id_comp]
  obtain ⟨hh, hh1, hh2, -⟩ := Uuniv b2 f (psi a1 a2 φ b2) hc
  obtain ⟨h0, -, -, h0u⟩ := Uuniv (U.obj P) (U.map inl) (U.map inr) Ucomm
  refine ⟨P, ⟨hh, B.comp (U.map inr) (a1.unit.app b2), ?_, ?_⟩, inl, hh1, ?_⟩
  · erw [← B.assoc, hh2, psi_eta a1 a2 φ b2]
  · refine (h0u _ ?_ ?_).trans (h0u (B.id _) (B.id_comp _) (B.id_comp _)).symm
    · erw [B.assoc, B.assoc, hh1, ← nf, ← B.assoc, ← U.map_comp, ← hcomm, U.map_comp, B.assoc,
        hrt, B.comp_id]
    · erw [B.assoc, B.assoc, hh2, eta_psi a1 a2 φ b2, B.comp_id]
  · intro x k u hu
    have nx : B.comp (U.map (L.map (B.comp u (B.comp (U.map inr) (a1.unit.app b2)))))
        (a1.unit.app b2) =
        B.comp (a1.unit.app (U.obj x)) (B.comp u (B.comp (U.map inr) (a1.unit.app b2))) :=
      a1.unit.naturality _
    have hQ : B.comp (B.comp u (B.comp (U.map inr) (a1.unit.app b2))) f = U.map k := by
      erw [B.assoc, B.assoc, ← nf, ← B.assoc (U.map inr), ← U.map_comp, ← hcomm, U.map_comp,
        B.assoc, hrt, B.comp_id, hu]
    have nk : A.comp k (a1.counit.app x1) = A.comp (a1.counit.app x) (L.map (U.map k)) :=
      a1.counit.naturality k
    have hv : A.comp k (a1.counit.app x1) = A.comp (A.comp (a1.counit.app x)
        (L.map (B.comp u (B.comp (U.map inr) (a1.unit.app b2))))) (L.map f) := by
      erw [A.assoc, ← L.map_comp, hQ, nk]
    obtain ⟨w, hw1, hw2, hwu⟩ := huniv x k _ hv
    refine ⟨w, hw1, ?_, fun w' hw'1 hw'2 => hwu w' hw'1 ?_⟩
    · have Ucond : B.comp (U.map k) (U.map (a1.counit.app x1)) =
          B.comp (U.map (A.comp (a1.counit.app x)
            (L.map (B.comp u (B.comp (U.map inr) (a1.unit.app b2)))))) (U.map (L.map f)) := by
        erw [← U.map_comp, ← U.map_comp, hv] <;> rfl
      obtain ⟨h1, -, -, h1u⟩ := Uuniv (U.obj x) (U.map k) _ Ucond
      have Hinr : B.comp u (U.map inr) = U.map (A.comp (a1.counit.app x)
          (L.map (B.comp u (B.comp (U.map inr) (a1.unit.app b2))))) := by
        apply eta_epi a1 a2 φ
        erw [U.map_comp, B.assoc, B.assoc, nx, ← B.assoc (U.map (a1.counit.app x)),
          a1.right_triangle, B.id_comp] <;> rfl
      exact (h1u (U.map w) (by erw [← U.map_comp, hw1] <;> rfl) (by erw [← U.map_comp, hw2] <;> rfl)).trans
        (h1u u hu Hinr).symm
    · erw [← adj_T2 a1 (A.comp w' inr), U.map_comp, hw'2, B.assoc]

theorem hpoOf {A : Cat.{u}} (P : HasPushouts A) : ∀ {a b c : A.Obj} (f : A.Hom a b)
    (g : A.Hom a c), ∃ q inl inr, IsPushout A f g q inl inr :=
  fun f g => ⟨P.poObj f g, P.inl f g, P.inr f g, P.comm f g, fun _ u v h =>
    ⟨P.desc f g u v h, P.desc_inl f g u v h, P.desc_inr f g u v h,
      fun h' h1 h2 => P.desc_uniq f g u v h h' h1 h2⟩⟩

theorem part3 : ∀ (A B : Cat.{u}), HasPushouts A →
      ∀ (U : Functor A B) (L R : Functor B A),
        Adjunction L U → Adjunction U R →
        NatIso (Functor.comp U R) (Functor.id B) →
        Nonempty (NatIso (Functor.id B) (Functor.comp U L)) ∧
        PreservesPushouts U ∧
        IsCocartesianFibration U := by
  intro A B P U L R a1 a2 φ
  exact ⟨⟨natIsoOf a1.unit (fun b => psi a1 a2 φ b) (fun b => eta_psi a1 a2 φ b)
    (fun b => psi_eta a1 a2 φ b)⟩, U_pres_po a2, cocart (hpoOf P) a1 a2 φ⟩


-- Part 4 ---------------------------------------------------------------

def adjComp {X : Cat.{u}} {Y : Cat.{v}} {Z : Cat.{w}} {L1 : Functor X Y} {R1 : Functor Y X}
    {L2 : Functor Y Z} {R2 : Functor Z Y} (a : Adjunction L1 R1) (b : Adjunction L2 R2) :
    Adjunction (Functor.comp L2 L1) (Functor.comp R1 R2) where
  unit := NatTrans.mk (fun x => X.comp (R1.map (b.unit.app (L1.obj x))) (a.unit.app x))
    (fun {x x'} f => by
      have nb : Y.comp (R2.map (L2.map (L1.map f))) (b.unit.app (L1.obj x)) =
          Y.comp (b.unit.app (L1.obj x')) (L1.map f) := b.unit.naturality (L1.map f)
      have na : X.comp (R1.map (L1.map f)) (a.unit.app x) = X.comp (a.unit.app x') f :=
        a.unit.naturality f
      show X.comp (R1.map (R2.map (L2.map (L1.map f))))
          (X.comp (R1.map (b.unit.app (L1.obj x))) (a.unit.app x)) =
        X.comp (X.comp (R1.map (b.unit.app (L1.obj x'))) (a.unit.app x')) f
      erw [← X.assoc, ← R1.map_comp, nb, R1.map_comp, X.assoc, na, X.assoc] <;> rfl)
  counit := NatTrans.mk (fun z => Z.comp (b.counit.app z) (L2.map (a.counit.app (R2.obj z))))
    (fun {z z'} g => by
      have ne2 : Z.comp g (b.counit.app z) = Z.comp (b.counit.app z') (L2.map (R2.map g)) :=
        b.counit.naturality g
      have ne1 : Y.comp (R2.map g) (a.counit.app (R2.obj z)) =
          Y.comp (a.counit.app (R2.obj z')) (L1.map (R1.map (R2.map g))) :=
        a.counit.naturality (R2.map g)
      show Z.comp g (Z.comp (b.counit.app z) (L2.map (a.counit.app (R2.obj z)))) =
        Z.comp (Z.comp (b.counit.app z') (L2.map (a.counit.app (R2.obj z'))))
          (L2.map (L1.map (R1.map (R2.map g))))
      erw [← Z.assoc, ne2, Z.assoc, ← L2.map_comp, ne1, L2.map_comp, Z.assoc] <;> rfl)
  left_triangle := fun x => by
    have n1 : Y.comp (a.counit.app (R2.obj (L2.obj (L1.obj x))))
        (L1.map (R1.map (b.unit.app (L1.obj x)))) =
        Y.comp (b.unit.app (L1.obj x)) (a.counit.app (L1.obj x)) :=
      (a.counit.naturality (b.unit.app (L1.obj x))).symm
    show Z.comp (Z.comp (b.counit.app (L2.obj (L1.obj x)))
        (L2.map (a.counit.app (R2.obj (L2.obj (L1.obj x))))))
        (L2.map (L1.map (X.comp (R1.map (b.unit.app (L1.obj x))) (a.unit.app x)))) =
      Z.id (L2.obj (L1.obj x))
    erw [L1.map_comp, L2.map_comp, Z.assoc, ← Z.assoc (L2.map _), ← L2.map_comp, n1,
      L2.map_comp, Z.assoc, ← L2.map_comp, a.left_triangle, L2.map_id, Z.comp_id,
      b.left_triangle]
  right_triangle := fun z => by
    have n1 : Y.comp (R2.map (L2.map (a.counit.app (R2.obj z))))
        (b.unit.app (L1.obj (R1.obj (R2.obj z)))) =
        Y.comp (b.unit.app (R2.obj z)) (a.counit.app (R2.obj z)) :=
      b.unit.naturality (a.counit.app (R2.obj z))
    show X.comp (R1.map (R2.map (Z.comp (b.counit.app z) (L2.map (a.counit.app (R2.obj z))))))
        (X.comp (R1.map (b.unit.app (L1.obj (R1.obj (R2.obj z)))))
          (a.unit.app (R1.obj (R2.obj z)))) = X.id (R1.obj (R2.obj z))
    erw [R2.map_comp, R1.map_comp, X.assoc, ← X.assoc (R1.map (R2.map (L2.map _))),
      ← R1.map_comp, n1, R1.map_comp, X.assoc, a.right_triangle, X.comp_id, ← R1.map_comp,
      b.right_triangle, R1.map_id] <;> rfl

def adjRestrict {C D : Cat.{0}} {E : Cat.{u}} {M : Functor (FunCat D E) (FunTimes C E)}
    (N : Functor (FunTimes C E) (FunTimes D E))
    (a : Adjunction M (Functor.comp (inclTimes D E) N)) :
    Adjunction (Functor.comp M (inclTimes D E)) N where
  unit := NatTrans.mk (fun G => a.unit.app G.toFunctor) (fun α => a.unit.naturality α)
  counit := NatTrans.mk (fun F => a.counit.app F) (fun β => a.counit.naturality β)
  left_triangle := fun G => a.left_triangle G.toFunctor
  right_triangle := fun F => a.right_triangle F

def adjTransfer {X : Cat.{u}} {Y : Cat.{v}} {L : Functor X Y} {R R' : Functor Y X}
    (a : Adjunction L R) (θ : NatIso R R') : Adjunction L R' where
  unit := NatTrans.mk (fun x => X.comp (θ.hom.app (L.obj x)) (a.unit.app x)) (fun {x x'} f => by
    have nθ : X.comp (R'.map (L.map f)) (θ.hom.app (L.obj x)) =
        X.comp (θ.hom.app (L.obj x')) (R.map (L.map f)) := θ.hom.naturality (L.map f)
    have nη : X.comp (R.map (L.map f)) (a.unit.app x) = X.comp (a.unit.app x') f :=
      a.unit.naturality f
    show X.comp (R'.map (L.map f)) (X.comp (θ.hom.app (L.obj x)) (a.unit.app x)) =
      X.comp (X.comp (θ.hom.app (L.obj x')) (a.unit.app x')) f
    erw [← X.assoc, nθ, X.assoc, nη, X.assoc] <;> rfl)
  counit := NatTrans.mk (fun y => Y.comp (a.counit.app y) (L.map (θ.inv.app y)))
    (fun {y y'} g => by
    have nε : Y.comp g (a.counit.app y) = Y.comp (a.counit.app y') (L.map (R.map g)) :=
      a.counit.naturality g
    have nθi : X.comp (R.map g) (θ.inv.app y) = X.comp (θ.inv.app y') (R'.map g) :=
      θ.inv.naturality g
    show Y.comp g (Y.comp (a.counit.app y) (L.map (θ.inv.app y))) =
      Y.comp (Y.comp (a.counit.app y') (L.map (θ.inv.app y'))) (L.map (R'.map g))
    erw [← Y.assoc, nε, Y.assoc, ← L.map_comp, nθi, L.map_comp, Y.assoc] <;> rfl)
  left_triangle := fun x => by
    show Y.comp (Y.comp (a.counit.app (L.obj x)) (L.map (θ.inv.app (L.obj x))))
      (L.map (X.comp (θ.hom.app (L.obj x)) (a.unit.app x))) = Y.id (L.obj x)
    erw [L.map_comp, Y.assoc, ← Y.assoc (L.map (θ.inv.app _)), ← L.map_comp, θ.inv_hom, L.map_id,
      Y.id_comp, a.left_triangle]
  right_triangle := fun y => by
    have nθm : X.comp (R'.map (Y.comp (a.counit.app y) (L.map (θ.inv.app y))))
        (θ.hom.app (L.obj (R'.obj y))) =
        X.comp (θ.hom.app y) (R.map (Y.comp (a.counit.app y) (L.map (θ.inv.app y)))) :=
      θ.hom.naturality _
    have nηθ : X.comp (R.map (L.map (θ.inv.app y))) (a.unit.app (R'.obj y)) =
        X.comp (a.unit.app (R.obj y)) (θ.inv.app y) := a.unit.naturality (θ.inv.app y)
    show X.comp (R'.map (Y.comp (a.counit.app y) (L.map (θ.inv.app y))))
      (X.comp (θ.hom.app (L.obj (R'.obj y))) (a.unit.app (R'.obj y))) = X.id (R'.obj y)
    erw [← X.assoc, nθm, X.assoc, R.map_comp, X.assoc, nηθ, ← X.assoc (R.map (a.counit.app y)),
      a.right_triangle, X.id_comp, θ.hom_inv]

def luTheta {X : Cat.{u}} {Y : Cat.{v}} {F1 F2 : Functor X Y} {R : Functor Y X}
    (a : Adjunction F1 R) (b : Adjunction F2 R) : NatTrans F1 F2 :=
  NatTrans.mk (fun x => Y.comp (a.counit.app (F2.obj x)) (F1.map (b.unit.app x)))
    (fun {x y} f => by
    have n1 : Y.comp (F2.map f) (a.counit.app (F2.obj x)) =
        Y.comp (a.counit.app (F2.obj y)) (F1.map (R.map (F2.map f))) :=
      a.counit.naturality (F2.map f)
    have n2 : X.comp (R.map (F2.map f)) (b.unit.app x) = X.comp (b.unit.app y) f :=
      b.unit.naturality f
    show Y.comp (F2.map f) (Y.comp (a.counit.app (F2.obj x)) (F1.map (b.unit.app x))) =
      Y.comp (Y.comp (a.counit.app (F2.obj y)) (F1.map (b.unit.app y))) (F1.map f)
    erw [← Y.assoc, n1, Y.assoc, ← F1.map_comp, n2, F1.map_comp, Y.assoc] <;> rfl)

theorem luTheta_inv {X : Cat.{u}} {Y : Cat.{v}} {F1 F2 : Functor X Y} {R : Functor Y X}
    (a : Adjunction F1 R) (b : Adjunction F2 R) (x : X.Obj) :
    Y.comp ((luTheta a b).app x) ((luTheta b a).app x) = Y.id (F2.obj x) := by
  have n1 : Y.comp (F1.map (b.unit.app x)) (b.counit.app (F1.obj x)) =
      Y.comp (b.counit.app (F1.obj (R.obj (F2.obj x))))
        (F2.map (R.map (F1.map (b.unit.app x)))) := b.counit.naturality _
  have n2 : Y.comp (a.counit.app (F2.obj x)) (b.counit.app (F1.obj (R.obj (F2.obj x)))) =
      Y.comp (b.counit.app (F2.obj x)) (F2.map (R.map (a.counit.app (F2.obj x)))) :=
    b.counit.naturality _
  have n3 : X.comp (R.map (F1.map (b.unit.app x))) (a.unit.app x) =
      X.comp (a.unit.app (R.obj (F2.obj x))) (b.unit.app x) := a.unit.naturality _
  show Y.comp (Y.comp (a.counit.app (F2.obj x)) (F1.map (b.unit.app x)))
    (Y.comp (b.counit.app (F1.obj x)) (F2.map (a.unit.app x))) = Y.id (F2.obj x)
  erw [Y.assoc, ← Y.assoc (F1.map _), n1, ← Y.assoc, ← Y.assoc, n2, Y.assoc, Y.assoc,
    ← F2.map_comp, ← F2.map_comp, n3, ← X.assoc, a.right_triangle, X.id_comp, b.left_triangle]

def leftAdjUniq {X : Cat.{u}} {Y : Cat.{v}} {F1 F2 : Functor X Y} {R : Functor Y X}
    (a : Adjunction F1 R) (b : Adjunction F2 R) : NatIso F1 F2 :=
  natIsoOf (luTheta a b) (fun x => (luTheta b a).app x) (luTheta_inv a b) (luTheta_inv b a)

theorem po_ext {E : Cat.{u}} (PE : HasPushouts E) {a b c w : E.Obj} (f : E.Hom a b)
    (g : E.Hom a c) (k1 k2 : E.Hom (PE.poObj f g) w)
    (h1 : E.comp k1 (PE.inl f g) = E.comp k2 (PE.inl f g))
    (h2 : E.comp k1 (PE.inr f g) = E.comp k2 (PE.inr f g)) : k1 = k2 := by
  have hc : E.comp (E.comp k2 (PE.inl f g)) f = E.comp (E.comp k2 (PE.inr f g)) g := by
    rw [E.assoc, E.assoc, PE.comm]
  exact (PE.desc_uniq f g _ _ hc k1 h1 h2).trans (PE.desc_uniq f g _ _ hc k2 rfl rfl).symm

def poMap {C : Cat.{0}} {E : Cat.{u}} (PE : HasPushouts E) {F G H : Functor C E}
    (f : NatTrans F G) (g : NatTrans F H) {c c' : C.Obj} (m : C.Hom c c') :
    E.Hom (PE.poObj (f.app c) (g.app c)) (PE.poObj (f.app c') (g.app c')) :=
  PE.desc (f.app c) (g.app c) (E.comp (PE.inl (f.app c') (g.app c')) (G.map m))
    (E.comp (PE.inr (f.app c') (g.app c')) (H.map m)) (by
      erw [E.assoc, f.naturality m, ← E.assoc, PE.comm, E.assoc, ← g.naturality m, ← E.assoc]
        <;> rfl)

def poFun {C : Cat.{0}} {E : Cat.{u}} (PE : HasPushouts E) {F G H : Functor C E}
    (f : NatTrans F G) (g : NatTrans F H) : Functor C E where
  obj := fun c => PE.poObj (f.app c) (g.app c)
  map := fun m => poMap PE f g m
  map_id := fun c => (PE.desc_uniq _ _ _ _ _ _ (by erw [E.id_comp, G.map_id, E.comp_id])
    (by erw [E.id_comp, H.map_id, E.comp_id])).symm
  map_comp := fun {c c' c''} m' m => (PE.desc_uniq _ _ _ _ _ _
    (by unfold poMap; erw [E.assoc, PE.desc_inl, ← E.assoc, PE.desc_inl, E.assoc, ← G.map_comp]
          <;> rfl)
    (by unfold poMap; erw [E.assoc, PE.desc_inr, ← E.assoc, PE.desc_inr, E.assoc, ← H.map_comp]
          <;> rfl)).symm

def poInl {C : Cat.{0}} {E : Cat.{u}} (PE : HasPushouts E) {F G H : Functor C E}
    (f : NatTrans F G) (g : NatTrans F H) : NatTrans G (poFun PE f g) :=
  NatTrans.mk (fun c => PE.inl (f.app c) (g.app c)) (fun _ => PE.desc_inl _ _ _ _ _)

def poInr {C : Cat.{0}} {E : Cat.{u}} (PE : HasPushouts E) {F G H : Functor C E}
    (f : NatTrans F G) (g : NatTrans F H) : NatTrans H (poFun PE f g) :=
  NatTrans.mk (fun c => PE.inr (f.app c) (g.app c)) (fun _ => PE.desc_inr _ _ _ _ _)

def poDesc {C : Cat.{0}} {E : Cat.{u}} (PE : HasPushouts E) {F G H : Functor C E}
    (f : NatTrans F G) (g : NatTrans F H) (W : Functor C E) (u : NatTrans G W) (v : NatTrans H W)
    (hp : ∀ c, E.comp (u.app c) (f.app c) = E.comp (v.app c) (g.app c)) :
    NatTrans (poFun PE f g) W :=
  NatTrans.mk (fun c => PE.desc (f.app c) (g.app c) (u.app c) (v.app c) (hp c))
    (fun {c c'} m => by
      apply po_ext PE (f.app c) (g.app c)
      · erw [E.assoc, PE.desc_inl, E.assoc, PE.desc_inl, ← E.assoc, PE.desc_inl]
        exact u.naturality m
      · erw [E.assoc, PE.desc_inr, E.assoc, PE.desc_inr, ← E.assoc, PE.desc_inr]
        exact v.naturality m)

theorem timesPO {C : Cat.{0}} {E : Cat.{u}} (PE : HasPushouts E)
    (reflC : Functor (FunCat C E) (FunTimes C E)) (adjR : Adjunction reflC (inclTimes C E)) :
    ∀ {a b c : (FunTimes C E).Obj} (f : (FunTimes C E).Hom a b) (g : (FunTimes C E).Hom a c),
      ∃ q inl inr, IsPushout (FunTimes C E) f g q inl inr := by
  intro a b c f g
  refine ⟨reflC.obj (poFun PE f g),
    NatTrans.comp (adjR.unit.app (poFun PE f g)) (poInl PE f g),
    NatTrans.comp (adjR.unit.app (poFun PE f g)) (poInr PE f g), ?_, ?_⟩
  · exact nt_ext (fun x => (E.assoc _ _ _).trans
      ((congrArg (fun k => E.comp (NatTrans.app (adjR.unit.app (poFun PE f g)) x) k)
        (PE.comm (NatTrans.app f x) (NatTrans.app g x))).trans (E.assoc _ _ _).symm))
  · intro W u v huv
    have hp : ∀ x, E.comp (NatTrans.app u x) (NatTrans.app f x) =
        E.comp (NatTrans.app v x) (NatTrans.app g x) :=
      fun x => congrArg (fun α => NatTrans.app α x) huv
    obtain ⟨h, hdef⟩ : ∃ h : (FunTimes C E).Hom (reflC.obj (poFun PE f g)) W,
        h = (FunTimes C E).comp (adjR.counit.app W) (reflC.map (poDesc PE f g W.toFunctor u v hp)) :=
      ⟨_, rfl⟩
    have t1 : (FunCat C E).comp ((inclTimes C E).map h) (adjR.unit.app (poFun PE f g)) =
        poDesc PE f g W.toFunctor u v hp := by
      rw [hdef]; exact adj_T1 adjR (poDesc PE f g W.toFunctor u v hp)
    have t1c : ∀ x, E.comp (NatTrans.app h x) (NatTrans.app (adjR.unit.app (poFun PE f g)) x) =
        PE.desc (NatTrans.app f x) (NatTrans.app g x) (NatTrans.app u x) (NatTrans.app v x) (hp x) :=
      fun x => congrArg (fun α => NatTrans.app α x) t1
    refine ⟨h, nt_ext (fun x => (E.assoc _ _ _).symm.trans
        ((congrArg (fun k => E.comp k (PE.inl (NatTrans.app f x) (NatTrans.app g x))) (t1c x)).trans
          (PE.desc_inl _ _ _ _ _))),
      nt_ext (fun x => (E.assoc _ _ _).symm.trans
        ((congrArg (fun k => E.comp k (PE.inr (NatTrans.app f x) (NatTrans.app g x))) (t1c x)).trans
          (PE.desc_inr _ _ _ _ _))), fun h' hh1 hh2 => ?_⟩
    have hk : (FunCat C E).comp ((inclTimes C E).map h') (adjR.unit.app (poFun PE f g)) =
        poDesc PE f g W.toFunctor u v hp :=
      nt_ext (fun x => po_ext PE (NatTrans.app f x) (NatTrans.app g x) _ _
        ((E.assoc _ _ _).trans ((congrArg (fun α => NatTrans.app α x) hh1).trans
          (PE.desc_inl _ _ _ _ _).symm))
        ((E.assoc _ _ _).trans ((congrArg (fun α => NatTrans.app α x) hh2).trans
          (PE.desc_inr _ _ _ _ _).symm)))
    rw [hdef]
    exact (adj_T2 adjR h').symm.trans
      (congrArg (fun k => (FunTimes C E).comp (adjR.counit.app W) (reflC.map k)) hk)

theorem part4 : ∀ (C D : Cat.{0}) (E : Cat.{u}),
      HasFiniteProducts C → HasFiniteProducts D → HasPushouts E →
      ∀ (p : Functor C D) (hp : PreservesFiniteProducts p), CartesianFibration p →
      ∀ (reflC : Functor (FunCat C E) (FunTimes C E)),
        Adjunction reflC (inclTimes C E) →
        NatIso (Functor.comp reflC (inclTimes C E)) (Functor.id (FunTimes C E)) →
      ∀ (Lan : Functor (FunTimes C E) (FunTimes D E)),
        Adjunction Lan (precompTimes p hp E) →
        NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E)) →
      (∀ (t : Functor D C), Adjunction p t →
        ∃ (LanT : Functor (FunCat D E) (FunCat C E)), Nonempty (Adjunction LanT (precomp t E))) →
      IsCocartesianFibration Lan := by
  intro C D E hC _ PE p hp cf reflC adjR _ Lan adjL isoL hLanT
  obtain ⟨LanT, ⟨adjT⟩⟩ := hLanT (rsecOf hC p hp cf).t (rsecOf hC p hp cf).adj
  have aC := adjComp adjT adjR
  exact cocart (timesPO PE reflC adjR)
    (adjTransfer (adjRestrict (precompTimes (rsecOf hC p hp cf).t (rsecOf hC p hp cf).pres E)
      aC)
      (leftAdjUniq (precompAdj (E := E) hp (rsecOf hC p hp cf).pres (rsecOf hC p hp cf).adj) adjL))
    adjL isoL

end OMA.P_mo_441868

theorem OMA.solution : type_of% @OMA.S_mo_441868.main :=
  ⟨OMA.P_mo_441868.part1, OMA.P_mo_441868.part2, OMA.P_mo_441868.part3, OMA.P_mo_441868.part4,
    OMA.P_mo_441868.part5⟩
