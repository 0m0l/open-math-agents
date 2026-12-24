import OMAStatements.S_mo_441868

open OMA.S_mo_441868

universe u v w

-- ============================================================================
-- Section 1: Basic Categorical Helpers (reduced types for clean rewriting)
-- ============================================================================

private theorem natTrans_ext {C : Cat.{u}} {D : Cat.{v}} {F G : Functor C D}
    {α β : NatTrans F G} (h : ∀ x : C.Obj, α.app x = β.app x) : α = β := by
  cases α with
  | mk a1 n1 =>
    cases β with
    | mk a2 n2 =>
      have ha : a1 = a2 := funext h
      subst ha
      rfl

private def isoSymm {C : Cat.{u}} {x y : C.Obj} (e : Iso C x y) : Iso C y x where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private theorem iso_cancel_left {C : Cat.{u}} {x y z : C.Obj} (e : Iso C y z)
    {f g : C.Hom x y} (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  have h1 := congrArg (C.comp e.inv) h
  rw [← C.assoc, ← C.assoc, e.inv_hom, C.id_comp, C.id_comp] at h1
  exact h1

private theorem iso_cancel_right {C : Cat.{u}} {x y z : C.Obj} (e : Iso C x y)
    {f g : C.Hom y z} (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  have h1 := congrArg (fun k => C.comp k e.inv) h
  rw [C.assoc, C.assoc, e.hom_inv, C.comp_id, C.comp_id] at h1
  exact h1

private def adjUnit {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (x : C.Obj) : C.Hom x (R.obj (L.obj x)) :=
  adj.unit.app x

private def adjCounit {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (y : D.Obj) : D.Hom (L.obj (R.obj y)) y :=
  adj.counit.app y

private theorem adjUnit_nat {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x y : C.Obj} (f : C.Hom x y) :
    C.comp (R.map (L.map f)) (adjUnit adj x) = C.comp (adjUnit adj y) f :=
  adj.unit.naturality f

private theorem adjCounit_nat {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x y : D.Obj} (f : D.Hom x y) :
    D.comp f (adjCounit adj x) = D.comp (adjCounit adj y) (L.map (R.map f)) :=
  adj.counit.naturality f

private theorem adj_left_tri {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (x : C.Obj) :
    D.comp (adjCounit adj (L.obj x)) (L.map (adjUnit adj x)) = D.id (L.obj x) :=
  adj.left_triangle x

private theorem adj_right_tri {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (y : D.Obj) :
    C.comp (R.map (adjCounit adj y)) (adjUnit adj (R.obj y)) = C.id (R.obj y) :=
  adj.right_triangle y

private def adj_toRight {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (f : D.Hom (L.obj x) y) :
    C.Hom x (R.obj y) :=
  C.comp (R.map f) (adjUnit adj x)

private def adj_toLeft {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (g : C.Hom x (R.obj y)) :
    D.Hom (L.obj x) y :=
  D.comp (adjCounit adj y) (L.map g)

private theorem adj_toLeft_toRight {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (f : D.Hom (L.obj x) y) :
    adj_toLeft adj (adj_toRight adj f) = f := by
  dsimp [adj_toLeft, adj_toRight]
  rw [L.map_comp, ← D.assoc, ← adjCounit_nat adj f, D.assoc, adj_left_tri adj x, D.comp_id]

private theorem adj_toRight_toLeft {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (g : C.Hom x (R.obj y)) :
    adj_toRight adj (adj_toLeft adj g) = g := by
  dsimp [adj_toLeft, adj_toRight]
  rw [R.map_comp, C.assoc, adjUnit_nat adj g, ← C.assoc, adj_right_tri adj y, C.id_comp]

private theorem adj_right_left_eq {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (g : C.Hom x (R.obj y)) :
    C.comp (R.map (adj_toLeft adj g)) (adjUnit adj x) = g :=
  adj_toRight_toLeft adj g

private theorem adj_toRight_inj {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} {f1 f2 : D.Hom (L.obj x) y}
    (h : adj_toRight adj f1 = adj_toRight adj f2) : f1 = f2 := by
  have h1 := congrArg (adj_toLeft adj) h
  rw [adj_toLeft_toRight, adj_toLeft_toRight] at h1
  exact h1

private theorem adj_toLeft_inj {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} {g1 g2 : C.Hom x (R.obj y)}
    (h : adj_toLeft adj g1 = adj_toLeft adj g2) : g1 = g2 := by
  have h1 := congrArg (adj_toRight adj) h
  rw [adj_toRight_toLeft, adj_toRight_toLeft] at h1
  exact h1

/-- Every right adjoint preserves finite products (terminal objects and binary products). -/
private theorem rightAdjoint_preservesFiniteProducts {C : Cat.{u}} {D : Cat.{v}}
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) :
    PreservesFiniteProducts R := by
  constructor
  · intro t ht x
    rcases ht (L.obj x) with ⟨f, hf⟩
    refine ⟨adj_toRight adj f, fun g => ?_⟩
    apply adj_toLeft_inj adj
    rw [adj_toLeft_toRight]
    exact hf (adj_toLeft adj g)
  · intro x y p π₁ π₂ hp w f g
    rcases hp (L.obj w) (adj_toLeft adj f) (adj_toLeft adj g) with ⟨u, hu1, hu2, huniq⟩
    refine ⟨adj_toRight adj u, ?_, ?_, ?_⟩
    · apply adj_toLeft_inj adj
      dsimp [adj_toLeft, adj_toRight]
      rw [L.map_comp, ← D.assoc, ← adjCounit_nat adj π₁, D.assoc]
      have htri : D.comp (adjCounit adj p) (L.map (C.comp (R.map u) (adjUnit adj w))) = u :=
        adj_toLeft_toRight adj u
      rw [htri, hu1]
      rfl
    · apply adj_toLeft_inj adj
      dsimp [adj_toLeft, adj_toRight]
      rw [L.map_comp, ← D.assoc, ← adjCounit_nat adj π₂, D.assoc]
      have htri : D.comp (adjCounit adj p) (L.map (C.comp (R.map u) (adjUnit adj w))) = u :=
        adj_toLeft_toRight adj u
      rw [htri, hu2]
      rfl
    · intro v hv1 hv2
      apply adj_toLeft_inj adj
      rw [adj_toLeft_toRight]
      apply huniq (adj_toLeft adj v)
      · dsimp [adj_toLeft]
        rw [← D.assoc, adjCounit_nat adj π₁, D.assoc, ← L.map_comp, hv1]
      · dsimp [adj_toLeft]
        rw [← D.assoc, adjCounit_nat adj π₂, D.assoc, ← L.map_comp, hv2]

/-- Every left adjoint preserves pushouts. -/
private theorem leftAdjoint_preservesPushouts {A : Cat.{u}} {B : Cat.{v}}
    {U : Functor A B} {R : Functor B A} (adj : Adjunction U R) :
    PreservesPushouts U := by
  intro a b c q f g inl inr hpo
  rcases hpo with ⟨hcomm, huniv⟩
  constructor
  · rw [← U.map_comp, hcomm, U.map_comp]
  · intro w u v huv
    have hcomp : A.comp (adj_toRight adj u) f = A.comp (adj_toRight adj v) g := by
      apply adj_toLeft_inj adj
      have hU : ∀ {x y : A.Obj} (k : B.Hom (U.obj x) w) (m : A.Hom y x),
          adj_toLeft adj (A.comp (adj_toRight adj k) m) = B.comp k (U.map m) := by
        intro x y k m
        dsimp [adj_toLeft]
        rw [U.map_comp, ← B.assoc]
        exact congrArg (fun t => B.comp t (U.map m)) (adj_toLeft_toRight adj k)
      rw [hU u f, hU v g, huv]
    rcases huniv (R.obj w) (adj_toRight adj u) (adj_toRight adj v) hcomp with
      ⟨h, h1, h2, huniq⟩
    refine ⟨adj_toLeft adj h, ?_, ?_, ?_⟩
    · dsimp [adj_toLeft]
      rw [B.assoc, ← U.map_comp, h1]
      exact adj_toLeft_toRight adj u
    · dsimp [adj_toLeft]
      rw [B.assoc, ← U.map_comp, h2]
      exact adj_toLeft_toRight adj v
    · intro h' hh1 hh2
      apply adj_toRight_inj adj
      rw [adj_toRight_toLeft]
      apply huniq (adj_toRight adj h')
      · dsimp [adj_toRight]
        rw [A.assoc, ← adjUnit_nat adj inl, ← A.assoc, ← R.map_comp, hh1]
      · dsimp [adj_toRight]
        rw [A.assoc, ← adjUnit_nat adj inr, ← A.assoc, ← R.map_comp, hh2]

/-- Uniqueness of left adjoints up to natural isomorphism. -/
private def leftAdjoint_unique {A : Cat.{u}} {B : Cat.{v}}
    {L1 L2 : Functor A B} {R : Functor B A}
    (adj1 : Adjunction L1 R) (adj2 : Adjunction L2 R) : NatIso L1 L2 where
  hom :=
    { app := fun a => adj_toLeft adj1 (adjUnit adj2 a)
      naturality := fun {x y} f => by
        apply adj_toRight_inj adj1
        dsimp [adj_toRight]
        rw [R.map_comp, A.assoc, adj_right_left_eq adj1 (adjUnit adj2 x),
            R.map_comp, A.assoc, adjUnit_nat adj1 f, ← A.assoc,
            adj_right_left_eq adj1 (adjUnit adj2 y), adjUnit_nat adj2 f] }
  inv :=
    { app := fun a => adj_toLeft adj2 (adjUnit adj1 a)
      naturality := fun {x y} f => by
        apply adj_toRight_inj adj2
        dsimp [adj_toRight]
        rw [R.map_comp, A.assoc, adj_right_left_eq adj2 (adjUnit adj1 x),
            R.map_comp, A.assoc, adjUnit_nat adj2 f, ← A.assoc,
            adj_right_left_eq adj2 (adjUnit adj1 y), adjUnit_nat adj1 f] }
  hom_inv := fun x => by
    apply adj_toRight_inj adj2
    dsimp [adj_toRight]
    rw [R.map_comp, A.assoc, adj_right_left_eq adj2 (adjUnit adj1 x),
        adj_right_left_eq adj1 (adjUnit adj2 x), R.map_id, A.id_comp]
  inv_hom := fun x => by
    apply adj_toRight_inj adj1
    dsimp [adj_toRight]
    rw [R.map_comp, A.assoc, adj_right_left_eq adj1 (adjUnit adj2 x),
        adj_right_left_eq adj2 (adjUnit adj1 x), R.map_id, A.id_comp]

/-- Transport a left adjoint across a natural isomorphism on the right functor. -/
private def adjunction_of_rightIso {A : Cat.{u}} {B : Cat.{v}}
    {L : Functor A B} {R1 R2 : Functor B A}
    (adj : Adjunction L R1) (e : NatIso R1 R2) : Adjunction L R2 where
  unit :=
    { app := fun a => A.comp (e.hom.app (L.obj a)) (adjUnit adj a)
      naturality := fun {x y} f => by
        show A.comp (R2.map (L.map f)) (A.comp (e.hom.app (L.obj x)) (adjUnit adj x)) =
             A.comp (A.comp (e.hom.app (L.obj y)) (adjUnit adj y)) f
        rw [← A.assoc, e.hom.naturality (L.map f), A.assoc, adjUnit_nat adj f, ← A.assoc] }
  counit :=
    { app := fun b => B.comp (adjCounit adj b) (L.map (e.inv.app b))
      naturality := fun {x y} f => by
        show B.comp f (B.comp (adjCounit adj x) (L.map (e.inv.app x))) =
             B.comp (B.comp (adjCounit adj y) (L.map (e.inv.app y))) (L.map (R2.map f))
        rw [← B.assoc, adjCounit_nat adj f, B.assoc, B.assoc, ← L.map_comp,
            e.inv.naturality f, L.map_comp] }
  left_triangle := fun x => by
    show B.comp (B.comp (adjCounit adj (L.obj x)) (L.map (e.inv.app (L.obj x))))
           (L.map (A.comp (e.hom.app (L.obj x)) (adjUnit adj x))) = B.id (L.obj x)
    rw [L.map_comp, ← B.assoc, B.assoc (adjCounit adj (L.obj x)),
        ← L.map_comp, e.inv_hom (L.obj x), L.map_id, B.comp_id, adj_left_tri adj x]
  right_triangle := fun y => by
    show A.comp (R2.map (B.comp (adjCounit adj y) (L.map (e.inv.app y))))
           (A.comp (e.hom.app (L.obj (R2.obj y))) (adjUnit adj (R2.obj y))) = A.id (R2.obj y)
    rw [← A.assoc, e.hom.naturality (B.comp (adjCounit adj y) (L.map (e.inv.app y))),
        A.assoc, R1.map_comp, A.assoc, adjUnit_nat adj (e.inv.app y),
        ← A.assoc (e.hom.app y), A.assoc (e.hom.app y),
        ← A.assoc (R1.map (adjCounit adj y)), adj_right_tri adj y, A.id_comp, e.hom_inv y]

-- ============================================================================
-- Section 2: Part 1 — Right-Adjoint Fully Faithful Section of a Cartesian Fibration
-- ============================================================================

private theorem section_exists_hom {C D : Cat.{0}} (hC : HasFiniteProducts C)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (fib : CartesianFibration p)
    (d : D.Obj) (f : D.Hom d (p.obj hC.term))
    (x : C.Obj) (u : D.Hom (p.obj x) (p.obj (fib.liftObj d hC.term f))) :
    ∃ w : C.Hom x (fib.liftObj d hC.term f),
      p.map w = u ∧ ∀ w' : C.Hom x (fib.liftObj d hC.term f), p.map w' = u → w' = w := by
  have htermC : IsTerminal C hC.term := fun c => ⟨hC.termHom c, hC.term_uniq c⟩
  have htermD : IsTerminal D (p.obj hC.term) := hp.1 hC.term htermC
  have hcomm : D.comp (p.map (fib.liftHom d hC.term f)) u = p.map (hC.termHom x) := by
    rcases htermD (p.obj x) with ⟨t0, ht0⟩
    exact (ht0 _).trans (ht0 _).symm
  rcases fib.lift_cartesian d hC.term f x (hC.termHom x) u hcomm with ⟨w, _, hpw, huniq⟩
  refine ⟨w, hpw, fun w' hpw' => huniq w' (hC.term_uniq x _) hpw'⟩

private noncomputable def buildSection {C D : Cat.{0}} (hC : HasFiniteProducts C)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (fib : CartesianFibration p) :
    Functor D C :=
  let htermD : IsTerminal D (p.obj hC.term) := hp.1 hC.term (fun c => ⟨hC.termHom c, hC.term_uniq c⟩)
  let toT : ∀ d : D.Obj, D.Hom d (p.obj hC.term) := fun d => Classical.choose (htermD d)
  let tObj : D.Obj → C.Obj := fun d => fib.liftObj d hC.term (toT d)
  let tIso : ∀ d : D.Obj, Iso D (p.obj (tObj d)) d := fun d => fib.liftIso d hC.term (toT d)
  let liftMap : ∀ {d1 d2 : D.Obj} (f : D.Hom d1 d2), C.Hom (tObj d1) (tObj d2) :=
    fun {d1 d2} f =>
      Classical.choose (section_exists_hom hC p hp fib d2 (toT d2) (tObj d1)
        (D.comp (tIso d2).inv (D.comp f (tIso d1).hom)))
  have hliftMap : ∀ {d1 d2 : D.Obj} (f : D.Hom d1 d2),
      p.map (liftMap f) = D.comp (tIso d2).inv (D.comp f (tIso d1).hom) :=
    fun {d1 d2} f =>
      (Classical.choose_spec (section_exists_hom hC p hp fib d2 (toT d2) (tObj d1)
        (D.comp (tIso d2).inv (D.comp f (tIso d1).hom)))).1
  have huniqMap : ∀ {d1 d2 : D.Obj} (f : D.Hom d1 d2) (w' : C.Hom (tObj d1) (tObj d2)),
      p.map w' = D.comp (tIso d2).inv (D.comp f (tIso d1).hom) → w' = liftMap f :=
    fun {d1 d2} f =>
      (Classical.choose_spec (section_exists_hom hC p hp fib d2 (toT d2) (tObj d1)
        (D.comp (tIso d2).inv (D.comp f (tIso d1).hom)))).2
  { obj := tObj
    map := fun f => liftMap f
    map_id := fun d => by
      symm
      apply huniqMap (D.id d) (C.id (tObj d))
      rw [p.map_id, D.id_comp, (tIso d).inv_hom]
    map_comp := fun {d1 d2 d3} g f => by
      symm
      apply huniqMap (D.comp g f) (C.comp (liftMap g) (liftMap f))
      rw [p.map_comp, hliftMap g, hliftMap f]
      rw [D.assoc (tIso d3).inv, D.assoc g, ← D.assoc (tIso d2).hom,
          (tIso d2).hom_inv, D.id_comp, ← D.assoc g] }

private theorem part1_section (C D : Cat.{0}) (hC : HasFiniteProducts C) (_hD : HasFiniteProducts D)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (fib : CartesianFibration p) :
    ∃ (t : Functor D C),
      Nonempty (Adjunction p t) ∧
      Nonempty (NatIso (Functor.comp p t) (Functor.id D)) ∧
      IsFullyFaithful t ∧
      PreservesFiniteProducts t := by
  let htermD : IsTerminal D (p.obj hC.term) := hp.1 hC.term (fun c => ⟨hC.termHom c, hC.term_uniq c⟩)
  let toT : ∀ d : D.Obj, D.Hom d (p.obj hC.term) := fun d => Classical.choose (htermD d)
  let t : Functor D C := buildSection hC p hp fib
  let tIso : ∀ d : D.Obj, Iso D (p.obj (t.obj d)) d := fun d => fib.liftIso d hC.term (toT d)
  have htMap : ∀ {d1 d2 : D.Obj} (f : D.Hom d1 d2),
      p.map (t.map f) = D.comp (tIso d2).inv (D.comp f (tIso d1).hom) :=
    fun {d1 d2} f =>
      (Classical.choose_spec (section_exists_hom hC p hp fib d2 (toT d2) (t.obj d1)
        (D.comp (tIso d2).inv (D.comp f (tIso d1).hom)))).1
  have huniq : ∀ (x : C.Obj) (d : D.Obj) (w1 w2 : C.Hom x (t.obj d)),
      p.map w1 = p.map w2 → w1 = w2 := by
    intro x d w1 w2 hpw
    rcases section_exists_hom hC p hp fib d (toT d) x (p.map w2) with ⟨w0, _, hu⟩
    exact (hu w1 hpw).trans (hu w2 rfl).symm
  let epsIso : NatIso (Functor.comp p t) (Functor.id D) :=
    { hom :=
        { app := fun d => (tIso d).hom
          naturality := fun {d1 d2} f => by
            show D.comp f (tIso d1).hom = D.comp (tIso d2).hom (p.map (t.map f))
            rw [htMap f, ← D.assoc, (tIso d2).hom_inv, D.id_comp] }
      inv :=
        { app := fun d => (tIso d).inv
          naturality := fun {d1 d2} f => by
            show D.comp (p.map (t.map f)) (tIso d1).inv = D.comp (tIso d2).inv f
            rw [htMap f, D.assoc, D.assoc, (tIso d1).hom_inv, D.comp_id] }
      hom_inv := fun d => (tIso d).hom_inv
      inv_hom := fun d => (tIso d).inv_hom }
  let etaApp : ∀ c : C.Obj, C.Hom c (t.obj (p.obj c)) := fun c =>
    Classical.choose (section_exists_hom hC p hp fib (p.obj c) (toT (p.obj c)) c (tIso (p.obj c)).inv)
  have hetaMap : ∀ c : C.Obj, p.map (etaApp c) = (tIso (p.obj c)).inv := fun c =>
    (Classical.choose_spec (section_exists_hom hC p hp fib (p.obj c) (toT (p.obj c)) c
      (tIso (p.obj c)).inv)).1
  let adj : Adjunction p t :=
    { unit :=
        { app := etaApp
          naturality := fun {x y} f => by
            show C.comp (t.map (p.map f)) (etaApp x) = C.comp (etaApp y) f
            apply huniq x (p.obj y)
            rw [p.map_comp, p.map_comp, htMap (p.map f), hetaMap x, hetaMap y]
            rw [D.assoc, D.assoc, (tIso (p.obj x)).hom_inv, D.comp_id] }
      counit := epsIso.hom
      left_triangle := fun x => by
        show D.comp (tIso (p.obj x)).hom (p.map (etaApp x)) = D.id (p.obj x)
        rw [hetaMap x, (tIso (p.obj x)).hom_inv]
      right_triangle := fun y => by
        show C.comp (t.map (tIso y).hom) (etaApp (t.obj y)) = C.id (t.obj y)
        apply huniq (t.obj y) y
        rw [p.map_comp, p.map_id, htMap (tIso y).hom, hetaMap (t.obj y)]
        rw [D.assoc, D.assoc, (tIso (p.obj (t.obj y))).hom_inv, D.comp_id, (tIso y).inv_hom] }
  have hff : IsFullyFaithful t := by
    intro d1 d2
    constructor
    · intro f g hfg
      have hpfg := congrArg p.map hfg
      rw [htMap f, htMap g] at hpfg
      exact iso_cancel_right (tIso d1) (iso_cancel_left (isoSymm (tIso d2)) hpfg)
    · intro h
      let f : D.Hom d1 d2 := D.comp (tIso d2).hom (D.comp (p.map h) (tIso d1).inv)
      refine ⟨f, ?_⟩
      apply huniq (t.obj d1) d2
      rw [htMap f]
      dsimp [f]
      rw [← D.assoc (tIso d2).inv, ← D.assoc (tIso d2).inv, (tIso d2).inv_hom, D.id_comp,
          D.assoc, (tIso d1).inv_hom, D.comp_id]
  exact ⟨t, ⟨adj⟩, ⟨epsIso⟩, hff, rightAdjoint_preservesFiniteProducts adj⟩

-- ============================================================================
-- Section 3: Part 2 — Left Kan Extension on Fun^×(C, E) via Precomposition t*
-- ============================================================================

private def adjunction_precompTimes {C D : Cat.{0}} {E : Cat.{u}}
    {p : Functor C D} {t : Functor D C}
    (adj : Adjunction p t) (hp : PreservesFiniteProducts p) (ht : PreservesFiniteProducts t) :
    Adjunction (precompTimes t ht E) (precompTimes p hp E) where
  unit :=
    { app := fun F =>
        { app := fun c => F.toFunctor.map (adjUnit adj c)
          naturality := fun {x y} f => by
            show E.comp (F.toFunctor.map (t.map (p.map f))) (F.toFunctor.map (adjUnit adj x)) =
                 E.comp (F.toFunctor.map (adjUnit adj y)) (F.toFunctor.map f)
            rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
            exact congrArg F.toFunctor.map (adjUnit_nat adj f) }
      naturality := fun {F G} α => by
        apply natTrans_ext; intro c
        show E.comp (α.app (t.obj (p.obj c))) (F.toFunctor.map (adjUnit adj c)) =
             E.comp (G.toFunctor.map (adjUnit adj c)) (α.app c)
        exact (α.naturality (adjUnit adj c)).symm }
  counit :=
    { app := fun G =>
        { app := fun d => G.toFunctor.map (adjCounit adj d)
          naturality := fun {x y} f => by
            show E.comp (G.toFunctor.map f) (G.toFunctor.map (adjCounit adj x)) =
                 E.comp (G.toFunctor.map (adjCounit adj y)) (G.toFunctor.map (p.map (t.map f)))
            rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
            exact congrArg G.toFunctor.map (adjCounit_nat adj f) }
      naturality := fun {G H} β => by
        apply natTrans_ext; intro d
        show E.comp (β.app d) (G.toFunctor.map (adjCounit adj d)) =
             E.comp (H.toFunctor.map (adjCounit adj d)) (β.app (p.obj (t.obj d)))
        exact (β.naturality (adjCounit adj d)).symm }
  left_triangle := fun F => by
    apply natTrans_ext; intro d
    show E.comp (F.toFunctor.map (t.map (adjCounit adj d))) (F.toFunctor.map (adjUnit adj (t.obj d))) =
         E.id (F.toFunctor.obj (t.obj d))
    rw [← F.toFunctor.map_comp, adj_right_tri adj d, F.toFunctor.map_id]
  right_triangle := fun G => by
    apply natTrans_ext; intro c
    show E.comp (G.toFunctor.map (adjCounit adj (p.obj c))) (G.toFunctor.map (p.map (adjUnit adj c))) =
         E.id (G.toFunctor.obj (p.obj c))
    rw [← G.toFunctor.map_comp, adj_left_tri adj c, G.toFunctor.map_id]

private def natIso_precompTimes {C D : Cat.{0}} {E : Cat.{u}}
    {p : Functor C D} {t : Functor D C}
    (hp : PreservesFiniteProducts p) (ht : PreservesFiniteProducts t)
    (e : NatIso (Functor.comp p t) (Functor.id D)) :
    NatIso (Functor.comp (precompTimes t ht E) (precompTimes p hp E)) (Functor.id (FunTimes D E)) :=
  let eHom : ∀ d : D.Obj, D.Hom (p.obj (t.obj d)) d := fun d => e.hom.app d
  let eInv : ∀ d : D.Obj, D.Hom d (p.obj (t.obj d)) := fun d => e.inv.app d
  have heHom_nat : ∀ {x y : D.Obj} (f : D.Hom x y),
      D.comp f (eHom x) = D.comp (eHom y) (p.map (t.map f)) := fun f => e.hom.naturality f
  have heInv_nat : ∀ {x y : D.Obj} (f : D.Hom x y),
      D.comp (p.map (t.map f)) (eInv x) = D.comp (eInv y) f := fun f => e.inv.naturality f
  { hom :=
      { app := fun G =>
          { app := fun d => G.toFunctor.map (eHom d)
            naturality := fun {x y} f => by
              show E.comp (G.toFunctor.map f) (G.toFunctor.map (eHom x)) =
                   E.comp (G.toFunctor.map (eHom y)) (G.toFunctor.map (p.map (t.map f)))
              rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
              exact congrArg G.toFunctor.map (heHom_nat f) }
        naturality := fun {G H} β => by
          apply natTrans_ext; intro d
          show E.comp (β.app d) (G.toFunctor.map (eHom d)) =
               E.comp (H.toFunctor.map (eHom d)) (β.app (p.obj (t.obj d)))
          exact (β.naturality (eHom d)).symm }
    inv :=
      { app := fun G =>
          { app := fun d => G.toFunctor.map (eInv d)
            naturality := fun {x y} f => by
              show E.comp (G.toFunctor.map (p.map (t.map f))) (G.toFunctor.map (eInv x)) =
                   E.comp (G.toFunctor.map (eInv y)) (G.toFunctor.map f)
              rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
              exact congrArg G.toFunctor.map (heInv_nat f) }
        naturality := fun {G H} β => by
          apply natTrans_ext; intro d
          show E.comp (β.app (p.obj (t.obj d))) (G.toFunctor.map (eInv d)) =
               E.comp (H.toFunctor.map (eInv d)) (β.app d)
          exact (β.naturality (eInv d)).symm }
    hom_inv := fun G => by
      apply natTrans_ext; intro d
      show E.comp (G.toFunctor.map (eHom d)) (G.toFunctor.map (eInv d)) = E.id (G.toFunctor.obj d)
      have hhi : D.comp (eHom d) (eInv d) = D.id d := e.hom_inv d
      rw [← G.toFunctor.map_comp, hhi, G.toFunctor.map_id]
    inv_hom := fun G => by
      apply natTrans_ext; intro d
      show E.comp (G.toFunctor.map (eInv d)) (G.toFunctor.map (eHom d)) =
           E.id (G.toFunctor.obj (p.obj (t.obj d)))
      have hih : D.comp (eInv d) (eHom d) = D.id (p.obj (t.obj d)) := e.inv_hom d
      rw [← G.toFunctor.map_comp, hih, G.toFunctor.map_id] }

private theorem part2_lan_funTimes (C D : Cat.{0}) (E : Cat.{u})
    (hC : HasFiniteProducts C) (hD : HasFiniteProducts D)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (fib : CartesianFibration p) :
    ∃ (Lan : Functor (FunTimes C E) (FunTimes D E)),
      Nonempty (Adjunction Lan (precompTimes p hp E)) ∧
      Nonempty (NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E))) := by
  rcases part1_section C D hC hD p hp fib with ⟨t, ⟨adj⟩, ⟨epsIso⟩, _, ht⟩
  exact ⟨precompTimes t ht E,
    ⟨adjunction_precompTimes adj hp ht⟩,
    ⟨natIso_precompTimes hp ht epsIso⟩⟩

-- ============================================================================
-- Section 4: Part 3 — General Adjoint-Triple Cocartesian Fibration Theorem
-- ============================================================================

/-- If `U ⊣ R` and `U ∘ R ≅ id_B`, then `adjUR.counit : U ∘ R → id_B` is itself a natural
    isomorphism. -/
private def counit_natIso_of_natIso {A B : Cat.{u}} {U : Functor A B} {R : Functor B A}
    (adjUR : Adjunction U R) (isoUR : NatIso (Functor.comp U R) (Functor.id B)) :
    NatIso (Functor.comp U R) (Functor.id B) :=
  let ih : ∀ b : B.Obj, B.Hom (U.obj (R.obj b)) b := fun b => isoUR.hom.app b
  let ii : ∀ b : B.Obj, B.Hom b (U.obj (R.obj b)) := fun b => isoUR.inv.app b
  have hih_nat : ∀ {x y : B.Obj} (f : B.Hom x y),
      B.comp f (ih x) = B.comp (ih y) (U.map (R.map f)) := fun f => isoUR.hom.naturality f
  have hii_nat : ∀ {x y : B.Obj} (f : B.Hom x y),
      B.comp (U.map (R.map f)) (ii x) = B.comp (ii y) f := fun f => isoUR.inv.naturality f
  have hhi : ∀ b : B.Obj, B.comp (ih b) (ii b) = B.id b := fun b => isoUR.hom_inv b
  have hih : ∀ b : B.Obj, B.comp (ii b) (ih b) = B.id (U.obj (R.obj b)) := fun b => isoUR.inv_hom b
  let αApp : ∀ b : B.Obj, B.Hom b b := fun b => B.comp (adjCounit adjUR b) (ii b)
  have hα_nat : ∀ {x y : B.Obj} (f : B.Hom x y), B.comp f (αApp x) = B.comp (αApp y) f := by
    intro x y f
    dsimp [αApp]
    rw [← B.assoc, adjCounit_nat adjUR f, B.assoc, hii_nat f, ← B.assoc]
  let βApp : ∀ b : B.Obj, B.Hom b b := fun b =>
    B.comp (ih b) (B.comp (ih (U.obj (R.obj b))) (B.comp (U.map (adjUnit adjUR (R.obj b))) (ii b)))
  have hαβ : ∀ b : B.Obj, B.comp (αApp b) (βApp b) = B.id b := fun b => by
    dsimp [αApp, βApp]
    rw [B.assoc (adjCounit adjUR b), ← B.assoc (ii b), hih b, B.id_comp]
    rw [← B.assoc (adjCounit adjUR b), hih_nat (adjCounit adjUR b),
        B.assoc (ih b), ← B.assoc (U.map (R.map (adjCounit adjUR b))),
        ← U.map_comp, adj_right_tri adjUR b, U.map_id, B.id_comp, hhi b]
  have hβα : ∀ b : B.Obj, B.comp (βApp b) (αApp b) = B.id b := fun b => by
    rw [hα_nat (βApp b), hαβ b]
  have hstep : ∀ b : B.Obj, B.comp (βApp b) (adjCounit adjUR b) = ih b := fun b => by
    calc B.comp (βApp b) (adjCounit adjUR b)
        = B.comp (B.comp (βApp b) (adjCounit adjUR b)) (B.id (U.obj (R.obj b))) := (B.comp_id _).symm
      _ = B.comp (B.comp (βApp b) (adjCounit adjUR b)) (B.comp (ii b) (ih b)) := by rw [← hih b]
      _ = B.comp (B.comp (βApp b) (αApp b)) (ih b) := by
            dsimp [αApp]; rw [B.assoc (βApp b), ← B.assoc (adjCounit adjUR b), ← B.assoc (βApp b)]
      _ = B.comp (B.id b) (ih b) := by rw [hβα b]
      _ = ih b := B.id_comp _
  have hlinv : ∀ b : B.Obj,
      B.comp (B.comp (ii b) (βApp b)) (adjCounit adjUR b) = B.id (U.obj (R.obj b)) := fun b => by
    rw [B.assoc, hstep b, hih b]
  have hrinv : ∀ b : B.Obj,
      B.comp (adjCounit adjUR b) (B.comp (ii b) (βApp b)) = B.id b := fun b => by
    rw [← B.assoc]
    exact hαβ b
  { hom := adjUR.counit
    inv :=
      { app := fun b => B.comp (ii b) (βApp b)
        naturality := fun {x y} f => by
          show B.comp (U.map (R.map f)) (B.comp (ii x) (βApp x)) =
               B.comp (B.comp (ii y) (βApp y)) f
          have hleft : ∀ (u v : B.Hom x (U.obj (R.obj y))),
              B.comp (adjCounit adjUR y) u = B.comp (adjCounit adjUR y) v → u = v := by
            intro u v huv
            calc u = B.comp (B.id _) u := (B.id_comp u).symm
              _ = B.comp (B.comp (B.comp (ii y) (βApp y)) (adjCounit adjUR y)) u := by rw [hlinv y]
              _ = B.comp (B.comp (ii y) (βApp y)) (B.comp (adjCounit adjUR y) u) := B.assoc _ _ _
              _ = B.comp (B.comp (ii y) (βApp y)) (B.comp (adjCounit adjUR y) v) := by rw [huv]
              _ = B.comp (B.comp (B.comp (ii y) (βApp y)) (adjCounit adjUR y)) v := (B.assoc _ _ _).symm
              _ = B.comp (B.id _) v := by rw [hlinv y]
              _ = v := B.id_comp v
          apply hleft
          rw [← B.assoc, ← adjCounit_nat adjUR f, B.assoc, hrinv x, B.comp_id,
              ← B.assoc, hrinv y, B.id_comp] }
    hom_inv := hrinv
    inv_hom := hlinv }

/-- From `L ⊣ U ⊣ R` and `U ∘ R ≅ id_B`, the unit `adjLU.unit : id_B → U ∘ L` is a
    natural isomorphism. -/
private def unit_natIso_of_triple {A B : Cat.{u}} {U : Functor A B} {L R : Functor B A}
    (adjLU : Adjunction L U) (adjUR : Adjunction U R)
    (isoUR : NatIso (Functor.comp U R) (Functor.id B)) :
    NatIso (Functor.id B) (Functor.comp U L) :=
  let eps := counit_natIso_of_natIso adjUR isoUR
  let eh : ∀ b : B.Obj, B.Hom (U.obj (R.obj b)) b := fun b => eps.hom.app b
  let ei : ∀ b : B.Obj, B.Hom b (U.obj (R.obj b)) := fun b => eps.inv.app b
  have hei_nat : ∀ {x y : B.Obj} (f : B.Hom x y),
      B.comp (U.map (R.map f)) (ei x) = B.comp (ei y) f := fun f => eps.inv.naturality f
  have heh_eq : ∀ b : B.Obj, eh b = adjCounit adjUR b := fun _ => rfl
  have heps_hi : ∀ b : B.Obj, B.comp (eh b) (ei b) = B.id b := fun b => eps.hom_inv b
  let phi : ∀ b : B.Obj, A.Hom (L.obj b) (R.obj b) := fun b => adj_toLeft adjLU (ei b)
  let invApp : ∀ b : B.Obj, B.Hom (U.obj (L.obj b)) b := fun b => B.comp (eh b) (U.map (phi b))
  have hphi_unit : ∀ b : B.Obj, B.comp (U.map (phi b)) (adjUnit adjLU b) = ei b := fun b =>
    adj_toRight_toLeft adjLU (ei b)
  have hinv_unit : ∀ b : B.Obj, B.comp (invApp b) (adjUnit adjLU b) = B.id b := fun b => by
    dsimp [invApp]
    rw [B.assoc, hphi_unit b, heps_hi b]
  have hunit_inv : ∀ b : B.Obj, B.comp (adjUnit adjLU b) (invApp b) = B.id (U.obj (L.obj b)) := fun b => by
    apply adj_toRight_inj adjUR
    dsimp [adj_toRight, invApp]
    rw [R.map_comp, R.map_comp, A.assoc (R.map (adjUnit adjLU b)), A.assoc (R.map (eh b)),
        adjUnit_nat adjUR (phi b), ← A.assoc (R.map (eh b)), heh_eq b, adj_right_tri adjUR b,
        A.id_comp, R.map_id, A.id_comp]
    apply adj_toRight_inj adjLU
    dsimp [adj_toRight]
    rw [U.map_comp, B.assoc, hphi_unit b, hei_nat (adjUnit adjLU b)]
    have heps_unit : U.map (adjUnit adjUR (L.obj b)) = ei (U.obj (L.obj b)) := by
      let eIso : Iso B (U.obj (R.obj (U.obj (L.obj b)))) (U.obj (L.obj b)) :=
        ⟨eh _, ei _, eps.hom_inv _, eps.inv_hom _⟩
      apply iso_cancel_left eIso
      dsimp [eIso]
      rw [heps_hi, heh_eq]
      exact adj_left_tri adjUR (L.obj b)
    rw [heps_unit]
  { hom := adjLU.unit
    inv :=
      { app := invApp
        naturality := fun {x y} f => by
          show B.comp f (invApp x) = B.comp (invApp y) (U.map (L.map f))
          calc B.comp f (invApp x)
              = B.comp (B.id y) (B.comp f (invApp x)) := (B.id_comp _).symm
            _ = B.comp (B.comp (invApp y) (adjUnit adjLU y)) (B.comp f (invApp x)) := by
                  rw [hinv_unit y]
            _ = B.comp (invApp y) (B.comp (B.comp (adjUnit adjLU y) f) (invApp x)) := by
                  rw [B.assoc, ← B.assoc (adjUnit adjLU y)]
            _ = B.comp (invApp y) (B.comp (B.comp (U.map (L.map f)) (adjUnit adjLU x)) (invApp x)) := by
                  rw [adjUnit_nat adjLU f]
            _ = B.comp (invApp y) (B.comp (U.map (L.map f)) (B.comp (adjUnit adjLU x) (invApp x))) := by
                  rw [B.assoc (U.map (L.map f))]
            _ = B.comp (invApp y) (U.map (L.map f)) := by
                  rw [hunit_inv x, B.comp_id] }
    hom_inv := hunit_inv
    inv_hom := hinv_unit }

/-- Adjoint-triple cocartesian fibration theorem. -/
private theorem part3_adjoint_triple (A B : Cat.{u}) (hpo : HasPushouts A)
    (U : Functor A B) (L R : Functor B A)
    (adjLU : Adjunction L U) (adjUR : Adjunction U R)
    (isoUR : NatIso (Functor.comp U R) (Functor.id B)) :
    Nonempty (NatIso (Functor.id B) (Functor.comp U L)) ∧
    PreservesPushouts U ∧
    IsCocartesianFibration U := by
  let uIso : NatIso (Functor.id B) (Functor.comp U L) := unit_natIso_of_triple adjLU adjUR isoUR
  let uh : ∀ b : B.Obj, B.Hom b (U.obj (L.obj b)) := fun b => uIso.hom.app b
  let ui : ∀ b : B.Obj, B.Hom (U.obj (L.obj b)) b := fun b => uIso.inv.app b
  have huh_eq : ∀ b : B.Obj, uh b = adjUnit adjLU b := fun _ => rfl
  have huh_nat : ∀ {x y : B.Obj} (f : B.Hom x y),
      B.comp (U.map (L.map f)) (uh x) = B.comp (uh y) f := fun f => uIso.hom.naturality f
  have hui_nat : ∀ {x y : B.Obj} (f : B.Hom x y),
      B.comp f (ui x) = B.comp (ui y) (U.map (L.map f)) := fun f => uIso.inv.naturality f
  have hu_hi : ∀ b : B.Obj, B.comp (uh b) (ui b) = B.id (U.obj (L.obj b)) := fun b => uIso.hom_inv b
  have hu_ih : ∀ b : B.Obj, B.comp (ui b) (uh b) = B.id b := fun b => uIso.inv_hom b
  have hpoU : PreservesPushouts U := leftAdjoint_preservesPushouts adjUR
  refine ⟨⟨uIso⟩, hpoU, ?_⟩
  intro a1 b2 f
  let eps1 : A.Hom (L.obj (U.obj a1)) a1 := adjCounit adjLU a1
  let Lf : A.Hom (L.obj (U.obj a1)) (L.obj b2) := L.map f
  let a2 : A.Obj := hpo.poObj eps1 Lf
  let g : A.Hom a1 a2 := hpo.inl eps1 Lf
  let j : A.Hom (L.obj b2) a2 := hpo.inr eps1 Lf
  have hpo_a2 : IsPushout A eps1 Lf a2 g j :=
    ⟨hpo.comm eps1 Lf, fun w u v huv =>
      ⟨hpo.desc eps1 Lf u v huv, hpo.desc_inl eps1 Lf u v huv,
       hpo.desc_inr eps1 Lf u v huv, hpo.desc_uniq eps1 Lf u v huv⟩⟩
  have hpo_Ua2 : IsPushout B (U.map eps1) (U.map Lf) (U.obj a2) (U.map g) (U.map j) :=
    hpoU eps1 Lf g j hpo_a2
  have hUeps1 : U.map eps1 = ui (U.obj a1) := by
    have htri : B.comp (U.map eps1) (uh (U.obj a1)) = B.id (U.obj a1) := adj_right_tri adjLU a1
    have h1 := congrArg (fun k => B.comp k (ui (U.obj a1))) htri
    rw [B.assoc, hu_hi (U.obj a1), B.comp_id, B.id_comp] at h1
    exact h1
  have hsq : B.comp f (U.map eps1) = B.comp (ui b2) (U.map Lf) := by
    rw [hUeps1]
    exact hui_nat f
  rcases hpo_Ua2.2 b2 f (ui b2) hsq with ⟨ehom, hehom_g, hehom_j, _⟩
  let einv : B.Hom b2 (U.obj a2) := B.comp (U.map j) (uh b2)
  have heinv_f : B.comp einv f = U.map g := by
    dsimp [einv]
    rw [B.assoc, ← huh_nat f, ← B.assoc, ← hpo_Ua2.1, B.assoc, hUeps1,
        hu_ih (U.obj a1), B.comp_id]
  have he_hom_inv : B.comp ehom einv = B.id b2 := by
    dsimp [einv]
    rw [← B.assoc, hehom_j, hu_ih b2]
  have he_inv_hom : B.comp einv ehom = B.id (U.obj a2) := by
    rcases hpo_Ua2.2 (U.obj a2) (U.map g) (U.map j) hpo_Ua2.1 with ⟨h0, _, _, h0_uniq⟩
    have h1 : B.comp (B.comp einv ehom) (U.map g) = U.map g := by
      rw [B.assoc, hehom_g, heinv_f]
    have h2 : B.comp (B.comp einv ehom) (U.map j) = U.map j := by
      rw [B.assoc, hehom_j]
      dsimp [einv]
      rw [B.assoc, hu_hi b2, B.comp_id]
    exact (h0_uniq _ h1 h2).trans (h0_uniq _ (B.id_comp _) (B.id_comp _)).symm
  let e : Iso B (U.obj a2) b2 := ⟨ehom, einv, he_hom_inv, he_inv_hom⟩
  refine ⟨a2, e, g, hehom_g, ?_⟩
  intro x k u hu
  let v : A.Hom (L.obj b2) x := adj_toLeft adjLU (B.comp u einv)
  have hkv : A.comp k eps1 = A.comp v Lf := by
    apply adj_toRight_inj adjLU
    dsimp [adj_toRight, v]
    rw [U.map_comp, B.assoc, adj_right_tri adjLU a1, B.comp_id]
    rw [U.map_comp, B.assoc, adjUnit_nat adjLU f, ← B.assoc,
        adj_right_left_eq adjLU (B.comp u einv), B.assoc, heinv_f, hu]
  let w : A.Hom a2 x := hpo.desc eps1 Lf k v hkv
  have hwg : A.comp w g = k := hpo.desc_inl eps1 Lf k v hkv
  have hwj : A.comp w j = v := hpo.desc_inr eps1 Lf k v hkv
  have hUw : U.map w = u := by
    have hUw_g : B.comp (U.map w) (U.map g) = U.map k := by rw [← U.map_comp, hwg]
    have hUw_j : B.comp (U.map w) (U.map j) = B.comp u (U.map j) := by
      rw [← U.map_comp, hwj]
      let uIsoB : Iso B b2 (U.obj (L.obj b2)) := ⟨uh b2, ui b2, hu_hi b2, hu_ih b2⟩
      apply iso_cancel_right uIsoB
      dsimp [uIsoB, v]
      rw [huh_eq b2, adj_right_left_eq adjLU (B.comp u einv)]
      dsimp [einv]
      rw [B.assoc, huh_eq b2]
    rcases hpo_Ua2.2 (U.obj x) (U.map k) (B.comp u (U.map j))
        (by rw [← hu, B.assoc, hpo_Ua2.1, ← B.assoc]) with ⟨h0, _, _, h0_uniq⟩
    exact (h0_uniq (U.map w) hUw_g hUw_j).trans (h0_uniq u hu rfl).symm
  refine ⟨w, hwg, hUw, ?_⟩
  intro w' hw'g hUw'
  apply hpo.desc_uniq eps1 Lf k v hkv w' hw'g
  apply adj_toRight_inj adjLU
  dsimp [adj_toRight, v]
  rw [adj_right_left_eq adjLU (B.comp u einv)]
  dsimp [einv]
  rw [U.map_comp, hUw', B.assoc, huh_eq b2]

-- ============================================================================
-- Section 5: Part 4 — Main MO 441868 Theorem (Lan_p^× is a Cocartesian Fibration)
-- ============================================================================

/-- Pointwise pushouts in `Fun(C, E)` from pushouts in `E`. -/
private def funCat_hasPushouts (C : Cat.{0}) (E : Cat.{u}) (hpo : HasPushouts E) :
    HasPushouts (FunCat C E) where
  poObj := fun {F G H} α β =>
    { obj := fun c => hpo.poObj (α.app c) (β.app c)
      map := fun {x y} f =>
        hpo.desc (α.app x) (β.app x)
          (E.comp (hpo.inl (α.app y) (β.app y)) (G.map f))
          (E.comp (hpo.inr (α.app y) (β.app y)) (H.map f))
          (by
            have hα : E.comp (G.map f) (α.app x) = E.comp (α.app y) (F.map f) := α.naturality f
            have hβ : E.comp (H.map f) (β.app x) = E.comp (β.app y) (F.map f) := β.naturality f
            rw [E.assoc, hα, ← E.assoc, hpo.comm (α.app y) (β.app y), E.assoc, ← hβ, ← E.assoc])
      map_id := fun x => by
        symm
        apply hpo.desc_uniq (α.app x) (β.app x)
        · rw [E.id_comp, G.map_id, E.comp_id]
        · rw [E.id_comp, H.map_id, E.comp_id]
      map_comp := fun {x y z} g f => by
        symm
        apply hpo.desc_uniq (α.app x) (β.app x)
        · rw [E.assoc, hpo.desc_inl, ← E.assoc, hpo.desc_inl, E.assoc, G.map_comp]
        · rw [E.assoc, hpo.desc_inr, ← E.assoc, hpo.desc_inr, E.assoc, H.map_comp] }
  inl := fun {F G H} α β =>
    { app := fun c => hpo.inl (α.app c) (β.app c)
      naturality := fun {x y} f => hpo.desc_inl (α.app x) (β.app x) _ _ _ }
  inr := fun {F G H} α β =>
    { app := fun c => hpo.inr (α.app c) (β.app c)
      naturality := fun {x y} f => hpo.desc_inr (α.app x) (β.app x) _ _ _ }
  comm := fun α β => by
    apply natTrans_ext; intro c
    exact hpo.comm (α.app c) (β.app c)
  desc := fun {F G H W} α β u v huv =>
    { app := fun c => hpo.desc (α.app c) (β.app c) (u.app c) (v.app c)
        (congrArg (fun τ => τ.app c) huv)
      naturality := fun {x y} f => by
        have hα : E.comp (G.map f) (α.app x) = E.comp (α.app y) (F.map f) := α.naturality f
        have hβ : E.comp (H.map f) (β.app x) = E.comp (β.app y) (F.map f) := β.naturality f
        have hu : E.comp (W.map f) (u.app x) = E.comp (u.app y) (G.map f) := u.naturality f
        have hv : E.comp (W.map f) (v.app x) = E.comp (v.app y) (H.map f) := v.naturality f
        have huvx : E.comp (u.app x) (α.app x) = E.comp (v.app x) (β.app x) :=
          congrArg (fun τ => τ.app x) huv
        have huvy : E.comp (u.app y) (α.app y) = E.comp (v.app y) (β.app y) :=
          congrArg (fun τ => τ.app y) huv
        have hcomm_y : E.comp (E.comp (u.app y) (G.map f)) (α.app x) =
            E.comp (E.comp (v.app y) (H.map f)) (β.app x) := by
          rw [E.assoc, hα, ← E.assoc, huvy, E.assoc, ← hβ, ← E.assoc]
        have hl : E.comp (E.comp (W.map f) (hpo.desc (α.app x) (β.app x) (u.app x) (v.app x) huvx))
            (hpo.inl (α.app x) (β.app x)) = E.comp (u.app y) (G.map f) := by
          rw [E.assoc, hpo.desc_inl, hu]
        have hr : E.comp (E.comp (W.map f) (hpo.desc (α.app x) (β.app x) (u.app x) (v.app x) huvx))
            (hpo.inr (α.app x) (β.app x)) = E.comp (v.app y) (H.map f) := by
          rw [E.assoc, hpo.desc_inr, hv]
        have hpo_sq : E.comp (E.comp (hpo.inl (α.app y) (β.app y)) (G.map f)) (α.app x) =
            E.comp (E.comp (hpo.inr (α.app y) (β.app y)) (H.map f)) (β.app x) := by
          rw [E.assoc, hα, ← E.assoc, hpo.comm (α.app y) (β.app y), E.assoc, ← hβ, ← E.assoc]
        have hl2 : E.comp (E.comp (hpo.desc (α.app y) (β.app y) (u.app y) (v.app y) huvy)
            (hpo.desc (α.app x) (β.app x)
              (E.comp (hpo.inl (α.app y) (β.app y)) (G.map f))
              (E.comp (hpo.inr (α.app y) (β.app y)) (H.map f)) hpo_sq))
            (hpo.inl (α.app x) (β.app x)) = E.comp (u.app y) (G.map f) := by
          rw [E.assoc, hpo.desc_inl, ← E.assoc, hpo.desc_inl]
        have hr2 : E.comp (E.comp (hpo.desc (α.app y) (β.app y) (u.app y) (v.app y) huvy)
            (hpo.desc (α.app x) (β.app x)
              (E.comp (hpo.inl (α.app y) (β.app y)) (G.map f))
              (E.comp (hpo.inr (α.app y) (β.app y)) (H.map f)) hpo_sq))
            (hpo.inr (α.app x) (β.app x)) = E.comp (v.app y) (H.map f) := by
          rw [E.assoc, hpo.desc_inr, ← E.assoc, hpo.desc_inr]
        exact (hpo.desc_uniq (α.app x) (β.app x) _ _ hcomm_y _ hl hr).trans
          (hpo.desc_uniq (α.app x) (β.app x) _ _ hcomm_y _ hl2 hr2).symm }
  desc_inl := fun α β u v _ => by
    apply natTrans_ext; intro c
    exact hpo.desc_inl (α.app c) (β.app c) (u.app c) (v.app c) _
  desc_inr := fun α β u v _ => by
    apply natTrans_ext; intro c
    exact hpo.desc_inr (α.app c) (β.app c) (u.app c) (v.app c) _
  desc_uniq := fun α β u v _ k hk1 hk2 => by
    apply natTrans_ext; intro c
    exact hpo.desc_uniq (α.app c) (β.app c) (u.app c) (v.app c) _ (k.app c)
      (congrArg (fun τ => τ.app c) hk1) (congrArg (fun τ => τ.app c) hk2)

/-- Any reflective subcategory of a category with pushouts has pushouts. -/
private def reflective_hasPushouts {A B : Cat.{u}} (hpo : HasPushouts B)
    (L : Functor B A) (I : Functor A B) (adj : Adjunction L I)
    (iso : NatIso (Functor.comp L I) (Functor.id A)) : HasPushouts A :=
  let eps := counit_natIso_of_natIso adj iso
  let eh : ∀ a : A.Obj, A.Hom (L.obj (I.obj a)) a := fun a => eps.hom.app a
  let ei : ∀ a : A.Obj, A.Hom a (L.obj (I.obj a)) := fun a => eps.inv.app a
  have heh_eq : ∀ a : A.Obj, eh a = adjCounit adj a := fun _ => rfl
  have hei_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      A.comp (L.map (I.map f)) (ei x) = A.comp (ei y) f := fun f => eps.inv.naturality f
  have heh_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      A.comp f (eh x) = A.comp (eh y) (L.map (I.map f)) := fun f => eps.hom.naturality f
  have heps_hi : ∀ a : A.Obj, A.comp (eh a) (ei a) = A.id a := fun a => eps.hom_inv a
  have heps_ih : ∀ a : A.Obj, A.comp (ei a) (eh a) = A.id (L.obj (I.obj a)) := fun a => eps.inv_hom a
  { poObj := fun {a b c} f g => L.obj (hpo.poObj (I.map f) (I.map g))
    inl := fun {a b c} f g => A.comp (L.map (hpo.inl (I.map f) (I.map g))) (ei b)
    inr := fun {a b c} f g => A.comp (L.map (hpo.inr (I.map f) (I.map g))) (ei c)
    comm := fun {a b c} f g => by
      rw [A.assoc, ← hei_nat f, ← A.assoc, ← L.map_comp, hpo.comm (I.map f) (I.map g),
          L.map_comp, A.assoc, hei_nat g, ← A.assoc]
    desc := fun {a b c w} f g u v huv =>
      adj_toLeft adj (hpo.desc (I.map f) (I.map g) (I.map u) (I.map v)
        (by rw [← I.map_comp, huv, I.map_comp]))
    desc_inl := fun {a b c w} f g u v huv => by
      dsimp [adj_toLeft]
      rw [← A.assoc, A.assoc (adjCounit adj w), ← L.map_comp, hpo.desc_inl,
          ← heh_eq w, ← heh_nat u, A.assoc, heps_hi b, A.comp_id]
    desc_inr := fun {a b c w} f g u v huv => by
      dsimp [adj_toLeft]
      rw [← A.assoc, A.assoc (adjCounit adj w), ← L.map_comp, hpo.desc_inr,
          ← heh_eq w, ← heh_nat v, A.assoc, heps_hi c, A.comp_id]
    desc_uniq := fun {a b c w} f g u v huv k hk1 hk2 => by
      apply adj_toRight_inj adj
      rw [adj_toRight_toLeft]
      apply hpo.desc_uniq (I.map f) (I.map g) (I.map u) (I.map v)
      · dsimp [adj_toRight]
        rw [B.assoc, ← adjUnit_nat adj (hpo.inl (I.map f) (I.map g)), ← B.assoc, ← I.map_comp]
        have h1 : A.comp k (L.map (hpo.inl (I.map f) (I.map g))) = A.comp u (eh b) := by
          have h := congrArg (fun m => A.comp m (eh b)) hk1
          rw [A.assoc, A.assoc, heps_ih b, A.comp_id] at h
          exact h
        rw [h1, I.map_comp, B.assoc, heh_eq b, adj_right_tri adj b, B.comp_id]
      · dsimp [adj_toRight]
        rw [B.assoc, ← adjUnit_nat adj (hpo.inr (I.map f) (I.map g)), ← B.assoc, ← I.map_comp]
        have h2 : A.comp k (L.map (hpo.inr (I.map f) (I.map g))) = A.comp v (eh c) := by
          have h := congrArg (fun m => A.comp m (eh c)) hk2
          rw [A.assoc, A.assoc, heps_ih c, A.comp_id] at h
          exact h
        rw [h2, I.map_comp, B.assoc, heh_eq c, adj_right_tri adj c, B.comp_id] }

/-- Construct a left adjoint to `precompTimes t ht E` from `LanT ⊣ precomp t E` and
    `reflC ⊣ inclTimes C E`. -/
private def leftAdjoint_precompTimes {C D : Cat.{0}} {E : Cat.{u}}
    (t : Functor D C) (ht : PreservesFiniteProducts t)
    (reflC : Functor (FunCat C E) (FunTimes C E))
    (adjRefl : Adjunction reflC (inclTimes C E))
    (LanT : Functor (FunCat D E) (FunCat C E))
    (adjLanT : Adjunction LanT (precomp t E)) :
    Adjunction (Functor.comp reflC (Functor.comp LanT (inclTimes D E))) (precompTimes t ht E) where
  unit :=
    { app := fun G =>
        NatTrans.comp
          ((precomp t E).map (adjUnit adjRefl (LanT.obj ((inclTimes D E).obj G))))
          (adjUnit adjLanT ((inclTimes D E).obj G))
      naturality := fun {G H} α => by
        let G0 := (inclTimes D E).obj G
        let H0 := (inclTimes D E).obj H
        let α0 : (FunCat D E).Hom G0 H0 := (inclTimes D E).map α
        have h1 := adjUnit_nat adjRefl (LanT.map α0)
        have h2 := adjUnit_nat adjLanT α0
        apply natTrans_ext; intro d
        have h1d : E.comp ((reflC.map (LanT.map α0)).app (t.obj d))
            ((adjUnit adjRefl (LanT.obj G0)).app (t.obj d)) =
            E.comp ((adjUnit adjRefl (LanT.obj H0)).app (t.obj d))
              ((LanT.map α0).app (t.obj d)) :=
          congrArg (fun τ => τ.app (t.obj d)) h1
        have h2d : E.comp ((LanT.map α0).app (t.obj d)) ((adjUnit adjLanT G0).app d) =
            E.comp ((adjUnit adjLanT H0).app d) (α0.app d) :=
          congrArg (fun τ => τ.app d) h2
        exact ((E.assoc _ _ _).symm.trans
          (congrArg (fun k => E.comp k ((adjUnit adjLanT G0).app d)) h1d)).trans
          ((E.assoc _ _ _).trans
          ((congrArg (E.comp ((adjUnit adjRefl (LanT.obj H0)).app (t.obj d))) h2d).trans
          (E.assoc _ _ _).symm)) }
  counit :=
    { app := fun F =>
        NatTrans.comp
          (adjCounit adjRefl F)
          (reflC.map (adjCounit adjLanT ((inclTimes C E).obj F)))
      naturality := fun {F1 F2} β => by
        let β0 : (FunCat C E).Hom ((inclTimes C E).obj F1) ((inclTimes C E).obj F2) :=
          (inclTimes C E).map β
        have h1 : (FunTimes C E).comp β (adjCounit adjRefl F1) =
            (FunTimes C E).comp (adjCounit adjRefl F2) (reflC.map β0) :=
          adjCounit_nat adjRefl β
        have h2 : (FunCat C E).comp β0 (adjCounit adjLanT ((inclTimes C E).obj F1)) =
            (FunCat C E).comp (adjCounit adjLanT ((inclTimes C E).obj F2))
              (LanT.map ((precomp t E).map β0)) :=
          adjCounit_nat adjLanT β0
        show (FunTimes C E).comp β ((FunTimes C E).comp (adjCounit adjRefl F1)
               (reflC.map (adjCounit adjLanT ((inclTimes C E).obj F1)))) =
             (FunTimes C E).comp ((FunTimes C E).comp (adjCounit adjRefl F2)
               (reflC.map (adjCounit adjLanT ((inclTimes C E).obj F2))))
               (reflC.map (LanT.map ((precomp t E).map β0)))
        rw [← (FunTimes C E).assoc, h1, (FunTimes C E).assoc, (FunTimes C E).assoc,
            ← reflC.map_comp, h2, reflC.map_comp] }
  left_triangle := fun G => by
    let G0 := (inclTimes D E).obj G
    let u1 : (FunCat D E).Hom G0 ((precomp t E).obj (LanT.obj G0)) :=
      adjUnit adjLanT G0
    let u2 : (FunCat D E).Hom ((precomp t E).obj (LanT.obj G0))
        ((precomp t E).obj ((inclTimes C E).obj (reflC.obj (LanT.obj G0)))) :=
      (precomp t E).map (adjUnit adjRefl (LanT.obj G0))
    show (FunTimes C E).comp
           ((FunTimes C E).comp (adjCounit adjRefl (reflC.obj (LanT.obj G0)))
             (reflC.map (adjCounit adjLanT ((inclTimes C E).obj (reflC.obj (LanT.obj G0))))))
           (reflC.map (LanT.map ((FunCat D E).comp u2 u1))) =
         (FunTimes C E).id (reflC.obj (LanT.obj G0))
    have hcn : (FunCat C E).comp (adjUnit adjRefl (LanT.obj G0))
          (adjCounit adjLanT (LanT.obj G0)) =
        (FunCat C E).comp (adjCounit adjLanT ((inclTimes C E).obj (reflC.obj (LanT.obj G0))))
          (LanT.map u2) :=
      adjCounit_nat adjLanT (adjUnit adjRefl (LanT.obj G0))
    have hlt1 : (FunTimes C E).comp (adjCounit adjRefl (reflC.obj (LanT.obj G0)))
          (reflC.map (adjUnit adjRefl (LanT.obj G0))) =
        (FunTimes C E).id (reflC.obj (LanT.obj G0)) :=
      adj_left_tri adjRefl (LanT.obj G0)
    have hlt2 : (FunCat C E).comp (adjCounit adjLanT (LanT.obj G0)) (LanT.map u1) =
        (FunCat C E).id (LanT.obj G0) :=
      adj_left_tri adjLanT G0
    rw [LanT.map_comp, reflC.map_comp, ← (FunTimes C E).assoc,
        (FunTimes C E).assoc (adjCounit adjRefl _), ← reflC.map_comp,
        ← hcn, reflC.map_comp, ← (FunTimes C E).assoc (adjCounit adjRefl _),
        hlt1, (FunTimes C E).id_comp, ← reflC.map_comp, hlt2, reflC.map_id]
  right_triangle := fun F => by
    let F0 := (inclTimes C E).obj F
    apply natTrans_ext; intro d
    have hnd : E.comp ((reflC.map (adjCounit adjLanT F0)).app (t.obj d))
        ((adjUnit adjRefl (LanT.obj ((precomp t E).obj F0))).app (t.obj d)) =
        E.comp ((adjUnit adjRefl F0).app (t.obj d))
          ((adjCounit adjLanT F0).app (t.obj d)) :=
      congrArg (fun τ => τ.app (t.obj d))
        (adjUnit_nat adjRefl (adjCounit adjLanT F0))
    have hrt1 : E.comp ((adjCounit adjRefl F).app (t.obj d))
        ((adjUnit adjRefl F0).app (t.obj d)) = E.id (F0.obj (t.obj d)) :=
      congrArg (fun τ => τ.app (t.obj d)) (adj_right_tri adjRefl F)
    have hrt2 : E.comp ((adjCounit adjLanT F0).app (t.obj d))
        ((adjUnit adjLanT ((precomp t E).obj F0)).app d) =
        E.id (F0.obj (t.obj d)) :=
      congrArg (fun τ => τ.app d) (adj_right_tri adjLanT F0)
    let c1 := (adjCounit adjRefl F).app (t.obj d)
    let c2 := (reflC.map (adjCounit adjLanT F0)).app (t.obj d)
    let u1 := (adjUnit adjRefl (LanT.obj ((precomp t E).obj F0))).app (t.obj d)
    let u2 := (adjUnit adjLanT ((precomp t E).obj F0)).app d
    exact (E.assoc c1 c2 (E.comp u1 u2)).trans
      ((congrArg (E.comp c1) ((E.assoc c2 u1 u2).symm.trans
        (congrArg (fun k => E.comp k u2) hnd))).trans
      ((E.assoc c1 _ u2).symm.trans
      ((congrArg (fun k => E.comp k u2)
        ((E.assoc c1 _ _).symm.trans
        ((congrArg (fun k => E.comp k _) hrt1).trans (E.id_comp _)))).trans hrt2)))

private theorem part4_main_mo441868 (C D : Cat.{0}) (E : Cat.{u})
    (hC : HasFiniteProducts C) (hD : HasFiniteProducts D) (hpoE : HasPushouts E)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (fib : CartesianFibration p)
    (reflC : Functor (FunCat C E) (FunTimes C E))
    (adjRefl : Adjunction reflC (inclTimes C E))
    (isoRefl : NatIso (Functor.comp reflC (inclTimes C E)) (Functor.id (FunTimes C E)))
    (Lan : Functor (FunTimes C E) (FunTimes D E))
    (adjLan : Adjunction Lan (precompTimes p hp E))
    (isoLan : NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E)))
    (hLanT : ∀ (t : Functor D C), Adjunction p t →
      ∃ (LanT : Functor (FunCat D E) (FunCat C E)), Nonempty (Adjunction LanT (precomp t E))) :
    IsCocartesianFibration Lan := by
  rcases part1_section C D hC hD p hp fib with ⟨t, ⟨adjPT⟩, _, _, ht⟩
  rcases hLanT t adjPT with ⟨LanT, ⟨adjLanT⟩⟩
  let hpoFun : HasPushouts (FunCat C E) := funCat_hasPushouts C E hpoE
  let hpoTimes : HasPushouts (FunTimes C E) :=
    reflective_hasPushouts hpoFun reflC (inclTimes C E) adjRefl isoRefl
  let adjPreT : Adjunction (precompTimes t ht E) (precompTimes p hp E) :=
    adjunction_precompTimes adjPT hp ht
  let isoPreT_Lan : NatIso (precompTimes t ht E) Lan :=
    leftAdjoint_unique adjPreT adjLan
  let L0 := Functor.comp reflC (Functor.comp LanT (inclTimes D E))
  let adjL0_preT : Adjunction L0 (precompTimes t ht E) :=
    leftAdjoint_precompTimes t ht reflC adjRefl LanT adjLanT
  let adjL0_Lan : Adjunction L0 Lan :=
    adjunction_of_rightIso adjL0_preT isoPreT_Lan
  exact (part3_adjoint_triple (FunTimes C E) (FunTimes D E) hpoTimes
    Lan L0 (precompTimes p hp E) adjL0_Lan adjLan isoLan).2.2

-- ============================================================================
-- Section 6: Part 5 — Sharp Counterexample without Cartesian Fibration
-- ============================================================================

/-- The terminal category `1`. -/
private def OneCat : Cat.{0} where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The walking arrow category `2 = {false → true}`. -/
private def TwoCat : Cat.{0} where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => ⟨by cases a <;> simp⟩
  comp := fun {a b c} h g =>
    ⟨by
      cases a
      · exact Or.inl rfl
      · cases b
        · rcases g.down with hg | hg <;> cases hg
        · rcases h.down with hh | hh
          · cases hh
          · exact Or.inr hh⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def oneCat_hasFiniteProducts : HasFiniteProducts OneCat where
  term := ()
  termHom := fun _ => ()
  term_uniq := fun _ _ => rfl
  prod := fun _ _ => ()
  fst := fun _ _ => ()
  snd := fun _ _ => ()
  pair := fun _ _ => ()
  fst_pair := fun _ _ => rfl
  snd_pair := fun _ _ => rfl
  pair_uniq := fun _ _ _ _ _ => rfl

private def twoCat_hasFiniteProducts : HasFiniteProducts TwoCat where
  term := true
  termHom := fun _ => ⟨Or.inr rfl⟩
  term_uniq := fun _ _ => rfl
  prod := fun a b => a && b
  fst := fun a b => ⟨by cases a <;> cases b <;> simp⟩
  snd := fun a b => ⟨by cases a <;> cases b <;> simp⟩
  pair := fun {w x y} f g =>
    ⟨by
      cases w
      · exact Or.inl rfl
      · cases x
        · rcases f.down with hf | hf <;> cases hf
        · cases y
          · rcases g.down with hg | hg <;> cases hg
          · exact Or.inr rfl⟩
  fst_pair := fun _ _ => rfl
  snd_pair := fun _ _ => rfl
  pair_uniq := fun _ _ _ _ _ => rfl

/-- The inclusion `p0 : 1 → {false → true}` sending `() ↦ true`. -/
private def p0Functor : Functor OneCat TwoCat where
  obj := fun _ => true
  map := fun _ => ⟨Or.inr rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem p0_preservesFiniteProducts : PreservesFiniteProducts p0Functor := by
  constructor
  · intro _ _ x
    exact ⟨⟨Or.inr rfl⟩, fun _ => rfl⟩
  · intro _ _ _ _ _ _ w _ _
    exact ⟨⟨Or.inr rfl⟩, rfl, rfl, fun _ _ _ => rfl⟩

private theorem p0_not_cartesian : ¬ Nonempty (CartesianFibration p0Functor) := by
  rintro ⟨fib⟩
  let e : Iso TwoCat (p0Functor.obj (fib.liftObj false () ⟨Or.inl rfl⟩)) false :=
    fib.liftIso false () ⟨Or.inl rfl⟩
  rcases e.hom.down with h | h <;> cases h

/-- Left Kan extension `Lan0 : Fun^×(1, Set) → Fun^×(2, Set)` sending `F ↦ (Empty → F())`. -/
private def lan0Obj (F : ProdPresFunctor OneCat SetCat) : ProdPresFunctor TwoCat SetCat where
  toFunctor :=
    { obj := fun b => match b with | false => Empty | true => F.toFunctor.obj ()
      map := fun {a b} h =>
        match a, b with
        | false, false => ULift.up (fun e => e)
        | false, true => ULift.up (fun e => Empty.elim e)
        | true, true => ULift.up (fun x => x)
        | true, false =>
          have hfalse : False := by rcases h.down with h1 | h1 <;> cases h1
          False.elim hfalse
      map_id := fun a => by cases a <;> rfl
      map_comp := fun {a b c} g f => by
        cases a <;> cases b <;> cases c
        · rfl
        · rfl
        · rcases g.down with h | h <;> cases h
        · rfl
        · rcases f.down with h | h <;> cases h
        · rcases f.down with h | h <;> cases h
        · rcases g.down with h | h <;> cases h
        · rfl }
  preserves := by
    have htermF : IsTerminal SetCat (F.toFunctor.obj ()) :=
      F.preserves.1 () (fun _ => ⟨(), fun _ => rfl⟩)
    constructor
    · intro t ht
      have htrue : t = true := by
        cases t
        · rcases ht true with ⟨f, _⟩
          rcases f.down with h | h <;> cases h
        · rfl
      subst htrue
      exact htermF
    · intro x y p π₁ π₂ hp
      have hp_eq : p = (x && y) := by
        rcases hp (x && y) (twoCat_hasFiniteProducts.fst x y) (twoCat_hasFiniteProducts.snd x y)
          with ⟨u, _, _, _⟩
        cases x <;> cases y <;> cases p
        · rfl
        · rcases π₁.down with h | h <;> cases h
        · rfl
        · rcases π₁.down with h | h <;> cases h
        · rfl
        · rcases π₂.down with h | h <;> cases h
        · rcases u.down with h | h <;> cases h
        · rfl
      subst hp_eq
      cases x <;> cases y
      · intro w f g
        refine ⟨f, rfl, ?_, fun v hv1 _ => hv1⟩
        apply congrArg ULift.up
        funext a
        exact Empty.elim (f.down a)
      · intro w f g
        refine ⟨f, rfl, ?_, fun v hv1 _ => hv1⟩
        apply congrArg ULift.up
        funext a
        exact Empty.elim (f.down a)
      · intro w f g
        refine ⟨g, ?_, rfl, fun v _ hv2 => hv2⟩
        apply congrArg ULift.up
        funext a
        exact Empty.elim (g.down a)
      · intro w f g
        rcases htermF w with ⟨t0, ht0⟩
        refine ⟨t0, (ht0 f).symm, (ht0 g).symm, fun v _ _ => ht0 v⟩

private def lan0Functor : Functor (FunTimes OneCat SetCat) (FunTimes TwoCat SetCat) where
  obj := lan0Obj
  map := fun {F G} α =>
    { app := fun b =>
        match b with
        | false => ULift.up (fun e => e)
        | true => α.app ()
      naturality := fun {a b} f => by
        cases a <;> cases b
        · rfl
        · apply congrArg ULift.up; funext e; exact Empty.elim e
        · rcases f.down with h | h <;> cases h
        · rfl }
  map_id := fun F => by
    apply natTrans_ext; intro b
    cases b <;> rfl
  map_comp := fun β α => by
    apply natTrans_ext; intro b
    cases b <;> rfl

private def lan0_adj : Adjunction lan0Functor (precompTimes p0Functor p0_preservesFiniteProducts SetCat) where
  unit :=
    { app := fun F =>
        { app := fun _ => ULift.up (fun x => x)
          naturality := fun _ => by
            show SetCat.id (F.toFunctor.obj ()) = F.toFunctor.map (OneCat.id ())
            exact (F.toFunctor.map_id ()).symm }
      naturality := fun _ => by apply natTrans_ext; intro _; rfl }
  counit :=
    { app := fun G =>
        { app := fun b =>
            match b with
            | false => ULift.up (fun e => Empty.elim e)
            | true => ULift.up (fun x => x)
          naturality := fun {a b} f => by
            cases a <;> cases b
            · apply congrArg ULift.up; funext e; exact Empty.elim e
            · apply congrArg ULift.up; funext e; exact Empty.elim e
            · rcases f.down with h | h <;> cases h
            · show G.toFunctor.map (TwoCat.id true) = SetCat.id (G.toFunctor.obj true)
              exact G.toFunctor.map_id true }
      naturality := fun β => by
        apply natTrans_ext; intro b
        cases b
        · apply congrArg ULift.up; funext e; exact Empty.elim e
        · rfl }
  left_triangle := fun F => by
    apply natTrans_ext; intro b
    cases b
    · apply congrArg ULift.up; funext e; exact Empty.elim e
    · rfl
  right_triangle := fun G => by
    apply natTrans_ext; intro _
    rfl

private theorem lan0_not_cocartesian : ¬ IsCocartesianFibration lan0Functor := by
  intro hcocart
  let F1 : ProdPresFunctor OneCat SetCat :=
    { toFunctor :=
        { obj := fun _ => Unit
          map := fun _ => ULift.up (fun x => x)
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      preserves :=
        ⟨fun _ _ w => ⟨ULift.up (fun _ => ()), fun g => by apply congrArg ULift.up; funext _; rfl⟩,
         fun _ _ _ _ _ _ w _ _ =>
           ⟨ULift.up (fun _ => ()),
            by apply congrArg ULift.up; funext _; rfl,
            by apply congrArg ULift.up; funext _; rfl,
            fun _ _ _ => by apply congrArg ULift.up; funext _; rfl⟩⟩ }
  let G2 : ProdPresFunctor TwoCat SetCat :=
    { toFunctor :=
        { obj := fun _ => Unit
          map := fun _ => ULift.up (fun x => x)
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      preserves :=
        ⟨fun _ _ w => ⟨ULift.up (fun _ => ()), fun g => by apply congrArg ULift.up; funext _; rfl⟩,
         fun _ _ _ _ _ _ w _ _ =>
           ⟨ULift.up (fun _ => ()),
            by apply congrArg ULift.up; funext _; rfl,
            by apply congrArg ULift.up; funext _; rfl,
            fun _ _ _ => by apply congrArg ULift.up; funext _; rfl⟩⟩ }
  let f : (FunTimes TwoCat SetCat).Hom (lan0Functor.obj F1) G2 :=
    { app := fun b =>
        match b with
        | false => ULift.up (fun e => Empty.elim e)
        | true => ULift.up (fun x => x)
      naturality := fun {a b} h => by
        cases a <;> cases b
        · apply congrArg ULift.up; funext e; exact Empty.elim e
        · apply congrArg ULift.up; funext e; exact Empty.elim e
        · rcases h.down with h1 | h1 <;> cases h1
        · rfl }
  rcases hcocart F1 G2 f with ⟨F2, e, _, _, _⟩
  exact Empty.elim ((e.inv.app false).down ())

-- ============================================================================
-- Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_441868.main :=
  ⟨part1_section,
   part2_lan_funTimes,
   part3_adjoint_triple,
   part4_main_mo441868,
   ⟨OneCat, TwoCat, oneCat_hasFiniteProducts, twoCat_hasFiniteProducts,
    p0Functor, p0_preservesFiniteProducts, lan0Functor,
    p0_not_cartesian, ⟨lan0_adj⟩, lan0_not_cocartesian⟩⟩
