import OMAStatements.S_mo_332759
import Mathlib

-- Problem: mo-332759
-- Upstream: https://mathoverflow.net/questions/332759
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_332759.Sol

theorem shom_ext {m n : Nat} {f g : SimplexHom m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f with
  | mk f1 f2 =>
  cases g with
  | mk g1 g2 =>
  have e : f1 = g1 := funext h
  subst e
  rfl

def vtx (n : Nat) (j : Fin (n + 1)) : SimplexHom 0 n where
  toFun _ := j
  mono _ _ _ := Nat.le_refl _

def edge (n : Nat) (j : Fin (n + 1)) : SimplexHom 1 n where
  toFun i := ⟨i.val * j.val, Nat.lt_of_le_of_lt
    (by
      have h := Nat.mul_le_mul (Nat.le_of_lt_succ i.isLt) (Nat.le_refl j.val)
      rw [Nat.one_mul] at h
      exact h) j.isLt⟩
  mono _ _ h := Nat.mul_le_mul h (Nat.le_refl _)

theorem edge_d0 (n : Nat) (j : Fin (n + 1)) : SimplexHom.comp (edge n j) delta0 = vtx n j :=
  shom_ext (fun _ => Fin.ext (Nat.one_mul j.val))

theorem edge_d1 (n : Nat) (j : Fin (n + 1)) :
    SimplexHom.comp (edge n j) delta1 = vtx n ⟨0, Nat.zero_lt_succ n⟩ :=
  shom_ext (fun _ => Fin.ext (Nat.zero_mul j.val))

theorem a_eq_vtx {n : Nat} (a : SimplexHom 0 n) : a = vtx n (a.toFun ⟨0, Nat.zero_lt_succ 0⟩) :=
  shom_ext (fun i => congrArg a.toFun (Fin.ext (by show i.val = 0; have := i.isLt; omega)))

theorem vtx00 : vtx 0 ⟨0, Nat.zero_lt_succ 0⟩ = SimplexHom.id 0 :=
  shom_ext (fun i => Fin.ext (by show 0 = i.val; have := i.isLt; omega))

/-! Part 1 -/

theorem fork_key {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (f : TruncatedFork X Y) (n : Nat)
    (a : SimplexHom 0 n) :
    C.comp f.leg0 (X.map a) = C.comp f.leg0 (X.map (vtx n ⟨0, Nat.zero_lt_succ n⟩)) := by
  rw [a_eq_vtx a, ← edge_d0 n (a.toFun ⟨0, Nat.zero_lt_succ 0⟩),
    ← edge_d1 n (a.toFun ⟨0, Nat.zero_lt_succ 0⟩), X.map_comp, X.map_comp,
    ← C.comp_assoc, ← C.comp_assoc, f.coeq]

def toForkF {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (c : SimplicialCocone X Y) :
    TruncatedFork X Y where
  leg0 := c.leg 0
  coeq := by rw [c.compat delta0, c.compat delta1]

def ofForkF {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (f : TruncatedFork X Y) :
    SimplicialCocone X Y where
  leg n := C.comp f.leg0 (X.map (vtx n ⟨0, Nat.zero_lt_succ n⟩))
  compat := by
    intro m n α
    show C.comp (C.comp f.leg0 (X.map (vtx m ⟨0, Nat.zero_lt_succ m⟩))) (X.map α) =
      C.comp f.leg0 (X.map (vtx n ⟨0, Nat.zero_lt_succ n⟩))
    rw [C.comp_assoc, ← X.map_comp]
    exact fork_key f n _

theorem cocone_ext {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (c d : SimplicialCocone X Y)
    (h : ∀ n, c.leg n = d.leg n) : c = d := by
  cases c with
  | mk l1 p1 =>
  cases d with
  | mk l2 p2 =>
  have e : l1 = l2 := funext h
  subst e
  rfl

theorem fork_ext {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (c d : TruncatedFork X Y)
    (h : c.leg0 = d.leg0) : c = d := by
  cases c with
  | mk l1 p1 =>
  cases d with
  | mk l2 p2 =>
  have e : l1 = l2 := h
  subst e
  rfl

theorem part1 (C : Cat) (X : SimplicialObj C) (Y : C.Obj) :
    ∃ (toFork : SimplicialCocone X Y → TruncatedFork X Y)
      (ofFork : TruncatedFork X Y → SimplicialCocone X Y),
      (∀ c, (toFork c).leg0 = c.leg 0) ∧
      (∀ c, ofFork (toFork c) = c) ∧
      (∀ f, toFork (ofFork f) = f) :=
  ⟨toForkF, ofForkF, fun _ => rfl,
    fun c => cocone_ext _ _ (fun n => c.compat (vtx n ⟨0, Nat.zero_lt_succ n⟩)),
    fun f => fork_ext _ _ (by
      show C.comp f.leg0 (X.map (vtx 0 ⟨0, Nat.zero_lt_succ 0⟩)) = f.leg0
      rw [vtx00, X.map_id, C.comp_id])⟩

/-! Part 2 -/

def toDiagF (F : SimplicialSSet) : SSetHom (coendRealization F) (diagSSet F) where
  toFun := fun {k} q => Quot.lift (r := CoendRel F k)
      (fun r : CoendRaw F k => (F.face r.coord).toFun r.val)
      (fun a b h => by
        cases h with
        | step α x β => exact (F.face_comp α β k x).symm) q
  natural := by
    intro m n γ q
    revert q
    refine Quot.ind (fun r => ?_)
    exact (F.face_comp r.coord γ m _).trans
      (congrArg (F.face γ).toFun ((F.face r.coord).natural γ r.val))

def ofDiagF (F : SimplicialSSet) : SSetHom (diagSSet F) (coendRealization F) where
  toFun := fun {k} y => Quot.mk (CoendRel F k) (⟨k, y, SimplexHom.id k⟩ : CoendRaw F k)
  natural := fun {m n} γ y =>
    Quot.sound (CoendRel.step (F := F) (k := m) γ ((F.level n).map γ y) (SimplexHom.id m))

theorem part2 (F : SimplicialSSet) :
    ∃ (toDiag : SSetHom (coendRealization F) (diagSSet F))
      (ofDiag : SSetHom (diagSSet F) (coendRealization F)),
      (∀ k x, toDiag.toFun (n := k) (ofDiag.toFun x) = x) ∧
      (∀ k y, ofDiag.toFun (n := k) (toDiag.toFun y) = y) :=
  ⟨toDiagF F, ofDiagF F, fun k x => F.face_id k k x, fun k y => by
    revert y
    exact Quot.ind (fun r =>
      Quot.sound (CoendRel.step (F := F) (k := k) r.coord r.val (SimplexHom.id k)))⟩

/-! Part 3 -/

def m0 {k : Nat} (σ : NerveSimplex k) :
    SimplexHom (σ.obj ⟨k, Nat.lt_succ_self k⟩) (σ.obj ⟨0, Nat.zero_lt_succ k⟩) :=
  σ.mor (i := ⟨0, Nat.zero_lt_succ k⟩) (j := ⟨k, Nat.lt_succ_self k⟩) (Nat.zero_le k)

theorem aug_nat_aux (F : SimplicialSSet) {p m k : Nat} (γ : SimplexHom m k) (σ : NerveSimplex k)
    {i0 i1 i2 i3 : Fin (k + 1)} (h0 : i0.val ≤ i1.val) (h1 : i1.val ≤ i2.val)
    (h2 : i2.val ≤ i3.val) (a : SimplexHom p (σ.obj i3)) (v : (F.level (σ.obj i0)).simplex k) :
    (F.face (SimplexHom.comp (σ.mor h1) (SimplexHom.comp (σ.mor h2) a))).toFun
        ((F.level (σ.obj i1)).map γ ((F.face (σ.mor h0)).toFun v)) =
      (F.level p).map γ
        ((F.face (SimplexHom.comp (σ.mor (Nat.le_trans h0 (Nat.le_trans h1 h2))) a)).toFun v) := by
  rw [(F.face _).natural γ, ← F.face_comp, σ.mor_comp h0 (Nat.le_trans h1 h2), σ.mor_comp h1 h2]
  all_goals rfl

def augF (F : SimplicialSSet) : SimplicialSSetHom (bkReplacement F) F where
  comp p := {
    toFun := fun {k} (s : BKRepSimplex F p k) =>
      (F.face (SimplexHom.comp (m0 s.nerve) s.anchor)).toFun s.val
    natural := fun {m k} γ (s : BKRepSimplex F p k) =>
      aug_nat_aux F γ s.nerve (i0 := ⟨0, Nat.zero_lt_succ k⟩) (i1 := γ.toFun ⟨0, Nat.zero_lt_succ m⟩)
        (i2 := γ.toFun ⟨m, Nat.lt_succ_self m⟩) (i3 := ⟨k, Nat.lt_succ_self k⟩)
        (Nat.zero_le _) (γ.mono _ _ (Nat.zero_le m))
        (Nat.le_of_lt_succ (γ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt) s.anchor s.val }
  comm := fun {_ q} α k (s : BKRepSimplex F q k) =>
    F.face_comp (SimplexHom.comp (m0 s.nerve) s.anchor) α k s.val

theorem anchor_irrel (F : SimplicialSSet) {k : Nat} (σ : NerveSimplex k)
    (a : SimplexHom 0 (σ.obj ⟨k, Nat.lt_succ_self k⟩))
    (v : (F.level (σ.obj ⟨0, Nat.zero_lt_succ k⟩)).simplex k) :
    Quot.mk (CoeqRel (bkReplacement F) k) (⟨σ, a, v⟩ : BKRepSimplex F 0 k) =
      Quot.mk (CoeqRel (bkReplacement F) k)
        (⟨σ, vtx _ ⟨0, Nat.zero_lt_succ _⟩, v⟩ : BKRepSimplex F 0 k) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = SimplexHom.comp (edge _ j) delta0 :=
    ⟨_, (a_eq_vtx a).trans (edge_d0 _ _).symm⟩
  exact (Quot.sound (CoeqRel.step (G := bkReplacement F) (k := k)
      (⟨σ, edge _ j, v⟩ : BKRepSimplex F 1 k))).trans
    (congrArg (fun t => Quot.mk (CoeqRel (bkReplacement F) k) (⟨σ, t, v⟩ : BKRepSimplex F 0 k))
      (edge_d1 _ j))

def toBKF (F : SimplicialSSet) : SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F) where
  toFun := fun {k} q => Quot.lift (r := CoeqRel (bkReplacement F) k)
      (fun s : BKRepSimplex F 0 k => (⟨s.nerve, s.val⟩ : BKSimplex F k))
      (fun a b h => by cases h; rfl) q
  natural := by
    intro m n γ q
    revert q
    exact Quot.ind (fun s => rfl)

def ofBKF (F : SimplicialSSet) : SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)) where
  toFun := fun {k} (b : BKSimplex F k) => Quot.mk (CoeqRel (bkReplacement F) k)
      (⟨b.nerve, vtx _ ⟨0, Nat.zero_lt_succ _⟩, b.val⟩ : BKRepSimplex F 0 k)
  natural := fun {_ n} γ (b : BKSimplex F n) => (anchor_irrel F (b.nerve.reindex γ) _ _).symm

theorem ofBK_toBK (F : SimplicialSSet) {k : Nat}
    (y : (truncatedCoeq (bkReplacement F)).simplex k) :
    (ofBKF F).toFun ((toBKF F).toFun y) = y := by
  revert y
  refine Quot.ind (fun s => ?_)
  exact (anchor_irrel F s.nerve s.anchor s.val).symm

def coeqMap {G H : SimplicialSSet} (φ : SimplicialSSetHom G H) :
    SSetHom (truncatedCoeq G) (truncatedCoeq H) where
  toFun := fun {k} q => Quot.lift (r := CoeqRel G k)
      (fun x : (G.level 0).simplex k => Quot.mk (CoeqRel H k) ((φ.comp 0).toFun x))
      (fun a b h => by
        cases h with
        | step x =>
          show Quot.mk (CoeqRel H k) ((φ.comp 0).toFun ((G.face delta0).toFun x)) =
            Quot.mk (CoeqRel H k) ((φ.comp 0).toFun ((G.face delta1).toFun x))
          rw [φ.comm delta0 k x, φ.comm delta1 k x]
          exact Quot.sound (CoeqRel.step (G := H) (k := k) ((φ.comp 1).toFun x))) q
  natural := by
    intro m n γ q
    revert q
    exact Quot.ind (fun x => congrArg (Quot.mk (CoeqRel H m)) ((φ.comp 0).natural γ x))

def shComp {X Y Z : OMA.S_mo_332759.SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  toFun x := g.toFun (f.toFun x)
  natural α x := (congrArg g.toFun (f.natural α x)).trans (g.natural α _)

theorem part3 (F : SimplicialSSet) :
    ∃ (aug : SimplicialSSetHom (bkReplacement F) F)
      (toBK : SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F))
      (ofBK : SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)))
      (cmp : SSetHom (bkHocolim F) (truncatedCoeq F)),
      (∀ k x, toBK.toFun (n := k) (ofBK.toFun x) = x) ∧
      (∀ k y, ofBK.toFun (n := k) (toBK.toFun y) = y) ∧
      (∀ k (s : BKRepSimplex F 0 k),
        cmp.toFun (toBK.toFun (Quot.mk (CoeqRel (bkReplacement F) k) s)) =
          Quot.mk (CoeqRel F k) ((aug.comp 0).toFun s)) :=
  ⟨augF F, toBKF F, ofBKF F, shComp (coeqMap (augF F)) (ofBKF F),
    fun _ _ => rfl, fun _ y => ofBK_toBK F y,
    fun k s => congrArg (coeqMap (augF F)).toFun
      (ofBK_toBK F (Quot.mk (CoeqRel (bkReplacement F) k) s))⟩

/-! Part 4 -/

def lvl (n : Nat) : OMA.S_mo_332759.SSet where
  simplex _ := Fin (n + 1) → Bool
  map _ x := x
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def exF : SimplicialSSet where
  level n := lvl n
  face α := { toFun := fun x i => x (α.toFun i), natural := fun _ _ => rfl }
  face_id _ _ _ := rfl
  face_comp _ _ _ _ := rfl

theorem coeq_key (a : Fin 1 → Bool) :
    Quot.mk (CoeqRel exF 1) a = Quot.mk (CoeqRel exF 1) (fun _ => true) := by
  have hx := Quot.sound (CoeqRel.step (G := exF) (k := 1)
    (fun i : Fin 2 => if i.val = 0 then a ⟨0, Nat.zero_lt_one⟩ else true))
  have ha : a = fun _ => a ⟨0, Nat.zero_lt_one⟩ :=
    funext (fun i => congrArg a (Fin.ext (by show i.val = 0; have := i.isLt; omega)))
  exact (congrArg (Quot.mk (CoeqRel exF 1)) ha).trans hx.symm

theorem coeq_triv : ∀ x y : (truncatedCoeq exF).simplex 1, x = y := by
  intro x y
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  exact (coeq_key a).trans (coeq_key b).symm

def constNerve (k n : Nat) : NerveSimplex k where
  obj _ := n
  mor _ := SimplexHom.id n
  mor_id _ := rfl
  mor_comp _ _ := rfl

theorem part4 : ∃ (F : SimplicialSSet),
    (∀ x y : (truncatedCoeq F).simplex 1, x = y) ∧
    (∃ u v : (coendRealization F).simplex 1, u ≠ v) ∧
    (∃ u v : (truncatedCoeq (bkReplacement F)).simplex 1, u ≠ v) := by
  refine ⟨exF, coeq_triv,
    ⟨(ofDiagF exF).toFun (n := 1) (fun _ => true : Fin 2 → Bool),
      (ofDiagF exF).toFun (n := 1) (fun _ => false : Fin 2 → Bool), ?_⟩,
    ⟨(ofBKF exF).toFun (n := 1) ⟨constNerve 1 0, (fun _ => true : Fin 1 → Bool)⟩,
      (ofBKF exF).toFun (n := 1) ⟨constNerve 1 1, (fun _ => true : Fin 2 → Bool)⟩, ?_⟩⟩
  · intro h
    have h2 := congrArg (toDiagF exF).toFun h
    have h3 : (fun _ : Fin 2 => true) = (fun _ : Fin 2 => false) := h2
    have h4 := congrFun h3 ⟨0, Nat.zero_lt_two⟩
    exact Bool.noConfusion h4
  · intro h
    have h2 := congrArg
      (fun q => ((toBKF exF).toFun (n := 1) q).nerve.obj ⟨0, Nat.zero_lt_succ 1⟩) h
    have h3 : (0 : Nat) = 1 := h2
    exact absurd h3 (by decide)

end OMA.S_mo_332759.Sol

theorem OMA.solution : type_of% @OMA.S_mo_332759.main :=
  ⟨fun C X Y => OMA.S_mo_332759.Sol.part1 C X Y, OMA.S_mo_332759.Sol.part2,
    OMA.S_mo_332759.Sol.part3, OMA.S_mo_332759.Sol.part4⟩
