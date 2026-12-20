import OMAStatements.S_mo_247609
import Mathlib

-- Problem: mo-247609
-- Upstream: https://mathoverflow.net/questions/247609
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_247609
open S_mo_247609
abbrev Fn := S_mo_247609.Functor
variable {R : RelCat} {C D E : SmallCat}

noncomputable def back (f : RelFunctor R (isoRel C)) {x y : R.cat.Obj}
    {w : R.cat.Hom x y} (h : R.W w) :=
  Classical.choose (show IsIso (C := C) (f.toFunctor.map w) from f.map_W h)

lemma laws (f : RelFunctor R (isoRel C)) {x y : R.cat.Obj}
    {w : R.cat.Hom x y} (h : R.W w) :
    C.comp (f.toFunctor.map w) (back f h) = C.id _ ∧
    C.comp (back f h) (f.toFunctor.map w) = C.id _ :=
  Classical.choose_spec (show IsIso (C := C) (f.toFunctor.map w) from f.map_W h)

noncomputable def run (f : RelFunctor R (isoRel C)) {x y : R.cat.Obj} :
    ZigZag R x y → C.Hom (f.toFunctor.obj x) (f.toFunctor.obj y)
  | .nil _ => C.id _
  | .fwd a p => C.comp (f.toFunctor.map a) (run f p)
  | .bwd _ h p => C.comp (back f h) (run f p)

noncomputable def lift (f : RelFunctor R (isoRel C)) : Fn (hoCat R) C where
  obj := f.toFunctor.obj
  map := Quot.lift (run f) (by
    intro p q h
    induction h with
    | id_fwd p => erw [run, f.toFunctor.map_id]; exact C.id_comp _
    | comp_fwd a b p => erw [run, f.toFunctor.map_comp, run, run]; exact C.comp_assoc _ _ _
    | fwd_bwd w hw p => erw [run, run, ← C.comp_assoc, (laws f hw).1, C.id_comp]
    | bwd_fwd w hw p => erw [run, run, ← C.comp_assoc, (laws f hw).2, C.id_comp]
    | fwd_congr a _ ih => erw [run, run, ih]
    | bwd_congr w hw _ ih => erw [run, run, ih])
  map_id _ := rfl
  map_comp := by
    intro x y z a b
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        change run f (p.append q) = C.comp (run f p) (run f q)
        induction p with
        | nil _ => exact (C.id_comp _).symm
        | fwd a p ih => erw [ZigZag.append, run, run, ih, C.comp_assoc]
        | bwd w hw p ih => erw [ZigZag.append, run, run, ih, C.comp_assoc]

lemma feq {F G : Fn C D} (h : F.obj = G.obj)
    (k : ∀ {x y} (a : C.Hom x y), HEq (F.map a) (G.map a)) : F = G := by
  cases F with
  | mk u m _ _ =>
    cases G with
    | mk v n _ _ =>
      change u = v at h
      subst v
      have e : @m = @n := by funext x y a; exact eq_of_heq (k a)
      subst n
      rfl

lemma factor (f : RelFunctor R (isoRel C)) :
    (locFunctor R).comp (lift f) = f.toFunctor := by
  refine feq rfl ?_
  intro x y a
  exact heq_of_eq (C.comp_id (f.toFunctor.map a))

lemma req {A B : RelCat} {f g : RelFunctor A B} (h : f.toFunctor = g.toFunctor) :
    f = g := by
  cases f; cases g; simp_all

lemma unique (G : Fn (hoCat R) C) :
    G = lift ((unitRel R).comp (isoRelMap G)) := by
  let f := (unitRel R).comp (isoRelMap G)
  refine feq rfl ?_
  intro x y a
  apply heq_of_eq
  induction a using Quot.ind with
  | _ p =>
    change G.map (Quot.mk _ p) = run f p
    induction p with
    | nil x => exact G.map_id x
    | fwd a p ih =>
      erw [run, ← ih]
      exact G.map_comp ((locFunctor R).map a) (Quot.mk _ p)
    | bwd w hw p ih =>
      let b := Quot.mk (LocStep R) (ZigZag.bwd w hw (.nil _))
      have e : C.comp (G.map b) (f.toFunctor.map w) = C.id _ := by
        change C.comp (G.map b) (G.map ((locFunctor R).map w)) = _
        erw [← G.map_comp, show (hoCat R).comp b ((locFunctor R).map w) =
          (hoCat R).id _ from Quot.sound (LocStep.bwd_fwd w hw (.nil _)), G.map_id]
      have k : G.map b = back f hw := by
        erw [← C.comp_id (G.map b), ← (laws f hw).1, ← C.comp_assoc, e, C.id_comp]
      erw [run, ← ih, ← k]
      exact G.map_comp b (Quot.mk _ p)

lemma cancel {G H : Fn (hoCat R) C}
    (h : (locFunctor R).comp G = (locFunctor R).comp H) : G = H := by
  have e : (unitRel R).comp (isoRelMap G) = (unitRel R).comp (isoRelMap H) := req h
  exact (unique G).trans ((congrArg lift e).trans (unique H).symm)

noncomputable def down (C : SmallCat) : Fn (hoCat (isoRel C)) C :=
  lift (isoRelMap (S_mo_247609.Functor.id C))

lemma ld (C : SmallCat) :
    (locFunctor (isoRel C)).comp (down C) = S_mo_247609.Functor.id C :=
  factor (isoRelMap (S_mo_247609.Functor.id C))

lemma dl (C : SmallCat) :
    (down C).comp (locFunctor (isoRel C)) = S_mo_247609.Functor.id _ := by
  apply cancel (R := isoRel C)
  exact congrArg (fun t : Fn C C => t.comp (locFunctor (isoRel C))) (ld C)

lemma post (F : Fn C D) (L : Fn D E) (M : Fn E D)
    (a : L.comp M = S_mo_247609.Functor.id D)
    (b : M.comp L = S_mo_247609.Functor.id E) (h : IsEquiv F) :
    IsEquiv (F.comp L) := by
  obtain ⟨G, ⟨u⟩, ⟨v⟩⟩ := h
  refine ⟨M.comp G, ?_, ?_⟩
  · change Nonempty (NatIso _ ((F.comp (L.comp M)).comp G))
    rw [a]
    exact ⟨u⟩
  · have t : NatIso ((M.comp (G.comp F)).comp L) (M.comp L) :=
      { hom := fun x => L.map (v.hom (M.obj x))
        inv := fun x => L.map (v.inv (M.obj x))
        hom_inv_id := by
          intro x
          erw [← L.map_comp, v.hom_inv_id, L.map_id]; rfl
        inv_hom_id := by
          intro x
          erw [← L.map_comp, v.inv_hom_id, L.map_id]; rfl
        naturality := by
          intro x y g
          exact (L.map_comp _ _).symm.trans
            ((congrArg L.map (v.naturality (M.map g))).trans (L.map_comp _ _)) }
    rw [b] at t
    exact ⟨t⟩

lemma criterion (f : RelFunctor R (isoRel C)) :
    IsWeakEquiv f ↔ IsEquiv (lift f) := by
  have e : hoMap f = (lift f).comp (locFunctor (isoRel C)) := by
    apply cancel
    exact congrArg (fun t : Fn R.cat C => t.comp (locFunctor (isoRel C))) (factor f).symm
  unfold IsWeakEquiv
  rw [e]
  constructor
  · intro h
    have k := post _ _ _ (dl C) (ld C) h
    change IsEquiv ((lift f).comp ((locFunctor (isoRel C)).comp (down C))) at k
    rw [ld] at k
    exact k
  · exact post _ _ _ (ld C) (dl C)

lemma unitWeak (R : RelCat) : IsWeakEquiv (unitRel R) := by
  apply (criterion _).mpr
  rw [← show S_mo_247609.Functor.id (hoCat R) = lift (unitRel R) from
    unique (R := R) (S_mo_247609.Functor.id (hoCat R))]
  let I := S_mo_247609.Functor.id (hoCat R)
  have t : NatIso I I :=
    ⟨(hoCat R).id, (hoCat R).id, fun _ => (hoCat R).id_comp _,
      fun _ => (hoCat R).id_comp _, fun g =>
        ((hoCat R).comp_id g).trans ((hoCat R).id_comp g).symm⟩
  exact ⟨I, ⟨t⟩, ⟨t⟩⟩

structure Change (C : SmallCat) (x : C.Obj) where
  obj : C.Obj
  toX : C.Hom obj x
  fromX : C.Hom x obj
  left : C.comp toX fromX = C.id obj
  right : C.comp fromX toX = C.id x

def adjust (G : Fn D C) (s : ∀ y, Change C (G.obj y)) : Fn D C where
  obj y := (s y).obj
  map {x y} a := C.comp (C.comp (s x).toX (G.map a)) (s y).fromX
  map_id x := by rw [G.map_id, C.comp_id, (s x).left]
  map_comp := by
    intro x y z a b
    rw [G.map_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc,
      C.comp_assoc, ← C.comp_assoc (s y).fromX, ← C.comp_assoc (s y).fromX,
      (s y).right, C.id_comp]

lemma strict (F : Fn C D) (hin : Function.Injective F.obj) (h : IsEquiv F) :
    ∃ G : Fn D C, F.comp G = S_mo_247609.Functor.id C := by
  classical
  obtain ⟨G, ⟨u⟩, _⟩ := h
  let t (x : C.Obj) : Change C (G.obj (F.obj x)) :=
    ⟨x, u.hom x, u.inv x, u.hom_inv_id x, u.inv_hom_id x⟩
  let s (y : D.Obj) : Change C (G.obj y) :=
    if h : ∃ x, F.obj x = y then
      h.choose_spec ▸ t h.choose
    else
      ⟨_, C.id _, C.id _, C.id_comp _, C.id_comp _⟩
  have st (x : C.Obj) : s (F.obj x) = t x := by
    unfold s
    rw [dif_pos (show ∃ z, F.obj z = F.obj x from ⟨x, rfl⟩)]
    have aux (z : C.Obj) (hz : F.obj z = F.obj x) :
        (hz ▸ t z : Change C (G.obj (F.obj x))) = t x := by
      have := hin hz
      subst z
      rfl
    exact aux _ _
  refine ⟨adjust G s, feq ?_ ?_⟩
  · funext x
    exact congrArg Change.obj (st x)
  · intro x y a
    change HEq (C.comp (C.comp (s (F.obj x)).toX (G.map (F.map a)))
      (s (F.obj y)).fromX) a
    rw [st, st]
    apply heq_of_eq
    change C.comp (C.comp (u.hom x) ((F.comp G).map a)) (u.inv y) = a
    erw [← u.naturality, C.comp_assoc, u.hom_inv_id, C.comp_id]
    rfl

def ident (R : RelCat) : RelFunctor R R where
  toFunctor := S_mo_247609.Functor.id _
  map_W h := h

lemma retract (h : IsFibrant R) :
    ∃ l : RelFunctor (isoRel (hoCat R)) R, (unitRel R).comp l = ident R :=
  h (unitRel R) ⟨fun _ _ e => e, unitWeak R⟩ (ident R)

lemma sat (h : IsFibrant R) : IsSaturated R := by
  obtain ⟨l, e⟩ := retract h
  intro x y a ha
  change R.W ((ident R).toFunctor.map a)
  rw [← e]
  exact l.map_W (f := (locFunctor R).map a) ha

lemma necessary (h : IsFibrant R) {x y : R.cat.Obj} (a : R.cat.Hom x y) :
    R.W a ↔ IsIso a := by
  constructor
  · intro ha
    obtain ⟨l, e⟩ := retract h
    change IsIso ((ident R).toFunctor.map a)
    rw [← e]
    exact (isoRelMap l.toFunctor).map_W (f := (locFunctor R).map a) ((unitRel R).map_W ha)
  · intro ha
    exact sat h a ((isoRelMap (locFunctor R)).map_W (f := a) ha)

lemma sufficient (h : ∀ {x y : R.cat.Obj} (a : R.cat.Hom x y), R.W a ↔ IsIso a) :
    IsFibrant R := by
  intro A B j hj f
  obtain ⟨G, e⟩ := strict (hoMap j) hj.1 hj.2
  let f' : RelFunctor A (isoRel R.cat) :=
    ⟨f.toFunctor, fun ha => (h _).mp (f.map_W ha)⟩
  let L := (unitRel B).comp (isoRelMap (G.comp (lift f')))
  refine ⟨⟨L.toFunctor, fun ha => (h _).mpr (L.map_W ha)⟩, req ?_⟩
  change (locFunctor A).comp (((hoMap j).comp G).comp (lift f')) = f.toFunctor
  rw [e]
  exact factor f'

def mono : RelCat where
  cat :=
    { Obj := Unit
      Hom := fun _ _ => ℕ
      id := fun _ => 0
      comp := fun a b => a + b
      id_comp := Nat.zero_add
      comp_id := Nat.add_zero
      comp_assoc := Nat.add_assoc }
  W := fun _ => True
  id_mem := fun _ => trivial
  comp_mem := fun _ _ => trivial

lemma exampleSat : IsSaturated mono ∧ ¬ IsFibrant mono := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro h
  obtain ⟨b, hb, _⟩ := (necessary h (x := ()) (y := ()) (1 : ℕ)).mp trivial
  change ℕ at b
  change 1 + b = 0 at hb
  omega

end OMA.Aux_mo_247609

open OMA.S_mo_247609 OMA.Aux_mo_247609

theorem OMA.solution : type_of% @OMA.S_mo_247609.main := by
  refine ⟨?_, unitWeak, fun _ => ⟨fun h _ _ => necessary h, fun h => sufficient h⟩,
    fun _ => sat, mono, exampleSat⟩
  intro R C f
  refine ⟨lift f, req (factor f), ?_, criterion f⟩
  intro g e
  exact (unique g).trans (congrArg lift e)
