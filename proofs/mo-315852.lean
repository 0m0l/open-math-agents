import OMAStatements.S_mo_315852
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_315852

theorem cone1_ext {J C : SmallCat} {D : Functor1 J C} {X : C.Obj} (c1 c2 : Cone1 D X)
    (h : ∀ j, c1.leg j = c2.leg j) : c1 = c2 := by
  cases c1; cases c2
  have : (fun j => _) = _ := funext h
  subst this
  rfl

theorem sigma_ext {J : SmallCat} {M : Marking J} {C : Poset2Cat}
    {F : Diagram2 J C} {X : C.Obj} (c1 c2 : SigmaCone M F X)
    (h : ∀ j, c1.leg j = c2.leg j) : c1 = c2 := by
  cases c1; cases c2
  have : (fun j => _) = _ := funext h
  subst this
  rfl

def coneVal {I J C : SmallCat} {f : Functor1 I J} {D : Functor1 J C} {X : C.Obj}
    (c : Cone1 (D.comp f) X) {j : J.Obj} (p : CommaObj f j) : C.Hom X (D.obj j) :=
  C.comp (D.map p.mor) (c.leg p.idx)

theorem coneVal_step {I J C : SmallCat} {f : Functor1 I J} {D : Functor1 J C} {X : C.Obj}
    (c : Cone1 (D.comp f) X) {j : J.Obj} (p q : CommaObj f j) (h : CommaStep p q) :
    coneVal c p = coneVal c q := by
  obtain ⟨v, hv⟩ := h
  unfold coneVal
  rw [← hv, D.map_comp]
  exact (C.assoc _ _ _).trans (congrArg (C.comp (D.map q.mor)) (c.comm v))

theorem coneVal_zz {I J C : SmallCat} {f : Functor1 I J} {D : Functor1 J C} {X : C.Obj}
    (c : Cone1 (D.comp f) X) {j : J.Obj} (p q : CommaObj f j) (h : CommaZigzag p q) :
    coneVal c p = coneVal c q := by
  induction h with
  | refl => rfl
  | fwd hs _ ih => rw [coneVal_step c _ _ hs, ih]
  | bwd hs _ ih => rw [← coneVal_step c _ _ hs, ih]

def coneExt {I J C : SmallCat} {f : Functor1 I J} (w : InitialWitness1 f) {D : Functor1 J C}
    {X : C.Obj} (c : Cone1 (D.comp f) X) : Cone1 D X where
  leg j := coneVal c (w.pick j)
  comm {j j'} u := by
    have h := coneVal_zz c (⟨(w.pick j).idx, J.comp u (w.pick j).mor⟩ : CommaObj f j')
      (w.pick j') (w.connected _ _ _)
    rw [← h]
    unfold coneVal
    rw [D.map_comp]
    exact (C.assoc _ _ _).symm

theorem part1 : ∀ (I J : SmallCat) (f : Functor1 I J),
      InitialWitness1 f →
      ∀ (C : SmallCat) (D : Functor1 J C) (X : C.Obj),
        ∃ e : Cone1 D X ≃ Cone1 (D.comp f) X,
          ∀ c : Cone1 D X, e c = c.restrict f := by
  intro I J f w C D X
  refine ⟨⟨fun c => c.restrict f, fun c => coneExt w c, ?_, ?_⟩, fun _ => rfl⟩
  · intro c
    apply cone1_ext
    intro j
    show C.comp (D.map (w.pick j).mor) (c.leg (f.obj (w.pick j).idx)) = c.leg j
    exact c.comm _
  · intro c
    apply cone1_ext
    intro i
    show coneVal c (w.pick (f.obj i)) = c.leg i
    rw [coneVal_zz c _ ⟨i, J.id _⟩ (w.connected _ _ _)]
    unfold coneVal
    rw [D.map_id]
    exact C.id_comp _

def sigExt {I J : SmallCat} {MI : Marking I} {MJ : Marking J} {f : Functor1 I J}
    (R : MarkedRetraction MI MJ f) {C : Poset2Cat} {F : Diagram2 J C} {X : C.Obj}
    (c : SigmaCone MI (F.precomp f) X) : SigmaCone MJ F X where
  leg j := C.comp (F.map (R.eps j)) (c.leg (R.r.obj j))
  lax {j j'} u := by
    have key : ∀ L : C.Hom X (F.obj (f.obj (R.r.obj j))),
        C.comp (F.map u) (C.comp (F.map (R.eps j)) L) =
        C.comp (F.map (R.eps j')) (C.comp (F.map (f.map (R.r.map u))) L) := by
      intro L
      rw [← C.assoc, ← F.map_comp, R.eps_nat, F.map_comp, C.assoc]
    have h2 := C.whisker_left (F.map (R.eps j')) (c.lax (R.r.map u))
    exact (congrArg (fun z => C.TwoCell z (C.comp (F.map (R.eps j')) (c.leg (R.r.obj j'))))
      (key (c.leg (R.r.obj j)))).mpr h2
  marked_inv {j j'} u hu := by
    have key : ∀ L : C.Hom X (F.obj (f.obj (R.r.obj j))),
        C.comp (F.map u) (C.comp (F.map (R.eps j)) L) =
        C.comp (F.map (R.eps j')) (C.comp (F.map (f.map (R.r.map u))) L) := by
      intro L
      rw [← C.assoc, ← F.map_comp, R.eps_nat, F.map_comp, C.assoc]
    have h2 := C.whisker_left (F.map (R.eps j')) (c.marked_inv (R.r.map u) (R.r_mem u hu))
    exact (congrArg (fun z => C.TwoCell (C.comp (F.map (R.eps j')) (c.leg (R.r.obj j'))) z)
      (key (c.leg (R.r.obj j)))).mpr h2

theorem eps_leg {I J : SmallCat} {MI : Marking I} {MJ : Marking J} {f : Functor1 I J}
    (R : MarkedRetraction MI MJ f) {C : Poset2Cat} {F : Diagram2 J C} {X : C.Obj}
    (c : SigmaCone MI (F.precomp f) X) (i : I.Obj) :
    C.comp (F.map (R.eps (f.obj i))) (c.leg (R.r.obj (f.obj i))) = c.leg i := by
  have he := R.eps_on_f i
  generalize R.eps (f.obj i) = e at he
  have key : ∀ (k : I.Obj) (hk : k = i) (e : J.Hom (f.obj k) (f.obj i)),
      HEq e (J.id (f.obj i)) →
      C.comp (F.map e) (c.leg k) = c.leg i := by
    intro k hk e he
    subst hk
    rw [eq_of_heq he, F.map_id]
    exact C.id_comp _
  exact key _ (R.r_obj_f i) e he

theorem part2 : ∀ (I J : SmallCat) (MI : Marking I) (MJ : Marking J)
        (f : Functor1 I J) (hf : ∀ {a b} (u : I.Hom a b), MI.mem u → MJ.mem (f.map u)),
      MarkedRetraction MI MJ f →
      ∀ (C : Poset2Cat) (F : Diagram2 J C) (X : C.Obj),
        ∃ e : SigmaCone MJ F X ≃ SigmaCone MI (F.precomp f) X,
          ∀ c : SigmaCone MJ F X, e c = c.restrict f hf := by
  intro I J MI MJ f hf R C F X
  refine ⟨⟨fun c => c.restrict f hf, fun c => sigExt R c, ?_, ?_⟩, fun _ => rfl⟩
  · intro c
    apply sigma_ext
    intro j
    show C.comp (F.map (R.eps j)) (c.leg (f.obj (R.r.obj j))) = c.leg j
    exact C.two_antisymm (c.lax _) (c.marked_inv _ (R.eps_marked j))
  · intro c
    apply sigma_ext
    intro i
    exact eps_leg R c i

def wit : InitialWitness1 inc0 where
  pick _ := ⟨PUnit.unit, ⟨Or.inl rfl⟩⟩
  connected j p q := by
    obtain ⟨⟨⟩, ⟨_⟩⟩ := p
    obtain ⟨⟨⟩, ⟨_⟩⟩ := q
    exact CommaZigzag.refl _

def retr : MarkedRetraction (markAll unitCat) (markAll arrowCat) inc0 where
  r := ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
  r_obj_f _ := rfl
  r_mem _ _ := trivial
  eps _ := ⟨Or.inl rfl⟩
  eps_marked _ := trivial
  eps_nat _ := rfl
  eps_on_f _ := HEq.rfl

def lc (b : Bool) : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit where
  leg j := j && b
  lax {j j'} u := by
    obtain ⟨h⟩ := u
    cases j <;> cases j' <;> cases b <;> simp_all [two2Cat, constTwoDiag] <;>
      (rcases h with h | h <;> cases h)
  marked_inv {j j'} u hu := by
    obtain ⟨h, _⟩ := hu
    subst h
    cases b <;> cases j <;> simp [two2Cat, constTwoDiag]

theorem part3 : (Nonempty (InitialWitness1 inc0) ∧
     (∃ e : SigmaCone (markAll arrowCat) constTwoDiag PUnit.unit ≃
            SigmaCone (markAll unitCat) (constTwoDiag.precomp inc0) PUnit.unit,
        ∀ c, e c = c.restrict inc0 (fun _ _ => trivial)) ∧
     (∃ (hf : ∀ {a b} (u : unitCat.Hom a b), (markId unitCat).mem u →
          (markId arrowCat).mem (inc0.map u))
        (c1 c2 : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit),
        c1 ≠ c2 ∧ c1.restrict inc0 hf = c2.restrict inc0 hf)) := by
  refine ⟨⟨wit⟩, part2 _ _ _ _ inc0 (fun _ _ => trivial) retr _ _ _, ?_⟩
  refine ⟨fun _ _ => ⟨rfl, HEq.rfl⟩, lc false, lc true, ?_, ?_⟩
  · intro h
    have := congrArg (fun c => c.leg true) h
    simp [lc] at this
  · apply sigma_ext
    intro i
    show (false && false) = (false && true)
    rfl

end OMA.S_mo_315852

theorem OMA.solution : type_of% @OMA.S_mo_315852.main :=
  ⟨OMA.S_mo_315852.part1, OMA.S_mo_315852.part2, OMA.S_mo_315852.part3⟩
