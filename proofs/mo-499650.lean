import OMAStatements.S_mo_499650
import Mathlib

-- Problem: mo-499650
-- Upstream: https://mathoverflow.net/questions/499650
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_499650
open OMA.S_mo_499650

theorem diag (C : Cat) (Z : C.Obj) (P : HasBinaryProducts C)
    (V B : C.Obj) (s : C.Hom B B)
    (hs : ∀ b : C.Hom Z B, C.comp b s ≠ b)
    (E : HasExp C P V B) (R : IsRetract C E.exp V) : False := by
  let d := C.comp (P.pair R.retr (C.id V)) E.ev
  let f := C.comp (P.snd Z V) (C.comp d s)
  let a := E.curry f
  let x := C.comp a R.incl
  let u := P.pair (C.id Z) x
  have hx : C.comp x R.retr = a := by
    unfold x
    rw [C.comp_assoc, R.retr_incl, C.comp_id]
  have hu : C.comp u (P.snd Z V) = x := P.snd_pair _ _
  have h : C.comp u (P.pair (C.comp (P.fst Z V) a) (P.snd Z V)) =
      C.comp x (P.pair R.retr (C.id V)) := by
    apply Eq.trans _ (P.pair_unique a x _ (by rw [C.comp_assoc, P.fst_pair, hx])
      (by rw [C.comp_assoc, P.snd_pair, C.comp_id])).symm
    apply P.pair_unique
    · rw [C.comp_assoc, P.fst_pair, ← C.comp_assoc, show C.comp u (P.fst Z V) =
        C.id Z from P.fst_pair _ _, C.id_comp]
    · rw [C.comp_assoc, P.snd_pair, hu]
  apply hs (C.comp x d)
  calc
    _ = C.comp u f := by unfold f; rw [← C.comp_assoc u, hu, C.comp_assoc x d]
    _ = _ := by
      rw [← E.ev_curry f, ← C.comp_assoc]
      change C.comp (C.comp u (P.pair (C.comp (P.fst Z V) a) (P.snd Z V))) E.ev = _
      rw [h, C.comp_assoc]

noncomputable def finiteModel : SetUniverse := by
  classical
  exact {
    Obj := ℕ
    El := Fin
    unitObj := 1
    pt := 0
    unit_uniq := fun _ => Subsingleton.elim _ _
    boolObj := 2
    ff := 0
    tt := 1
    ff_ne_tt := by decide
    bool_elim := by intro x; fin_cases x <;> decide
    prodObj := fun a b => Fintype.card (Fin a × Fin b)
    prodTo := fun {_ _} => (Fintype.equivFin _).symm
    prodFrom := fun {_ _} => Fintype.equivFin _
    prod_left := fun {_ _} => Equiv.apply_symm_apply _
    prod_right := fun {_ _} => Equiv.symm_apply_apply _
    sepObj := fun _ p => Fintype.card (Subtype p)
    sepIncl := fun _ p i => ((Fintype.equivFin (Subtype p)).symm i).val
    sep_inj := fun _ p _ _ h => (Fintype.equivFin (Subtype p)).symm.injective (Subtype.ext h)
    sep_mem := by
      intro A p x
      constructor
      · rintro ⟨i, rfl⟩
        exact ((Fintype.equivFin (Subtype p)).symm i).property
      · intro h
        exact ⟨Fintype.equivFin (Subtype p) ⟨x,h⟩, by simp⟩
    funObj := fun a b => Fintype.card (Fin a → Fin b)
    funApp := fun {_ _} => (Fintype.equivFin _).symm
    funAbs := fun {_ _} => Fintype.equivFin _
    fun_beta := by intros; simp
    fun_eta := fun {_ _} => Equiv.apply_symm_apply _
  }

variable (U : SetUniverse)

def terminal : HasTerminal (SetCat U) where
  term := U.unitObj
  toTerm _ := fun _ => U.pt
  toTerm_unique f := funext fun x => U.unit_uniq (f x)

def products : HasBinaryProducts (SetCat U) where
  prod := U.prodObj
  fst _ _ := fun p => (U.prodTo p).1
  snd _ _ := fun p => (U.prodTo p).2
  pair f g := fun x => U.prodFrom (f x, g x)
  fst_pair f g := funext fun x => congrArg Prod.fst (U.prod_right (f x, g x))
  snd_pair f g := funext fun x => congrArg Prod.snd (U.prod_right (f x, g x))
  pair_unique f g h hf hg := by
    funext x
    exact (U.prod_left (h x)).symm.trans
      (congrArg U.prodFrom (Prod.ext (congrFun hf x) (congrFun hg x)))

noncomputable def equalizers : HasEqualizers (SetCat U) where
  eqObj {X _} f g := U.sepObj X (fun x => f x = g x)
  eqHom {X _} f g := U.sepIncl X (fun x => f x = g x)
  eq_cond {X _} f g := funext fun x =>
    (U.sep_mem X (fun y => f y = g y) _).mp ⟨x,rfl⟩
  eqLift {_ X _} f g h hh := fun x =>
    ((U.sep_mem X (fun y => f y = g y) (h x)).mpr (congrFun hh x)).choose
  eqLift_fac {_ X _} f g h hh := funext fun x =>
    ((U.sep_mem X (fun y => f y = g y) (h x)).mpr (congrFun hh x)).choose_spec
  eqLift_unique {_ X _} f g h hh _k hk := funext fun x =>
    U.sep_inj X (fun y => f y = g y) _ _ ((congrFun hk x).trans
      ((U.sep_mem X (fun y => f y = g y) (h x)).mpr (congrFun hh x)).choose_spec.symm)

def exponential (A B : U.Obj) : HasExp (SetCat U) (products U) A B where
  exp := U.funObj A B
  ev := fun p => U.funApp (U.prodTo p).1 (U.prodTo p).2
  curry f := fun z => U.funAbs fun x => f (U.prodFrom (z,x))
  ev_curry {Z} f := by
    funext p
    change U.funApp (U.prodTo (U.prodFrom
      (U.funAbs (fun x : U.El A => f (U.prodFrom ((U.prodTo p).1,x))), (U.prodTo p).2))).1
      (U.prodTo (U.prodFrom
      (U.funAbs (fun x : U.El A => f (U.prodFrom ((U.prodTo p).1,x))), (U.prodTo p).2))).2 = _
    rw [U.prod_right, U.fun_beta]
    exact congrArg f (U.prod_left p)
  curry_unique {Z} f g hg := by
    funext z
    refine (U.fun_eta (g z)).symm.trans (congrArg U.funAbs (funext fun x => ?_))
    have h := congrFun hg (U.prodFrom (z,x))
    simp only [SetCat, products] at h
    rw [U.prod_right, U.prod_right (A := Z) (B := A) (z,x)] at h
    exact h

noncomputable def classifier : HasSubobjectClassifier (SetCat U) (terminal U) := by
  classical
  refine {
    Ω := U.boolObj
    trueHom := fun _ => U.tt
    char := fun {_ _} m _ y => if ∃ x, m x = y then U.tt else U.ff
    char_pullback := ?_
    char_unique := ?_
  }
  · intro A B m hm
    have inj : Function.Injective (show U.El A → U.El B from m) := by
      intro x y h
      exact congrFun (hm (Z := U.unitObj) (fun _ => x) (fun _ => y)
        (funext fun _ => h)) U.pt
    constructor
    · exact funext fun x => if_pos ⟨x,rfl⟩
    intro Z f g h
    have ex (z : U.El Z) : ∃ x, m x = f z := by
      by_contra hn
      have e : (if ∃ x, m x = f z then U.tt else U.ff) = U.tt := congrFun h z
      exact U.ff_ne_tt ((if_neg hn).symm.trans e)
    refine ⟨fun z => (ex z).choose, ⟨funext fun z => (ex z).choose_spec,
      funext fun z => (U.unit_uniq (g z)).symm⟩, ?_⟩
    intro k hk _
    exact funext fun z => inj ((congrFun hk z).trans (ex z).choose_spec.symm)
  · intro A B m _ χ h
    funext y
    split
    · next hy =>
        obtain ⟨x,rfl⟩ := hy
        exact congrFun h.1 x
    · next hy =>
        rcases U.bool_elim (χ y) with e | e
        · exact e
        obtain ⟨u,⟨hu,_⟩,_⟩ := h.2 (Z := U.unitObj) (fun _ => y) (fun _ => U.pt)
          (funext fun _ => e)
        exact (hy ⟨u U.pt, congrFun hu U.pt⟩).elim

theorem topos : Nonempty (ElementaryTopos (SetCat U)) :=
  ⟨⟨terminal U, products U, equalizers U, exponential U, classifier U⟩⟩

theorem noNF (M : UniversalSetModel) (P : HasBinaryProducts (NFSetCat M)) :
    ¬ Nonempty (HasExp (NFSetCat M) P (nfUniv M) (nfBool M)) := by
  rintro ⟨E⟩
  let V : NFObj M := nfUniv M
  let B : NFObj M := nfBool M
  let z : Subtype V.pred := ⟨M.v0,trivial⟩
  let b : Subtype B.pred := ⟨M.v0,Or.inl rfl⟩
  let D : NFObj M := P.prod V V
  let c : NFHom M D B := ⟨_, M.const_isSetFunc D.isSet B.isSet b⟩
  let a : NFHom M V E.exp := E.curry (Z := V) c
  let A : NFObj M := E.exp
  obtain ⟨r, hr, h⟩ := M.retr_univ_isSetFunc A.isSet (a.fn z)
  obtain ⟨s, hs, h0, h1⟩ := M.neg_isSetFunc
  let t : NFHom M B B := ⟨s,hs⟩
  refine diag (NFSetCat M) V P V B t ?_ E
    ⟨⟨_, M.incl_univ_isSetFunc A.isSet⟩, ⟨r,hr⟩, ?_⟩
  · intro f hf
    let g : NFHom M V B := f
    have e : s (g.fn z) = g.fn z :=
      congrArg (fun k : NFHom M V B => k.fn z) hf
    rcases (g.fn z).property with hx | hx
    · rw [show g.fn z = ⟨M.v0,Or.inl rfl⟩ from Subtype.ext hx] at e
      exact M.v0_ne_v1 (congrArg Subtype.val (e.symm.trans h0))
    · rw [show g.fn z = ⟨M.v1,Or.inr rfl⟩ from Subtype.ext hx] at e
      exact M.v0_ne_v1 (congrArg Subtype.val (h1.symm.trans e))
  · have ext (f g : NFHom M A A) (he : f.fn = g.fn) : f = g := by
      cases f
      cases g
      congr
    exact ext _ _ (funext h)

noncomputable def modelNF : UniversalSetModel := by
  classical
  exact {
    SetVal := ℕ
    v0 := 0
    v1 := 1
    v0_ne_v1 := Nat.zero_ne_one
    IsSet := fun _ => True
    univ_isSet := trivial
    unit_isSet := trivial
    bool_isSet := trivial
    IsSetFunc := fun _ _ _ => True
    id_isSetFunc := by intros; trivial
    comp_isSetFunc := by intros; trivial
    const_isSetFunc := by intros; trivial
    incl_univ_isSetFunc := by intros; trivial
    retr_univ_isSetFunc := by
      intro A _ a
      exact ⟨fun x => if h : A x.val then ⟨x.val,h⟩ else a, trivial,
        fun x => dif_pos x.property⟩
    neg_isSetFunc := ⟨fun x => if x.val = 0 then ⟨1,Or.inr rfl⟩ else ⟨0,Or.inl rfl⟩,
      trivial, by simp, by simp⟩
  }

theorem noClass (M : ClassSetModel) (P : HasBinaryProducts (ClassCat M)) :
    ¬ Nonempty (HasExp (ClassCat M) P (⟨fun _ => True, M.univ_isClass⟩ : ClassObj M) (⟨_, M.bool_isClass⟩ : ClassObj M)) := by
  rintro ⟨E⟩
  let V : ClassObj M := ⟨_, M.univ_isClass⟩
  let B : ClassObj M := ⟨_, M.bool_isClass⟩
  let z : Subtype V.pred := ⟨M.v0,trivial⟩
  let b : Subtype B.pred := ⟨M.v0,Or.inl rfl⟩
  let D : ClassObj M := P.prod V V
  let c : ClassHom M D B := ⟨_, M.const_isClassFunc D.isClass B.isClass b⟩
  let a : ClassHom M V E.exp := E.curry (Z := V) c
  let A : ClassObj M := E.exp
  obtain ⟨r, hr, h⟩ := M.retr_univ_isClassFunc A.isClass (a.fn z)
  obtain ⟨s, hs, h0, h1⟩ := M.neg_isClassFunc
  let t : ClassHom M B B := ⟨s,hs⟩
  refine diag (ClassCat M) V P V B t ?_ E
    ⟨⟨_, M.incl_univ_isClassFunc A.isClass⟩, ⟨r,hr⟩, ?_⟩
  · intro f hf
    let g : ClassHom M V B := f
    have e : s (g.fn z) = g.fn z :=
      congrArg (fun k : ClassHom M V B => k.fn z) hf
    rcases (g.fn z).property with hx | hx
    · rw [show g.fn z = ⟨M.v0,Or.inl rfl⟩ from Subtype.ext hx] at e
      exact M.v0_ne_v1 (congrArg Subtype.val (e.symm.trans h0))
    · rw [show g.fn z = ⟨M.v1,Or.inr rfl⟩ from Subtype.ext hx] at e
      exact M.v0_ne_v1 (congrArg Subtype.val (h1.symm.trans e))
  · have ext (f g : ClassHom M A A) (he : f.fn = g.fn) : f = g := by
      cases f
      cases g
      congr
    exact ext _ _ (funext h)

noncomputable def modelClass : ClassSetModel := by
  classical
  exact {
    SetVal := ℕ
    sets := finiteModel
    opair := Nat.pair
    ofst := fun n => n.unpair.1
    osnd := fun n => n.unpair.2
    ofst_opair := by intros; simp
    osnd_opair := by intros; simp
    prod_isClass := by intros; trivial
    v0 := 0
    v1 := 1
    v0_ne_v1 := Nat.zero_ne_one
    IsClass := fun _ => True
    univ_isClass := trivial
    unit_isClass := trivial
    bool_isClass := trivial
    IsClassFunc := fun _ _ _ => True
    id_isClassFunc := by intros; trivial
    comp_isClassFunc := by intros; trivial
    const_isClassFunc := by intros; trivial
    incl_univ_isClassFunc := by intros; trivial
    retr_univ_isClassFunc := by
      intro A _ a
      exact ⟨fun x => if h : A x.val then ⟨x.val,h⟩ else a, trivial,
        fun x => dif_pos x.property⟩
    neg_isClassFunc := ⟨fun x => if x.val = 0 then ⟨1,Or.inr rfl⟩ else ⟨0,Or.inl rfl⟩,
      trivial, by simp, by simp⟩
  }

theorem obstruction {C : Cat} {V B : C.Obj}
    (h : ∀ P : HasBinaryProducts C, ¬ Nonempty (HasExp C P V B)) :
    ¬ Nonempty (IsCartesianClosed C) ∧ ¬ Nonempty (ElementaryTopos C) :=
  ⟨fun ⟨c⟩ => h c.prod ⟨c.exp V B⟩, fun ⟨c⟩ => h c.prod ⟨c.exp V B⟩⟩

end OMA.Aux_mo_499650

open OMA.Aux_mo_499650 in
theorem OMA.solution : type_of% @OMA.S_mo_499650.main := by
  exact ⟨fun C T => diag C T.term, ⟨topos, ⟨finiteModel⟩⟩,
    ⟨fun M => ⟨topos M.sets, obstruction (noClass M)⟩, ⟨modelClass⟩⟩,
    ⟨fun M => ⟨noNF M, obstruction (noNF M)⟩, ⟨modelNF⟩⟩⟩
