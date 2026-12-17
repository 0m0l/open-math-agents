import OMAReductions.R_mo_127844_R1

-- Step mo-127844.R1.H2: hypothesis H2 of reduction mo-127844.R1
-- Credit: @vavo

open OMA.S_mo_127844

namespace Fundamental
variable {X : KanComplex}

private abbrev src (X : KanComplex) := X.face 0 1
private abbrev tgt (X : KanComplex) := X.face 0 0
private abbrev unit (X : KanComplex) := X.degen 0 0
private theorem su (x : X.obj 0) : src X (unit X x) = x := X.face_degen_eq_right 0 0 x
private theorem tu (x : X.obj 0) : tgt X (unit X x) = x := X.face_degen_eq_left 0 0 x

private def T (X : KanComplex) (a b c : X.obj 1) : Prop :=
  ∃ t : X.obj 2, X.face 1 0 t = b ∧ X.face 1 1 t = c ∧ X.face 1 2 t = a

variable {a b c d e f : X.obj 1}

private theorem ends (p : T X a b c) :
    src X b = tgt X a ∧ src X c = src X a ∧ tgt X c = tgt X b := by
  obtain ⟨t,rfl,rfl,rfl⟩ := p
  exact ⟨(X.face_face 0 0 1 (by decide) t).symm,
    (X.face_face 0 1 1 (by decide) t).symm, X.face_face 0 0 0 (by decide) t⟩

private theorem left (a : X.obj 1) : T X (unit X (src X a)) a a :=
  ⟨X.degen 1 0 a, X.face_degen_eq_left 1 0 a, X.face_degen_eq_right 1 0 a,
    X.face_degen_gt 0 0 0 (by decide) a⟩
private theorem right (a : X.obj 1) : T X a (unit X (tgt X a)) a :=
  ⟨X.degen 1 1 a, X.face_degen_lt 0 0 0 (by decide) a, X.face_degen_eq_left 1 1 a,
    X.face_degen_eq_right 1 1 a⟩

private theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
private theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 :=
  (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i


private theorem existsT (p : src X b = tgt X a) : ∃ c, T X a b c := by
  let h : Horn X.toSimplicialSet 1 1 :=
    { faceVal := fun i _ => if i.val = 0 then b else a
      compat := by
        intro i j le hi hj
        rcases fin2 i with rfl|rfl <;> rcases fin2 j with rfl|rfl
        · exact absurd rfl hj
        · exact p.symm
        · exact absurd rfl hi
        · exact absurd rfl hi }
  let t := X.fill 1 1 h
  exact ⟨_, t.simplex, t.fills 0 (by decide), rfl, t.fills 2 (by decide)⟩

private theorem inverseT (a : X.obj 1) : ∃ b, T X a b (unit X (src X a)) := by
  let h : Horn X.toSimplicialSet 1 0 :=
    { faceVal := fun i _ => if i.val = 1 then unit X (src X a) else a
      compat := by
        intro i j le hi hj
        rcases fin2 i with rfl|rfl <;> rcases fin2 j with rfl|rfl
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd le (by decide)
        · exact (su (src X a)).symm }
  let t := X.fill 1 0 h
  exact ⟨_, t.simplex, rfl, t.fills 1 (by decide), t.fills 2 (by decide)⟩

-- The four faces have edge triples (b,c,e), (d,c,f), (a,e,f), (a,b,d).
private theorem fillOne (p : T X b c e) (q : T X a e f) (r : T X a b d) : T X d c f := by
  obtain ⟨u,u0,u1,u2⟩ := p
  obtain ⟨v,v0,v1,v2⟩ := q
  obtain ⟨w,w0,w1,w2⟩ := r
  let h : Horn X.toSimplicialSet 2 1 :=
    { faceVal := fun i _ => if i.val = 0 then u else if i.val = 2 then v else w
      compat := by
        intro i j le hi hj
        rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl
        · exact absurd rfl hj
        · exact v0.trans u1.symm
        · exact w0.trans u2.symm
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd le (by decide)
        · exact absurd le (by decide)
        · exact w2.trans v2.symm }
  let t := X.fill 2 1 h
  have hu : X.face 2 0 t.simplex = u := t.fills 0 (by decide)
  have hv : X.face 2 2 t.simplex = v := t.fills 2 (by decide)
  have hw : X.face 2 3 t.simplex = w := t.fills 3 (by decide)
  refine ⟨X.face 2 1 t.simplex, ?_, ?_, ?_⟩
  · exact (X.face_face 1 0 0 (by decide) t.simplex).trans ((congrArg (X.face 1 0) hu).trans u0)
  · exact (X.face_face 1 1 1 (by decide) t.simplex).symm.trans ((congrArg (X.face 1 1) hv).trans v1)
  · exact (X.face_face 1 1 2 (by decide) t.simplex).symm.trans ((congrArg (X.face 1 1) hw).trans w1)


private theorem fillZero (p : T X d c f) (q : T X a e f) (r : T X a b d) : T X b c e := by
  obtain ⟨u,u0,u1,u2⟩ := p
  obtain ⟨v,v0,v1,v2⟩ := q
  obtain ⟨w,w0,w1,w2⟩ := r
  let h : Horn X.toSimplicialSet 2 0 :=
    { faceVal := fun i _ => if i.val = 1 then u else if i.val = 2 then v else w
      compat := by
        intro i j le hi hj
        rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd le (by decide)
        · exact v1.trans u1.symm
        · exact w1.trans u2.symm
        · exact absurd le (by decide)
        · exact absurd le (by decide)
        · exact w2.trans v2.symm }
  let t := X.fill 2 0 h
  have hu : X.face 2 1 t.simplex = u := t.fills 1 (by decide)
  have hv : X.face 2 2 t.simplex = v := t.fills 2 (by decide)
  have hw : X.face 2 3 t.simplex = w := t.fills 3 (by decide)
  refine ⟨X.face 2 0 t.simplex, ?_, ?_, ?_⟩
  · exact (X.face_face 1 0 0 (by decide) t.simplex).symm.trans ((congrArg (X.face 1 0) hu).trans u0)
  · exact (X.face_face 1 0 1 (by decide) t.simplex).symm.trans ((congrArg (X.face 1 0) hv).trans v0)
  · exact (X.face_face 1 0 2 (by decide) t.simplex).symm.trans ((congrArg (X.face 1 0) hw).trans w0)

private theorem fillTwo (p : T X b c e) (q : T X d c f) (r : T X a b d) : T X a e f := by
  obtain ⟨u,u0,u1,u2⟩ := p
  obtain ⟨v,v0,v1,v2⟩ := q
  obtain ⟨w,w0,w1,w2⟩ := r
  let h : Horn X.toSimplicialSet 2 2 :=
    { faceVal := fun i _ => if i.val = 0 then u else if i.val = 1 then v else w
      compat := by
        intro i j le hi hj
        rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl
        · exact v0.trans u0.symm
        · exact absurd rfl hj
        · exact w0.trans u2.symm
        · exact absurd le (by decide)
        · exact absurd rfl hj
        · exact w1.trans v2.symm
        · exact absurd le (by decide)
        · exact absurd le (by decide)
        · exact absurd rfl hi }
  let t := X.fill 2 2 h
  have hu : X.face 2 0 t.simplex = u := t.fills 0 (by decide)
  have hv : X.face 2 1 t.simplex = v := t.fills 1 (by decide)
  have hw : X.face 2 3 t.simplex = w := t.fills 3 (by decide)
  refine ⟨X.face 2 2 t.simplex, ?_, ?_, ?_⟩
  · exact (X.face_face 1 0 1 (by decide) t.simplex).trans ((congrArg (X.face 1 1) hu).trans u1)
  · exact (X.face_face 1 1 1 (by decide) t.simplex).trans ((congrArg (X.face 1 1) hv).trans v1)
  · exact (X.face_face 1 2 2 (by decide) t.simplex).symm.trans ((congrArg (X.face 1 2) hw).trans w2)

private def Rel (X : KanComplex) (a b : X.obj 1) := T X (unit X (src X a)) b a

private theorem rsrc (p : Rel X a b) : src X b = src X a :=
  (ends p).1.trans (tu _)

private theorem rloop (x : X.obj 0) : T X (unit X x) (unit X x) (unit X x) := by
  have h := left (X := X) (unit X x)
  rw [su] at h
  exact h

private theorem sym (p : Rel X a b) : Rel X b a := by
  have z := left (X := X) b
  rw [rsrc p] at z
  unfold Rel
  rw [rsrc p]
  exact fillTwo p z (rloop _)

private theorem trans (p : Rel X a b) (q : Rel X b c) : Rel X a c := by
  unfold Rel at q
  rw [rsrc p] at q
  exact fillOne q p (rloop _)

private theorem respect (p : T X a b c) (q : T X d e f) (ad : Rel X a d) (be : Rel X b e) :
    Rel X c f := by
  unfold Rel at be
  rw [(ends p).1] at be
  have u : T X a e c := fillOne be p (right a)
  unfold Rel
  rw [(ends p).2.1]
  exact fillTwo q u ad

private def relSet (X : KanComplex) : Setoid (X.obj 1) where
  r := Rel X
  iseqv := ⟨left, sym, trans⟩

private abbrev A (X : KanComplex) := Quotient (relSet X)
private def cl (X : KanComplex) (x : X.obj 1) : A X := Quotient.mk _ x
private theorem hasRep (x : A X) : ∃ a, cl X a = x := Quotient.inductionOn x (fun a => ⟨a,rfl⟩)
private noncomputable def rep (X : KanComplex) (x : A X) : X.obj 1 := Classical.choose (hasRep x)
private theorem clRep (x : A X) : cl X (rep X x) = x := Classical.choose_spec (hasRep x)
private theorem sound (h : Rel X a b) : cl X a = cl X b := Quotient.sound h
private theorem exactRel (h : cl X a = cl X b) : Rel X a b := Quotient.exact h


private noncomputable def s (X : KanComplex) (x : A X) := src X (rep X x)
private noncomputable def t (X : KanComplex) (x : A X) := tgt X (rep X x)

private theorem sc (a : X.obj 1) : s X (cl X a) = src X a :=
  (rsrc (exactRel (clRep (cl X a)))).symm
private theorem tc (a : X.obj 1) : t X (cl X a) = tgt X a :=
  (ends (exactRel (clRep (cl X a)))).2.2

private noncomputable def mul (X : KanComplex) (y x : A X) (h : s X y = t X x) :=
  cl X (Classical.choose (existsT (X := X) (a := rep X x) (b := rep X y) h))

variable {x y z : A X}

private theorem tri (h : s X y = t X x) :
    ∃ c, T X (rep X x) (rep X y) c ∧ cl X c = mul X y x h :=
  ⟨_, Classical.choose_spec (existsT (X := X) (a := rep X x) (b := rep X y) h), rfl⟩

private theorem mulEq (h : s X y = t X x) (p : T X a b c)
    (ha : cl X a = x) (hb : cl X b = y) : mul X y x h = cl X c := by
  obtain ⟨d,q,hd⟩ := tri h
  exact hd.symm.trans (sound (respect q p (exactRel ((clRep x).trans ha.symm))
    (exactRel ((clRep y).trans hb.symm))))

private theorem sm (h : s X y = t X x) : s X (mul X y x h) = s X x := by
  obtain ⟨d,q,hd⟩ := tri h
  rw [← hd, sc]
  exact (ends q).2.1

private theorem tm (h : s X y = t X x) : t X (mul X y x h) = t X y := by
  obtain ⟨d,q,hd⟩ := tri h
  rw [← hd, tc]
  exact (ends q).2.2

private noncomputable def inv (X : KanComplex) (x : A X) :=
  cl X (Classical.choose (inverseT (X := X) (rep X x)))

private theorem invData (x : A X) : ∃ b, T X (rep X x) b (unit X (s X x)) ∧ cl X b = inv X x :=
  ⟨_, Classical.choose_spec (inverseT (X := X) (rep X x)), rfl⟩

private noncomputable def G (X : KanComplex) : Groupoid where
  Obj := X.obj 0
  Arr := A X
  tgt := t X
  src := s X
  unit v := cl X (unit X v)
  comp := mul X
  inv := inv X
  tgt_unit v := (tc _).trans (tu v)
  src_unit v := (sc _).trans (su v)
  tgt_comp _ _ h := tm h
  src_comp _ _ h := sm h
  tgt_inv x := by
    obtain ⟨b,p,e⟩ := invData x
    rw [← e, tc]
    exact (ends p).2.2.symm.trans (tu _)
  src_inv x := by
    obtain ⟨b,p,e⟩ := invData x
    rw [← e, sc]
    exact (ends p).1
  comp_assoc z y x h g := by
    obtain ⟨e,p,he⟩ := tri h
    obtain ⟨d,q,hd⟩ := tri g
    obtain ⟨f,r⟩ := existsT (X := X) (a := rep X x) (b := e) ((ends p).2.1.trans g)
    exact (mulEq _ r (clRep x) he).trans
      (mulEq _ (fillOne p r q) hd (clRep z)).symm
  comp_unit_right x := (mulEq _ (left (rep X x)) rfl (clRep x)).trans (clRep x)
  comp_unit_left x := (mulEq _ (right (rep X x)) (clRep x) rfl).trans (clRep x)
  comp_inv_left x := by
    obtain ⟨b,p,e⟩ := invData x
    exact mulEq _ p (clRep x) e
  comp_inv_right x := by
    obtain ⟨b,p,e⟩ := invData x
    exact mulEq _ (fillZero (left (rep X x)) (right (rep X x)) p) e (clRep x)


private noncomputable def project (a : KanBisection X.toSimplicialSet) :
    GroupoidBisection (G X) where
  sectionMap v := cl X (a.sectionMap v)
  src_eq v := (sc _).trans (a.src_eq v)
  tgtBijection := a.tgtBijection
  tgt_eq v := (tc _).trans (a.tgt_eq v)

private noncomputable def lift (a : GroupoidBisection (G X)) :
    KanBisection X.toSimplicialSet where
  sectionMap v := rep X (a.sectionMap v)
  src_eq v := a.src_eq v
  tgtBijection := a.tgtBijection
  tgt_eq v := a.tgt_eq v

private theorem eqBis {a b : GroupoidBisection (G X)}
    (h : ∀ v, a.sectionMap v = b.sectionMap v) : a = b := by
  have p (v) : a.tgtBijection.toFun v = b.tgtBijection.toFun v :=
    (a.tgt_eq v).symm.trans ((congrArg (G X).tgt (h v)).trans (b.tgt_eq v))
  have q (w) : a.tgtBijection.invFun w = b.tgtBijection.invFun w :=
    (b.tgtBijection.left_inv _).symm.trans (congrArg b.tgtBijection.invFun
      ((p _).symm.trans (a.tgtBijection.right_inv w)))
  have e : a.tgtBijection = b.tgtBijection := by
    generalize a.tgtBijection = u at *
    generalize b.tgtBijection = v at *
    cases u
    cases v
    exact (Bijection.mk.injEq ..).mpr ⟨funext p, funext q⟩
  cases a
  cases b
  exact (GroupoidBisection.mk.injEq ..).mpr ⟨funext h, e⟩

private theorem result : OMA.R_mo_127844_R1.H2 := by
  intro X
  refine ⟨G X, ⟨id,id,fun _ => rfl,fun _ => rfl⟩, project, ?_, ?_, rfl, ?_, fun _ _ => rfl⟩
  · intro a
    exact ⟨lift a, eqBis (fun v => clRep (a.sectionMap v))⟩
  · intro a b
    constructor
    · intro h
      apply eqBis
      intro v
      obtain ⟨u,e₂,e₁,e₀⟩ := h v
      apply sound
      unfold Rel
      rw [show src X (a.sectionMap v) = v from a.src_eq v]
      exact ⟨u,e₀,e₁,e₂⟩
    · intro h v
      have p := exactRel (X := X) (a := a.sectionMap v) (b := b.sectionMap v)
        (congrArg (fun z : GroupoidBisection (G X) => z.sectionMap v) h)
      unfold Rel at p
      rw [show src X (a.sectionMap v) = v from a.src_eq v] at p
      obtain ⟨u,e₀,e₁,e₂⟩ := p
      exact ⟨u,e₂,e₁,e₀⟩
  · intro a b c h
    apply eqBis
    intro v
    obtain ⟨u,e₂,e₀,e₁⟩ := h v
    have p : T X (b.sectionMap v) (a.sectionMap (b.tgtBijection.toFun v)) (c.sectionMap v) :=
      ⟨u,e₀,e₁,e₂⟩
    exact mulEq ((sc _).trans ((ends p).1.trans (tc _).symm)) p rfl rfl

end Fundamental

theorem OMA.solution : OMA.R_mo_127844_R1.H2 := Fundamental.result

