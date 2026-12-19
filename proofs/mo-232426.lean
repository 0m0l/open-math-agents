import OMAStatements.S_mo_232426

open OMA.S_mo_232426
namespace BaseChange

variable {C : Site} {G : GroupSheaf C} {X : GSheaf G} {S : Stack C}
  {F : StackMorphism S X} {T U V W : C.Obj}

lemma nd {A : Type} {P : A → Type} {a b : A} (p : P a) (e : a = b) :
    HEq (Eq.ndrec p e) p := by cases e; rfl

lemma dep {A : Type} {P : A → Type} {B : Type} (f : ∀ a, P a → B)
    {a b : A} (e : a = b) {p : P a} {q : P b} (h : HEq p q) :
    f a p = f b q := by cases e; cases eq_of_heq h; rfl

lemma extQ {a b : QuotientObj X T} {u w : QuotientIso a b}
    (h : ∀ {U} (v : C.Hom U T) (p : a.torsor.slice.val v), u.toFun v p = w.toFun v p) :
    u = w := by
  cases u; cases w; congr
  funext U v p
  exact h v p

lemma inj {a b : QuotientObj X T} (u : QuotientIso a b) {v : C.Hom U T}
    {p q : a.torsor.slice.val v} (h : u.toFun v p = u.toFun v q) : p = q := by
  obtain ⟨g, rfl⟩ := a.torsor.trans p q
  rw [u.equivariant] at h
  have e := b.torsor.free _ _ _ ((b.torsor.one_smul _).trans h)
  rw [← e, a.torsor.one_smul]

lemma sur {a b : QuotientObj X T} (u : QuotientIso a b) (v : C.Hom U T)
    (q : b.torsor.slice.val v) : ∃ p, u.toFun v p = q := by
  obtain ⟨D,hD⟩ := (pullGTorsor v a.torsor).loc_nonempty
  have loc (i : C.Idx D) : ∃ p, u.toFun (C.comp v (C.mor D i)) p =
      b.torsor.slice.res (C.mor D i) q := by
    obtain ⟨p⟩ := hD i
    obtain ⟨g,hg⟩ := b.torsor.trans (u.toFun (C.comp v (C.mor D i)) p)
      (b.torsor.slice.res (C.mor D i) q)
    exact ⟨_, (u.equivariant _ g p).trans hg⟩
  let s := fun i => Classical.choose (loc i)
  have hs := fun i => Classical.choose_spec (loc i)
  have aux {V} {w w' : C.Hom V T} (e : w = w') (p : a.torsor.slice.val w) :
      u.toFun w' (Eq.ndrec p e) = Eq.ndrec (u.toFun w p) e := by cases e; rfl
  suffices ∃ p : a.torsor.slice.val v, ∀ i, a.torsor.slice.res (C.mor D i) p = s i by
    obtain ⟨p,hp⟩ := this
    refine ⟨p,b.torsor.slice.sep v D _ _ fun i => ?_⟩
    rw [← u.natural, hp]
    exact hs i
  suffices ∀ i j, HEq (a.torsor.slice.res (C.p1 D i j) (s i))
      (a.torsor.slice.res (C.p2 D i j) (s j)) by
    obtain ⟨p,hp⟩ := a.torsor.slice.glue v D s (fun i j =>
      eq_of_heq ((nd _ _).trans (this i j)))
    exact ⟨p,hp⟩
  intro i j
  have e := ((C.comp_assoc v _ _).trans (congrArg (C.comp v) (C.overlap_comm D i j))).trans
    (C.comp_assoc v _ _).symm
  refine (nd _ e).symm.trans (heq_of_eq (inj u ?_))
  rw [aux, u.natural, u.natural]
  unfold s
  rw [hs, hs, ← b.torsor.slice.res_comp, ← b.torsor.slice.res_comp]
  apply eq_of_heq
  refine (nd _ _).trans ((nd _ _).trans (HEq.trans ?_ (nd _ _).symm))
  exact (congrArg (fun k => Sigma.mk (C.comp v k) (b.torsor.slice.res k q))
    (C.overlap_comm D i j) |> Sigma.mk.inj).2

noncomputable section

def rev {a b : QuotientObj X T} (u : QuotientIso a b) : QuotientIso b a where
  toFun v q := Classical.choose (sur u v q)
  natural v h q := by
    apply inj u
    simp only [u.natural, Classical.choose_spec (sur u _ _)]
  equivariant v g q := by
    apply inj u
    simp only [u.equivariant, Classical.choose_spec (sur u _ _)]
  compat_map v q := by
    rw [← u.compat_map, Classical.choose_spec (sur u _ _)]

lemma back {a b : QuotientObj X T} (u : QuotientIso a b) (v : C.Hom U T)
    (q : b.torsor.slice.val v) : u.toFun v ((rev u).toFun v q) = q :=
  Classical.choose_spec (sur u v q)

abbrev Pt (a : QuotientObj X T) := a.torsor.slice.val (C.id T)

def atV (a : QuotientObj X T) (v : C.Hom U T) (p : Pt a) : a.torsor.slice.val v :=
  Eq.ndrec (a.torsor.slice.res v p) (C.id_comp v)

lemma atId (a : QuotientObj X T) (p : Pt a) : atV a (C.id T) p = p :=
  a.torsor.slice.res_id _ _

lemma atNat (a : QuotientObj X T) (v : C.Hom U T) (h : C.Hom V U) (p : Pt a) :
    atV a (C.comp v h) p = a.torsor.slice.res h (atV a v p) := by
  have aux {w w' : C.Hom U T} (e : w = w') (q : a.torsor.slice.val w) :
      HEq (a.torsor.slice.res h q) (a.torsor.slice.res h (Eq.ndrec q e)) := by cases e; rfl
  apply eq_of_heq
  exact (nd _ _).trans (((nd _ (C.comp_assoc (C.id T) v h).symm).symm.trans
    (heq_of_eq (a.torsor.slice.res_comp v h p))).trans (aux (C.id_comp v) _))

lemma qpoint {a b : QuotientObj X T} (u w : QuotientIso a b) (p : Pt a)
    (e : u.toFun (C.id T) p = w.toFun (C.id T) p) : u = w := by
  apply extQ
  intro U v q
  obtain ⟨g,rfl⟩ := a.torsor.trans (atV a v p) q
  rw [u.equivariant,w.equivariant]
  suffices ∀ (k : C.Hom U T) (z : a.torsor.slice.val k),
      u.toFun k z = w.toFun k z → ∀ (l : C.Hom U T) (d : k = l),
      u.toFun l (Eq.ndrec z d) = w.toFun l (Eq.ndrec z d) by
    rw [show u.toFun v (atV a v p) = w.toFun v (atV a v p) from
      this _ (a.torsor.slice.res v p) (by rw [u.natural,w.natural,e]) v (C.id_comp v)]
  intro k z hz l d
  cases d; exact hz

def trivialize (a : QuotientObj X T) (p : Pt a) :
    QuotientIso (quotientMap X (a.map.toFun (C.id T) p)) a where
  toFun v g := a.torsor.smul g (atV a v p)
  natural v h g := by rw [atNat]; exact (a.torsor.res_smul _ _ _).symm
  equivariant v g k := a.torsor.mul_smul _ _ _
  compat_map v g := by
    refine (a.map.equivariant v g _).trans ?_
    exact congrArg (X.act.smul _) ((dep (fun l => a.map.toFun l)
      (C.id_comp v).symm (nd (a.torsor.slice.res v p) (C.id_comp v))).trans (a.map.natural _ _ _))

variable (R : RepFiberProd F)

def base (a : R.Y.val T) : Pt (F.obj (R.pr2 a)) :=
  (R.eta a).toFun (C.id T) G.one

def liftP (y : S.Obj T) (p : Pt (F.obj y)) :=
  R.lift ⟨_, y, trivialize (F.obj y) p⟩

abbrev tag (y : S.Obj T) (p : Pt (F.obj y)) := (liftP R y p).y0

abbrev arrow (y : S.Obj T) (p : Pt (F.obj y)) : S.Iso (R.pr2 (tag R y p)) y := (liftP R y p).phi

lemma arrowE (y : S.Obj T) (p : Pt (F.obj y)) :
    (F.map (arrow R y p)).toFun (C.id T) (base R (tag R y p)) = p :=
  ((liftP R y p).compat (C.id T) G.one).trans
    (((F.obj y).torsor.one_smul _).trans (atId _ p))

lemma baseX (a : R.Y.val T) :
    (F.obj (R.pr2 a)).map.toFun (C.id T) (base R a) = R.pr1.app a :=
  ((R.eta a).compat_map (C.id T) G.one).trans
    ((X.act.one_smul _).trans (X.sheaf.res_id _))

lemma mc {x y z : S.Obj T} (u : S.Iso y z) (w : S.Iso x y)
    (v : C.Hom U T) (p : (F.obj x).torsor.slice.val v) :
    (F.map (S.isoComp u w)).toFun v p =
      (F.map u).toFun v ((F.map w).toFun v p) := by rw [F.map_comp]; rfl

lemma mi {x y : S.Obj T} (u : S.Iso x y) (v : C.Hom U T)
    (p : (F.obj y).torsor.slice.val v) :
    (F.map u).toFun v ((F.map (S.isoInv u)).toFun v p) = p := by
  rw [← mc, S.isoComp_inv, F.map_id]; rfl

lemma uniq {a b : R.Y.val T} (u : S.Iso (R.pr2 a) (R.pr2 b))
    (h : (F.map u).toFun (C.id T) (base R a) = base R b) : a = b := by
  have e := (F.map u).compat_map (C.id T) (base R a)
  rw [h,baseX,baseX] at e
  apply R.lift_unique_obj u e.symm
  have aux {x z : X.sheaf.val T} (d : x = z) {y : QuotientObj X T}
      (l : QuotientIso (quotientMap X x) y) (r : QuotientIso (quotientMap X z) y)
      (k : l.toFun (C.id T) G.one = r.toFun (C.id T) G.one)
      {U} (v : C.Hom U T) (g : G.sheaf.val U) : l.toFun v g = r.toFun v g := by
    cases d; rw [qpoint l r _ k]
  exact fun {_} v g => aux e.symm ((F.map u).comp (R.eta a)) (R.eta b) h v g

lemma identify {a : R.Y.val T} {y : S.Obj T} (u : S.Iso (R.pr2 a) y)
    {p : Pt (F.obj y)} (h : (F.map u).toFun (C.id T) (base R a) = p) :
    tag R y p = a := by
  apply uniq R (S.isoComp (S.isoInv u) (arrow R y p))
  apply inj (F.map u)
  rw [mc,mi,arrowE,h]

lemma tagMap {y z : S.Obj T} (u : S.Iso y z) {p : Pt (F.obj y)} {q : Pt (F.obj z)}
    (h : (F.map u).toFun (C.id T) p = q) : tag R y p = tag R z q := by
  symm
  apply identify R (S.isoComp u (arrow R y p))
  rw [mc, arrowE, h]

include R in
lemma rigid {y z : S.Obj T} (u w : S.Iso y z) (p : Pt (F.obj y))
    (h : (F.map u).toFun (C.id T) p = (F.map w).toFun (C.id T) p) : u = w := by
  let a := arrow R y p
  let l := S.isoComp u a
  let r := S.isoComp w a
  have e : F.map (S.isoComp (S.isoInv r) l) = QuotientIso.id _ := by
    have d : F.map l = F.map r := by
      unfold l r
      rw [F.map_comp,F.map_comp,qpoint (F.map u) (F.map w) p h]
    rw [F.map_comp,d,← F.map_comp,S.isoInv_comp,F.map_id]
  have k := R.lift_unique_iso (y₀ := tag R y p) (S.isoComp (S.isoInv r) l)
    (by rw [e]; intro U v g; rfl)
  have c := congrArg (fun t => S.isoComp r t) k
  rw [← S.isoComp_assoc,S.isoComp_inv,S.isoId_comp,S.isoComp_id] at c
  have d := congrArg (fun t => S.isoComp t (S.isoInv a)) c
  dsimp only [l,r] at d
  rwa [S.isoComp_assoc,S.isoComp_assoc,S.isoComp_inv,S.isoComp_id,S.isoComp_id] at d

lemma matchPt {y z : S.Obj T} {p : Pt (F.obj y)} {q : Pt (F.obj z)}
    (h : tag R y p = tag R z q) :
    ∃ u : S.Iso y z, (F.map u).toFun (C.id T) p = q := by
  have d : ∃ a : S.Iso (R.pr2 (tag R y p)) z,
      (F.map a).toFun (C.id T) (base R (tag R y p)) = q := by
    rw [h]; exact ⟨_, arrowE R z q⟩
  obtain ⟨a,ha⟩ := d
  let b := arrow R y p
  refine ⟨S.isoComp a (S.isoInv b), ?_⟩
  rw [mc,← ha]
  exact congrArg ((F.map a).toFun _) (inj (F.map b) ((mi b _ p).trans (arrowE R y p).symm))

def move (g : G.sheaf.val T) (a : R.Y.val T) :=
  tag R (R.pr2 a) ((F.obj (R.pr2 a)).torsor.smul g (base R a))

def psi (g : G.sheaf.val T) (a : R.Y.val T) : S.Iso (R.pr2 (move R g a)) (R.pr2 a) :=
  arrow R _ _

lemma psiE (g : G.sheaf.val T) (a : R.Y.val T) :
    (F.map (psi R g a)).toFun (C.id T) (base R (move R g a)) =
      (F.obj (R.pr2 a)).torsor.smul g (base R a) := arrowE R _ _

lemma tagG (y : S.Obj T) (g : G.sheaf.val T) (p : Pt (F.obj y)) :
    tag R y ((F.obj y).torsor.smul g p) = move R g (tag R y p) := by
  symm
  apply tagMap R (arrow R y p)
  rw [(F.map _).equivariant, arrowE]

def D (F : StackMorphism S X) (f : C.Hom U T) (y : S.Obj T)
    (p : (F.obj y).torsor.slice.val f) : Pt (F.obj (S.pull f y)) :=
  (F.pullCompat f y).toFun (C.id U) (Eq.ndrec p (C.comp_id f).symm)

lemma Dnat (f : C.Hom U T) {y z : S.Obj T} (u : S.Iso y z)
    (p : (F.obj y).torsor.slice.val f) :
    (F.map (S.pullMap f u)).toFun (C.id U) (D F f y p) =
      D F f z ((F.map u).toFun f p) := by
  unfold D
  have aux {w : C.Hom U T} (e : f = w) :
      (F.map u).toFun w (Eq.ndrec p e) = Eq.ndrec ((F.map u).toFun f p) e := by
    cases e; rfl
  rw [← aux]
  exact congrArg (fun t => t.toFun (C.id U) (Eq.ndrec p (C.comp_id f).symm))
    (F.pullCompat_nat f u)

lemma DG (f : C.Hom U T) (y : S.Obj T) (g : G.sheaf.val U)
    (p : (F.obj y).torsor.slice.val f) :
    D F f y ((F.obj y).torsor.smul g p) =
      (F.obj (S.pull f y)).torsor.smul g (D F f y p) := by
  have aux {w : C.Hom U T} (e : f = w) :
      Eq.ndrec ((F.obj y).torsor.smul g p) e = (F.obj y).torsor.smul g (Eq.ndrec p e) := by
    cases e; rfl
  unfold D
  rw [aux]; exact (F.pullCompat f y).equivariant _ _ _

lemma DC (g : C.Hom U T) (f : C.Hom V U) (y : S.Obj T)
    (p : (F.obj y).torsor.slice.val (C.comp g f)) :
    (F.map (S.pullComp g f y)).toFun (C.id V) (D F (C.comp g f) y p) =
      D F f (S.pull g y) ((F.pullCompat g y).toFun f p) := by
  unfold D
  rw [F.pullCompat_comp]
  have aux {w : C.Hom V U} (e : f = w) (q : (F.obj y).torsor.slice.val (C.comp g w))
      (h : HEq q p) : (F.pullCompat g y).toFun w q =
        Eq.ndrec ((F.pullCompat g y).toFun f p) e := by
    cases e; cases eq_of_heq h; rfl
  rw [aux (C.comp_id f).symm _ ((nd _ _).trans (nd _ _))]

def label (y : S.Obj T) (f : C.Hom U T) (p : (F.obj y).torsor.slice.val f) :=
  tag R (S.pull f y) (D F f y p)

lemma labEta (a : R.Y.val T) (f : C.Hom U T) :
    label R (R.pr2 a) f ((R.eta a).toFun f G.one) = R.Y.res f a := by
  unfold label
  let u := R.pr2_res f a
  refine (tagMap R u (q := base R (R.Y.res f a)) ?_).trans
    (identify R (S.isoId _) (by rw [F.map_id]; rfl))
  have aux {w : C.Hom U T} (e : f = w) :
      Eq.ndrec ((R.eta a).toFun f G.one) e = (R.eta a).toFun w G.one := by cases e; rfl
  unfold D
  rw [aux]
  exact R.eta_res f a (C.id U) G.one

lemma labMap (f : C.Hom U T) {y z : S.Obj T} (u : S.Iso y z)
    (p : (F.obj y).torsor.slice.val f) :
    label R z f ((F.map u).toFun f p) = label R y f p :=
  (tagMap R _ (Dnat f u p)).symm

lemma labRes (y : S.Obj T) (f : C.Hom U T) (p : (F.obj y).torsor.slice.val f) (h : C.Hom V U) :
    label R y (C.comp f h) ((F.obj y).torsor.slice.res h p) =
      R.Y.res h (label R y f p) := by
  refine (tagMap R _ (DC f h y _)).trans ?_
  let a := label R y f p
  let u : S.Iso (R.pr2 a) (S.pull f y) := arrow R _ _
  suffices (F.pullCompat f y).toFun h ((F.obj y).torsor.slice.res h p) =
      (F.map u).toFun h ((R.eta a).toFun h G.one) by
    rw [this]
    exact (labMap R h u _).trans (labEta R a h)
  let r : Pt (pullQuotientObj f (F.obj y)) := Eq.ndrec p (C.comp_id f).symm
  have aux (w : C.Hom U T) (q : (F.obj y).torsor.slice.val w) (d : w = f)
      (k : HEq q p) : HEq ((F.obj y).torsor.slice.res h q) ((F.obj y).torsor.slice.res h p) := by
    cases d; cases eq_of_heq k; rfl
  have b : HEq ((pullQuotientObj f (F.obj y)).torsor.slice.res h r)
      ((F.obj y).torsor.slice.res h p) :=
    (nd _ (C.comp_assoc f (C.id U) h)).trans (aux _ r (C.comp_id f) (nd _ _))
  have c := (F.pullCompat f y).natural (C.id U) h r
  change _ = (F.obj (S.pull f y)).torsor.slice.res h (D F f y p) at c
  rw [← show (F.map u).toFun (C.id U) (base R a) = D F f y p from arrowE R _ _,
    ← (F.map u).natural] at c
  unfold base at c
  erw [← (R.eta a).natural] at c
  change _ = (F.map u).toFun _ ((R.eta a).toFun _ (G.sheaf.res h G.one)) at c
  erw [G.res_one] at c
  have finish {l : C.Hom V U} (t : (F.obj y).torsor.slice.val (C.comp f l))
      (d : l = h) (b' : HEq t ((F.obj y).torsor.slice.res h p))
      (c' : (F.pullCompat f y).toFun l t = (F.map u).toFun l ((R.eta a).toFun l G.one)) :
      (F.pullCompat f y).toFun h ((F.obj y).torsor.slice.res h p) =
      (F.map u).toFun h ((R.eta a).toFun h G.one) := by
    cases d; cases eq_of_heq b'; exact c'
  exact finish _ (C.id_comp h) b c

lemma labG (y : S.Obj T) (f : C.Hom U T) (g : G.sheaf.val U)
    (p : (F.obj y).torsor.slice.val f) :
    label R y f ((F.obj y).torsor.smul g p) = move R g (label R y f p) := by
  unfold label; rw [DG, tagG]

lemma labId (y : S.Obj T) (p : Pt (F.obj y)) : label R y (C.id T) p = tag R y p := by
  exact (congrArg (label R y (C.id T)) (arrowE R y p).symm).trans
    ((labMap R _ (arrow R y p) _).trans ((labEta R _ _).trans (R.Y.res_id _)))

def act : GAction G R.Y where
  smul := move R
  one_smul a := by
    unfold move; rw [GTorsor.one_smul]
    exact identify R (S.isoId _) (by rw [F.map_id]; rfl)
  mul_smul g k a := by
    change tag R _ _ = _
    rw [GTorsor.mul_smul,tagG]; rfl
  res_smul {A B} f g a := by
    have d := labRes R (R.pr2 a) (C.id B)
      ((F.obj (R.pr2 a)).torsor.smul g (base R a)) f
    rw [labId,GTorsor.res_smul,labG,labRes,labId] at d
    rw [show tag R (R.pr2 a) (base R a) = a from
      identify R (S.isoId _) (by rw [F.map_id]; rfl)] at d
    exact d.symm

def Y := GSheaf.mk R.Y (act R)

def obj (y : S.Obj T) : QuotientObj (Y R) T :=
  ⟨(F.obj y).torsor, ⟨label R y,fun f h p => labRes R y f p h,labG R y⟩⟩

def map {y z : S.Obj T} (u : S.Iso y z) : QuotientIso (obj R y) (obj R z) :=
  ⟨(F.map u).toFun,(F.map u).natural,(F.map u).equivariant,fun v => labMap R v u⟩

def pc (f : C.Hom U T) (y : S.Obj T) :
    QuotientIso (pullQuotientObj f (obj R y)) (obj R (S.pull f y)) :=
  ⟨(F.pullCompat f y).toFun,(F.pullCompat f y).natural,(F.pullCompat f y).equivariant,
    fun v p => (tagMap R _ (DC f v y p)).symm⟩

def functor : StackMorphism S (Y R) where
  obj := obj R
  map := map R
  map_id y := extQ fun v p => congrArg (fun u => u.toFun v p) (F.map_id y)
  map_comp u w := extQ fun v p => congrArg (fun t => t.toFun v p) (F.map_comp u w)
  pullCompat := pc R
  pullCompat_nat {_ _} f {_ _} u := extQ fun v p => congrArg (fun t => t.toFun v p) (F.pullCompat_nat f u)
  pullCompat_comp {_ _ _} g f y {_} v p := F.pullCompat_comp g f y v p

def eta (a : R.Y.val T) : QuotientIso (quotientMap (Y R) a) (obj R (R.pr2 a)) where
  toFun := (R.eta a).toFun
  natural := (R.eta a).natural
  equivariant := (R.eta a).equivariant
  compat_map v g := by
    change label R (R.pr2 a) v ((R.eta a).toFun v g) = move R g (R.Y.res v a)
    have h : (R.eta a).toFun v g =
        (F.obj (R.pr2 a)).torsor.smul g ((R.eta a).toFun v G.one) := by
      exact (congrArg (fun k : G.sheaf.val _ => (R.eta a).toFun v k)
        (G.mul_one g).symm).trans ((R.eta a).equivariant v g G.one)
    erw [h, labG, labEta]

lemma comparePsi {a b : R.Y.val T} (g : G.sheaf.val T) (u : S.Iso (R.pr2 a) (R.pr2 b))
    (h : (F.map u).toFun (C.id T) (base R a) = (F.obj (R.pr2 b)).torsor.smul g (base R b)) :
    SelfFiberProd.mk (move R g b) b (psi R g b) = SelfFiberProd.mk a b u := by
  have e : move R g b = a := identify R u h
  have aux {c : R.Y.val T} (d : c = a) (w : S.Iso (R.pr2 c) (R.pr2 b))
      (hw : (F.map w).toFun (C.id T) (base R c) = (F.obj (R.pr2 b)).torsor.smul g (base R b)) :
      SelfFiberProd.mk c b w = SelfFiberProd.mk a b u := by
    cases d; rw [rigid R w u _ (hw.trans h.symm)]
  exact aux e _ (psiE R g b)

def diff (s : SelfFiberProd R T) :=
  ((F.obj (R.pr2 s.y2)).torsor.trans (base R s.y2)
    ((F.map s.iso).toFun (C.id T) (base R s.y1))).val

lemma diffE (g : G.sheaf.val T) (a : R.Y.val T) :
    diff R ⟨move R g a,a,psi R g a⟩ = g :=
  (F.obj (R.pr2 a)).torsor.free _ _ _ (((F.obj (R.pr2 a)).torsor.trans (base R a)
    ((F.map (psi R g a)).toFun (C.id T) (base R (move R g a)))).property.trans (psiE R g a))

lemma faithful {y z : S.Obj T} (u w : S.Iso y z)
    (h : (functor R).map u = (functor R).map w) : u = w := by
  obtain ⟨B,hB⟩ := (F.obj y).torsor.loc_nonempty
  apply S.iso_sep B
  intro i
  obtain ⟨p⟩ := hB i
  apply rigid R _ _ (D F (C.mor B i) y p)
  rw [Dnat,Dnat,show (F.map u).toFun (C.mor B i) p = (F.map w).toFun _ p from
    congrArg (fun t => t.toFun (C.mor B i) p) h]

lemma pointed {y z : S.Obj T} (u : QuotientIso ((functor R).obj y) ((functor R).obj z))
    (p : Pt ((functor R).obj y)) : ∃ w : S.Iso y z, (functor R).map w = u := by
  have e : label R z (C.id T) (u.toFun (C.id T) p) = label R y (C.id T) p :=
    u.compat_map _ _
  erw [labId,labId] at e
  obtain ⟨w,hw⟩ := matchPt R e.symm
  exact ⟨w,qpoint _ _ p hw⟩

lemma resH (a : QuotientObj X T) {v w : C.Hom U T} (d : v = w)
    {p : a.torsor.slice.val v} {q : a.torsor.slice.val w} (e : HEq p q) (h : C.Hom V U) :
    HEq (a.torsor.slice.res h p) (a.torsor.slice.res h q) := by
  cases d; cases eq_of_heq e; rfl

lemma isoH {a b : QuotientObj X T} (u : QuotientIso a b) {v w : C.Hom U T}
    (d : v = w) {p : a.torsor.slice.val v} {q : a.torsor.slice.val w} (e : HEq p q) :
    HEq (u.toFun v p) (u.toFun w q) := by cases d; cases eq_of_heq e; rfl

abbrev pullQ {X : GSheaf G} (f : C.Hom U T) (q : QuotientObj X T) :=
  pullQuotientObj f q

lemma pullRes (q : QuotientObj X T) (f : C.Hom U T) (v : C.Hom V U)
    (p : (pullQ f q).torsor.slice.val v) (h : C.Hom W V) :
    HEq ((pullQ f q).torsor.slice.res h p) (q.torsor.slice.res h p) :=
  nd _ (C.comp_assoc f v h)

lemma mulCast (q : QuotientObj X T) {v w : C.Hom U T} (d : v = w)
    (g : G.sheaf.val U) (p : q.torsor.slice.val v) :
    Eq.ndrec (q.torsor.smul g p) d = q.torsor.smul g (Eq.ndrec p d) := by cases d; rfl

def assocQ (q : QuotientObj X T) (g : C.Hom U T) (f : C.Hom V U) :
    QuotientIso (pullQ f (pullQ g q)) (pullQ (C.comp g f) q) where
  toFun v p := Eq.ndrec (motive := q.torsor.slice.val) p (C.comp_assoc g f v).symm
  natural v h p := by
    apply eq_of_heq
    refine (nd _ _).trans ((pullRes _ _ _ _ _).trans ((pullRes _ _ _ _ _).trans ?_))
    exact (resH q (C.comp_assoc g f v).symm (nd _ _).symm h).trans (pullRes _ _ _ _ _).symm
  equivariant v k p := mulCast q _ k p
  compat_map v p := dep (fun l => q.map.toFun l) (C.comp_assoc g f v) (nd _ _)

def unitQ (q : QuotientObj X T) : QuotientIso q (pullQ (C.id T) q) where
  toFun v p := Eq.ndrec (motive := q.torsor.slice.val) p (C.id_comp v).symm
  natural v h p := by
    apply eq_of_heq
    exact (nd _ _).trans ((resH q (C.id_comp v).symm (nd _ _).symm h).trans
      (pullRes _ _ _ _ _).symm)
  equivariant v k p := mulCast q _ k p
  compat_map v p := dep (fun l => q.map.toFun l) (C.id_comp v) (nd _ _)

variable {H : StackMorphism S X} {q : QuotientObj X T} {f f' f'' : C.Hom U T}
  {x y z : S.Obj U}

abbrev Chart (H : StackMorphism S X) (q : QuotientObj X T) (f : C.Hom U T) (x : S.Obj U) :=
  QuotientIso (H.obj x) (pullQ f q)

def down (A : Chart H q f x) (h : C.Hom V U) : Chart H q (C.comp f h) (S.pull h x) :=
  (assocQ q f h).comp ((pullQuotientIso h A).comp (rev (H.pullCompat h x)))

lemma downE (A : Chart H q f x) (h : C.Hom V U) (v : C.Hom W V)
    (p : (H.obj x).torsor.slice.val (C.comp h v)) :
    HEq ((down A h).toFun v ((H.pullCompat h x).toFun v p)) (A.toFun (C.comp h v) p) := by
  have d := inj (H.pullCompat h x) (back (H.pullCompat h x) v ((H.pullCompat h x).toFun v p))
  change HEq (Eq.ndrec (motive := q.torsor.slice.val)
    (A.toFun _ ((rev (H.pullCompat h x)).toFun v ((H.pullCompat h x).toFun v p)))
    (C.comp_assoc f h v).symm) _
  rw [d]; exact nd _ _

def Rel (A : Chart H q f x) (B : Chart H q f' y) (u : S.Iso x y) :=
  ∀ {V} (v : C.Hom V U) (p : (H.obj x).torsor.slice.val v),
    HEq (B.toFun v ((H.map u).toFun v p)) (A.toFun v p)

variable {A : Chart H q f x} {B : Chart H q f' y} {L : Chart H q f'' z}

lemma chain {u : S.Iso x y} {w : S.Iso y z} (b : Rel B L w) (a : Rel A B u) :
    Rel A L (S.isoComp w u) := by
  intro V v p
  rw [mc]
  exact (b v _).trans (a v p)

lemma flipR {u : S.Iso x y} (a : Rel A B u) : Rel B A (S.isoInv u) := by
  intro V v p
  have d := a v ((H.map (S.isoInv u)).toFun v p)
  rw [mi] at d
  exact d.symm

lemma restrictR {u : S.Iso x y} (a : Rel A B u) (h : C.Hom V U) :
    Rel (down A h) (down B h) (S.pullMap h u) := by
  intro W v p
  obtain ⟨r,rfl⟩ := sur (H.pullCompat h x) v p
  have e : (H.map (S.pullMap h u)).toFun v ((H.pullCompat h x).toFun v r) =
      (H.pullCompat h y).toFun v ((H.map u).toFun (C.comp h v) r) :=
    congrArg (fun t => t.toFun v r) (H.pullCompat_nat h u)
  rw [e]
  exact (downE B h v _).trans ((a _ r).trans (downE A h v r).symm)

lemma doubleR (A : Chart H q f x) (g : C.Hom V U) (h : C.Hom W V) :
    Rel (down A (C.comp g h)) (down (down A g) h) (S.pullComp g h x) := by
  intro Z v p
  obtain ⟨r,rfl⟩ := sur (H.pullCompat (C.comp g h) x) v p
  rw [H.pullCompat_comp g h x v r]
  exact (downE (down A g) h v _).trans ((downE A g _ _).trans
    ((isoH A (C.comp_assoc g h v).symm (nd _ _)).trans (downE A _ v r).symm))

lemma bridge (A : Chart H q f x) {V' : C.Obj} (g : C.Hom V U) (h : C.Hom W V)
    (k : C.Hom V' U) (l : C.Hom W V') (d : C.comp g h = C.comp k l) :
    Rel (down (down A g) h) (down (down A k) l)
      (S.isoComp (S.pullComp k l x)
        (S.isoComp (d ▸ S.isoId (S.pull (C.comp g h) x)) (S.isoInv (S.pullComp g h x)))) := by
  apply chain (doubleR A k l)
  refine chain ?_ (flipR (doubleR A g h))
  generalize C.comp k l = t at d ⊢
  cases d
  intro Z v p
  rw [H.map_id]; rfl

lemma relEq {u w : S.Iso x y} (a : Rel A B u) (b : Rel A B w) :
    H.map u = H.map w := by
  apply extQ
  intro V v p
  exact inj B (eq_of_heq ((a v p).trans (b v p).symm))

lemma realize {q : QuotientObj (Y R) T} (A : Chart (functor R) q f x) (B : Chart (functor R) q f' y)
    (d : f = f') (p : Pt (pullQ f q)) :
    ∃ u : S.Iso x y, Rel A B u := by
  cases d
  obtain ⟨u,hu⟩ := pointed R ((rev B).comp A) ((rev A).toFun (C.id _) p)
  refine ⟨u,?_⟩
  intro V v r
  rw [hu]
  exact heq_of_eq (back B _ _)

lemma sepQ {a b : QuotientObj X T} (D : C.Cover T) (l r : QuotientIso a b)
    (h : ∀ i, pullQuotientIso (C.mor D i) l = pullQuotientIso (C.mor D i) r) :
    l = r := by
  apply extQ
  intro U v p
  apply b.torsor.slice.sep v (C.pbCover v D)
  intro i
  rw [← l.natural,← r.natural]
  have aux {Z} {w w' : C.Hom Z T} (d : w = w') (z : a.torsor.slice.val w)
      (e : ∀ t, l.toFun w' t = r.toFun w' t) : l.toFun w z = r.toFun w z := by
    cases d; exact e z
  exact aux (C.pbComm v D i) _ fun t =>
    congrArg (fun u => u.toFun (C.pbMor v D i) t) (h (C.pbIdx v D i))

lemma full {y z : S.Obj T} (u : QuotientIso ((functor R).obj y) ((functor R).obj z)) :
    ∃ w : S.Iso y z, (functor R).map w = u := by
  let H := functor R
  let q := H.obj z
  let A : Chart H q (C.id T) y := (unitQ q).comp u
  let B : Chart H q (C.id T) z := unitQ q
  obtain ⟨D,hD⟩ := (pullQ (C.id T) q).torsor.loc_nonempty
  have loc (i : C.Idx D) : ∃ t, Rel (down A (C.mor D i)) (down B (C.mor D i)) t := by
    obtain ⟨p⟩ := hD i
    exact realize R (down A (C.mor D i)) (down B (C.mor D i)) rfl
      (Eq.ndrec (motive := q.torsor.slice.val) p (C.comp_id _).symm)
  let a := fun i => Classical.choose (loc i)
  have ha (i : C.Idx D) : Rel (down A (C.mor D i)) (down B (C.mor D i)) (a i) :=
    Classical.choose_spec (loc i)
  have glue := S.iso_glue D (x := y) (y := z) a (by
    intro i j
    apply faithful R
    exact relEq (chain (bridge B _ _ _ _ (C.overlap_comm D i j)) (restrictR (ha i) _))
      (chain (restrictR (ha j) _) (bridge A _ _ _ _ (C.overlap_comm D i j))))
  obtain ⟨w,hw⟩ := glue
  refine ⟨w,sepQ D _ _ ?_⟩
  intro i
  have h : Rel (down A (C.mor D i)) (down B (C.mor D i)) (S.pullMap (C.mor D i) w) := hw i ▸ ha i
  apply extQ
  intro U v p
  have e := h v ((H.pullCompat (C.mor D i) y).toFun v p)
  have k : (H.map (S.pullMap (C.mor D i) w)).toFun v ((H.pullCompat (C.mor D i) y).toFun v p) =
      (H.pullCompat (C.mor D i) z).toFun v ((H.map w).toFun _ p) :=
    congrArg (fun t => t.toFun v p) (H.pullCompat_nat _ w)
  rw [k] at e
  exact inj B (eq_of_heq (((downE B _ v _).symm.trans e).trans (downE A _ v p)))

lemma twice (a : QuotientObj X T) {v : C.Hom U T} (p : a.torsor.slice.val v)
    {V'} (g : C.Hom V U) (h : C.Hom W V) (k : C.Hom V' U) (l : C.Hom W V')
    (d : C.comp g h = C.comp k l) :
    HEq (a.torsor.slice.res h (a.torsor.slice.res g p))
      (a.torsor.slice.res l (a.torsor.slice.res k p)) := by
  rw [← a.torsor.slice.res_comp, ← a.torsor.slice.res_comp]
  refine (nd _ _).trans (HEq.trans ?_ (nd _ _).symm)
  exact (Sigma.mk.inj (congrArg (fun t => Sigma.mk (C.comp v t)
    (a.torsor.slice.res t p)) d)).2

section Glue

variable {a b : QuotientObj X T} {B : C.Cover T}
  (L : ∀ i, QuotientIso (pullQ (C.mor B i) a) (pullQ (C.mor B i) b))

def Agree := ∀ i j {U} (k : C.Hom U (C.dom B i)) (l : C.Hom U (C.dom B j)),
  C.comp (C.mor B i) k = C.comp (C.mor B j) l →
  ∀ (p : (pullQ (C.mor B i) a).torsor.slice.val k)
    (r : (pullQ (C.mor B j) a).torsor.slice.val l),
    HEq p r → HEq ((L i).toFun k p) ((L j).toFun l r)

def Graph (v : C.Hom U T) (p : a.torsor.slice.val v) (r : b.torsor.slice.val v) :=
  ∃ (i : C.Idx B) (k : C.Hom U (C.dom B i)) (t : (pullQ (C.mor B i) a).torsor.slice.val k),
    v = C.comp (C.mor B i) k ∧ HEq p t ∧ HEq r ((L i).toFun k t)

lemma graphRes {v : C.Hom U T} {p : a.torsor.slice.val v} {r : b.torsor.slice.val v}
    (d : Graph L v p r) (h : C.Hom V U) :
    Graph L (C.comp v h) (a.torsor.slice.res h p) (b.torsor.slice.res h r) := by
  obtain ⟨i,k,t,e,d,c⟩ := d
  refine ⟨i, C.comp k h, (pullQ (C.mor B i) a).torsor.slice.res h t, ?_, ?_, ?_⟩
  · rw [e,C.comp_assoc]
  · exact (resH a e d h).trans (pullRes _ _ _ _ _).symm
  · rw [(L i).natural]
    exact (resH b e c h).trans (pullRes _ _ _ _ _).symm

lemma graphEq (hl : Agree L) {v w : C.Hom U T} {p : a.torsor.slice.val v}
    {r : b.torsor.slice.val v} {p' : a.torsor.slice.val w} {r' : b.torsor.slice.val w}
    (d : Graph L v p r) (c : Graph L w p' r') (e : v = w) (h : HEq p p') :
    HEq r r' := by
  obtain ⟨i,k,t,f,g,m⟩ := d
  obtain ⟨j,l,s,u,z,n⟩ := c
  exact m.trans ((hl i j k l (f.symm.trans (e.trans u)) t s
    (g.symm.trans (h.trans z))).trans n.symm)

def Good (v : C.Hom U T) (p : a.torsor.slice.val v) (r : b.torsor.slice.val v) :=
  ∃ D : C.Cover U, ∀ i, Graph L (C.comp v (C.mor D i))
    (a.torsor.slice.res (C.mor D i) p) (b.torsor.slice.res (C.mor D i) r)

lemma goodEx (hl : Agree L) (v : C.Hom U T) (p : a.torsor.slice.val v) :
    ∃ r, Good L v p r := by
  let D := C.pbCover v B
  have loc (i : C.Idx D) : ∃ r,
      Graph L (C.comp v (C.mor D i)) (a.torsor.slice.res (C.mor D i) p) r := by
    let e := C.pbComm v B i
    let t := Eq.ndrec (motive := a.torsor.slice.val) (a.torsor.slice.res (C.mor D i) p) e
    exact ⟨Eq.ndrec (motive := b.torsor.slice.val)
      ((L (C.pbIdx v B i)).toFun (C.pbMor v B i) t) e.symm, _, _, t, e, (nd _ _).symm, nd _ _⟩
  let s := fun i => Classical.choose (loc i)
  have hs (i : C.Idx D) : Graph L _ (a.torsor.slice.res (C.mor D i) p) (s i) :=
    Classical.choose_spec (loc i)
  obtain ⟨r,hr⟩ := b.torsor.slice.glue v D s (by
    intro i j
    apply eq_of_heq
    refine (nd _ _).trans (graphEq L hl (graphRes L (hs i) _) (graphRes L (hs j) _) ?_
      (twice a p _ _ _ _ (C.overlap_comm D i j)))
    rw [C.comp_assoc,C.comp_assoc,C.overlap_comm])
  exact ⟨r,D,fun i => by rw [hr]; exact hs i⟩

lemma goodEq (hl : Agree L) {v : C.Hom U T} {p : a.torsor.slice.val v}
    {r s : b.torsor.slice.val v} (d : Good L v p r) (c : Good L v p s) : r = s := by
  obtain ⟨D,hd⟩ := d
  obtain ⟨E,he⟩ := c
  apply b.torsor.slice.sep v D
  intro i
  let f := C.mor D i
  apply b.torsor.slice.sep _ (C.pbCover f E)
  intro j
  have e := C.pbComm f E j
  apply eq_of_heq
  refine (graphEq L hl (graphRes L (hd i) _) (graphRes L (he (C.pbIdx f E j)) _) ?_
    (twice a p _ _ _ _ e)).trans (twice b s _ _ _ _ e).symm
  rw [C.comp_assoc,C.comp_assoc]; exact congrArg (C.comp v) e

def glueQ (hl : Agree L) : QuotientIso a b where
  toFun v p := Classical.choose (goodEx L hl v p)
  natural v h p := by
    refine goodEq L hl (Classical.choose_spec (goodEx L hl _ _)) ?_
    obtain ⟨D,hd⟩ := Classical.choose_spec (goodEx L hl v p)
    refine ⟨C.pbCover h D,fun i => ?_⟩
    have e := C.pbComm h D i
    obtain ⟨j,k,t,d,u,w⟩ := graphRes L (hd (C.pbIdx h D i)) (C.pbMor h D i)
    refine ⟨j,k,t,?_,(twice a p _ _ _ _ e).trans u,(twice b _ _ _ _ _ e).trans w⟩
    rw [C.comp_assoc]; rw [C.comp_assoc] at d
    exact (congrArg (C.comp v) e).trans d
  equivariant v g p := by
    refine goodEq L hl (Classical.choose_spec (goodEx L hl _ _)) ?_
    obtain ⟨D,hd⟩ := Classical.choose_spec (goodEx L hl v p)
    refine ⟨D,fun i => ?_⟩
    rw [a.torsor.res_smul,b.torsor.res_smul]
    obtain ⟨j,k,t,d,u,w⟩ := hd i
    have aux (q : QuotientObj X _) {v w : C.Hom (C.dom D i) T}
        (e : v = w) {s : q.torsor.slice.val v} {r : q.torsor.slice.val w} (c : HEq s r) :
        HEq (q.torsor.smul (G.sheaf.res (C.mor D i) g) s)
          (q.torsor.smul (G.sheaf.res (C.mor D i) g) r) := by cases e; cases eq_of_heq c; rfl
    refine ⟨j,k,(pullQ (C.mor B j) a).torsor.smul (G.sheaf.res (C.mor D i) g) t,
      d,aux a d u,?_⟩
    rw [(L j).equivariant]; exact aux b d w
  compat_map v p := by
    obtain ⟨D,hd⟩ := Classical.choose_spec (goodEx L hl v p)
    apply X.sheaf.sep D
    intro i
    rw [← b.map.natural,← a.map.natural]
    obtain ⟨j,k,t,d,u,w⟩ := hd i
    exact (dep (fun l => b.map.toFun l) d w).trans
      (((L j).compat_map k t).trans (dep (fun l => a.map.toFun l) d u).symm)

lemma overlapAgree
    (hl : ∀ i j {V} (h : C.Hom V (C.overlap B i j))
      (p : a.torsor.slice.val (C.comp (C.mor B i) (C.comp (C.p1 B i j) h)))
      (r : a.torsor.slice.val (C.comp (C.mor B j) (C.comp (C.p2 B i j) h))),
      HEq p r → HEq ((L i).toFun (C.comp (C.p1 B i j) h) p)
        ((L j).toFun (C.comp (C.p2 B i j) h) r)) : Agree L := by
  intro i j U k l d p r e
  have aux (h : C.Hom U (C.overlap B i j)) {u : C.Hom U (C.dom B i)}
      {w : C.Hom U (C.dom B j)} (du : C.comp (C.p1 B i j) h = u)
      (dw : C.comp (C.p2 B i j) h = w)
      (s : (pullQ (C.mor B i) a).torsor.slice.val u)
      (t : (pullQ (C.mor B j) a).torsor.slice.val w) (c : HEq s t) :
      HEq ((L i).toFun u s) ((L j).toFun w t) := by
    cases du; cases dw; exact hl i j h s t c
  exact aux _ (C.overlapUniv_p1 B i j k l d) (C.overlapUniv_p2 B i j k l d) p r e

end Glue

def patch {t : S.Obj T} (A : Chart H q f x) (u : S.Iso (S.pull f t) x) :
    QuotientIso (pullQ f (H.obj t)) (pullQ f q) :=
  A.comp ((H.map u).comp (H.pullCompat f t))

def enter (H : StackMorphism S X) (t : S.Obj T) (f : C.Hom U T) (g : C.Hom V U)
    (h : C.Hom W V) (p : (H.obj t).torsor.slice.val (C.comp f (C.comp g h))) :=
  (H.pullCompat g (S.pull f t)).toFun h ((H.pullCompat f t).toFun (C.comp g h) p)

lemma enterE (H : StackMorphism S X) (t : S.Obj T) (f : C.Hom U T) (g : C.Hom V U)
    (h : C.Hom W V) (p : (H.obj t).torsor.slice.val (C.comp f (C.comp g h))) :
    HEq ((down (down (H := H) (x := t) (unitQ (H.obj t)) f) g).toFun h
      (enter H t f g h p)) p :=
  (downE _ g h _).trans ((downE _ f _ p).trans (nd _ (C.id_comp _).symm))

lemma patchE {t : S.Obj T} (A : Chart H q f x) (u : S.Iso (S.pull f t) x)
    (g : C.Hom V U) (h : C.Hom W V)
    (p : (H.obj t).torsor.slice.val (C.comp f (C.comp g h))) :
    HEq ((down A g).toFun h ((H.map (S.pullMap g u)).toFun h (enter H t f g h p)))
      ((patch A u).toFun (C.comp g h) p) := by
  let r := (H.pullCompat f t).toFun (C.comp g h) p
  have e : (H.map (S.pullMap g u)).toFun h (enter H t f g h p) =
      (H.pullCompat g x).toFun h ((H.map u).toFun (C.comp g h) r) :=
    congrArg (fun w => w.toFun h r) (H.pullCompat_nat g u)
  rw [e]; exact downE A g h _

lemma descend {B : C.Cover T} (t : S.Obj T) (y : ∀ i, S.Obj (C.dom B i))
    (A : ∀ i, Chart H q (C.mor B i) (y i)) (u : ∀ i, S.Iso (S.pull (C.mor B i) t) (y i))
    (w : ∀ i j, S.Iso (S.pull (C.p1 B i j) (y i)) (S.pull (C.p2 B i j) (y j)))
    (hw : ∀ i j, Rel (down (A i) (C.p1 B i j)) (down (A j) (C.p2 B i j)) (w i j))
    (d : ∀ i j, S.isoComp (w i j) (S.pullMap (C.p1 B i j) (u i)) =
      S.isoComp (S.pullMap (C.p2 B i j) (u j))
        (S.isoComp (S.pullComp (C.mor B j) (C.p2 B i j) t)
          (S.isoComp (C.overlap_comm B i j ▸ S.isoId (S.pull (C.comp (C.mor B i) (C.p1 B i j)) t))
            (S.isoInv (S.pullComp (C.mor B i) (C.p1 B i j) t))))) :
    Nonempty (QuotientIso (H.obj t) q) := by
  refine ⟨glueQ (fun i => patch (A i) (u i)) (overlapAgree _ ?_)⟩
  intro i j W h p r e
  let l := enter H t (C.mor B i) (C.p1 B i j) h p
  let m := enter H t (C.mor B j) (C.p2 B i j) h r
  let ov := S.isoComp (S.pullComp (C.mor B j) (C.p2 B i j) t)
    (S.isoComp (C.overlap_comm B i j ▸ S.isoId (S.pull (C.comp (C.mor B i) (C.p1 B i j)) t))
      (S.isoInv (S.pullComp (C.mor B i) (C.p1 B i j) t)))
  have o : (H.map ov).toFun h l = m := by
    apply inj (down (down (H := H) (x := t) (unitQ (H.obj t)) (C.mor B j)) (C.p2 B i j))
    exact eq_of_heq ((bridge (H := H) (x := t) (unitQ (H.obj t)) _ _ _ _
      (C.overlap_comm B i j) h l).trans ((enterE H t _ _ h p).trans
        (e.trans (enterE H t _ _ h r).symm)))
  have c := hw i j h ((H.map (S.pullMap (C.p1 B i j) (u i))).toFun h l)
  rw [← mc,d,mc] at c
  unfold ov at o
  rw [o] at c
  exact (patchE (A i) (u i) _ h p).symm.trans (c.symm.trans (patchE (A j) (u j) _ h r))

lemma ess (q : QuotientObj (Y R) T) :
    ∃ t : S.Obj T, Nonempty (QuotientIso ((functor R).obj t) q) := by
  obtain ⟨B,hB⟩ := q.torsor.loc_nonempty
  let P := fun i => pullQ (C.mor B i) q
  let p : ∀ i, Pt (P i) := fun i => Eq.ndrec (motive := q.torsor.slice.val)
    (Classical.choice (hB i)) (C.comp_id _).symm
  let y := fun i => R.pr2 ((P i).map.toFun (C.id _) (p i))
  let A : ∀ i, Chart (functor R) q (C.mor B i) (y i) :=
    fun i => (trivialize (P i) (p i)).comp (rev (eta R _))
  have loc (i j : C.Idx B) : ∃ w, Rel (down (A i) (C.p1 B i j)) (down (A j) (C.p2 B i j)) w :=
    realize R _ _ (C.overlap_comm B i j) (Eq.ndrec (motive := q.torsor.slice.val)
      (q.torsor.slice.res (C.p1 B i j) (Classical.choice (hB i))) (C.comp_id _).symm)
  let w := fun i j => Classical.choose (loc i j)
  have hw (i j : C.Idx B) :
      Rel (down (A i) (C.p1 B i j)) (down (A j) (C.p2 B i j)) (w i j) :=
    Classical.choose_spec (loc i j)
  obtain ⟨t,u,d⟩ := S.obj_descent B y w (by
    intro i j k
    apply faithful R
    exact relEq
      (chain (bridge (A k) _ _ _ _ (C.triple_3 B i j k))
        (chain (restrictR (hw j k) _)
          (chain (bridge (A j) _ _ _ _ (C.triple_2 B i j k)) (restrictR (hw i j) _))))
      (chain (restrictR (hw i k) _) (bridge (A i) _ _ _ _ (C.triple_1 B i j k))))
  exact ⟨t,descend t y A u w hw d⟩

lemma transportPsi {a b : R.Y.val T} (g : G.sheaf.val T) (e : a = move R g b)
    (u : S.Iso (R.pr2 a) (R.pr2 b))
    (h : (F.map u).toFun (C.id T) (base R a) = (F.obj (R.pr2 b)).torsor.smul g (base R b)) :
    psi R g b = e ▸ u := by
  subst a
  exact rigid R _ _ _ ((psiE R g b).trans h.symm)

lemma labX (y : S.Obj T) (f : C.Hom U T) (p : (F.obj y).torsor.slice.val f) :
    R.pr1.app (label R y f p) = (F.obj y).map.toFun f p := by
  refine (liftP R (S.pull f y) (D F f y p)).pr1_eq.trans ?_
  refine ((F.pullCompat f y).compat_map (C.id U) (Eq.ndrec p (C.comp_id f).symm)).trans ?_
  exact dep (fun l => (F.obj y).map.toFun l) (C.comp_id f) (nd _ _)

def two : Stack ptSite where
  Obj _ := Bool
  Iso a b := PLift (a = b)
  isoId _ := ⟨rfl⟩
  isoComp u v := ⟨v.down.trans u.down⟩
  isoInv u := ⟨u.down.symm⟩
  isoId_comp _ := rfl
  isoComp_id _ := rfl
  isoComp_assoc _ _ _ := rfl
  isoInv_comp _ := rfl
  isoComp_inv _ := rfl
  pull _ a := a
  pullMap {_ _} _ {_ _} u := u
  pullMap_id _ _ := rfl
  pullMap_comp {_ _} _ {_ _ _} _ _ := rfl
  pullComp _ _ _ := ⟨rfl⟩
  iso_sep {_} _ {_ _} _ _ h := h ()
  iso_glue {_} _ {_ _} u _ := ⟨u (), fun _ => rfl⟩
  obj_descent _ y _ _ := ⟨y (), fun _ => ⟨rfl⟩, fun _ _ => rfl⟩

def reg (T : ptSite.Obj) : QuotientObj z2BaseSheaf T :=
  ⟨trivialTorsor z2GroupSheaf T, ⟨fun _ g => g, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

def toReg : StackMorphism two z2BaseSheaf where
  obj {T} _ := reg T
  map _ := QuotientIso.id _
  map_id _ := rfl
  map_comp _ _ := rfl
  pullCompat _ _ := ⟨fun _ g => g, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  pullCompat_nat {_ _} _ {_ _} _ := rfl
  pullCompat_comp {_ _ _} _ _ _ {_} _ _ := rfl

def pairs : Sheaf ptSite where
  val _ := Bool × Bool
  res _ a := a
  res_id _ := rfl
  res_comp _ _ _ := rfl
  sep _ _ _ h := h ()
  glue _ s _ := ⟨s (), fun _ => rfl⟩

def exampleR : RepFiberProd toReg where
  Y := pairs
  pr1 := ⟨fun a => a.1, fun _ _ => rfl⟩
  pr2 a := a.2
  pr2_res _ _ := ⟨rfl⟩
  eta a := ⟨fun _ g => xor g a.1, fun _ _ _ => rfl,
    fun _ g k => z2GroupSheaf.mul_assoc g k a.1, fun _ _ => rfl⟩
  eta_res {_ _} _ _ {_} _ _ := rfl
  lift pt := ⟨(pt.x,pt.y), ⟨rfl⟩, rfl, fun v g => (pt.iso.compat_map v g).symm⟩
  lift_unique_obj u e _ := Prod.ext e u.down
  lift_unique_iso _ _ := rfl

end
end BaseChange

open BaseChange

theorem OMA.solution : type_of% @OMA.S_mo_232426.main := by
  constructor
  · intro C G X S F R
    refine ⟨act R, psi R, functor R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T g a
      exact (liftP R (R.pr2 a) ((F.obj (R.pr2 a)).torsor.smul g (base R a))).pr1_eq.trans
        (((F.obj (R.pr2 a)).map.equivariant _ g _).trans (congrArg (X.act.smul g) (baseX R a)))
    · intro T a
      apply transportPsi R G.one ((act R).one_smul a).symm
      rw [F.map_id,GTorsor.one_smul]; rfl
    · intro T g k a
      apply transportPsi R (G.mul g k) ((act R).mul_smul g k a).symm
      change (F.map (S.isoComp (psi R k a) (psi R g (move R k a)))).toFun _
        (base R (move R g (move R k a))) = _
      rw [mc,psiE,QuotientIso.equivariant,psiE,GTorsor.mul_smul]
    · intro T
      constructor
      · intro g k a b e
        exact ⟨(diffE R g a).symm.trans ((congrArg (diff R) e).trans (diffE R k b)),
          congrArg SelfFiberProd.y2 e⟩
      · intro s
        obtain ⟨g,h⟩ := (F.obj (R.pr2 s.y2)).torsor.trans (base R s.y2)
          ((F.map s.iso).toFun (C.id T) (base R s.y1))
        exact ⟨g,comparePsi R g s.iso h.symm⟩
    · intro T y
      exact ⟨rfl,fun v p => labX R y v p⟩
    · intro T a
      exact ⟨eta R a⟩
    · exact fun u w => faithful R u w
    · exact fun u => full R u
    · exact fun q => ess R q
  · exact ⟨two,toReg,exampleR,(false,false),rfl,(true,false),rfl,⟨⟨rfl⟩⟩⟩
