import Mathlib.Init

/-!
# MO-135150: Where does the "hyper" go?

We formalize the exact mathematical mechanism explaining why Hollander's model structure on
presheaves of groupoids `P(C, Grpd)` requires only Čech descent (stacks), whereas the
Dugger–Hollander–Isaksen model structure on simplicial presheaves `P(C, sSet)` requires
descent with respect to all hypercovers:

1. Every cover `f : U → X` in a Grothendieck site with pullbacks induces a canonical Čech
   hypercover `cechHypercover S f` whose descent groupoid is isomorphic to the Čech descent
   groupoid `CechDesc G f`.
2. **Main Equivalence (Čech Descent ↔ Hypercover Descent for Groupoids)**:
   For any Grothendieck site `S` and any presheaf of groupoids `G : GrpdPresheaf S.C`,
   `G` satisfies Čech descent (`IsCechStack S G`) if and only if `G` satisfies descent for
   all hypercovers (`IsHyperStack S G`).
3. **2-Coskeletality of Groupoid Nerves**:
   For any groupoid `G`, every compatible 3-simplex boundary in the nerve `nerve G` admits a
   unique 3-simplex filler, showing why 1-truncatedness eliminates all higher (`n ≥ 3`)
   hypercover coherence data.
4. **Sharp Separation from `sSet`**:
   General simplicial sets fail 2-coskeletality: the simplicial 2-sphere boundary `∂Δ³`
   admits a compatible 3-simplex boundary with no 3-simplex filler, showing that the collapse
   of hypercovers to Čech covers genuinely relies on groupoids being 1-truncated.
-/

namespace OMA.S_mo_135150

/-- A small 1-category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Pullback of a cospan `f : U → X ← V : g` in a category `C`. -/
structure Pullback (C : Cat) {U V X : C.Obj} (f : C.Hom U X) (g : C.Hom V X) where
  P : C.Obj
  p1 : C.Hom P U
  p2 : C.Hom P V
  comm : C.comp f p1 = C.comp g p2
  lift : ∀ {T : C.Obj} (u : C.Hom T U) (v : C.Hom T V), C.comp f u = C.comp g v → C.Hom T P
  lift_p1 : ∀ {T : C.Obj} (u : C.Hom T U) (v : C.Hom T V) (h : C.comp f u = C.comp g v),
    C.comp p1 (lift u v h) = u
  lift_p2 : ∀ {T : C.Obj} (u : C.Hom T U) (v : C.Hom T V) (h : C.comp f u = C.comp g v),
    C.comp p2 (lift u v h) = v
  lift_uniq : ∀ {T : C.Obj} (u : C.Hom T U) (v : C.Hom T V) (h : C.comp f u = C.comp g v)
    (k : C.Hom T P), C.comp p1 k = u → C.comp p2 k = v → k = lift u v h

/-- A Grothendieck site with pullbacks, given by a coverage of covering morphisms closed under
identities, composition, and base change. -/
structure PullbackSite where
  C : Cat
  pb : ∀ {U V X : C.Obj} (f : C.Hom U X) (g : C.Hom V X), Pullback C f g
  isCover : ∀ {U X : C.Obj}, C.Hom U X → Prop
  id_cover : ∀ X : C.Obj, isCover (C.id X)
  comp_cover : ∀ {W U X : C.Obj} {g : C.Hom W U} {f : C.Hom U X},
    isCover g → isCover f → isCover (C.comp f g)
  base_change_cover : ∀ {U V X : C.Obj} (f : C.Hom U X) (g : C.Hom V X),
    isCover f → isCover (pb f g).p2

/-- A small groupoid. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y

/-- Transport a morphism in a groupoid along endpoint equalities. -/
def Grpd.castHom (G : Grpd) {a a' b b' : G.Obj} (ha : a = a') (hb : b = b')
    (f : G.Hom a b) : G.Hom a' b' := by
  subst ha; subst hb; exact f

/-- A functor between small groupoids. -/
structure GrpdFunctor (G H : Grpd) where
  obj : G.Obj → H.Obj
  map : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (obj x) (obj y)
  map_id : ∀ x : G.Obj, map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (g : G.Hom y z) (f : G.Hom x y),
    map (G.comp g f) = H.comp (map g) (map f)

/-- A groupoid functor is an equivalence iff it is faithful, full, and essentially surjective. -/
def IsGrpdEquiv {G H : Grpd} (F : GrpdFunctor G H) : Prop :=
  (∀ {x y : G.Obj} (a b : G.Hom x y), F.map a = F.map b → a = b) ∧
  (∀ {x y : G.Obj} (h : H.Hom (F.obj x) (F.obj y)), ∃ a : G.Hom x y, F.map a = h) ∧
  (∀ y : H.Obj, ∃ x : G.Obj, Nonempty (H.Hom (F.obj x) y))

/-- A strict presheaf of groupoids `C^op → Grpd` (an object of `P(C, Grpd)`). -/
structure GrpdPresheaf (C : Cat) where
  val : C.Obj → Grpd
  res : ∀ {U V : C.Obj}, C.Hom U V → GrpdFunctor (val V) (val U)
  res_id_obj : ∀ {X : C.Obj} (x : (val X).Obj), (res (C.id X)).obj x = x
  res_id_map : ∀ {X : C.Obj} {x y : (val X).Obj} (u : (val X).Hom x y),
    (val X).castHom (res_id_obj x) (res_id_obj y) ((res (C.id X)).map u) = u
  res_comp_obj : ∀ {W U V : C.Obj} (g : C.Hom W U) (f : C.Hom U V) (x : (val V).Obj),
    (res (C.comp f g)).obj x = (res g).obj ((res f).obj x)
  res_comp_map : ∀ {W U V : C.Obj} (g : C.Hom W U) (f : C.Hom U V)
    {x y : (val V).Obj} (u : (val V).Hom x y),
    (val W).castHom (res_comp_obj g f x) (res_comp_obj g f y) ((res (C.comp f g)).map u) =
      (res g).map ((res f).map u)



/-- A 2-truncated hypercover `U_2 ⇉ U_1 ⇉ U_0 → X` over `X` in a pullback site `S`. -/
structure Hypercover (S : PullbackSite) (X : S.C.Obj) where
  U0 : S.C.Obj
  U1 : S.C.Obj
  U2 : S.C.Obj
  aug : S.C.Hom U0 X
  aug_cover : S.isCover aug
  d0 : S.C.Hom U1 U0
  d1 : S.C.Hom U1 U0
  aug_comm : S.C.comp aug d0 = S.C.comp aug d1
  s0 : S.C.Hom U0 U1
  d0_s0 : S.C.comp d0 s0 = S.C.id U0
  d1_s0 : S.C.comp d1 s0 = S.C.id U0
  pair_cover : S.isCover ((S.pb aug aug).lift d0 d1 aug_comm)
  δ0 : S.C.Hom U2 U1
  δ1 : S.C.Hom U2 U1
  δ2 : S.C.Hom U2 U1
  face01 : S.C.comp d0 δ0 = S.C.comp d0 δ1
  face12 : S.C.comp d1 δ1 = S.C.comp d1 δ2
  face20 : S.C.comp d0 δ2 = S.C.comp d1 δ0
  level2 : ∀ {T : S.C.Obj} (u0 u1 u2 : S.C.Hom T U1),
    S.C.comp d0 u0 = S.C.comp d0 u1 →
    S.C.comp d1 u1 = S.C.comp d1 u2 →
    S.C.comp d0 u2 = S.C.comp d1 u0 →
    ∃ (W : S.C.Obj) (w : S.C.Hom W T) (h : S.C.Hom W U2),
      S.isCover w ∧
      S.C.comp δ0 h = S.C.comp u0 w ∧
      S.C.comp δ1 h = S.C.comp u1 w ∧
      S.C.comp δ2 h = S.C.comp u2 w

/-- Objects of the descent groupoid `Desc(G, H)` for a hypercover `H` over `X`. -/
structure HyperDescObj {S : PullbackSite} {X : S.C.Obj}
    (G : GrpdPresheaf S.C) (H : Hypercover S X) where
  obj : (G.val H.U0).Obj
  phi : (G.val H.U1).Hom ((G.res H.d1).obj obj) ((G.res H.d0).obj obj)
  cocycle :
    (G.val H.U2).castHom ((G.res_comp_obj H.δ1 H.d1 obj).symm.trans ((congrArg (fun k => (G.res k).obj obj) H.face12).trans (G.res_comp_obj H.δ2 H.d1 obj))) ((G.res_comp_obj H.δ1 H.d0 obj).symm.trans ((congrArg (fun k => (G.res k).obj obj) H.face01.symm).trans (G.res_comp_obj H.δ0 H.d0 obj)))
      ((G.res H.δ1).map phi) =
    (G.val H.U2).comp
      ((G.res H.δ0).map phi)
      ((G.val H.U2).castHom rfl ((G.res_comp_obj H.δ2 H.d0 obj).symm.trans ((congrArg (fun k => (G.res k).obj obj) H.face20).trans (G.res_comp_obj H.δ0 H.d1 obj))) ((G.res H.δ2).map phi))

/-- Morphisms in the descent groupoid `Desc(G, H)`. -/
structure HyperDescHom {S : PullbackSite} {X : S.C.Obj}
    (G : GrpdPresheaf S.C) (H : Hypercover S X)
    (a b : HyperDescObj G H) where
  mor : (G.val H.U0).Hom a.obj b.obj
  compat :
    (G.val H.U1).comp ((G.res H.d0).map mor) a.phi =
    (G.val H.U1).comp b.phi ((G.res H.d1).map mor)

/-- The descent groupoid `Desc(G, H)` of a presheaf of groupoids `G` on a hypercover `H`. -/
def HyperDesc {S : PullbackSite} {X : S.C.Obj}
    (G : GrpdPresheaf S.C) (H : Hypercover S X) : Grpd where
  Obj := HyperDescObj G H
  Hom := HyperDescHom G H
  id := fun a =>
    { mor := (G.val H.U0).id a.obj
      compat := by
        rw [(G.res H.d0).map_id, (G.res H.d1).map_id,
          (G.val H.U1).id_comp, (G.val H.U1).comp_id] }
  comp := fun g f =>
    { mor := (G.val H.U0).comp g.mor f.mor
      compat := by
        rw [(G.res H.d0).map_comp, (G.res H.d1).map_comp,
          (G.val H.U1).comp_assoc, f.compat, ← (G.val H.U1).comp_assoc,
          g.compat, (G.val H.U1).comp_assoc] }
  inv := fun f =>
    { mor := (G.val H.U0).inv f.mor
      compat := by
        have hinv : ∀ (F : GrpdFunctor (G.val H.U0) (G.val H.U1))
            {x y : (G.val H.U0).Obj} (u : (G.val H.U0).Hom x y),
            F.map ((G.val H.U0).inv u) = (G.val H.U1).inv (F.map u) := by
          intro F x y u
          have h1 : (G.val H.U1).comp (F.map ((G.val H.U0).inv u)) (F.map u) =
              (G.val H.U1).id (F.obj x) := by
            rw [← F.map_comp, (G.val H.U0).inv_comp, F.map_id]
          have h2 := congrArg (fun t => (G.val H.U1).comp t ((G.val H.U1).inv (F.map u))) h1
          rw [(G.val H.U1).comp_assoc, (G.val H.U1).comp_inv,
            (G.val H.U1).comp_id, (G.val H.U1).id_comp] at h2
          exact h2
        rw [hinv (G.res H.d0), hinv (G.res H.d1)]
        have h1 := congrArg (fun t => (G.val H.U1).comp ((G.val H.U1).inv ((G.res H.d0).map f.mor))
          ((G.val H.U1).comp t ((G.val H.U1).inv ((G.res H.d1).map f.mor)))) f.compat
        rw [← (G.val H.U1).comp_assoc ((G.val H.U1).inv ((G.res H.d0).map f.mor)),
          ← (G.val H.U1).comp_assoc ((G.val H.U1).inv ((G.res H.d0).map f.mor)),
          (G.val H.U1).inv_comp, (G.val H.U1).id_comp,
          (G.val H.U1).comp_assoc _ ((G.res H.d1).map f.mor),
          (G.val H.U1).comp_inv, (G.val H.U1).comp_id] at h1
        exact h1.symm }
  id_comp := fun ⟨_, _⟩ => by simp only [HyperDescHom.mk.injEq]; exact (G.val H.U0).id_comp _
  comp_id := fun ⟨_, _⟩ => by simp only [HyperDescHom.mk.injEq]; exact (G.val H.U0).comp_id _
  comp_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by
    simp only [HyperDescHom.mk.injEq]; exact (G.val H.U0).comp_assoc _ _ _
  inv_comp := fun ⟨_, _⟩ => by simp only [HyperDescHom.mk.injEq]; exact (G.val H.U0).inv_comp _
  comp_inv := fun ⟨_, _⟩ => by simp only [HyperDescHom.mk.injEq]; exact (G.val H.U0).comp_inv _

/-- Canonical restriction functor `G(X) → Desc(G, H)` for a hypercover `H` over `X`. -/
def hyperRestrict {S : PullbackSite} {X : S.C.Obj}
    (G : GrpdPresheaf S.C) (H : Hypercover S X) :
    GrpdFunctor (G.val X) (HyperDesc G H) where
  obj := fun x =>
    { obj := (G.res H.aug).obj x
      phi := (G.val H.U1).castHom rfl ((G.res_comp_obj H.d1 H.aug x).symm.trans ((congrArg (fun k => (G.res k).obj x) H.aug_comm.symm).trans (G.res_comp_obj H.d0 H.aug x)))
        ((G.val H.U1).id ((G.res H.d1).obj ((G.res H.aug).obj x)))
      cocycle := by
        have hcastId : ∀ {a b : (G.val H.U1).Obj} (hb : a = b),
            (G.res H.δ0).map ((G.val H.U1).castHom rfl hb ((G.val H.U1).id a)) =
            (G.val H.U2).castHom rfl (congrArg (G.res H.δ0).obj hb)
              ((G.val H.U2).id ((G.res H.δ0).obj a)) := by
          intro a b hb; subst hb; exact (G.res H.δ0).map_id a
        have hcastId1 : ∀ {a b : (G.val H.U1).Obj} (hb : a = b),
            (G.res H.δ1).map ((G.val H.U1).castHom rfl hb ((G.val H.U1).id a)) =
            (G.val H.U2).castHom rfl (congrArg (G.res H.δ1).obj hb)
              ((G.val H.U2).id ((G.res H.δ1).obj a)) := by
          intro a b hb; subst hb; exact (G.res H.δ1).map_id a
        have hcastId2 : ∀ {a b : (G.val H.U1).Obj} (hb : a = b),
            (G.res H.δ2).map ((G.val H.U1).castHom rfl hb ((G.val H.U1).id a)) =
            (G.val H.U2).castHom rfl (congrArg (G.res H.δ2).obj hb)
              ((G.val H.U2).id ((G.res H.δ2).obj a)) := by
          intro a b hb; subst hb; exact (G.res H.δ2).map_id a
        rw [hcastId, hcastId1, hcastId2]
        have hcompId : ∀ {a b c d : (G.val H.U2).Obj}
            (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : a = d),
            (G.val H.U2).castHom h1 h4 ((G.val H.U2).id a) =
            (G.val H.U2).comp
              ((G.val H.U2).castHom rfl h3 ((G.val H.U2).id c))
              ((G.val H.U2).castHom rfl h2 ((G.val H.U2).id b)) := by
          intro a b c d h1 h2 h3 h4
          subst h1; subst h2; subst h3
          exact ((G.val H.U2).id_comp _).symm
        have h12 : ∀ {a a' b b' : (G.val H.U2).Obj} (ha : a = a') (hb : b = b')
            {c : (G.val H.U2).Obj} (hbc : b' = c) (f : (G.val H.U2).Hom a b),
            (G.val H.U2).castHom ha hbc ((G.val H.U2).castHom rfl hb f) =
            (G.val H.U2).castHom ha (hb.trans hbc) f := by
          intro a a' b b' ha hb c hbc f; subst ha; subst hb; subst hbc; rfl
        rw [h12, h12]
        exact hcompId _ _ _ _ }
  map := fun u =>
    { mor := (G.res H.aug).map u
      compat := by
        have hcomp : ∀ {a b : (G.val X).Obj} (v : (G.val X).Hom a b),
            (G.val H.U1).castHom ((G.res_comp_obj H.d0 H.aug a).symm.trans ((congrArg (fun k => (G.res k).obj a) H.aug_comm).trans (G.res_comp_obj H.d1 H.aug a))) ((G.res_comp_obj H.d0 H.aug b).symm.trans ((congrArg (fun k => (G.res k).obj b) H.aug_comm).trans (G.res_comp_obj H.d1 H.aug b)))
              ((G.res H.d0).map ((G.res H.aug).map v)) =
            (G.res H.d1).map ((G.res H.aug).map v) := by
          intro a b v
          have h0 := G.res_comp_map H.d0 H.aug v
          have h1 := G.res_comp_map H.d1 H.aug v
          rw [← h0, ← h1]
          have htr : ∀ {f g : S.C.Hom H.U1 X} (heq : f = g)
              {x y : (G.val X).Obj} (w : (G.val X).Hom x y)
              {a1 b1 a2 b2 : (G.val H.U1).Obj}
              (hfx : (G.res f).obj x = a1) (hfy : (G.res f).obj y = b1)
              (hgx : (G.res g).obj x = a2) (hgy : (G.res g).obj y = b2)
              (hx : a1 = a2) (hy : b1 = b2),
              (G.val H.U1).castHom hx hy ((G.val H.U1).castHom hfx hfy ((G.res f).map w)) =
              (G.val H.U1).castHom hgx hgy ((G.res g).map w) := by
            intro f g heq x y w a1 b1 a2 b2 hfx hfy hgx hgy hx hy
            subst heq; subst hfx; subst hfy; subst hx; subst hy; rfl
          exact htr H.aug_comm v _ _ _ _ _ _
        have hstep : ∀ {a b a' b' : (G.val H.U1).Obj} (ha : a = a') (hb : b = b')
            (f : (G.val H.U1).Hom a b) (g : (G.val H.U1).Hom a' b'),
            (G.val H.U1).castHom ha hb f = g →
            (G.val H.U1).comp f ((G.val H.U1).castHom rfl ha.symm ((G.val H.U1).id a')) =
            (G.val H.U1).comp ((G.val H.U1).castHom rfl hb.symm ((G.val H.U1).id b')) g := by
          intro a b a' b' ha hb f g hfg
          subst ha; subst hb; subst hfg
          simp only [Grpd.castHom]
          rw [(G.val H.U1).comp_id, (G.val H.U1).id_comp]
        exact hstep _ _ _ _ (hcomp u) }
  map_id := fun x => by
    simp only [HyperDesc, HyperDescHom.mk.injEq]
    exact (G.res H.aug).map_id x
  map_comp := fun g f => by
    simp only [HyperDesc, HyperDescHom.mk.injEq]
    exact (G.res H.aug).map_comp g f

/-- The canonical Čech hypercover `U ×_X U ×_X U ⇉ U ×_X U ⇉ U → X` of a cover `f : U → X`. -/
def cechHypercover (S : PullbackSite) {U X : S.C.Obj} (f : S.C.Hom U X) (hf : S.isCover f) :
    Hypercover S X where
  U0 := U
  U1 := (S.pb f f).P
  U2 := (S.pb (S.pb f f).p2 (S.pb f f).p1).P
  aug := f
  aug_cover := hf
  d0 := (S.pb f f).p1
  d1 := (S.pb f f).p2
  aug_comm := (S.pb f f).comm
  s0 := (S.pb f f).lift (S.C.id U) (S.C.id U) rfl
  d0_s0 := (S.pb f f).lift_p1 (S.C.id U) (S.C.id U) rfl
  d1_s0 := (S.pb f f).lift_p2 (S.C.id U) (S.C.id U) rfl
  pair_cover := by
    have hid : (S.pb f f).lift (S.pb f f).p1 (S.pb f f).p2 (S.pb f f).comm =
        S.C.id (S.pb f f).P :=
      ((S.pb f f).lift_uniq _ _ _ (S.C.id (S.pb f f).P)
        (S.C.comp_id _) (S.C.comp_id _)).symm
    rw [hid]
    exact S.id_cover _
  δ0 := (S.pb (S.pb f f).p2 (S.pb f f).p1).p1
  δ1 := (S.pb f f).lift
    (S.C.comp (S.pb f f).p1 (S.pb (S.pb f f).p2 (S.pb f f).p1).p1)
    (S.C.comp (S.pb f f).p2 (S.pb (S.pb f f).p2 (S.pb f f).p1).p2)
    (by
      rw [← S.C.comp_assoc, (S.pb f f).comm, S.C.comp_assoc,
        (S.pb (S.pb f f).p2 (S.pb f f).p1).comm, ← S.C.comp_assoc,
        (S.pb f f).comm, S.C.comp_assoc])
  δ2 := (S.pb (S.pb f f).p2 (S.pb f f).p1).p2
  face01 := ((S.pb f f).lift_p1 _ _ _).symm
  face12 := (S.pb f f).lift_p2 _ _ _
  face20 := (S.pb (S.pb f f).p2 (S.pb f f).p1).comm.symm
  level2 := fun {T} u0 u1 u2 h01 h12 h20 => by
    refine ⟨T, S.C.id T, (S.pb (S.pb f f).p2 (S.pb f f).p1).lift u0 u2 h20.symm,
      S.id_cover T, ?_, ?_, ?_⟩
    · rw [S.C.comp_id]; exact (S.pb (S.pb f f).p2 (S.pb f f).p1).lift_p1 u0 u2 h20.symm
    · rw [S.C.comp_id]
      have hL := (S.pb f f).lift_uniq (S.C.comp (S.pb f f).p1 u1) (S.C.comp (S.pb f f).p2 u1)
        (by rw [← S.C.comp_assoc, (S.pb f f).comm, S.C.comp_assoc])
      have hcomp := (S.pb f f).lift_uniq (S.C.comp (S.pb f f).p1 u1) (S.C.comp (S.pb f f).p2 u1)
        (by rw [← S.C.comp_assoc, (S.pb f f).comm, S.C.comp_assoc])
        (S.C.comp ((S.pb f f).lift
          (S.C.comp (S.pb f f).p1 (S.pb (S.pb f f).p2 (S.pb f f).p1).p1)
          (S.C.comp (S.pb f f).p2 (S.pb (S.pb f f).p2 (S.pb f f).p1).p2)
          (by
            rw [← S.C.comp_assoc, (S.pb f f).comm, S.C.comp_assoc,
              (S.pb (S.pb f f).p2 (S.pb f f).p1).comm, ← S.C.comp_assoc,
              (S.pb f f).comm, S.C.comp_assoc]))
          ((S.pb (S.pb f f).p2 (S.pb f f).p1).lift u0 u2 h20.symm))
        (by
          rw [← S.C.comp_assoc, (S.pb f f).lift_p1, S.C.comp_assoc,
            (S.pb (S.pb f f).p2 (S.pb f f).p1).lift_p1, h01])
        (by
          rw [← S.C.comp_assoc, (S.pb f f).lift_p2, S.C.comp_assoc,
            (S.pb (S.pb f f).p2 (S.pb f f).p1).lift_p2, h12.symm])
      exact hcomp.trans (hL u1 rfl rfl).symm
    · rw [S.C.comp_id]; exact (S.pb (S.pb f f).p2 (S.pb f f).p1).lift_p2 u0 u2 h20.symm

/-- `G` is a Čech stack iff restriction to the Čech descent groupoid of every cover is an
equivalence of groupoids (Hollander's stack condition). -/
def IsCechStack (S : PullbackSite) (G : GrpdPresheaf S.C) : Prop :=
  ∀ {U X : S.C.Obj} (f : S.C.Hom U X) (hf : S.isCover f),
    IsGrpdEquiv (hyperRestrict G (cechHypercover S f hf))

/-- `G` is a hypercomplete stack iff restriction to the descent groupoid of every hypercover
is an equivalence of groupoids. -/
def IsHyperStack (S : PullbackSite) (G : GrpdPresheaf S.C) : Prop :=
  ∀ {X : S.C.Obj} (H : Hypercover S X),
    IsGrpdEquiv (hyperRestrict G H)

/-- A 3-truncated simplicial set (0-, 1-, 2-, and 3-simplices with face maps), sufficient to
express 2-coskeletality (unique 3-simplex fillers for compatible `∂Δ³` boundaries). -/
structure SimpSet3 where
  S0 : Type
  S1 : Type
  S2 : Type
  S3 : Type
  d10 : S1 → S0
  d11 : S1 → S0
  d20 : S2 → S1
  d21 : S2 → S1
  d22 : S2 → S1
  d30 : S3 → S2
  d31 : S3 → S2
  d32 : S3 → S2
  d33 : S3 → S2

/-- A compatible `∂Δ³` boundary (four 2-simplices agreeing along shared 1-simplices). -/
structure Bdry3 (K : SimpSet3) where
  f0 : K.S2
  f1 : K.S2
  f2 : K.S2
  f3 : K.S2
  c01 : K.d20 f0 = K.d20 f1
  c02 : K.d21 f0 = K.d20 f2
  c03 : K.d22 f0 = K.d20 f3
  c12 : K.d21 f1 = K.d21 f2
  c13 : K.d22 f1 = K.d21 f3
  c23 : K.d22 f2 = K.d22 f3

/-- 2-coskeletality at level 3: every compatible `∂Δ³` boundary has a unique 3-simplex filler. -/
def Is2Coskeletal3 (K : SimpSet3) : Prop :=
  ∀ b : Bdry3 K, ∃ s : K.S3,
    (K.d30 s = b.f0 ∧ K.d31 s = b.f1 ∧ K.d32 s = b.f2 ∧ K.d33 s = b.f3) ∧
    ∀ s' : K.S3,
      K.d30 s' = b.f0 → K.d31 s' = b.f1 → K.d32 s' = b.f2 → K.d33 s' = b.f3 → s' = s

/-- 1-simplices of the nerve of a groupoid `G`. -/
structure Nerve1 (G : Grpd) where
  v0 : G.Obj
  v1 : G.Obj
  e01 : G.Hom v0 v1

/-- 2-simplices (commutative triangles) of the nerve of a groupoid `G`. -/
structure Nerve2 (G : Grpd) where
  v0 : G.Obj
  v1 : G.Obj
  v2 : G.Obj
  e01 : G.Hom v0 v1
  e12 : G.Hom v1 v2
  e02 : G.Hom v0 v2
  comm : G.comp e12 e01 = e02

/-- 3-simplices (commutative tetrahedra) of the nerve of a groupoid `G`. -/
structure Nerve3 (G : Grpd) where
  v0 : G.Obj
  v1 : G.Obj
  v2 : G.Obj
  v3 : G.Obj
  e01 : G.Hom v0 v1
  e12 : G.Hom v1 v2
  e23 : G.Hom v2 v3
  e02 : G.Hom v0 v2
  e13 : G.Hom v1 v3
  e03 : G.Hom v0 v3
  c012 : G.comp e12 e01 = e02
  c123 : G.comp e23 e12 = e13
  c023 : G.comp e23 e02 = e03
  c013 : G.comp e13 e01 = e03

/-- The 3-truncated nerve `N(G)` of a small groupoid `G`. -/
def nerve3 (G : Grpd) : SimpSet3 where
  S0 := G.Obj
  S1 := Nerve1 G
  S2 := Nerve2 G
  S3 := Nerve3 G
  d10 := fun e => e.v1
  d11 := fun e => e.v0
  d20 := fun t => ⟨t.v1, t.v2, t.e12⟩
  d21 := fun t => ⟨t.v0, t.v2, t.e02⟩
  d22 := fun t => ⟨t.v0, t.v1, t.e01⟩
  d30 := fun s => ⟨s.v1, s.v2, s.v3, s.e12, s.e23, s.e13, s.c123⟩
  d31 := fun s => ⟨s.v0, s.v2, s.v3, s.e02, s.e23, s.e03, s.c023⟩
  d32 := fun s => ⟨s.v0, s.v1, s.v3, s.e01, s.e13, s.e03, s.c013⟩
  d33 := fun s => ⟨s.v0, s.v1, s.v2, s.e01, s.e12, s.e02, s.c012⟩

/-- The simplicial 2-sphere boundary `∂Δ³`: has 4 vertices, 6 edges, 4 non-degenerate 2-simplices
(and no 3-simplices), illustrating why general simplicial sets are not 2-coskeletal. -/
def sphere2Bdry : SimpSet3 where
  S0 := Fin 4
  S1 := { p : Fin 4 × Fin 4 // p.1.val ≤ p.2.val }
  S2 := { t : Fin 4 × Fin 4 × Fin 4 // t.1.val ≤ t.2.1.val ∧ t.2.1.val ≤ t.2.2.val }
  S3 := Empty
  d10 := fun e => e.1.2
  d11 := fun e => e.1.1
  d20 := fun t => ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
  d21 := fun t => ⟨(t.1.1, t.1.2.2), Nat.le_trans t.2.1 t.2.2⟩
  d22 := fun t => ⟨(t.1.1, t.1.2.1), t.2.1⟩
  d30 := Empty.elim
  d31 := Empty.elim
  d32 := Empty.elim
  d33 := Empty.elim

/--
Main theorem resolving MO-135150 (*Where does the "hyper" go?*):

1. **Čech Descent ↔ Hypercover Descent in `P(C, Grpd)`**:
   For every Grothendieck site `S` with pullbacks and every presheaf of groupoids `G`,
   `G` satisfies Hollander's Čech stack condition (`IsCechStack S G`) if and only if
   `G` satisfies descent for all hypercovers (`IsHyperStack S G`).
2. **2-Coskeletality of Groupoid Nerves**:
   For every small groupoid `G`, the nerve `nerve3 G` is 2-coskeletal at level 3
   (every compatible `∂Δ³` boundary has a unique 3-simplex filler), explaining why
   1-truncatedness eliminates all higher hypercover conditions.
3. **Failure of 2-Coskeletality in `sSet`**:
   The simplicial 2-sphere `sphere2Bdry` is not 2-coskeletal (`¬ Is2Coskeletal3 sphere2Bdry`),
   confirming that the collapse of hypercovers to Čech covers is specific to 1-truncated
   targets (`Grpd`) and fails in general `sSet`.
-/
theorem main :
    (∀ (S : PullbackSite) (G : GrpdPresheaf S.C), IsCechStack S G ↔ IsHyperStack S G) ∧
    (∀ G : Grpd, Is2Coskeletal3 (nerve3 G)) ∧
    (¬ Is2Coskeletal3 sphere2Bdry) := by
  sorry

end OMA.S_mo_135150
