import OMAStatements.S_mo_395357
import Mathlib

-- Problem: mo-395357
-- Upstream: https://mathoverflow.net/questions/395357
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_395357
open OMA.S_mo_395357

variable {C D : Cat} {X Y Z : C.Obj}

lemma cancelL {f : C.Hom X Y} (h : IsIso C f) {g k : C.Hom Y Z}
    (e : C.comp f g = C.comp f k) : g = k := by
  obtain ⟨i, _, hi⟩ := h
  simpa only [← C.comp_assoc, hi, C.id_comp] using congrArg (C.comp i) e

lemma cancelR {f : C.Hom Y Z} (h : IsIso C f) {g k : C.Hom X Y}
    (e : C.comp g f = C.comp k f) : g = k := by
  obtain ⟨i, hi, _⟩ := h
  simpa only [C.comp_assoc, hi, C.comp_id] using congrArg (fun a => C.comp a i) e

lemma mul {f : C.Hom X Y} {g : C.Hom Y Z} (h : IsIso C f) (j : IsIso C g) :
    IsIso C (C.comp f g) := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := j
  exact ⟨C.comp b a, by erw [C.comp_assoc, ← C.comp_assoc g, hb, C.id_comp, ha],
    by erw [C.comp_assoc, ← C.comp_assoc a, ha', C.id_comp, hb']⟩

lemma mapped (F : Functor C D) {f : C.Hom X Y} (h : IsIso C f) :
    IsIso D (F.map f) := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨F.map a, by erw [← F.map_comp, ha, F.map_id], by erw [← F.map_comp, hb, F.map_id]⟩

lemma reflection {F : Functor C D} {G : Functor D C} (A : Adjunction F G) :
    (IsFullyFaithful G ↔ ∀ Y, IsIso D (A.counit.app Y)) ∧
    (IsFullyFaithful F ↔ ∀ X, IsIso C (A.unit.app X)) := by
  have n := @A.unit.natural
  have m := @A.counit.natural
  simp only [compFunctor, idFunctor] at n m
  constructor
  · have aux (U V : D.Obj) (f : D.Hom U V) :
        D.comp (F.map (G.map f)) (A.counit.app V) = D.comp (A.counit.app U) f := m f
    constructor
    · intro h U
      obtain ⟨a, ha⟩ := (h _ _).2 (A.unit.app (G.obj U))
      have e : D.comp a (A.counit.app U) = D.id U := by
        apply (h _ _).1
        erw [G.map_comp, ha, A.right_triangle, G.map_id]
      exact ⟨a, by erw [← m a, ha, A.left_triangle]; rfl, e⟩
    · intro h U V
      obtain ⟨a, ha, hb⟩ := h U
      refine ⟨fun f g e => cancelL (h U) (by erw [← aux, ← aux, e]), ?_⟩
      intro k
      refine ⟨D.comp a (D.comp (F.map k) (A.counit.app V)), ?_⟩
      have t : G.map a = A.unit.app (G.obj U) := by
        apply cancelR (mapped G (h U))
        erw [← G.map_comp, hb, G.map_id, A.right_triangle]; rfl
      erw [G.map_comp, t, G.map_comp, ← C.comp_assoc, ← n k, C.comp_assoc,
        A.right_triangle, C.comp_id]
  · constructor
    · intro h U
      obtain ⟨a, ha⟩ := (h _ _).2 (A.counit.app (F.obj U))
      have e : C.comp (A.unit.app U) a = C.id U := by
        apply (h _ _).1
        erw [F.map_comp, ha, A.left_triangle, F.map_id]; rfl
      exact ⟨a, e, by erw [n a, ha, A.right_triangle]; rfl⟩
    · intro h U V
      obtain ⟨a, ha, hb⟩ := h V
      refine ⟨fun f g e => cancelR (h V) (by erw [n f, n g, e]), ?_⟩
      intro k
      refine ⟨C.comp (C.comp (A.unit.app U) (G.map k)) a, ?_⟩
      have t : F.map a = A.counit.app (F.obj V) := by
        apply cancelL (mapped F (h V))
        erw [← F.map_comp, ha, F.map_id, A.left_triangle]; rfl
      erw [F.map_comp, t, F.map_comp, D.comp_assoc, m k, ← D.comp_assoc,
        A.left_triangle, D.id_comp]

lemma isoOf {f : C.Hom X Y} (i : IsoInv C f) : IsIso C f :=
  ⟨i.inv, i.hom_inv, i.inv_hom⟩

lemma divL {f : C.Hom X Y} {g : C.Hom Y Z} (h : IsIso C f)
    (j : IsIso C (C.comp f g)) : IsIso C g := by
  obtain ⟨a, ha, hb⟩ := h
  have t := mul (show IsIso C a from ⟨f, hb, ha⟩) j
  rwa [← C.comp_assoc, hb, C.id_comp] at t

lemma divR {f : C.Hom X Y} {g : C.Hom Y Z} (h : IsIso C g)
    (j : IsIso C (C.comp f g)) : IsIso C f := by
  obtain ⟨a, ha, hb⟩ := h
  have t := mul j (show IsIso C a from ⟨g, hb, ha⟩)
  rwa [C.comp_assoc, ha, C.comp_id] at t

def vert {F G H : Functor C D} (a : NatTrans F G) (b : NatTrans G H) : NatTrans F H where
  app X := D.comp (a.app X) (b.app X)
  natural f := by rw [← D.comp_assoc, a.natural, D.comp_assoc, b.natural, ← D.comp_assoc]

def post {F G : Functor C D} (a : NatTrans F G) {E : Cat} (H : Functor D E) :
    NatTrans (compFunctor F H) (compFunctor G H) where
  app X := H.map (a.app X)
  natural f := by dsimp [compFunctor]; rw [← H.map_comp, a.natural, H.map_comp]

def pre {E : Cat} (H : Functor E C) {F G : Functor C D} (a : NatTrans F G) :
    NatTrans (compFunctor H F) (compFunctor H G) where
  app X := a.app (H.obj X)
  natural f := a.natural (H.map f)

noncomputable def rev {F G : Functor C D} (a : NatTrans F G)
    (h : ∀ X, IsIso D (a.app X)) : NatTrans G F where
  app X := (h X).choose
  natural {X Y} f := by
    apply cancelL (h X)
    rw [← D.comp_assoc, ← a.natural, D.comp_assoc, (h Y).choose_spec.1,
      D.comp_id, ← D.comp_assoc, (h X).choose_spec.1, D.id_comp]

variable {M N : HomotopicalCat}

lemma factorQ {P S T : Functor M.C D} (a : NatTrans S T) (b : NatTrans P T)
    (ha : ∀ X, M.IsCof X → IsIso D (a.app X))
    (hp : ∀ X, IsIso D (P.map (M.q.app X))) :
    ∃ u : NatTrans P S, ∀ X, D.comp (u.app X) (a.app X) = b.app X := by
  have i : ∀ X, IsIso D ((pre M.Q a).app X) := fun X => ha _ (M.q_cof X)
  refine ⟨vert (rev (post M.q P) hp) (vert (pre M.Q b)
    (vert (rev (pre M.Q a) i) (post M.q S))), fun X => ?_⟩
  apply cancelL (hp X)
  dsimp [vert, rev, post, pre]
  have e := b.natural (M.q.app X)
  have d := a.natural (M.q.app X)
  have k := (i X).choose_spec.2
  dsimp [pre] at k
  erw [← D.comp_assoc, ← D.comp_assoc, (hp X).choose_spec.1, D.id_comp, e, D.comp_assoc,
    D.comp_assoc, d, ← D.comp_assoc _ (a.app _), k, D.id_comp]; rfl

lemma factorR {P S T : Functor M.C D} (a : NatTrans P S) (b : NatTrans P T)
    (ha : ∀ X, M.IsFib X → IsIso D (a.app X))
    (ht : ∀ X, IsIso D (T.map (M.r.app X))) :
    ∃ u : NatTrans S T, ∀ X, D.comp (a.app X) (u.app X) = b.app X := by
  have i : ∀ X, IsIso D ((pre M.R a).app X) := fun X => ha _ (M.r_fib X)
  refine ⟨vert (post M.r S) (vert (rev (pre M.R a) i)
    (vert (pre M.R b) (rev (post M.r T) ht))), fun X => ?_⟩
  apply cancelR (ht X)
  dsimp [vert, rev, post, pre]
  have k := (i X).choose_spec.1
  dsimp [pre] at k
  erw [D.comp_assoc, D.comp_assoc, D.comp_assoc]
  erw [← D.comp_assoc, ← a.natural, D.comp_assoc, ← D.comp_assoc (a.app _),
    k, D.id_comp, D.comp_assoc, (ht X).choose_spec.2, D.comp_id, b.natural]; rfl

lemma leftLift (A : QuillenAdj M N) (L : Localization M) (K : Localization N) :
    ∃ (F : Functor L.Ho K.Ho) (a : NatTrans (compFunctor L.loc F) (compFunctor A.F K.loc)),
      (∀ X, M.IsCof X → IsIso K.Ho (a.app X)) ∧
      (IsLeftBousfield A → ∀ Y, N.IsFib Y → IsIso K.Ho
        (K.Ho.comp (a.app (A.G.obj Y)) (K.loc.map (A.adj.counit.app Y)))) := by
  let H := compFunctor (compFunctor M.Q A.F) K.loc
  have w : ∀ {X Y} (f : M.C.Hom X Y), M.W f → IsoInv K.Ho (H.map f) := by
    intro X Y f h
    apply K.inverts
    apply A.F_weq_cof (M.q_cof X) (M.q_cof Y)
    apply M.w_cancel_right (M.q_weq Y)
    rw [M.q.natural]
    exact M.w_comp (M.q_weq X) h
  refine ⟨L.lift H w, ?_⟩
  rw [L.lift_fac]
  refine ⟨post (post M.q A.F) K.loc, fun X hx => isoOf (K.inverts _
    (A.F_weq_cof (M.q_cof X) hx _ (M.q_weq X))), fun h Y hy => ?_⟩
  have t := isoOf (K.inverts _ (h Y hy))
  erw [K.loc.map_comp] at t
  exact t

lemma rightLift (A : QuillenAdj M N) (L : Localization M) (K : Localization N) :
    ∃ (G : Functor K.Ho L.Ho) (b : NatTrans (compFunctor A.G L.loc) (compFunctor K.loc G)),
      (∀ Y, N.IsFib Y → IsIso L.Ho (b.app Y)) ∧
      (IsRightBousfield A → ∀ X, M.IsCof X → IsIso L.Ho
        (L.Ho.comp (L.loc.map (A.adj.unit.app X)) (b.app (A.F.obj X)))) := by
  let H := compFunctor (compFunctor N.R A.G) L.loc
  have w : ∀ {X Y} (f : N.C.Hom X Y), N.W f → IsoInv L.Ho (H.map f) := by
    intro X Y f h
    apply L.inverts
    apply A.G_weq_fib (N.r_fib X) (N.r_fib Y)
    apply N.w_cancel_left (N.r_weq X)
    rw [← N.r.natural]
    exact N.w_comp h (N.r_weq Y)
  refine ⟨K.lift H w, ?_⟩
  rw [K.lift_fac]
  refine ⟨post (post N.r A.G) L.loc, fun Y hy => isoOf (L.inverts _
    (A.G_weq_fib hy (N.r_fib Y) _ (N.r_weq Y))), fun h X hx => ?_⟩
  have t := isoOf (L.inverts _ (h X hx))
  erw [L.loc.map_comp] at t
  exact t

lemma spread {P Q : Functor C D} (u : NatTrans P Q)
    (h : ∀ Y, ∃ X, ∃ f : C.Hom X Y, IsIso C f ∧ IsIso D (u.app X)) :
    ∀ Y, IsIso D (u.app Y) := by
  intro Y
  obtain ⟨X, f, hf, hx⟩ := h Y
  apply divL (mapped P hf)
  rw [u.natural]
  exact mul hx (mapped Q hf)

lemma identity {P : Functor C D} (u : NatTrans P P)
    (h : ∀ Y, ∃ X, ∃ f : C.Hom X Y, IsIso C f ∧ u.app X = D.id (P.obj X)) :
    ∀ Y, u.app Y = D.id (P.obj Y) := by
  intro Y
  obtain ⟨X, f, hf, hx⟩ := h Y
  apply cancelL (mapped P hf)
  rw [u.natural, hx, D.id_comp, D.comp_id]

lemma cofRep (L : Localization M) (Y : L.Ho.Obj) :
    ∃ X, M.IsCof X ∧ ∃ f : L.Ho.Hom (L.loc.obj X) Y, IsIso L.Ho f := by
  obtain ⟨Z, ⟨i⟩⟩ := L.ess_surj Y
  exact ⟨_, M.q_cof Z, _, mul (isoOf (L.inverts _ (M.q_weq Z)))
    (show IsIso L.Ho i.hom from ⟨i.inv, i.hom_inv, i.inv_hom⟩)⟩

lemma fibRep (L : Localization M) (Y : L.Ho.Obj) :
    ∃ X, M.IsFib X ∧ ∃ f : L.Ho.Hom (L.loc.obj X) Y, IsIso L.Ho f := by
  obtain ⟨Z, ⟨i⟩⟩ := L.ess_surj Y
  obtain ⟨g, hg, hk⟩ := isoOf (L.inverts _ (M.r_weq Z))
  exact ⟨_, M.r_fib Z, _, mul (show IsIso L.Ho g from ⟨_, hk, hg⟩)
    (show IsIso L.Ho i.hom from ⟨i.inv, i.hom_inv, i.inv_hom⟩)⟩

lemma derived (A : QuillenAdj M N) (L : Localization M) (K : Localization N) :
    ∃ (F : Functor L.Ho K.Ho) (G : Functor K.Ho L.Ho) (_ : Adjunction F G),
      (IsLeftBousfield A → IsFullyFaithful G) ∧ (IsRightBousfield A → IsFullyFaithful F) := by
  obtain ⟨F, a, ha, la⟩ := leftLift A L K
  obtain ⟨G, b, hb, rb⟩ := rightLift A L K
  obtain ⟨u, hu⟩ := factorQ (M := M) (P := L.loc) (post a G)
    (vert (post A.adj.unit L.loc) (pre A.F b))
    (fun X h => mapped G (ha X h)) (fun X => isoOf (L.inverts _ (M.q_weq X)))
  obtain ⟨v, hv⟩ := factorR (M := N) (T := K.loc) (post b F)
    (vert (pre A.G a) (post A.adj.counit K.loc))
    (fun Y h => mapped F (hb Y h)) (fun Y => isoOf (K.inverts _ (N.r_weq Y)))
  let U : NatTrans (idFunctor L.Ho) (compFunctor F G) := L.liftNat u
  let V : NatTrans (compFunctor G F) (idFunctor K.Ho) := K.liftNat v
  have eu (X : M.C.Obj) :
      L.Ho.comp (U.app (L.loc.obj X)) (G.map (a.app X)) =
      L.Ho.comp (L.loc.map (A.adj.unit.app X)) (b.app (A.F.obj X)) := by
    unfold U
    erw [L.liftNat_fac]
    exact hu X
  have ev (Y : N.C.Obj) :
      K.Ho.comp (F.map (b.app Y)) (V.app (K.loc.obj Y)) =
      K.Ho.comp (a.app (A.G.obj Y)) (K.loc.map (A.adj.counit.app Y)) := by
    unfold V
    erw [K.liftNat_fac]
    exact hv Y
  have lt : ∀ X, K.Ho.comp (F.map (U.app X)) (V.app (F.obj X)) = K.Ho.id (F.obj X) := by
    apply identity (P := F) (vert (post U F) (pre F V))
    intro Z
    obtain ⟨X, hx, f, hf⟩ := cofRep L Z
    refine ⟨_, f, hf, ?_⟩
    dsimp [vert, post, pre]
    apply cancelR (ha X hx)
    have n := V.natural (a.app X)
    have d := a.natural (A.adj.unit.app X)
    dsimp [compFunctor, idFunctor] at n d
    erw [K.Ho.comp_assoc, ← n, ← K.Ho.comp_assoc, ← F.map_comp, eu, F.map_comp,
      K.Ho.comp_assoc, ev, ← K.Ho.comp_assoc, d, K.Ho.comp_assoc, ← K.loc.map_comp,
      A.adj.left_triangle, K.loc.map_id, K.Ho.comp_id, K.Ho.id_comp]
  have rt : ∀ Y, L.Ho.comp (U.app (G.obj Y)) (G.map (V.app Y)) = L.Ho.id (G.obj Y) := by
    apply identity (P := G) (vert (pre G U) (post V G))
    intro Z
    obtain ⟨Y, hy, f, hf⟩ := fibRep K Z
    refine ⟨_, f, hf, ?_⟩
    dsimp [vert, post, pre]
    apply cancelL (hb Y hy)
    have n := U.natural (b.app Y)
    have d := b.natural (A.adj.counit.app Y)
    dsimp [compFunctor, idFunctor] at n d
    erw [← L.Ho.comp_assoc, n, L.Ho.comp_assoc, ← G.map_comp, ev, G.map_comp,
      ← L.Ho.comp_assoc, eu, L.Ho.comp_assoc, ← d, ← L.Ho.comp_assoc, ← L.loc.map_comp,
      A.adj.right_triangle, L.loc.map_id, L.Ho.id_comp, L.Ho.comp_id]
  let B : Adjunction F G := ⟨U, V, lt, rt⟩
  refine ⟨F, G, B, fun h => (reflection B).1.mpr (spread V ?_),
    fun h => (reflection B).2.mpr (spread U ?_)⟩
  · intro Z
    obtain ⟨Y, hy, f, hf⟩ := fibRep K Z
    refine ⟨_, f, hf, divL (mapped F (hb Y hy)) ?_⟩
    erw [ev]
    exact la h Y hy
  · intro Z
    obtain ⟨X, hx, f, hf⟩ := cofRep L Z
    refine ⟨_, f, hf, divR (mapped G (ha X hx)) ?_⟩
    erw [eu]
    exact rb h X hx

def small : Cat where
  Obj := Bool
  Hom X Y := {b : Bool // b = true → X = true ∧ Y = true}
  id X := ⟨X, fun h => ⟨h,h⟩⟩
  comp f g := ⟨f.val && g.val, fun h =>
    ⟨(f.property (Bool.and_eq_true _ _ |>.mp h).1).1,
      (g.property (Bool.and_eq_true _ _ |>.mp h).2).2⟩⟩
  id_comp := by
    rintro X Y ⟨b,h⟩
    apply Subtype.ext
    cases b
    · simp
    · simp [(h rfl).1]
  comp_id := by
    rintro X Y ⟨b,h⟩
    apply Subtype.ext
    cases b
    · rfl
    · simp [(h rfl).2]
  comp_assoc f g h := Subtype.ext (Bool.and_assoc _ _ _)

def zero (X Y : small.Obj) : small.Hom X Y := ⟨false, by simp⟩

lemma zeroLeft {X Y Z : small.Obj} (g : small.Hom Y Z) :
    small.comp (zero X Y) g = zero X Z := rfl

lemma zeroRight {X Y Z : small.Obj} (g : small.Hom X Y) :
    small.comp g (zero Y Z) = zero X Z := by
  apply Subtype.ext
  change (g.val && false) = false
  simp

lemma bad : ¬ IsIso small (zero true true) := by
  rintro ⟨g, h, _⟩
  exact Bool.false_ne_true (congrArg Subtype.val h)

def source : HomotopicalCat where
  C := small
  W f := IsIso small f
  w_id X := ⟨_, small.id_comp (small.id X), small.id_comp _⟩
  w_comp := mul
  w_cancel_left := divL
  w_cancel_right := divR
  IsCof _ := True
  IsFib _ := True
  Q := idFunctor small
  q := ⟨small.id, fun f => (small.comp_id f).trans (small.id_comp f).symm⟩
  q_cof _ := trivial
  q_weq X := ⟨_, small.id_comp (small.id X), small.id_comp _⟩
  R := idFunctor small
  r := ⟨small.id, fun f => (small.comp_id f).trans (small.id_comp f).symm⟩
  r_fib _ := trivial
  r_weq X := ⟨_, small.id_comp (small.id X), small.id_comp _⟩

def target : HomotopicalCat where
  C := small
  W _ := True
  w_id _ := trivial
  w_comp _ _ := trivial
  w_cancel_left _ _ := trivial
  w_cancel_right _ _ := trivial
  IsCof _ := True
  IsFib X := X = false
  Q := idFunctor small
  q := source.q
  q_cof _ := trivial
  q_weq _ := trivial
  R := {obj := fun _ => false, map := fun _ => zero false false,
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl}
  r := ⟨fun X => zero X false, fun f => zeroRight f⟩
  r_fib _ := rfl
  r_weq _ := trivial

noncomputable def locS : Localization source where
  Ho := small
  loc := idFunctor small
  inverts _ h := ⟨(show IsIso small _ from h).choose, (Exists.choose_spec h).1,
    (Exists.choose_spec h).2⟩
  lift H _ := H
  lift_fac _ _ := rfl
  liftNat a := a
  liftNat_fac _ _ := rfl
  liftNat_uniq := by
    intro D K L a b h
    cases a
    cases b
    congr
    exact funext h
  ess_surj Z := ⟨Z, ⟨⟨small.id Z, small.id Z, small.id_comp _, small.id_comp _⟩⟩⟩

def chaos : Cat where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def collapse : Functor small chaos where
  obj X := X
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

lemma kill (H : Functor small D)
    (w : ∀ {X Y} (f : small.Hom X Y), True → IsoInv D (H.map f))
    {X Y : small.Obj} (f : small.Hom X Y) : H.map (zero X Y) = H.map f := by
  apply cancelL (isoOf (w (zero X X) trivial))
  rw [← H.map_comp, ← H.map_comp, zeroLeft, zeroLeft]

def extend (H : Functor small D)
    (w : ∀ {X Y} (f : small.Hom X Y), True → IsoInv D (H.map f)) : Functor chaos D where
  obj X := H.obj X
  map {X Y} _ := H.map (zero X Y)
  map_id X := (kill H w (small.id X)).trans (H.map_id X)
  map_comp {X Y Z} _ _ := H.map_comp (zero X Y) (zero Y Z)

def locT : Localization target where
  Ho := chaos
  loc := collapse
  inverts _ _ := ⟨(), rfl, rfl⟩
  lift H w := extend H w
  lift_fac := by
    intro D H w
    have e : (fun (X Y) (_ : small.Hom X Y) => H.map (zero X Y)) = @H.map := by
      funext X Y f
      exact kill H w f
    cases H
    unfold compFunctor extend
    congr
  liftNat a := ⟨a.app, fun {X Y} _ => a.natural (zero X Y)⟩
  liftNat_fac _ _ := rfl
  liftNat_uniq := by
    intro D K L a b h
    cases a
    cases b
    congr
    exact funext h
  ess_surj Z := ⟨Z, ⟨⟨(), (), rfl, rfl⟩⟩⟩

def pair : QuillenAdj source target where
  F := idFunctor small
  G := idFunctor small
  adj := ⟨source.q, source.q, fun X => small.id_comp (small.id X),
    fun X => small.id_comp (small.id X)⟩
  F_weq_cof _ _ _ _ := trivial
  G_weq_fib := by
    intro X Y hx hy f _
    change X = false at hx
    change Y = false at hy
    subst X Y
    have e : f = small.id false := by
      obtain ⟨b,h⟩ := f
      cases b
      · rfl
      · exact False.elim (Bool.false_ne_true (h rfl).1)
    rw [e]
    exact source.w_id _

def cylS : HasCylTensor source where
  cyl X := X
  i0 := small.id
  i1 := small.id
  proj := small.id
  proj_i0 _ := small.id_comp _
  proj_i1 _ := small.id_comp _
  proj_weq := source.w_id

def cylT : HasCylTensor target where
  cyl _ := true
  i0 X := ⟨X, fun h => ⟨h,rfl⟩⟩
  i1 X := ⟨X, fun h => ⟨h,rfl⟩⟩
  proj X := ⟨X, fun h => ⟨rfl,h⟩⟩
  proj_i0 X := by cases X <;> rfl
  proj_i1 X := by cases X <;> rfl
  proj_weq _ := trivial

lemma failure : ¬ PreservesCylTensor cylS cylT pair.F := by
  intro h
  obtain ⟨i⟩ := h false
  have e : i.hom = zero false true := by
    have p := i.hom.property
    apply Subtype.ext
    exact Bool.eq_false_iff.mpr (fun k => Bool.false_ne_true (p k).1)
  have d : small.comp i.inv i.hom = small.id true := i.inv_hom
  erw [e, zeroRight] at d
  exact Bool.false_ne_true (congrArg Subtype.val d)

end OMA.Aux_mo_395357

open OMA.Aux_mo_395357 in
theorem OMA.solution : type_of% @OMA.S_mo_395357.main := by
  refine ⟨fun A => reflection A, fun _ _ A L K => derived A L K, ?_⟩
  obtain ⟨F, G, B, h, _⟩ := derived pair locS locT
  exact ⟨source, target, cylS, cylT, locS, locT, pair, F, G, B, fun _ _ => trivial,
    ⟨true, true, zero true true, trivial, bad⟩, failure, h (fun _ _ => trivial)⟩
