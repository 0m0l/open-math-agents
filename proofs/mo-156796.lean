import OMAStatements.S_mo_156796
import Mathlib

-- Problem: mo-156796
-- Upstream: https://mathoverflow.net/questions/156796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_156796.Aux
open OMA.S_mo_156796

/-! free algebraic Kan complex -/
abbrev InH {m n : Nat} (k : Fin (n + 1)) (f : SimpHom m n) : Prop :=
  ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (m + 1), f.toFun i ≠ j

theorem inH_comp {l m n : Nat} {k : Fin (n + 1)} {f : SimpHom m n} (g : SimpHom l m)
    (h : InH k f) : InH k (SimpHom.comp f g) := by
  obtain ⟨j, hj, hm⟩ := h
  exact ⟨j, hj, fun i => hm (g.toFun i)⟩

inductive T (X : SSet) : Nat → Type
  | inn {m : Nat} (x : X.obj m) : T X m
  | fil {m : Nat} (n : Nat) (k : Fin (n + 2))
      (u : ∀ j : Nat, { f : SimpHom j (n + 1) // InH k f } → T X j)
      (f : SimpHom m (n + 1)) (hf : ¬ InH k f) : T X m

abbrev Raw (X : SSet) (n : Nat) (k : Fin (n + 2)) : Type :=
  ∀ j : Nat, { f : SimpHom j (n + 1) // InH k f } → T X j

open Classical in
noncomputable def tmap {X : SSet} {n : Nat} (t : T X n) {m : Nat} (g : SimpHom m n) : T X m :=
  match t with
  | .inn x => .inn (X.map g x)
  | .fil n k u f _ =>
      if h : InH k (SimpHom.comp f g) then u _ ⟨_, h⟩ else .fil n k u (SimpHom.comp f g) h

def WF {X : SSet} : {m : Nat} → T X m → Prop
  | _, .inn _ => True
  | _, .fil _ _ u _ _ => (∀ j h, WF (u j h)) ∧
      ∀ (j j' : Nat) (g : SimpHom j j') h, u j ⟨SimpHom.comp h.1 g, inH_comp g h.2⟩ = tmap (u j' h) g

def WFu {X : SSet} {n : Nat} {k : Fin (n + 2)} (u : Raw X n k) : Prop :=
  (∀ j h, WF (u j h)) ∧
      ∀ (j j' : Nat) (g : SimpHom j j') h, u j ⟨SimpHom.comp h.1 g, inH_comp g h.2⟩ = tmap (u j' h) g

theorem wf_tmap {X : SSet} {n : Nat} (t : T X n) (ht : WF t) {m : Nat} (g : SimpHom m n) :
    WF (tmap t g) := by
  cases t with
  | inn x => trivial
  | fil n k u f hf =>
    unfold tmap
    dsimp only
    split
    · exact ht.1 _ _
    · exact ht

theorem tmap_id {X : SSet} {n : Nat} (t : T X n) : tmap t (SimpHom.id n) = t := by
  cases t with
  | inn x => exact congrArg T.inn (X.map_id x)
  | fil n k u f hf => exact dif_neg hf

theorem tmap_comp {X : SSet} {n : Nat} (t : T X n) (ht : WF t) {m l : Nat}
    (g : SimpHom m n) (f : SimpHom l m) :
    tmap t (SimpHom.comp g f) = tmap (tmap t g) f := by
  cases t with
  | inn x => exact congrArg T.inn (X.map_comp g f x)
  | fil n k u F hF =>
    by_cases h : InH k (SimpHom.comp F g)
    · have h' : InH k (SimpHom.comp F (SimpHom.comp g f)) := inH_comp f h
      have e1 : tmap (T.fil n k u F hF) g = u _ ⟨_, h⟩ := dif_pos h
      have e2 : tmap (T.fil n k u F hF) (SimpHom.comp g f) = u _ ⟨_, h'⟩ := dif_pos h'
      rw [e1, e2]
      exact ht.2 _ _ f ⟨_, h⟩
    · have e1 : tmap (T.fil n k u F hF) g = T.fil n k u _ h := dif_neg h
      rw [e1]
      rfl

noncomputable def Fr (X : SSet) : SSet where
  obj n := { t : T X n // WF t }
  map g t := ⟨tmap t.1 g, wf_tmap t.1 t.2 g⟩
  map_id t := Subtype.ext (tmap_id t.1)
  map_comp g f t := Subtype.ext (tmap_comp t.1 t.2 g f)

noncomputable def un (X : SSet) : SSetHom X (Fr X) where
  app _ x := ⟨.inn x, trivial⟩
  naturality _ _ := rfl

theorem hext {X Y : SSet} {f g : SSetHom X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f with
  | mk a _ => cases g with
    | mk b _ =>
      have : a = b := funext fun n => funext fun x => h n x
      subst this; rfl

theorem wfu_of {X : SSet} {n : Nat} {k : Fin (n + 2)} (v : SSetHom (horn (n + 1) k) (Fr X)) :
    WFu (fun j h => (v.app j h).1 : Raw X n k) :=
  ⟨fun j h => (v.app j h).2, fun _ _ g h => congrArg Subtype.val (v.naturality g h)⟩

open Classical in
noncomputable def cfa {X : SSet} {n : Nat} {k : Fin (n + 2)}
    (v : SSetHom (horn (n + 1) k) (Fr X)) (m : Nat) (F : SimpHom m (n + 1)) : (Fr X).obj m :=
  if h : InH k F then v.app m ⟨F, h⟩ else
    ⟨.fil n k (fun j h => (v.app j h).1) F h, wfu_of v⟩

theorem cfa_pos {X : SSet} {n : Nat} {k : Fin (n + 2)}
    (v : SSetHom (horn (n + 1) k) (Fr X)) {m : Nat} (F : SimpHom m (n+1)) (h : InH k F) :
    cfa v m F = v.app m ⟨F, h⟩ := dif_pos h
theorem cfa_neg {X : SSet} {n : Nat} {k : Fin (n + 2)}
    (v : SSetHom (horn (n + 1) k) (Fr X)) {m : Nat} (F : SimpHom m (n+1)) (h : ¬ InH k F) :
    cfa v m F = ⟨.fil n k (fun j h => (v.app j h).1) F h, wfu_of v⟩ := dif_neg h

theorem tmap_pos {X : SSet} {n m l : Nat} {k : Fin (n + 2)} (u : Raw X n k)
    (F : SimpHom m (n+1)) (hF : ¬ InH k F) (g : SimpHom l m) (h : InH k (SimpHom.comp F g)) :
    tmap (T.fil n k u F hF) g = u _ ⟨_, h⟩ := dif_pos h
theorem tmap_neg {X : SSet} {n m l : Nat} {k : Fin (n + 2)} (u : Raw X n k)
    (F : SimpHom m (n+1)) (hF : ¬ InH k F) (g : SimpHom l m) (h : ¬ InH k (SimpHom.comp F g)) :
    tmap (T.fil n k u F hF) g = T.fil n k u _ h := dif_neg h

noncomputable def cfill {X : SSet} {n : Nat} {k : Fin (n + 2)}
    (v : SSetHom (horn (n + 1) k) (Fr X)) : SSetHom (stdSimplex (n + 1)) (Fr X) where
  app m F := cfa v m F
  naturality {m m'} g F := by
    by_cases h : InH k F
    · have h' : InH k (SimpHom.comp F g) := inH_comp g h
      exact (cfa_pos v _ h').trans ((v.naturality g ⟨F, h⟩).trans
        (congrArg ((Fr X).map g) (cfa_pos v F h).symm))
    · refine Eq.trans ?_ (congrArg ((Fr X).map g) (cfa_neg v F h).symm)
      by_cases h' : InH k (SimpHom.comp F g)
      · refine (cfa_pos v _ h').trans (Subtype.ext ?_)
        exact (tmap_pos (fun j h => (v.app j h).1 : Raw X n k) F h g h').symm
      · refine (cfa_neg v _ h').trans (Subtype.ext ?_)
        exact (tmap_neg _ F h g h').symm

theorem cfill_pos {X : SSet} {n : Nat} {k : Fin (n + 2)}
    (v : SSetHom (horn (n + 1) k) (Fr X)) {m : Nat} (F : SimpHom m (n+1)) (h : InH k F) :
    (cfill v).app m F = v.app m ⟨F, h⟩ := cfa_pos v F h
theorem cfill_neg {X : SSet} {n : Nat} {k : Fin (n + 2)}
    (v : SSetHom (horn (n + 1) k) (Fr X)) {m : Nat} (F : SimpHom m (n+1)) (h : ¬ InH k F) :
    (cfill v).app m F = ⟨.fil n k (fun j h => (v.app j h).1) F h, wfu_of v⟩ := cfa_neg v F h

noncomputable def canon (X : SSet) : ClovenKanComplex (Fr X) where
  fill v := ⟨cfill v, hext fun _ x => cfill_pos v x.1 x.2⟩

def mkh {X : SSet} {n : Nat} {k : Fin (n + 2)} (u : Raw X n k) (w : WFu u) :
    SSetHom (horn (n + 1) k) (Fr X) where
  app j h := ⟨u j h, w.1 j h⟩
  naturality g h := Subtype.ext (w.2 _ _ g h)

/-! generic evaluation -/
section gen
variable {X Y : SSet} (f : SSetHom X Y)
  (D : ∀ (n : Nat) (k : Fin (n + 2)), Raw X n k → SSetHom (horn (n + 1) k) Y →
    SSetHom (stdSimplex (n + 1)) Y → Prop)
  (Q : ∀ m : Nat, T X m → Y.obj m → Prop)

def Ev : {m : Nat} → T X m → Y.obj m → Prop
  | m, .inn x, y => y = f.app m x
  | m, .fil n k u F _, y => ∃ v l, (∀ j h, Ev (u j h) (v.app j h)) ∧ D n k u v l ∧ y = l.app m F

structure Hyp : Prop where
  d1 : ∀ n k u v l, D n k u v l → ∀ j h, l.app j h.1 = v.app j h
  d2 : ∀ n k u v l l', D n k u v l → D n k u v l' → l = l'
  d3 : ∀ n k u v, WFu u → (∀ j h, Q j (u j h) (v.app j h)) → ∃ l, D n k u v l
  q1 : ∀ m x, Q m (.inn x) (f.app m x)
  q2 : ∀ n k u v l, D n k u v l → ∀ m F hF, Q m (.fil n k u F hF) (l.app m F)

variable {f D Q}

theorem ev_main (H : Hyp f D Q) {m : Nat} (t : T X m) : WF t →
    (∃ y, Ev f D t y) ∧ (∀ y y', Ev f D t y → Ev f D t y' → y = y') ∧
    (∀ y, Ev f D t y → Q m t y) ∧
    (∀ y j (g : SimpHom j m), Ev f D t y → Ev f D (tmap t g) (Y.map g y)) := by
  induction t with
  | inn x =>
    intro _
    refine ⟨⟨_, rfl⟩, fun y y' h h' => h.trans h'.symm, ?_, ?_⟩
    · intro y h; cases h; exact H.q1 _ _
    · intro y j g h; cases h; exact (f.naturality g x).symm
  | fil n k u F hF ih =>
    intro w
    have ih' := fun j h => ih j h (w.1 j h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · let v : SSetHom (horn (n + 1) k) Y :=
        { app := fun j h => Classical.choose (ih' j h).1
          naturality := fun {j j'} g h => by
            apply (ih' j _).2.1 _ _ (Classical.choose_spec (ih' j _).1)
            have := (ih' j' h).2.2.2 _ _ g (Classical.choose_spec (ih' j' h).1)
            rw [← w.2 _ _ g h] at this
            exact this }
      have hv : ∀ j h, Ev f D (u j h) (v.app j h) := fun j h => Classical.choose_spec (ih' j h).1
      obtain ⟨l, hl⟩ := H.d3 n k u v w (fun j h => (ih' j h).2.2.1 _ (hv j h))
      exact ⟨_, v, l, hv, hl, rfl⟩
    · rintro y y' ⟨v, l, hv, hl, rfl⟩ ⟨v', l', hv', hl', rfl⟩
      have : v = v' := hext fun j h => (ih' j h).2.1 _ _ (hv j h) (hv' j h)
      subst this
      rw [H.d2 _ _ _ _ _ _ hl hl']
    · rintro y ⟨v, l, hv, hl, rfl⟩
      exact H.q2 _ _ _ _ _ hl _ _ _
    · rintro y j g ⟨v, l, hv, hl, rfl⟩
      rw [← l.naturality g F]
      by_cases h : InH k (SimpHom.comp F g)
      · have e1 : tmap (T.fil n k u F hF) g = u _ ⟨_, h⟩ := dif_pos h
        rw [e1]
        have := H.d1 _ _ _ _ _ hl _ ⟨_, h⟩
        have h2 := hv _ ⟨_, h⟩
        rw [← this] at h2
        exact h2
      · have e1 : tmap (T.fil n k u F hF) g = T.fil n k u _ h := dif_neg h
        rw [e1]
        exact ⟨v, l, hv, hl, rfl⟩

noncomputable def evh (H : Hyp f D Q) : SSetHom (Fr X) Y where
  app _ t := Classical.choose (ev_main H t.1 t.2).1
  naturality {m n} g t :=
    (ev_main H _ (wf_tmap t.1 t.2 g)).2.1 _ _ (Classical.choose_spec
      (ev_main H _ (wf_tmap t.1 t.2 g)).1)
      ((ev_main H t.1 t.2).2.2.2 _ _ g (Classical.choose_spec (ev_main H t.1 t.2).1))

theorem evh_spec (H : Hyp f D Q) {m : Nat} (t : (Fr X).obj m) : Ev f D t.1 ((evh H).app m t) :=
  Classical.choose_spec (ev_main H t.1 t.2).1
end gen

def DK {X Y : SSet} (c : ClovenKanComplex Y) (n : Nat) (k : Fin (n + 2)) (_ : Raw X n k)
    (v : SSetHom (horn (n + 1) k) Y) (l : SSetHom (stdSimplex (n + 1)) Y) : Prop :=
  l = (c.fill v).1

theorem hypK {X Y : SSet} (c : ClovenKanComplex Y) (f : SSetHom X Y) :
    Hyp f (DK c) (fun _ _ _ => True) where
  d1 := by
    rintro n k u v l rfl j h
    exact congrArg (fun z => z.app j h) (c.fill v).2
  d2 := by rintro n k u v l l' rfl rfl; rfl
  d3 := fun _ _ _ _ _ _ => ⟨_, rfl⟩
  q1 := fun _ _ => trivial
  q2 := fun _ _ _ _ _ _ _ _ _ => trivial

noncomputable def ex {X Y : SSet} (c : ClovenKanComplex Y) (f : SSetHom X Y) : SSetHom (Fr X) Y :=
  evh (hypK c f)

def IsH {X Y : SSet} (c : ClovenKanComplex X) (d : ClovenKanComplex Y) (g : SSetHom X Y) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)) (v : SSetHom (horn (n + 1) k) X),
    SSetHom.comp g (c.fill v).1 = (d.fill (SSetHom.comp g v)).1

theorem IsH.comp {X Y Z : SSet} {c : ClovenKanComplex X} {d : ClovenKanComplex Y}
    {e : ClovenKanComplex Z} {g : SSetHom Y Z} {f : SSetHom X Y} (hg : IsH d e g) (hf : IsH c d f) :
    IsH c e (SSetHom.comp g f) := by
  intro n k v
  have h1 := congrArg (SSetHom.comp g) (hf n k v)
  exact h1.trans (hg n k _)

theorem ex_un {X Y : SSet} (c : ClovenKanComplex Y) (f : SSetHom X Y) :
    SSetHom.comp (ex c f) (un X) = f :=
  hext fun n x => evh_spec (hypK c f) ((un X).app n x)

theorem ex_isH {X Y : SSet} (c : ClovenKanComplex Y) (f : SSetHom X Y) :
    IsH (canon X) c (ex c f) := by
  intro n k v
  apply hext
  intro m F
  by_cases h : InH k F
  · have h1 := congrArg (fun z => z.app m ⟨F, h⟩) (c.fill (SSetHom.comp (ex c f) v)).2
    exact (congrArg ((ex c f).app m) (cfill_pos v F h)).trans h1.symm
  · refine (congrArg ((ex c f).app m) (cfill_neg v F h)).trans ?_
    obtain ⟨v', l, hv, hl, e⟩ := evh_spec (hypK c f)
      (⟨.fil n k (fun j h => (v.app j h).1) F h, wfu_of v⟩ : (Fr X).obj m)
    have : v' = SSetHom.comp (ex c f) v := hext fun j h =>
      (ev_main (hypK c f) _ (v.app j h).2).2.1 _ _ (hv j h) (evh_spec (hypK c f) (v.app j h))
    subst this
    cases hl
    exact e

theorem ex_uniq {X Y : SSet} (c : ClovenKanComplex Y) {g g' : SSetHom (Fr X) Y}
    (hg : IsH (canon X) c g) (hg' : IsH (canon X) c g')
    (h : SSetHom.comp g (un X) = SSetHom.comp g' (un X)) : g = g' := by
  apply hext
  intro m t
  obtain ⟨t, w⟩ := t
  induction t with
  | inn x => exact congrArg (fun z => z.app _ x) h
  | fil n k u F hF ih =>
    have e : SSetHom.comp g (mkh u w) = SSetHom.comp g' (mkh u w) :=
      hext fun j h => ih j h (w.1 j h)
    have h1 := hg n k (mkh u w)
    have h2 := hg' n k (mkh u w)
    rw [e, ← h2] at h1
    have h3 := congrArg (fun z => z.app _ F) h1
    have h4 := cfill_neg (mkh u w) F hF
    change g.app _ ((cfill (mkh u w)).app _ F) = g'.app _ ((cfill (mkh u w)).app _ F) at h3
    rw [h4] at h3
    exact h3

theorem isH_id {X : SSet} (c : ClovenKanComplex X) : IsH c c (SSetHom.id X) := fun _ _ _ => rfl

theorem un_app {X Y Z : SSet} {a b : SSetHom X Y} (h : a = b) (f : SSetHom Z X) :
   SSetHom.comp a f = SSetHom.comp b f := by rw [h]
theorem ap_un {X Y Z : SSet} {a b : SSetHom X Y} (h : a = b) (f : SSetHom Y Z) :
   SSetHom.comp f a = SSetHom.comp f b := by rw [h]

noncomputable def fmap {X Y : SSet} (f : SSetHom X Y) : SSetHom (Fr X) (Fr Y) :=
  ex (canon Y) (SSetHom.comp (un Y) f)
noncomputable def fmu (X : SSet) : SSetHom (Fr (Fr X)) (Fr X) := ex (canon X) (SSetHom.id _)
theorem fmap_un {X Y : SSet} (f : SSetHom X Y) :
    SSetHom.comp (fmap f) (un X) = SSetHom.comp (un Y) f := ex_un _ _
theorem fmu_un (X : SSet) : SSetHom.comp (fmu X) (un (Fr X)) = SSetHom.id (Fr X) := ex_un _ _
theorem fmap_h {X Y : SSet} (f : SSetHom X Y) : IsH (canon X) (canon Y) (fmap f) := ex_isH _ _
theorem fmu_h (X : SSet) : IsH (canon (Fr X)) (canon X) (fmu X) := ex_isH _ _

noncomputable def KM : SSetMonad where
  obj := Fr
  map := fmap
  map_id X := ex_uniq (canon X) (fmap_h _) (isH_id _) (fmap_un _)
  map_comp {X Y Z} g f := ex_uniq (canon Z) (fmap_h _) ((fmap_h g).comp (fmap_h f))
    ((fmap_un _).trans ((un_app (fmap_un g) f).symm.trans (ap_un (fmap_un f) (fmap g)).symm))
  unit := un
  unit_nat f := fmap_un f
  mult := fmu
  mult_nat {X Y} f := ex_uniq (canon Y) ((fmap_h f).comp (fmu_h X)) ((fmu_h Y).comp (fmap_h _))
    ((ap_un (fmu_un X) (fmap f)).trans
      ((un_app (fmu_un Y) (fmap f)).symm.trans (ap_un (fmap_un (fmap f)) (fmu Y)).symm))
  left_unit X := fmu_un X
  right_unit X := ex_uniq (canon X) ((fmu_h X).comp (fmap_h _)) (isH_id _)
    ((ap_un (fmap_un (un X)) (fmu X)).trans (un_app (fmu_un X) (un X)))
  assoc X := ex_uniq (canon X) ((fmu_h X).comp (fmu_h _)) ((fmu_h X).comp (fmap_h _))
    ((ap_un (fmu_un (Fr X)) (fmu X)).trans
      ((un_app (fmu_un X) (fmu X)).symm.trans (ap_un (fmap_un (fmu X)) (fmu X)).symm))

noncomputable def a2c {X : SSet} (a : SSetMonadAlg KM X) : ClovenKanComplex X where
  fill v := ⟨SSetHom.comp a.act ((canon X).fill (SSetHom.comp (un X) v)).1, by
    have h := ap_un ((canon X).fill (SSetHom.comp (un X) v)).2 a.act
    exact h.trans (un_app a.unit_law v)⟩

theorem a2c_h {X : SSet} (a : SSetMonadAlg KM X) : IsH (canon X) (a2c a) a.act := by
  intro n k v
  have h := un_app a.assoc_law ((canon (Fr X)).fill (SSetHom.comp (un (Fr X)) v)).1
  have h1 := ap_un (fmu_h X n k (SSetHom.comp (un (Fr X)) v)) a.act
  have h2 := ap_un (fmap_h a.act n k (SSetHom.comp (un (Fr X)) v)) a.act
  have e1 : SSetHom.comp (fmu X) (SSetHom.comp (un (Fr X)) v) = v := un_app (fmu_un X) v
  have e2 : SSetHom.comp (fmap a.act) (SSetHom.comp (un (Fr X)) v) =
    SSetHom.comp (un X) (SSetHom.comp a.act v) := un_app (fmap_un a.act) v
  rw [e1] at h1
  rw [e2] at h2
  exact h1.symm.trans (h.trans h2)

noncomputable def c2a {X : SSet} (c : ClovenKanComplex X) : SSetMonadAlg KM X where
  act := ex c (SSetHom.id X)
  unit_law := ex_un _ _
  assoc_law := ex_uniq c ((ex_isH _ _).comp (fmu_h X)) ((ex_isH _ _).comp (fmap_h _))
    ((ap_un (fmu_un X) (ex c (SSetHom.id X))).trans
      ((un_app (ex_un c (SSetHom.id X)) (ex c (SSetHom.id X))).symm.trans
        (ap_un (fmap_un (ex c (SSetHom.id X))) (ex c (SSetHom.id X))).symm))

theorem algext {X : SSet} {a b : SSetMonadAlg KM X} (h : a.act = b.act) : a = b := by
  cases a; cases b; cases h; rfl

theorem part3a (X : SSet) : Nonempty (Bij (SSetMonadAlg KM X) (ClovenKanComplex X)) := by
  refine ⟨⟨a2c, c2a, ?_, ?_⟩⟩
  · intro a
    exact algext (ex_uniq (a2c a) (ex_isH _ _) (a2c_h a) ((ex_un _ _).trans a.unit_law.symm))
  · intro c
    cases c with
    | mk fl =>
      unfold a2c
      congr 1
      funext n k v
      apply Subtype.ext
      have h := ex_isH ⟨fl⟩ (SSetHom.id X) n k (SSetHom.comp (un X) v)
      have e : SSetHom.comp (ex ⟨fl⟩ (SSetHom.id X)) (SSetHom.comp (un X) v) = v :=
        un_app (ex_un ⟨fl⟩ (SSetHom.id X)) v
      rw [e] at h
      exact h

theorem part3b (X E B : SSet) (p : SSetHom E B) (hc : Nonempty (ClovenKanFib p)) :
    HasLLP (un X) p := by
  obtain ⟨c⟩ := hc
  intro u V huv
  let D : ∀ (n : Nat) (k : Fin (n + 2)), Raw X n k → SSetHom (horn (n + 1) k) E →
    SSetHom (stdSimplex (n + 1)) E → Prop := fun n k r v l =>
      ∃ (w : WFu r) (sq : HornSquare p n k), sq.top = v ∧
        sq.bot = SSetHom.comp V (cfill (mkh r w)) ∧ l = (c.fill sq).diag
  let Q : ∀ m : Nat, T X m → E.obj m → Prop := fun m t y =>
    ∀ w : WF t, p.app m y = V.app m ⟨t, w⟩
  have H : Hyp u D Q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro n k r v l ⟨w, sq, rfl, hb, rfl⟩ j h
      exact congrArg (fun z => z.app j h) (c.fill sq).top_comm
    · rintro n k r v l l' ⟨w, sq, h1, hb, rfl⟩ ⟨w', sq', h1', hb', rfl⟩
      have : sq = sq' := by
        cases sq; cases sq'
        cases h1; cases h1'; cases hb; cases hb'; rfl
      rw [this]
    · intro n k r v w hq
      refine ⟨_, w, ⟨v, SSetHom.comp V (cfill (mkh r w)), ?_⟩, rfl, rfl, rfl⟩
      apply hext
      intro j h
      refine (hq j h (w.1 j h)).trans ?_
      exact congrArg (V.app j) (cfill_pos (mkh r w) h.1 h.2).symm
    · intro m x w
      exact congrArg (fun z => z.app m x) huv
    · rintro n k r v l ⟨w, sq, rfl, hb, rfl⟩ m F hF w'
      have h1 := congrArg (fun z => z.app m F) (c.fill sq).bot_comm
      rw [hb] at h1
      exact h1.trans (congrArg (V.app m) (cfill_neg (mkh r w) F hF))
  refine ⟨evh H, ?_, ?_⟩
  · exact hext fun n x => evh_spec H ((un X).app n x)
  · exact hext fun n t => (ev_main H t.1 t.2).2.2.1 _ (evh_spec H t) t.2

/-! part 4 -/
theorem part4a : ¬ Nonempty (ClovenKanComplex (horn 2 ⟨1, by omega⟩)) := by
  rintro ⟨c⟩
  obtain ⟨l, hl⟩ := c.fill (n := 1) (k := ⟨1, by omega⟩) (SSetHom.id (horn 2 ⟨1, by omega⟩))
  have key : ∀ a : Fin 3, (l.app 2 (SimpHom.id 2)).1.toFun a = a := by
    intro a
    let v : SimpHom 0 2 := ⟨fun _ => a, fun _ _ _ => Nat.le_refl _⟩
    have hv : InH (⟨1, by omega⟩ : Fin 3) v := by
      have : ∀ a : Fin 3, ∃ j : Fin 3, j ≠ ⟨1, by omega⟩ ∧ a ≠ j := by decide
      obtain ⟨j, h1, h2⟩ := this a
      exact ⟨j, h1, fun _ => h2⟩
    have h1 := congrArg (fun z => (z.app 0 ⟨v, hv⟩).1.toFun 0) hl
    have h2 := congrArg (fun z => z.1.toFun 0) (l.naturality v (SimpHom.id 2))
    exact h2.symm.trans h1
  obtain ⟨j, _, hm⟩ := (l.app 2 (SimpHom.id 2)).2
  exact hm j (key j)

theorem part4b : Nonempty (ClovenKanComplex terminalSSet) :=
  ⟨⟨fun _ => ⟨⟨fun _ _ => (), fun _ _ => rfl⟩, hext fun _ _ => rfl⟩⟩⟩

/-! part 2 -/
def ner (N : Nat) (le : Fin N → Fin N → Bool) : SSet where
  obj m := { c : Fin (m + 1) → Fin N // ∀ i j : Fin (m + 1), i.val ≤ j.val → le (c i) (c j) = true }
  map f c := ⟨fun i => c.1 (f.toFun i), fun i j h => c.2 _ _ (f.monotone i j h)⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

def pleB (a b : Fin 5) : Bool :=
  a = b || (a = 0 && b = 1) || (a = 2 && b = 1) || (a = 2 && b = 3) || (a = 4 && b = 3)
def qleB (a b : Fin 3) : Bool := a = b || b = 2
abbrev NP := ner 5 pleB
abbrev NQ := ner 3 qleB

def nmap {N M : Nat} {l : Fin N → Fin N → Bool} {l' : Fin M → Fin M → Bool} (f : Fin N → Fin M)
    (h : ∀ a b, l a b = true → l' (f a) (f b) = true) : SSetHom (ner N l) (ner M l') where
  app _ c := ⟨fun i => f (c.1 i), fun i j hij => h _ _ (c.2 i j hij)⟩
  naturality _ _ := rfl

def f1v (a : Fin 5) : Fin 3 := if a = 0 then 0 else if a = 4 then 1 else 2
def f2v (a : Fin 5) : Fin 3 := if a = 0 then 0 else if a = 1 then 2 else 1
def F1 : SSetHom NP NQ := nmap f1v (by decide +kernel)
def F2 : SSetHom NP NQ := nmap f2v (by decide +kernel)

def q (S : NonemptySub 1) : Fin 3 := if S.mem 0 = true then (if S.mem 1 = true then 2 else 0) else 1

theorem q_mono (S U : NonemptySub 1) (h : NonemptySub.le S U) : qleB (q S) (q U) = true := by
  have h0 := h 0
  have h1 := h 1
  obtain ⟨i, hi⟩ := S.nonempty
  have : S.mem 0 = true ∨ S.mem 1 = true := by
    rcases i with ⟨_ | _ | i, hlt⟩
    · exact Or.inl hi
    · exact Or.inr hi
    · omega
  unfold q
  revert h0 h1 this
  cases S.mem 0 <;> cases S.mem 1 <;> cases U.mem 0 <;> cases U.mem 1 <;> decide

def phi : (Ex NQ).obj 1 :=
  { app := fun _ c => ⟨fun i => q (c.1 i), fun i j h => q_mono _ _ (c.2 i j h)⟩
    naturality := fun _ _ => rfl }

def fl {m : Nat} (c : Fin (m + 1) → NonemptySub 1) (D : NonemptySub m) (a : Fin 3) : Prop :=
  ∃ j, D.mem j = true ∧ q (c j) = a

open Classical in
noncomputable def nd {m : Nat} (c : Fin (m + 1) → NonemptySub 1) (D : NonemptySub m) : Fin 5 :=
  if fl c D 0 then (if fl c D 2 then 1 else 0)
  else if fl c D 1 then (if fl c D 2 then 3 else 4) else 2

theorem fl_or {m : Nat} (c : Fin (m + 1) → NonemptySub 1) (D : NonemptySub m) :
    fl c D 0 ∨ fl c D 1 ∨ fl c D 2 := by
  obtain ⟨i, hi⟩ := D.nonempty
  have : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases this (q (c i)) with h | h | h
  · exact Or.inl ⟨i, hi, h⟩
  · exact Or.inr (Or.inl ⟨i, hi, h⟩)
  · exact Or.inr (Or.inr ⟨i, hi, h⟩)

theorem fl_ex {m : Nat} (c : (sdSimplex 1).obj m) (D : NonemptySub m) :
    ¬ (fl c.1 D 0 ∧ fl c.1 D 1) := by
  rintro ⟨⟨i, _, hi⟩, j, _, hj⟩
  rcases Nat.le_total i.val j.val with h | h
  · have := q_mono _ _ (c.2 i j h)
    rw [hi, hj] at this
    exact absurd this (by decide)
  · have := q_mono _ _ (c.2 j i h)
    rw [hi, hj] at this
    exact absurd this (by decide)

theorem nd_mono {m : Nat} (c : (sdSimplex 1).obj m) (D D' : NonemptySub m)
    (h : NonemptySub.le D D') : pleB (nd c.1 D) (nd c.1 D') = true := by
  have h0 : ∀ a, fl c.1 D a → fl c.1 D' a := fun a ⟨j, hj, e⟩ => ⟨j, h j hj, e⟩
  have e := fl_ex c D'
  have o := fl_or c.1 D
  have h1 := h0 0
  have h2 := h0 1
  have h3 := h0 2
  clear h0
  unfold nd
  generalize fl c.1 D 0 = a0 at *
  generalize fl c.1 D 1 = a1 at *
  generalize fl c.1 D 2 = a2 at *
  generalize fl c.1 D' 0 = b0 at *
  generalize fl c.1 D' 1 = b1 at *
  generalize fl c.1 D' 2 = b2 at *
  by_cases p0 : a0 <;> by_cases p1 : a1 <;> by_cases p2 : a2 <;>
  by_cases r0 : b0 <;> by_cases r1 : b1 <;> by_cases r2 : b2 <;>
  first
  | (exfalso; simp_all; done)
  | (simp only [p0, p1, p2, r0, r1, r2, if_true, if_false]; decide)

theorem fl_img {m n : Nat} (g : SimpHom m n) (c : Fin (n + 1) → NonemptySub 1) (D : NonemptySub m)
    (a : Fin 3) : fl (fun i => c (g.toFun i)) D a ↔ fl c (nonemptySubImage g D) a := by
  constructor
  · rintro ⟨j, hj, e⟩
    refine ⟨g.toFun j, ?_, e⟩
    simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨j, List.mem_finRange j, hj, rfl⟩
  · rintro ⟨j, hj, e⟩
    simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨i, _, hi, rfl⟩ := hj
    exact ⟨i, hi, e⟩

theorem nd_img {m n : Nat} (g : SimpHom m n) (c : Fin (n + 1) → NonemptySub 1) (D : NonemptySub m) :
    nd (fun i => c (g.toFun i)) D = nd c (nonemptySubImage g D) := by
  have h := fun a => propext (fl_img g c D a)
  unfold nd
  rw [h 0, h 1, h 2]

noncomputable def psi : (Ex (Ex NP)).obj 1 where
  app m c :=
    { app := fun _ d => ⟨fun i => nd c.1 (d.1 i), fun i j h => nd_mono c _ _ (d.2 i j h)⟩
      naturality := fun _ _ => rfl }
  naturality g c := hext fun k d => Subtype.ext (funext fun i => nd_img g c.1 (d.1 i))

theorem max_mem {r : Nat} (S : NonemptySub r) : S.mem (maxVertex S) = true := by
  have haux : ∀ (k : Nat) (hk : k < r + 1)
      (hS : ∃ a : Fin (r + 1), a.val ≤ k ∧ S.mem a = true),
      S.mem (maxVertexAux r S.mem k hk hS) = true := by
    intro k
    induction k with
    | zero =>
      intro hk hS
      rcases hS with ⟨a, ha, hpa⟩
      have ha0 : a = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha)
      rw [ha0] at hpa
      exact hpa
    | succ k ih =>
      intro hk hS
      dsimp only [maxVertexAux]
      split
      · assumption
      · exact ih _ _
  exact haux r (Nat.lt_succ_self r) _

theorem max_ge {r : Nat} (S : NonemptySub r) (i : Fin (r + 1))
    (hi : S.mem i = true) : i.val ≤ (maxVertex S).val := by
  have haux : ∀ (k : Nat) (hk : k < r + 1)
      (hS : ∃ a : Fin (r + 1), a.val ≤ k ∧ S.mem a = true),
      i.val ≤ k → i.val ≤ (maxVertexAux r S.mem k hk hS).val := by
    intro k
    induction k with
    | zero => intro hk hS hle; exact hle
    | succ k ih =>
      intro hk hS hle
      dsimp only [maxVertexAux]
      split
      · exact hle
      · rename_i hp
        apply ih
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Nat.le_of_lt_succ hlt
        · exfalso
          have hfin : i = ⟨k + 1, hk⟩ := Fin.ext heq
          rw [hfin] at hi
          exact hp hi
  exact haux r (Nat.lt_succ_self r) _ (Nat.le_of_lt_succ i.isLt)

theorem key1 {m : Nat} (c : (sdSimplex 1).obj m) (D : NonemptySub m) :
    f1v (nd c.1 D) = q (c.1 (maxVertex D)) := by
  have hm : fl c.1 D (q (c.1 (maxVertex D))) := ⟨_, max_mem D, rfl⟩
  have hle : ∀ a, fl c.1 D a → qleB a (q (c.1 (maxVertex D))) = true := by
    rintro a ⟨j, hj, rfl⟩
    exact q_mono _ _ (c.2 _ _ (max_ge D j hj))
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  clear hle
  generalize q (c.1 (maxVertex D)) = a at *
  have : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  unfold nd
  rcases this a with rfl | rfl | rfl
  · have n1 : ¬ fl c.1 D 1 := fun h => absurd (h1 h) (by decide)
    have n2 : ¬ fl c.1 D 2 := fun h => absurd (h2 h) (by decide)
    simp only [hm, n2, if_true, if_false]; decide
  · have n1 : ¬ fl c.1 D 0 := fun h => absurd (h0 h) (by decide)
    have n2 : ¬ fl c.1 D 2 := fun h => absurd (h2 h) (by decide)
    simp only [hm, n1, n2, if_true, if_false]; decide
  · by_cases a0 : fl c.1 D 0 <;> by_cases a1 : fl c.1 D 1 <;>
      simp only [hm, a0, a1, if_true, if_false] <;> decide

theorem max_q (S : NonemptySub 1) : maxVertex S = if q S = 0 then 0 else 1 := by
  have h := max_mem S
  have h1 := max_ge S 1
  have : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  unfold q
  rcases this (maxVertex S) with e | e
  · rw [e] at h h1 ⊢
    have n : ¬ S.mem 1 = true := fun h => absurd (h1 h) (by decide)
    rw [if_pos h, if_neg n]; rfl
  · rw [e] at h ⊢
    rw [if_pos h]
    split <;> decide

open Classical in
theorem q_eq (S : NonemptySub 1) (a b : Prop) (i0 : S.mem 0 = true ↔ a) (i1 : S.mem 1 = true ↔ b) :
    q S = if a then (if b then 2 else 0) else 1 := by
  unfold q
  by_cases p : a
  · rw [if_pos p, if_pos (i0.mpr p)]
    by_cases r : b
    · rw [if_pos r, if_pos (i1.mpr r)]
    · rw [if_neg r, if_neg (fun h => r (i1.mp h))]
  · rw [if_neg p, if_neg (fun h => p (i0.mp h))]

theorem key2 {m : Nat} (c : (sdSimplex 1).obj m) (D : NonemptySub m) :
    f2v (nd c.1 D) = q (nonemptySubImage ((lastVertex 1).app m c) D) := by
  have i0 : (nonemptySubImage ((lastVertex 1).app m c) D).mem 0 = true ↔ fl c.1 D 0 := by
    simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, lastVertex, max_q]
    constructor
    · rintro ⟨j, _, hj, e⟩
      refine ⟨j, hj, ?_⟩
      by_cases h : q (c.1 j) = 0
      · exact h
      · rw [if_neg h] at e; exact absurd e (by decide)
    · rintro ⟨j, hj, e⟩
      exact ⟨j, List.mem_finRange j, hj, if_pos e⟩
  have i1 : (nonemptySubImage ((lastVertex 1).app m c) D).mem 1 = true ↔ fl c.1 D 1 ∨ fl c.1 D 2 := by
    simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, lastVertex, max_q]
    constructor
    · rintro ⟨j, _, hj, e⟩
      have : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases this (q (c.1 j)) with h | h | h
      · rw [if_pos h] at e; exact absurd e (by decide)
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr ⟨j, hj, h⟩
    · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
      · exact ⟨j, List.mem_finRange j, hj, by rw [e]; decide⟩
      · exact ⟨j, List.mem_finRange j, hj, by rw [e]; decide⟩
  have e := fl_ex c D
  have o := fl_or c.1 D
  rw [q_eq _ _ _ i0 i1]
  unfold nd
  clear i0 i1
  generalize fl c.1 D 0 = a0 at *
  generalize fl c.1 D 1 = a1 at *
  generalize fl c.1 D 2 = a2 at *
  by_cases p0 : a0 <;> by_cases p1 : a1 <;> by_cases p2 : a2 <;>
  first
  | (exfalso; simp_all; done)
  | (simp only [p0, p1, p2, if_true, if_false, or_self, or_true, true_or]; decide)

def edge : (sdSimplex 1).obj 1 :=
  ⟨fun i => if i = 0 then ⟨fun j => decide (j = 1), 1, rfl⟩ else ⟨fun _ => true, 1, rfl⟩, by
    intro i j hij x hx
    by_cases hj : j = 0
    · have hi : i = 0 := by subst hj; exact Fin.ext (Nat.le_zero.mp hij)
      subst hi; subst hj; exact hx
    · show (if j = 0 then _ else _ : NonemptySub 1).mem x = true
      rw [if_neg hj]⟩

theorem part2 : ¬ ∃ (μ : ∀ X : SSet, SSetHom (Ex (Ex X)) (Ex X)),
      (∀ {X Y : SSet} (f : SSetHom X Y),
        SSetHom.comp (μ Y) (ExMap (ExMap f)) = SSetHom.comp (ExMap f) (μ X)) ∧
      (∀ X : SSet, SSetHom.comp (μ X) (exUnit (Ex X)) = SSetHom.id (Ex X)) ∧
      (∀ X : SSet, SSetHom.comp (μ X) (ExMap (exUnit X)) = SSetHom.id (Ex X)) := by
  rintro ⟨μ, nat, lu, ru⟩
  have a1 : (ExMap (ExMap F1)).app 1 psi = (ExMap (exUnit NQ)).app 1 phi :=
    hext fun m c => hext fun k d => Subtype.ext (funext fun i => key1 c (d.1 i))
  have a2 : (ExMap (ExMap F2)).app 1 psi = (exUnit (Ex NQ)).app 1 phi :=
    hext fun m c => hext fun k d => Subtype.ext (funext fun i => key2 c (d.1 i))
  have b1 : (μ NQ).app 1 ((ExMap (ExMap F1)).app 1 psi) = SSetHom.comp F1 ((μ NP).app 1 psi) :=
    congrArg (fun z => z.app 1 psi) (nat F1)
  have b2 : (μ NQ).app 1 ((ExMap (ExMap F2)).app 1 psi) = SSetHom.comp F2 ((μ NP).app 1 psi) :=
    congrArg (fun z => z.app 1 psi) (nat F2)
  have c1 : (μ NQ).app 1 ((ExMap (exUnit NQ)).app 1 phi) = phi :=
    congrArg (fun z => z.app 1 phi) (ru NQ)
  have c2 : (μ NQ).app 1 ((exUnit (Ex NQ)).app 1 phi) = phi :=
    congrArg (fun z => z.app 1 phi) (lu NQ)
  rw [a1, c1] at b1
  rw [a2, c2] at b2
  generalize (μ NP).app 1 psi = e at b1 b2
  have d1 : q (edge.1 0) = f1v ((e.app 1 edge).1 0) :=
    congrArg (fun z : SSetHom (sdSimplex 1) NQ => (z.app 1 edge).1 0) b1
  have d2 : q (edge.1 1) = f2v ((e.app 1 edge).1 1) :=
    congrArg (fun z : SSetHom (sdSimplex 1) NQ => (z.app 1 edge).1 1) b2
  have d3 := (e.app 1 edge).2 0 1 (by decide)
  have fin : ∀ a b : Fin 5, pleB a b = true → 1 = f1v a → 2 = f2v b → False := by decide +kernel
  exact fin _ _ d3 d1 d2

/-! part 1 -/
theorem rc {α : Type} {H : α → Type} {a b : α} (h : a = b) (m : H a) :
    HEq (Eq.rec (motive := fun x _ => H x) m h : H b) m := by subst h; rfl

theorem rc2 {C : SmallCat} {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') (m : C.Hom a b)
    (m' : C.Hom a' b') (h : HEq m m') :
    Eq.rec (motive := fun a _ => C.Hom a b') (Eq.rec (motive := fun b _ => C.Hom a b) m hb) ha
      = m' := by
  subst ha; subst hb; exact eq_of_heq h

theorem hcomp (C : SmallCat) {x x' y y' z z' : C.Obj} (hx : x = x') (hy : y = y') (hz : z = z')
    {g : C.Hom y z} {g' : C.Hom y' z'} {f : C.Hom x y} {f' : C.Hom x' y'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst hx; subst hy; subst hz; cases hg; cases hf; rfl

theorem hinv (G : Groupoid) {x x' y y' : G.toCat.Obj} (hx : x = x') (hy : y = y')
    {f : G.toCat.Hom x y} {f' : G.toCat.Hom x' y'} (hf : HEq f f') :
    HEq (G.inv f) (G.inv f') := by
  subst hx; subst hy; cases hf; rfl

theorem hid (C : SmallCat) {x x' : C.Obj} (hx : x = x') : HEq (C.id x) (C.id x') := by
  subst hx; rfl

theorem hmap {C D : SmallCat} (F : Functor C D) {x x' y y' : C.Obj} (hx : x = x') (hy : y = y')
    {f : C.Hom x y} {f' : C.Hom x' y'} (hf : HEq f f') : HEq (F.map f) (F.map f') := by
  subst hx; subst hy; cases hf; rfl

def tr {C : SmallCat} {y a b : C.Obj} (h : a = b) (u : C.Hom y a) : C.Hom y b :=
  Eq.rec (motive := fun b _ => C.Hom y b) u h

theorem tr_heq {C : SmallCat} {y a b : C.Obj} (h : a = b) (u : C.Hom y a) : HEq (tr h u) u := by
  subst h; rfl

theorem canc1 (G : Groupoid) {x y z : G.toCat.Obj} (f : G.toCat.Hom x y) (g : G.toCat.Hom z x) :
    G.toCat.comp (G.inv f) (G.toCat.comp f g) = g := by
  rw [← G.toCat.assoc, G.inv_comp, G.toCat.id_comp]
theorem canc2 (G : Groupoid) {x y z : G.toCat.Obj} (f : G.toCat.Hom x y) (g : G.toCat.Hom z y) :
    G.toCat.comp f (G.toCat.comp (G.inv f) g) = g := by
  rw [← G.toCat.assoc, G.comp_inv, G.toCat.id_comp]
theorem inv_uniq (G : Groupoid) {x y : G.toCat.Obj} (f : G.toCat.Hom x y) (g : G.toCat.Hom y x)
    (h : G.toCat.comp g f = G.toCat.id x) : g = G.inv f := by
  rw [← G.toCat.comp_id g, ← G.comp_inv f, ← G.toCat.assoc, h, G.toCat.id_comp]
theorem inv_id (G : Groupoid) (x : G.toCat.Obj) : G.inv (G.toCat.id x) = G.toCat.id x :=
  (inv_uniq G _ _ (G.toCat.id_comp _)).symm
theorem inv_mul (G : Groupoid) {x y z : G.toCat.Obj} (g : G.toCat.Hom y z) (f : G.toCat.Hom x y) :
    G.inv (G.toCat.comp g f) = G.toCat.comp (G.inv f) (G.inv g) := by
  symm
  apply inv_uniq
  rw [G.toCat.assoc, canc1, G.inv_comp]
theorem map_inv {E G : Groupoid} (F : Functor E.toCat G.toCat) {x y : E.toCat.Obj}
    (f : E.toCat.Hom x y) : F.map (E.inv f) = G.inv (F.map f) := by
  apply inv_uniq
  rw [← F.map_comp, E.inv_comp, F.map_id]

theorem mualg (G : Groupoid) {p p' y y' z z' : G.toCat.Obj} (f : G.toCat.Hom p p')
    (u : G.toCat.Hom y p) (v : G.toCat.Hom z y) (u' : G.toCat.Hom y' p') (v' : G.toCat.Hom z' y') :
    G.toCat.comp (G.inv (G.toCat.comp u' v')) (G.toCat.comp f (G.toCat.comp u v)) =
      G.toCat.comp (G.inv v') (G.toCat.comp
        (G.toCat.comp (G.inv u') (G.toCat.comp f u)) v) := by
  simp only [inv_mul, G.toCat.assoc]

theorem conj_comp (E : Groupoid) {a b c a' b' c' : E.toCat.Obj} (lA : E.toCat.Hom a' a)
    (lB : E.toCat.Hom b' b) (lC : E.toCat.Hom c' c) (g : E.toCat.Hom b c) (f : E.toCat.Hom a b) :
    E.toCat.comp (E.inv lC) (E.toCat.comp (E.toCat.comp g f) lA) =
      E.toCat.comp (E.toCat.comp (E.inv lC) (E.toCat.comp g lB))
        (E.toCat.comp (E.inv lB) (E.toCat.comp f lA)) := by
  simp only [E.toCat.assoc, canc2]

theorem conj_map {E G : Groupoid} (F : Functor E.toCat G.toCat) {a b a' b' : E.toCat.Obj}
    (lA : E.toCat.Hom a' a) (lB : E.toCat.Hom b' b) (f : E.toCat.Hom a b) :
    F.map (E.toCat.comp (E.inv lB) (E.toCat.comp f lA)) =
      G.toCat.comp (G.inv (F.map lB)) (G.toCat.comp (F.map f) (F.map lA)) := by
  rw [F.map_comp, F.map_comp, map_inv]

section slice
variable {G : Groupoid}

theorem cm {X Y : SliceObj G} (F : SliceHom G X Y) {x y : X.E.toCat.Obj}
    (f : X.E.toCat.Hom x y) : HEq (Y.proj.map (F.functor.map f)) (X.proj.map f) :=
  ((rc (H := fun b => G.toCat.Hom (Y.proj.obj (F.functor.obj x)) b) (F.comm_obj y) _).symm.trans
    (rc (H := fun a => G.toCat.Hom a (X.proj.obj y)) (F.comm_obj x) _).symm).trans
    (heq_of_eq (F.comm_map f))

theorem sext {X Y : SliceObj G} {F K : SliceHom G X Y}
    (ho : ∀ x, F.functor.obj x = K.functor.obj x)
    (hm : ∀ (x y : X.E.toCat.Obj) (f : X.E.toCat.Hom x y), HEq (F.functor.map f) (K.functor.map f)) :
    F = K := by
  cases F with
  | mk F h1 h2 =>
    cases K with
    | mk K h3 h4 =>
      cases F with
      | mk o m _ _ =>
        cases K with
        | mk o' m' _ _ =>
          have e : o = o' := funext ho
          subst e
          have e : @m = @m' := by
            funext x y f
            exact eq_of_heq (hm x y f)
          subst e
          rfl

theorem seqm {X Y : SliceObj G} {F K : SliceHom G X Y} (h : F = K) {x y : X.E.toCat.Obj}
    (f : X.E.toCat.Hom x y) : HEq (F.functor.map f) (K.functor.map f) := by subst h; rfl
theorem seqo {X Y : SliceObj G} {F K : SliceHom G X Y} (h : F = K) (x : X.E.toCat.Obj) :
    F.functor.obj x = K.functor.obj x := by subst h; rfl

structure CO (X : SliceObj G) where
  x : X.E.toCat.Obj
  y : G.toCat.Obj
  u : G.toCat.Hom y (X.proj.obj x)

theorem coext {X : SliceObj G} {A B : CO X} (hx : A.x = B.x) (hy : A.y = B.y) (hu : HEq A.u B.u) :
    A = B := by
  cases A; cases B
  dsimp only at hx hy hu
  subst hx; subst hy; cases hu; rfl

def ME (X : SliceObj G) : SliceObj G where
  E :=
    { toCat :=
        { Obj := CO X
          Hom := fun A B => X.E.toCat.Hom A.x B.x
          id := fun A => X.E.toCat.id A.x
          comp := fun g f => X.E.toCat.comp g f
          id_comp := fun f => X.E.toCat.id_comp f
          comp_id := fun f => X.E.toCat.comp_id f
          assoc := fun h g f => X.E.toCat.assoc h g f }
      inv := fun f => X.E.inv f
      inv_comp := fun f => X.E.inv_comp f
      comp_inv := fun f => X.E.comp_inv f }
  proj :=
    { obj := fun A => A.y
      map := fun {A B} f => G.toCat.comp (G.inv B.u) (G.toCat.comp (X.proj.map f) A.u)
      map_id := fun A => by
        show G.toCat.comp (G.inv A.u) (G.toCat.comp (X.proj.map (X.E.toCat.id A.x)) A.u) = _
        rw [X.proj.map_id, G.toCat.id_comp, G.inv_comp]
      map_comp := fun {A B C} g f => by
        show G.toCat.comp (G.inv C.u) (G.toCat.comp (X.proj.map (X.E.toCat.comp g f)) A.u) = _
        rw [X.proj.map_comp]
        simp only [G.toCat.assoc, canc2] }

def Mmap {X Y : SliceObj G} (F : SliceHom G X Y) : SliceHom G (ME X) (ME Y) where
  functor :=
    { obj := fun A => ⟨F.functor.obj A.x, A.y, tr (F.comm_obj A.x).symm A.u⟩
      map := fun f => F.functor.map f
      map_id := fun A => F.functor.map_id A.x
      map_comp := fun g f => F.functor.map_comp g f }
  comm_obj _ := rfl
  comm_map {A B} f := eq_of_heq
    (hcomp G.toCat rfl (F.comm_obj B.x) rfl (hinv G rfl (F.comm_obj B.x) (tr_heq _ _))
      (hcomp G.toCat rfl (F.comm_obj A.x) (F.comm_obj B.x) (cm F f) (tr_heq _ _)))

def Mun (X : SliceObj G) : SliceHom G X (ME X) where
  functor :=
    { obj := fun x => ⟨x, X.proj.obj x, G.toCat.id _⟩
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj _ := rfl
  comm_map {x y} f := by
    show G.toCat.comp (G.inv (G.toCat.id _)) (G.toCat.comp (X.proj.map f) (G.toCat.id _)) = _
    rw [inv_id, G.toCat.id_comp, G.toCat.comp_id]

def Mmu (X : SliceObj G) : SliceHom G (ME (ME X)) (ME X) where
  functor :=
    { obj := fun A => ⟨A.x.x, A.y, G.toCat.comp A.x.u A.u⟩
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj _ := rfl
  comm_map {A B} f := mualg G (X.proj.map f) A.x.u A.u B.x.u B.u

def SM (G : Groupoid) : SliceMonad G where
  obj := ME
  map := Mmap
  map_id X := sext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  map_comp g f := sext
    (fun A => coext rfl rfl ((tr_heq _ _).trans ((tr_heq _ _).trans (tr_heq _ _)).symm))
    (fun _ _ _ => HEq.rfl)
  unit := Mun
  unit_nat f := sext
    (fun x => coext rfl (f.comm_obj x).symm ((tr_heq _ _).trans (hid _ (f.comm_obj x).symm)))
    (fun _ _ _ => HEq.rfl)
  mult := Mmu
  mult_nat f := sext
    (fun A => coext rfl rfl ((tr_heq _ _).trans
      (hcomp _ rfl rfl (f.comm_obj A.x.x).symm (tr_heq _ _).symm HEq.rfl)))
    (fun _ _ _ => HEq.rfl)
  left_unit X := sext (fun A => coext rfl rfl (heq_of_eq (G.toCat.comp_id _)))
    (fun _ _ _ => HEq.rfl)
  right_unit X := sext (fun A => coext rfl rfl (heq_of_eq (G.toCat.id_comp _)))
    (fun _ _ _ => HEq.rfl)
  assoc X := sext (fun A => coext rfl rfl (heq_of_eq (G.toCat.assoc _ _ _).symm))
    (fun _ _ _ => HEq.rfl)

variable {X : SliceObj G}

theorem aul (a : SliceMonadAlg G (SM G) X) (x : X.E.toCat.Obj) :
    a.act.functor.obj (⟨x, X.proj.obj x, G.toCat.id _⟩ : CO X) = x := seqo a.unit_law x

/-- action on morphisms with explicit endpoints -/
def am (a : SliceMonadAlg G (SM G) X) (A B : CO X) (f : X.E.toCat.Hom A.x B.x) :
    X.E.toCat.Hom (a.act.functor.obj A) (a.act.functor.obj B) :=
  a.act.functor.map (x := A) (y := B) f

theorem am_comp (a : SliceMonadAlg G (SM G) X) (A B C : CO X) (g : X.E.toCat.Hom B.x C.x)
    (f : X.E.toCat.Hom A.x B.x) :
    X.E.toCat.comp (am a B C g) (am a A B f) = am a A C (X.E.toCat.comp g f) :=
  (a.act.functor.map_comp (x := A) (y := B) (z := C) g f).symm

theorem am_congr (a : SliceMonadAlg G (SM G) X) {A A' B B' : CO X} (hA : A = A') (hB : B = B')
    {f : X.E.toCat.Hom A.x B.x} {f' : X.E.toCat.Hom A'.x B'.x} (hf : HEq f f') :
    HEq (am a A B f) (am a A' B' f') := by
  subst hA; subst hB; cases hf; rfl

theorem am_unit (a : SliceMonadAlg G (SM G) X) {x y : X.E.toCat.Obj} (f : X.E.toCat.Hom x y) :
    HEq (am a ⟨x, _, G.toCat.id _⟩ ⟨y, _, G.toCat.id _⟩ f) f := seqm a.unit_law f

def aL (a : SliceMonadAlg G (SM G) X) (A : CO X) :
    X.E.toCat.Hom (a.act.functor.obj A)
      (a.act.functor.obj (⟨A.x, X.proj.obj A.x, G.toCat.id _⟩ : CO X)) :=
  am a A ⟨A.x, X.proj.obj A.x, G.toCat.id _⟩ (X.E.toCat.id A.x)

theorem aL_comp (a : SliceMonadAlg G (SM G) X) (A : CO X) {z : G.toCat.Obj}
    (v : G.toCat.Hom z A.y) :
    HEq (aL a ⟨a.act.functor.obj A, z, tr (a.act.comm_obj A).symm v⟩)
      (am a ⟨A.x, z, G.toCat.comp A.u v⟩ A (X.E.toCat.id A.x)) := by
  have h := seqm a.assoc_law (x := (⟨A, z, v⟩ : CO (ME X)))
    (y := (⟨A, A.y, G.toCat.id _⟩ : CO (ME X))) (X.E.toCat.id A.x)
  have h1 : HEq (am a ⟨A.x, z, G.toCat.comp A.u v⟩ ⟨A.x, A.y, G.toCat.comp A.u (G.toCat.id _)⟩
      (X.E.toCat.id A.x))
    (am a ⟨a.act.functor.obj A, z, tr (a.act.comm_obj A).symm v⟩
      ⟨a.act.functor.obj A, A.y, tr (a.act.comm_obj A).symm (G.toCat.id _)⟩
      (am a A A (X.E.toCat.id A.x))) := h
  have h2 : am a A A (X.E.toCat.id A.x) = X.E.toCat.id _ := a.act.functor.map_id A
  rw [h2] at h1
  have e1 : (⟨A.x, A.y, G.toCat.comp A.u (G.toCat.id _)⟩ : CO X) = A :=
    coext rfl rfl (heq_of_eq (G.toCat.comp_id _))
  have e2 : (⟨a.act.functor.obj A, X.proj.obj (a.act.functor.obj A), G.toCat.id _⟩ : CO X) =
      ⟨a.act.functor.obj A, A.y, tr (a.act.comm_obj A).symm (G.toCat.id _)⟩ :=
    coext rfl (a.act.comm_obj A) ((hid _ (a.act.comm_obj A)).trans (tr_heq _ _).symm)
  exact (am_congr a rfl e2 HEq.rfl).trans (h1.symm.trans (am_congr a rfl e1 HEq.rfl))

def a2s (a : SliceMonadAlg G (SM G) X) : SplitClovenFib G X where
  liftObj x {y} u := a.act.functor.obj (⟨x, y, u⟩ : CO X)
  liftObj_proj x {y} u := a.act.comm_obj (⟨x, y, u⟩ : CO X)
  liftMor x {y} u := tr (aul a x) (aL a ⟨x, y, u⟩)
  liftMor_proj x {y} u := eq_of_heq
    ((rc (H := fun a => G.toCat.Hom a (X.proj.obj x)) _ _).trans
      ((hmap X.proj rfl (aul a x).symm (tr_heq _ _)).trans
        ((cm a.act (x := (⟨x, y, u⟩ : CO X)) (y := (⟨x, _, G.toCat.id _⟩ : CO X))
          (X.E.toCat.id x)).trans (heq_of_eq (by
            show G.toCat.comp (G.inv (G.toCat.id _))
              (G.toCat.comp (X.proj.map (X.E.toCat.id x)) u) = u
            rw [inv_id, X.proj.map_id, G.toCat.id_comp, G.toCat.id_comp])))))
  liftObj_id x := aul a x
  liftMor_id x := eq_of_heq
    ((rc (H := fun a => X.E.toCat.Hom a x) _ _).trans ((tr_heq _ _).trans (am_unit a _)))
  liftObj_comp x {y z} u v := (seqo a.assoc_law (⟨⟨x, y, u⟩, z, v⟩ : CO (ME X))).symm
  liftMor_comp x {y z} u v := eq_of_heq
    ((rc (H := fun a => X.E.toCat.Hom a x) _ _).trans
      ((hcomp X.E.toCat (seqo a.assoc_law (⟨⟨x, y, u⟩, z, v⟩ : CO (ME X))).symm rfl
        (aul a x).symm (tr_heq _ _) ((tr_heq _ _).trans (aL_comp a ⟨x, y, u⟩ v))).trans
        ((heq_of_eq ((am_comp a ⟨x, z, G.toCat.comp u v⟩ ⟨x, y, u⟩ ⟨x, _, G.toCat.id _⟩
          (X.E.toCat.id x) (X.E.toCat.id x)).trans
          (congrArg (am a ⟨x, z, G.toCat.comp u v⟩ ⟨x, _, G.toCat.id _⟩)
            (X.E.toCat.id_comp (X.E.toCat.id x))))).trans (tr_heq _ _).symm)))

theorem lmp (s : SplitClovenFib G X) (A : CO X) :
    HEq (X.proj.map (s.liftMor A.x A.u)) A.u :=
  (rc (H := fun a => G.toCat.Hom a (X.proj.obj A.x)) (s.liftObj_proj A.x A.u) _).symm.trans
    (heq_of_eq (s.liftMor_proj A.x A.u))

theorem lmi (s : SplitClovenFib G X) (x : X.E.toCat.Obj) :
    HEq (s.liftMor x (G.toCat.id (X.proj.obj x))) (X.E.toCat.id x) :=
  (rc (H := fun a => X.E.toCat.Hom a x) (s.liftObj_id x) _).symm.trans
    (heq_of_eq (s.liftMor_id x))

theorem lmc (s : SplitClovenFib G X) (A : CO X) {z : G.toCat.Obj} (v : G.toCat.Hom z A.y) :
    HEq (s.liftMor A.x (G.toCat.comp A.u v))
     (X.E.toCat.comp (s.liftMor A.x A.u)
      (s.liftMor (s.liftObj A.x A.u) (tr (s.liftObj_proj A.x A.u).symm v))) :=
  (heq_of_eq (s.liftMor_comp A.x A.u v)).symm.trans
    (rc (H := fun a => X.E.toCat.Hom a A.x) (s.liftObj_comp A.x A.u v) _)

def sact (s : SplitClovenFib G X) : SliceHom G (ME X) X where
  functor :=
    { obj := fun A => s.liftObj A.x A.u
      map := fun {A B} f => X.E.toCat.comp (X.E.inv (s.liftMor B.x B.u))
        (X.E.toCat.comp f (s.liftMor A.x A.u))
      map_id := fun A => by
        show X.E.toCat.comp _ (X.E.toCat.comp (X.E.toCat.id A.x) _) = _
        rw [X.E.toCat.id_comp, X.E.inv_comp]
      map_comp := fun {A B C} g f => conj_comp X.E (s.liftMor A.x A.u) (s.liftMor B.x B.u)
        (s.liftMor C.x C.u) g f }
  comm_obj A := s.liftObj_proj A.x A.u
  comm_map {A B} f := rc2 _ _ _ _ (by
    show HEq (X.proj.map (X.E.toCat.comp (X.E.inv (s.liftMor B.x B.u))
        (X.E.toCat.comp f (s.liftMor A.x A.u))))
      (G.toCat.comp (G.inv B.u) (G.toCat.comp (X.proj.map f) A.u))
    refine (heq_of_eq (conj_map X.proj (s.liftMor A.x A.u) (s.liftMor B.x B.u) f)).trans ?_
    exact hcomp _ (s.liftObj_proj A.x A.u) rfl (s.liftObj_proj B.x B.u)
      (hinv G (s.liftObj_proj B.x B.u) rfl (lmp s B))
      (hcomp _ (s.liftObj_proj A.x A.u) rfl rfl HEq.rfl (lmp s A)))

def s2a (s : SplitClovenFib G X) : SliceMonadAlg G (SM G) X where
  act := sact s
  unit_law := sext s.liftObj_id (fun x y f =>
    (hcomp X.E.toCat (s.liftObj_id x) rfl (s.liftObj_id y)
      (hinv X.E (s.liftObj_id y) rfl (lmi s y))
      (hcomp X.E.toCat (s.liftObj_id x) rfl rfl (HEq.refl f) (lmi s x))).trans
    (heq_of_eq (by rw [inv_id, X.E.toCat.id_comp, X.E.toCat.comp_id]; rfl)))
  assoc_law := sext (fun (A : CO (ME X)) => (s.liftObj_comp A.x.x A.x.u A.u).symm)
   (fun (A B : CO (ME X)) f =>
    (hcomp X.E.toCat (s.liftObj_comp A.x.x A.x.u A.u).symm rfl
      (s.liftObj_comp B.x.x B.x.u B.u).symm
      (hinv X.E (s.liftObj_comp B.x.x B.x.u B.u).symm rfl (lmc s B.x B.u))
      (hcomp X.E.toCat (s.liftObj_comp A.x.x A.x.u A.u).symm rfl rfl
        (HEq.refl (show X.E.toCat.Hom A.x.x B.x.x from f)) (lmc s A.x A.u))).trans
    (heq_of_eq (mualg X.E (show X.E.toCat.Hom A.x.x B.x.x from f) _ _ _ _)))

theorem salgext {M : SliceMonad G} {a b : SliceMonadAlg G M X} (h : a.act = b.act) : a = b := by
  cases a; cases b; cases h; rfl

theorem sfext {s t : SplitClovenFib G X}
    (h1 : ∀ (x : X.E.toCat.Obj) (y : G.toCat.Obj) (u : G.toCat.Hom y (X.proj.obj x)),
      s.liftObj x u = t.liftObj x u)
    (h2 : ∀ (x : X.E.toCat.Obj) (y : G.toCat.Obj) (u : G.toCat.Hom y (X.proj.obj x)),
      HEq (s.liftMor x u) (t.liftMor x u)) : s = t := by
  cases s with
  | mk o _ m _ _ _ _ _ =>
    cases t with
    | mk o' _ m' _ _ _ _ _ =>
      have e : @o = @o' := by funext x y u; exact h1 x y u
      subst e
      have e : @m = @m' := by funext x y u; exact eq_of_heq (h2 x y u)
      subst e
      rfl

theorem part1 (X : SliceObj G) : Nonempty (Bij (SliceMonadAlg G (SM G) X) (SplitClovenFib G X)) := by
  refine ⟨⟨a2s, s2a, ?_, ?_⟩⟩
  · intro a
    refine salgext (sext (fun _ => rfl) (fun (A B : CO X) f => ?_))
    have h1 : HEq (X.E.toCat.comp (X.E.inv (tr (aul a B.x) (aL a B)))
        (X.E.toCat.comp f (tr (aul a A.x) (aL a A))))
      (X.E.toCat.comp (X.E.inv (aL a B)) (X.E.toCat.comp
        (am a ⟨A.x, _, G.toCat.id _⟩ ⟨B.x, _, G.toCat.id _⟩ f) (aL a A))) :=
      hcomp _ rfl (aul a B.x).symm rfl (hinv _ rfl (aul a B.x).symm (tr_heq _ _))
        (hcomp _ rfl (aul a A.x).symm (aul a B.x).symm (am_unit a f).symm (tr_heq _ _))
    refine h1.trans (heq_of_eq ?_)
    have h2 : X.E.toCat.comp (am a ⟨A.x, _, G.toCat.id _⟩ ⟨B.x, _, G.toCat.id _⟩ f) (aL a A) =
        X.E.toCat.comp (aL a B) (am a A B f) := by
      have f' : X.E.toCat.Hom A.x B.x := f
      exact (am_comp a A ⟨A.x, _, G.toCat.id _⟩ ⟨B.x, _, G.toCat.id _⟩ f (X.E.toCat.id A.x)).trans
        ((congrArg (am a A ⟨B.x, _, G.toCat.id _⟩)
          ((X.E.toCat.comp_id _).trans (X.E.toCat.id_comp _).symm)).trans
        (am_comp a A B ⟨B.x, _, G.toCat.id _⟩ (X.E.toCat.id B.x) f).symm)
    rw [h2, canc1]
    rfl
  · intro s
    refine sfext (fun _ _ _ => rfl) (fun x y u => ?_)
    refine (tr_heq _ _).trans ?_
    have h1 : HEq (X.E.toCat.comp (X.E.inv (s.liftMor x (G.toCat.id _)))
        (X.E.toCat.comp (X.E.toCat.id x) (s.liftMor x u)))
      (X.E.toCat.comp (X.E.inv (X.E.toCat.id x))
        (X.E.toCat.comp (X.E.toCat.id x) (s.liftMor x u))) :=
      hcomp _ rfl rfl (s.liftObj_id x) (hinv _ (s.liftObj_id x) rfl (lmi s x)) HEq.rfl
    refine HEq.trans h1 (heq_of_eq ?_)
    rw [canc1]
end slice

end OMA.S_mo_156796.Aux

theorem OMA.solution : type_of% @OMA.S_mo_156796.main := by
  exact ⟨fun G => ⟨OMA.S_mo_156796.Aux.SM G, fun X => OMA.S_mo_156796.Aux.part1 X⟩,
    OMA.S_mo_156796.Aux.part2,
    ⟨OMA.S_mo_156796.Aux.KM, OMA.S_mo_156796.Aux.part3a, OMA.S_mo_156796.Aux.part3b⟩,
    OMA.S_mo_156796.Aux.part4a, OMA.S_mo_156796.Aux.part4b⟩
