import OMAStatements.S_mo_56197
import Mathlib

-- Problem: mo-56197
-- Upstream: https://mathoverflow.net/questions/56197
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_56197
open OMA.S_mo_56197
variable {C : CartClosedEqCat} {W X Y Z : C.Obj}

lemma pc (x : C.Hom X Y) (y : C.Hom X Z) (u : C.Hom W X) :
    C.comp (C.pair x y) u = C.pair (C.comp x u) (C.comp y u) := by
  rw [← C.pair_unique (C.comp _ u)]
  simp only [← C.comp_assoc, C.fst_pair, C.snd_pair]

lemma tc (u : C.Hom W X) : C.comp (C.toTerm X) u = C.toTerm W :=
  C.toTerm_unique _ _

lemma beta (f : C.Hom (C.prod X Y) Z) (x : C.Hom W X) (y : C.Hom W Y) :
    C.comp C.eval (C.pair (C.comp (C.curry f) x) y) = C.comp f (C.pair x y) := by
  simpa only [C.comp_assoc, pc, C.fst_pair, C.snd_pair] using
    congrArg (fun t => C.comp t (C.pair x y)) (C.eval_curry f)

lemma ee (f g : C.Hom X (C.exp Y Z))
    (h : ∀ {T} (x : C.Hom T X) (y : C.Hom T Y),
      C.comp C.eval (C.pair (C.comp f x) y) = C.comp C.eval (C.pair (C.comp g x) y)) :
    f = g := by
  simpa only [C.curry_unique] using congrArg C.curry (h C.fst C.snd)

variable (A B : AbObj C)
lemma ass (x y z : C.Hom X B.carrier) :
    convMor B (convMor B x y) z = convMor B x (convMor B y z) := by
  simpa only [convMor, prodMap, assocProd, C.comp_assoc, pc, C.fst_pair, C.snd_pair,
    C.id_comp] using congrArg (fun t => C.comp t (C.pair (C.pair x y) z)) B.mul_assoc

lemma comm (x y : C.Hom X B.carrier) : convMor B x y = convMor B y x := by
  simpa only [convMor, swap, C.comp_assoc, pc, C.fst_pair, C.snd_pair] using
    congrArg (fun t => C.comp t (C.pair y x)) B.mul_comm

abbrev one (X : C.Obj) := C.comp B.unit (C.toTerm X)
lemma un (x : C.Hom X B.carrier) : convMor B (one B X) x = x := by
  simpa only [one, convMor, C.comp_assoc, pc, C.id_comp, tc] using
    congrArg (fun t => C.comp t x) B.mul_unit_left

lemma iv (x : C.Hom X B.carrier) : convMor B (C.comp B.inv x) x = one B X := by
  simpa only [one, convMor, C.comp_assoc, pc, C.id_comp, tc] using
    congrArg (fun t => C.comp t x) B.mul_inv_left

lemma exch (x y z w : C.Hom X B.carrier) :
    convMor B (convMor B x y) (convMor B z w) =
    convMor B (convMor B x z) (convMor B y w) := by
  rw [ass, ← ass B y, comm B y z, ass B z, ass]

lemma im (x y : C.Hom X B.carrier) :
    C.comp B.inv (convMor B x y) = convMor B (C.comp B.inv x) (C.comp B.inv y) := by
  let z := convMor B x y
  let w := convMor B (C.comp B.inv x) (C.comp B.inv y)
  have h : convMor B z w = one B X := by
    unfold z w
    rw [comm, exch, iv, iv, un]
  change C.comp B.inv z = w
  calc
    _ = convMor B (C.comp B.inv z) (convMor B z w) := by rw [h, comm, un]
    _ = w := by rw [← ass, iv, un]

abbrev K := C.eqObj (mulPresLhs A B) (mulPresRhs A B)
abbrev inc := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
def ev (x : C.Hom X (K A B)) (a : C.Hom X A.carrier) :=
  C.comp C.eval (C.pair (C.comp (inc A B) x) a)

lemma extK (f g : C.Hom X (K A B))
    (h : ∀ {T} (x : C.Hom T X) (a : C.Hom T A.carrier),
      ev A B (C.comp f x) a = ev A B (C.comp g x) a) : f = g := by
  apply C.eqLift_unique
  apply ee
  intro T x a
  simpa only [C.comp_assoc] using (show C.comp C.eval _ = C.comp C.eval _ from
    h x a)

lemma right (x : C.Hom X (K A B)) (a b : C.Hom X A.carrier) :
    ev A B x (convMor A a b) = convMor B (ev A B x a) (ev A B x b) := by
  have h := congrArg (fun t => C.comp C.eval (C.pair (C.comp t x) (C.pair a b)))
    (C.eq_cond (mulPresLhs A B) (mulPresRhs A B))
  simp only [C.comp_assoc] at h
  simpa only [ev, inc, mulPresLhs, mulPresRhs, convMor, prodMap, C.comp_assoc,
    beta, pc, C.fst_pair, C.snd_pair, C.id_comp] using! h

abbrev R (f : C.Hom (C.prod X A.carrier) B.carrier) :=
  ∀ {T} (x : C.Hom T X) (a b : C.Hom T A.carrier),
    C.comp f (C.pair x (convMor A a b)) =
      convMor B (C.comp f (C.pair x a)) (C.comp f (C.pair x b))

def liftK (f : C.Hom (C.prod X A.carrier) B.carrier) (h : R A B f) :
    C.Hom X (K A B) :=
  C.eqLift _ _ (C.curry f) (by
    apply ee
    intro T x p
    simp only [mulPresLhs, mulPresRhs, convMor, prodMap, C.comp_assoc,
      beta, pc, C.fst_pair, C.snd_pair, C.id_comp]
    simpa only [convMor, C.pair_unique] using h x (C.comp C.fst p) (C.comp C.snd p))

lemma evLift (f : C.Hom (C.prod X A.carrier) B.carrier) (h : R A B f)
    (x : C.Hom W X) (a : C.Hom W A.carrier) :
    ev A B (C.comp (liftK A B f h) x) a = C.comp f (C.pair x a) := by
  unfold ev inc liftK
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]

lemma evComp (x : C.Hom X (K A B)) (a : C.Hom X A.carrier) (u : C.Hom W X) :
    C.comp (ev A B x a) u = ev A B (C.comp x u) (C.comp a u) := by
  unfold ev
  rw [C.comp_assoc, pc, C.comp_assoc]

lemma cc (x y : C.Hom X B.carrier) (u : C.Hom W X) :
    C.comp (convMor B x y) u = convMor B (C.comp x u) (C.comp y u) := by
  unfold convMor
  rw [C.comp_assoc, pc]

def M : C.Hom (C.prod (K A B) (K A B)) (K A B) :=
  liftK A B (convMor B (ev A B (C.comp C.fst C.fst) C.snd)
    (ev A B (C.comp C.snd C.fst) C.snd)) (by
      intro T x a b
      simp only [cc, evComp, C.comp_assoc, C.fst_pair, C.snd_pair, right]
      exact exch B _ _ _ _)

def I : C.Hom (K A B) (K A B) :=
  liftK A B (C.comp B.inv (ev A B C.fst C.snd)) (by
    intro T x a b
    simp only [C.comp_assoc, evComp, C.fst_pair, C.snd_pair, right, im])

def U : C.Hom C.term (K A B) :=
  liftK A B (one B _) (by
    intro T x a b
    simp only [one, C.comp_assoc, tc]
    exact (un B _).symm)

lemma em (x y : C.Hom X (K A B)) (a : C.Hom X A.carrier) :
    ev A B (C.comp (M A B) (C.pair x y)) a =
    convMor B (ev A B x a) (ev A B y a) := by
  unfold M
  unfold ev inc liftK
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]
  rw [cc]
  simp only [C.comp_assoc, pc, C.fst_pair, C.snd_pair]
lemma ei (x : C.Hom X (K A B)) (a : C.Hom X A.carrier) :
    ev A B (C.comp (I A B) x) a = C.comp B.inv (ev A B x a) := by
  unfold I
  unfold ev inc liftK
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]
  simp only [C.comp_assoc, pc, C.fst_pair, C.snd_pair]
lemma eu (x : C.Hom X C.term) (a : C.Hom X A.carrier) :
    ev A B (C.comp (U A B) x) a = one B X := by
  unfold U
  unfold ev inc liftK
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]
  unfold one
  rw [C.comp_assoc, tc]

abbrev H : AbObj C where
  carrier := K A B
  mul := M A B
  inv := I A B
  unit := U A B
  mul_assoc := by
    apply extK
    intro T x a
    unfold prodMap assocProd
    simp only [C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp]
    rw [em, em, em, ← ass, ← em A B (C.comp C.fst (C.comp C.fst x)), C.pair_unique]
  mul_comm := by
    apply extK
    intro T x a
    unfold swap
    simp only [C.comp_assoc, pc]
    rw [em, comm, ← em, C.pair_unique]
  mul_unit_left := by
    apply extK
    intro T x a
    simp only [C.comp_assoc, pc, C.id_comp, tc]
    rw [em, eu, un]
  mul_inv_left := by
    apply extK
    intro T x a
    simp only [C.comp_assoc, pc, C.id_comp, tc]
    rw [em, ei, iv, eu]

lemma pe (f g : C.Hom (C.prod X Y) Z)
    (h : ∀ {T} (x : C.Hom T X) (y : C.Hom T Y),
      C.comp f (C.pair x y) = C.comp g (C.pair x y)) : f = g := by
  have e := C.pair_unique (C.id (C.prod X Y))
  rw [C.comp_id, C.comp_id] at e
  simpa only [e, C.comp_id] using h C.fst C.snd

lemma ah {D E : AbObj C} {f g : AbHom D E} (h : f.toHom = g.toHom) : f = g := by
  cases f
  cases g
  congr

lemma bh {D E F : AbObj C} {f g : BilinMap D E F} (h : f.toHom = g.toHom) : f = g := by
  cases f
  cases g
  congr

def unc (f : C.Hom X (K A B)) : C.Hom (C.prod X A.carrier) B.carrier :=
  ev A B (C.comp f C.fst) C.snd

lemma uc (f : C.Hom X (K A B)) (x : C.Hom W X) (a : C.Hom W A.carrier) :
    C.comp (unc A B f) (C.pair x a) = ev A B (C.comp f x) a := by
  unfold unc
  rw [evComp, C.comp_assoc, C.fst_pair, C.snd_pair]

lemma um (f g : C.Hom X (H A B).carrier) :
    unc A B (convMor (H A B) f g) = convMor B (unc A B f) (unc A B g) := by
  apply pe
  intro T x a
  rw [uc, cc, cc, uc, uc]
  exact em A B _ _ _

variable {D : AbObj C}

def toB (f : AbHom D (H A B)) : BilinMap D A B where
  toHom := unc A B f.toHom
  bilin_left := by
    unfold prodMap
    rw [C.id_comp, uc, uc, uc, ← C.comp_assoc, f.map_mul, C.comp_assoc]
    unfold prodMap
    rw [pc, C.comp_assoc, C.comp_assoc]
    exact em A B _ _ _
  bilin_right := by
    unfold prodMap
    rw [C.id_comp, uc, uc, uc, ← C.pair_unique C.snd]
    simp only [C.fst_pair, C.snd_pair]
    exact right A B _ _ _

lemma br (p : BilinMap D A B) : R A B p.toHom := by
  intro T x a b
  have h := congrArg (fun t => C.comp t (C.pair x (C.pair a b))) p.bilin_right
  simpa only [prodMap, cc, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp] using! h

def ofB (p : BilinMap D A B) : AbHom D (H A B) where
  toHom := liftK A B p.toHom (br A B p)
  map_mul := by
    apply extK A B
    intro T x a
    change _ = ev A B (C.comp (C.comp (M A B) _) x) a
    unfold prodMap
    simp only [C.comp_assoc, pc, em, evLift A B _ (br A B p)]
    have h := congrArg (fun t => C.comp t (C.pair x a)) p.bilin_left
    simpa only [prodMap, cc, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp] using h

lemma b1 (f : AbHom D (H A B)) : ofB A B (toB A B f) = f := by
  apply ah
  apply extK A B
  intro T x a
  change ev A B (C.comp (liftK A B _ (br A B (toB A B f))) x) a = _
  rw [evLift A B _ (br A B (toB A B f))]
  exact uc A B _ _ _

lemma b2 (p : BilinMap D A B) : toB A B (ofB A B p) = p := by
  apply bh
  apply pe
  intro T x a
  exact (uc A B _ _ _).trans (evLift A B _ (br A B p) x a)

lemma mp (f : AbHom A B) (a b : C.Hom X A.carrier) :
    C.comp f.toHom (convMor A a b) = convMor B (C.comp f.toHom a) (C.comp f.toHom b) := by
  unfold convMor
  rw [← C.comp_assoc, f.map_mul, C.comp_assoc]
  unfold prodMap
  rw [pc, C.comp_assoc, C.comp_assoc, C.fst_pair, C.snd_pair]

def gl (g : Grouplike (H A B)) : AbHom A B where
  toHom := ev A B (C.comp g (C.toTerm _)) (C.id _)
  map_mul := by
    apply pe
    intro T a b
    simp only [prodMap, C.comp_assoc, pc, C.fst_pair, C.snd_pair, evComp, tc, C.id_comp]
    exact right A B _ _ _

lemma gr (f : AbHom A B) : R A B (X := C.term) (C.comp f.toHom C.snd) := by
  intro T x a b
  simp only [C.comp_assoc, C.snd_pair, mp]

def back (f : AbHom A B) : Grouplike (H A B) :=
  liftK A B _ (gr A B f)

lemma g1 (g : Grouplike (H A B)) : back A B (gl A B g) = g := by
  apply extK A B
  intro T x a
  unfold back
  rw [evLift A B _ (gr A B (gl A B g)), C.comp_assoc, C.snd_pair]
  unfold gl
  dsimp only
  rw [evComp, C.comp_assoc, C.id_comp, tc, C.toTerm_unique (C.toTerm T) x]

lemma g2 (f : AbHom A B) : gl A B (back A B f) = f := by
  apply ah
  change ev A B (C.comp (back A B f) (C.toTerm _)) (C.id _) = _
  unfold back
  rw [evLift A B _ (gr A B f), C.comp_assoc, C.snd_pair, C.comp_id]

lemma gm (g h : Grouplike (H A B)) :
    (gl A B (grouplikeMul (H A B) g h)).toHom =
    convMor B (gl A B g).toHom (gl A B h).toHom := by
  change ev A B (C.comp (convMor (H A B) g h) (C.toTerm _)) (C.id _) = _
  rw [cc]
  exact em A B _ _ _

lemma bm (p q r : BilinMap D A B) (h : r.toHom = convMor B p.toHom q.toHom) :
    (ofB A B r).toHom = convMor (H A B) (ofB A B p).toHom (ofB A B q).toHom := by
  apply extK A B
  intro T x a
  change ev A B (C.comp (liftK A B _ (br A B r)) x) a = _
  rw [evLift A B _ (br A B r), h, cc, cc]
  exact (congrArg₂ (convMor B) (evLift A B _ (br A B p) x a).symm
    (evLift A B _ (br A B q) x a).symm).trans (em A B _ _ _).symm

variable (V : GroupRingUnit C)

def forward (f : AbHom V.obj (H A B)) := gl A B (V.toGrouplike f)
def reverseU (f : AbHom A B) := V.fromGrouplike (A := H A B) (back A B f)

lemma u1 (f : AbHom V.obj (H A B)) : reverseU A B V (forward A B V f) = f := by
  unfold reverseU forward
  rw [g1, V.left_inv]

lemma u2 (f : AbHom A B) : forward A B V (reverseU A B V f) = f := by
  unfold reverseU forward
  rw [V.right_inv, g2]

lemma up (f g h : AbHom V.obj (H A B))
    (e : h.toHom = convMor (H A B) f.toHom g.toHom) :
    (forward A B V h).toHom = convMor B (forward A B V f).toHom (forward A B V g).toHom := by
  unfold forward
  rw [V.toGrouplike_def, V.toGrouplike_def, V.toGrouplike_def, e, cc]
  exact gm A B _ _

end OMA.Aux_mo_56197

open OMA.S_mo_56197 OMA.Aux_mo_56197

theorem OMA.solution : type_of% @OMA.S_mo_56197.main := by
  intro C A B
  refine ⟨H A B, rfl, ?_, ⟨gl A B, back A B, g1 A B, g2 A B, gm A B⟩, ?_⟩
  · intro D
    refine ⟨toB A B, ofB A B, b1 A B, b2 A B, ?_⟩
    intro f g h e
    change unc A B h.toHom = _
    rw [e, um]
    rfl
  · intro V
    refine ⟨?_, ⟨forward A B V, reverseU A B V, u1 A B V, u2 A B V, up A B V⟩⟩
    refine ⟨fun p => forward A B V (ofB A B p), fun f => toB A B (reverseU A B V f),
      ?_, ?_, ?_⟩
    · intro p
      simp only [u1, b2]
    · intro f
      simp only [b1, u2]
    · intro p q r e
      exact up A B V _ _ _ (bm A B p q r e)
