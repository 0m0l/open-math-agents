import OMAStatements.S_mo_132710
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_132710


instance acgInst (G : AbGrp) : AddCommGroup G.Carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := fun a => by
    show G.add a G.zero = a
    rw [G.add_comm]; exact G.zero_add a
  add_comm := G.add_comm
  neg_add_cancel := G.add_left_neg
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

@[simp] theorem ab_add (G : AbGrp) (a b : G.Carrier) : G.add a b = a + b := rfl
@[simp] theorem ab_zero (G : AbGrp) : G.zero = (0 : G.Carrier) := rfl
@[simp] theorem ab_neg (G : AbGrp) (a : G.Carrier) : G.neg a = -a := rfl
@[simp] theorem ab_sub (G : AbGrp) (a b : G.Carrier) : abSub G a b = a - b := by
  show a + -b = a - b
  rw [sub_eq_add_neg]

def AbHom.amh {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem AbHom.amh_apply {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) : f.amh x = f.toFun x := rfl

@[simp] theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := f.amh.map_zero
@[simp] theorem hom_add {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
@[simp] theorem hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (-x) = - f.toFun x := f.amh.map_neg x
@[simp] theorem hom_sub {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := f.amh.map_sub x y

@[simp] theorem abCast_add {A B : AbGrp} (h : A = B) (u v : A.Carrier) :
    abCast h (u + v) = abCast h u + abCast h v := by cases h; rfl
@[simp] theorem abCast_neg {A B : AbGrp} (h : A = B) (u : A.Carrier) :
    abCast h (-u) = - abCast h u := by cases h; rfl
@[simp] theorem abCast_zero {A B : AbGrp} (h : A = B) :
    abCast h (0 : A.Carrier) = 0 := by cases h; rfl
@[simp] theorem abCast_sub {A B : AbGrp} (h : A = B) (u v : A.Carrier) :
    abCast h (u - v) = abCast h u - abCast h v := by cases h; rfl
theorem abCast_trans (T : Int → AbGrp) {a b c : Int} (h1 : a = b) (h2 : b = c)
    (v : (T a).Carrier) :
    abCast (congrArg T h2) (abCast (congrArg T h1) v) = abCast (congrArg T (h1.trans h2)) v := by
  subst h1; subst h2; rfl
theorem abCast_self (T : Int → AbGrp) {a : Int} (h : a = a) (v : (T a).Carrier) :
    abCast (congrArg T h) v = v := rfl
theorem abCast_eq_iff (T : Int → AbGrp) {a b : Int} (h : a = b) (v : (T a).Carrier) (w : (T b).Carrier) :
    abCast (congrArg T h) v = w ↔ v = abCast (congrArg T h.symm) w := by subst h; rfl
@[simp] theorem abCast_eq_zero {A B : AbGrp} (h : A = B) (v : A.Carrier) :
    abCast h v = 0 ↔ v = 0 := by cases h; rfl
theorem dCast (C : CochainCpx) {p q : Int} (h : p = q) (v : (C.obj p).Carrier) :
    (C.d q).toFun (abCast (congrArg C.obj h) v) =
      abCast (congrArg C.obj (congrArg (· + 1) h)) ((C.d p).toFun v) := by subst h; rfl
theorem fCast {C D : CochainCpx} (φ : CochainMap C D) {p q : Int} (h : p = q) (v : (C.obj p).Carrier) :
    (φ.f q).toFun (abCast (congrArg C.obj h) v) = abCast (congrArg D.obj h) ((φ.f p).toFun v) := by
  subst h; rfl

theorem dd (C : CochainCpx) (p : Int) (x : (C.obj p).Carrier) :
    (C.d (p + 1)).toFun ((C.d p).toFun x) = 0 := C.d_sq p x

/-! cohomology equality -/

theorem cohomRel_equiv (C : CochainCpx) (p : Int) : Equivalence (CohomRel C p) where
  refl x := ⟨0, by simp⟩
  symm := by
    rintro x y ⟨u, hu⟩
    refine ⟨-u, ?_⟩
    simp only [ab_sub] at hu ⊢
    rw [hom_neg, abCast_neg, ← hu]; abel
  trans := by
    rintro x y z ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    simp only [ab_sub] at hu hv ⊢
    rw [hom_add, abCast_add, ← hu, ← hv]; abel

theorem cohom_mk_eq (C : CochainCpx) (p : Int) (x y : Cocycle C p) :
    (Quot.mk (CohomRel C p) x = Quot.mk (CohomRel C p) y) ↔
      ∃ u : (C.obj (p - 1)).Carrier,
        x.val - y.val = abCast (congrArg C.obj (by omega : p - 1 + 1 = p)) ((C.d (p - 1)).toFun u) := by
  constructor
  · intro h
    have := (cohomRel_equiv C p).eqvGen_iff.mp (Quot.eqvGen_exact h)
    rcases this with ⟨u, hu⟩
    exact ⟨u, by simpa using hu⟩
  · rintro ⟨u, hu⟩
    exact Quot.sound ⟨u, by simpa using hu⟩

theorem cohom_mk_eq_zero (C : CochainCpx) (p : Int) (x : Cocycle C p) :
    (Quot.mk (CohomRel C p) x = cohomZero C p) ↔
      ∃ u : (C.obj (p - 1)).Carrier,
        x.val = abCast (congrArg C.obj (by omega : p - 1 + 1 = p)) ((C.d (p - 1)).toFun u) := by
  unfold cohomZero cohomMk
  rw [cohom_mk_eq]
  simp

@[simp] theorem cohomAbGrp_zero (C : CochainCpx) (p : Int) : (cohomAbGrp C p).zero = cohomZero C p := rfl


theorem abCast_inj (T : Int → AbGrp) {a b : Int} (h : a = b) (v w : (T a).Carrier) :
    abCast (congrArg T h) v = abCast (congrArg T h) w ↔ v = w := by subst h; rfl

section rel
variable {CX CD : CochainCpx} (r : CochainMap CX CD)

theorem rel_d (p : Int) (x : (CX.obj p).Carrier) (y : (CD.obj (p - 1)).Carrier) :
    ((relCpx r).d p).toFun (x, y) = ((CX.d p).toFun x,
      abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) ((r.f p).toFun x -
        abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun y))) := rfl

theorem rel_zero (p : Int) : ((relCpx r).obj p).zero = ((0 : (CX.obj p).Carrier), (0 : (CD.obj (p - 1)).Carrier)) := rfl

theorem rel_cast {p q : Int} (h : p = q) (a : (CX.obj p).Carrier) (b : (CD.obj (p - 1)).Carrier) :
    abCast (congrArg (relCpx r).obj h) ((a, b) : ((relCpx r).obj p).Carrier) =
      ((abCast (congrArg CX.obj h) a, abCast (congrArg CD.obj (congrArg (· - 1) h)) b) :
        ((relCpx r).obj q).Carrier) := by subst h; rfl

theorem rel_closed {p : Int} {a : (CX.obj p).Carrier} {b : (CD.obj (p - 1)).Carrier}
    (h : ((relCpx r).d p).toFun (a, b) = ((relCpx r).obj (p + 1)).zero) :
    (CX.d p).toFun a = 0 ∧ (r.f p).toFun a =
      abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun b) := by
  rw [rel_d, rel_zero] at h
  have h' : (((CX.d p).toFun a, abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) ((r.f p).toFun a -
        abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun b))) :
        (CX.obj (p + 1)).Carrier × (CD.obj (p + 1 - 1)).Carrier) = (0, 0) := h
  rw [Prod.mk.injEq] at h'
  clear h
  have h := h'
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [abCast_eq_zero, sub_eq_zero] at h2
  exact h2

theorem rel_closed_of {p : Int} {a : (CX.obj p).Carrier} {b : (CD.obj (p - 1)).Carrier}
    (h1 : (CX.d p).toFun a = 0) (h2 : (r.f p).toFun a =
      abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun b)) :
    ((relCpx r).d p).toFun (a, b) = ((relCpx r).obj (p + 1)).zero := by
  rw [rel_d, rel_zero, h1, h2, sub_self, abCast_zero]

theorem part1a_1 (p : Int) : IsExactAt (cohomMap (relProjMap r) p) (cohomMap r p) := by
  constructor
  · intro c
    induction c using Quot.ind with | _ x =>
    obtain ⟨⟨a, b⟩, hx⟩ := x
    have hc := rel_closed r hx
    show Quot.mk _ _ = cohomZero CD p
    rw [cohom_mk_eq_zero]
    exact ⟨b, hc.2⟩
  · intro c hc
    induction c using Quot.ind with | _ y =>
    obtain ⟨y, hy⟩ := y
    have hc' : Quot.mk _ _ = cohomZero CD p := hc
    rw [cohom_mk_eq_zero] at hc'
    obtain ⟨u, hu⟩ := hc'
    exact ⟨Quot.mk _ ⟨(y, u), rel_closed_of r hy hu⟩, rfl⟩


theorem relConnect_mk (p : Int) (y : Cocycle CD p) :
    (relConnect r p).toFun (Quot.mk _ y) = Quot.mk (CohomRel (relCpx r) (p + 1))
      ⟨((0 : (CX.obj (p + 1)).Carrier), abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y.val),
        by
          rw [rel_closed_of r (hom_zero _)]
          rw [hom_zero, dCast CD (by omega : p = p + 1 - 1), y.closed]; simp⟩ := rfl

theorem part1a_2 (p : Int) : IsExactAt (cohomMap r p) (relConnect r p) := by
  constructor
  · intro c
    induction c using Quot.ind with | _ x =>
    obtain ⟨x, hx⟩ := x
    show (relConnect r p).toFun (Quot.mk _ _) = cohomZero (relCpx r) (p + 1)
    rw [relConnect_mk]
    refine (cohom_mk_eq_zero _ _ _).mpr ?_
    refine ⟨(abCast (congrArg CX.obj (by omega : p = p + 1 - 1)) x, 0), ?_⟩
    dsimp only
    rw [rel_d, rel_cast, dCast CX (by omega : p = p + 1 - 1), hx]
    change @Eq ((CX.obj (p + 1)).Carrier × (CD.obj (p + 1 - 1)).Carrier) _ _
    simp only [ab_zero, hom_zero, abCast_zero, sub_zero]
    rw [fCast r (by omega : p = p + 1 - 1)]
    · refine Prod.ext rfl ?_
      show abCast _ _ = abCast _ (abCast _ (abCast _ _))
      simp (disch := omega) only [abCast_trans CD.obj]
    all_goals omega
  · intro c hc
    induction c using Quot.ind with | _ y =>
    obtain ⟨y, hy⟩ := y
    have hc' : (relConnect r p).toFun (Quot.mk _ ⟨y, hy⟩) = cohomZero (relCpx r) (p + 1) := hc
    rw [relConnect_mk] at hc'
    obtain ⟨⟨a, b⟩, hu⟩ := (cohom_mk_eq_zero _ _ _).mp hc'
    dsimp only at hu
    rw [rel_d, rel_cast] at hu
    have hu' : (((0 : (CX.obj (p + 1)).Carrier), abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y) :
        (CX.obj (p + 1)).Carrier × (CD.obj (p + 1 - 1)).Carrier) = (_, _) := hu
    rw [Prod.mk.injEq] at hu'
    obtain ⟨h1, h2⟩ := hu'
    have hda : (CX.d (p + 1 - 1)).toFun a = 0 := by
      have := h1.symm
      rwa [abCast_eq_zero] at this
    let x := abCast (congrArg CX.obj (by omega : p + 1 - 1 = p)) a
    have hx : (CX.d p).toFun x = 0 := by
      show (CX.d p).toFun (abCast _ a) = 0
      rw [dCast CX (by omega : p + 1 - 1 = p), hda, abCast_zero]
    refine ⟨Quot.mk _ ⟨x, hx⟩, ?_⟩
    refine (cohom_mk_eq _ _ _ _).mpr ?_
    refine ⟨abCast (congrArg CD.obj (by omega : p + 1 - 1 - 1 = p - 1)) b, ?_⟩
    have h2' := congrArg (abCast (congrArg CD.obj (by omega : p + 1 - 1 = p))) h2
    simp (disch := omega) only [abCast_trans CD.obj, abCast_trans CX.obj, abCast_self CD.obj, abCast_self CX.obj, abCast_sub] at h2'
    show (r.f p).toFun (abCast _ a) - y = _
    rw [h2', fCast, dCast]
    simp (disch := omega) only [abCast_trans CD.obj, abCast_trans CX.obj]
    abel
    all_goals omega

theorem part1a_3 (p : Int) : IsExactAt (relConnect r p) (cohomMap (relProjMap r) (p + 1)) := by
  constructor
  · intro c
    induction c using Quot.ind with | _ y =>
    show (cohomMap (relProjMap r) (p + 1)).toFun ((relConnect r p).toFun (Quot.mk _ y)) =
      cohomZero CX (p + 1)
    rw [relConnect_mk]
    refine (cohom_mk_eq_zero _ _ _).mpr ?_
    exact ⟨0, by show (0 : (CX.obj (p + 1)).Carrier) = _; simp⟩
  · intro c hc
    induction c using Quot.ind with | _ x =>
    obtain ⟨⟨a, b⟩, hab⟩ := x
    have hc' : Quot.mk (CohomRel CX (p + 1)) ⟨a, (rel_closed r hab).1⟩ = cohomZero CX (p + 1) := hc
    obtain ⟨v, hv⟩ := (cohom_mk_eq_zero _ _ _).mp hc'
    have hra := (rel_closed r hab).2
    dsimp only at hv
    -- d b = r (d v)
    have hdb : (CD.d (p + 1 - 1)).toFun b = (r.f (p + 1 - 1 + 1)).toFun ((CX.d (p + 1 - 1)).toFun v) := by
      rw [hv, fCast] at hra
      have := congrArg (abCast (congrArg CD.obj (by omega : p + 1 = p + 1 - 1 + 1))) hra
      simp (disch := omega) only [abCast_trans CD.obj, abCast_trans CX.obj, abCast_self CD.obj, abCast_self CX.obj] at this
      rw [← r.comm] at this ⊢
      exact this.symm
      all_goals omega
    let y : (CD.obj p).Carrier := abCast (congrArg CD.obj (by omega : p + 1 - 1 = p))
      (b - (r.f (p + 1 - 1)).toFun v)
    have hy : (CD.d p).toFun y = 0 := by
      show (CD.d p).toFun (abCast _ _) = 0
      rw [dCast, hom_sub, hdb, r.comm, sub_self, abCast_zero]
      all_goals omega
    refine ⟨Quot.mk _ ⟨y, hy⟩, ?_⟩
    rw [relConnect_mk]
    refine (cohom_mk_eq _ _ _ _).mpr ?_
    refine ⟨(-v, 0), ?_⟩
    dsimp only
    rw [rel_d, rel_cast]
    apply Prod.ext
    · show (0 : (CX.obj (p + 1)).Carrier) - a = _
      simp only [hom_neg, abCast_neg, hv]
      abel
    · show abCast _ (abCast _ (b - (r.f (p + 1 - 1)).toFun v)) - b = _
      simp (disch := omega) only [hom_neg, hom_zero, abCast_zero, sub_zero, abCast_neg, abCast_trans CD.obj, abCast_trans CX.obj, abCast_sub,
        abCast_self CD.obj, abCast_self CX.obj]
      abel
    all_goals omega

end rel

section logses
variable (S : LogSES)

def resH (q : Int) : AbHom (S.CLog.obj q) (S.CD.obj (q - 1)) := S.res.f q

theorem resH_comm (q : Int) (z : (S.CLog.obj q).Carrier) :
    (resH S (q + 1)).toFun ((S.CLog.d q).toFun z) =
      abCast (congrArg S.CD.obj (by omega : q - 1 + 1 = q + 1 - 1))
        (-((S.CD.d (q - 1)).toFun ((resH S q).toFun z))) :=
  (S.res.comm q z).symm

theorem resH_cast {q q' : Int} (h : q = q') (z : (S.CLog.obj q).Carrier) :
    (resH S q').toFun (abCast (congrArg S.CLog.obj h) z) =
      abCast (congrArg S.CD.obj (by omega : q - 1 = q' - 1)) ((resH S q).toFun z) := by
  subst h; rfl

theorem iota_eq_zero (q : Int) (a : (S.CX.obj q).Carrier) (h : (S.iota.f q).toFun a = 0) : a = 0 :=
  S.iota_inj q a 0 (by rw [h, hom_zero])

theorem iota_inj' (q : Int) (a b : (S.CX.obj q).Carrier)
    (h : (S.iota.f q).toFun a = (S.iota.f q).toFun b) : a = b := S.iota_inj q a b h

theorem exact_mid' (q : Int) (z : (S.CLog.obj q).Carrier) (h : (resH S q).toFun z = 0) :
    ∃ x, (S.iota.f q).toFun x = z := (S.exact_mid q).2 z h

theorem res_iota (q : Int) (x : (S.CX.obj q).Carrier) : (resH S q).toFun ((S.iota.f q).toFun x) = 0 :=
  (S.exact_mid q).1 x

theorem res_surj' (q : Int) (y : (S.CD.obj (q - 1)).Carrier) : ∃ z, (resH S q).toFun z = y :=
  S.res_surj q y

theorem iota_comm (q : Int) (x : (S.CX.obj q).Carrier) :
    (S.CLog.d q).toFun ((S.iota.f q).toFun x) = (S.iota.f (q + 1)).toFun ((S.CX.d q).toFun x) :=
  S.iota.comm q x

def Valid (p : Int) (y : (S.CD.obj (p - 2)).Carrier) (z : (S.CLog.obj (p - 1)).Carrier)
    (w : (S.CX.obj p).Carrier) : Prop :=
  (resH S (p - 1)).toFun z = abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1)) y ∧
  (S.iota.f p).toFun w =
    abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p)) ((S.CLog.d (p - 1)).toFun z)

theorem valid_exists (p : Int) (y : (S.CD.obj (p - 2)).Carrier) (hy : (S.CD.d (p - 2)).toFun y = 0) :
    ∃ z w, Valid S p y z w := by
  obtain ⟨z, hz⟩ := res_surj' S (p - 1) (abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1)) y)
  have h0 : (resH S p).toFun (abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p))
      ((S.CLog.d (p - 1)).toFun z)) = 0 := by
    rw [resH_cast S (by omega : p - 1 + 1 = p), resH_comm, hz,
      dCast S.CD (by omega : p - 2 = p - 1 - 1), hy]
    simp
  obtain ⟨w, hw⟩ := exact_mid' S p _ h0
  exact ⟨z, w, hz, hw⟩

theorem valid_closed {p : Int} {y z w} (h : Valid S p y z w) : (S.CX.d p).toFun w = 0 := by
  apply iota_eq_zero S (p + 1)
  rw [← iota_comm, h.2, dCast S.CLog (by omega : p - 1 + 1 = p), dd, abCast_zero]

theorem valid_add {p : Int} {y1 z1 w1 y2 z2 w2} (h1 : Valid S p y1 z1 w1) (h2 : Valid S p y2 z2 w2) :
    Valid S p (y1 + y2) (z1 + z2) (w1 + w2) := by
  constructor
  · rw [hom_add, h1.1, h2.1, abCast_add]
  · rw [hom_add, h1.2, h2.2, hom_add, abCast_add]

theorem valid_unique {p : Int} {y1 z1 w1 y2 z2 w2} (h1 : Valid S p y1 z1 w1) (h2 : Valid S p y2 z2 w2)
    (u : (S.CD.obj (p - 2 - 1)).Carrier)
    (hu : y1 - y2 = abCast (congrArg S.CD.obj (by omega : p - 2 - 1 + 1 = p - 2)) ((S.CD.d (p - 2 - 1)).toFun u)) :
    ∃ v : (S.CX.obj (p - 1)).Carrier,
      w1 - w2 = abCast (congrArg S.CX.obj (by omega : p - 1 + 1 = p)) ((S.CX.d (p - 1)).toFun v) := by
  obtain ⟨t, ht⟩ := res_surj' S (p - 1 - 1) (abCast (congrArg S.CD.obj (by omega : p - 2 - 1 = p - 1 - 1 - 1)) u)
  have hres : (resH S (p - 1)).toFun (z1 - z2 +
      abCast (congrArg S.CLog.obj (by omega : p - 1 - 1 + 1 = p - 1)) ((S.CLog.d (p - 1 - 1)).toFun t)) = 0 := by
    rw [hom_add, hom_sub, h1.1, h2.1, resH_cast S (by omega : p - 1 - 1 + 1 = p - 1), resH_comm, ht,
      dCast S.CD (by omega : p - 2 - 1 = p - 1 - 1 - 1), ← abCast_sub, hu]
    simp (disch := omega) only [abCast_trans S.CD.obj, abCast_neg]
    abel
  obtain ⟨v, hv⟩ := exact_mid' S (p - 1) _ hres
  refine ⟨v, ?_⟩
  apply iota_inj' S p
  rw [hom_sub, h1.2, h2.2, fCast S.iota (by omega : p - 1 + 1 = p), ← iota_comm, hv, hom_add, hom_sub,
    dCast S.CLog (by omega : p - 1 - 1 + 1 = p - 1), dd, abCast_zero, add_zero, abCast_sub]

noncomputable def gammaFun (p : Int) (y : Cocycle S.CD (p - 2)) : Cohom S.CX p :=
  Quot.mk _ ⟨Classical.choose (Classical.choose_spec (valid_exists S p y.val y.closed)),
    valid_closed S (Classical.choose_spec (Classical.choose_spec (valid_exists S p y.val y.closed)))⟩

theorem gammaFun_spec (p : Int) (y : Cocycle S.CD (p - 2)) {z w} (h : Valid S p y.val z w) :
    gammaFun S p y = Quot.mk _ ⟨w, valid_closed S h⟩ := by
  unfold gammaFun
  refine (cohom_mk_eq _ _ _ _).mpr ?_
  exact valid_unique S (Classical.choose_spec (Classical.choose_spec (valid_exists S p y.val y.closed))) h 0
    (by simp)

noncomputable def gammaHom (p : Int) : AbHom (cohomAbGrp S.CD (p - 2)) (cohomAbGrp S.CX p) where
  toFun := Quot.lift (gammaFun S p) (by
    intro y1 y2 hrel
    obtain ⟨u, hu⟩ := hrel
    obtain ⟨z1, w1, h1⟩ := valid_exists S p y1.val y1.closed
    obtain ⟨z2, w2, h2⟩ := valid_exists S p y2.val y2.closed
    rw [gammaFun_spec S p y1 h1, gammaFun_spec S p y2 h2]
    refine (cohom_mk_eq _ _ _ _).mpr ?_
    exact valid_unique S h1 h2 u (by simpa using hu))
  map_add := by
    intro a b
    induction a using Quot.ind with | _ y1 =>
    induction b using Quot.ind with | _ y2 =>
    obtain ⟨z1, w1, h1⟩ := valid_exists S p y1.val y1.closed
    obtain ⟨z2, w2, h2⟩ := valid_exists S p y2.val y2.closed
    show gammaFun S p ⟨y1.val + y2.val, _⟩ = cohomAdd S.CX p (gammaFun S p y1) (gammaFun S p y2)
    rw [gammaFun_spec S p y1 h1, gammaFun_spec S p y2 h2, gammaFun_spec S p _ (valid_add S h1 h2)]
    rfl

theorem gammaHom_spec (p : Int) (y : Cocycle S.CD (p - 2)) {z w} (h : Valid S p y.val z w) :
    (gammaHom S p).toFun (Quot.mk _ y) = Quot.mk _ ⟨w, valid_closed S h⟩ := gammaFun_spec S p y h

end logses

theorem shift_cast (C : CochainCpx) {a b : Int} (h : a = b) (v : (C.obj (a - 1)).Carrier) :
    abCast (congrArg (shiftNeg1 C).obj h) v = abCast (congrArg C.obj (by omega : a - 1 = b - 1)) v := by
  subst h; rfl

theorem shift_d (C : CochainCpx) (q : Int) (x : (C.obj (q - 1)).Carrier) :
    ((shiftNeg1 C).d q).toFun x =
      abCast (congrArg C.obj (by omega : q - 1 + 1 = q + 1 - 1)) (-((C.d (q - 1)).toFun x)) := rfl

theorem shift_closed (C : CochainCpx) (q : Int) (x : (C.obj (q - 1)).Carrier)
    (h : ((shiftNeg1 C).d q).toFun x = ((shiftNeg1 C).obj (q + 1)).zero) :
    (C.d (q - 1)).toFun x = 0 := by
  rw [shift_d] at h
  have h' : abCast (congrArg C.obj (by omega : q - 1 + 1 = q + 1 - 1)) (-((C.d (q - 1)).toFun x)) = 0 := h
  rw [abCast_eq_zero, neg_eq_zero] at h'
  exact h'

theorem cohom_mk_val_eq (C : CochainCpx) (p : Int) (x y : Cocycle C p) (h : x.val = y.val) :
    Quot.mk (CohomRel C p) x = Quot.mk (CohomRel C p) y := by
  cases x; cases y; cases h; rfl

section logses2
variable (S : LogSES)

theorem part1b_A (p : Int) : IsExactAt (gammaHom S p) (cohomMap S.iota p) := by
  constructor
  · intro c
    induction c using Quot.ind with | _ y =>
    obtain ⟨z, w, h⟩ := valid_exists S p y.val y.closed
    rw [gammaHom_spec S p y h]
    exact (cohom_mk_eq_zero _ _ _).mpr ⟨z, h.2⟩
  · intro c hc
    induction c using Quot.ind with | _ x =>
    obtain ⟨z, hz⟩ := (cohom_mk_eq_zero _ _ _).mp hc
    dsimp only at hz
    have hdz : (S.CD.d (p - 1 - 1)).toFun ((resH S (p - 1)).toFun z) = 0 := by
      have h1 := res_iota S p x.val
      rw [hz, resH_cast S (by omega : p - 1 + 1 = p), resH_comm, abCast_eq_zero, abCast_eq_zero,
        neg_eq_zero] at h1
      exact h1
    let y : (S.CD.obj (p - 2)).Carrier := abCast (congrArg S.CD.obj (by omega : p - 1 - 1 = p - 2))
      ((resH S (p - 1)).toFun z)
    have hy : (S.CD.d (p - 2)).toFun y = 0 := by
      show (S.CD.d (p - 2)).toFun (abCast _ _) = 0
      rw [dCast S.CD (by omega : p - 1 - 1 = p - 2), hdz, abCast_zero]
    have hv : Valid S p y z x.val := by
      refine ⟨?_, hz⟩
      show _ = abCast _ (abCast _ _)
      simp (disch := omega) only [abCast_trans S.CD.obj, abCast_self S.CD.obj]
    refine ⟨Quot.mk _ ⟨y, hy⟩, ?_⟩
    rw [gammaHom_spec S p ⟨y, hy⟩ hv]

theorem part1b_B (p : Int) : IsExactAt (cohomMap S.iota p) (cohomMap S.res p) := by
  constructor
  · intro c
    induction c using Quot.ind with | _ x =>
    refine (cohom_mk_eq_zero _ _ _).mpr ⟨0, ?_⟩
    rw [hom_zero, abCast_zero]
    exact res_iota S p x.val
  · intro c hc
    induction c using Quot.ind with | _ z =>
    obtain ⟨u, hu⟩ := (cohom_mk_eq_zero _ _ _).mp hc
    obtain ⟨t, ht⟩ := res_surj' S (p - 1) u
    have hres : (resH S p).toFun (z.val - abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p))
        ((S.CLog.d (p - 1)).toFun t)) = 0 := by
      rw [hom_sub, resH_cast S (by omega : p - 1 + 1 = p), resH_comm, ht]
      have hu' : (resH S p).toFun z.val = abCast (congrArg S.CD.obj (by omega : p - 1 + 1 - 1 = p - 1))
          (abCast (congrArg S.CD.obj (by omega : p - 1 - 1 + 1 = p - 1 + 1 - 1))
            (-((S.CD.d (p - 1 - 1)).toFun u))) := hu
      rw [hu']
      simp (disch := omega) only [abCast_trans S.CD.obj, sub_self]
    obtain ⟨x, hx⟩ := exact_mid' S p _ hres
    have hxc : (S.CX.d p).toFun x = 0 := by
      apply iota_eq_zero S (p + 1)
      rw [← iota_comm, hx, hom_sub, dCast S.CLog (by omega : p - 1 + 1 = p), dd, abCast_zero, sub_zero]
      exact z.closed
    refine ⟨Quot.mk _ ⟨x, hxc⟩, ?_⟩
    refine (cohom_mk_eq _ _ _ _).mpr ⟨-t, ?_⟩
    show (S.iota.f p).toFun x - z.val = _
    rw [hx, hom_neg, abCast_neg]
    abel

theorem part1b_C' (p : Int) (yv : (S.CD.obj (p - 1)).Carrier)
    (hyc : ((shiftNeg1 S.CD).d p).toFun yv = ((shiftNeg1 S.CD).obj (p + 1)).zero) :
    (gammaHom S (p + 1)).toFun ((shiftCohomOut S.CD p).toFun (Quot.mk _ ⟨yv, hyc⟩)) =
      (cohomAbGrp S.CX (p + 1)).zero ↔
      ∃ z : Cohom S.CLog p, (cohomMap S.res p).toFun z = Quot.mk _ ⟨yv, hyc⟩ := by
  have hy' : (S.CD.d (p - 1)).toFun yv = 0 := shift_closed S.CD p yv hyc
  let y'' : (S.CD.obj (p + 1 - 2)).Carrier := abCast (congrArg S.CD.obj (by omega : p - 1 = p + 1 - 2)) yv
  have hy'' : (S.CD.d (p + 1 - 2)).toFun y'' = 0 :=
    (dCast S.CD (by omega : p - 1 = p + 1 - 2) yv).trans (by rw [hy', abCast_zero])
  obtain ⟨z, w, h⟩ := valid_exists S (p + 1) y'' hy''
  have hout : (shiftCohomOut S.CD p).toFun (Quot.mk _ ⟨yv, hyc⟩) = Quot.mk _ ⟨y'', hy''⟩ := rfl
  rw [hout, gammaHom_spec S (p + 1) ⟨y'', hy''⟩ h]
  constructor
  · intro hw
    obtain ⟨v, hv⟩ := (cohom_mk_eq_zero _ _ _).mp hw
    dsimp only at hv
    have hdz : (S.CLog.d (p + 1 - 1)).toFun z = (S.iota.f (p + 1 - 1 + 1)).toFun ((S.CX.d (p + 1 - 1)).toFun v) := by
      have h2 := h.2
      rw [hv, fCast S.iota (by omega : p + 1 - 1 + 1 = p + 1)] at h2
      exact ((abCast_inj S.CLog.obj (by omega : p + 1 - 1 + 1 = p + 1) _ _).mp h2).symm
    let z' : (S.CLog.obj p).Carrier := abCast (congrArg S.CLog.obj (by omega : p + 1 - 1 = p))
      (z - (S.iota.f (p + 1 - 1)).toFun v)
    have hz' : (S.CLog.d p).toFun z' = 0 := by
      show (S.CLog.d p).toFun (abCast _ _) = 0
      rw [dCast S.CLog (by omega : p + 1 - 1 = p), hom_sub, hdz, iota_comm, sub_self, abCast_zero]
    refine ⟨Quot.mk _ ⟨z', hz'⟩, ?_⟩
    apply cohom_mk_val_eq
    show (resH S p).toFun (abCast _ _) = yv
    rw [resH_cast S (by omega : p + 1 - 1 = p), hom_sub, res_iota, sub_zero, h.1]
    simp (disch := omega) only [abCast_trans S.CD.obj, abCast_self S.CD.obj]
    exact abCast_trans S.CD.obj (by omega : p - 1 = p + 1 - 2) (by omega : p + 1 - 2 = p - 1) yv
  · rintro ⟨z0, hz0⟩
    induction z0 using Quot.ind with | _ z0 =>
    obtain ⟨u, hu⟩ := (cohom_mk_eq _ _ _ _).mp hz0
    have hu' : (resH S p).toFun z0.val - yv =
        abCast (congrArg S.CD.obj (by omega : p - 1 + 1 - 1 = p - 1))
          (abCast (congrArg S.CD.obj (by omega : p - 1 - 1 + 1 = p - 1 + 1 - 1))
            (-((S.CD.d (p - 1 - 1)).toFun u))) := hu
    have hv2 : Valid S (p + 1) (abCast (congrArg S.CD.obj (by omega : p - 1 = p + 1 - 2)) ((resH S p).toFun z0.val))
        (abCast (congrArg S.CLog.obj (by omega : p = p + 1 - 1)) z0.val) 0 := by
      constructor
      · rw [resH_cast S (by omega : p = p + 1 - 1)]
        simp (disch := omega) only [abCast_trans S.CD.obj]
      · rw [hom_zero, dCast S.CLog (by omega : p = p + 1 - 1)]
        have hc := z0.closed
        have hc' : (S.CLog.d p).toFun z0.val = 0 := hc
        rw [hc']
        simp
    obtain ⟨v, hv⟩ := valid_unique S h hv2
      (abCast (congrArg S.CD.obj (by omega : p - 1 - 1 = p + 1 - 2 - 1)) u) (by
        show abCast _ _ - abCast _ _ = _
        rw [← abCast_sub]
        erw [dCast S.CD (by omega : p - 1 - 1 = p + 1 - 2 - 1)]
        have : yv - (resH S p).toFun z0.val =
            -((resH S p).toFun z0.val - yv) := by abel
        rw [this, hu']
        simp (disch := omega) only [abCast_trans S.CD.obj, abCast_neg, neg_neg])
    refine (cohom_mk_eq_zero _ _ _).mpr ⟨v, ?_⟩
    rw [← hv, sub_zero]

theorem part1b_C (p : Int) (c : Cohom (shiftNeg1 S.CD) p) :
    (gammaHom S (p + 1)).toFun ((shiftCohomOut S.CD p).toFun c) = (cohomAbGrp S.CX (p + 1)).zero ↔
      ∃ z : Cohom S.CLog p, (cohomMap S.res p).toFun z = c := by
  induction c using Quot.ind with | _ y' =>
  exact part1b_C' S p y'.val y'.closed

theorem part1b : ∀ (S : LogSES),
    ∃ γ : ∀ p : Int, AbHom (cohomAbGrp S.CD (p - 2)) (cohomAbGrp S.CX p),
      ∀ p : Int,
        IsExactAt (γ p) (cohomMap S.iota p) ∧
        IsExactAt (cohomMap S.iota p) (cohomMap S.res p) ∧
        (∀ c : Cohom (shiftNeg1 S.CD) p,
          (γ (p + 1)).toFun ((shiftCohomOut S.CD p).toFun c) = (cohomAbGrp S.CX (p + 1)).zero ↔
          ∃ z : Cohom S.CLog p, (cohomMap S.res p).toFun z = c) :=
  fun S => ⟨gammaHom S, fun p => ⟨part1b_A S p, part1b_B S p, part1b_C S p⟩⟩

end logses2

theorem hom_eq_zero_of_inj {A B : AbGrp} (f : AbHom A B) (hf : IsInj f) (x : A.Carrier)
    (h : f.toFun x = 0) : x = 0 := hf x 0 (by rw [h, hom_zero])

theorem five_lemma {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGrp}
    (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (h1 : AbHom A1 B1) (h2 : AbHom A2 B2) (h3 : AbHom A3 B3) (h4 : AbHom A4 B4) (h5 : AbHom A5 B5)
    (c1 : ∀ x, h2.toFun (f1.toFun x) = g1.toFun (h1.toFun x))
    (c2 : ∀ x, h3.toFun (f2.toFun x) = g2.toFun (h2.toFun x))
    (c3 : ∀ x, g3.toFun (h3.toFun x) = h4.toFun (f3.toFun x))
    (c4 : ∀ x, h5.toFun (f4.toFun x) = g4.toFun (h4.toFun x))
    (e1 : IsExactAt f1 f2) (e2 : IsExactAt f2 f3) (e3 : IsExactAt f3 f4)
    (e4 : IsExactAt g1 g2) (e5 : IsExactAt g2 g3) (e6 : IsExactAt g3 g4)
    (b1 : IsBij h1) (b2 : IsBij h2) (b4 : IsBij h4) (b5 : IsBij h5) : IsBij h3 := by
  constructor
  · intro a b hab
    have hx : h3.toFun (a - b) = 0 := by rw [hom_sub, hab, sub_self]
    have hf3 : f3.toFun (a - b) = 0 := by
      apply hom_eq_zero_of_inj h4 b4.1
      rw [← c3, hx, hom_zero]
    obtain ⟨y, hy⟩ := e2.2 _ hf3
    have hg2 : g2.toFun (h2.toFun y) = 0 := by rw [← c2, hy, hx]
    obtain ⟨z, hz⟩ := e4.2 _ hg2
    obtain ⟨w, hw⟩ := b1.2 z
    have hy' : y = f1.toFun w := by
      apply b2.1
      rw [c1, hw, hz]
    have : a - b = 0 := by
      rw [← hy, hy']
      exact e1.1 w
    exact sub_eq_zero.mp this
  · intro b
    obtain ⟨a4, ha4⟩ := b4.2 (g3.toFun b)
    have hf4 : f4.toFun a4 = 0 := by
      apply hom_eq_zero_of_inj h5 b5.1
      rw [c4, ha4]
      exact e6.1 b
    obtain ⟨a3, ha3⟩ := e3.2 _ hf4
    have hg3 : g3.toFun (b - h3.toFun a3) = 0 := by
      rw [hom_sub, c3, ha3, ha4, sub_self]
    obtain ⟨b2', hb2⟩ := e5.2 _ hg3
    obtain ⟨a2, ha2⟩ := b2.2 b2'
    refine ⟨a3 + f2.toFun a2, ?_⟩
    rw [hom_add, c2, ha2, hb2]
    abel

theorem cokerRel_equiv {A B : AbGrp} (f : AbHom A B) : Equivalence (CokerRel f) where
  refl x := ⟨0, by simp⟩
  symm := by
    rintro x y ⟨u, hu⟩
    refine ⟨-u, ?_⟩
    simp only [ab_sub] at hu ⊢
    rw [hom_neg, ← hu]; abel
  trans := by
    rintro x y z ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    simp only [ab_sub] at hu hv ⊢
    rw [hom_add, ← hu, ← hv]; abel

theorem coker_mk_eq {A B : AbGrp} (f : AbHom A B) (x y : B.Carrier) :
    (Quot.mk (CokerRel f) x = Quot.mk (CokerRel f) y) ↔ ∃ u, x - y = f.toFun u := by
  constructor
  · intro h
    have := (cokerRel_equiv f).eqvGen_iff.mp (Quot.eqvGen_exact h)
    rcases this with ⟨u, hu⟩
    exact ⟨u, by simpa using hu⟩
  · rintro ⟨u, hu⟩
    exact Quot.sound ⟨u, by simpa using hu⟩

theorem part2 : ∀ (F : CharZeroField) (D : PoincareLefschetzData F),
      (∃ (kMap : KerSub D.r_cur.hom → KerSub (kDualMap D.g_prev).hom)
         (cMap : CokerQuot D.r_prev.hom → CokerQuot (kDualMap D.g_cur).hom),
        (∀ x y, kMap x = kMap y → x = y) ∧ (∀ y, ∃ x, kMap x = y) ∧
        (∀ x y, cMap x = cMap y → x = y) ∧ (∀ y, ∃ x, cMap x = y)) ∧
      (∀ (L : KLin D.HRel (kDual D.HOpen)),
        (∀ y, L.hom.toFun (D.d_rel.hom.toFun y) =
          (kDualMap D.res_open).hom.toFun (D.pdD_prev.hom.toFun y)) →
        (∀ x, (kDualMap D.i_open).hom.toFun (L.hom.toFun x) =
          D.pdX_cur.hom.toFun (D.j_rel.hom.toFun x)) →
        IsBij L.hom) := by
  intro F D
  refine ⟨?_, ?_⟩
  · refine ⟨fun x => ⟨D.pdX_cur.hom.toFun x.1, ?_⟩, Quot.lift (fun y => Quot.mk _ (D.pdD_prev.hom.toFun y)) ?_,
      ?_, ?_, ?_, ?_⟩
    · show _ = (0 : (kDual D.HD_dual_prev).ab.Carrier)
      rw [← D.adj_cur, x.2]
      exact hom_zero _
    · intro y1 y2 ⟨u, hu⟩
      apply (coker_mk_eq _ _ _).mpr
      refine ⟨D.pdX_prev.hom.toFun u, ?_⟩
      rw [← D.adj_prev, ← hom_sub]
      simp only [ab_sub] at hu
      rw [hu]
    · intro x y hxy
      apply Subtype.ext
      exact D.pdX_cur_bij.1 _ _ (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨x, hx⟩ := D.pdX_cur_bij.2 y.1
      have hr : D.r_cur.hom.toFun x = 0 := by
        apply hom_eq_zero_of_inj D.pdD_cur.hom D.pdD_cur_bij.1
        rw [D.adj_cur, hx]
        exact y.2
      exact ⟨⟨x, hr⟩, Subtype.ext hx⟩
    · intro a b hab
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      obtain ⟨u, hu⟩ := (coker_mk_eq _ _ _).mp hab
      obtain ⟨w, hw⟩ := D.pdX_prev_bij.2 u
      apply (coker_mk_eq _ _ _).mpr
      refine ⟨w, ?_⟩
      apply D.pdD_prev_bij.1
      rw [hom_sub, hu, D.adj_prev, hw]
    · intro y
      induction y using Quot.ind with | _ y =>
      obtain ⟨x, hx⟩ := D.pdD_prev_bij.2 y
      exact ⟨Quot.mk _ x, by rw [← hx]⟩
  · intro L hL1 hL2
    exact five_lemma D.r_prev.hom D.d_rel.hom D.j_rel.hom D.r_cur.hom
      (kDualMap D.g_cur).hom (kDualMap D.res_open).hom (kDualMap D.i_open).hom (kDualMap D.g_prev).hom
      D.pdX_prev.hom D.pdD_prev.hom L.hom D.pdX_cur.hom D.pdD_cur.hom
      D.adj_prev hL1 hL2 D.adj_cur D.rel_ex1 D.rel_ex2 D.rel_ex3
      D.dual_gys_ex1 D.dual_gys_ex2 D.dual_gys_ex3
      D.pdX_prev_bij D.pdD_prev_bij D.pdX_cur_bij D.pdD_cur_bij


theorem fmul_zero (F : CharZeroField) (a : F.K) : F.mul a F.zero = F.zero := by
  have h := F.mul_add a F.zero F.zero
  rw [F.zero_add] at h
  have h' := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h'
  exact h'.symm

instance fieldRing (F : CharZeroField) : CommRing F.K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => by
    show F.add a F.zero = a
    rw [F.add_comm]; exact F.zero_add a
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  nsmul := @nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩
  zsmul := @zsmulRec _ ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  left_distrib := F.mul_add
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact fmul_zero F a
  mul_zero := fmul_zero F
  mul_comm := F.mul_comm
  natCast := fieldNatCast F
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := fun z => match z with
    | Int.ofNat n => fieldNatCast F n
    | Int.negSucc n => F.neg (fieldNatCast F (n + 1))
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl
  npow := @npowRec _ ⟨F.one⟩ ⟨F.mul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

@[simp] theorem f_add (F : CharZeroField) (a b : F.K) : F.add a b = a + b := rfl
@[simp] theorem f_mul (F : CharZeroField) (a b : F.K) : F.mul a b = a * b := rfl
@[simp] theorem f_neg (F : CharZeroField) (a : F.K) : F.neg a = -a := rfl
@[simp] theorem f_zero (F : CharZeroField) : F.zero = (0 : F.K) := rfl
@[simp] theorem f_one (F : CharZeroField) : F.one = (1 : F.K) := rfl
@[simp] theorem f_natCast (F : CharZeroField) (n : Nat) : fieldNatCast F n = (n : F.K) := rfl

theorem f_cast_ne (F : CharZeroField) (n : Nat) (hn : n ≠ 0) : (n : F.K) ≠ 0 := by
  have h := F.char_zero n hn
  have e : ∀ m : Nat, (Nat.rec F.zero (fun _ acc => F.add acc F.one) m : F.K) = (m : F.K) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      show F.add (Nat.rec F.zero (fun _ acc => F.add acc F.one) k) F.one = fieldNatCast F (k + 1)
      rw [ih]; rfl
  rw [e] at h
  exact h

theorem f_mul_inv (F : CharZeroField) (a : F.K) (ha : a ≠ 0) : a * F.inv a = 1 := F.mul_inv_cancel a ha

theorem f_cancel (F : CharZeroField) (c x : F.K) (hc : c ≠ 0) (h : c * x = 0) : x = 0 := by
  have : x = F.inv c * (c * x) := by
    rw [← mul_assoc, mul_comm (F.inv c) c, f_mul_inv F c hc, one_mul]
  rw [this, h, mul_zero]

theorem coeff_derivAux (F : CharZeroField) (p : List F.K) (k n : Nat) :
    listCoeff F (polyDerivAux F k p) n = ((k + n : Nat) : F.K) * listCoeff F p n := by
  induction p generalizing k n with
  | nil => simp [polyDerivAux, listCoeff]
  | cons a q ih =>
    cases n with
    | zero => simp [polyDerivAux, listCoeff]
    | succ m =>
      simp only [polyDerivAux, listCoeff]
      rw [ih]
      congr 2
      omega

def integAux (F : CharZeroField) : Nat → List F.K → List F.K
  | _, [] => []
  | k, a :: l => F.mul (F.inv (fieldNatCast F k)) a :: integAux F (k + 1) l

theorem coeff_integAux (F : CharZeroField) (l : List F.K) (k n : Nat) :
    listCoeff F (integAux F k l) n = F.inv ((k + n : Nat) : F.K) * listCoeff F l n := by
  induction l generalizing k n with
  | nil => simp [integAux, listCoeff]
  | cons a q ih =>
    cases n with
    | zero => simp [integAux, listCoeff]
    | succ m =>
      simp only [integAux, listCoeff]
      rw [ih]
      congr 3
      omega

def negIntegAux (F : CharZeroField) : Nat → List F.K → List F.K
  | _, [] => []
  | k, a :: l => F.neg (F.mul (F.inv (fieldNatCast F k)) a) :: negIntegAux F (k + 1) l

theorem coeff_negIntegAux (F : CharZeroField) (l : List F.K) (k n : Nat) :
    listCoeff F (negIntegAux F k l) n = -(F.inv ((k + n : Nat) : F.K) * listCoeff F l n) := by
  induction l generalizing k n with
  | nil => simp [negIntegAux, listCoeff]
  | cons a q ih =>
    cases n with
    | zero => simp [negIntegAux, listCoeff]
    | succ m =>
      simp only [negIntegAux, listCoeff]
      rw [ih]
      congr 4
      omega

theorem coeff_negDerivAux (F : CharZeroField) (p : List F.K) (k n : Nat) :
    listCoeff F (laurentNegDerivAux F k p) n = -(((k + n : Nat) : F.K) * listCoeff F p n) := by
  induction p generalizing k n with
  | nil => simp [laurentNegDerivAux, listCoeff]
  | cons a q ih =>
    cases n with
    | zero => simp [laurentNegDerivAux, listCoeff]
    | succ m =>
      simp only [laurentNegDerivAux, listCoeff]
      rw [ih]
      congr 3
      omega

theorem coeff_deriv (F : CharZeroField) (p : List F.K) (n : Nat) :
    listCoeff F (polyDeriv F p) n = ((1 + n : Nat) : F.K) * listCoeff F p (n + 1) := by
  cases p with
  | nil => simp [polyDeriv, listCoeff]
  | cons a q => simp only [polyDeriv, listCoeff]; rw [coeff_derivAux]

theorem part3 : ∀ (F : CharZeroField),
      (∀ p : List F.K, PolyEq F (polyDeriv F p) [] → ∀ n : Nat, listCoeff F p (n + 1) = F.zero) ∧
      (∀ ω : List F.K, ∃ p : List F.K, PolyEq F (polyDeriv F p) ω) ∧
      (∀ f : Laurent F, laurentRes0 F (laurentDeriv F f) = F.zero) ∧
      (∀ ω : Laurent F, laurentRes0 F ω = F.zero → ∃ f : Laurent F, LaurentEq F (laurentDeriv F f) ω) ∧
      (∃ ω : Laurent F, laurentRes0 F ω ≠ F.zero ∧ ¬ ∃ f : Laurent F, LaurentEq F (laurentDeriv F f) ω) := by
  intro F
  have hres : ∀ f : Laurent F, laurentRes0 F (laurentDeriv F f) = F.zero := fun f => rfl
  refine ⟨?_, ?_, hres, ?_, ?_⟩
  · intro p hp n
    have h := hp n
    rw [coeff_deriv] at h
    have h0 : listCoeff F [] n = 0 := by cases n <;> rfl
    rw [h0] at h
    exact f_cancel F _ _ (f_cast_ne F _ (by omega)) h
  · intro ω
    refine ⟨F.zero :: integAux F 1 ω, fun n => ?_⟩
    rw [coeff_deriv]
    show _ * listCoeff F (integAux F 1 ω) n = _
    rw [coeff_integAux, ← mul_assoc, f_mul_inv F _ (f_cast_ne F _ (by omega)), one_mul]
  · intro ω hω
    refine ⟨⟨F.zero :: integAux F 1 ω.pos, negIntegAux F 1 ω.neg.tail⟩, ?_, ?_⟩
    · intro n
      show listCoeff F (polyDeriv F (F.zero :: integAux F 1 ω.pos)) n = _
      rw [coeff_deriv]
      show _ * listCoeff F (integAux F 1 ω.pos) n = _
      rw [coeff_integAux, ← mul_assoc, f_mul_inv F _ (f_cast_ne F _ (by omega)), one_mul]
    · intro n
      cases n with
      | zero => exact hω.symm
      | succ m =>
        show listCoeff F (laurentNegDerivAux F 1 (negIntegAux F 1 ω.neg.tail)) m = _
        rw [coeff_negDerivAux, coeff_negIntegAux, mul_neg, neg_neg, ← mul_assoc,
          f_mul_inv F _ (f_cast_ne F _ (by omega)), one_mul]
        cases ω.neg <;> rfl
  · refine ⟨⟨[], [F.one]⟩, ?_, ?_⟩
    · exact fun h => F.zero_ne_one h.symm
    · rintro ⟨f, _, h2⟩
      have := h2 0
      exact F.zero_ne_one this




section p4
variable (F : CharZeroField)

def logH0 : AbHom (fieldAbGrp F) (cohomAbGrp (p1LogSES F).CLog 0) where
  toFun := fun c => Quot.mk _ ⟨(c : F.K), rfl⟩
  map_add := fun _ _ => rfl

theorem logH0_bij : IsBij (logH0 F) := by
  constructor
  · intro a b h
    obtain ⟨u, hu⟩ := (cohom_mk_eq _ _ _ _).mp h
    have hu' : (a - b : F.K) = 0 := hu
    exact sub_eq_zero.mp hu'
  · intro c
    induction c using Quot.ind with | _ v =>
    exact ⟨v.val, rfl⟩

theorem relH0_zero (x : Cohom (relCpx (p1ResMap F)) 0) : x = cohomZero (relCpx (p1ResMap F)) 0 := by
  induction x using Quot.ind with | _ x =>
  obtain ⟨⟨a, b⟩, hab⟩ := x
  have h2 := (rel_closed _ hab).2
  have h3 : (((a : F.K), (a : F.K)) : F.K × F.K) = ((0 : F.K), (0 : F.K)) := h2
  have ha : (a : F.K) = 0 := (Prod.mk.inj h3).1
  refine (cohom_mk_eq_zero _ _ _).mpr ⟨((relCpx (p1ResMap F)).obj (0 - 1)).zero, ?_⟩
  apply Prod.ext
  · exact ha
  · rfl

def relH2 : AbHom (fieldAbGrp F) (cohomAbGrp (relCpx (p1ResMap F)) 2) where
  toFun := fun c => Quot.mk _ ⟨((c : F.K), ((div2PtsCpx F).obj (2 - 1)).zero), rfl⟩
  map_add := fun _ _ => rfl

theorem relH2_bij : IsBij (relH2 F) := by
  constructor
  · intro a b h
    obtain ⟨u, hu⟩ := (cohom_mk_eq _ _ _ _).mp h
    have hu' : (a - b : F.K) = 0 := congrArg Prod.fst hu
    exact sub_eq_zero.mp hu'
  · intro c
    induction c using Quot.ind with | _ v =>
    exact ⟨v.val.1, rfl⟩

theorem logH2_zero (x : Cohom (p1LogSES F).CLog 2) : x = cohomZero (p1LogSES F).CLog 2 := by
  induction x using Quot.ind with | _ x =>
  obtain ⟨c, hc⟩ := x
  refine (cohom_mk_eq_zero _ _ _).mpr ⟨(((c : F.K), (0 : F.K)) : F.K × F.K), ?_⟩
  show (c : F.K) = c + 0
  rw [add_zero]

end p4

section p4b
variable (F : CharZeroField)

def r1a (v : ((relCpx (p1ResMap F)).obj 1).Carrier) : F.K := v.2.1
def r1b (v : ((relCpx (p1ResMap F)).obj 1).Carrier) : F.K := v.2.2

def e1val (v : ((relCpx (p1ResMap F)).obj 1).Carrier) : ((p1LogSES F).CLog.obj 1).Carrier :=
  ((r1a F v - r1b F v, r1b F v - r1a F v) : F.K × F.K)

theorem e1val_closed (v : ((relCpx (p1ResMap F)).obj 1).Carrier) :
    ((p1LogSES F).CLog.d 1).toFun (e1val F v) = ((p1LogSES F).CLog.obj (1 + 1)).zero := by
  show (r1a F v - r1b F v) + (r1b F v - r1a F v) = (0 : F.K)
  ring

def u0 (u : ((relCpx (p1ResMap F)).obj (1 - 1)).Carrier) : F.K := u.1

theorem e1_wd (v1 v2 : Cocycle (relCpx (p1ResMap F)) 1) (h : CohomRel (relCpx (p1ResMap F)) 1 v1 v2) :
    e1val F v1.val = e1val F v2.val := by
  obtain ⟨u, hu⟩ := h
  have h2 : ((r1a F v1.val - r1a F v2.val, r1b F v1.val - r1b F v2.val) : F.K × F.K) =
      (u0 F u - 0, u0 F u - 0) := congrArg Prod.snd hu
  have ha := (Prod.mk.inj h2).1
  have hb := (Prod.mk.inj h2).2
  show ((r1a F v1.val - r1b F v1.val, r1b F v1.val - r1a F v1.val) : F.K × F.K) =
    ((r1a F v2.val - r1b F v2.val, r1b F v2.val - r1a F v2.val) : F.K × F.K)
  apply Prod.ext
  · show r1a F v1.val - r1b F v1.val = r1a F v2.val - r1b F v2.val
    linear_combination ha - hb
  · show r1b F v1.val - r1a F v1.val = r1b F v2.val - r1a F v2.val
    linear_combination hb - ha

def e1 : AbHom (cohomAbGrp (relCpx (p1ResMap F)) 1) (cohomAbGrp (p1LogSES F).CLog 1) where
  toFun := Quot.lift (fun v => Quot.mk _ ⟨e1val F v.val, e1val_closed F v.val⟩) (by
    intro v1 v2 hrel
    exact cohom_mk_val_eq _ _ _ _ (e1_wd F v1 v2 hrel))
  map_add := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply cohom_mk_val_eq
    show (((r1a F x.val + r1a F y.val) - (r1b F x.val + r1b F y.val),
        (r1b F x.val + r1b F y.val) - (r1a F x.val + r1a F y.val)) : F.K × F.K) =
      ((r1a F x.val - r1b F x.val + (r1a F y.val - r1b F y.val),
        r1b F x.val - r1a F x.val + (r1b F y.val - r1a F y.val)) : F.K × F.K)
    apply Prod.ext
    · show (r1a F x.val + r1a F y.val) - (r1b F x.val + r1b F y.val) =
        r1a F x.val - r1b F x.val + (r1a F y.val - r1b F y.val)
      ring
    · show (r1b F x.val + r1b F y.val) - (r1a F x.val + r1a F y.val) =
        r1b F x.val - r1a F x.val + (r1b F y.val - r1a F y.val)
      ring

theorem e1_inj_aux (x y : Cocycle (relCpx (p1ResMap F)) 1)
    (h1 : (r1a F x.val - r1b F x.val) - (r1a F y.val - r1b F y.val) = 0) :
    Quot.mk (CohomRel (relCpx (p1ResMap F)) 1) x = Quot.mk _ y := by
  refine (cohom_mk_eq _ _ _ _).mpr ⟨(((r1a F x.val - r1a F y.val : F.K) : (fieldAbGrp F).Carrier),
    ((div2PtsCpx F).obj (1 - 1 - 1)).zero), ?_⟩
  apply Prod.ext
  · rfl
  · show ((r1a F x.val - r1a F y.val, r1b F x.val - r1b F y.val) : F.K × F.K) =
      (((r1a F x.val - r1a F y.val) - 0, (r1a F x.val - r1a F y.val) - 0) : F.K × F.K)
    apply Prod.ext
    · show r1a F x.val - r1a F y.val = (r1a F x.val - r1a F y.val) - 0
      ring
    · show r1b F x.val - r1b F y.val = (r1a F x.val - r1a F y.val) - 0
      linear_combination -h1

theorem e1_surj_aux (x y : F.K) (hw : ((p1LogSES F).CLog.d 1).toFun ((x, y) : F.K × F.K) =
    ((p1LogSES F).CLog.obj (1 + 1)).zero) :
    ∃ c, (e1 F).toFun c = Quot.mk (CohomRel (p1LogSES F).CLog 1) ⟨((x, y) : F.K × F.K), hw⟩ := by
  have hxy : x + y = 0 := hw
  refine ⟨Quot.mk _ ⟨(((p1Cpx F).obj 1).zero, ((x, (0 : F.K)) : F.K × F.K)), rfl⟩, ?_⟩
  apply cohom_mk_val_eq
  show ((x - 0, 0 - x) : F.K × F.K) = ((x, y) : F.K × F.K)
  apply Prod.ext
  · show x - 0 = x
    ring
  · show 0 - x = y
    linear_combination -hxy

theorem e1_bij : IsBij (e1 F) := by
  constructor
  · intro a b h
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    obtain ⟨u, hu⟩ := (cohom_mk_eq _ _ _ _).mp h
    have h1 : (r1a F x.val - r1b F x.val) - (r1a F y.val - r1b F y.val) = 0 := congrArg Prod.fst hu
    exact e1_inj_aux F x y h1
  · intro c
    induction c using Quot.ind with | _ w =>
    exact e1_surj_aux F w.val.1 w.val.2 w.closed

theorem part4 : ∀ (F : CharZeroField),
      (∀ x : Cohom (relCpx (p1ResMap F)) 0, x = cohomZero (relCpx (p1ResMap F)) 0) ∧
      (∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (p1LogSES F).CLog 0), IsBij f) ∧
      (¬ ∃ f : Cohom (relCpx (p1ResMap F)) 0 → Cohom (p1LogSES F).CLog 0,
          (∀ y, ∃ x, f x = y)) ∧
      (∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (relCpx (p1ResMap F)) 2), IsBij f) ∧
      (∀ x : Cohom (p1LogSES F).CLog 2, x = cohomZero (p1LogSES F).CLog 2) ∧
      (¬ ∃ f : Cohom (relCpx (p1ResMap F)) 2 → Cohom (p1LogSES F).CLog 2,
          (∀ x y, f x = f y → x = y)) ∧
      (∃ (e0 : AbHom (cohomAbGrp (relCpx (p1ResMap F)) 0) (cohomAbGrp (p1LogSES F).CLog 2))
         (e1 : AbHom (cohomAbGrp (relCpx (p1ResMap F)) 1) (cohomAbGrp (p1LogSES F).CLog 1))
         (e2 : AbHom (cohomAbGrp (relCpx (p1ResMap F)) 2) (cohomAbGrp (p1LogSES F).CLog 0)),
        IsBij e0 ∧ IsBij e1 ∧ IsBij e2) := by
  intro F
  refine ⟨relH0_zero F, ⟨logH0 F, logH0_bij F⟩, ?_, ⟨relH2 F, relH2_bij F⟩, logH2_zero F, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨x0, hx0⟩ := hf ((logH0 F).toFun F.zero)
    obtain ⟨x1, hx1⟩ := hf ((logH0 F).toFun F.one)
    have : x0 = x1 := by rw [relH0_zero F x0, relH0_zero F x1]
    rw [this, hx1] at hx0
    have := (logH0_bij F).1 _ _ hx0
    exact F.zero_ne_one this.symm
  · rintro ⟨f, hf⟩
    have h := hf ((relH2 F).toFun F.zero) ((relH2 F).toFun F.one)
      ((logH2_zero F _).trans (logH2_zero F _).symm)
    have := (relH2_bij F).1 _ _ h
    exact F.zero_ne_one this
  · obtain ⟨inv2, hinv2⟩ : ∃ g : (cohomAbGrp (relCpx (p1ResMap F)) 2).Carrier → (fieldAbGrp F).Carrier,
        ∀ c, (relH2 F).toFun (g c) = c :=
      ⟨fun c => Classical.choose ((relH2_bij F).2 c), fun c => Classical.choose_spec ((relH2_bij F).2 c)⟩
    refine ⟨zeroAbHom _ _, e1 F,
      { toFun := fun c => (logH0 F).toFun (inv2 c)
        map_add := fun a b => by
          rw [← (logH0 F).map_add]
          congr 1
          apply (relH2_bij F).1
          rw [(relH2 F).map_add, hinv2, hinv2, hinv2] }, ?_, e1_bij F, ?_⟩
    · constructor
      · intro a b _
        rw [relH0_zero F a, relH0_zero F b]
      · intro y
        exact ⟨cohomZero _ 0, (logH2_zero F y).symm⟩
    · constructor
      · intro a b h
        have := (logH0_bij F).1 _ _ h
        rw [← hinv2 a, ← hinv2 b, this]
      · intro y
        obtain ⟨c, hc⟩ := (logH0_bij F).2 y
        refine ⟨(relH2 F).toFun c, ?_⟩
        show (logH0 F).toFun (inv2 ((relH2 F).toFun c)) = y
        rw [← hc]
        congr 1
        apply (relH2_bij F).1
        rw [hinv2]

end p4b

theorem part1a : ∀ {CX CD : CochainCpx} (r : CochainMap CX CD) (p : Int),
    IsExactAt (cohomMap (relProjMap r) p) (cohomMap r p) ∧
    IsExactAt (cohomMap r p) (relConnect r p) ∧
    IsExactAt (relConnect r p) (cohomMap (relProjMap r) (p + 1)) :=
  fun r p => ⟨part1a_1 r p, part1a_2 r p, part1a_3 r p⟩

end OMA.S_mo_132710

theorem OMA.solution : type_of% @OMA.S_mo_132710.main :=
  ⟨⟨OMA.S_mo_132710.part1a, OMA.S_mo_132710.part1b⟩, OMA.S_mo_132710.part2,
    OMA.S_mo_132710.part3, OMA.S_mo_132710.part4⟩
