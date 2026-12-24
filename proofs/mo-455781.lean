import OMAStatements.S_mo_455781
import Mathlib.Algebra.Field.Rat

open OMA.S_mo_455781
namespace Helper

lemma lext {V W : QVec} {a b : QLinMap V W}
    (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  cases a; cases b
  exact QLinMap.mk.injEq .. |>.mpr (funext h)

lemma mz {V W : QVec} (f : QLinMap V W) : f.toFun V.zero = W.zero := by
  have h := f.map_add V.zero V.zero
  rw [V.zero_add] at h
  have e := congrArg (fun x => W.add x (W.neg (f.toFun V.zero))) h
  rw [W.add_assoc, W.add_neg, W.add_comm _ W.zero, W.zero_add] at e
  exact e.symm

lemma sz (V : QVec) (x : V.Carrier) : V.smul 0 x = V.zero := by
  have h := V.add_smul 0 0 x
  rw [Rat.add_zero] at h
  have e := congrArg (fun t => V.add t (V.neg (V.smul 0 x))) h
  rw [V.add_assoc, V.add_neg, V.add_comm _ V.zero, V.zero_add] at e
  exact e.symm

lemma cancel (V : QVec) (x y : V.Carrier) (h : V.zero = V.add x (V.neg y)) :
    x = y := by
  have e := congrArg (fun t => V.add t y) h
  rw [V.zero_add, V.add_assoc, V.add_comm (V.neg y), V.add_neg,
    V.add_comm _ V.zero, V.zero_add] at e
  exact e.symm

def cls {X : CochainQ} {n : Int} (x : Cocycle X n) : Cohom X n :=
  Quot.mk (CoboundaryRel X n) x

lemma inj {X : CochainQ} {n : Int}
    (h : ∀ w, (X.d (n-1)).toFun w = (X.obj (n-1+1)).zero)
    {x y : Cocycle X n} (e : cls x = cls y) : x = y := by
  let f : Cohom X n → Cocycle X n := Quot.lift id (by
    intro a b hab
    obtain ⟨w, hw⟩ := hab
    rw [h] at hw
    have tr : ∀ m (p : m = n) (u : (X.obj n).Carrier),
        (X.obj m).zero = p.symm ▸ u → (X.obj n).zero = u := by
      intro m p u; cases p; exact id
    exact Subtype.ext (cancel _ _ _ (tr _ (Int.sub_add_cancel n 1) _ hw)))
  exact congrArg f e

def tailP (p : PolyQ) : PolyQ where
  coeff i := p.coeff (i+1)
  supportBound := by
    obtain ⟨N,h⟩ := p.supportBound
    exact ⟨N, fun i hi => h _ (by omega)⟩

lemma pext {p q : PolyQ} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q
  exact PolyQ.mk.injEq .. |>.mpr (funext h)

lemma kos : IsQiso koszulAug := by
  intro n
  by_cases hn : n = 0
  · subst n
    constructor
    · intro a b
      refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
      intro e
      have t := inj (X := unitCochain) (n := 0) (fun _ => rfl)
        (x := cocycleMap koszulAug 0 x) (y := cocycleMap koszulAug 0 y) e
      have u : x.val.coeff 0 = y.val.coeff 0 := congrArg Subtype.val t
      apply Quot.sound
      refine ⟨tailP (PolyQ.add x.val (PolyQ.neg y.val)), ?_⟩
      apply pext
      intro i
      cases i with
      | zero =>
        change (0 : Rat) = x.val.coeff 0 + -y.val.coeff 0
        rw [u, Rat.add_neg_cancel]
      | succ => rfl
    · intro a
      refine Quot.inductionOn a fun x => ?_
      exact ⟨cls (X := koszulBase) (n := 0) ⟨PolyQ.const x.val, rfl⟩, rfl⟩
  have hu : ∀ x : Cohom unitCochain n, x = (cohomQVec unitCochain n).zero := by
    intro x
    refine Quot.inductionOn x fun a => congrArg (Quot.mk _) (Subtype.ext ?_)
    have s : Subsingleton (unitCochain.obj n).Carrier := by
      simp only [unitCochain, if_neg hn]; exact inferInstanceAs (Subsingleton Unit)
    exact s.elim _ _
  refine ⟨?_, fun y => ⟨(cohomQVec koszulBase n).zero, (hu _).trans (hu y).symm⟩⟩
  intro x y _
  refine Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    congrArg (Quot.mk _) (Subtype.ext ?_)
  by_cases hm : n = -1
  · subst n
    apply pext
    intro i
    exact (congrArg (fun p : PolyQ => p.coeff (i+1)) a.property).trans
      (congrArg (fun p : PolyQ => p.coeff (i+1)) b.property).symm
  · have s : Subsingleton (koszulBase.obj n).Carrier := by
      simp only [koszulBase, hm, hn, or_self, if_false]
      exact inferInstanceAs (Subsingleton Unit)
    exact s.elim _ _

abbrev P (V : QVec) := qVecPolyModHom (resMod V)

lemma pmext {V : QVec} {a b : (P V).Carrier}
    (h : ∀ p : PolyQ, a.lin.toFun p = b.lin.toFun p) : a = b := by
  cases a; cases b
  exact PolyModHom.mk.injEq .. |>.mpr (lext h)

lemma pu (a b : (P qVecZero).Carrier) : a = b := pmext fun _ => rfl

lemma valP (a : (P qVecRat).Carrier) (p : PolyQ) :
    a.lin.toFun p = Rat.mul p.evalZero (a.lin.toFun (PolyQ.const 1)) := by
  have e : p = qVecPoly.add (qVecPoly.smul p.evalZero (PolyQ.const 1))
      (PolyQ.mulX (tailP p)) := by
    apply pext
    intro i
    cases i with
    | zero =>
      change p.evalZero = p.evalZero * 1 + 0
      rw [Rat.mul_one, Rat.add_zero]
    | succ i =>
      change p.coeff (i+1) = p.evalZero * 0 + p.coeff (i+1)
      rw [Rat.mul_zero, Rat.zero_add]
  exact (congrArg a.lin.toFun e).trans (by
    erw [a.lin.map_add, a.lin.map_smul, a.comm_X]
    exact Rat.add_zero _)

def ev : (P qVecRat).Carrier := (⟨evalZeroLinMap, fun _ => rfl⟩ : PolyModHom (resMod qVecRat))

lemma spanP (a : (P qVecRat).Carrier) :
    a = (P qVecRat).smul (a.lin.toFun (PolyQ.const 1)) ev := by
  apply pmext
  intro p
  exact (valP a p).trans (Rat.mul_comm _ _)

def coord (n : Int) (f : QLinMap (rHomPolyQ.obj n) qVecRat) :
    QLinMap (cohomQVec rHomPolyQ n) qVecRat where
  toFun := Quot.lift (fun x : Cocycle rHomPolyQ n => f.toFun x.val) (by
    intro a b h
    have e : a = b := inj (fun _ => rfl) (Quot.sound h)
    rw [e])
  map_add := by
    intro x y
    refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => f.map_add a.val b.val
  map_smul := by
    intro c x
    exact Quot.inductionOn x fun a => f.map_smul c a.val

def line (V : QVec) (x : V.Carrier) : QLinMap qVecRat V where
  toFun c := V.smul c x
  map_add a b := V.add_smul a b x
  map_smul a b := V.mul_smul a b x

set_option maxHeartbeats 1000000 in
lemma rh0 : Nonempty (QLinIso (cohomQVec rHomPolyQ 0) qVecRat) := by
  let f : QLinMap (rHomPolyQ.obj 0) qVecRat :=
    ⟨fun x => x.1.lin.toFun (PolyQ.const 1), fun _ _ => rfl, fun _ _ => rfl⟩
  let a : Cocycle rHomPolyQ 0 := ⟨(ev, (P qVecZero).zero), rfl⟩
  refine ⟨coord 0 f, line _ (cls a), ?_, fun c => Rat.mul_one c⟩
  intro x
  refine Quot.inductionOn x fun b => congrArg (Quot.mk (CoboundaryRel rHomPolyQ 0))
    (Subtype.ext (Prod.ext (spanP b.val.1).symm (pu _ _)))

set_option maxHeartbeats 1000000 in
lemma rh1 : Nonempty (QLinIso (cohomQVec rHomPolyQ 1) qVecRat) := by
  let f : QLinMap (rHomPolyQ.obj 1) qVecRat :=
    ⟨fun x => x.2.lin.toFun (PolyQ.const 1), fun _ _ => rfl, fun _ _ => rfl⟩
  let a : Cocycle rHomPolyQ 1 := ⟨((P qVecZero).zero, ev), rfl⟩
  refine ⟨coord 1 f, line _ (cls a), ?_, fun c => Rat.mul_one c⟩
  intro x
  refine Quot.inductionOn x fun b => congrArg (Quot.mk (CoboundaryRel rHomPolyQ 1))
    (Subtype.ext (Prod.ext (pu _ _) (spanP b.val.2).symm))

lemma ru (n : Int) (h : n ≠ 0) (k : n ≠ 1) (a b : (rHomPolyQ.obj n).Carrier) :
    a = b := by
  have e : n - 1 ≠ 0 := by omega
  have t : rHomPolyQ.obj n = qVecProd (P qVecZero) (P qVecZero) := by
    simp only [rHomPolyQ, unitCochain, if_neg h, if_neg e]
  revert a b
  rw [t]
  exact fun _ _ => Prod.ext (pu _ _) (pu _ _)

abbrev L := holimRHom

lemma unitEq (n : Int) (h : n ≠ 0) (a b : (unitCochain.obj n).Carrier) :
    a = b := by
  have s : Subsingleton (unitCochain.obj n).Carrier := by
    simp only [unitCochain, if_neg h]; exact inferInstanceAs (Subsingleton Unit)
  exact s.elim a b

lemma small (n : Int) (h : n ≠ 0) (k : n ≠ 1) (l : n ≠ 2)
    (a b : (L.obj n).Carrier) : a = b :=
  Prod.ext (Prod.ext (unitEq n h _ _) (unitEq n h _ _))
    (ru (n-1) (by omega) (by omega) _ _)

lemma dz (n : Int) (h : n ≠ 0) (w : (L.obj n).Carrier) :
    (L.d n).toFun w = (L.obj (n+1)).zero := by
  have t : (diffMap.f n).toFun w.1 =
      (diffMap.f n).toFun ((L.obj n).zero.1) :=
    congrArg _ (Prod.ext (unitEq n h _ _) (unitEq n h _ _))
  apply Eq.trans _ (mz (L.d n))
  apply Prod.ext
  · rfl
  · dsimp only [L, holimRHom, homotopyFiber, rHomPolyQ, QLinMap.zero]
    rw [t]; rfl

set_option maxHeartbeats 1000000 in
lemma nz0 : holimIdClass ≠ (cohomQVec L 0).zero := by
  intro e
  have h := inj (X := L) (n := 0) (dz _ (by decide))
    (x := cocycleMap comparisonMap 0 ⟨(1 : Rat), rfl⟩) (y := cocycleZero L 0) e
  exact one_ne_zero (α := Rat) (congrArg (fun x : Cocycle L 0 => x.val.1.1) h)

set_option maxHeartbeats 1000000 in
lemma gen0 (x : Cohom L 0) : ∃ c : Rat, x = (cohomQVec L 0).smul c holimIdClass := by
  refine Quot.inductionOn x fun a => ?_
  let u : Rat := a.val.1.1
  let v : Rat := a.val.1.2
  have e : (u-v)*1 + -0 = 0 :=
    congrArg (fun y : (L.obj (0+1)).Carrier => y.2.1.lin.toFun (PolyQ.const 1)) a.property
  have t : u = v := by simpa [sub_eq_zero] using e
  refine ⟨u, congrArg (Quot.mk (CoboundaryRel L 0)) (Subtype.ext
    (Prod.ext (Prod.ext ?_ ?_) (ru (-1) (by decide) (by decide) _ _)))⟩
  · exact (Rat.mul_one u).symm
  · exact t.symm.trans (Rat.mul_one u).symm

set_option maxHeartbeats 1000000 in
lemma vanish1 (x : Cohom L 1) : x = (cohomQVec L 1).zero := by
  refine Quot.inductionOn x fun a => ?_
  let f : (P qVecRat).Carrier := a.val.2.1
  let u : Rat := f.lin.toFun (PolyQ.const 1)
  apply Quot.sound
  refine ⟨((u, (0 : Rat)), (rHomPolyQ.obj (1-1-1)).zero), ?_⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply pmext
      intro p
      let z : Rat := f.lin.toFun p
      change (u-0)*p.evalZero + -0 = z + -0
      rw [sub_zero]
      exact congrArg (fun z : Rat => z + -0) ((Rat.mul_comm _ _).trans (valP f p).symm)
    · exact pu _ _

set_option maxHeartbeats 1000000 in
lemma nz2 : holimExt2Class ≠ (cohomQVec L 2).zero := by
  intro e
  let a : Cocycle L 2 := ⟨(((),()), ((P qVecZero).zero, ev)), rfl⟩
  have h := inj (X := L) (n := 2) (dz _ (by decide)) (x := a) (y := cocycleZero L 2) e
  exact one_ne_zero (α := Rat)
    (congrArg (fun x : Cocycle L 2 => x.val.2.2.lin.toFun (PolyQ.const 1)) h)

set_option maxHeartbeats 1000000 in
lemma gen2 (x : Cohom L 2) : ∃ c : Rat, x = (cohomQVec L 2).smul c holimExt2Class := by
  refine Quot.inductionOn x fun a => ?_
  exact ⟨a.val.2.2.lin.toFun (PolyQ.const 1), congrArg (Quot.mk (CoboundaryRel L 2))
    (Subtype.ext (Prod.ext rfl (Prod.ext (pu _ _) (spanP a.val.2.2))))⟩

def sh (Y : CochainQ) (j k : Int) (a : Cocycle Y (j+k)) :
    Cocycle (shiftCochain Y k) j :=
  ⟨a.val, by
    have tr : ∀ m (p : j+k+1 = m), p ▸ (Y.d (j+k)).toFun a.val = (Y.obj m).zero := by
      intro m p; cases p; exact a.property
    exact tr _ (by omega)⟩

lemma shrel (Y : CochainQ) (j k : Int) (a b : Cocycle Y (j+k))
    (h : CoboundaryRel Y (j+k) a b) :
    CoboundaryRel (shiftCochain Y k) j (sh Y j k a) (sh Y j k b) := by
  obtain ⟨w, hw⟩ := h
  have tr : ∀ (i m n : Int) (p : i = m) (q : i+1 = j+k)
      (r : m+1 = n) (s : j+k = n) (v : (Y.obj i).Carrier) (u : (Y.obj (j+k)).Carrier),
      (Y.d i).toFun v = q.symm ▸ u →
      r ▸ (Y.d m).toFun (p ▸ v) = s ▸ u := by
    intro i m n p q r s v u e
    subst m; subst n
    rw [e]
    have back : ∀ t (h : i+1 = t) (x : (Y.obj t).Carrier),
        h ▸ (h.symm ▸ x : (Y.obj (i+1)).Carrier) = x := by
      intro t h x; cases h; rfl
    exact back _ q u
  have castEq : ∀ m (p : j = m) (u : (Y.obj (j+k)).Carrier),
      (p ▸ u : ((shiftCochain Y k).obj m).Carrier) =
      ((congrArg (fun t => t+k) p) ▸ u : (Y.obj (m+k)).Carrier) := by
    intro m p u; cases p; rfl
  have p : j+k-1 = j-1+k := by omega
  refine ⟨(p ▸ w : (Y.obj (j-1+k)).Carrier), ?_⟩
  let u := (Y.obj (j+k)).add a.val ((Y.obj (j+k)).neg b.val)
  exact (tr _ _ _ p (Int.sub_add_cancel (j+k) 1) (by omega)
    (congrArg (fun t => t+k) (Int.sub_add_cancel j 1).symm) w u hw).trans
      (castEq _ (Int.sub_add_cancel j 1).symm u).symm

lemma shiftZero (Y : CochainQ) (j k : Int)
    (h : ∀ x : Cohom Y (j+k), x = (cohomQVec Y (j+k)).zero)
    (x : Cohom (shiftCochain Y k) j) : x = (cohomQVec (shiftCochain Y k) j).zero := by
  refine Quot.inductionOn x fun a => ?_
  have tr : ∀ m (p : j+k+1 = m) (u : (Y.obj (j+k+1)).Carrier),
      p ▸ u = (Y.obj m).zero → u = (Y.obj (j+k+1)).zero := by
    intro m p u; cases p; exact id
  let b : Cocycle Y (j+k) := ⟨a.val, tr (j+1+k) (by omega) _ a.property⟩
  let f : Cohom Y (j+k) → Cohom (shiftCochain Y k) j :=
    Quot.lift (fun t => cls (sh Y j k t)) (fun v w e => Quot.sound (shrel Y j k v w e))
  exact congrArg f (h (cls b))

lemma unscale (V : QVec) (x : V.Carrier) {c : Rat} (hc : c ≠ 0)
    (u : V.zero = V.smul c x) : x = V.zero := by
  calc
    x = V.smul (c⁻¹*c) x := by rw [inv_mul_cancel₀ hc, V.one_smul]
    _ = V.smul c⁻¹ V.zero := by rw [V.mul_smul, ← u]
    _ = V.zero := ((QLinMap.zero V V).map_smul c⁻¹ V.zero).symm

lemma rigid (Y : CochainQ) (k : Int) (h : HasScalarEndQ Y) (hk : k ≠ 0)
    (f : (derivedHomQ Y (shiftCochain Y k)).Carrier) :
    f = (derivedHomQ Y (shiftCochain Y k)).zero := by
  funext j
  apply lext
  intro x
  let g : (derivedHomQ Y Y).Carrier := fun i =>
    if i = j then QLinMap.id _ else QLinMap.zero _ _
  obtain ⟨c,e⟩ := h g
  have t (i : Int) (v : (cohomQVec Y i).Carrier) :
      (g i).toFun v = (cohomQVec Y i).smul c v :=
    congrArg (fun z : (derivedHomQ Y Y).Carrier => (z i).toFun v) e
  by_cases hc : c = 0
  · have u := t j x
    simp only [g, if_pos rfl, QLinMap.id, hc, sz] at u
    rw [u]
    exact mz _
  · apply shiftZero Y j k
    intro v
    have u := t (j+k) v
    simp only [g, if_neg (show j+k ≠ j by omega), QLinMap.zero] at u
    exact unscale _ _ hc u

lemma uniq {C : QLinearCat} (F G : QLinearFunctor catRat C)
    (h : F.comp evalZeroFunctor = G.comp evalZeroFunctor) : F = G := by
  have e : F.obj = G.obj := by
    funext x
    exact congrArg (fun T : QLinearFunctor catPoly C => T.obj ()) h
  have eqmap (T : QLinearFunctor catRat C) (x y : catRat.Obj)
      (a : (catRat.Hom x y).Carrier) :
      T.map a = (C.Hom (T.obj x) (T.obj x)).smul a (C.id (T.obj x)) := by
    have t := T.map_smul a (catRat.id x)
    rw [T.map_id] at t
    exact (congrArg (@T.map x x) (Rat.mul_one a).symm).trans t
  cases F with
  | mk f m i c a s =>
    cases G with
    | mk g l j d b t =>
      change f = g at e
      subst g
      have u : @m = @l := by
        funext x y z
        exact (eqmap ⟨f,m,i,c,a,s⟩ x y z).trans (eqmap ⟨f,l,j,d,b,t⟩ x y z).symm
      cases u
      rfl

lemma scalar (Y : CochainQ) (E : QLinIso (derivedHomQ Y Y) (cohomQVec L 0)) :
    HasScalarEndQ Y := by
  let V := derivedHomQ Y Y
  let v := E.invMap.toFun holimIdClass
  have gen (x : V.Carrier) : ∃ c : Rat, x = V.smul c v := by
    obtain ⟨c,h⟩ := gen0 (E.toMap.toFun x)
    exact ⟨c, (E.left_inv x).symm.trans
      ((congrArg E.invMap.toFun h).trans (E.invMap.map_smul c holimIdClass))⟩
  obtain ⟨a,ha⟩ := gen (derivedId Y)
  intro f
  obtain ⟨b,hb⟩ := gen f
  by_cases h : a = 0
  · subst a
    rw [sz] at ha
    refine ⟨0, ?_⟩
    rw [sz]
    funext j
    apply lext
    intro x
    exact congrArg (fun z : V.Carrier => (z j).toFun ((f j).toFun x)) ha
  · refine ⟨b * a⁻¹, ?_⟩
    change f = V.smul _ _
    rw [ha, ← V.mul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]
    exact hb

end Helper

open Helper

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_455781.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨kos, rh0, rh1, ?_⟩,
    ⟨⟨nz0, gen0⟩, vanish1, ⟨nz2, gen2⟩, ?_, ?_⟩, rigid, ?_⟩
  · intro C F0 F1 F2 h k
    exact ⟨F1, rfl, uniq F1 F2 (h.trans k.symm), h, fun _ e => e⟩
  · intro V W
    constructor
    · intro f g e
      exact congrArg ModLimitHom.f1 e
    · rintro ⟨f,g,h⟩
      have e : f = g := lext h
      subst g
      exact ⟨f, rfl⟩
  · intro X
    exact ⟨X.M1, ⟨QLinMap.id _, X.iso.toMap, fun _ => rfl⟩,
      ⟨QLinMap.id _, X.iso.invMap, fun x => (X.iso.left_inv x).symm⟩,
      fun _ => rfl, X.iso.left_inv, fun _ => rfl, X.iso.right_inv⟩
  · intro n h k x
    exact Quot.inductionOn x fun a => congrArg (Quot.mk (CoboundaryRel rHomPolyQ n))
      (Subtype.ext (ru n h k a.val (cocycleZero rHomPolyQ n).val))
  · intro n h k x
    by_cases t : n = 1
    · subst n; exact vanish1 x
    exact Quot.inductionOn x fun a => congrArg (Quot.mk (CoboundaryRel L n))
      (Subtype.ext (small n h t k a.val (cocycleZero L n).val))
  · intro h
    obtain ⟨x,e⟩ := (h 2).2 holimExt2Class
    apply nz2
    rw [← e]
    refine Quot.inductionOn x fun a => ?_
    have t : a = cocycleZero unitCochain 2 :=
      Subtype.ext (unitEq 2 (by decide) _ _)
    rw [t]
    rfl
  · rintro ⟨Y, ⟨E⟩, ⟨F⟩⟩
    apply nz2
    exact (F.right_inv holimExt2Class).symm.trans
      ((congrArg F.toMap.toFun (rigid Y 2 (scalar Y E) (by decide)
        (F.invMap.toFun holimExt2Class))).trans (mz F.toMap))
