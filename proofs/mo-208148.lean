import OMAStatements.S_mo_208148

open OMA.S_mo_208148

namespace Split

variable {r s t : Nat} {R S : CommRingData}

lemma eqv (u v : IntVec r) : vecEqBool u v = true ↔ u = v := by
  unfold vecEqBool
  induction r with
  | zero => exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
  | succ r ih =>
    rw [vecEqBoolAux, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h, e⟩
      funext i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact congrFun e j
    · rintro rfl
      exact ⟨rfl, rfl⟩

lemma fst (u v : IntVec r) : vecFst (vecCat u v) = u := by
  funext i
  simp [vecFst, vecCat, i.isLt]

lemma snd (u v : IntVec r) : vecSnd (vecCat u v) = v := by
  funext i
  dsimp only [vecSnd, vecCat]
  rw [dif_neg (by omega)]
  exact congrArg v (Fin.ext (by dsimp; omega))

lemma cat (u v a b : IntVec r) :
    vecCat u v = vecCat a b ↔ u = a ∧ v = b := by
  constructor
  · intro h
    exact ⟨by simpa only [fst] using congrArg vecFst h,
      by simpa only [snd] using congrArg vecSnd h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma az (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma mo (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma mz (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have e := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at e
  exact e.symm

lemma ext {x y : Laurent R r}
    (h : ∀ m, laurentCoeff R x m = laurentCoeff R y m) : x = y := by
  induction x using Quot.ind with | _ l =>
  induction y using Quot.ind with | _ k =>
  exact Quot.sound h

lemma app (l k : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff R (l ++ k) m = R.add (evalCoeff R l m) (evalCoeff R k m) := by
  induction l with
  | nil => exact (R.zero_add _).symm
  | cons p l ih =>
    simp only [List.cons_append, evalCoeff, ih]
    split
    · rw [R.add_assoc]
    · rfl

lemma term (a u v : IntVec r) (c : R.Carrier) (l : List (IntVec r × R.Carrier)) :
    evalCoeff R (tensorProdTerm R a c l) (vecCat u v) =
      if vecEqBool a u then R.mul c (evalCoeff R l v) else R.zero := by
  induction l with
  | nil => simp [tensorProdTerm, evalCoeff, mz]
  | cons p l ih =>
    have e : vecEqBool (vecCat a p.1) (vecCat u v) =
        (vecEqBool a u && vecEqBool p.1 v) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, eqv, eqv, eqv, cat]
    simp only [tensorProdTerm, evalCoeff, ih, e]
    cases vecEqBool a u <;> cases vecEqBool p.1 v <;> simp [R.left_distrib]

lemma tensor (x y : Laurent R r) (u v : IntVec r) :
    laurentCoeff R (tensorProd R x y) (vecCat u v) =
      R.mul (laurentCoeff R x u) (laurentCoeff R y v) := by
  induction x using Quot.ind with | _ l =>
  induction y using Quot.ind with | _ k =>
  change evalCoeff R (tensorProdRaw R l k) _ = R.mul (evalCoeff R l u) (evalCoeff R k v)
  induction l with
  | nil =>
    dsimp only [tensorProdRaw, evalCoeff]
    rw [R.mul_comm, mz]
  | cons p l ih =>
    dsimp only [tensorProdRaw, evalCoeff]
    rw [app, term, ih]
    split
    · rw [R.mul_comm (R.add _ _), R.left_distrib, R.mul_comm (evalCoeff R k v),
        R.mul_comm (evalCoeff R k v)]
    · exact R.zero_add _

lemma off (x : Laurent R r) {u v : IntVec r} (h : u ≠ v) :
    laurentCoeff R (laurentComul R x) (vecCat u v) = R.zero := by
  induction x using Quot.ind with | _ l =>
  change evalCoeff R (mapIntVecRaw (R := R) (fun m => vecCat m m) l) _ = _
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [mapIntVecRaw, evalCoeff, ih]
    apply if_neg
    rw [eqv, cat]
    exact fun e => h (e.1.symm.trans e.2)

lemma counit (u : IntVec r) (c : R.Carrier) :
    laurentCounit R (Quot.mk _ [(u,c)]) = c := by
  change R.add (R.mul c R.one) R.zero = c
  rw [az, mo]

lemma rigid (A : IntegralDomainData) (r : Nat) (x : Laurent A.toCommRingData r) :
    isGroupLike A.toCommRingData x ↔ ∃ m : IntVec r, x = monomial A.toCommRingData m := by
  let R := A.toCommRingData
  constructor
  · rintro ⟨hd, hc⟩
    have hn : ∃ u, laurentCoeff R x u ≠ R.zero := by
      apply Classical.byContradiction
      intro h
      have e : x = laurentZero R r := ext fun u => Classical.byContradiction
        (fun hu => h ⟨u, hu⟩)
      rw [e] at hc
      exact A.one_ne_zero hc.symm
    obtain ⟨u, hu⟩ := hn
    let c := laurentCoeff R x u
    have he : x = Quot.mk (laurentRel R r) [(u,c)] := by
      apply ext
      intro v
      change laurentCoeff R x v = evalCoeff R [(u,c)] v
      simp only [evalCoeff, az]
      split
      · next h => rw [eqv] at h; subst v; rfl
      · next h =>
        rw [eqv] at h
        have e := off x h
        rw [hd, tensor] at e
        exact (A.mul_eq_zero _ _ e).resolve_left hu
    refine ⟨u, he.trans ?_⟩
    have ec : c = R.one := (counit u c).symm.trans
      ((congrArg (laurentCounit R) he.symm).trans hc)
    rw [ec]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨?_, counit u R.one⟩
    change Quot.mk (laurentRel R (r+r)) [(vecCat u u,R.one)] =
      Quot.mk _ [(vecCat u u,R.mul R.one R.one)]
    rw [R.one_mul]

abbrev pack (R : CommRingData) (l : List (IntVec r × R.Carrier)) : Laurent R r :=
  Quot.mk _ l

lemma cons (u : IntVec r) (c : R.Carrier) (l : List (IntVec r × R.Carrier)) :
    pack R ((u,c) :: l) =
      laurentAdd R (laurentSmul R c (monomial R u)) (pack R l) := by
  change _ = pack R ((u, R.mul c R.one) :: l)
  rw [mo]

lemma mapMono (a : IntVec s → IntVec r) (u : IntVec s) :
    intVecFunToLaurent R a (monomial R u) = monomial R (a u) := rfl

lemma mulMono (R : CommRingData) (u v : IntVec r) :
    laurentMul R (monomial R u) (monomial R v) = monomial R (vecAdd u v) := by
  change pack R [(vecAdd u v, R.mul R.one R.one)] = _
  rw [R.one_mul]
  rfl

lemma tenMono (R : CommRingData) (u v : IntVec r) :
    tensorProd R (monomial R u) (monomial R v) = monomial R (vecCat u v) := by
  change pack R [(vecCat u v, R.mul R.one R.one)] = _
  rw [R.one_mul]
  rfl

lemma unitTerm (x : Laurent R r) :
    laurentAdd R (laurentSmul R R.one x) (laurentZero R r) = x := by
  induction x using Quot.ind with | _ l =>
  change pack R (laurentSmulRaw R R.one l ++ []) = pack R l
  rw [List.append_nil]
  apply congrArg (pack R)
  induction l with
  | nil => rfl
  | cons p l ih => simp only [laurentSmulRaw, R.one_mul, ih]

lemma image (f : TorusHopfHom R s r) (u : IntVec s) :
    isGroupLike R (f.toFun (monomial R u)) := by
  constructor
  · rw [f.map_comul]
    change mapTensorRaw R f.toFun f.toFun [(vecCat u u, R.one)] = _
    rw [mapTensorRaw, fst, snd, mapTensorRaw, unitTerm]
  · rw [f.map_counit]
    exact counit u R.one

lemma inj (A : IntegralDomainData) {u v : IntVec r}
    (h : monomial A.toCommRingData u = monomial A.toCommRingData v) : u = v := by
  have e := congrArg (fun x => laurentCoeff A.toCommRingData x u) h
  change evalCoeff A.toCommRingData [(u,A.one)] u =
    evalCoeff A.toCommRingData [(v,A.one)] u at e
  simp only [evalCoeff, (eqv u u).mpr rfl, ↓reduceIte, az] at e
  split at e
  · next hv => exact ((eqv v u).mp hv).symm
  · exact False.elim (A.one_ne_zero e)

lemma linear (f : TorusHopfHom R s r) (a : IntVec s → IntVec r)
    (h : ∀ u, f.toFun (monomial R u) = monomial R (a u)) (x : Laurent R s) :
    f.toFun x = intVecFunToLaurent R a x := by
  induction x using Quot.ind with | _ l =>
  change f.toFun (pack R l) = pack R (mapIntVecRaw a l)
  induction l with
  | nil => exact f.map_zero
  | cons p l ih =>
    obtain ⟨u,c⟩ := p
    rw [mapIntVecRaw, cons, cons, f.map_add, f.map_smul, h, ih]

lemma classify (A : IntegralDomainData) (s r : Nat) (f : TorusHopfHom A.toCommRingData s r) :
    ∃ a : IntVecHom s r,
      (∀ x, f.toFun x = intVecFunToLaurent A.toCommRingData a.toFun x) ∧
      (∀ b : IntVecHom s r,
        (∀ x, f.toFun x = intVecFunToLaurent A.toCommRingData b.toFun x) → b = a) := by
  let R := A.toCommRingData
  have ex := fun u => (rigid A r _).mp (image f u)
  let a := fun u => Classical.choose (ex u)
  have h : ∀ u, f.toFun (monomial R u) = monomial R (a u) :=
    fun u => Classical.choose_spec (ex u)
  have add : ∀ u v, a (vecAdd u v) = vecAdd (a u) (a v) := by
    intro u v
    apply inj A
    rw [← h, ← mulMono, f.map_mul, h, h, mulMono]
  refine ⟨⟨a,add⟩, linear f a h, ?_⟩
  rintro ⟨b,hb⟩ e
  have he : b = a := funext fun u => inj A ((e (monomial R u)).symm.trans (h u))
  subst b
  rfl

variable (a : IntVecHom s r)

lemma mapAppend (l k : List (IntVec s × R.Carrier)) :
    mapIntVecRaw (R := R) a.toFun (l ++ k) =
      mapIntVecRaw (R := R) a.toFun l ++ mapIntVecRaw (R := R) a.toFun k := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, mapIntVecRaw, ih]

lemma mapTerm (u : IntVec s) (c : R.Carrier) (l : List (IntVec s × R.Carrier)) :
    mapIntVecRaw (R := R) a.toFun (laurentMulTerm R u c l) =
      laurentMulTerm R (a.toFun u) c (mapIntVecRaw a.toFun l) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [laurentMulTerm, mapIntVecRaw, a.map_add, ih]

lemma mapDelta (l : List (IntVec s × R.Carrier)) :
    pack R (mapIntVecRaw (fun u => vecCat u u) (mapIntVecRaw a.toFun l)) =
      mapTensorRaw R (intVecFunToLaurent R a.toFun) (intVecFunToLaurent R a.toFun)
        (mapIntVecRaw (fun u => vecCat u u) l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [mapIntVecRaw, mapTensorRaw, fst, snd, mapMono, tenMono, ← ih]
    exact cons _ _ _

def induce (R : CommRingData) (a : IntVecHom s r) : TorusHopfHom R s r where
  toFun := intVecFunToLaurent R a.toFun
  map_zero := rfl
  map_one := by
    have e : a.toFun (vecZero s) = vecZero r := by
      have h := a.map_add (vecZero s) (vecZero s)
      have hz : vecAdd (vecZero s) (vecZero s) = vecZero s := rfl
      rw [hz] at h
      funext i
      have hi := congrFun h i
      change a.toFun (vecZero s) i = a.toFun (vecZero s) i + a.toFun (vecZero s) i at hi
      change _ = (0 : Int)
      omega
    exact congrArg (monomial R) e
  map_add x y := by
    induction x using Quot.ind with | _ l =>
    induction y using Quot.ind with | _ k =>
    exact congrArg (pack R) (mapAppend a l k)
  map_mul x y := by
    induction x using Quot.ind with | _ l =>
    induction y using Quot.ind with | _ k =>
    change pack R (mapIntVecRaw a.toFun (laurentMulRaw R l k)) =
      pack R (laurentMulRaw R (mapIntVecRaw a.toFun l) (mapIntVecRaw a.toFun k))
    apply congrArg (pack R)
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [laurentMulRaw, mapIntVecRaw, mapAppend, mapTerm, ih]
  map_smul c x := by
    induction x using Quot.ind with | _ l =>
    change pack R (mapIntVecRaw a.toFun (laurentSmulRaw R c l)) =
      pack R (laurentSmulRaw R c (mapIntVecRaw a.toFun l))
    apply congrArg (pack R)
    induction l with
    | nil => rfl
    | cons p l ih => simp only [laurentSmulRaw, mapIntVecRaw, ih]
  map_counit x := by
    induction x using Quot.ind with | _ l =>
    change laurentCounit R (pack R (mapIntVecRaw a.toFun l)) = laurentCounit R (pack R l)
    induction l with
    | nil => rfl
    | cons p l ih => exact congrArg (R.add (R.mul p.2 R.one)) ih
  map_comul x := by
    induction x using Quot.ind with | _ l =>
    exact mapDelta a l

lemma scalar (i : RingHom R S) (x : Laurent R s) :
    intVecFunToLaurent S a.toFun (mapScalar i x) =
      mapScalar i (intVecFunToLaurent R a.toFun x) := by
  induction x using Quot.ind with | _ l =>
  change pack S (mapIntVecRaw a.toFun (mapScalarRaw i l)) =
    pack S (mapScalarRaw i (mapIntVecRaw a.toFun l))
  apply congrArg (pack S)
  induction l with
  | nil => rfl
  | cons p l ih => simp only [mapScalarRaw, mapIntVecRaw, ih]

lemma scCoeff (i : RingHom R S) (x : Laurent R s) (m : IntVec s) :
    laurentCoeff S (mapScalar i x) m = i.toFun (laurentCoeff R x m) := by
  induction x using Quot.ind with | _ l =>
  change evalCoeff S (mapScalarRaw i l) m = i.toFun (evalCoeff R l m)
  induction l with
  | nil => exact i.map_zero.symm
  | cons p l ih =>
    simp only [mapScalarRaw, evalCoeff, ih]
    split
    · exact (i.map_add _ _).symm
    · rfl

lemma homExt {f g : TorusHopfHom R s r} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

lemma isoExt {f g : TorusHopfIso R s r}
    (h : ∀ x, f.toHom.toFun x = g.toHom.toFun x) : f = g := by
  have e := homExt h
  have d : f.invHom = g.invHom := by
    apply homExt
    intro x
    calc
      _ = g.invHom.toFun (g.toHom.toFun (f.invHom.toFun x)) := (g.left_inv _).symm
      _ = _ := by rw [← e, f.right_inv]
  cases f
  cases g
  cases e
  cases d
  rfl

lemma compose (A : IntegralDomainData) (f : TorusHopfHom A.toCommRingData s r)
    (g : TorusHopfHom A.toCommRingData r t) :
    ∃ h : TorusHopfHom A.toCommRingData s t, ∀ x, h.toFun x = g.toFun (f.toFun x) := by
  obtain ⟨b,hb,_⟩ := classify A s r f
  obtain ⟨c,hc,_⟩ := classify A r t g
  let d : IntVecHom s t := ⟨fun u => c.toFun (b.toFun u), by
    intro u v
    rw [b.map_add, c.map_add]⟩
  let R := A.toCommRingData
  refine ⟨induce R d, fun x => ?_⟩
  rw [hc, hb]
  induction x using Quot.ind with | _ l =>
  change pack R (mapIntVecRaw d.toFun l) =
    pack R (mapIntVecRaw c.toFun (mapIntVecRaw b.toFun l))
  apply congrArg (pack R)
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [mapIntVecRaw, ih]
    rfl

variable {F : FieldData}

lemma embed (D : DiscreteValRingData F)
    {x y : Laurent (ringOfIntegers D).toCommRingData s}
    (h : mapScalar (valRingEmbed D) x = mapScalar (valRingEmbed D) y) : x = y := by
  apply ext
  intro m
  apply Subtype.ext
  exact (scCoeff (valRingEmbed D) x m).symm.trans
    ((congrArg (fun z => laurentCoeff F.toCommRingData z m) h).trans
      (scCoeff (valRingEmbed D) y m))

lemma liftHom (F : FieldData) (D : DiscreteValRingData F) (s r : Nat)
    (f : TorusHopfHom F.toCommRingData s r) :
    ∃ g : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
      isBaseChange (valRingEmbed D) g f ∧
        ∀ g', isBaseChange (valRingEmbed D) g' f → g' = g := by
  obtain ⟨b,hb,_⟩ := classify F.toIntegralDomainData s r f
  let g := induce (ringOfIntegers D).toCommRingData b
  have h : isBaseChange (valRingEmbed D) g f :=
    fun x => (hb _).trans (scalar b (valRingEmbed D) x)
  exact ⟨g, h, fun g' h' => homExt fun x => embed D ((h' x).symm.trans (h x))⟩

lemma lattice (F : FieldData) (D : DiscreteValRingData F) (s r : Nat)
    (f : TorusHopfIso F.toCommRingData s r) (x : Laurent F.toCommRingData r) :
    (∃ y, f.toHom.toFun (mapScalar (valRingEmbed D) y) = x) ↔
      (∃ z, mapScalar (valRingEmbed D) z = x) := by
  obtain ⟨g,hg,_⟩ := liftHom F D s r f.toHom
  obtain ⟨k,hk,_⟩ := liftHom F D r s f.invHom
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨g.toFun y, (hg y).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨k.toFun z, by rw [← hk, f.right_inv]⟩

lemma transition (D : DiscreteValRingData F)
    (f : TorusHopfIso F.toCommRingData s t) (g : TorusHopfIso F.toCommRingData r t) :
    ∃ h : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
      ∀ y, g.toHom.toFun (mapScalar (valRingEmbed D) (h.toFun y)) =
        f.toHom.toFun (mapScalar (valRingEmbed D) y) := by
  obtain ⟨c,hc⟩ := compose F.toIntegralDomainData f.toHom g.invHom
  obtain ⟨h,hh,_⟩ := liftHom F D s r c
  refine ⟨h, fun y => ?_⟩
  rw [← hh, hc, g.right_inv]

lemma cancel (D : DiscreteValRingData F) (f : TorusHopfIso F.toCommRingData s t)
    {x y : Laurent (ringOfIntegers D).toCommRingData s}
    (h : f.toHom.toFun (mapScalar (valRingEmbed D) x) =
      f.toHom.toFun (mapScalar (valRingEmbed D) y)) : x = y := by
  apply embed D
  exact (f.left_inv _).symm.trans ((congrArg f.invHom.toFun h).trans (f.left_inv _))

lemma models (F : FieldData) (D : DiscreteValRingData F) (s r t : Nat)
    (f : TorusHopfIso F.toCommRingData s t) (g : TorusHopfIso F.toCommRingData r t) :
    ∃ h : TorusHopfIso (ringOfIntegers D).toCommRingData s r,
      (∀ y, g.toHom.toFun (mapScalar (valRingEmbed D) (h.toHom.toFun y)) =
        f.toHom.toFun (mapScalar (valRingEmbed D) y)) ∧
      ∀ k : TorusHopfIso (ringOfIntegers D).toCommRingData s r,
        (∀ y, g.toHom.toFun (mapScalar (valRingEmbed D) (k.toHom.toFun y)) =
          f.toHom.toFun (mapScalar (valRingEmbed D) y)) → k = h := by
  obtain ⟨b,hb⟩ := transition D f g
  obtain ⟨c,hc⟩ := transition D g f
  refine ⟨⟨b,c,fun x => cancel D f ((hc _).trans (hb x)),
    fun y => cancel D g ((hb _).trans (hc y))⟩, hb, ?_⟩
  exact fun k hk => isoExt fun x => cancel D g ((hk x).trans (hb x).symm)

lemma fraction (F : FieldData) (D : DiscreteValRingData F) (x : F.Carrier) :
    ∃ a b : (ringOfIntegers D).Carrier,
      b ≠ (ringOfIntegers D).zero ∧ F.mul b.1 x = a.1 := by
  by_cases h : optIntLe (some 0) (D.val x)
  · exact ⟨⟨x,h⟩, (ringOfIntegers D).one, (ringOfIntegers D).one_ne_zero, F.one_mul x⟩
  have hn : x ≠ F.zero := fun e => h (by rw [(D.val_eq_none_iff x).mpr e]; trivial)
  have he := congrArg D.val (F.mul_inv x hn)
  rw [D.val_mul, D.val_one] at he
  cases hx : D.val x with
  | none => exact False.elim (hn ((D.val_eq_none_iff x).mp hx))
  | some k =>
    rw [hx] at h he
    cases hi : D.val (F.inv x) with
    | none => rw [hi] at he; cases he
    | some j =>
      rw [hi] at he
      change some (k + j) = some 0 at he
      have e := Option.some.inj he
      change ¬ 0 ≤ k at h
      have hj : optIntLe (some 0) (D.val (F.inv x)) := by
        rw [hi]
        change 0 ≤ j
        omega
      refine ⟨(ringOfIntegers D).one, ⟨F.inv x,hj⟩, ?_, (F.mul_comm _ _).trans (F.mul_inv x hn)⟩
      intro hz
      have hh := (D.val_eq_none_iff (F.inv x)).mpr (congrArg Subtype.val hz)
      rw [hi] at hh
      cases hh

lemma bounded (F : FieldData) (D : DiscreteValRingData F) (r : Nat) :
    isBoundedSubgroup D (integralPointsSubgroup D r) ∧
      ∀ H : TorusSubgroup F r, isBoundedSubgroup D H →
        ∀ x : TorusPoints F r, H.mem x → (integralPointsSubgroup D r).mem x := by
  refine ⟨⟨0,fun x hx i => ⟨0,hx i,by omega,by omega⟩⟩, ?_⟩
  rintro H ⟨B,hB⟩
  have step (n : Nat) (bound : ∀ x, H.mem x → ∀ i,
      ∃ k : Int, D.val (x i).1 = some k ∧ -(n : Int) ≤ k ∧ k ≤ n) :
      ∀ x, H.mem x → ∀ i, D.val (x i).1 = some 0 := by
    induction n with
    | zero =>
      intro x hx i
      obtain ⟨k,hk,hl,hr⟩ := bound x hx i
      rw [hk, show k = 0 by omega]
    | succ n ih =>
      apply ih
      intro x hx i
      obtain ⟨k,hk,_,_⟩ := bound x hx i
      obtain ⟨j,hj,hl,hr⟩ := bound _ (H.mul_mem x x hx hx) i
      change D.val (F.mul (x i).1 (x i).1) = some j at hj
      rw [D.val_mul, hk] at hj
      have e : k + k = j := Option.some.inj hj
      exact ⟨k,hk,by omega,by omega⟩
  apply step B.toNat
  intro x hx i
  obtain ⟨k,hk,hl,hr⟩ := hB x hx i
  exact ⟨k,hk,by omega,by omega⟩

end Split

theorem OMA.solution : type_of% @OMA.S_mo_208148.main :=
  ⟨Split.fraction, Split.rigid, Split.classify, Split.liftHom, Split.lattice,
    Split.models, Split.bounded⟩
