import OMAStatements.S_mo_362489
import Mathlib

-- Problem: mo-362489
-- Upstream: https://mathoverflow.net/questions/362489
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_362489
open OMA.S_mo_362489
instance (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩
instance (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  neg := A.neg
  zero := A.zero
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  neg_add_cancel a := (A.add_comm _ _).trans (A.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A B I : AbGroup} {C D : ChainComplex} {n : ℕ}

def lin (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def pack (G : Type) [AddCommGroup G] : AbGroup :=
  ⟨G, 0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, add_neg_cancel⟩

lemma detect (hi : IsInjectiveCogenerator I) (S : AddSubgroup A.Carrier) (x : A.Carrier)
    (h : ∀ g : A.Carrier →+ I.Carrier, (∀ a ∈ S, g a = 0) → g x = 0) : x ∈ S := by
  let q := QuotientAddGroup.mk' S
  apply (QuotientAddGroup.eq_zero_iff (N := S) x).mp
  apply hi.2 (pack (A.Carrier ⧸ S)) (q x)
  intro φ
  apply h ((lin φ).comp q)
  intro a ha
  change lin φ (q a) = 0
  have e : q a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
  rw [e]
  exact map_zero (lin φ)

lemma factor (hi : IsInjectiveCogenerator I) (d : A.Carrier →+ B.Carrier)
    (g : A.Carrier →+ I.Carrier) (h : ∀ x, d x = 0 → g x = 0) :
    ∃ b : AbHom B I, ∀ x, b.toFun (d x) = g x := by
  have hs : Function.Surjective d.rangeRestrict := d.rangeRestrict_surjective
  have hk : d.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    exact h x (congrArg Subtype.val (show d.rangeRestrict x = 0 from hx))
  let p := d.rangeRestrict.liftOfSurjective hs (⟨g, hk⟩ : {u // d.rangeRestrict.ker ≤ u.ker})
  obtain ⟨b,hb⟩ := hi.1 (pack d.range) B ⟨Subtype.val, fun _ _ => rfl⟩
    (fun _ _ => Subtype.ext) ⟨p, map_add p⟩
  refine ⟨b, fun x => (hb (d.rangeRestrict x)).trans ?_⟩
  change p (d.rangeRestrict x) = g x
  simp [p]

lemma hext {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma cext {f g : ChainMap C D} (h : ∀ k x, (f.f k).toFun x = (g.f k).toFun x) : f = g := by
  cases f; cases g; congr; exact funext fun k => hext (h k)

def readMap (f : ChainMap C (emComplex A n)) : Cocycle C A n :=
  ⟨⟨fun x => (f.f n).toFun x rfl, fun x y => congrFun ((f.f n).map_add x y) rfl⟩,
    fun x => congrFun (f.comm n x).symm rfl⟩

def writeMap (p : Cocycle C A n) : ChainMap C (emComplex A n) where
  f k := ⟨fun x e => p.val.toFun (e ▸ x), by
    intro x y
    funext e
    subst k
    exact p.val.map_add x y⟩
  comm k x := by
    funext e
    subst k
    exact (p.property x).symm

lemma read_write (p : Cocycle C A n) : readMap (writeMap p) = p :=
  Subtype.ext (hext fun _ => rfl)

lemma write_read (f : ChainMap C (emComplex A n)) : writeMap (readMap f) = f := by
  apply cext
  intro k x
  funext e
  subst k
  rfl

def readQ : ChainHtpyClasses C (emComplex A n) → Cohomology C A n :=
  Quot.lift (fun f => Quot.mk _ (readMap f)) (by
    rintro f g ⟨s⟩
    apply Quot.sound
    cases n with
    | zero =>
      apply Subtype.ext
      apply hext
      intro x
      apply sub_eq_zero.mp
      exact (congrFun (s.htpy_zero x) rfl).symm
    | succ k =>
      refine ⟨⟨fun x => (s.s k).toFun x rfl, fun x y => congrFun ((s.s k).map_add x y) rfl⟩, ?_⟩
      intro x
      exact (A.zero_add _).symm.trans (congrFun (s.htpy_succ k x) rfl))

def writeQ : Cohomology C A n → ChainHtpyClasses C (emComplex A n) :=
  Quot.lift (fun p => Quot.mk _ (writeMap p)) (by
    intro p q h
    cases n with
    | zero =>
      change p = q at h
      rw [h]
    | succ k =>
      obtain ⟨b,hb⟩ := h
      apply Quot.sound
      refine ⟨⟨fun j => ⟨fun x e => b.toFun ((Nat.succ.inj e) ▸ x), ?_⟩, ?_, ?_⟩⟩
      · intro x y
        funext e
        have := Nat.succ.inj e
        subst j
        exact b.map_add x y
      · intro x
        funext e
        cases e
      · intro j x
        funext e
        have := Nat.succ.inj e
        subst j
        exact (A.zero_add _).trans (hb x))

lemma invL (x : Cohomology C A n) : readQ (writeQ x) = x := by
  induction x using Quot.ind
  exact congrArg (Quot.mk _) (read_write _)

lemma invR (x : ChainHtpyClasses C (emComplex A n)) : writeQ (readQ x) = x := by
  induction x using Quot.ind
  exact congrArg (Quot.mk _) (write_read _)

lemma natural (f : ChainMap C D) (x : Cohomology D A n) :
    writeQ (cohomologyMap f A n x) = precompHtpy f (writeQ x) := by
  induction x using Quot.ind
  apply congrArg (Quot.mk _)
  apply cext
  intro k y
  funext e
  subst k
  rfl

def cycles (C : ChainComplex) : (k : ℕ) → AddSubgroup (C.obj k).Carrier
  | 0 => ⊤
  | k+1 => (lin (C.d k)).ker

lemma memZ (x : (C.obj n).Carrier) : x ∈ cycles C n ↔ IsCycle C n x := by
  cases n
  · exact iff_of_true (AddSubgroup.mem_top _) trivial
  · exact Iff.rfl

def send (f : ChainMap C D) (x : Cycle C n) : Cycle D n :=
  ⟨lin (f.f n) x.val, by
    cases n with
    | zero => trivial
    | succ k =>
      exact (f.comm k _).trans ((congrArg (lin (f.f k)) x.property).trans (map_zero _))⟩

def cls (x : Cycle C n) : Homology C n := Quot.mk _ x

lemma same (x y : Cycle C n) : cls x = cls y ↔
    x.val - y.val ∈ (lin (C.d n)).range := by
  let S := (lin (C.d n)).range
  let q := QuotientAddGroup.mk' S
  let u : Homology C n → (C.obj n).Carrier ⧸ S := Quot.lift (fun a => q a.val) (by
    rintro a b ⟨t,ht⟩
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨t,ht⟩)
  constructor
  · intro h
    have e : q x.val = q y.val := congrArg u h
    apply (QuotientAddGroup.eq_zero_iff (N := S) _).mp
    change q (x.val - y.val) = 0
    rw [map_sub,e,sub_self]
  · exact fun h => Quot.sound h

def pair (x : Cycle C n) : Cohomology C I n → I.Carrier :=
  Quot.lift (fun p => p.val.toFun x.val) (by
    intro p q h
    cases n with
    | zero =>
      change p = q at h
      rw [h]
    | succ k =>
      obtain ⟨b,hb⟩ := h
      apply sub_eq_zero.mp
      exact (hb x.val).symm.trans ((congrArg (lin b) x.property).trans (map_zero _)))

def evalH (p : Cocycle C I n) : Homology C n → I.Carrier :=
  Quot.lift (fun a => p.val.toFun a.val) (by
    rintro a b ⟨t,ht⟩
    change lin p.val a.val = lin p.val b.val
    apply sub_eq_zero.mp
    rw [← map_sub, show a.val - b.val = (C.d n).toFun t from ht.symm]
    exact p.property t)

def nilCo (C : ChainComplex) (I : AbGroup) (n : ℕ) : Cocycle C I n :=
  ⟨⟨fun _ => I.zero, fun _ _ => (I.zero_add _).symm⟩, fun _ => rfl⟩

lemma vanish (hi : IsInjectiveCogenerator I) (p : Cocycle C I n)
    (h : ∀ x : Cycle C n, p.val.toFun x.val = 0) :
    Quot.mk (Cohomologous C I n) p = Quot.mk _ (nilCo C I n) := by
  apply Quot.sound
  cases n with
  | zero => exact Subtype.ext (hext fun x => h ⟨x,trivial⟩)
  | succ k =>
    obtain ⟨b,hb⟩ := factor hi (lin (C.d k)) (lin p.val) (fun x hx => h ⟨x,hx⟩)
    refine ⟨b, fun x => ?_⟩
    exact (hb x).trans (sub_zero _).symm

lemma reflectH (hi : IsInjectiveCogenerator I) (f : ChainMap C D)
    (h : Function.Bijective (cohomologyMap f I n)) :
    Function.Bijective (homologyMap f n) := by
  constructor
  · intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    intro e
    apply (same x y).mpr
    apply detect hi
    intro g hg
    let p : Cocycle C I n := ⟨⟨g,map_add g⟩, fun t => hg _ ⟨t,rfl⟩⟩
    obtain ⟨u,hu⟩ := h.2 (Quot.mk _ p)
    induction u using Quot.ind with | _ q =>
    have ex : evalH q (homologyMap f n (cls x)) = g x.val := congrArg (pair x) hu
    have ey : evalH q (homologyMap f n (cls y)) = g y.val := congrArg (pair y) hu
    rw [map_sub, ← ex, ← ey, sub_eq_zero]
    exact congrArg (evalH q) e
  · intro a
    induction a using Quot.ind with | _ y =>
    let S := (lin (D.d n)).range
    let T := (cycles C n).map (lin (f.f n))
    have m : y.val ∈ S ⊔ T := by
      apply detect hi
      intro g hg
      let p : Cocycle D I n := ⟨⟨g,map_add g⟩, fun t =>
        hg _ ((show S ≤ S ⊔ T from le_sup_left) (show lin (D.d n) t ∈ S from ⟨t,rfl⟩))⟩
      let r : Cocycle C I n := ⟨abComp (f.f n) p.val, fun t => by
        change p.val.toFun ((f.f n).toFun ((C.d n).toFun t)) = _
        rw [← f.comm]
        exact p.property _⟩
      have hr := vanish hi r (fun x => hg _ ((show T ≤ S ⊔ T from le_sup_right)
        (show lin (f.f n) x.val ∈ T from ⟨x.val,(memZ _).mpr x.property,rfl⟩)))
      have eq : Quot.mk (Cohomologous D I n) p = Quot.mk _ (nilCo D I n) := h.1 hr
      exact congrArg (pair y) eq
    obtain ⟨b,hb,_,⟨x,hx,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp m
    let z : Cycle C n := ⟨x,(memZ _).mp hx⟩
    refine ⟨cls z, Eq.symm ((same y (send f z)).mpr ?_)⟩
    change y.val - lin (f.f n) x ∈ S
    rwa [← he,add_sub_cancel_right]

lemma liftBound (f : ChainMap C D) (h : HasRelativeCompression f)
    (x : (C.obj n).Carrier) (b : (D.obj (n+1)).Carrier)
    (e : lin (f.f n) x = lin (D.d n) b) : x ∈ (lin (C.d n)).range := by
  obtain ⟨a,c,hc⟩ := h.2 (n+1) b ⟨x,e⟩
  refine ⟨a,h.1 n _ _ ?_⟩
  change b - lin (f.f (n+1)) a = lin (D.d (n+1)) c at hc
  have t := congrArg (lin (D.d n)) hc
  rw [map_sub, show lin (D.d n) (lin (D.d (n+1)) c) = 0 from D.d_sq n c,
    sub_eq_zero, ← e] at t
  exact (f.comm n a).symm.trans t.symm

lemma compress (f : ChainMap C D) (h : HasRelativeCompression f) (k : ℕ) :
    Function.Bijective (homologyMap f k) := by
  constructor
  · intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    intro e
    obtain ⟨t,ht⟩ := (same (send f x) (send f y)).mp e
    apply (same x y).mpr
    apply liftBound f h _ t
    rw [map_sub]
    exact ht.symm
  · intro a
    induction a using Quot.ind with | _ y =>
    obtain ⟨x,c,hc⟩ := h.2 k y.val (by
      cases k with
      | zero => trivial
      | succ j => exact ⟨0,(map_zero (lin (f.f j))).trans (Eq.symm y.property)⟩)
    have hx : IsCycle C k x := by
      cases k with
      | zero => trivial
      | succ j =>
        change y.val - lin (f.f (j+1)) x = lin (D.d (j+1)) c at hc
        have t := congrArg (lin (D.d j)) hc
        rw [map_sub, show lin (D.d j) (lin (D.d (j+1)) c) = 0 from D.d_sq j c,
          sub_eq_zero, show lin (D.d j) y.val = 0 from y.property] at t
        apply h.1 j
        exact (f.comm j x).symm.trans (t.symm.trans (map_zero (lin (f.f j))).symm)
    exact ⟨cls ⟨x,hx⟩, Eq.symm ((same y (send f ⟨x,hx⟩)).mpr ⟨c,hc.symm⟩)⟩

lemma az (G : AbGroup) (x : G.Carrier) : G.add x G.zero = x := add_zero x
lemma ca (G : AbGroup) (x y : G.Carrier) : G.add (G.neg x) (G.add x y) = y := neg_add_cancel_left x y
lemma mz (g : AbHom A B) : g.toFun A.zero = B.zero := map_zero (lin g)
lemma cancel (G : AbGroup) (x y : G.Carrier) : G.add (G.add x y) (G.neg y) = x :=
  add_neg_cancel_right x y

lemma leftC (f : ChainMap C D) : chainComp (cylInC f) (cylProjD f) = f := by
  apply cext
  intro k x
  cases k <;> exact az _ _

lemma leftD (f : ChainMap C D) : chainComp (cylInD f) (cylProjD f) = chainId D := by
  apply cext
  intro k x
  cases k <;> simp only [chainComp, abComp, cylInD, cylProjD, chainId, abId, mz, AbGroup.zero_add]

def shift (f : ChainMap C D) : ∀ k, AbHom ((mapCyl f).obj k) ((mapCyl f).obj (k+1))
  | 0 => ⟨fun p => ((C.obj 1).zero,p.1,(D.obj 1).zero), fun _ _ => Prod.ext (zero_add _).symm
      (Prod.ext rfl (zero_add _).symm)⟩
  | k+1 => ⟨fun p => ((C.obj (k+2)).zero,p.1,(D.obj (k+2)).zero), fun _ _ => Prod.ext (zero_add _).symm
      (Prod.ext rfl (zero_add _).symm)⟩

lemma deform (f : ChainMap C D) :
    ChainHtpyRel (chainComp (cylProjD f) (cylInD f)) (chainId (mapCyl f)) := by
  refine ⟨⟨shift f, ?_, ?_⟩⟩
  · intro x
    simp only [shift, mapCyl, mapCylObj, mapCylDiff, chainComp, cylProjD, cylInD,
      abComp, chainId, abId, abProd, mz, AbGroup.zero_add, cancel]
  · intro k x
    cases k <;> simp only [shift, mapCyl, mapCylObj, mapCylDiff, chainComp, cylProjD, cylInD,
      abComp, chainId, abId, abProd, mz, AbGroup.zero_add, az, ca, cancel]

lemma fixed {g : ChainMap C C} (h : ChainHtpyRel g (chainId C)) (x : Homology C n) :
    homologyMap g n x = x := by
  obtain ⟨s⟩ := h
  induction x using Quot.ind with | _ z =>
  apply Quot.sound
  refine ⟨(s.s n).toFun z.val, ?_⟩
  cases n with
  | zero => exact s.htpy_zero _
  | succ k =>
    have e := s.htpy_succ k z.val
    rw [show (C.d k).toFun z.val = (C.obj k).zero from z.property, mz, az] at e
    exact e

lemma cylBij (f : ChainMap C D) (k : ℕ) :
    Function.Bijective (homologyMap (cylProjD f) k) := by
  have l : Function.LeftInverse (homologyMap (cylInD f) k) (homologyMap (cylProjD f) k) := by
    intro x
    induction x using Quot.ind with | _ z =>
    exact fixed (deform f) (cls z)
  refine ⟨l.injective, fun y => ⟨homologyMap (cylInD f) k y, ?_⟩⟩
  induction y using Quot.ind with | _ z =>
  change homologyMap (chainComp (cylInD f) (cylProjD f)) k (cls z) = cls z
  rw [leftD]
  rfl

lemma distinct : ∃ u v : Homology (emComplex z2AbGroup 1) 1, u ≠ v := by
  let x : Cycle (emComplex z2AbGroup 1) 1 := ⟨fun _ => false,rfl⟩
  let y : Cycle (emComplex z2AbGroup 1) 1 := ⟨fun _ => true,rfl⟩
  refine ⟨cls x,cls y,fun h => ?_⟩
  obtain ⟨b,hb⟩ := (same x y).mp h
  have e : false = true := congrFun hb rfl
  contradiction

end OMA.Aux_mo_362489

open OMA.S_mo_362489 OMA.Aux_mo_362489

theorem OMA.solution : type_of% @OMA.S_mo_362489.main := by
  refine ⟨?_, ?_, ?_, ?_, distinct⟩
  · intro C D f A n
    exact ⟨writeQ,readQ,writeQ,readQ,invL,invR,invL,invR,natural f⟩
  · intro I hi C D f h n
    apply reflectH hi f
    constructor
    · intro x y he
      have e := (h n).1 (writeQ x) (writeQ y) (by rw [← natural, ← natural, he])
      exact (invL x).symm.trans ((congrArg readQ e).trans (invL y))
    · intro y
      obtain ⟨x,hx⟩ := (h n).2 (writeQ y)
      refine ⟨readQ x, ?_⟩
      rw [← invL (cohomologyMap f I n (readQ x)), natural, invR, hx, invL]
  · intro C D f
    refine ⟨leftC f,leftD f,deform f,fun n => ?_⟩
    exact ⟨fun _ _ e => (cylBij f n).1 e,(cylBij f n).2⟩
  · intro C D f h n
    exact ⟨fun _ _ e => (compress f h n).1 e,(compress f h n).2⟩
