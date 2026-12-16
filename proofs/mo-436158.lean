import OMAStatements.S_mo_436158
import Mathlib

-- Problem: mo-436158
-- Upstream: https://mathoverflow.net/questions/436158
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_436158
open OMA.S_mo_436158

instance (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.add_left_neg
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)

variable {A G : AbGrp}

lemma submap (f : AbHom A G) (x y : A.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  change f.toFun (A.add x (A.neg y)) = G.add _ (G.neg _)
  rw [f.map_add, f.map_neg]

lemma zmap (f : AbHom A G) : f.toFun 0 = 0 := f.map_zero

lemma eqRel {T : Type} (v : T → G.carrier) (d : AbHom A G)
    (x y : T) :
    Quot.mk (fun a b => ∃ t, v a - v b = d.toFun t) x =
      Quot.mk _ y ↔ ∃ t, v x - v y = d.toFun t := by
  let s : Setoid T := {
    r := fun a b => ∃ t, v a - v b = d.toFun t
    iseqv := {
      refl := fun a => ⟨0, by rw [sub_self, zmap]⟩
      symm := by
        rintro a b ⟨t, h⟩
        refine ⟨-t, ?_⟩
        rw [← neg_sub, h]
        exact (d.map_neg t).symm
      trans := by
        rintro a b c ⟨t,h⟩ ⟨u,k⟩
        refine ⟨t + u, ?_⟩
        rw [← sub_add_sub_cancel (v a) (v b) (v c), h, k]
        exact (d.map_add t u).symm } }
  exact ⟨fun h => @Quotient.exact _ s x y h, fun h => Quot.sound h⟩

variable {M N : MixedComplex} {n : ℕ}

def C (x : HCCycle M n) : HC M n := Quot.mk _ x
def H (x : HHCycle M n) : HH M n := Quot.mk _ x

lemma ce (x y : HCCycle M n) :
    C x = C y ↔ ∃ t, hcVal x - hcVal y = (ccDHom M n).toFun t :=
  eqRel hcVal (ccDHom M n) x y

lemma he (x y : HHCycle M n) :
    H x = H y ↔ ∃ t, hhVal x - hhVal y = (M.d n).toFun t :=
  eqRel hhVal (M.d n) x y

lemma cz (x : HCCycle M n) :
    C x = hcZero M n ↔ ∃ t, hcVal x = (ccDHom M n).toFun t := by
  have h : hcVal (hcZeroCycle M n) = 0 := by cases n <;> rfl
  change C x = C (hcZeroCycle M n) ↔ _
  rw [ce, h, sub_zero]

lemma hz (x : HHCycle M n) :
    H x = hhZero M n ↔ ∃ t, hhVal x = (M.d n).toFun t := by
  have h : hhVal (hhZeroCycle M n) = 0 := by cases n <;> rfl
  change H x = H (hhZeroCycle M n) ↔ _
  rw [he, h, sub_zero]

def delta : {k : ℕ} → HCCycle M k → HCCycle M k → HCCycle M k
  | 0, x, y => (hcVal x - hcVal y : (ccGrp M 0).carrier)
  | k+1, x, y => ⟨hcVal x - hcVal y, by
      rw [submap]
      change (ccDHom M k).toFun x.val - (ccDHom M k).toFun y.val = 0
      rw [x.property, y.property, sub_self]⟩

lemma vd (x y : HCCycle M n) : hcVal (delta x y) = hcVal x - hcVal y := by
  cases n <;> rfl

def diff : HC M n → HC M n → HC M n :=
  Quot.lift₂ (r := HCRel M n) (s := HCRel M n) (fun x y => C (delta x y))
    (by
      rintro x y z ⟨t,h⟩
      change hcVal y - hcVal z = _ at h
      apply (ce _ _).mpr
      refine ⟨-t, ?_⟩
      rw [vd, vd, sub_sub_sub_cancel_left, ← neg_sub, h]
      exact ((ccDHom M n).map_neg _).symm)
    (by
      rintro x y z ⟨t,h⟩
      apply (ce _ _).mpr
      exact ⟨t, by rw [vd, vd, sub_sub_sub_cancel_right]; exact h⟩)

lemma dz (x y : HC M n) : diff x y = hcZero M n ↔ x = y := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      change C (delta x y) = _ ↔ C x = C y
      rw [cz, ce, vd]

lemma dd (x y : HC M n) : diff x (diff x y) = y := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      apply (ce (delta x (delta x y)) y).mpr
      exact ⟨0, by rw [vd, vd, sub_sub_cancel, sub_self, zmap]⟩

lemma extC {x y : HCCycle M n} (h : hcVal x = hcVal y) : x = y := by
  cases n
  · exact h
  · exact Subtype.ext h

lemma sv (x : HCCycle M (n+2)) :
    hcVal (mapSCycle M n x) = x.val.2 := by cases n <;> rfl

lemma mv (φ : MixedMor M N) (x : HCCycle M n) :
    hcVal (mapHCCycle φ n x) = (mapCCHom φ n).toFun (hcVal x) := by
  cases n <;> rfl

lemma sd (x y : HC M (n+2)) :
    mapS M n (diff x y) = diff (mapS M n x) (mapS M n y) := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      change C (mapSCycle M n (delta x y)) = C (delta (mapSCycle M n x) (mapSCycle M n y))
      apply congrArg C
      apply extC
      rw [sv, vd, sv, sv]
      rfl

lemma md (φ : MixedMor M N) (x y : HC M n) :
    mapHC φ n (diff x y) = diff (mapHC φ n x) (mapHC φ n y) := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      change C (mapHCCycle φ n (delta x y)) = C (delta (mapHCCycle φ n x) (mapHCCycle φ n y))
      apply congrArg C
      apply extC
      rw [mv, vd, vd, mv, mv, submap]

def b (M : MixedComplex) (n : ℕ) := compAbHom (M.B n) (ccHeadHom M n)

lemma bv (x : HCCycle M n) :
    hhVal (mapBCycle M n x) = (b M n).toFun (hcVal x) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

lemma mi (φ : MixedMor M N) (x : HH M n) :
    mapHC φ n (mapI M n x) = mapI N n (mapHH φ n x) := by
  induction x using Quot.inductionOn with
  | _ x =>
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        apply congrArg (C (M := N) (n := k+2))
        apply extC
        exact Prod.ext rfl (mapCCHom φ k).map_zero

lemma ms (φ : MixedMor M N) (x : HC M (n+2)) :
    mapS N n (mapHC φ _ x) = mapHC φ n (mapS M n x) := by
  induction x using Quot.inductionOn with
  | _ x => cases n <;> rfl

lemma mb (φ : MixedMor M N) (x : HC M n) :
    mapHH φ _ (mapB M n x) = mapB N n (mapHC φ n x) := by
  induction x using Quot.inductionOn with
  | _ x =>
    change H (mapHHCycle φ _ (mapBCycle M n x)) = H (mapBCycle N n (mapHCCycle φ n x))
    apply congrArg H
    apply Subtype.ext
    change (φ.f (n+1)).toFun (hhVal (mapBCycle M n x)) = hhVal _
    rw [bv, bv, mv]
    change (φ.f (n+1)).toFun ((M.B n).toFun _) = _
    rw [φ.comm_B]
    cases n with
    | zero => rfl
    | succ k => cases k <;> rfl

lemma iKernel (x : HHCycle M (n+1)) :
    mapI M _ (H x) = hcZero M _ ↔
      ∃ (t : (M.obj (n+2)).carrier) (z : HCCycle M n),
        hhVal x = (M.d (n+1)).toFun t + (b M n).toFun (hcVal z) := by
  rw [show mapI M _ (H x) = C (mapICycle M _ x) from rfl, cz]
  cases n with
  | zero =>
    constructor
    · rintro ⟨⟨t,z⟩,h⟩
      exact ⟨t,z,h⟩
    · rintro ⟨t,z,h⟩
      exact ⟨(t,z),h⟩
  | succ k =>
    constructor
    · rintro ⟨⟨t,z⟩,h⟩
      exact ⟨t,⟨z,(congrArg Prod.snd h).symm⟩,congrArg Prod.fst h⟩
    · rintro ⟨t,z,h⟩
      exact ⟨(t,z.val),Prod.ext h z.property.symm⟩

lemma bi (x : HH M (n+1)) :
    mapI M _ x = hcZero M _ ↔ ∃ z, mapB M n z = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    change mapI M _ (H x) = _ ↔ ∃ z, mapB M n z = H x
    rw [iKernel]
    constructor
    · rintro ⟨t,z,h⟩
      refine ⟨C z, Eq.symm ((he x (mapBCycle M n z)).mpr ⟨t, ?_⟩)⟩
      rw [bv, h, add_sub_cancel_right]
    · rintro ⟨z,h⟩
      induction z using Quot.inductionOn with
      | _ z =>
        obtain ⟨t,ht⟩ := (he x (mapBCycle M n z)).mp h.symm
        rw [bv] at ht
        exact ⟨t,z,sub_eq_iff_eq_add.mp ht⟩

lemma cycleHead (x : HCCycle M (n+2)) :
    (M.d (n+1)).toFun x.val.1 + (b M n).toFun x.val.2 = 0 := by
  cases n with
  | zero => exact x.property
  | succ k => exact congrArg Prod.fst x.property

def joinCycle (z : HCCycle M n) (t : (M.obj (n+2)).carrier)
    (h : (M.d (n+1)).toFun t + (b M n).toFun (hcVal z) = 0) :
    HCCycle M (n+2) :=
  ⟨(t,hcVal z),by
    cases n with
    | zero => exact h
    | succ k => exact Prod.ext h z.property⟩

lemma bs (y : HC M (n+2)) : mapB M n (mapS M n y) = hhZero M _ := by
  induction y using Quot.inductionOn with
  | _ y =>
    apply (hz (mapBCycle M n (mapSCycle M n y))).mpr
    refine ⟨-y.val.1, ?_⟩
    rw [bv, sv]
    exact (eq_neg_of_add_eq_zero_right (cycleHead y)).trans ((M.d _).map_neg _).symm

lemma sb (z : HC M n) :
    mapB M n z = hhZero M _ ↔ ∃ y, mapS M n y = z := by
  constructor
  · induction z using Quot.inductionOn with
    | _ z =>
      intro h
      obtain ⟨t,ht⟩ := (hz (mapBCycle M n z)).mp h
      rw [bv] at ht
      have hh : (M.d (n+1)).toFun (-t) + (b M n).toFun (hcVal z) = 0 := by
        rw [ht, show (M.d (n+1)).toFun (-t) = - (M.d (n+1)).toFun t from
          (M.d _).map_neg _, neg_add_cancel]
      let y := joinCycle z (-t) hh
      refine ⟨C y, congrArg C (extC (x := mapSCycle M n y) (y := z) ?_)⟩
      rw [sv]
      rfl
  · rintro ⟨y,rfl⟩
    exact bs y

lemma anti (t : (ccGrp M (n+1)).carrier) :
    (M.d (n+1)).toFun ((b M (n+1)).toFun t) +
    (b M n).toFun ((ccDHom M n).toFun t) = 0 := by
  cases n with
  | zero => exact M.dB_Bd 0 t
  | succ k =>
    have h : (ccHeadHom M (k+1)).toFun ((ccDHom M (k+1)).toFun t) =
        (M.obj (k+1)).add ((M.d (k+1)).toFun t.1) ((b M k).toFun t.2) := by
      cases k <;> rfl
    change (M.obj (k+2)).add ((M.d (k+2)).toFun ((M.B (k+2)).toFun t.1))
      ((M.B (k+1)).toFun ((ccHeadHom M (k+1)).toFun ((ccDHom M (k+1)).toFun t))) = _
    rw [h, (M.B _).map_add]
    have hz' : (M.B (k+1)).toFun ((b M k).toFun t.2) = (M.obj (k+2)).zero :=
      M.B_sq k _
    rw [hz', (M.obj _).add_zero]
    exact M.dB_Bd _ _

lemma isExact (y : HC M (n+2)) :
    mapS M n y = hcZero M n ↔ ∃ x, mapI M (n+2) x = y := by
  constructor
  · induction y using Quot.inductionOn with
    | _ y =>
      intro h
      obtain ⟨t,ht⟩ := (cz (mapSCycle M n y)).mp h
      rw [sv] at ht
      have hy := cycleHead y
      rw [ht] at hy
      have hx : (M.d (n+1)).toFun (y.val.1 - (b M (n+1)).toFun t) = 0 := by
        rw [submap, sub_eq_zero]
        exact add_right_cancel (hy.trans (anti t).symm)
      let x : HHCycle M (n+2) := ⟨_,hx⟩
      refine ⟨H x, Eq.symm ((ce y (mapICycle M _ x)).mpr ?_)⟩
      refine ⟨((M.obj (n+3)).zero,t), Prod.ext ?_ ?_⟩
      · change y.val.1 - (y.val.1 - (b M (n+1)).toFun t) =
          (M.d (n+2)).toFun 0 + (b M (n+1)).toFun t
        rw [sub_sub_cancel, zmap, zero_add]
      · change y.val.2 - (0 : (ccGrp M n).carrier) = _
        rw [sub_zero]
        exact ht
  · rintro ⟨x,rfl⟩
    induction x using Quot.inductionOn with
    | _ x =>
      change C (mapSCycle M n (mapICycle M _ x)) = C (hcZeroCycle M n)
      apply congrArg C
      apply extC
      rw [sv]
      cases n <;> rfl

lemma iOne (y : HC M 1) : ∃ x, mapI M 1 x = y := by
  induction y using Quot.inductionOn with
  | _ y => exact ⟨H (M := M) (n := 1) y,rfl⟩

lemma iZero (M : MixedComplex) : IsBijective (mapI M 0) := by
  constructor
  · intro x y
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y => exact fun h => h
  · intro y
    induction y using Quot.inductionOn with
    | _ y => exact ⟨H (M := M) (n := 0) y,rfl⟩

lemma mz (φ : MixedMor M N) (k : ℕ) :
    mapHH φ k (hhZero M k) = hhZero N k := by
  cases k with
  | zero => exact congrArg (H (M := N) (n := 0)) (φ.f 0).map_zero
  | succ k =>
    exact congrArg (H (M := N) (n := k+1)) (Subtype.ext (φ.f (k+1)).map_zero)

lemma reflectI (φ : MixedMor M N) (h : IsQuasiIso φ)
    (ih : IsBijective (mapHC φ n)) (x : HH M (n+1))
    (hx : mapHC φ _ (mapI M _ x) = hcZero N _) :
    mapI M _ x = hcZero M _ := by
  rw [mi, bi] at hx
  obtain ⟨z,hz'⟩ := hx
  obtain ⟨w,rfl⟩ := ih.2 z
  exact (bi x).mpr ⟨w,(h _).1 _ _ ((mb φ w).trans hz')⟩

lemma quasi (φ : MixedMor M N) (h : IsQuasiIso φ) (k : ℕ) :
    IsBijective (mapHC φ k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      constructor
      · intro x y heq
        obtain ⟨a,rfl⟩ := (iZero M).2 x
        obtain ⟨b',rfl⟩ := (iZero M).2 y
        rw [mi,mi] at heq
        exact congrArg _ ((h 0).1 _ _ ((iZero N).1 _ _ heq))
      · intro y
        obtain ⟨a,rfl⟩ := (iZero N).2 y
        obtain ⟨x,rfl⟩ := (h 0).2 a
        exact ⟨_,mi φ x⟩
    | succ k =>
      constructor
      · intro x y e
        have hd : mapHC φ _ (diff x y) = hcZero N _ := by
          rw [md,dz]
          exact e
        have hi : ∃ a, mapI M (k+1) a = diff x y := by
          cases k with
          | zero => exact iOne _
          | succ j =>
            rw [← isExact, sd, dz]
            apply (ih j (by omega)).1
            rw [← ms, ← ms, e]
        obtain ⟨a,ha⟩ := hi
        rw [← ha] at hd
        rw [← dz, ← ha]
        exact reflectI φ h (ih k (by omega)) a hd
      · intro y
        cases k with
        | zero =>
          obtain ⟨a,rfl⟩ := iOne y
          obtain ⟨x,rfl⟩ := (h 1).2 a
          exact ⟨_,mi φ x⟩
        | succ j =>
          obtain ⟨z,hz'⟩ := (ih j (by omega)).2 (mapS N j y)
          have hb : mapB M j z = hhZero M _ := by
            apply (h _).1
            rw [mb, hz', bs, mz]
          obtain ⟨w,hw⟩ := (sb z).mp hb
          have hd : mapS N j (diff (mapHC φ _ w) y) = hcZero N j := by
            rw [sd, dz, ms, hw, hz']
          obtain ⟨a,ha⟩ := (isExact _).mp hd
          obtain ⟨x,rfl⟩ := (h _).2 a
          exact ⟨diff w (mapI M _ x), by rw [md, mi, ha, dd]⟩

lemma trivialHH (R : AbGrp) (k : ℕ) (x : HH (trivialMixed R) (k+1)) :
    x = hhZero _ _ := by
  induction x using Quot.inductionOn with
  | _ x => exact (hz x).mpr ⟨(),rfl⟩

lemma periodic (R : AbGrp) (k : ℕ) : IsBijective (mapS (trivialMixed R) k) := by
  constructor
  · intro x y heq
    have hs : mapS (trivialMixed R) k (diff x y) = hcZero _ _ := by
      rw [sd, dz]
      exact heq
    obtain ⟨a,ha⟩ := (isExact _).mp hs
    rw [← dz, ← ha, bi]
    exact ⟨hcZero _ _, (trivialHH R _ _).trans (trivialHH R _ a).symm⟩
  · intro z
    exact (sb z).mp (trivialHH R _ _)

lemma evenHC (R : AbGrp) (k : ℕ) :
    ∃ e : HC (trivialMixed R) (2*k) → R.carrier, IsBijective e := by
  induction k with
  | zero =>
    let f : R.carrier → HC (trivialMixed R) 0 :=
      fun x => C (M := trivialMixed R) (n := 0) x
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        obtain ⟨t,ht⟩ := (ce (M := trivialMixed R) (n := 0) x y).mp h
        exact sub_eq_zero.mp (show x - y = 0 from ht)
      · intro y
        induction y using Quot.inductionOn with
        | _ y => exact ⟨y,rfl⟩
    let e := (Equiv.ofBijective f hf).symm
    exact ⟨e,fun _ _ h => e.injective h,e.surjective⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    obtain ⟨e,hi,hs⟩ := ih
    have hp := periodic R (2*k)
    refine ⟨fun x => e (mapS _ _ x),fun _ _ h => hp.1 _ _ (hi _ _ h),?_⟩
    intro y
    obtain ⟨z,rfl⟩ := hs y
    obtain ⟨x,rfl⟩ := hp.2 z
    exact ⟨x,rfl⟩

def zeroMor (M : MixedComplex) : MixedMor M M where
  f _ := zeroAbHom _ _
  comm_d n _ := (M.d n).map_zero.symm
  comm_B n _ := (M.B n).map_zero.symm

lemma zeroChain (M : MixedComplex) (k : ℕ) (x : (ccGrp M k).carrier) :
    (mapCCHom (zeroMor M) k).toFun x = (ccGrp M k).zero := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => exact Prod.ext rfl (ih k (by omega) x.2)

lemma zeroHC (M : MixedComplex) (k : ℕ) (x : HC M k) :
    mapHC (zeroMor M) k x = hcZero M k := by
  induction x using Quot.inductionOn with
  | _ x =>
    change C (mapHCCycle _ _ x) = C (hcZeroCycle M k)
    apply congrArg C
    apply extC
    rw [mv, zeroChain]
    cases k <;> rfl

def pt (M : MixedComplex) (k : ℕ) : AlgTC M (zeroMor M) k :=
  ⟨hcZero M k, zeroHC M k _⟩

lemma uniqueTC (x : AlgTC M (zeroMor M) n) : x = pt M n :=
  Subtype.ext (x.property.symm.trans (zeroHC M n x.val))

def two : AbGrp where
  carrier := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  add_comm := by decide

def exampleM : MixedComplex where
  obj _ := two
  d _ := zeroAbHom _ _
  B _ := zeroAbHom _ _
  d_sq _ _ := rfl
  B_sq _ _ := rfl
  dB_Bd _ _ := rfl
  dB_zero _ := rfl

lemma distinct : ∃ x y : HC exampleM 1, x ≠ y := by
  let a : HCCycle exampleM 1 := ⟨true,rfl⟩
  refine ⟨C a,hcZero _ _,?_⟩
  intro h
  obtain ⟨t,ht⟩ := (cz a).mp h
  exact Bool.noConfusion (show true = false from ht)

lemma singleton (x y : HC (trivialMixed unitAbGrp) 1) : x = y := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y => exact (ce x y).mpr ⟨((),()),rfl⟩

end OMA.Aux_mo_436158

open OMA.S_mo_436158 OMA.Aux_mo_436158

theorem OMA.solution : type_of% @OMA.S_mo_436158.main := by
  refine ⟨fun M => ⟨iZero M,iOne,bi,fun _ => ⟨isExact,sb,bi⟩⟩,
    fun _ _ φ h => quasi φ h, ?_, ?_⟩
  · intro R k
    refine ⟨evenHC R k,?_⟩
    rw [Nat.mul_succ]
    exact trivialHH R _
  · let U := trivialMixed unitAbGrp
    refine ⟨U,exampleM,zeroMor U,zeroMor exampleM,?_,singleton,distinct⟩
    intro n
    exact ⟨fun _ => pt exampleM n,fun x y _ => (uniqueTC x).trans (uniqueTC y).symm,
      fun y => ⟨pt U n,(uniqueTC y).symm⟩⟩
