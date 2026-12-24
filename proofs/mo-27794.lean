import OMAStatements.S_mo_27794
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_27794

namespace X252W1B

abbrev rZ {R : CRing} (M : RMod R) : Zero M.Carrier := ⟨M.zero⟩
abbrev rA {R : CRing} (M : RMod R) : Add M.Carrier := ⟨M.add⟩
abbrev rN {R : CRing} (M : RMod R) : Neg M.Carrier := ⟨M.neg⟩

instance racg {R : CRing} (M : RMod R) : AddCommGroup M.Carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero a := by
    change M.add a M.zero = a
    rw [M.add_comm]; exact M.zero_add a
  neg_add_cancel a := by
    change M.add (M.neg a) a = M.zero
    rw [M.add_comm]; exact M.add_neg a
  add_comm := M.add_comm
  nsmul := @nsmulRec _ (rZ M) (rA M)
  zsmul := @zsmulRec _ (rZ M) (rA M) (rN M) (@nsmulRec _ (rZ M) (rA M))
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem ma {R : CRing} (M : RMod R) (x y : M.Carrier) : M.add x y = x + y := rfl
theorem mz {R : CRing} (M : RMod R) : M.zero = (0 : M.Carrier) := rfl
theorem mn {R : CRing} (M : RMod R) (x : M.Carrier) : M.neg x = -x := rfl

def smulH {R : CRing} (M : RMod R) (r : R.Carrier) : M.Carrier →+ M.Carrier :=
  AddMonoidHom.mk' (M.smul r) (M.smul_add r)

theorem smulH_apply {R : CRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    smulH M r x = M.smul r x := rfl

def mh {R : CRing} {M N : RMod R} (f : ModHom M N) : M.Carrier →+ N.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem mh_apply {R : CRing} {M N : RMod R} (f : ModHom M N) (x : M.Carrier) :
    mh f x = f.toFun x := rfl

theorem smul_zero' {R : CRing} (M : RMod R) (r : R.Carrier) : M.smul r 0 = 0 :=
  map_zero (smulH M r)

theorem smul_neg' {R : CRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (-x) = -M.smul r x := map_neg (smulH M r) x

theorem smul_sub' {R : CRing} (M : RMod R) (r : R.Carrier) (x y : M.Carrier) :
    M.smul r (x - y) = M.smul r x - M.smul r y := map_sub (smulH M r) x y

theorem f_zero {R : CRing} {M N : RMod R} (f : ModHom M N) : f.toFun 0 = 0 := map_zero (mh f)

theorem f_add {R : CRing} {M N : RMod R} (f : ModHom M N) (x y : M.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := map_add (mh f) x y

theorem f_neg {R : CRing} {M N : RMod R} (f : ModHom M N) (x : M.Carrier) :
    f.toFun (-x) = -f.toFun x := map_neg (mh f) x

theorem f_sub {R : CRing} {M N : RMod R} (f : ModHom M N) (x y : M.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := map_sub (mh f) x y

/-! Casts along index equalities -/

section Casts
variable {R : CRing} (F : Int → RMod R)

theorem castC_zero {a b : Int} (h : a = b) :
    cast (congrArg (fun i => (F i).Carrier) h) (0 : (F a).Carrier) = 0 := by
  subst h; rfl

theorem castC_add {a b : Int} (h : a = b) (x y : (F a).Carrier) :
    cast (congrArg (fun i => (F i).Carrier) h) (x + y) =
      cast (congrArg (fun i => (F i).Carrier) h) x + cast (congrArg (fun i => (F i).Carrier) h) y := by
  subst h; rfl

theorem castC_neg {a b : Int} (h : a = b) (x : (F a).Carrier) :
    cast (congrArg (fun i => (F i).Carrier) h) (-x) = -cast (congrArg (fun i => (F i).Carrier) h) x := by
  subst h; rfl

theorem castC_smul {a b : Int} (h : a = b) (r : R.Carrier) (x : (F a).Carrier) :
    cast (congrArg (fun i => (F i).Carrier) h) ((F a).smul r x) =
      (F b).smul r (cast (congrArg (fun i => (F i).Carrier) h) x) := by
  subst h; rfl

end Casts

/-! Coboundaries -/

def IsCob {R : CRing} (K : CoComplex R) (k : Int) (v : (K.obj k).Carrier) : Prop :=
  ∃ b : (K.obj (k - 1)).Carrier,
    v = cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1)) ((K.d (k - 1)).toFun b)

theorem isCob_gen {R : CRing} (K : CoComplex R) (k : Int) (v : (K.obj k).Carrier) (j : Int)
    (hj : j + 1 = k) : IsCob K k v ↔ ∃ b : (K.obj j).Carrier,
      v = cast (congrArg (fun i => (K.obj i).Carrier) hj) ((K.d j).toFun b) := by
  have : j = k - 1 := by omega
  subst this; rfl

theorem isCob_succ {R : CRing} (K : CoComplex R) (k : Int) (v : (K.obj (k + 1)).Carrier) :
    IsCob K (k + 1) v ↔ ∃ b : (K.obj k).Carrier, v = (K.d k).toFun b :=
  isCob_gen K (k + 1) v k rfl

theorem isCob_zero {R : CRing} (K : CoComplex R) (k : Int) : IsCob K k 0 :=
  ⟨0, by rw [f_zero, castC_zero K.obj (Int.sub_add_cancel k 1)]⟩

theorem isCob_add {R : CRing} (K : CoComplex R) (k : Int) (v w : (K.obj k).Carrier)
    (hv : IsCob K k v) (hw : IsCob K k w) : IsCob K k (v + w) := by
  obtain ⟨b1, h1⟩ := hv; obtain ⟨b2, h2⟩ := hw
  exact ⟨b1 + b2, by rw [f_add, castC_add K.obj (Int.sub_add_cancel k 1), h1, h2]⟩

theorem isCob_neg {R : CRing} (K : CoComplex R) (k : Int) (v : (K.obj k).Carrier)
    (hv : IsCob K k v) : IsCob K k (-v) := by
  obtain ⟨b1, h1⟩ := hv
  exact ⟨-b1, by rw [f_neg, castC_neg K.obj (Int.sub_add_cancel k 1), h1]⟩

theorem isCob_of_zeroMod {R : CRing} (K : CoComplex R) (k : Int) (hz : IsZeroMod (K.obj (k - 1)))
    (v : (K.obj k).Carrier) : IsCob K k v ↔ v = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    rw [hb, hz b]
    exact (congrArg _ (f_zero (K.d (k - 1)))).trans (castC_zero K.obj (Int.sub_add_cancel k 1))
  · rintro rfl; exact isCob_zero K k

theorem isCob_of_dzero {R : CRing} (K : CoComplex R) (k : Int)
    (hd : ∀ b, (K.d (k - 1)).toFun b = 0) (v : (K.obj k).Carrier) : IsCob K k v ↔ v = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    rw [hb, hd b]
    exact castC_zero K.obj (Int.sub_add_cancel k 1)
  · rintro rfl; exact isCob_zero K k

theorem cohomRel_equiv {R : CRing} (K : CoComplex R) (k : Int) : Equivalence (cohomRel K k) := by
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · have := isCob_zero K k
    change IsCob K k (x.1 + -x.1)
    rw [add_neg_cancel]; exact this
  · have := isCob_neg K k _ (h : IsCob K k (x.1 + -y.1))
    change IsCob K k (y.1 + -x.1)
    rw [show y.1 + -x.1 = -(x.1 + -y.1) by abel]; exact this
  · have := isCob_add K k _ _ (h1 : IsCob K k (x.1 + -y.1)) (h2 : IsCob K k (y.1 + -z.1))
    change IsCob K k (x.1 + -z.1)
    rw [show x.1 + -z.1 = (x.1 + -y.1) + (y.1 + -z.1) by abel]; exact this

theorem cls_eq_iff {R : CRing} (K : CoComplex R) (k : Int) (x y : (K.obj k).Carrier)
    (hx : (K.d k).toFun x = (K.obj (k + 1)).zero) (hy : (K.d k).toFun y = (K.obj (k + 1)).zero) :
    cohomMk K k x hx = cohomMk K k y hy ↔ IsCob K k (x - y) :=
  ⟨fun h => (cohomRel_equiv K k).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-! Quotients by t -/

theorem modTRel_equiv {R : CRing} (M : RMod R) (t : R.Carrier) : Equivalence (modTRel M t) := by
  refine ⟨fun x => ⟨0, ?_⟩, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · change x + -x = M.smul t 0
    rw [smul_zero', add_neg_cancel]
  · obtain ⟨z, hz⟩ := h
    refine ⟨-z, ?_⟩
    change y + -x = M.smul t (-z)
    rw [smul_neg', ← show x + -y = M.smul t z from hz]; abel
  · obtain ⟨z1, hz1⟩ := h1; obtain ⟨z2, hz2⟩ := h2
    refine ⟨z1 + z2, ?_⟩
    change x + -z = M.smul t (z1 + z2)
    rw [show M.smul t (z1 + z2) = M.smul t z1 + M.smul t z2 from M.smul_add t z1 z2,
      ← show x + -y = M.smul t z1 from hz1, ← show y + -z = M.smul t z2 from hz2]; abel

theorem modT_eq_iff {R : CRing} (M : RMod R) (t : R.Carrier) (a b : M.Carrier) :
    modTMk M t a = modTMk M t b ↔ ∃ z, a - b = M.smul t z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (modTRel_equiv M t).eqvGen_iff.1 (Quot.eqvGen_exact h)
    exact ⟨z, by rw [sub_eq_add_neg]; exact hz⟩
  · rintro ⟨z, hz⟩
    exact Quot.sound ⟨z, by rw [← hz, sub_eq_add_neg]; rfl⟩

theorem zeroMod_modT {R : CRing} (M : RMod R) (t : R.Carrier) (hM : IsZeroMod M) :
    IsZeroMod (modTMod M t) := by
  intro ξ
  induction ξ using Quot.ind with | _ x =>
  exact congrArg (modTMk M t) (hM x)

/-! Part 1 -/

section P1
variable {R : CRing} (t : R.Carrier) (K : CoComplex R) (k : Int)
  (htf : ComplexTTorsionFree K t) (hz : IsZeroMod (K.obj (k - 1)))

include hz in
theorem modT_cls_eq (x1 x2 : (K.obj k).Carrier) (h1 h2) :
    cohomMk (complexModT K t) k (modTMk (K.obj k) t x1) h1 =
      cohomMk (complexModT K t) k (modTMk (K.obj k) t x2) h2 ↔
    ∃ z, x1 - x2 = (K.obj k).smul t z := by
  constructor
  · intro h
    have h' := (isCob_of_zeroMod (complexModT K t) k (zeroMod_modT _ t hz) _).1
      ((cls_eq_iff _ _ _ _ h1 h2).1 h)
    have h'' : modTMk (K.obj k) t (x1 - x2) = modTMk (K.obj k) t 0 := h'
    obtain ⟨z, hzz⟩ := (modT_eq_iff _ t _ _).1 h''
    exact ⟨z, by rw [← hzz, sub_zero]⟩
  · rintro ⟨z, hzz⟩
    apply (cls_eq_iff _ _ _ _ h1 h2).2
    apply (isCob_of_zeroMod (complexModT K t) k (zeroMod_modT _ t hz) _).2
    have : modTMk (K.obj k) t (x1 - x2) = modTMk (K.obj k) t 0 :=
      (modT_eq_iff _ t _ _).2 ⟨z, by rw [sub_zero, hzz]⟩
    exact this

include htf hz in
theorem p1a : ∀ u1 u2, (baseChangeAlpha K t k).toFun u1 = (baseChangeAlpha K t k).toFun u2 →
    u1 = u2 := by
  intro u1 u2 h
  induction u1 using Quot.ind with | _ c1 =>
  induction c1 using Quot.ind with | _ x1 =>
  induction u2 using Quot.ind with | _ c2 =>
  induction c2 using Quot.ind with | _ x2 =>
  change cohomMk (complexModT K t) k (modTMk (K.obj k) t x1.1) _ =
    cohomMk (complexModT K t) k (modTMk (K.obj k) t x2.1) _ at h
  obtain ⟨z, hz'⟩ := (modT_cls_eq t K k hz _ _ _ _).1 h
  have hdz : (K.d k).toFun z = (K.obj (k + 1)).zero := by
    apply htf (k + 1)
    rw [← (K.d k).map_smul, ← hz', f_sub, x1.2, x2.2]
    exact sub_self _
  refine Quot.sound ⟨Quot.mk _ ⟨z, hdz⟩, congrArg (Quot.mk _) (Subtype.ext ?_)⟩
  exact hz'

include htf in
theorem delta_exists (x : (K.obj k).Carrier)
    (hx : (modTMap (K.d k) t).toFun (modTMk (K.obj k) t x) = (modTMod (K.obj (k + 1)) t).zero) :
    ∃ (y : (K.obj (k + 1)).Carrier) (hy : (K.d (k + 1)).toFun y = (K.obj (k + 1 + 1)).zero),
      (K.d k).toFun x = (K.obj (k + 1)).smul t y := by
  obtain ⟨y, hy⟩ := (modT_eq_iff _ t _ _).1 hx
  rw [show (K.d k).toFun x - (K.obj (k + 1)).zero = (K.d k).toFun x from sub_zero _] at hy
  refine ⟨y, ?_, hy⟩
  apply htf (k + 1 + 1)
  rw [← (K.d (k + 1)).map_smul, ← hy, K.d_comp_d]

theorem cls_tors (y : (K.obj (k + 1)).Carrier) (hy) (x : (K.obj k).Carrier)
    (hxy : (K.d k).toFun x = (K.obj (k + 1)).smul t y) :
    IsTTorsion (cohomMod K (k + 1)) t (cohomMk K (k + 1) y hy) := by
  apply (cls_eq_iff K (k + 1) _ _ _ (f_zero (K.d (k + 1)))).2
  apply (isCob_succ K k _).2
  exact ⟨x, by rw [← hxy]; exact sub_zero _⟩

include htf hz in
theorem p1b : ∀ c, ∃ w, deltaRel K t k c w ∧ IsTTorsion (cohomMod K (k + 1)) t w ∧
        ∀ w', deltaRel K t k c w' → w' = w := by
  intro c
  induction c using Quot.ind with | _ ξ =>
  obtain ⟨ξ, hξ⟩ := ξ
  revert hξ
  induction ξ using Quot.ind with | _ x =>
  intro hξ
  obtain ⟨y, hy, hxy⟩ := delta_exists t K k htf x hξ
  refine ⟨cohomMk K (k + 1) y hy, ⟨x, y, hξ, hy, hxy, rfl, rfl⟩, cls_tors t K k y hy x hxy, ?_⟩
  rintro w' ⟨x', y', hx', hy', hxy', hc', rfl⟩
  have hc'' : cohomMk (complexModT K t) k (modTMk (K.obj k) t x') hx' =
      cohomMk (complexModT K t) k (modTMk (K.obj k) t x) hξ := hc'
  obtain ⟨z, hz'⟩ := (modT_cls_eq t K k hz _ _ _ _).1 hc''
  apply (cls_eq_iff K (k + 1) _ _ hy' hy).2
  apply (isCob_succ K k _).2
  refine ⟨z, ?_⟩
  have key : (K.obj (k + 1)).smul t (y' - y - (K.d k).toFun z) = 0 := by
    rw [smul_sub', smul_sub', ← hxy, ← hxy', ← (K.d k).map_smul, ← hz', f_sub]
    exact sub_self _
  have := htf (k + 1) _ key
  rw [← sub_eq_zero]; exact this

include htf hz in
theorem p1c : ∀ c, deltaRel K t k c (cohomMod K (k + 1)).zero ↔
        ∃ u, (baseChangeAlpha K t k).toFun u = c := by
  intro c
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl, hw⟩
    obtain ⟨b, hb⟩ := (isCob_succ K k _).1 ((cls_eq_iff K (k + 1) y 0 hy (f_zero (K.d (k + 1)))).1 hw)
    rw [sub_zero] at hb
    have hc : (K.d k).toFun (x - (K.obj k).smul t b) = (K.obj (k + 1)).zero := by
      rw [f_sub, (K.d k).map_smul, ← hb, hxy]; exact sub_self _
    refine ⟨modTMk _ t (cohomMk K k _ hc), ?_⟩
    apply (modT_cls_eq t K k hz _ _ _ _).2
    exact ⟨-b, by rw [smul_neg']; exact sub_sub_cancel_left _ _⟩
  · rintro ⟨u, rfl⟩
    induction u using Quot.ind with | _ c1 =>
    induction c1 using Quot.ind with | _ x1 =>
    refine ⟨x1.1, 0, congrArg (modTMk _ t) x1.2, f_zero (K.d (k + 1)), ?_, rfl, rfl⟩
    rw [x1.2, smul_zero']; rfl

include htf in
theorem p1d : ∀ w, IsTTorsion (cohomMod K (k + 1)) t w → ∃ c, deltaRel K t k c w := by
  intro w hw
  induction w using Quot.ind with | _ y =>
  have hty : (K.d (k + 1)).toFun ((K.obj (k + 1)).smul t y.1) = (K.obj (k + 1 + 1)).zero := by
    rw [(K.d (k + 1)).map_smul, y.2]; exact smul_zero' _ _
  have hw' : cohomMk K (k + 1) ((K.obj (k + 1)).smul t y.1) hty =
      cohomMk K (k + 1) 0 (f_zero (K.d (k + 1))) := hw
  obtain ⟨x, hx⟩ := (isCob_succ K k _).1 ((cls_eq_iff K (k + 1) _ _ _ _).1 hw')
  rw [sub_zero] at hx
  have hxm : (modTMap (K.d k) t).toFun (modTMk (K.obj k) t x) = (modTMod (K.obj (k + 1)) t).zero :=
    (modT_eq_iff _ t _ _).2 ⟨y.1, by rw [← hx]; exact sub_zero _⟩
  exact ⟨_, x, y.1, hxm, y.2, hx.symm, rfl, rfl⟩

include htf hz in
theorem p1e : (∀ c, ∃ u, (baseChangeAlpha K t k).toFun u = c) ↔
        (∀ w, IsTTorsion (cohomMod K (k + 1)) t w → w = (cohomMod K (k + 1)).zero) := by
  constructor
  · intro hs w hw
    obtain ⟨c, hc⟩ := p1d t K k htf w hw
    obtain ⟨w0, _, _, huniq⟩ := p1b t K k htf hz c
    have h0 := (p1c t K k htf hz c).2 (hs c)
    rw [huniq w hc, huniq _ h0]
  · intro h c
    obtain ⟨w0, hd, ht, _⟩ := p1b t K k htf hz c
    rw [h w0 ht] at hd
    exact (p1c t K k htf hz c).1 hd

end P1

theorem part1 : ∀ (R : CRing) (t : R.Carrier) (K : CoComplex R) (k : Int),
      ComplexTTorsionFree K t →
      IsZeroMod (K.obj (k - 1)) →
      (∀ u1 u2, (baseChangeAlpha K t k).toFun u1 = (baseChangeAlpha K t k).toFun u2 → u1 = u2) ∧
      (∀ c, ∃ w, deltaRel K t k c w ∧ IsTTorsion (cohomMod K (k + 1)) t w ∧
        ∀ w', deltaRel K t k c w' → w' = w) ∧
      (∀ c, deltaRel K t k c (cohomMod K (k + 1)).zero ↔
        ∃ u, (baseChangeAlpha K t k).toFun u = c) ∧
      (∀ w, IsTTorsion (cohomMod K (k + 1)) t w → ∃ c, deltaRel K t k c w) ∧
      ((∀ c, ∃ u, (baseChangeAlpha K t k).toFun u = c) ↔
        (∀ w, IsTTorsion (cohomMod K (k + 1)) t w → w = (cohomMod K (k + 1)).zero)) :=
  fun _ t K k htf hz => ⟨p1a t K k htf hz, p1b t K k htf hz, p1c t K k htf hz, p1d t K k htf,
    p1e t K k htf hz⟩

theorem part2a : ∀ (R : CRing) (t : R.Carrier) (K : CoComplex R) (k : Int),
        ComplexTTorsionFree K t →
        IsZeroMod (K.obj (k - 1)) →
        IsZeroMod (cohomMod K (k + 1)) →
        (∀ u1 u2, (baseChangeAlpha K t k).toFun u1 = (baseChangeAlpha K t k).toFun u2 → u1 = u2) ∧
        (∀ c, ∃ u, (baseChangeAlpha K t k).toFun u = c) :=
  fun _ t K k htf hz hH => ⟨p1a t K k htf hz, (p1e t K k htf hz).2 (fun w _ => hH w)⟩

/-! Part 2b -/

section P2b
variable {R : CRing} (K : CoComplex R) (r : Nat) (k : Int)

theorem castPow {a b : Int} (h : a = b) (F : (powMod (K.obj a) r).Carrier) (i : Fin r) :
    cast (congrArg (fun j => ((complexPow K r).obj j).Carrier) h) F i =
      cast (congrArg (fun j => (K.obj j).Carrier) h) (F i) := by
  subst h; rfl

theorem isCob_pow (v : ((complexPow K r).obj k).Carrier) :
    IsCob (complexPow K r) k v ↔ ∀ i, IsCob K k (v i) := by
  constructor
  · rintro ⟨b, hb⟩ i
    exact ⟨b i, by rw [hb]; exact castPow K r (Int.sub_add_cancel k 1) _ i⟩
  · intro h
    choose b hb using h
    refine ⟨b, funext fun i => ?_⟩
    rw [hb i]
    exact (castPow K r (Int.sub_add_cancel k 1) (fun i => (K.d (k - 1)).toFun (b i)) i).symm

def powTo : (cohomMod (complexPow K r) k).Carrier → (powMod (cohomMod K k) r).Carrier :=
  Quot.lift (fun f i => cohomMk K k (f.1 i) (congrFun f.2 i)) (by
    intro f g h
    funext i
    exact (cls_eq_iff K k _ _ _ _).2 ((isCob_pow K r k _).1 h i))

noncomputable def powInv : (powMod (cohomMod K k) r).Carrier → (cohomMod (complexPow K r) k).Carrier :=
  fun g => cohomMk (complexPow K r) k (fun i => (Quot.out (g i)).1)
    (funext fun i => (Quot.out (g i)).2)

theorem powTo_inv (g : (powMod (cohomMod K k) r).Carrier) : powTo K r k (powInv K r k g) = g := by
  funext i
  exact Quot.out_eq (g i)

theorem powInv_to (c : (cohomMod (complexPow K r) k).Carrier) : powInv K r k (powTo K r k c) = c := by
  induction c using Quot.ind with | _ f =>
  apply (cls_eq_iff _ _ _ _ _ _).2
  apply (isCob_pow K r k _).2
  intro i
  apply (cls_eq_iff K k _ _ (Quot.out (cohomMk K k (f.1 i) (congrFun f.2 i))).2 (congrFun f.2 i)).1
  exact Quot.out_eq _

def powToHom : ModHom (cohomMod (complexPow K r) k) (powMod (cohomMod K k) r) where
  toFun := powTo K r k
  map_add a b := by
    induction a using Quot.ind with | _ f =>
    induction b using Quot.ind with | _ g =>
    rfl
  map_smul s a := by
    induction a using Quot.ind with | _ f =>
    rfl

noncomputable def powIso : ModIso (cohomMod (complexPow K r) k) (powMod (cohomMod K k) r) where
  toHom := powToHom K r k
  invHom := {
    toFun := powInv K r k
    map_add := fun a b => by
      have h := (powToHom K r k).map_add (powInv K r k a) (powInv K r k b)
      change _ = (powMod (cohomMod K k) r).add (powTo K r k (powInv K r k a))
        (powTo K r k (powInv K r k b)) at h
      rw [powTo_inv, powTo_inv] at h
      rw [← h]
      exact powInv_to K r k ((cohomMod (complexPow K r) k).add (powInv K r k a) (powInv K r k b))
    map_smul := fun s a => by
      have h := (powToHom K r k).map_smul s (powInv K r k a)
      change _ = (powMod (cohomMod K k) r).smul s (powTo K r k (powInv K r k a)) at h
      rw [powTo_inv] at h
      rw [← h]
      exact powInv_to K r k ((cohomMod (complexPow K r) k).smul s (powInv K r k a)) }
  left_inv := powInv_to K r k
  right_inv := powTo_inv K r k

end P2b

/-! Polynomials -/

abbrev SM : RMod zpolyRing := selfMod zpolyRing

theorem sum_single (g : Nat → Int) (m : Nat) :
    ∀ M, m ≤ M → (∀ i, i ≤ M → i ≠ m → g i = 0) → sumNatInt g M = g m := by
  intro M
  induction M with
  | zero => intro hm _; have : m = 0 := by omega
            subst this; rfl
  | succ M ih =>
    intro hm h
    by_cases hmM : m = M + 1
    · subst hmM
      have h0 : ∀ M', M' ≤ M → sumNatInt g M' = 0 := by
        intro M'
        induction M' with
        | zero => intro _; exact h 0 (by omega) (by omega)
        | succ M' ih2 => intro hM'; simp only [sumNatInt]; rw [ih2 (by omega), h (M' + 1) (by omega) (by omega)]; rfl
      simp only [sumNatInt]; rw [h0 M le_rfl]; simp
    · simp only [sumNatInt]
      rw [ih (by omega) (fun i hi hne => h i (by omega) hne), h (M + 1) le_rfl (by omega)]; simp

theorem coef_add (p q : zpolyRing.Carrier) (k : Nat) : (zpolyRing.add p q).1 k = p.1 k + q.1 k := rfl
theorem coef_neg (p : zpolyRing.Carrier) (k : Nat) : (zpolyRing.neg p).1 k = -p.1 k := rfl
theorem coef_zero (k : Nat) : zpolyRing.zero.1 k = 0 := rfl
theorem coefS_add (p q : SM.Carrier) (k : Nat) : (p + q).1 k = p.1 k + q.1 k := rfl
theorem coefS_neg (p : SM.Carrier) (k : Nat) : (-p).1 k = -p.1 k := rfl
theorem coefS_sub (p q : SM.Carrier) (k : Nat) : (p - q).1 k = p.1 k - q.1 k := by
  rw [sub_eq_add_neg, coefS_add, coefS_neg]; ring
theorem coefS_zero (k : Nat) : (0 : SM.Carrier).1 k = 0 := rfl

theorem coef_mul0 (p q : zpolyRing.Carrier) : (zpolyRing.mul p q).1 0 = p.1 0 * q.1 0 := rfl

theorem var_coef (i : Nat) : zpolyVar.1 i = if i = 1 then 1 else 0 := by
  change (if (i == 1) = true then (1 : Int) else 0) = _
  by_cases h : i = 1 <;> simp [h]

theorem coef_mulVar (p : zpolyRing.Carrier) (k : Nat) :
    (zpolyRing.mul zpolyVar p).1 k = if k = 0 then 0 else p.1 (k - 1) := by
  change sumNatInt (fun i => zpolyVar.1 i * p.1 (k - i)) k = _
  by_cases hk : k = 0
  · subst hk; rw [if_pos rfl]; change zpolyVar.1 0 * p.1 0 = 0; rw [var_coef]; simp
  · rw [if_neg hk, sum_single _ 1 k (by omega)]
    · rw [var_coef]; simp
    · intro i _ hi; rw [var_coef, if_neg hi]; simp

theorem var_tf (p : zpolyRing.Carrier) (h : zpolyRing.mul zpolyVar p = zpolyRing.zero) :
    p = zpolyRing.zero := by
  apply Subtype.ext; funext k
  have := congrArg (fun q : zpolyRing.Carrier => q.1 (k + 1)) h
  simp only [coef_mulVar] at this
  simpa [coef_zero] using this

theorem zpoly_reduced : IsReduced zpolyRing := by
  intro x hx
  by_contra hne
  have hex : ∃ m, x.1 m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext (funext hall))
  classical
  let m := Nat.find hex
  have hm : x.1 m ≠ 0 := Nat.find_spec hex
  have hlt : ∀ i, i < m → x.1 i = 0 := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  have := congrArg (fun q : zpolyRing.Carrier => q.1 (m + m)) hx
  change sumNatInt (fun i => x.1 i * x.1 (m + m - i)) (m + m) = 0 at this
  rw [sum_single _ m (m + m) (by omega)] at this
  · rw [show m + m - m = m by omega] at this
    exact hm (by simpa using this)
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · rw [hlt i h]; simp
    · rw [hlt (m + m - i) (by omega)]; simp

def cst (a : Int) : SM.Carrier :=
  ⟨fun k => if k = 0 then a else 0, ⟨1, fun k hk => by simp; omega⟩⟩

def shf (p : SM.Carrier) : SM.Carrier :=
  ⟨fun k => p.1 (k + 1), by
    obtain ⟨N, hN⟩ := p.2
    exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩⟩

theorem cst_coef0 (a : Int) : (cst a).1 0 = a := rfl

theorem tf_S : IsTTorsionFree SM zpolyVar := fun x h => var_tf x h

/-! Transport along module equalities -/

section Tr
variable {R : CRing}

def tr {M N : RMod R} (h : M = N) (x : M.Carrier) : N.Carrier := cast (congrArg RMod.Carrier h) x

theorem tr_add {M N : RMod R} (h : M = N) (x y : M.Carrier) : tr h (x + y) = tr h x + tr h y := by
  subst h; rfl
theorem tr_zero {M N : RMod R} (h : M = N) : tr h (0 : M.Carrier) = 0 := by subst h; rfl
theorem tr_neg {M N : RMod R} (h : M = N) (x : M.Carrier) : tr h (-x) = -tr h x := by subst h; rfl
theorem tr_sub {M N : RMod R} (h : M = N) (x y : M.Carrier) : tr h (x - y) = tr h x - tr h y := by
  subst h; rfl
theorem tr_smul {M N : RMod R} (h : M = N) (r : R.Carrier) (x : M.Carrier) :
    tr h (M.smul r x) = N.smul r (tr h x) := by subst h; rfl
theorem tr_symm_tr {M N : RMod R} (h : M = N) (x : M.Carrier) : tr h.symm (tr h x) = x := by
  subst h; rfl
theorem tr_tr_symm {M N : RMod R} (h : M = N) (x : N.Carrier) : tr h (tr h.symm x) = x := by
  subst h; rfl
theorem tr_heq {M N : RMod R} (h : M = N) (x : M.Carrier) : HEq (tr h x) x := by subst h; rfl
theorem tr_inj {M N : RMod R} (h : M = N) (x y : M.Carrier) (e : tr h x = tr h y) : x = y := by
  subst h; exact e

theorem allEq_of_zero {M : RMod R} (h : M = zeroMod R) (a b : M.Carrier) : a = b := by
  subst h; rfl
theorem isZero_of_eq {M : RMod R} (h : M = zeroMod R) : IsZeroMod M :=
  fun x => allEq_of_zero h x _
theorem tf_of_eq {M N : RMod R} (t : R.Carrier) (h : M = N) (hN : IsTTorsionFree N t) :
    IsTTorsionFree M t := by subst h; exact hN
theorem tf_zeroMod (t : R.Carrier) : IsTTorsionFree (zeroMod R) t := fun _ _ => rfl
theorem tf_prod {M N : RMod R} (t : R.Carrier) (hM : IsTTorsionFree M t) (hN : IsTTorsionFree N t) :
    IsTTorsionFree (prodMod M N) t := fun x h =>
  Prod.ext (hM x.1 (congrArg Prod.fst h)) (hN x.2 (congrArg Prod.snd h))

theorem hom_heq {A A' B B' : RMod R} (hA : A = A') (hB : B = B') (f : ModHom A B)
    (g : ModHom A' B') (h : HEq f g) (x : A.Carrier) : HEq (f.toFun x) (g.toFun (tr hA x)) := by
  subst hA hB; cases h; rfl

def isoOfInv {M N : RMod R} (f : ModHom M N) (g : N.Carrier → M.Carrier)
    (h1 : ∀ x, g (f.toFun x) = x) (h2 : ∀ y, f.toFun (g y) = y) : ModIso M N where
  toHom := f
  invHom := {
    toFun := g
    map_add := fun a b => by
      conv_lhs => rw [← h2 a, ← h2 b, ← f.map_add]
      exact h1 _
    map_smul := fun s a => by
      conv_lhs => rw [← h2 a, ← f.map_smul]
      exact h1 _ }
  left_inv := h1
  right_inv := h2

def isoTrans {M N P : RMod R} (e1 : ModIso M N) (e2 : ModIso N P) : ModIso M P :=
  isoOfInv ⟨fun x => e2.toHom.toFun (e1.toHom.toFun x),
      fun x y => by rw [e1.toHom.map_add, e2.toHom.map_add],
      fun r x => by rw [e1.toHom.map_smul, e2.toHom.map_smul]⟩
    (fun z => e1.invHom.toFun (e2.invHom.toFun z))
    (fun x => by simp only [e2.left_inv, e1.left_inv])
    (fun z => by simp only [e1.right_inv, e2.right_inv])

def isoOfEq {M N : RMod R} (h : M = N) : ModIso M N :=
  isoOfInv ⟨tr h, tr_add h, tr_smul h⟩ (tr h.symm) (tr_symm_tr h) (tr_tr_symm h)

def modTIso {M N : RMod R} (t : R.Carrier) (e : ModIso M N) : ModIso (modTMod M t) (modTMod N t) :=
  isoOfInv (modTMap e.toHom t) (modTMap e.invHom t).toFun
    (fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (modTMk M t) (e.left_inv a))
    (fun y => by
      induction y using Quot.ind with | _ b =>
      exact congrArg (modTMk N t) (e.right_inv b))

/-- Cohomology equals the module when incoming objects vanish and the outgoing differential is zero. -/
def isoTop (K : CoComplex R) (k : Int) (hz : IsZeroMod (K.obj (k - 1)))
    (hd : ∀ x, (K.d k).toFun x = (K.obj (k + 1)).zero) : ModIso (cohomMod K k) (K.obj k) :=
  isoOfInv ⟨Quot.lift (fun x => x.1) (fun x y h => by
      have := (isCob_of_zeroMod K k hz _).1 h
      exact sub_eq_zero.1 this),
      fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        rfl,
      fun r a => by
        induction a using Quot.ind with | _ x =>
        rfl⟩
    (fun x => cohomMk K k x (hd x))
    (fun c => by induction c using Quot.ind with | _ x => rfl)
    (fun x => rfl)

end Tr

/-! Concrete objects -/

section Conc
variable (n : Nat)

theorem O0 : nonCmObj n (-(Int.ofNat n)) = prodMod SM SM := by
  unfold nonCmObj; rw [if_pos rfl]
theorem O1 : nonCmObj n (-(Int.ofNat n) + 1) = SM := by
  unfold nonCmObj; rw [if_neg (by omega), if_pos rfl]
theorem Oz (k : Int) (h1 : k ≠ -(Int.ofNat n)) (h2 : k ≠ -(Int.ofNat n) + 1) :
    nonCmObj n k = zeroMod zpolyRing := by
  unfold nonCmObj; rw [if_neg h1, if_neg h2]

theorem P0 : prodNonCmObj n (-(Int.ofNat n)) = SM := by
  unfold prodNonCmObj; rw [if_pos rfl]
theorem P1 : prodNonCmObj n (-(Int.ofNat n) + 1) = SM := by
  unfold prodNonCmObj; rw [if_neg (by omega), if_pos rfl]
theorem Pz (k : Int) (h1 : k ≠ -(Int.ofNat n)) (h2 : k ≠ -(Int.ofNat n) + 1) :
    prodNonCmObj n k = zeroMod zpolyRing := by
  unfold prodNonCmObj; rw [if_neg h1, if_neg h2]

theorem C0 : cmObj n (-(Int.ofNat n)) = SM := by
  unfold cmObj; rw [if_pos rfl]
theorem Cz (k : Int) (h1 : k ≠ -(Int.ofNat n)) : cmObj n k = zeroMod zpolyRing := by
  unfold cmObj; rw [if_neg h1]

theorem nonTF : ComplexTTorsionFree (nonCmComplex n) zpolyVar := by
  intro k
  change IsTTorsionFree (nonCmObj n k) zpolyVar
  by_cases h1 : k = -(Int.ofNat n)
  · subst h1; exact tf_of_eq _ (O0 n) (tf_prod _ tf_S tf_S)
  by_cases h2 : k = -(Int.ofNat n) + 1
  · subst h2; exact tf_of_eq _ (O1 n) tf_S
  exact tf_of_eq _ (Oz n k h1 h2) (tf_zeroMod _)

theorem prodTF : ComplexTTorsionFree (prodNonCmComplex n) zpolyVar := by
  intro k
  change IsTTorsionFree (prodNonCmObj n k) zpolyVar
  by_cases h1 : k = -(Int.ofNat n)
  · subst h1; exact tf_of_eq _ (P0 n) tf_S
  by_cases h2 : k = -(Int.ofNat n) + 1
  · subst h2; exact tf_of_eq _ (P1 n) tf_S
  exact tf_of_eq _ (Pz n k h1 h2) (tf_zeroMod _)

theorem cmTF : ComplexTTorsionFree (cmComplex n) zpolyVar := by
  intro k
  change IsTTorsionFree (cmObj n k) zpolyVar
  by_cases h1 : k = -(Int.ofNat n)
  · subst h1; exact tf_of_eq _ (C0 n) tf_S
  exact tf_of_eq _ (Cz n k h1) (tf_zeroMod _)

theorem nonZ : IsZeroMod ((nonCmComplex n).obj (-(Int.ofNat n) - 1)) :=
  isZero_of_eq (Oz n _ (by omega) (by omega))
theorem prodZ : IsZeroMod ((prodNonCmComplex n).obj (-(Int.ofNat n) - 1)) :=
  isZero_of_eq (Pz n _ (by omega) (by omega))
theorem cmZ : IsZeroMod ((cmComplex n).obj (-(Int.ofNat n) - 1)) :=
  isZero_of_eq (Cz n _ (by omega))

def coreD : ModHom (prodMod SM SM) SM :=
    { toFun := fun p => zpolyRing.mul zpolyVar p.2
      map_add := fun x y => zpolyRing.left_distrib zpolyVar x.2 y.2
      map_smul := fun r x => by
        let b : zpolyRing.Carrier := x.2
        exact (zpolyRing.mul_assoc zpolyVar r b).symm.trans
          ((congrArg (fun u => zpolyRing.mul u b) (zpolyRing.mul_comm zpolyVar r)).trans
            (zpolyRing.mul_assoc r zpolyVar b)) }

theorem diffAt_heq : HEq (nonCmDiffAt n) coreD := by
  unfold nonCmDiffAt
  dsimp only
  simp only [eqRec_heq_iff]
  rfl

theorem diff_eq : nonCmDiff n (-(Int.ofNat n)) = nonCmDiffAt n := by
  unfold nonCmDiff
  rw [dif_pos rfl]

theorem D_apply (x : (nonCmObj n (-(Int.ofNat n))).Carrier) :
    (nonCmDiff n (-(Int.ofNat n))).toFun x =
      tr (O1 n).symm (SM.smul zpolyVar (tr (O0 n) x).2) := by
  rw [diff_eq]
  apply eq_of_heq
  exact (hom_heq (O0 n) (O1 n) _ coreD (diffAt_heq n) x).trans (tr_heq _ _).symm

theorem D_other (k : Int) (h : k ≠ -(Int.ofNat n)) (x : (nonCmObj n k).Carrier) :
    (nonCmDiff n k).toFun x = (nonCmObj n (k + 1)).zero := by
  unfold nonCmDiff; rw [dif_neg h]; rfl

theorem cst_sub (p : SM.Carrier) : cst (p.1 0) - p = SM.smul zpolyVar (-shf p) := by
  apply Subtype.ext; funext k
  rw [coefS_sub]
  refine Eq.trans ?_ (coef_mulVar (-shf p) k).symm
  by_cases hk : k = 0
  · subst hk; simp [cst]
  · rw [if_neg hk]
    change (if k = 0 then p.1 0 else 0) - p.1 k = -(p.1 (k - 1 + 1))
    rw [if_neg hk, show k - 1 + 1 = k by omega]; ring

theorem smulVar_coef0 (c : SM.Carrier) : (SM.smul zpolyVar c).1 0 = 0 := by
  exact (coef_mulVar c 0).trans (if_pos rfl)

theorem Q0 : (nonCmComplex n).obj (-(Int.ofNat n)) = prodMod SM SM := O0 n
theorem Q1 : (nonCmComplex n).obj (-(Int.ofNat n) + 1) = SM := O1 n
theorem DQ (x : ((nonCmComplex n).obj (-(Int.ofNat n))).Carrier) :
    ((nonCmComplex n).d (-(Int.ofNat n))).toFun x =
      tr (Q1 n).symm (SM.smul zpolyVar (tr (Q0 n) x).2) := D_apply n x

theorem cocyc0 (x : ((nonCmComplex n).obj (-(Int.ofNat n))).Carrier) :
    ((nonCmComplex n).d (-(Int.ofNat n))).toFun x = ((nonCmComplex n).obj (-(Int.ofNat n) + 1)).zero ↔
      (tr (Q0 n) x).2 = 0 := by
  rw [DQ]
  constructor
  · intro h
    apply tf_S
    apply tr_inj (Q1 n).symm
    rw [h]; exact (tr_zero _).symm
  · intro h; rw [h, smul_zero', tr_zero]; rfl

def toH0 : ModHom (cohomMod (nonCmComplex n) (-(Int.ofNat n))) SM where
  toFun := Quot.lift (fun x => (tr (Q0 n) x.1).1) (fun x y h => by
    have := (isCob_of_zeroMod (nonCmComplex n) _ (nonZ n) _).1 h
    rw [sub_eq_zero.1 this])
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    exact congrArg Prod.fst (tr_add (Q0 n) x y)
  map_smul r a := by
    induction a using Quot.ind with | _ x =>
    rcases x with ⟨x, hx⟩
    exact congrArg Prod.fst (tr_smul (Q0 n) r x)

def isoH0 : ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n))) SM :=
  isoOfInv (toH0 n)
    (fun a => cohomMk (nonCmComplex n) _ (tr (Q0 n).symm (a, 0))
      ((cocyc0 n _).2 (congrArg Prod.snd
        (tr_tr_symm (Q0 n) (show (prodMod SM SM).Carrier from (a, 0))))))
    (fun c => by
      induction c using Quot.ind with | _ x =>
      rcases x with ⟨x, hx⟩
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      change tr (Q0 n).symm (show (prodMod SM SM).Carrier from ((tr (Q0 n) x).1, 0)) = x
      have h2 := (cocyc0 n x).1 hx
      have h3 : (show (prodMod SM SM).Carrier from ((tr (Q0 n) x).1, 0)) = tr (Q0 n) x :=
        Prod.ext rfl h2.symm
      rw [h3]
      exact tr_symm_tr _ _)
    (fun a => congrArg Prod.fst (tr_tr_symm (Q0 n) (show (prodMod SM SM).Carrier from (a, 0))))

def toH1 : ModHom (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) zEval0Mod where
  toFun := Quot.lift (fun x => (tr (Q1 n) x.1).1 0) (fun x y h => by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    obtain ⟨b, hb⟩ := (isCob_succ (nonCmComplex n) _ _).1 h
    have hb' : x - y = ((nonCmComplex n).d (-(Int.ofNat n))).toFun b := hb
    rw [DQ] at hb'
    have := congrArg (tr (Q1 n)) hb'
    rw [tr_tr_symm, tr_sub] at this
    have h2 := congrArg (fun q : SM.Carrier => q.1 0) this
    simp only [coefS_sub, smulVar_coef0] at h2
    change (tr (Q1 n) x).1 0 = (tr (Q1 n) y).1 0
    omega)
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    exact congrArg (fun q : SM.Carrier => q.1 0) (tr_add (Q1 n) x y)
  map_smul r a := by
    induction a using Quot.ind with | _ x =>
    rcases x with ⟨x, hx⟩
    exact congrArg (fun q : SM.Carrier => q.1 0) (tr_smul (Q1 n) r x)

def isoH1 : ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) zEval0Mod :=
  isoOfInv (toH1 n)
    (fun a => cohomMk (nonCmComplex n) _ (tr (Q1 n).symm (cst a)) (D_other n _ (by omega) _))
    (fun c => by
      induction c using Quot.ind with | _ x =>
      rcases x with ⟨x, hx⟩
      apply (cls_eq_iff _ _ _ _ _ hx).2
      apply (isCob_succ (nonCmComplex n) _ _).2
      refine ⟨tr (Q0 n).symm (show (prodMod SM SM).Carrier from (0, -shf (tr (Q1 n) x))), ?_⟩
      change _ = ((nonCmComplex n).d (-(Int.ofNat n))).toFun _
      rw [DQ, tr_tr_symm]
      apply tr_inj (Q1 n)
      rw [tr_sub, tr_tr_symm, tr_tr_symm]
      exact cst_sub _)
    (fun a => congrArg (fun q : SM.Carrier => q.1 0) (tr_tr_symm (Q1 n) (cst a)))

def isoSMT : ModIso (modTMod SM zpolyVar) zEval0Mod :=
  isoOfInv ⟨Quot.lift (fun p : SM.Carrier => p.1 0) (fun p q h => by
      obtain ⟨z, hz⟩ := h
      have h2 := congrArg (fun q : SM.Carrier => q.1 0) hz
      change (p - q).1 0 = (SM.smul zpolyVar z).1 0 at h2
      rw [coefS_sub, smulVar_coef0] at h2
      change p.1 0 = q.1 0; omega),
      fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        rfl,
      fun r a => by
        induction a using Quot.ind with | _ x =>
        rfl⟩
    (fun a => modTMk SM zpolyVar (cst a))
    (fun c => by
      induction c using Quot.ind with | _ p =>
      exact (modT_eq_iff _ _ _ _).2 ⟨-shf p, cst_sub p⟩)
    (fun a => rfl)

def isoPT : ModIso (modTMod (prodMod SM SM) zpolyVar) (prodMod zEval0Mod zEval0Mod) :=
  isoOfInv ⟨Quot.lift (fun pq : (prodMod SM SM).Carrier => (pq.1.1 0, pq.2.1 0)) (fun p q h => by
      obtain ⟨z, hz⟩ := h
      have h1 := congrArg (fun q : (prodMod SM SM).Carrier => q.1.1 0) hz
      have h2 := congrArg (fun q : (prodMod SM SM).Carrier => q.2.1 0) hz
      change (p.1 - q.1).1 0 = (SM.smul zpolyVar z.1).1 0 at h1
      change (p.2 - q.2).1 0 = (SM.smul zpolyVar z.2).1 0 at h2
      rw [coefS_sub, smulVar_coef0] at h1 h2
      exact Prod.ext (by change p.1.1 0 = q.1.1 0; omega) (by change p.2.1 0 = q.2.1 0; omega)),
      fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        rfl,
      fun r a => by
        induction a using Quot.ind with | _ x =>
        rfl⟩
    (fun a => modTMk (prodMod SM SM) zpolyVar (cst a.1, cst a.2))
    (fun c => by
      induction c using Quot.ind with | _ p =>
      exact (modT_eq_iff _ _ _ _).2 ⟨(-shf p.1, -shf p.2), Prod.ext (cst_sub p.1) (cst_sub p.2)⟩)
    (fun a => rfl)

theorem dbar_zero (ξ : ((complexModT (nonCmComplex n) zpolyVar).obj (-(Int.ofNat n))).Carrier) :
    ((complexModT (nonCmComplex n) zpolyVar).d (-(Int.ofNat n))).toFun ξ =
      ((complexModT (nonCmComplex n) zpolyVar).obj (-(Int.ofNat n) + 1)).zero := by
  induction ξ using Quot.ind with | _ x =>
  apply (modT_eq_iff _ _ _ _).2
  refine ⟨tr (Q1 n).symm (tr (Q0 n) x).2, ?_⟩
  change ((nonCmComplex n).d (-(Int.ofNat n))).toFun x - 0 = _
  rw [sub_zero, DQ, tr_smul]

def isoK : ModIso (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))
    (prodMod zEval0Mod zEval0Mod) :=
  isoTrans (isoTop _ _ (zeroMod_modT _ zpolyVar (nonZ n)) (dbar_zero n))
    (isoTrans (modTIso zpolyVar (isoOfEq (Q0 n))) isoPT)

def isoM : ModIso (modTMod (cohomMod (nonCmComplex n) (-(Int.ofNat n))) zpolyVar) zEval0Mod :=
  isoTrans (modTIso zpolyVar (isoH0 n)) isoSMT

end Conc

def isoSymm {R : CRing} {M N : RMod R} (e : ModIso M N) : ModIso N M :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

theorem noIso (e : ModIso zEval0Mod (prodMod zEval0Mod zEval0Mod)) : False := by
  let f : Int →+ Int × Int := AddMonoidHom.mk' (fun a : Int => (e.toHom.toFun a : Int × Int))
    (fun a b => e.toHom.map_add a b)
  have hf : ∀ a : Int, f a = a • f 1 := fun a => by
    rw [← map_zsmul, smul_eq_mul, mul_one]
  have hs : ∀ y : Int × Int, ∃ a, f a = y := fun y => ⟨e.invHom.toFun y, e.right_inv y⟩
  obtain ⟨a0, h0⟩ := hs (1, 0)
  obtain ⟨a1, h1⟩ := hs (0, 1)
  rw [hf] at h0 h1
  have e01 := congrArg Prod.fst h0
  have e02 := congrArg Prod.snd h0
  have e12 := congrArg Prod.snd h1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e01 e02 e12
  rcases mul_eq_zero.1 e02 with h | h
  · rw [h] at e01; simp at e01
  · rw [h] at e12; simp at e12

end X252W1B

namespace X252W1B

theorem P1' (n : Nat) : (prodNonCmComplex n).obj (-(Int.ofNat n) + 1) = SM := P1 n

theorem p2c (n : Nat) :
    ¬ IsZeroMod (cohomMod (prodNonCmComplex n) (-(Int.ofNat n) + 1)) ∧
    (∀ u1 u2,
      (baseChangeAlpha (prodNonCmComplex n) zpolyVar (-(Int.ofNat n))).toFun u1 =
      (baseChangeAlpha (prodNonCmComplex n) zpolyVar (-(Int.ofNat n))).toFun u2 → u1 = u2) ∧
    (∀ c, ∃ u,
      (baseChangeAlpha (prodNonCmComplex n) zpolyVar (-(Int.ofNat n))).toFun u = c) := by
  refine ⟨fun hz => ?_, p1a zpolyVar _ _ (prodTF n) (prodZ n),
    (p1e zpolyVar _ _ (prodTF n) (prodZ n)).2 (fun w hw => ?_)⟩
  · have h := hz (cohomMk (prodNonCmComplex n) _ (tr (P1' n).symm zpolyRing.one) rfl)
    have h2 := (isCob_of_dzero (prodNonCmComplex n) _ (fun b => rfl) _).1
      ((cls_eq_iff _ _ _ 0 rfl rfl).1 h)
    rw [sub_zero] at h2
    have h3 : (show SM.Carrier from zpolyRing.one) = (0 : SM.Carrier) :=
      (tr_tr_symm (P1' n) zpolyRing.one).symm.trans ((congrArg (tr (P1' n)) h2).trans (tr_zero _))
    have h4 := congrArg (fun q : SM.Carrier => q.1 0) h3
    change (if (0 == 0) = true then (1 : Int) else 0) = 0 at h4
    simp at h4
  · induction w using Quot.ind with | _ y =>
    rcases y with ⟨y, hy⟩
    have h := (isCob_of_dzero _ _ (fun b => rfl) _).1
      ((cls_eq_iff _ _ (((prodNonCmComplex n).obj _).smul zpolyVar y) 0 rfl rfl).1 hw)
    rw [sub_zero] at h
    have hy0 := prodTF n _ y h
    apply congrArg (Quot.mk _)
    exact Subtype.ext hy0

theorem cmZH (n : Nat) : IsZeroMod (cohomMod (cmComplex n) (-(Int.ofNat n) + 1)) := by
  intro w
  induction w using Quot.ind with | _ y =>
  rcases y with ⟨y, hy⟩
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  exact allEq_of_zero (Cz n _ (by omega)) _ _

theorem notZ1 (n : Nat) : ¬ IsZeroMod (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) := by
  intro hz
  have h1 := (isoH1 n).right_inv (1 : Int)
  rw [hz ((isoH1 n).invHom.toFun (1 : Int))] at h1
  have h0 := f_zero (isoH1 n).toHom
  have : (0 : Int) = 1 := h0.symm.trans h1
  exact absurd this (by decide)

theorem part3 : IsReduced zpolyRing ∧
     ∀ n : Nat,
       ComplexTTorsionFree (nonCmComplex n) zpolyVar ∧
       IsZeroMod ((nonCmComplex n).obj (-(Int.ofNat n) - 1)) ∧
       Nonempty (ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n))) (selfMod zpolyRing)) ∧
       Nonempty (ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) zEval0Mod) ∧
       ¬ IsZeroMod (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) ∧
       Nonempty (ModIso
         (modTMod (cohomMod (nonCmComplex n) (-(Int.ofNat n))) zpolyVar)
         zEval0Mod) ∧
       Nonempty (ModIso
         (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))
         (prodMod zEval0Mod zEval0Mod)) ∧
       ¬ Nonempty (ModIso
         (modTMod (cohomMod (nonCmComplex n) (-(Int.ofNat n))) zpolyVar)
         (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))) ∧
       (IsZeroMod (cohomMod (cmComplex n) (-(Int.ofNat n) + 1)) ∧
        (∀ u1 u2,
          (baseChangeAlpha (cmComplex n) zpolyVar (-(Int.ofNat n))).toFun u1 =
          (baseChangeAlpha (cmComplex n) zpolyVar (-(Int.ofNat n))).toFun u2 → u1 = u2) ∧
        (∀ c, ∃ u,
          (baseChangeAlpha (cmComplex n) zpolyVar (-(Int.ofNat n))).toFun u = c)) :=
  ⟨zpoly_reduced, fun n => ⟨nonTF n, nonZ n, ⟨isoH0 n⟩, ⟨isoH1 n⟩, notZ1 n, ⟨isoM n⟩, ⟨isoK n⟩,
    fun ⟨φ⟩ => noIso (isoTrans (isoTrans (isoSymm (isoM n)) φ) (isoK n)),
    cmZH n, p1a zpolyVar _ _ (cmTF n) (cmZ n),
    (p1e zpolyVar _ _ (cmTF n) (cmZ n)).2 (fun w _ => cmZH n w)⟩⟩

end X252W1B

theorem OMA.solution : type_of% @OMA.S_mo_27794.main :=
  ⟨X252W1B.part1, ⟨X252W1B.part2a, fun _ K r k => ⟨X252W1B.powIso K r k⟩, X252W1B.p2c⟩,
    X252W1B.part3⟩
