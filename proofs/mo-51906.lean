import OMAStatements.S_mo_51906
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic

open OMA.S_mo_51906

namespace OMA.P_mo_51906

variable {R : Type} [CommRing R]

theorem cancelLeft (M : RMod R) {a b c : M.carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have e := congrArg (M.add (M.neg a)) h
  simpa only [← M.add_assoc, M.add_comm (M.neg a) a, M.add_neg_cancel, M.zero_add] using e

theorem zeroSmul (M : RMod R) (a : M.carrier) : M.smul 0 a = M.zero := by
  apply cancelLeft M (a := M.smul 0 a)
  rw [← M.add_smul, zero_add, M.add_zero]

theorem linearZero {M N : RMod R} {f : M.carrier → N.carrier}
    (h : IsRLinear M N f) : f M.zero = N.zero := by
  simpa only [zeroSmul] using h.2 0 M.zero

theorem addFour (M : RMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc]

theorem decompAdd (B : BigradedAlg R) (x y : B.alg.toMod.carrier)
    (hx : Decomp11 B x) (hy : Decomp11 B y) : Decomp11 B (B.alg.toMod.add x y) := by
  obtain ⟨xs, hx, rfl⟩ := hx
  obtain ⟨ys, hy, rfl⟩ := hy
  refine ⟨xs ++ ys, ?_, ?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (hx p) (hy p)
  · rw [List.map_append]
    induction xs with
    | nil => simp [modSum, B.alg.toMod.zero_add]
    | cons p xs ih =>
      simp only [List.map_cons, List.cons_append, modSum, B.alg.toMod.add_assoc]
      rw [ih fun p hp => hx p (List.mem_cons_of_mem _ hp)]

theorem decompSmul (B : BigradedAlg R) (r : R) (x : B.alg.toMod.carrier)
    (hx : Decomp11 B x) : Decomp11 B (B.alg.toMod.smul r x) := by
  obtain ⟨xs, hx, rfl⟩ := hx
  refine ⟨xs.map (fun p => (B.alg.toMod.smul r p.1, p.2)), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨B.H_smul _ _ _ _ (hx q hq).1, (hx q hq).2⟩
  · clear hx
    induction xs with
    | nil => simp [modSum]
             have h := B.alg.toMod.smul_add r B.alg.toMod.zero B.alg.toMod.zero
             exact cancelLeft B.alg.toMod (by simpa only [B.alg.toMod.zero_add, B.alg.toMod.add_zero] using h.symm)
    | cons p xs ih =>
      simp only [List.map_cons, modSum, B.alg.toMod.smul_add, B.alg.smul_mul_assoc, ih]

theorem classification (A B C A' B' C' : RMod R)
    (fA : A.carrier → A'.carrier) (fB : B.carrier → B'.carrier)
    (F : A.carrier × B.carrier × C.carrier → A'.carrier × B'.carrier × C'.carrier) :
    IsDVBMorph A B C A' B' C' fA fB F ↔
      ∃ d : DVBMorphData A B C A' B' C', d.fA = fA ∧ d.fB = fB ∧
        (∀ x, F x = evalDVBMorph d x) := by
  constructor
  · rintro ⟨hA,hB,hvz,hva,hvs,hhz,hha,hhs⟩
    let k := fun a b c => (F (a,b,c)).2.2
    have va a b b' c c' : k a (B.add b b') (C.add c c') =
        C'.add (k a b c) (k a b' c') :=
      congrArg (fun x => x.2.2) (hva (a,b,c) (a,b',c') rfl)
    have ha a a' b c c' : k (A.add a a') b (C.add c c') =
        C'.add (k a b c) (k a' b c') :=
      congrArg (fun x => x.2.2) (hha (a,b,c) (a',b,c') rfl)
    have vs r a b c : k a (B.smul r b) (C.smul r c) = C'.smul r (k a b c) :=
      congrArg (fun x => x.2.2) (hvs r (a,b,c))
    have hs r a b c : k (A.smul r a) b (C.smul r c) = C'.smul r (k a b c) :=
      congrArg (fun x => x.2.2) (hhs r (a,b,c))
    have axis a c : k a B.zero c = k A.zero B.zero c := by
      have hz : k a B.zero C.zero = C'.zero :=
        congrArg (fun x => x.2.2) (hvz a)
      simpa only [A.add_zero, C.zero_add, hz, C'.zero_add] using ha a A.zero B.zero C.zero c
    have la : IsRLinear A A' fA := ⟨fun a a' => by
      simpa only [hAdd, hA] using congrArg Prod.fst (hha (a,B.zero,C.zero) (a',B.zero,C.zero) rfl),
      fun r a => by
        simpa only [hSmul, hA] using congrArg Prod.fst (hhs r (a,B.zero,C.zero))⟩
    have lb : IsRLinear B B' fB := ⟨fun b b' => by
      simpa only [vAdd, hB] using congrArg (fun x => x.2.1) (hva (A.zero,b,C.zero) (A.zero,b',C.zero) rfl),
      fun r b => by
        simpa only [vSmul, hB] using congrArg (fun x => x.2.1) (hvs r (A.zero,b,C.zero))⟩
    refine ⟨⟨fA,fB,k A.zero B.zero,fun a b => k a b C.zero,la,lb,?_,?_⟩, rfl,rfl,?_⟩
    · exact ⟨fun c c' => by simpa only [B.zero_add] using va A.zero B.zero B.zero c c',
        fun r c => by
          have hz : B.smul r B.zero = B.zero := by
            apply cancelLeft B (a := B.smul r B.zero)
            rw [B.add_zero, ← B.smul_add, B.zero_add]
          simpa only [hz] using vs r A.zero B.zero c⟩
    · have sz (r : R) : C.smul r C.zero = C.zero := by
        apply cancelLeft C (a := C.smul r C.zero)
        rw [C.add_zero, ← C.smul_add, C.zero_add]
      exact ⟨fun a a' b => by simpa only [C.zero_add] using ha a a' b C.zero C.zero,
        fun r a b => by simpa only [sz] using hs r a b C.zero,
        fun a b b' => by simpa only [C.zero_add] using va a b b' C.zero C.zero,
        fun r a b => by simpa only [sz] using vs r a b C.zero⟩
    · rintro ⟨a,b,c⟩
      refine Prod.ext (hA _) (Prod.ext (hB _) ?_)
      simpa only [evalDVBMorph, B.zero_add, C.add_zero, axis] using va a B.zero b c C.zero
  · rintro ⟨d,rfl,rfl,hF⟩
    have tz1 a : d.twist a B.zero = C'.zero := linearZero (f := d.twist a) ⟨d.twist_bilin.2.2.1 a, fun r => d.twist_bilin.2.2.2 r a⟩
    have tz2 b : d.twist A.zero b = C'.zero := linearZero (f := fun a => d.twist a b) ⟨fun a a' => d.twist_bilin.1 a a' b, fun r a => d.twist_bilin.2.1 r a b⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      intros
      simp_all only [hF, evalDVBMorph, vZero, hZero, vAdd, hAdd, vSmul, hSmul,
        linearZero d.fA_lin, linearZero d.fB_lin, linearZero d.fC_lin, tz1, tz2,
        C'.zero_add, C'.add_zero, d.fA_lin.1, d.fA_lin.2, d.fB_lin.1, d.fB_lin.2,
        d.fC_lin.1, d.fC_lin.2, d.twist_bilin.1, d.twist_bilin.2.1,
        d.twist_bilin.2.2.1, d.twist_bilin.2.2.2, addFour, C'.smul_add]

abbrev D := TrivSqZeroExt Int Int
abbrev Q := TrivSqZeroExt D D × D

def point (a x y t b z : Int) : Q := (⟨⟨a,x⟩,⟨y,t⟩⟩,⟨b,z⟩)
@[simp] theorem point00a (a x y t b z : Int) : (point a x y t b z).1.fst.fst = a := rfl
@[simp] theorem point10 (a x y t b z : Int) : (point a x y t b z).1.fst.snd = x := rfl
@[simp] theorem point01 (a x y t b z : Int) : (point a x y t b z).1.snd.fst = y := rfl
@[simp] theorem point11a (a x y t b z : Int) : (point a x y t b z).1.snd.snd = t := rfl
@[simp] theorem point00b (a x y t b z : Int) : (point a x y t b z).2.fst = b := rfl
@[simp] theorem point11b (a x y t b z : Int) : (point a x y t b z).2.snd = z := rfl

def e1 (v : Q) : Q := point 0 v.1.fst.snd 0 v.1.snd.snd 0 v.2.snd
def e2 (v : Q) : Q := point 0 0 v.1.snd.fst v.1.snd.snd 0 v.2.snd

abbrev qmod : RMod Int where
  carrier := Q
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul Int

abbrev qalg : CAlg Int where
  toMod := qmod
  one := 1
  mul := (· * ·)
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  smul_mul_assoc := smul_mul_assoc

theorem e1Der : IsAlgDer qalg e1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    change e1 (x + y) = e1 x + e1 y
    ext <;> simp [e1]
  · intro r x
    change e1 (r • x) = r • e1 x
    ext <;> simp [e1]
  · intro x y
    change e1 (x * y) = e1 x * y + x * e1 y
    ext <;> simp [e1, MulOpposite.smul_eq_mul_unop, smul_eq_mul] <;> ring

theorem e2Der : IsAlgDer qalg e2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    change e2 (x + y) = e2 x + e2 y
    ext <;> simp [e2]
  · intro r x
    change e2 (r • x) = r • e2 x
    ext <;> simp [e2]
  · intro x y
    change e2 (x * y) = e2 x * y + x * e2 y
    ext <;> simp [e2, MulOpposite.smul_eq_mul_unop, smul_eq_mul] <;> ring

abbrev qbig : BigradedAlg Int where
  alg := qalg
  E1 := e1
  E2 := e2
  H p q v := e1 v = (p : Int) • v ∧ e2 v = (q : Int) • v
  E1_der := e1Der
  E2_der := e2Der
  E1_E2_comm := fun _ => rfl
  H_zero := by
    intro p q
    change e1 0 = (p : Int) • (0 : Q) ∧ e2 0 = (q : Int) • (0 : Q)
    simp [show e1 0 = 0 from rfl, show e2 0 = 0 from rfl]
  H_add := by
    rintro p q x y ⟨hx1,hx2⟩ ⟨hy1,hy2⟩
    exact ⟨by rw [e1Der.1.1, hx1, hy1]; exact (smul_add _ _ _).symm,
           by rw [e2Der.1.1, hx2, hy2]; exact (smul_add _ _ _).symm⟩
  H_neg := by
    intro p q x hx
    refine ⟨?_,?_⟩
    · change e1 (-x) = (p : Int) • -x
      have h := e1Der.1.2 (-1) x
      change e1 ((-1 : Int) • x) = (-1 : Int) • e1 x at h
      simpa only [neg_smul, one_smul, smul_neg, hx.1] using h
    · change e2 (-x) = (q : Int) • -x
      have h := e2Der.1.2 (-1) x
      change e2 ((-1 : Int) • x) = (-1 : Int) • e2 x at h
      simpa only [neg_smul, one_smul, smul_neg, hx.2] using h
  H_smul := by
    rintro p q r x ⟨hx1,hx2⟩
    exact ⟨by rw [e1Der.1.2, hx1]; exact smul_comm _ _ _,
           by rw [e2Der.1.2, hx2]; exact smul_comm _ _ _⟩
  H_one := by constructor <;> ext <;> simp [qalg, e1, e2]
  H_mul := by
    rintro p q u v x y ⟨hx1,hx2⟩ ⟨hy1,hy2⟩
    constructor
    · change e1 (x * y) = ((p + u : Nat) : Int) • (x * y)
      have h := e1Der.2 x y
      change e1 (x*y) = e1 x * y + x * e1 y at h
      rw [h, hx1, hy1, smul_mul_assoc, mul_smul_comm, Nat.cast_add, add_smul]
    · change e2 (x * y) = ((q + v : Nat) : Int) • (x * y)
      have h := e2Der.2 x y
      change e2 (x*y) = e2 x * y + x * e2 y at h
      rw [h, hx2, hy2, smul_mul_assoc, mul_smul_comm, Nat.cast_add, add_smul]
  H_E1 := fun _ _ _ h => h.1
  H_E2 := fun _ _ _ h => h.2

def proj (x : Q) : Int := x.2.snd

theorem projLin : IsRLinear qmod intMod proj := ⟨fun _ _ => rfl, fun r x => by
  change proj (r • x) = r * proj x
  simp [proj, zsmul_eq_mul]⟩

theorem coreProduct (x y : Q) (hx : qbig.H 1 0 x) (hy : qbig.H 0 1 y) :
    proj (x*y) = 0 := by
  have hxz := congrArg proj hx.2
  have hxb := congrArg (fun v : Q => v.2.fst) hx.1
  have hyb := congrArg (fun v : Q => v.2.fst) hy.2
  simp [qbig, proj, e1, e2] at hxz hxb hyb
  simp [proj, MulOpposite.smul_eq_mul_unop, smul_eq_mul, hxz, ← hxb, ← hyb]

theorem coreExact : IsCoreProj qbig intMod proj := by
  refine ⟨projLin, fun x hx => ⟨?_,?_⟩⟩
  · intro hz
    have ha := congrArg (fun w : Q => w.1.fst.fst) hx.1
    have hy := congrArg (fun w : Q => w.1.snd.fst) hx.1
    have hX := congrArg (fun w : Q => w.1.fst.snd) hx.2
    have hb := congrArg (fun w : Q => w.2.fst) hx.1
    simp [qbig, e1, e2] at ha hy hX hb
    refine ⟨[(point 0 x.1.snd.snd 0 0 0 0, point 0 0 1 0 0 0)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      constructor <;> constructor <;> ext <;> simp [qbig, e1, e2]
    · change x = point 0 x.1.snd.snd 0 0 0 0 * point 0 0 1 0 0 0 + 0
      change x.2.snd = 0 at hz
      ext <;> simp [MulOpposite.smul_eq_mul_unop, smul_eq_mul, ← ha, ← hy, ← hX, ← hb, hz]
  · rintro ⟨xs, hm, rfl⟩
    clear hx
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      have hp := hm p List.mem_cons_self
      change proj (p.1 * p.2 + modSum qmod (xs.map (fun x => x.1 * x.2))) = 0
      rw [show proj (_ + _) = proj (p.1 * p.2) + proj (modSum qmod (xs.map (fun x => x.1 * x.2))) from rfl,
        coreProduct _ _ hp.1 hp.2, ih (fun x h => hm x (List.mem_cons_of_mem _ h))]
      rfl

theorem sectionPoint (k : Int) :
    IsCoreSection qbig intMod proj (fun (n : Int) => point 0 0 0 (k*n) 0 n) := by
  refine ⟨⟨?_,?_⟩, ?_, fun _ => rfl⟩
  · intro a b
    change Int at a b
    change point 0 0 0 (k*(a+b)) 0 (a+b) = point 0 0 0 (k*a) 0 a + point 0 0 0 (k*b) 0 b
    ext <;> simp [mul_add]
  · intro r a
    change Int at a
    change point 0 0 0 (k*(r*a)) 0 (r*a) = r • point 0 0 0 (k*a) 0 a
    ext <;> simp [zsmul_eq_mul] <;> ring
  · intro n
    change e1 _ = (1 : Int) • _ ∧ e2 _ = (1 : Int) • _
    constructor <;> simp only [one_smul] <;> rfl

end OMA.P_mo_51906

open OMA.P_mo_51906

theorem OMA.solution : type_of% @OMA.S_mo_51906.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro R _ B C π hp
    refine ⟨decompAdd B, decompSmul B, ?_, ?_⟩
    · intro s t hs ht c
      have h := B.H_add 1 1 _ _ (ht.2.1 c) (B.H_neg 1 1 _ (hs.2.1 c))
      refine ⟨h, (hp.2 _ h).mp ?_⟩
      rw [hp.1.1, ht.2.2]
      have e := hp.1.1 (s c) (B.alg.toMod.neg (s c))
      simpa only [B.alg.toMod.add_neg_cancel, linearZero hp.1, hs.2.2] using e.symm
    · intro s d hs hd h
      refine ⟨⟨?_,?_⟩,fun c => B.H_add 1 1 _ _ (hs.2.1 c) (h c).1,?_⟩
      · intro x y
        simp only [hs.1.1, hd.1, addFour]
      · intro r x
        simp only [hs.1.2, hd.2, B.alg.toMod.smul_add]
      · intro c
        simp only [hp.1.1, hs.2.2, (hp.2 _ (h c).1).mpr (h c).2, C.add_zero]
  · intro R _ A B C
    constructor
    · intros
      simp_all only [hAdd, vAdd, addFour]
    · intro t s x
      exact ⟨by simp [biScale, hSmul, vSmul, C.mul_smul],
        by simp [biScale, hSmul, vSmul, mul_comm t s, C.mul_smul]⟩
  · intro R _
    exact classification
  · intro R _ A B C A' B' C' A'' B'' C'' f g x
    simp only [evalDVBMorph, compDVBMorph, g.fC_lin.1, C''.add_assoc]
  · refine ⟨qbig, proj, _, _, coreExact, sectionPoint 0, sectionPoint 1, ?_, ?_⟩
    · intro h
      have e := congrArg (fun w : Q => w.1.snd.snd) h
      change (1 : Int) = 0 at e
      omega
    · apply (coreExact.2 _ (qbig.H_add 1 1 _ _ ((sectionPoint 1).2.1 (1 : Int))
          (qbig.H_neg 1 1 _ ((sectionPoint 0).2.1 (1 : Int))))).mp
      rfl
  · intro R _ A B C PA PB PC _ _ hc _ _ _ d ha hb hc' ht x hA hB hC
    simp only [evalDVBMorph, ha, hb, hc.1, hc', ht, hA, hB, hC, and_self]
