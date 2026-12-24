import OMAStatements.S_mo_48407
import Mathlib.Data.Int.Init

open OMA.S_mo_48407
namespace H

abbrev E := laurentMul laurentEuler
abbrev cf := laurentCoeff

lemma extL {p q : LaurentPoly} (h : ∀ i, cf p i = cf q i) : p = q := by
  induction p using Quot.ind
  induction q using Quot.ind
  exact Quot.sound h

lemma ec (p : LaurentPoly) (i : Int) : cf (E p) i = cf p i - cf p (i+1) := by
  induction p using Quot.ind with
  | _ a =>
    change intRangeSumAux (fun j => ((if j = 0 then 1 else 0) +
      -(if j = -1 then 1 else 0)) * a.coeff (i-j)) (-2) 5 = a.coeff i - a.coeff (i+1)
    simp [intRangeSumAux]
    <;> omega

lemma ez : E laurentZero = laurentZero := by
  apply extL
  intro i
  rw [ec]
  rfl

lemma einj (p q : LaurentPoly) (h : E p = E q) : p = q := by
  have hh (i : Int) := congrArg (fun t => cf t i) h
  simp only [ec] at hh
  induction p using Quot.ind with
  | _ a =>
    induction q using Quot.ind with
    | _ b =>
      change ∀ i, a.coeff i - a.coeff (i+1) = b.coeff i - b.coeff (i+1) at hh
      apply Quot.sound
      intro i
      suffices ∀ m : Nat, a.bound + b.bound ≤ i + (m : Int) → a.coeff i = b.coeff i from
        this (a.bound + b.bound + i.natAbs) (by omega)
      intro m
      induction m generalizing i with
      | zero =>
        intro hi
        rw [a.zero_outside i (by omega), b.zero_outside i (by omega)]
      | succ m ih =>
        intro hi
        have := ih (i+1) (by omega)
        have := hh i
        omega

lemma parts (a b : Int → Int) (n s : Int) (m : Nat) :
    intRangeSumAux (fun i => (a i - a (i+1)) * b (n-i)) s m =
    intRangeSumAux (fun i => a i * b (n-i)) s m -
    intRangeSumAux (fun i => a i * b (n+1-i)) s m +
    a s * b (n+1-s) - a (s+m) * b (n+1-(s+m)) := by
  induction m with
  | zero => simp [intRangeSumAux]
  | succ m ih =>
    simp only [intRangeSumAux, ih, Int.natCast_succ,
      ← Int.add_assoc, show n+1-(s+m+1) = n-(s+m) by omega]
    rw [Int.sub_mul]
    omega

lemma rightE (p q : LaurentPoly) : laurentMul p (E q) = E (laurentMul p q) := by
  apply extL
  intro n
  rw [ec]
  induction p using Quot.ind with
  | _ a =>
    induction q using Quot.ind with
    | _ b =>
      have hb (j : Int) : (rawLaurentMul (rawLaurentAdd rawLaurentOne
          (rawLaurentNeg rawLaurentQInv)) b).coeff j = b.coeff j - b.coeff (j+1) :=
        ec (mkLaurent b) j
      change (rawLaurentMul a (rawLaurentMul (rawLaurentAdd rawLaurentOne
        (rawLaurentNeg rawLaurentQInv)) b)).coeff n = (rawLaurentMul a b).coeff n -
          (rawLaurentMul a b).coeff (n+1)
      simp only [rawLaurentMul, intRangeSum] at hb ⊢
      simp only [hb, Int.mul_sub, show ∀ i : Int, n-i+1 = n+1-i by intro i; omega]
      generalize 2 * a.bound + 1 = m
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [intRangeSumAux, ih]
        omega

lemma leftE (p q : LaurentPoly) : laurentMul (E p) q = E (laurentMul p q) := by
  apply extL
  intro n
  rw [ec]
  induction p using Quot.ind with
  | _ a =>
    induction q using Quot.ind with
    | _ b =>
      let B := 2 + a.bound
      let c : RawLaurent := ⟨a.coeff, B, fun i h => a.zero_outside i (by omega)⟩
      have pad : Quot.mk RawLaurentEq a = mkLaurent c := Quot.sound (fun _ => rfl)
      have hd : ∀ i, (rawLaurentMul (rawLaurentAdd rawLaurentOne
          (rawLaurentNeg rawLaurentQInv)) a).coeff i = a.coeff i - a.coeff (i+1) :=
        ec (mkLaurent a)
      have hr (j : Int) : cf (laurentMul (Quot.mk RawLaurentEq a)
          (Quot.mk RawLaurentEq b)) j = intRangeSum (fun i => a.coeff i * b.coeff (j-i)) B := by
        rw [pad]
        rfl
      rw [hr, hr]
      change intRangeSum (fun i => (rawLaurentMul (rawLaurentAdd rawLaurentOne
        (rawLaurentNeg rawLaurentQInv)) a).coeff i * b.coeff (n-i)) B = _
      simp only [hd, intRangeSum]
      rw [parts, a.zero_outside (-(B : Int)) (by omega),
        a.zero_outside (-(B : Int) + ((2*B+1 : Nat) : Int)) (by omega),
        Int.zero_mul, Int.zero_mul, Int.add_zero, Int.sub_zero]

lemma aug (m : Int) : ∃ p, laurentEval1 p = m := by
  refine ⟨mkLaurent ⟨fun i => if i = 0 then m else 0, 1, fun i h =>
    if_neg (by omega)⟩, ?_⟩
  change intRangeSumAux (fun i => if i = 0 then m else 0) (-1) 3 = m
  simp [intRangeSumAux]

lemma tele (g : Int → Int) (s : Int) (m : Nat) :
    intRangeSumAux (fun i => g i - g (i+1)) s m = g s - g (s+m) := by
  induction m with
  | zero => simp [intRangeSumAux]
  | succ m ih =>
    simp only [intRangeSumAux, ih, Int.natCast_succ, ← Int.add_assoc]
    omega

lemma augE (q : LaurentPoly) : laurentEval1 (E q) = 0 := by
  induction q using Quot.ind with
  | _ a =>
    let B := 2 + a.bound
    have hd : ∀ i, (rawLaurentMul (rawLaurentAdd rawLaurentOne
        (rawLaurentNeg rawLaurentQInv)) a).coeff i = a.coeff i - a.coeff (i+1) :=
      ec (mkLaurent a)
    change intRangeSum (rawLaurentMul (rawLaurentAdd rawLaurentOne
      (rawLaurentNeg rawLaurentQInv)) a).coeff B = 0
    rw [funext hd, intRangeSum, tele, a.zero_outside (-(B : Int)) (by omega),
      a.zero_outside (-(B : Int) + ((2*B+1 : Nat) : Int)) (by omega)]
    rfl

lemma kernelL (p : LaurentPoly) : laurentEval1 p = 0 ↔ ∃ q, p = E q := by
  refine ⟨?_, fun ⟨q,h⟩ => h.symm ▸ augE q⟩
  induction p using Quot.ind with
  | _ a =>
    let s := -(a.bound : Int)
    let g := fun i : Int => -intRangeSumAux a.coeff s (i-s).toNat
    intro hp
    change intRangeSumAux a.coeff s (2*a.bound+1) = 0 at hp
    have step (i : Int) : a.coeff i = g i - g (i+1) := by
      unfold g
      by_cases h : s ≤ i
      · rw [show (i+1-s).toNat = (i-s).toNat + 1 by omega, intRangeSumAux,
          show s + ((i-s).toNat : Int) = i by omega]
        omega
      · rw [show (i-s).toNat = 0 by omega, show (i+1-s).toNat = 0 by omega,
          a.zero_outside i (by omega)]
        rfl
    have high (m : Nat) : g (a.bound+1+(m : Int)) = 0 := by
      induction m with
      | zero =>
        unfold g
        rw [show ((a.bound : Int)+1+((0 : Nat) : Int)-s).toNat = 2*a.bound+1 by omega, hp]
        rfl
      | succ m ih =>
        have t := step (a.bound+1+(m : Int))
        rw [a.zero_outside _ (by omega), ih] at t
        rw [Int.natCast_succ, ← Int.add_assoc]
        omega
    refine ⟨mkLaurent ⟨g, a.bound+1, ?_⟩, extL (fun i => by rw [ec]; exact step i)⟩
    intro i hi
    by_cases h : i ≤ s
    · unfold g
      rw [show (i-s).toNat = 0 by omega]
      rfl
    · have hh := high (i-a.bound-1).toNat
      rw [show (a.bound : Int)+1+((i-a.bound-1).toNat : Int) = i by omega] at hh
      exact hh

def divRaw (r : RawFrac) : RawFrac :=
  ⟨r.num, E r.den, fun h => r.den_ne (einj _ _ (h.trans ez.symm))⟩

def divE : FracLaurent → FracLaurent :=
  Quot.lift (fun r => mkFrac (divRaw r)) (by
    intro x y h
    apply Quot.sound
    change laurentMul x.num (E y.den) = laurentMul y.num (E x.den)
    rw [rightE, rightE, show laurentMul x.num y.den = laurentMul y.num x.den from h])

lemma cancelE (r : RawFrac) :
    mkFrac ⟨E r.num, (divRaw r).den, (divRaw r).den_ne⟩ = mkFrac r := by
  apply Quot.sound
  change laurentMul (E r.num) r.den = laurentMul r.num (E r.den)
  rw [leftE, rightE]

lemma finj (x y : FracLaurent) (h : fracMulEuler x = fracMulEuler y) : x = y := by
  have inv (z : FracLaurent) : divE (fracMulEuler z) = z := by
    induction z using Quot.ind with
    | _ r => exact cancelE r
  rw [← inv x, h, inv]

lemma fsur (y : FracLaurent) : ∃ x, fracMulEuler x = y := by
  induction y using Quot.ind with
  | _ r => exact ⟨mkFrac (divRaw r), cancelE r⟩

lemma collapse (u v : K0GmLoc) : u = v := by
  have h (z : K0GmLoc) : ∃ x, z = Quot.mk K0GmLocRel (0,x) := by
    induction z using Quot.ind with
    | _ p =>
      obtain ⟨m,y⟩ := p
      obtain ⟨x,rfl⟩ := fsur y
      induction x using Quot.ind with
      | _ r =>
        have e := Quot.sound (K0GmLocRel.scale m laurentEuler r)
        have he : laurentEval1 laurentEuler = 0 := by decide
        rw [he, Int.zero_mul] at e
        exact ⟨_, e.symm⟩
  obtain ⟨x,rfl⟩ := h u
  obtain ⟨y,rfl⟩ := h v
  exact (Quot.sound (.zero_left x)).trans (Quot.sound (.zero_left y)).symm

def two : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  inv := id
  one_ne_zero := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

variable {k : FieldData} {V W : VecSpace k}

lemma az (V : VecSpace k) (v : V.Carrier) : V.add v V.zero = v := by
  rw [V.add_comm, V.zero_add]

lemma cancel (V : VecSpace k) {a b c : V.Carrier} (h : V.add a b = V.add a c) : b = c := by
  have t := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at t
  exact t

lemma idem (V : VecSpace k) {v : V.Carrier} (h : v = V.add v v) : v = V.zero :=
  cancel V (h.symm.trans (az V v).symm)

lemma mz (f : LinMap k V W) : f.toFun V.zero = W.zero :=
  idem W (by rw [← f.map_add, V.zero_add])

lemma sz (V : VecSpace k) (c : k.Carrier) : V.smul c V.zero = V.zero :=
  idem V (by rw [← V.smul_add, V.zero_add])

def emptyMap (V W : VecSpace k) : LinMap k V W :=
  ⟨fun _ => W.zero, fun _ _ => (W.zero_add _).symm, fun c _ => (sz W c).symm⟩

def scalar (V : VecSpace k) (v : V.Carrier) : LinMap k (oneDimVecSpace k) V :=
  ⟨fun c => V.smul c v, fun a b => V.add_smul a b v, fun a b => V.mul_smul a b v⟩

abbrev B (k : FieldData) := condVecSpace k

def gen (k : FieldData) : ∀ b : Bool, (B k b).Carrier
  | true => k.one
  | false => PUnit.unit

def fromGen (V : VecSpace k) (v : V.Carrier) : ∀ b : Bool, LinMap k (B k b) V
  | true => scalar V v
  | false => emptyMap _ _

lemma fg (V : VecSpace k) (v : V.Carrier) (b : Bool) (h : b = true) :
    (fromGen V v b).toFun (gen k b) = v := by
  subst b
  exact V.one_smul v

lemma small (k : FieldData) {b : Bool} (h : b = false) (v : (B k b).Carrier) :
    v = (B k b).zero := by
  subst b
  rfl

lemma spanG (k : FieldData) (b : Bool) (v : (B k b).Carrier) :
    ∃ c, v = (B k b).smul c (gen k b) := by
  cases b
  · exact ⟨k.zero, rfl⟩
  · exact ⟨v, (k.one_mul v).symm.trans (k.mul_comm _ _)⟩

lemma idG (k : FieldData) (a b : Bool) (h : a = true → b = true) (ha : a = true) :
    (condIdMap k a b h).toFun (gen k a) = gen k b := by
  have hb := h ha
  subst a b
  rfl

lemma splitV {V : VecSpace k} {b : Bool} (g : LinMap k V (B k b))
    (h : ∀ z, ∃ y, g.toFun y = z) :
    ∃ s : LinMap k (B k b) V, ∀ z, g.toFun (s.toFun z) = z := by
  cases b
  · exact ⟨emptyMap _ _, fun _ => rfl⟩
  · obtain ⟨v,hv⟩ := h k.one
    refine ⟨scalar V v, fun c => ?_⟩
    change g.toFun (V.smul c v) = c
    erw [g.map_smul, hv]
    exact (k.mul_comm _ _).trans (k.one_mul _)

lemma splitG (k : FieldData) (A : GrVect k)
    (f : GrVectHom k (grSkyscraper k (-1)) A)
    (g : GrVectHom k A (grSkyscraper k 0)) (h : IsGrVectSES k f g) : SplitsGrVectSES k g := by
  have s (n : Int) := splitV (b := decide (n+0 = 0)) (g.comp n) (h.2.1 n)
  exact ⟨⟨fun n => (s n).choose⟩, fun n => (s n).choose_spec⟩

abbrev F (k : FieldData) := freeKxMod k
abbrev S (k : FieldData) (d : Int) := pushforwardZero k (grSkyscraper k d)
abbrev G (k : FieldData) (d n : Int) := gen k (decide (0 ≤ n+d))

lemma shiftG (k : FieldData) (d n : Int) (h : -d ≤ n) :
    ((F k d).actX n).toFun (G k d n) = G k d (n+1) :=
  idG k _ _ (fun h => decide_eq_true (by have := of_decide_eq_true h; omega))
    (decide_eq_true (by omega))

variable {M : GrKxMod k} {d : Int}

def ray (M : GrKxMod k) (i : Int) (v : (M.deg i).Carrier) (n : Int) : (M.deg n).Carrier :=
  Int.inductionOn' (motive := fun j => (M.deg j).Carrier) n i v
    (fun j _ => (M.actX j).toFun) (fun j _ _ => (M.deg (j-1)).zero)

def liftG (M : GrKxMod k) (d : Int) (v : (M.deg (-d)).Carrier) : GrKxHom k (F k d) M where
  comp n := fromGen (M.deg n) (ray M (-d) v n) (decide (0 ≤ n+d))
  comm_x n x := by
    let l (j : Int) : LinMap k ((F k d).deg j) (M.deg j) :=
      fromGen _ (ray M (-d) v j) (decide (0 ≤ j+d))
    change (l _).toFun (((F k d).actX n).toFun x) = (M.actX n).toFun ((l n).toFun x)
    by_cases h : -d ≤ n
    · have eq (j : Int) (hj : -d ≤ j) : (l j).toFun (G k d j) = ray M (-d) v j :=
        fg _ _ _ (decide_eq_true (by omega))
      obtain ⟨c,rfl⟩ := spanG k (decide (0 ≤ n+d)) x
      erw [((F k d).actX n).map_smul, (l n).map_smul, (l _).map_smul,
        (M.actX n).map_smul, shiftG k d n h, eq _ h, eq _ (by omega)]
      unfold ray
      rw [Int.inductionOn'_add_one h]
    · have hx : x = ((F k d).deg n).zero :=
        small k (b := decide (0 ≤ n+d)) (decide_eq_false (by omega)) x
      rw [hx, mz, mz, mz, mz]

lemma lift_gen (M : GrKxMod k) (d : Int) (v : (M.deg (-d)).Carrier) :
    ((liftG M d v).comp (-d)).toFun (G k d (-d)) = v := by
  exact (fg _ (ray M (-d) v (-d)) (decide (0 ≤ -d+d)) (decide_eq_true (by omega))).trans
    Int.inductionOn'_self

lemma highZero {e : Int} (f : GrKxHom k (F k d) (S k e)) (n : Int) (h : -d < n) :
    (f.comp n).toFun (G k d n) = ((S k e).deg n).zero := by
  obtain ⟨j,rfl⟩ : ∃ j : Int, n = j+1 := ⟨n-1, by omega⟩
  erw [← shiftG k d j (by omega), f.comm_x]
  rfl

lemma homExt {e : Int} (f g : GrKxHom k (F k d) (S k e))
    (h : (f.comp (-d)).toFun (G k d (-d)) = (g.comp (-d)).toFun (G k d (-d))) : f = g := by
  have he (n : Int) (v : ((F k d).deg n).Carrier) :
      (f.comp n).toFun v = (g.comp n).toFun v := by
    obtain ⟨c,rfl⟩ := spanG k (decide (0 ≤ n+d)) v
    erw [(f.comp n).map_smul, (g.comp n).map_smul]
    suffices (f.comp n).toFun (G k d n) = (g.comp n).toFun (G k d n) from
      congrArg ((S k e).deg n |>.smul c) this
    by_cases hn : -d < n
    · rw [highZero f n hn, highZero g n hn]
    by_cases hn' : n = -d
    · subst n
      exact h
    have hz : G k d n = ((F k d).deg n).zero :=
      small k (b := decide (0 ≤ n+d)) (decide_eq_false (by omega)) _
    rw [hz, mz, mz]
  have hc : f.comp = g.comp := by
    funext n
    have t := funext (he n)
    generalize f.comp n = a, g.comp n = b at t ⊢
    cases a
    cases b
    congr
  cases f
  cases g
  congr

lemma homBij (k : FieldData) (d : Int) :
    ∃ (toK : GrKxHom k (F k d) (S k d) → k.Carrier)
      (ofK : k.Carrier → GrKxHom k (F k d) (S k d)),
      (∀ c, toK (ofK c) = c) ∧ (∀ f, ofK (toK f) = f) := by
  have b : ((S k d).deg (-d)).Carrier = k.Carrier := by
    change (B k (decide (-d+d = 0))).Carrier = _
    rw [decide_eq_true (show -d+d = 0 by omega)]
    rfl
  refine ⟨fun f => cast b ((f.comp (-d)).toFun (G k d (-d))),
    fun c => liftG _ d (cast b.symm c), ?_, ?_⟩
  · intro c
    simp only [lift_gen, cast_cast, cast_eq]
  · intro f
    apply homExt
    simp only [lift_gen, cast_cast, cast_eq]

lemma homUnique (k : FieldData) (e : Int) (h : e ≠ -1)
    (f g : GrKxHom k (F k (-1)) (S k e)) : f = g := by
  apply homExt
  have z (x : ((S k e).deg (-(-1))).Carrier) : x = ((S k e).deg (-(-1))).zero :=
    small k (b := decide (-(-1)+e = 0)) (decide_eq_false (by omega)) x
  exact (z _).trans (z _).symm

lemma diffZero (k : FieldData) (e : Int) (f : GrKxHom k (F k 0) (S k e))
    (n : Int) (v : ((F k (-1)).deg n).Carrier) :
    ((koszulExtDiff k (S k e) f).comp n).toFun v = ((S k e).deg n).zero := by
  change (f.comp n).toFun (((koszulMulX k).comp n).toFun v) = _
  by_cases hn : 0 < n
  · obtain ⟨c,hc⟩ := spanG k (decide (0 ≤ n+0)) (((koszulMulX k).comp n).toFun v)
    erw [hc, (f.comp n).map_smul, highZero f n (by omega), sz]
  · have hv : v = ((F k (-1)).deg n).zero :=
      small k (b := decide (0 ≤ n+(-1))) (decide_eq_false (by omega)) _
    rw [hv, mz, mz]

def line (k : FieldData) : GrKxMod k :=
  ⟨fun _ => oneDimVecSpace k, fun _ => ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩⟩

lemma center (k : FieldData) (η : ∀ M : GrKxMod k, GrKxHom k M M)
    (nat : ∀ (M N : GrKxMod k) (f : GrKxHom k M N) (n : Int) (v : (M.deg n).Carrier),
      ((η N).comp n).toFun ((f.comp n).toFun v) = (f.comp n).toFun (((η M).comp n).toFun v)) :
    ∃ c, ∀ (M : GrKxMod k) (n : Int) (v : (M.deg n).Carrier),
      ((η M).comp n).toFun v = (M.deg n).smul c v := by
  let a : Int → k.Carrier := fun n => ((η (line k)).comp n).toFun k.one
  have step (n : Int) : a (n+1) = a n := (η (line k)).comm_x n k.one
  have fixed (n : Int) : a n = a 0 := by
    induction n using Int.inductionOn' with
    | b => exact 0
    | zero => rfl
    | succ i _ ih => exact (step i).trans ih
    | pred i _ ih =>
      have t := step (i-1)
      rw [show i-1+1 = i by omega] at t
      exact t.symm.trans ih
  refine ⟨a 0, ?_⟩
  suffices hh : ∀ (d : Int) (M : GrKxMod k) (v : (M.deg (-d)).Carrier),
      ((η M).comp (-d)).toFun v = (M.deg (-d)).smul (a 0) v by
    intro M n
    have t := hh (-n) M
    rw [Int.neg_neg] at t
    exact t
  intro d
  obtain ⟨c,hc⟩ := spanG k (decide (0 ≤ -d+d))
    (((η (F k d)).comp (-d)).toFun (G k d (-d)))
  have act (M : GrKxMod k) (v : (M.deg (-d)).Carrier) :
      ((η M).comp (-d)).toFun v = (M.deg (-d)).smul c v := by
    have t := nat _ _ (liftG M d v) (-d) (G k d (-d))
    erw [lift_gen, hc, ((liftG M d v).comp _).map_smul, lift_gen] at t
    exact t
  have eq : a (-d) = k.mul c k.one := act (line k) k.one
  rw [fixed, k.mul_comm, k.one_mul] at eq
  rw [eq]
  exact act

def proj (k : FieldData) : ∀ a b : Bool, LinMap k (B k a) (B k b)
  | true, true => ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  | _, _ => emptyMap _ _

lemma seqB (k : FieldData) (a b c : Bool) (hab : a = true → b = true)
    (h : (a = true ↔ b = true ∧ c = false) ∧ (c = true → b = true)) :
    (∀ x y, (condIdMap k a b hab).toFun x = (condIdMap k a b hab).toFun y → x = y) ∧
    (∀ z, ∃ y, (proj k b c).toFun y = z) ∧
    (∀ y, (proj k b c).toFun y = (B k c).zero ↔ ∃ x, (condIdMap k a b hab).toFun x = y) := by
  cases a <;> cases b <;> cases c <;> simp at h
  · exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit,rfl⟩,
      fun _ => ⟨fun _ => ⟨PUnit.unit,rfl⟩,fun _ => rfl⟩⟩
  · exact ⟨fun _ _ _ => rfl, fun z => ⟨z,rfl⟩,
      fun _ => ⟨fun e => ⟨PUnit.unit,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩⟩
  · exact ⟨fun _ _ e => e, fun _ => ⟨k.zero,rfl⟩,
      fun y => ⟨fun _ => ⟨y,rfl⟩,fun _ => rfl⟩⟩

lemma through (k : FieldData) {a b c : Bool} (f : LinMap k (B k a) (B k b))
    (g : LinMap k (B k b) (B k c)) (h : a = false ∨ c = false) (v : (B k a).Carrier) :
    g.toFun (f.toFun v) = (B k c).zero := by
  cases h with
  | inl ha => rw [small k ha v, mz, mz]
  | inr hc => exact small k hc _

abbrev on2 (n : Int) := decide (n = 0 ∨ n = 1)
abbrev sky (d n : Int) := decide (n+d = 0)
abbrev pos (d n : Int) := decide (0 ≤ n+d)

def thick (k : FieldData) : GrKxMod k :=
  ⟨fun n => B k (on2 n), fun n => proj k (on2 n) (on2 (n+1))⟩

def inc (k : FieldData) : GrKxHom k (S k (-1)) (thick k) where
  comp n := condIdMap k (sky (-1) n) (on2 n) (by simp [sky,on2]; omega)
  comm_x n v := by
    change (condIdMap k (sky (-1) (n+1)) (on2 (n+1)) _).toFun
      ((B k (sky (-1) (n+1))).zero) = _
    rw [mz]
    exact (through k (a := sky (-1) n) (b := on2 n) (c := on2 (n+1)) _ _
      (by simp [sky,on2]; omega) v).symm

def out (k : FieldData) : GrKxHom k (thick k) (S k 0) where
  comp n := proj k (on2 n) (sky 0 n)
  comm_x n v := through k (a := on2 n) (b := on2 (n+1)) (c := sky 0 (n+1))
    _ _ (by simp [on2,sky]; omega) v

def eps (k : FieldData) : GrKxHom k (F k 0) (S k 0) where
  comp n := proj k (pos 0 n) (sky 0 n)
  comm_x n v := through k (a := pos 0 n) (b := pos 0 (n+1)) (c := sky 0 (n+1))
    _ _ (by simp [pos,sky]; omega) v

lemma kos (k : FieldData) : IsGrKxSES k (koszulMulX k) (eps k) := by
  have t (n : Int) := seqB k (pos (-1) n) (pos 0 n) (sky 0 n)
    (by simp [pos]; omega) (by simp [pos,sky]; omega)
  exact ⟨fun n => (t n).1, fun n => (t n).2.1, fun n => (t n).2.2⟩

lemma thickSES (k : FieldData) : IsGrKxSES k (inc k) (out k) := by
  have t (n : Int) := seqB k (sky (-1) n) (on2 n) (sky 0 n)
    (by simp [sky,on2]; omega) (by simp [sky,on2]; omega)
  exact ⟨fun n => (t n).1, fun n => (t n).2.1, fun n => (t n).2.2⟩

lemma nil (k : FieldData) (n : Int) (v : ((thick k).deg n).Carrier) :
    ((thick k).actX (n+1)).toFun (((thick k).actX n).toFun v) =
      ((thick k).deg (n+1+1)).zero :=
  through k (a := on2 n) (b := on2 (n+1)) (c := on2 (n+1+1))
    _ _ (by simp [on2]; omega) v

lemma nonsplit (k : FieldData) : ¬ SplitsGrKxSES k (out k) := by
  rintro ⟨s,h⟩
  have e : (s.comp 0).toFun k.one = k.one := h 0 k.one
  have t := s.comm_x 0 k.one
  change (s.comp (0+1)).toFun (((S k 0).deg (0+1)).zero) = (s.comp 0).toFun k.one at t
  rw [mz, e] at t
  exact k.one_ne_zero t.symm

variable {C D : KuComplex k} {n : Int}

abbrev U (C : KuComplex k) (n : Int) := actUIter k C n
abbrev L (C : KuComplex k) (n : Int) := mkLoc k C n
abbrev Z (C : KuComplex k) (n : Int) :=
  {z : LocDeg k C (n+1) // locDiff k C (n+1) z = locZero k C (n+1+1)}

lemma uadd (C : KuComplex k) (n : Int) (a b : Nat) (x : (C.deg n).Carrier) :
    U C n a (U C n b x) = U C n (b+a) x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (C.actU n).toFun (U C n a (U C n b x)) = (C.actU n).toFun (U C n (b+a) x)
    rw [ih]

lemma uz (C : KuComplex k) (n : Int) (a : Nat) :
    U C n a (C.deg n).zero = (C.deg n).zero := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (C.actU n).toFun (U C n a _) = _
    rw [ih, mz]

lemma ud (C : KuComplex k) (n : Int) (a : Nat) (x : (C.deg n).Carrier) :
    U C (n+1) a ((C.diff n).toFun x) = (C.diff n).toFun (U C n a x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (C.actU _).toFun (U C (n+1) a _) = (C.diff n).toFun ((C.actU n).toFun _)
    rw [ih, C.diff_u]

lemma uf (f : KuChainMap k C D) (n : Int) (a : Nat) (x : (C.deg n).Carrier) :
    U D n a ((f.comp n).toFun x) = (f.comp n).toFun (U C n a x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (D.actU _).toFun (U D n a _) = (f.comp n).toFun ((C.actU n).toFun _)
    rw [ih, f.comm_u]

lemma usum (C : KuComplex k) (n : Int) (a : Nat) (x y : (C.deg n).Carrier) :
    U C n a ((C.deg n).add x y) = (C.deg n).add (U C n a x) (U C n a y) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (C.actU _).toFun (U C n a _) = _
    rw [ih, (C.actU n).map_add]
    rfl

lemma raiseL (C : KuComplex k) (n : Int) (m a : Nat) (x : (C.deg n).Carrier) :
    L C n m x = L C n (m+a) (U C n a x) := by
  apply Quot.sound
  refine ⟨0, ?_⟩
  change U C n (0+(m+a)) x = U C n (0+m) (U C n a x)
  rw [uadd, show 0+(m+a) = a+(0+m) by omega]

lemma qexact {A : Type} {r : A → A → Prop} (e : Equivalence r) {x y : A}
    (h : Quot.mk r x = Quot.mk r y) : r x y :=
  @Quotient.exact A ⟨r,e⟩ x y h

lemma lexact {a b : Nat} {x y : (C.deg n).Carrier}
    (h : L C n a x = L C n b y) :
    ∃ r : Nat, U C n (r+b) x = U C n (r+a) y := by
  suffices Equivalence (LocRel k C n) from qexact this h
  constructor
  · exact fun _ => ⟨0,rfl⟩
  · exact fun ⟨r,t⟩ => ⟨r,t.symm⟩
  · intro p q s hp hq
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    refine ⟨i+j+q.1, ?_⟩
    have e := congrArg (U C n (j+s.1)) hi
    have g := congrArg (U C n (i+p.1)) hj
    change U C n (i+j+q.1+s.1) p.2 = U C n (i+j+q.1+p.1) s.2
    simp only [uadd] at e g
    rw [show i+j+q.1+s.1 = i+q.1+(j+s.1) by omega, e,
      show i+p.1+(j+s.1) = j+s.1+(i+p.1) by omega, g,
      show j+q.1+(i+p.1) = i+j+q.1+p.1 by omega]

lemma cycleRep (z : Z C n) : ∃ m x, z.val = L C (n+1) m x ∧
    (C.diff (n+1)).toFun x = (C.deg (n+1+1)).zero := by
  obtain ⟨z,h⟩ := z
  induction z using Quot.ind with
  | _ p =>
    obtain ⟨m,x⟩ := p
    change L C (n+1+1) m ((C.diff (n+1)).toFun x) =
      L C (n+1+1) 0 (C.deg (n+1+1)).zero at h
    obtain ⟨r,hr⟩ := lexact h
    rw [ud, uz] at hr
    exact ⟨_,_,raiseL C (n+1) m (r+0) x,hr⟩

lemma minus (V : VecSpace k) {x y z : V.Carrier} :
    x = V.add y z ↔ V.add (V.neg y) x = z := by
  constructor
  · intro h
    rw [h, ← V.add_assoc, V.add_left_neg, V.zero_add]
  · intro h
    apply cancel V (a := V.neg y)
    rw [h, ← V.add_assoc, V.add_left_neg, V.zero_add]

lemma mn (f : LinMap k V W) (x : V.Carrier) : f.toFun (V.neg x) = W.neg (f.toFun x) := by
  apply cancel W (a := f.toFun x)
  rw [← f.map_add, V.add_comm, V.add_left_neg, mz, W.add_comm, W.add_left_neg]

def Same (z w : Z C n) : Prop :=
  ∃ (m : Nat) (x y : (C.deg (n+1)).Carrier) (b : (C.deg n).Carrier),
    z.val = L C (n+1) m x ∧ w.val = L C (n+1) m y ∧
    x = (C.deg (n+1)).add y ((C.diff n).toFun b)

lemma sameRel (z w : Z C n) : LocCohomRel k C n z w ↔ Same z w := by
  constructor
  · rintro ⟨i,j,l,x,y,b,hx,hy,r,h⟩
    refine ⟨i+(r+j+l),_,U C _ (r+i+l) y,U C n (r+i+j) b,hx.trans (raiseL _ _ _ (r+j+l) _),
      ?_,?_⟩
    · rw [show i+(r+j+l) = j+(r+i+l) by omega]
      exact hy.trans (raiseL _ _ _ (r+i+l) _)
    · rw [← ud]
      exact h
  · rintro ⟨m,x,y,b,hx,hy,h⟩
    refine ⟨m,m,m,x,y,b,hx,hy,0,?_⟩
    rw [h]
    exact usum C _ _ _ _

lemma relEquiv (C : KuComplex k) (n : Int) : Equivalence (LocCohomRel k C n) := by
  constructor
  · intro z
    apply (sameRel _ _).mpr
    obtain ⟨m,x,h,_⟩ := cycleRep z
    exact ⟨m,x,x,(C.deg n).zero,h,h,by rw [mz,az]⟩
  · intro z w h
    obtain ⟨m,x,y,b,hx,hy,e⟩ := (sameRel _ _).mp h
    apply (sameRel _ _).mpr
    refine ⟨m,y,x,(C.deg n).neg b,hy,hx,?_⟩
    rw [mn,e,(C.deg _).add_assoc,(C.deg _).add_comm ((C.diff n).toFun b),
      (C.deg _).add_left_neg,az]
  · intro z w v h g
    obtain ⟨i,x,y,b,hx,hy,e⟩ := (sameRel _ _).mp h
    obtain ⟨j,t,u,c,ht,hu,p⟩ := (sameRel _ _).mp g
    obtain ⟨r,q⟩ := lexact (hy.symm.trans ht)
    apply (sameRel _ _).mpr
    refine ⟨i+(r+j),U C _ (r+j) x,U C _ (r+i) u,
      (C.deg n).add (U C n (r+i) c) (U C n (r+j) b),
      hx.trans (raiseL _ _ _ _ _),?_,?_⟩
    · rw [show i+(r+j) = j+(r+i) by omega]
      exact hu.trans (raiseL _ _ _ _ _)
    · rw [e,usum,q,p,usum,ud,ud,(C.diff n).map_add,(C.deg _).add_assoc]

variable (f : KuChainMap k C D)

def sendZ (z : Z C n) : Z D n := by
  refine ⟨locMap k f (n+1) z.val, ?_⟩
  have t (v : LocDeg k C (n+1)) :
      locDiff k D (n+1) (locMap k f (n+1) v) =
        locMap k f (n+1+1) (locDiff k C (n+1) v) := by
    induction v using Quot.ind with
    | _ p => exact congrArg (L D _ p.1) (f.comm_d (n+1) p.2).symm
  rw [t,z.property]
  exact congrArg (L D _ 0) (mz (f.comp _))

lemma sendRep {z : Z C n} {m : Nat} {x : (C.deg (n+1)).Carrier}
    (h : z.val = L C (n+1) m x) :
    (sendZ f z).val = L D (n+1) m ((f.comp (n+1)).toFun x) :=
  congrArg (locMap k f (n+1)) h

def sendH (n : Int) : LocCohom k C n → LocCohom k D n :=
  Quot.lift (fun z => mkLocCohom k D n (sendZ f z)) (by
    intro z w h
    obtain ⟨m,x,y,b,hx,hy,e⟩ := (sameRel _ _).mp h
    apply Quot.sound
    apply (sameRel _ _).mpr
    refine ⟨m,_,_,(f.comp n).toFun b,sendRep f hx,sendRep f hy,?_⟩
    rw [e,(f.comp _).map_add,f.comm_d])

lemma pull {z : Z C n} {m : Nat} {y : (D.deg (n+1)).Carrier}
    (h : (sendZ f z).val = L D (n+1) m y) :
    ∃ (t : Nat) (x : (C.deg (n+1)).Carrier), z.val = L C (n+1) (m+t) x ∧
      (C.diff (n+1)).toFun x = (C.deg (n+1+1)).zero ∧
      (f.comp (n+1)).toFun x = U D (n+1) t y := by
  obtain ⟨i,x,hx,e⟩ := cycleRep z
  obtain ⟨r,hr⟩ := lexact ((sendRep f hx).symm.trans h)
  refine ⟨r+i,U C _ (r+m) x,?_,?_,?_⟩
  · rw [show m+(r+i) = i+(r+m) by omega]
    exact hx.trans (raiseL _ _ _ _ _)
  · rw [← ud,e,uz]
  · rw [← uf,hr]

lemma negZero (V : VecSpace k) {x : V.Carrier} (h : V.zero = V.neg x) : x = V.zero := by
  have t := V.add_left_neg x
  rw [← h,V.zero_add] at t
  exact t

lemma bound (tor : ConeIsUTorsion k f) (n : Int) (x y : (C.deg (n+1)).Carrier)
    (b : (D.deg n).Carrier)
    (hx : (C.diff (n+1)).toFun x = (C.deg _).zero)
    (hy : (C.diff (n+1)).toFun y = (C.deg _).zero)
    (h : (f.comp (n+1)).toFun x =
      (D.deg _).add ((f.comp (n+1)).toFun y) ((D.diff n).toFun b)) :
    ∃ (r : Nat) (a : (C.deg n).Carrier),
      U C (n+1) r x = (C.deg _).add (U C (n+1) r y) ((C.diff n).toFun a) := by
  obtain ⟨j,rfl⟩ : ∃ j : Int, n = j+1 := ⟨n-1, by omega⟩
  let V := C.deg (j+1+1)
  let c := V.add (V.neg y) x
  have hc : IsConeCocycle k f j c ((D.deg (j+1)).neg b) := by
    constructor
    · unfold c V
      rw [(C.diff _).map_add,mn,hy,hx,(C.deg _).add_left_neg]
    · unfold c V
      rw [(f.comp _).map_add,mn,(minus _).mp h,mn,(D.deg _).add_comm,(D.deg _).add_left_neg]
  obtain ⟨r,a,_,ha,_⟩ := tor _ _ _ hc
  refine ⟨r,(C.deg _).neg a,?_⟩
  have t : x = V.add y c := (minus V).mpr rfl
  change U C _ r c = _ at ha
  rw [t,usum,ha,mn]

lemma inject (tor : ConeIsUTorsion k f) (n : Int) (a b : LocCohom k C n)
    (h : sendH f n a = sendH f n b) : a = b := by
  induction a using Quot.ind with
  | _ z =>
    induction b using Quot.ind with
    | _ w =>
      have rel : LocCohomRel k D n (sendZ f z) (sendZ f w) := qexact (relEquiv D n) h
      obtain ⟨m,v,u,b,hv,hu,e⟩ := (sameRel _ _).mp rel
      obtain ⟨i,x,hx,dx,fx⟩ := pull f hv
      obtain ⟨j,y,hy,dy,fy⟩ := pull f hu
      have t : (f.comp (n+1)).toFun (U C _ j x) =
          (D.deg _).add ((f.comp (n+1)).toFun (U C _ i y)) ((D.diff n).toFun (U D n (i+j) b)) := by
        rw [← uf,← uf,fx,fy,uadd,uadd,Nat.add_comm j i,e,usum,ud]
      obtain ⟨r,c,hc⟩ := bound f tor n _ _ _ (by rw [← ud,dx,uz]) (by rw [← ud,dy,uz]) t
      apply Quot.sound
      apply (sameRel _ _).mpr
      refine ⟨m+i+j+r,_,_,c,?_,?_,hc⟩
      · exact hx.trans ((raiseL _ _ _ j _).trans (raiseL _ _ _ r _))
      · rw [show m+i+j+r = m+j+i+r by omega]
        exact hy.trans ((raiseL _ _ _ i _).trans (raiseL _ _ _ r _))

lemma surject (tor : ConeIsUTorsion k f) (n : Int) (b : LocCohom k D n) :
    ∃ a, sendH f n a = b := by
  induction b using Quot.ind with
  | _ w =>
    obtain ⟨m,y,hy,dy⟩ := cycleRep w
    have hc : IsConeCocycle k f n (C.deg (n+1+1)).zero y :=
      ⟨mz _, by rw [mz,dy,(D.deg _).zero_add]⟩
    obtain ⟨r,a,b,ha,hb⟩ := tor _ _ _ hc
    change U C _ r (C.deg _).zero = _ at ha
    rw [uz] at ha
    have da := negZero _ ha
    have hz : locDiff k C (n+1) (L C (n+1) (m+r) a) = locZero k C (n+1+1) := by
      change L C _ (m+r) ((C.diff _).toFun a) = L C _ 0 (C.deg _).zero
      rw [da]
      apply Quot.sound
      exact ⟨0,(uz C _ _).trans (uz C _ _).symm⟩
    let z : Z C n := ⟨_,hz⟩
    refine ⟨mkLocCohom k C n z, Eq.symm ?_⟩
    change mkLocCohom k D n w = mkLocCohom k D n (sendZ f z)
    apply Quot.sound
    apply (sameRel _ _).mpr
    exact ⟨m+r,_,_,b,hy.trans (raiseL _ _ _ r _),sendRep f (z := z) (x := a) rfl,hb⟩

end H

open H in
theorem OMA.solution : type_of% @OMA.S_mo_48407.main := by
  refine ⟨⟨einj,aug,kernelL,finj,fsur,collapse⟩,⟨⟨two,trivial⟩,?_⟩,?_⟩
  · intro k
    exact ⟨splitG k,
      ⟨thick k,inc k,out k,nil k,thickSES k,nonsplit k⟩,
      ⟨eps k,kos k,diffZero k,homBij k 0,homBij k (-1),homUnique k⟩,
      center k⟩
  · intro k C D f tor n
    exact ⟨sendH f n,fun _ _ => rfl,inject f tor n,surject f tor n⟩
