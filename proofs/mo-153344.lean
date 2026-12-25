import OMAStatements.S_mo_153344
import Mathlib

open OMA.S_mo_153344

namespace OMA.P_mo_153344
open OMA.S_mo_153344

theorem sgn_add (x y : Int) : signInt (x + y) = signInt x * signInt y := by
  unfold signInt
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 1 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 1 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy]

theorem sgn_sq (x : Int) : signInt x * signInt x = 1 := by
  unfold signInt; split <;> norm_num

theorem sgn_zero : signInt 0 = 1 := by unfold signInt; simp

theorem sgn_ne (x : Int) : signInt x ≠ 0 := by unfold signInt; split <;> norm_num

theorem sgn_neg (x : Int) : signInt (-x) = signInt x := by
  unfold signInt
  have : (-x) % 2 = 0 ↔ x % 2 = 0 := by omega
  simp only [this]

theorem qv_neg_eq_smul (V : QVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
  have h1 := V.add_smul 1 (-1) x
  have h10 : (1 : Rat) + -1 = 0 := by norm_num
  rw [h10, V.zero_smul, V.one_smul] at h1
  have h2 := congrArg (V.add (V.neg x)) h1
  rw [V.add_zero, ← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

theorem qv_neg_zero (V : QVec) : V.neg V.zero = V.zero := by
  rw [qv_neg_eq_smul, V.smul_zero]

theorem qc_trans {F : Int → QVec} {i j k : Int} (h1 : i = j) (h2 : j = k) (x : (F i).Carrier) :
    qCast h2 (qCast h1 x) = qCast (h1.trans h2) x := by subst h1; subst h2; rfl

theorem qc_eq_iff {F : Int → QVec} {i j : Int} (h : i = j) (x : (F i).Carrier) (y : (F j).Carrier) :
    qCast h x = y ↔ x = qCast h.symm y := by subst h; exact Iff.rfl

theorem qc_zero {F : Int → QVec} {i j : Int} (h : i = j) : qCast h (F i).zero = (F j).zero := by
  subst h; rfl

theorem qc_add {F : Int → QVec} {i j : Int} (h : i = j) (x y : (F i).Carrier) :
    qCast h ((F i).add x y) = (F j).add (qCast h x) (qCast h y) := by subst h; rfl

theorem qc_smul {F : Int → QVec} {i j : Int} (h : i = j) (r : Rat) (x : (F i).Carrier) :
    qCast h ((F i).smul r x) = (F j).smul r (qCast h x) := by subst h; rfl

theorem qc_neg {F : Int → QVec} {i j : Int} (h : i = j) (x : (F i).Carrier) :
    qCast h ((F i).neg x) = (F j).neg (qCast h x) := by subst h; rfl

theorem qc_d {C : Ch} {i j : Int} (h : i = j) (x : (C.deg i).Carrier) :
    qCast (congrArg (· + 1) h) ((C.d i).fn x) = (C.d j).fn (qCast h x) := by subst h; rfl

theorem qc_fn {A : DGAlg} {M N : DGMod A} {n : Int} (f : GradedModMap M N n)
    {i j : Int} (h : i = j) (x : (M.toCh.deg i).Carrier) :
    qCast (congrArg (· + n) h) ((f.fn i).fn x) = (f.fn j).fn (qCast h x) := by subst h; rfl

theorem qc_act {A : DGAlg} (N : DGMod A) (p : Int) {j1 j2 : Int} (h : j1 = j2)
    (a : (A.toCh.deg p).Carrier) (u : (N.toCh.deg j1).Carrier) :
    qCast (congrArg (p + ·) h) (N.act p j1 a u) = N.act p j2 a (qCast h u) := by subst h; rfl

theorem qc_actL {A : DGAlg} (N : DGMod A) {p1 p2 : Int} (q : Int) (h : p1 = p2)
    (a : (A.toCh.deg p1).Carrier) (u : (N.toCh.deg q).Carrier) :
    qCast (F := N.toCh.deg) (congrArg (· + q) h) (N.act p1 q a u) =
      N.act p2 q (qCast (F := A.toCh.deg) h a) u := by subst h; rfl

theorem act_zero_r {A : DGAlg} (N : DGMod A) (p q : Int) (a : (A.toCh.deg p).Carrier) :
    N.act p q a (N.toCh.deg q).zero = (N.toCh.deg (p + q)).zero := by
  have h := N.act_smul_right p q 0 a (N.toCh.deg q).zero
  rw [(N.toCh.deg q).zero_smul, (N.toCh.deg (p + q)).zero_smul] at h
  exact h

theorem act_zero_l {A : DGAlg} (N : DGMod A) (p q : Int) (m : (N.toCh.deg q).Carrier) :
    N.act p q (A.toCh.deg p).zero m = (N.toCh.deg (p + q)).zero := by
  have h := N.act_smul_left p q 0 (A.toCh.deg p).zero m
  rw [(A.toCh.deg p).zero_smul, (N.toCh.deg (p + q)).zero_smul] at h
  exact h

-- The Koszul resolution.

abbrev PQ (V W : QVec) : QVec where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add x y := (V.add x.1 y.1, W.add x.2 y.2)
  neg x := (V.neg x.1, W.neg x.2)
  smul r x := (V.smul r x.1, W.smul r x.2)
  add_assoc x y z := Prod.ext (V.add_assoc _ _ _) (W.add_assoc _ _ _)
  zero_add x := Prod.ext (V.zero_add _) (W.zero_add _)
  add_zero x := Prod.ext (V.add_zero _) (W.add_zero _)
  add_left_neg x := Prod.ext (V.add_left_neg _) (W.add_left_neg _)
  add_comm x y := Prod.ext (V.add_comm _ _) (W.add_comm _ _)
  smul_add r x y := Prod.ext (V.smul_add _ _ _) (W.smul_add _ _ _)
  add_smul r s x := Prod.ext (V.add_smul _ _ _) (W.add_smul _ _ _)
  mul_smul r s x := Prod.ext (V.mul_smul _ _ _) (W.mul_smul _ _ _)
  one_smul x := Prod.ext (V.one_smul _) (W.one_smul _)
  zero_smul x := Prod.ext (V.zero_smul _) (W.zero_smul _)
  smul_zero r := Prod.ext (V.smul_zero _) (W.smul_zero _)

abbrev AQ (d : Nat) (q : Int) : QVec := subQVec (q ≤ 0 ∧ q % (d : Int) = 0)

abbrev Pdeg (d : Nat) (q : Int) : QVec := PQ (AQ d q) (AQ d (q + d + 1))

theorem pext {d : Nat} {q : Int} {x y : (Pdeg d q).Carrier} (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) :
    x = y := Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem memMul {d : Nat} {p q r : Int} {a b : Rat} (hr : p + q = r)
    (ha : (p ≤ 0 ∧ p % (d : Int) = 0) ∨ a = 0) (hb : (q ≤ 0 ∧ q % (d : Int) = 0) ∨ b = 0) :
    (r ≤ 0 ∧ r % (d : Int) = 0) ∨ a * b = 0 := by
  subst hr
  rcases ha with ⟨h1, h2⟩ | ha
  · rcases hb with ⟨h3, h4⟩ | hb
    · exact Or.inl ⟨by omega, by rw [Int.add_emod, h2, h4]; simp⟩
    · exact Or.inr (by rw [hb, mul_zero])
  · exact Or.inr (by rw [ha, zero_mul])

theorem memD {d : Nat} {q : Int} {y : Rat} (s : Rat)
    (hy : (q + d + 1 ≤ 0 ∧ (q + d + 1) % (d : Int) = 0) ∨ y = 0) :
    (q + 1 ≤ 0 ∧ (q + 1) % (d : Int) = 0) ∨ s * y = 0 := by
  rcases hy with ⟨h1, h2⟩ | hy
  · left; refine ⟨by omega, ?_⟩
    have : q + d + 1 = (q + 1) + 1 * (d : Int) := by ring
    rw [this, Int.add_mul_emod_self_right] at h2; exact h2
  · right; rw [hy, mul_zero]

def Pd (d : Nat) (q : Int) : QLinMap (Pdeg d q) (Pdeg d (q + 1)) where
  fn x := (⟨signInt (q + d + 1) * x.2.1, memD _ x.2.2⟩, ⟨0, Or.inr rfl⟩)
  map_zero := pext (mul_zero _) rfl
  map_add x y := pext (mul_add _ _ _) (add_zero (0 : Rat)).symm
  map_smul r x := pext (mul_left_comm _ _ _) (mul_zero r).symm

def Pact (d : Nat) (p q : Int) (a : (AQ d p).Carrier) (x : (Pdeg d q).Carrier) :
    (Pdeg d (p + q)).Carrier :=
  (⟨a.1 * x.1.1, memMul rfl a.2 x.1.2⟩, ⟨a.1 * x.2.1, memMul (by omega) a.2 x.2.2⟩)

theorem castP1 {d : Nat} {i j : Int} (h : i = j) (x : (Pdeg d i).Carrier) :
    (qCast (F := Pdeg d) h x).1.1 = x.1.1 := by subst h; rfl

theorem castP2 {d : Nat} {i j : Int} (h : i = j) (x : (Pdeg d i).Carrier) :
    (qCast (F := Pdeg d) h x).2.1 = x.2.1 := by subst h; rfl

theorem Pd_act (d : Nat) (hd : 0 < d) (p q : Int) (a : (AQ d p).Carrier) (m : (Pdeg d q).Carrier) :
    (Pd d (p + q)).fn (Pact d p q a m) =
      (Pdeg d ((p + q) + 1)).add
        (qCast (F := Pdeg d) (Int.add_right_comm p 1 q)
          (Pact d (p + 1) q (((loopChainAlg d hd).toCh.d p).fn a) m))
        (qCast (F := Pdeg d) (Int.add_assoc p q 1).symm
          ((Pdeg d (p + (q + 1))).smul (signInt p) (Pact d p (q + 1) a ((Pd d q).fn m)))) := by
  apply pext
  · show signInt (p + q + d + 1) * (a.1 * m.2.1) =
      (qCast (F := Pdeg d) (Int.add_right_comm p 1 q)
          (Pact d (p + 1) q (((loopChainAlg d hd).toCh.d p).fn a) m)).1.1 +
      (qCast (F := Pdeg d) (Int.add_assoc p q 1).symm
          ((Pdeg d (p + (q + 1))).smul (signInt p) (Pact d p (q + 1) a ((Pd d q).fn m)))).1.1
    rw [castP1, castP1]
    show signInt (p + q + d + 1) * (a.1 * m.2.1) =
      0 * m.1.1 + signInt p * (a.1 * (signInt (q + d + 1) * m.2.1))
    have : p + q + d + 1 = p + (q + d + 1) := by omega
    rw [this, sgn_add]; ring
  · show (0 : Rat) =
      (qCast (F := Pdeg d) (Int.add_right_comm p 1 q)
          (Pact d (p + 1) q (((loopChainAlg d hd).toCh.d p).fn a) m)).2.1 +
      (qCast (F := Pdeg d) (Int.add_assoc p q 1).symm
          ((Pdeg d (p + (q + 1))).smul (signInt p) (Pact d p (q + 1) a ((Pd d q).fn m)))).2.1
    rw [castP2, castP2]
    show (0 : Rat) = 0 * m.2.1 + signInt p * (a.1 * 0)
    ring

abbrev Pmod (d : Nat) (hd : 0 < d) : DGMod (loopChainAlg d hd) where
  toCh :=
    { deg := Pdeg d
      d := Pd d
      d_sq := fun q x => pext (mul_zero _) rfl }
  act := Pact d
  act_add_left p q a b m := pext (add_mul _ _ _) (add_mul _ _ _)
  act_add_right p q a m1 m2 := pext (mul_add _ _ _) (mul_add _ _ _)
  act_smul_left p q r a m := pext (mul_assoc _ _ _) (mul_assoc _ _ _)
  act_smul_right p q r a m := pext (mul_left_comm _ _ _) (mul_left_comm _ _ _)
  act_assoc p q r a b m := pext ((castP1 _ _).trans (mul_assoc _ _ _)) ((castP2 _ _).trans (mul_assoc _ _ _))
  one_act q m := pext ((castP1 _ _).trans (one_mul _)) ((castP2 _ _).trans (one_mul _))
  d_act p q a m := Pd_act d hd p q a m


theorem m1_mem (d : Nat) :
    ((-(d : Int) - 1) + d + 1 ≤ 0 ∧ ((-(d : Int) - 1) + d + 1) % (d : Int) = 0) := by
  have : (-(d : Int) - 1) + d + 1 = 0 := by omega
  rw [this]; simp

def e0 (d : Nat) : (Pdeg d 0).Carrier := (⟨1, Or.inl ⟨le_refl 0, Int.zero_emod _⟩⟩, ⟨0, Or.inr rfl⟩)

def e1 (d : Nat) : (Pdeg d (-(d : Int) - 1)).Carrier := (⟨0, Or.inr rfl⟩, ⟨1, Or.inl (m1_mem d)⟩)

section gen
variable {d : Nat} {hd : 0 < d}

theorem castA {i j : Int} (h : i = j) (x : ((loopChainAlg d hd).toCh.deg i).Carrier) :
    (qCast (F := (loopChainAlg d hd).toCh.deg) h x).1 = x.1 := by subst h; rfl

theorem castPm1 {i j : Int} (h : i = j) (x : ((Pmod d hd).toCh.deg i).Carrier) :
    (qCast (F := (Pmod d hd).toCh.deg) h x).1.1 = x.1.1 := by subst h; rfl

theorem castPm2 {i j : Int} (h : i = j) (x : ((Pmod d hd).toCh.deg i).Carrier) :
    (qCast (F := (Pmod d hd).toCh.deg) h x).2.1 = x.2.1 := by subst h; rfl

theorem gm_ext {A : DGAlg} {M N : DGMod A} {n : Int}
    {f g : GradedModMap M N n} (h : ∀ k m, (f.fn k).fn m = (g.fn k).fn m) : f = g := by
  cases f with
  | mk fn1 _ =>
    cases g with
    | mk fn2 _ =>
      congr 1; funext k
      have hk : fn1 k = fn2 k := by
        cases h1 : fn1 k
        cases h2 : fn2 k
        congr 1; funext m
        have hm := h k m
        dsimp only at hm
        rw [h1, h2] at hm
        exact hm
      exact hk

variable (M : DGMod (loopChainAlg d hd)) (n : Int)

def T1 (a : (M.toCh.deg (0 + n)).Carrier) (q : Int) (x : (Pdeg d q).Carrier) :
    (M.toCh.deg (q + n)).Carrier :=
  qCast (show q + (0 + n) = q + n by omega)
    ((M.toCh.deg (q + (0 + n))).smul (signInt (n * q)) (M.act q (0 + n) x.1 a))

def T2 (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) (q : Int) (x : (Pdeg d q).Carrier) :
    (M.toCh.deg (q + n)).Carrier :=
  qCast (show (q + d + 1) + ((-(d : Int) - 1) + n) = q + n by omega)
    ((M.toCh.deg ((q + d + 1) + ((-(d : Int) - 1) + n))).smul (signInt (n * (q + d + 1)))
      (M.act (q + d + 1) ((-(d : Int) - 1) + n) x.2 b))

theorem T1_zero (a : (M.toCh.deg (0 + n)).Carrier) (q : Int) :
    T1 M n a q (Pdeg d q).zero = (M.toCh.deg (q + n)).zero := by
  unfold T1
  rw [show ((Pdeg d q).zero).1 = ((loopChainAlg d hd).toCh.deg q).zero from rfl, act_zero_l,
    (M.toCh.deg _).smul_zero, qc_zero]

theorem T2_zero (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) (q : Int) :
    T2 M n b q (Pdeg d q).zero = (M.toCh.deg (q + n)).zero := by
  unfold T2
  rw [show ((Pdeg d q).zero).2 = ((loopChainAlg d hd).toCh.deg (q + d + 1)).zero from rfl, act_zero_l,
    (M.toCh.deg _).smul_zero, qc_zero]

theorem T1_add (a : (M.toCh.deg (0 + n)).Carrier) (q : Int) (x y : (Pdeg d q).Carrier) :
    T1 M n a q ((Pdeg d q).add x y) = (M.toCh.deg (q + n)).add (T1 M n a q x) (T1 M n a q y) := by
  unfold T1
  rw [show ((Pdeg d q).add x y).1 = ((loopChainAlg d hd).toCh.deg q).add x.1 y.1 from rfl,
    M.act_add_left, (M.toCh.deg _).smul_add, qc_add]

theorem T2_add (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) (q : Int) (x y : (Pdeg d q).Carrier) :
    T2 M n b q ((Pdeg d q).add x y) = (M.toCh.deg (q + n)).add (T2 M n b q x) (T2 M n b q y) := by
  unfold T2
  rw [show ((Pdeg d q).add x y).2 = ((loopChainAlg d hd).toCh.deg (q + d + 1)).add x.2 y.2 from rfl,
    M.act_add_left, (M.toCh.deg _).smul_add, qc_add]

theorem T1_smul (a : (M.toCh.deg (0 + n)).Carrier) (q : Int) (r : Rat) (x : (Pdeg d q).Carrier) :
    T1 M n a q ((Pdeg d q).smul r x) = (M.toCh.deg (q + n)).smul r (T1 M n a q x) := by
  unfold T1
  rw [show ((Pdeg d q).smul r x).1 = ((loopChainAlg d hd).toCh.deg q).smul r x.1 from rfl,
    M.act_smul_left, ← (M.toCh.deg _).mul_smul, Rat.mul_comm (signInt _) r, (M.toCh.deg _).mul_smul,
    qc_smul]

theorem T2_smul (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) (q : Int) (r : Rat) (x : (Pdeg d q).Carrier) :
    T2 M n b q ((Pdeg d q).smul r x) = (M.toCh.deg (q + n)).smul r (T2 M n b q x) := by
  unfold T2
  rw [show ((Pdeg d q).smul r x).2 = ((loopChainAlg d hd).toCh.deg (q + d + 1)).smul r x.2 from rfl,
    M.act_smul_left, ← (M.toCh.deg _).mul_smul, Rat.mul_comm (signInt _) r, (M.toCh.deg _).mul_smul,
    qc_smul]

theorem T1_act (a : (M.toCh.deg (0 + n)).Carrier) (p q : Int)
    (a' : ((loopChainAlg d hd).toCh.deg p).Carrier) (x : (Pdeg d q).Carrier) :
    qCast (Int.add_assoc p q n) (T1 M n a (p + q) ((Pmod d hd).act p q a' x)) =
      (M.toCh.deg (p + (q + n))).smul (signInt (n * p)) (M.act p (q + n) a' (T1 M n a q x)) := by
  unfold T1
  have e : M.act (p + q) (0 + n) ((Pmod d hd).act p q a' x).1 a =
      qCast (Int.add_assoc p q (0 + n)).symm (M.act p (q + (0 + n)) a' (M.act q (0 + n) x.1 a)) :=
    (qc_eq_iff _ _ _).mp (M.act_assoc p q (0 + n) a' x.1 a)
  rw [e, ← qc_smul, qc_trans, qc_trans, ← qc_act M p, M.act_smul_right, qc_smul, qc_smul,
    ← (M.toCh.deg _).mul_smul]
  have hs : signInt (n * (p + q)) = signInt (n * p) * signInt (n * q) := by rw [mul_add, sgn_add]
  rw [hs]

theorem pact_snd (p q : Int) (a' : ((loopChainAlg d hd).toCh.deg p).Carrier) (x : (Pdeg d q).Carrier) :
    ((Pmod d hd).act p q a' x).2 =
      qCast (F := (loopChainAlg d hd).toCh.deg) (show p + (q + d + 1) = p + q + d + 1 by omega)
        ((loopChainAlg d hd).mul p (q + d + 1) a' x.2) := by
  apply Subtype.ext
  rw [castA]
  rfl

theorem T2_act (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) (p q : Int)
    (a' : ((loopChainAlg d hd).toCh.deg p).Carrier) (x : (Pdeg d q).Carrier) :
    qCast (Int.add_assoc p q n) (T2 M n b (p + q) ((Pmod d hd).act p q a' x)) =
      (M.toCh.deg (p + (q + n))).smul (signInt (n * p)) (M.act p (q + n) a' (T2 M n b q x)) := by
  unfold T2
  rw [pact_snd, ← qc_actL M]
  have e : M.act (p + (q + d + 1)) ((-(d : Int) - 1) + n) ((loopChainAlg d hd).mul p (q + d + 1) a' x.2) b =
      qCast (Int.add_assoc p (q + d + 1) ((-(d : Int) - 1) + n)).symm
        (M.act p ((q + d + 1) + ((-(d : Int) - 1) + n)) a' (M.act (q + d + 1) ((-(d : Int) - 1) + n) x.2 b)) :=
    (qc_eq_iff _ _ _).mp (M.act_assoc p (q + d + 1) ((-(d : Int) - 1) + n) a' x.2 b)
  rw [e]
  simp only [qc_trans, ← qc_smul]
  rw [← qc_act M p, M.act_smul_right, qc_smul, qc_smul, ← (M.toCh.deg _).mul_smul]
  have hs : signInt (n * (p + q + d + 1)) = signInt (n * p) * signInt (n * (q + d + 1)) := by
    rw [show n * (p + q + d + 1) = n * p + n * (q + d + 1) by ring, sgn_add]
  rw [hs]

def mkMap (a : (M.toCh.deg (0 + n)).Carrier) (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) :
    GradedModMap (Pmod d hd) M n where
  fn q :=
    { fn := fun x => (M.toCh.deg (q + n)).add (T1 M n a q x) (T2 M n b q x)
      map_zero := by
        show (M.toCh.deg (q + n)).add (T1 M n a q (Pdeg d q).zero) (T2 M n b q (Pdeg d q).zero) = _
        rw [T1_zero, T2_zero, (M.toCh.deg _).add_zero]
      map_add := fun x y => by
        show (M.toCh.deg (q + n)).add (T1 M n a q ((Pdeg d q).add x y)) (T2 M n b q ((Pdeg d q).add x y)) = _
        rw [T1_add, T2_add]
        rw [(M.toCh.deg _).add_assoc, ← (M.toCh.deg _).add_assoc (T1 M n a q y),
          (M.toCh.deg _).add_comm (T1 M n a q y) (T2 M n b q x),
          (M.toCh.deg _).add_assoc (T2 M n b q x), ← (M.toCh.deg _).add_assoc]
      map_smul := fun r x => by
        show (M.toCh.deg (q + n)).add (T1 M n a q ((Pdeg d q).smul r x)) (T2 M n b q ((Pdeg d q).smul r x)) = _
        rw [T1_smul, T2_smul, ← (M.toCh.deg _).smul_add] }
  graded_act p q a' x := by
    show qCast (Int.add_assoc p q n) ((M.toCh.deg ((p + q) + n)).add
      (T1 M n a (p + q) ((Pmod d hd).act p q a' x)) (T2 M n b (p + q) ((Pmod d hd).act p q a' x))) = _
    rw [qc_add, T1_act, T2_act]
    show _ = (M.toCh.deg (p + (q + n))).smul (signInt (n * p))
      (M.act p (q + n) a' ((M.toCh.deg (q + n)).add (T1 M n a q x) (T2 M n b q x)))
    rw [M.act_add_right, (M.toCh.deg _).smul_add]

theorem decompP (q : Int) (x : ((Pmod d hd).toCh.deg q).Carrier) :
    x = ((Pmod d hd).toCh.deg q).add
      (qCast (F := (Pmod d hd).toCh.deg) (Int.add_zero q) ((Pmod d hd).act q 0 x.1 (e0 d)))
      (qCast (F := (Pmod d hd).toCh.deg) (show (q + d + 1) + (-(d : Int) - 1) = q by omega)
        ((Pmod d hd).act (q + d + 1) (-(d : Int) - 1) x.2 (e1 d))) := by
  apply pext
  · show x.1.1 = (qCast (F := (Pmod d hd).toCh.deg) (Int.add_zero q) ((Pmod d hd).act q 0 x.1 (e0 d))).1.1 +
      (qCast (F := (Pmod d hd).toCh.deg) (show (q + d + 1) + (-(d : Int) - 1) = q by omega)
        ((Pmod d hd).act (q + d + 1) (-(d : Int) - 1) x.2 (e1 d))).1.1
    rw [castPm1, castPm1]
    show x.1.1 = x.1.1 * 1 + x.2.1 * 0
    ring
  · show x.2.1 = (qCast (F := (Pmod d hd).toCh.deg) (Int.add_zero q) ((Pmod d hd).act q 0 x.1 (e0 d))).2.1 +
      (qCast (F := (Pmod d hd).toCh.deg) (show (q + d + 1) + (-(d : Int) - 1) = q by omega)
        ((Pmod d hd).act (q + d + 1) (-(d : Int) - 1) x.2 (e1 d))).2.1
    rw [castPm2, castPm2]
    show x.2.1 = x.1.1 * 0 + x.2.1 * 1
    ring

variable {M n}

theorem fn_gen0 (f : GradedModMap (Pmod d hd) M n) (q : Int) (y : ((loopChainAlg d hd).toCh.deg q).Carrier) :
    (f.fn (q + 0)).fn ((Pmod d hd).act q 0 y (e0 d)) =
      qCast (Int.add_assoc q 0 n).symm
        ((M.toCh.deg (q + (0 + n))).smul (signInt (n * q)) (M.act q (0 + n) y ((f.fn 0).fn (e0 d)))) :=
  (qc_eq_iff _ _ _).mp (f.graded_act q 0 y (e0 d))

theorem fn_gen1 (f : GradedModMap (Pmod d hd) M n) (q : Int) (y : ((loopChainAlg d hd).toCh.deg q).Carrier) :
    (f.fn (q + (-(d : Int) - 1))).fn ((Pmod d hd).act q (-(d : Int) - 1) y (e1 d)) =
      qCast (Int.add_assoc q (-(d : Int) - 1) n).symm
        ((M.toCh.deg (q + ((-(d : Int) - 1) + n))).smul (signInt (n * q))
          (M.act q ((-(d : Int) - 1) + n) y ((f.fn (-(d : Int) - 1)).fn (e1 d)))) :=
  (qc_eq_iff _ _ _).mp (f.graded_act q (-(d : Int) - 1) y (e1 d))

theorem ext_gen {f g : GradedModMap (Pmod d hd) M n}
    (h0 : (f.fn 0).fn (e0 d) = (g.fn 0).fn (e0 d))
    (h1 : (f.fn (-(d : Int) - 1)).fn (e1 d) = (g.fn (-(d : Int) - 1)).fn (e1 d)) : f = g := by
  apply gm_ext
  intro k x
  rw [decompP k x, (f.fn k).map_add, (g.fn k).map_add, ← qc_fn f, ← qc_fn f, ← qc_fn g, ← qc_fn g,
    fn_gen0 f, fn_gen1 f, fn_gen0 g, fn_gen1 g, h0, h1]

variable (M n)

theorem mkMap_e0 (a : (M.toCh.deg (0 + n)).Carrier) (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) :
    ((mkMap M n a b).fn 0).fn (e0 d) = a := by
  have h2 : T2 M n b 0 (e0 d) = (M.toCh.deg (0 + n)).zero := by
    unfold T2
    rw [show (e0 d).2 = ((loopChainAlg d hd).toCh.deg (0 + d + 1)).zero from rfl, act_zero_l,
      (M.toCh.deg _).smul_zero, qc_zero]
  have h1 : T1 M n a 0 (e0 d) = a := by
    unfold T1
    rw [show n * 0 = 0 by ring, sgn_zero, (M.toCh.deg _).one_smul,
      show (e0 d).1 = (loopChainAlg d hd).one from rfl]
    exact M.one_act (0 + n) a
  show (M.toCh.deg (0 + n)).add (T1 M n a 0 (e0 d)) (T2 M n b 0 (e0 d)) = a
  rw [h1, h2, (M.toCh.deg _).add_zero]

theorem mkMap_e1 (a : (M.toCh.deg (0 + n)).Carrier) (b : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) :
    ((mkMap M n a b).fn (-(d : Int) - 1)).fn (e1 d) = b := by
  have h1 : T1 M n a (-(d : Int) - 1) (e1 d) = (M.toCh.deg ((-(d : Int) - 1) + n)).zero := by
    unfold T1
    rw [show (e1 d).1 = ((loopChainAlg d hd).toCh.deg (-(d : Int) - 1)).zero from rfl, act_zero_l,
      (M.toCh.deg _).smul_zero, qc_zero]
  have hz : (e1 d).2 = qCast (F := (loopChainAlg d hd).toCh.deg)
      (show (0 : Int) = (-(d : Int) - 1) + d + 1 by omega) (loopChainAlg d hd).one := by
    apply Subtype.ext; rw [castA]; rfl
  have h2 : T2 M n b (-(d : Int) - 1) (e1 d) = b := by
    unfold T2
    rw [hz, ← qc_actL M, show n * ((-(d : Int) - 1) + d + 1) = 0 by ring, sgn_zero,
      (M.toCh.deg _).one_smul, qc_trans]
    have e := (qc_eq_iff _ _ _).mp (M.one_act ((-(d : Int) - 1) + n) b)
    rw [e, qc_trans]
    rfl
  show (M.toCh.deg ((-(d : Int) - 1) + n)).add (T1 M n a _ (e1 d)) (T2 M n b _ (e1 d)) = b
  rw [h1, h2, (M.toCh.deg _).zero_add]

variable {M n}

theorem Dfn (f : GradedModMap (Pmod d hd) M n) (k : Int) (x : ((Pmod d hd).toCh.deg k).Carrier) :
    ((dgHomDiff (Pmod d hd) M n f).fn k).fn x =
      (M.toCh.deg (k + (n + 1))).add
        (qCast (Int.add_assoc k n 1) ((M.toCh.d (k + n)).fn ((f.fn k).fn x)))
        ((M.toCh.deg (k + (n + 1))).neg
          ((M.toCh.deg (k + (n + 1))).smul (signInt n)
            (qCast (show (k + 1) + n = k + (n + 1) by omega)
              ((f.fn (k + 1)).fn (((Pmod d hd).toCh.d k).fn x))))) := rfl

theorem D_e0 (f : GradedModMap (Pmod d hd) M n) :
    ((dgHomDiff (Pmod d hd) M n f).fn 0).fn (e0 d) =
      qCast (Int.add_assoc 0 n 1) ((M.toCh.d (0 + n)).fn ((f.fn 0).fn (e0 d))) := by
  rw [Dfn]
  have hz : ((Pmod d hd).toCh.d 0).fn (e0 d) = ((Pmod d hd).toCh.deg (0 + 1)).zero :=
    pext (mul_zero _) rfl
  rw [hz, (f.fn (0 + 1)).map_zero, qc_zero, (M.toCh.deg _).smul_zero, qv_neg_zero, (M.toCh.deg _).add_zero]

theorem D_e1 (f : GradedModMap (Pmod d hd) M n) :
    ((dgHomDiff (Pmod d hd) M n f).fn (-(d : Int) - 1)).fn (e1 d) =
      (M.toCh.deg ((-(d : Int) - 1) + (n + 1))).add
        (qCast (Int.add_assoc (-(d : Int) - 1) n 1)
          ((M.toCh.d ((-(d : Int) - 1) + n)).fn ((f.fn (-(d : Int) - 1)).fn (e1 d))))
        ((M.toCh.deg ((-(d : Int) - 1) + (n + 1))).neg
          ((M.toCh.deg ((-(d : Int) - 1) + (n + 1))).smul (signInt n)
            (qCast (show -(d : Int) + (0 + n) = (-(d : Int) - 1) + (n + 1) by omega)
              ((M.toCh.deg (-(d : Int) + (0 + n))).smul (signInt (n * -(d : Int)))
                (M.act (-(d : Int)) (0 + n) (loopGen d hd) ((f.fn 0).fn (e0 d))))))) := by
  rw [Dfn]
  have hde : ((Pmod d hd).toCh.d (-(d : Int) - 1)).fn (e1 d) =
      qCast (F := (Pmod d hd).toCh.deg) (show -(d : Int) + 0 = (-(d : Int) - 1) + 1 by omega)
        ((Pmod d hd).act (-(d : Int)) 0 (loopGen d hd) (e0 d)) := by
    apply pext
    · rw [castPm1]
      show signInt ((-(d : Int) - 1) + d + 1) * 1 = 1 * 1
      rw [show (-(d : Int) - 1) + d + 1 = 0 by omega, sgn_zero]
    · rw [castPm2]
      show (0 : Rat) = 1 * 0
      ring
  rw [hde, ← qc_fn f, fn_gen0 f, qc_trans, qc_trans]

end gen


section conc
variable {d : Nat} {hd : 0 < d}

theorem sgn_pm (x : Int) : signInt x = 1 ∨ signInt x = -1 := by
  unfold signInt; split <;> simp

theorem sgn_one : signInt 1 = -1 := by unfold signInt; simp

theorem sgn_sub (x y : Int) : signInt (x - y) = signInt x * signInt y := by
  rw [sub_eq_add_neg, sgn_add, sgn_neg]

theorem le_neg_d (hd : 0 < d) {x : Int} (h1 : x ≤ 0) (h2 : x % (d : Int) = 0) (h3 : x ≠ 0) :
    x ≤ -(d : Int) := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h2
  subst hk
  have hd' : (0 : Int) < d := by exact_mod_cast hd
  rcases lt_trichotomy k 0 with hk | hk | hk
  · nlinarith
  · subst hk; simp at h3
  · nlinarith

theorem memShift (hd : 0 < d) {x y : Int} {v : Rat} (s : Rat) (hxy : y = x + d)
    (hv : (x ≤ 0 ∧ x % (d : Int) = 0) ∨ v = 0) (h0 : x = 0 → v = 0) :
    (y ≤ 0 ∧ y % (d : Int) = 0) ∨ s * v = 0 := by
  rcases hv with ⟨h1, h2⟩ | hv
  · by_cases hx : x = 0
    · right; rw [h0 hx, mul_zero]
    · left
      have := le_neg_d hd h1 h2 hx
      subst hxy
      refine ⟨by omega, ?_⟩
      rw [show x + (d : Int) = x + 1 * (d : Int) by ring, Int.add_mul_emod_self_right]; exact h2
  · right; rw [hv, mul_zero]

-- value lemmas
theorem pv_add1 (j : Int) (x y : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.deg j).add x y).1.1 = x.1.1 + y.1.1 := rfl
theorem pv_add2 (j : Int) (x y : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.deg j).add x y).2.1 = x.2.1 + y.2.1 := rfl
theorem pv_neg1 (j : Int) (x : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.deg j).neg x).1.1 = -x.1.1 := rfl
theorem pv_neg2 (j : Int) (x : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.deg j).neg x).2.1 = -x.2.1 := rfl
theorem pv_smul1 (j : Int) (r : Rat) (x : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.deg j).smul r x).1.1 = r * x.1.1 := rfl
theorem pv_smul2 (j : Int) (r : Rat) (x : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.deg j).smul r x).2.1 = r * x.2.1 := rfl
theorem pv_zero1 (j : Int) : (((Pmod d hd).toCh.deg j).zero).1.1 = 0 := rfl
theorem pv_zero2 (j : Int) : (((Pmod d hd).toCh.deg j).zero).2.1 = 0 := rfl
theorem pv_d1 (j : Int) (x : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.d j).fn x).1.1 = signInt (j + d + 1) * x.2.1 := rfl
theorem pv_d2 (j : Int) (x : ((Pmod d hd).toCh.deg j).Carrier) :
    (((Pmod d hd).toCh.d j).fn x).2.1 = 0 := rfl
theorem pv_act1 (p q : Int) (a : ((loopChainAlg d hd).toCh.deg p).Carrier) (x : ((Pmod d hd).toCh.deg q).Carrier) :
    ((Pmod d hd).act p q a x).1.1 = a.1 * x.1.1 := rfl
theorem pv_act2 (p q : Int) (a : ((loopChainAlg d hd).toCh.deg p).Carrier) (x : ((Pmod d hd).toCh.deg q).Carrier) :
    ((Pmod d hd).act p q a x).2.1 = a.1 * x.2.1 := rfl
theorem lg_val : (loopGen d hd).1 = 1 := rfl

theorem kv_add (j : Int) (x y : ((trivMod d hd).toCh.deg j).Carrier) :
    (((trivMod d hd).toCh.deg j).add x y).1 = x.1 + y.1 := rfl
theorem kv_neg (j : Int) (x : ((trivMod d hd).toCh.deg j).Carrier) :
    (((trivMod d hd).toCh.deg j).neg x).1 = -x.1 := rfl
theorem kv_smul (j : Int) (r : Rat) (x : ((trivMod d hd).toCh.deg j).Carrier) :
    (((trivMod d hd).toCh.deg j).smul r x).1 = r * x.1 := rfl
theorem kv_zero (j : Int) : (((trivMod d hd).toCh.deg j).zero).1 = 0 := rfl
theorem kv_d (j : Int) (x : ((trivMod d hd).toCh.deg j).Carrier) :
    (((trivMod d hd).toCh.d j).fn x).1 = 0 := rfl
theorem kv_act (p q : Int) (a : ((loopChainAlg d hd).toCh.deg p).Carrier) (x : ((trivMod d hd).toCh.deg q).Carrier) :
    ((trivMod d hd).act p q a x).1 = if p = 0 then a.1 * x.1 else 0 := by
  by_cases hp : p = 0
  · subst hp; rfl
  · rw [if_neg hp]
    show ((if h : p = 0 then _ else ⟨0, Or.inr rfl⟩ : ((trivMod d hd).toCh.deg (p + q)).Carrier)).1 = 0
    rw [dif_neg hp]
theorem castK {i j : Int} (h : i = j) (x : ((trivMod d hd).toCh.deg i).Carrier) :
    (qCast (F := (trivMod d hd).toCh.deg) h x).1 = x.1 := by subst h; rfl

theorem dgd (M : DGMod (loopChainAlg d hd)) (n : Int) (f : GradedModMap (Pmod d hd) M n) :
    ((dgHom (loopChainAlg d hd) (Pmod d hd) M).d n).fn f = dgHomDiff (Pmod d hd) M n f := rfl

theorem hz_fn (M : DGMod (loopChainAlg d hd)) (m k : Int) (x : ((Pmod d hd).toCh.deg k).Carrier) :
    (@GradedModMap.fn _ (Pmod d hd) M m (((dgHom (loopChainAlg d hd) (Pmod d hd) M).deg m).zero) k).fn x =
      (M.toCh.deg (k + m)).zero := rfl

theorem Dk_zero (n : Int) (f : GradedModMap (Pmod d hd) (trivMod d hd) n) :
    dgHomDiff (Pmod d hd) (trivMod d hd) n f =
      ((dgHom (loopChainAlg d hd) (Pmod d hd) (trivMod d hd)).deg (n + 1)).zero := by
  apply ext_gen
  · rw [D_e0, hz_fn]; apply Subtype.ext; rw [castK]
  · rw [D_e1, hz_fn]; apply Subtype.ext
    rw [kv_add, kv_neg, kv_smul, castK, castK, kv_smul, kv_act, kv_d,
      if_neg (show -(d : Int) ≠ 0 by omega)]
    ring

end conc

-- The augmentation.
def epsF (d : Nat) (hd : 0 < d) (q : Int) : QLinMap ((Pmod d hd).toCh.deg q) ((trivMod d hd).toCh.deg q) where
  fn x := ⟨if q = 0 then x.1.1 else 0, by by_cases h : q = 0 <;> simp [h]⟩
  map_zero := Subtype.ext (by show (if q = 0 then (0 : Rat) else 0) = 0; split <;> rfl)
  map_add x y := Subtype.ext (by
    show (if q = 0 then x.1.1 + y.1.1 else 0) = (if q = 0 then x.1.1 else 0) + (if q = 0 then y.1.1 else 0)
    split <;> simp)
  map_smul r x := Subtype.ext (by
    show (if q = 0 then r * x.1.1 else 0) = r * (if q = 0 then x.1.1 else 0)
    split <;> simp)

def eps (d : Nat) (hd : 0 < d) : DGModHom (Pmod d hd) (trivMod d hd) where
  toChMap :=
    { f := epsF d hd
      comm_d := fun q x => Subtype.ext (by
        show (0 : Rat) = if q + 1 = 0 then signInt (q + d + 1) * x.2.1 else 0
        split_ifs with h
        · rcases x.2.2 with ⟨h1, _⟩ | h0
          · omega
          · rw [h0, mul_zero]
        · rfl) }
  comm_act p q a m := Subtype.ext (by
    rw [kv_act]
    show (if p + q = 0 then a.1 * m.1.1 else 0) = if p = 0 then a.1 * (if q = 0 then m.1.1 else 0) else 0
    by_cases hp : p = 0
    · subst hp; simp
    · rw [if_neg hp]
      split_ifs with hpq
      · rcases a.2 with ⟨h1, _⟩ | ha
        · rcases m.1.2 with ⟨h3, _⟩ | hm
          · omega
          · rw [hm, mul_zero]
        · rw [ha, zero_mul]
      · rfl)

section conc2
variable {d : Nat} {hd : 0 < d}

theorem cv11 {j : Int} {x y : ((Pmod d hd).toCh.deg j).Carrier} (h : x = y) : x.1.1 = y.1.1 := by
  rw [h]

theorem cv21 {j : Int} {x y : ((Pmod d hd).toCh.deg j).Carrier} (h : x = y) : x.2.1 = y.2.1 := by
  rw [h]

theorem evq {M : DGMod (loopChainAlg d hd)} {m : Int} {F G : GradedModMap (Pmod d hd) M m} (h : F = G)
    (k : Int) (x : ((Pmod d hd).toCh.deg k).Carrier) : (F.fn k).fn x = (G.fn k).fn x := by rw [h]

theorem ev_val (j : Int) (x : ((Pmod d hd).toCh.deg j).Carrier) :
    (((eps d hd).toChMap.f j).fn x).1 = if j = 0 then x.1.1 else 0 := rfl

theorem part1 : IsQuasiIso (eps d hd).toChMap := by
  constructor
  · intro n x hx hb
    obtain ⟨y, hy⟩ := hb
    have hx2 : x.2.1 = 0 := by
      have h := cv11 hx
      rw [pv_d1, pv_zero1 (hd := hd)] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (sgn_ne _)
      · exact h
    have hx1 : n + 1 = 0 → x.1.1 = 0 := by
      intro hn
      have h := congrArg Subtype.val hy
      rw [kv_d, ev_val, if_pos hn] at h
      exact h.symm
    refine ⟨(⟨0, Or.inr rfl⟩, ⟨signInt (n + d + 1) * x.1.1,
      memShift hd _ (by ring) x.1.2 hx1⟩), ?_⟩
    apply pext
    · rw [pv_d1]
      show signInt (n + d + 1) * (signInt (n + d + 1) * x.1.1) = x.1.1
      rw [← mul_assoc, sgn_sq, one_mul]
    · rw [pv_d2, hx2]
  · intro n z _
    refine ⟨(⟨z.1, ?_⟩, ⟨0, Or.inr rfl⟩), ⟨0, Or.inr rfl⟩, ?_, ?_⟩
    · rcases z.2 with h | h
      · left; rw [h]; exact ⟨le_refl 0, Int.zero_emod _⟩
      · right; exact h
    · exact pext (mul_zero _) rfl
    · apply Subtype.ext
      rw [kv_add, ev_val, kv_d]
      show (if n + 1 = 0 then z.1 else 0) + 0 = z.1
      split_ifs with h
      · simp
      · rcases z.2 with h' | h'
        · exact absurd h' h
        · simp [h']


theorem memZ {j : Int} {v : Rat} (h : j = 0 ∨ v = 0) : (j ≤ 0 ∧ j % (d : Int) = 0) ∨ v = 0 := by
  rcases h with h | h
  · left; rw [h]; exact ⟨le_refl 0, Int.zero_emod _⟩
  · right; exact h

theorem memZ2 {j j' : Int} {v : Rat} (s : Rat) (hj : j = 0 → j' = 0) (h : j = 0 ∨ v = 0) :
    (j' ≤ 0 ∧ j' % (d : Int) = 0) ∨ s * v = 0 := by
  rcases h with h | h
  · left; rw [hj h]; exact ⟨le_refl 0, Int.zero_emod _⟩
  · right; rw [h, mul_zero]

theorem Ef_val (n : Int) (f : GradedModMap (Pmod d hd) (Pmod d hd) n) (k : Int)
    (x : ((Pmod d hd).toCh.deg k).Carrier) :
    (@GradedModMap.fn _ (Pmod d hd) (trivMod d hd) n (((dgHomPostComp (Pmod d hd) (eps d hd)).f n).fn f) k).fn x =
      ((eps d hd).toChMap.f (k + n)).fn ((f.fn k).fn x) := rfl

theorem part2a : IsQuasiIso (dgHomPostComp (Pmod d hd) (eps d hd)) := by
  constructor
  · intro n f hf hb
    change GradedModMap (Pmod d hd) (Pmod d hd) (n + 1) at f
    obtain ⟨g, hg⟩ := hb
    change GradedModMap (Pmod d hd) (trivMod d hd) n at g
    rw [dgd, Dk_zero] at hg
    have hE0 := congrArg Subtype.val (evq hg 0 (e0 d))
    rw [hz_fn, Ef_val, kv_zero (hd := hd), ev_val] at hE0
    have hE1 := congrArg Subtype.val (evq hg (-(d : Int) - 1) (e1 d))
    rw [hz_fn, Ef_val, kv_zero (hd := hd), ev_val] at hE1
    have hc0 := cv11 (evq hf 0 (e0 d))
    rw [dgd, D_e0, hz_fn, castPm1, pv_d1, pv_zero1 (hd := hd)] at hc0
    have hc1 := cv11 (evq hf (-(d : Int) - 1) (e1 d))
    rw [dgd, D_e1, hz_fn, pv_add1, pv_neg1, pv_smul1, castPm1, castPm1, pv_smul1, pv_d1, pv_act1,
      lg_val, pv_zero1 (hd := hd)] at hc1
    have hv2 : ((f.fn 0).fn (e0 d)).2.1 = 0 := by
      rcases mul_eq_zero.mp hc0 with h | h
      · exact absurd h (sgn_ne _)
      · exact h
    refine ⟨mkMap (Pmod d hd) n (⟨0, Or.inr rfl⟩, ⟨signInt (0 + n + d + 1) * ((f.fn 0).fn (e0 d)).1.1,
        memShift hd _ (by ring) ((f.fn 0).fn (e0 d)).1.2 (fun h => by rw [if_pos h] at hE0; exact hE0.symm)⟩)
      (⟨0, Or.inr rfl⟩, ⟨signInt ((-(d : Int) - 1) + n + d + 1) * ((f.fn (-(d : Int) - 1)).fn (e1 d)).1.1,
        memShift hd _ (by ring) ((f.fn (-(d : Int) - 1)).fn (e1 d)).1.2
          (fun h => by rw [if_pos h] at hE1; exact hE1.symm)⟩), ?_⟩
    rw [dgd]
    apply ext_gen
    · rw [D_e0, mkMap_e0]
      apply pext
      · rw [castPm1, pv_d1]
        show signInt (0 + n + d + 1) * (signInt (0 + n + d + 1) * ((f.fn 0).fn (e0 d)).1.1) = _
        rw [← mul_assoc, sgn_sq, one_mul]
      · rw [castPm2, pv_d2, hv2]
    · rw [D_e1, mkMap_e0, mkMap_e1]
      apply pext
      · rw [pv_add1, pv_neg1, pv_smul1, castPm1, castPm1, pv_smul1, pv_d1, pv_act1]
        show signInt ((-(d : Int) - 1) + n + d + 1) * (signInt ((-(d : Int) - 1) + n + d + 1) *
          ((f.fn (-(d : Int) - 1)).fn (e1 d)).1.1) +
          -(signInt n * (signInt (n * -(d : Int)) * ((loopGen d hd).1 * 0))) = _
        rw [← mul_assoc, sgn_sq]; ring
      · rw [pv_add2, pv_neg2, pv_smul2, castPm2, castPm2, pv_smul2, pv_d2, pv_act2, lg_val]
        show (0 : Rat) + -(signInt n * (signInt (n * -(d : Int)) *
          (1 * (signInt (0 + n + d + 1) * ((f.fn 0).fn (e0 d)).1.1)))) =
          ((f.fn (-(d : Int) - 1)).fn (e1 d)).2.1
        have q1 : signInt ((-(d : Int) - 1) + (n + 1) + d + 1) = -signInt n := by
          rw [show (-(d : Int) - 1) + (n + 1) + d + 1 = n + 1 by ring, sgn_add, sgn_one]; ring
        have q2 : signInt (n + 1) = -signInt n := by rw [sgn_add, sgn_one]; ring
        have q3 : signInt ((n + 1) * -(d : Int)) = signInt (n * d) * signInt (d : Int) := by
          rw [show (n + 1) * -(d : Int) = -(n * d) - d by ring, sgn_sub, sgn_neg]
        have q4 : signInt (n * -(d : Int)) = signInt (n * d) := by
          rw [show n * -(d : Int) = -(n * d) by ring, sgn_neg]
        have q5 : signInt (0 + n + d + 1) = -(signInt n * signInt (d : Int)) := by
          rw [show (0 : Int) + n + d + 1 = n + d + 1 by ring, sgn_add, sgn_add, sgn_one]; ring
        rw [q1, q2, q3] at hc1
        rw [q4, q5]
        rcases sgn_pm n with h1 | h1 <;> rcases sgn_pm (d : Int) with h2 | h2 <;>
          rcases sgn_pm (n * d) with h3 | h3 <;> simp only [h1, h2, h3] at hc1 ⊢ <;> linarith
  · intro n z _
    change GradedModMap (Pmod d hd) (trivMod d hd) (n + 1) at z
    refine ⟨mkMap (Pmod d hd) (n + 1)
      (⟨((z.fn 0).fn (e0 d)).1, memZ ((z.fn 0).fn (e0 d)).2⟩, ⟨0, Or.inr rfl⟩)
      (⟨((z.fn (-(d : Int) - 1)).fn (e1 d)).1, memZ ((z.fn (-(d : Int) - 1)).fn (e1 d)).2⟩,
       ⟨signInt ((-(d : Int) - 1) + (n + 1) + d + 1) * (signInt (n + 1) * signInt ((n + 1) * -(d : Int))) *
          ((z.fn 0).fn (e0 d)).1,
        memZ2 _ (fun h => by omega) ((z.fn 0).fn (e0 d)).2⟩),
      ((dgHom (loopChainAlg d hd) (Pmod d hd) (trivMod d hd)).deg n).zero, ?_, ?_⟩
    · show ((dgHom _ _ _).d (n + 1)).fn _ = _
      rw [dgd]
      apply ext_gen
      · rw [D_e0, mkMap_e0, hz_fn]
        apply pext
        · rw [castPm1, pv_d1, pv_zero1 (hd := hd)]; exact mul_zero _
        · rw [castPm2, pv_d2, pv_zero2 (hd := hd)]
      · rw [D_e1, mkMap_e0, mkMap_e1, hz_fn]
        apply pext
        · rw [pv_add1, pv_neg1, pv_smul1, castPm1, castPm1, pv_smul1, pv_d1, pv_act1, lg_val, pv_zero1 (hd := hd)]
          show signInt ((-(d : Int) - 1) + (n + 1) + d + 1) * (signInt ((-(d : Int) - 1) + (n + 1) + d + 1) *
            (signInt (n + 1) * signInt ((n + 1) * -(d : Int))) * ((z.fn 0).fn (e0 d)).1) +
            -(signInt (n + 1) * (signInt ((n + 1) * -(d : Int)) * (1 * ((z.fn 0).fn (e0 d)).1))) = 0
          have hs := sgn_sq ((-(d : Int) - 1) + (n + 1) + d + 1)
          linear_combination (signInt (n + 1) * signInt ((n + 1) * -(d : Int)) * ((z.fn 0).fn (e0 d)).1) * hs
        · rw [pv_add2, pv_neg2, pv_smul2, castPm2, castPm2, pv_smul2, pv_d2, pv_act2, pv_zero2 (hd := hd)]
          show (0 : Rat) + -(signInt (n + 1) * (signInt ((n + 1) * -(d : Int)) * ((loopGen d hd).1 * 0))) = 0
          ring
    · rw [((dgHom (loopChainAlg d hd) (Pmod d hd) (trivMod d hd)).d n).map_zero,
        ((dgHom (loopChainAlg d hd) (Pmod d hd) (trivMod d hd)).deg (n + 1)).add_zero]
      apply ext_gen
      · rw [Ef_val, mkMap_e0]; apply Subtype.ext; rw [ev_val]
        show (if 0 + (n + 1) = 0 then ((z.fn 0).fn (e0 d)).1 else 0) = _
        split_ifs with h
        · rfl
        · rcases ((z.fn 0).fn (e0 d)).2 with h' | h'
          · exact absurd h' h
          · exact h'.symm
      · rw [Ef_val, mkMap_e1]; apply Subtype.ext; rw [ev_val]
        show (if (-(d : Int) - 1) + (n + 1) = 0 then ((z.fn (-(d : Int) - 1)).fn (e1 d)).1 else 0) = _
        split_ifs with h
        · rfl
        · rcases ((z.fn (-(d : Int) - 1)).fn (e1 d)).2 with h' | h'
          · exact absurd h' h
          · exact h'.symm

theorem memPhi {n : Int} {v0 v1 : Rat} (h0 : 0 + n = 0 ∨ v0 = 0) (h1 : (-(d : Int) - 1) + n = 0 ∨ v1 = 0) :
    (n = 0 ∨ n = (d : Int) + 1) ∨ v0 + v1 = 0 := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · omega
  · left; left; omega
  · left; right; omega
  · right; rw [h0, h1]; ring

end conc2

def ev0 {d : Nat} {hd : 0 < d} {n : Int} (g : GradedModMap (Pmod d hd) (trivMod d hd) n) : Rat :=
  ((g.fn 0).fn (e0 d)).1

def ev1 {d : Nat} {hd : 0 < d} {n : Int} (g : GradedModMap (Pmod d hd) (trivMod d hd) n) : Rat :=
  ((g.fn (-(d : Int) - 1)).fn (e1 d)).1

theorem Phi_dz {d : Nat} {hd : 0 < d} (n : Int) (g : GradedModMap (Pmod d hd) (trivMod d hd) n) :
    ev0 (n := n + 1) (dgHomDiff (Pmod d hd) (trivMod d hd) n g) +
      ev1 (n := n + 1) (dgHomDiff (Pmod d hd) (trivMod d hd) n g) = 0 := by
  rw [Dk_zero]
  show (0 : Rat) + 0 = 0
  ring

def Phi (d : Nat) (hd : 0 < d) :
    ChMap (dgHom (loopChainAlg d hd) (Pmod d hd) (trivMod d hd)) (sphereCochainAlg d).toCh where
  f n :=
    { fn := fun g => ⟨ev0 (n := n) g + ev1 (n := n) g,
        memPhi ((@GradedModMap.fn _ (Pmod d hd) (trivMod d hd) n g 0).fn (e0 d)).2
          ((@GradedModMap.fn _ (Pmod d hd) (trivMod d hd) n g (-(d : Int) - 1)).fn (e1 d)).2⟩
      map_zero := Subtype.ext (by show (0 : Rat) + 0 = 0; ring)
      map_add := fun f g => Subtype.ext (by
        show ev0 (n := n) f + ev0 (n := n) g + (ev1 (n := n) f + ev1 (n := n) g) =
          ev0 (n := n) f + ev1 (n := n) f + (ev0 (n := n) g + ev1 (n := n) g)
        ring)
      map_smul := fun r f => Subtype.ext (by
        show r * ev0 (n := n) f + r * ev1 (n := n) f = r * (ev0 (n := n) f + ev1 (n := n) f)
        ring) }
  comm_d n g := Subtype.ext (by
    show (0 : Rat) = ev0 (n := n + 1) (dgHomDiff (Pmod d hd) (trivMod d hd) n g) +
      ev1 (n := n + 1) (dgHomDiff (Pmod d hd) (trivMod d hd) n g)
    exact (Phi_dz n g).symm)

theorem memL {d : Nat} {p q : Int} {a b : Rat} (ha : (p ≤ 0 ∧ p % (d : Int) = 0) ∨ a = 0)
    (hb : q % (d : Int) = 0 ∨ b = 0) : (p + q) % (d : Int) = 0 ∨ a * b = 0 := by
  rcases ha with ⟨_, h2⟩ | ha
  · rcases hb with hb | hb
    · left; rw [Int.add_emod, h2, hb]; simp
    · right; rw [hb, mul_zero]
  · right; rw [ha, zero_mul]

theorem castLam {d : Nat} {i j : Int} (h : i = j) (x : (subQVec (i % (d : Int) = 0)).Carrier) :
    (qCast (F := fun n => subQVec (n % (d : Int) = 0)) h x).1 = x.1 := by subst h; rfl

theorem Ld_act (d : Nat) (hd : 0 < d) (p q : Int) (a : ((loopChainAlg d hd).toCh.deg p).Carrier)
    (m : (subQVec (q % (d : Int) = 0)).Carrier) :
    (⟨0, Or.inr rfl⟩ : (subQVec ((p + q + 1) % (d : Int) = 0)).Carrier) =
      (subQVec ((p + q + 1) % (d : Int) = 0)).add
        (qCast (F := fun n => subQVec (n % (d : Int) = 0)) (Int.add_right_comm p 1 q)
          (⟨(((loopChainAlg d hd).toCh.d p).fn a).1 * m.1, memL (((loopChainAlg d hd).toCh.d p).fn a).2 m.2⟩ :
            (subQVec ((p + 1 + q) % (d : Int) = 0)).Carrier))
        (qCast (F := fun n => subQVec (n % (d : Int) = 0)) (Int.add_assoc p q 1).symm
          ((subQVec ((p + (q + 1)) % (d : Int) = 0)).smul (signInt p)
            (⟨a.1 * 0, memL a.2 (Or.inr rfl)⟩ : (subQVec ((p + (q + 1)) % (d : Int) = 0)).Carrier))) := by
  apply Subtype.ext
  show (0 : Rat) = (qCast (F := fun n => subQVec (n % (d : Int) = 0)) _ _).1 +
    (qCast (F := fun n => subQVec (n % (d : Int) = 0)) _ _).1
  rw [castLam, castLam]
  show (0 : Rat) = 0 * m.1 + signInt p * (a.1 * 0)
  ring

abbrev Lmod (d : Nat) (hd : 0 < d) : DGMod (loopChainAlg d hd) where
  toCh :=
    { deg := fun n => subQVec (n % (d : Int) = 0)
      d := fun _ =>
        { fn := fun _ => ⟨0, Or.inr rfl⟩
          map_zero := rfl
          map_add := fun _ _ => Subtype.ext (add_zero (0 : Rat)).symm
          map_smul := fun r _ => Subtype.ext (mul_zero r).symm }
      d_sq := fun _ _ => rfl }
  act p q a m := ⟨a.1 * m.1, memL a.2 m.2⟩
  act_add_left _ _ a b m := Subtype.ext (add_mul a.1 b.1 m.1)
  act_add_right _ _ a m1 m2 := Subtype.ext (mul_add a.1 m1.1 m2.1)
  act_smul_left _ _ r a m := Subtype.ext (mul_assoc r a.1 m.1)
  act_smul_right _ _ r a m := Subtype.ext (mul_left_comm a.1 r m.1)
  act_assoc p q r a b m := Subtype.ext ((castLam _ _).trans (mul_assoc _ _ _))
  one_act q m := Subtype.ext ((castLam _ _).trans (one_mul _))
  d_act p q a m := Ld_act d hd p q a m

section conc3
variable {d : Nat} {hd : 0 < d}

theorem Phi_val (n : Int) (g : GradedModMap (Pmod d hd) (trivMod d hd) n) :
    (((Phi d hd).f n).fn g).1 = ev0 (n := n) g + ev1 (n := n) g := rfl

theorem part2b : IsQuasiIso (Phi d hd) := by
  constructor
  · intro n f _ hb
    change GradedModMap (Pmod d hd) (trivMod d hd) (n + 1) at f
    obtain ⟨y, hy⟩ := hb
    have h := congrArg Subtype.val hy
    rw [Phi_val] at h
    change (0 : Rat) = ((f.fn 0).fn (e0 d)).1 + ((f.fn (-(d : Int) - 1)).fn (e1 d)).1 at h
    have h0 := ((f.fn 0).fn (e0 d)).2
    have h1 := ((f.fn (-(d : Int) - 1)).fn (e1 d)).2
    have hv0 : ((f.fn 0).fn (e0 d)).1 = 0 := by
      rcases h0 with h0 | h0
      · rcases h1 with h1 | h1
        · omega
        · rw [h1] at h; linarith
      · exact h0
    have hv1 : ((f.fn (-(d : Int) - 1)).fn (e1 d)).1 = 0 := by rw [hv0] at h; linarith
    have hfz : f = ((dgHom (loopChainAlg d hd) (Pmod d hd) (trivMod d hd)).deg (n + 1)).zero := by
      apply ext_gen
      · rw [hz_fn]; exact Subtype.ext hv0
      · rw [hz_fn]; exact Subtype.ext hv1
    exact ⟨((dgHom (loopChainAlg d hd) (Pmod d hd) (trivMod d hd)).deg n).zero,
      (Dk_zero n _).trans hfz.symm⟩
  · intro n z _
    refine ⟨mkMap (trivMod d hd) (n + 1)
        ⟨if 0 + (n + 1) = 0 then z.1 else 0, by split_ifs with h; exact Or.inl h; exact Or.inr rfl⟩
        ⟨if (-(d : Int) - 1) + (n + 1) = 0 then z.1 else 0, by
          split_ifs with h; exact Or.inl h; exact Or.inr rfl⟩,
      ⟨0, Or.inr rfl⟩, ?_, ?_⟩
    · show ((dgHom _ _ _).d (n + 1)).fn _ = _
      rw [dgd, Dk_zero]
    · apply Subtype.ext
      show (((Phi d hd).f (n + 1)).fn _).1 + 0 = z.1
      rw [Phi_val]; unfold ev0 ev1; rw [mkMap_e0, mkMap_e1]
      show (if 0 + (n + 1) = 0 then z.1 else 0) + (if (-(d : Int) - 1) + (n + 1) = 0 then z.1 else 0) + 0 = z.1
      rcases z.2 with (h | h) | h
      · rw [if_pos (by omega), if_neg (by omega)]; ring
      · rw [if_neg (by omega), if_pos (by omega)]; ring
      · rw [h]; split_ifs <;> ring

theorem inj (M : DGMod (loopChainAlg d hd))
    (hac : IsAcyclic (dgHom (loopChainAlg d hd) (Pmod d hd) M)) (j : Int)
    (x : (M.toCh.deg (j + 1)).Carrier) (hx : IsCocycle M.toCh (j + 1) x)
    (y : (M.toCh.deg (-(d : Int) + j)).Carrier)
    (hy : (M.toCh.d (-(d : Int) + j)).fn y =
      qCast (show -(d : Int) + (j + 1) = (-(d : Int) + j) + 1 by omega)
        (M.act (-(d : Int)) (j + 1) (loopGen d hd) x)) :
    IsCoboundary M.toCh j x := by
  have hx' : (M.toCh.d (j + 1)).fn x = (M.toCh.deg (j + 1 + 1)).zero := hx
  have hf : IsCocycle (dgHom (loopChainAlg d hd) (Pmod d hd) M) (j + 1)
      (mkMap M (j + 1) (qCast (show j + 1 = 0 + (j + 1) by omega) x)
        ((M.toCh.deg _).smul (signInt (j + 1) * signInt ((j + 1) * -(d : Int)))
          (qCast (show -(d : Int) + j = (-(d : Int) - 1) + (j + 1) by omega) y))) := by
    show ((dgHom _ _ _).d (j + 1)).fn _ = _
    rw [dgd]
    apply ext_gen
    · rw [D_e0, mkMap_e0, hz_fn, ← qc_d, qc_trans, hx', qc_zero]
    · rw [D_e1, mkMap_e0, mkMap_e1, hz_fn, (M.toCh.d _).map_smul, ← qc_d, hy, ← qc_act M]
      simp only [qc_smul, qc_trans]
      rw [qv_neg_eq_smul, ← (M.toCh.deg _).mul_smul, ← (M.toCh.deg _).mul_smul, ← (M.toCh.deg _).add_smul]
      have hK : ∀ (V : QVec) (r : Rat) (z : V.Carrier), r = 0 → V.smul r z = V.zero :=
        fun V r z h => by rw [h, V.zero_smul]
      apply hK
      ring
  obtain ⟨g, hg⟩ := hac j _ hf
  change GradedModMap (Pmod d hd) M j at g
  have h := evq hg 0 (e0 d)
  rw [dgd, D_e0, mkMap_e0] at h
  refine ⟨qCast (Int.zero_add j) ((g.fn 0).fn (e0 d)), ?_⟩
  rw [← qc_d, (qc_eq_iff _ _ _).mp h, qc_trans, qc_trans]
  rfl

theorem part3a (M : DGMod (loopChainAlg d hd)) (hbb : IsBoundedBelow M.toCh)
    (hac : IsAcyclic (dgHom (loopChainAlg d hd) (Pmod d hd) M)) : IsAcyclic M.toCh := by
  obtain ⟨N0, hN⟩ := hbb
  have key : ∀ K : Nat, ∀ (j : Int) (x : (M.toCh.deg (j + 1)).Carrier), IsCocycle M.toCh (j + 1) x →
      j + 1 - (K : Int) * d < N0 → IsCoboundary M.toCh j x := by
    intro K
    induction K with
    | zero => intro j x hx hj; exact hN j (by simpa using hj) x hx
    | succ K ih =>
      intro j x hx hj
      have hx' : (M.toCh.d (j + 1)).fn x = (M.toCh.deg (j + 1 + 1)).zero := hx
      have hc : IsCocycle M.toCh ((-(d : Int) + j) + 1)
          (qCast (show -(d : Int) + (j + 1) = (-(d : Int) + j) + 1 by omega)
            (M.act (-(d : Int)) (j + 1) (loopGen d hd) x)) := by
        show (M.toCh.d _).fn _ = _
        rw [← qc_d, M.d_act,
          show ((loopChainAlg d hd).toCh.d (-(d : Int))).fn (loopGen d hd) =
            ((loopChainAlg d hd).toCh.deg (-(d : Int) + 1)).zero from rfl,
          act_zero_l, hx', act_zero_r, (M.toCh.deg _).smul_zero, qc_zero, qc_zero,
          (M.toCh.deg _).add_zero, qc_zero]
      obtain ⟨y, hy⟩ := ih (-(d : Int) + j) _ hc (by push_cast at hj ⊢; linarith)
      exact inj M hac j x hx y hy
  intro n x hx
  refine key (n + 1 - N0 + 1).toNat n x hx ?_
  have h1 : ((n + 1 - N0 + 1).toNat : Int) ≥ n + 1 - N0 + 1 := Int.self_le_toNat _
  have h2 : (((n + 1 - N0 + 1).toNat : Int)) * (d : Int) ≥ ((n + 1 - N0 + 1).toNat : Int) := by
    have : (1 : Int) ≤ d := by exact_mod_cast hd
    nlinarith [Int.natCast_nonneg ((n + 1 - N0 + 1).toNat)]
  linarith

theorem part3b (M : DGMod (loopChainAlg d hd)) (hb : IsBounded M.toCh) :
    ∃ K : Nat, ∀ (n : Int) (x : (M.toCh.deg n).Carrier),
      IsCocycle M.toCh n x →
      IsCoboundary M.toCh (-(K : Int) * (d : Int) + n - 1)
        (qCast (show -(K : Int) * (d : Int) + n = (-(K : Int) * (d : Int) + n - 1) + 1 by omega)
          (M.act (-(K : Int) * (d : Int)) n (loopGenPow d hd K) x)) := by
  obtain ⟨N0, N1, hB⟩ := hb
  refine ⟨(N1 - N0 + 1).toNat, fun n x hx => ?_⟩
  have hx' : (M.toCh.d n).fn x = (M.toCh.deg (n + 1)).zero := hx
  have h1 : ((N1 - N0 + 1).toNat : Int) ≥ N1 - N0 + 1 := Int.self_le_toNat _
  have h2 : ((N1 - N0 + 1).toNat : Int) * (d : Int) ≥ ((N1 - N0 + 1).toNat : Int) := by
    have : (1 : Int) ≤ d := by exact_mod_cast hd
    nlinarith [Int.natCast_nonneg ((N1 - N0 + 1).toNat)]
  by_cases hn : n ≤ N1
  · apply hB (-((N1 - N0 + 1).toNat : Int) * (d : Int) + n - 1) (Or.inl (by linarith))
    show (M.toCh.d _).fn _ = _
    rw [← qc_d, M.d_act,
      show ((loopChainAlg d hd).toCh.d (-((N1 - N0 + 1).toNat : Int) * (d : Int))).fn
          (loopGenPow d hd (N1 - N0 + 1).toNat) =
        ((loopChainAlg d hd).toCh.deg (-((N1 - N0 + 1).toNat : Int) * (d : Int) + 1)).zero from rfl,
      act_zero_l, hx', act_zero_r, (M.toCh.deg _).smul_zero, qc_zero, qc_zero,
      (M.toCh.deg _).add_zero, qc_zero]
  · obtain ⟨y, hy⟩ := hB (n - 1) (Or.inr (by omega)) (qCast (show n = n - 1 + 1 by omega) x)
      (by show (M.toCh.d _).fn _ = _; rw [← qc_d, hx', qc_zero])
    refine ⟨qCast (show -((N1 - N0 + 1).toNat : Int) * (d : Int) + (n - 1) =
        -((N1 - N0 + 1).toNat : Int) * (d : Int) + n - 1 by ring)
      ((M.toCh.deg _).smul (signInt (-((N1 - N0 + 1).toNat : Int) * (d : Int)))
        (M.act (-((N1 - N0 + 1).toNat : Int) * (d : Int)) (n - 1) (loopGenPow d hd (N1 - N0 + 1).toNat) y)), ?_⟩
    rw [← qc_d, (M.toCh.d _).map_smul, M.d_act,
      show ((loopChainAlg d hd).toCh.d (-((N1 - N0 + 1).toNat : Int) * (d : Int))).fn
          (loopGenPow d hd (N1 - N0 + 1).toNat) =
        ((loopChainAlg d hd).toCh.deg (-((N1 - N0 + 1).toNat : Int) * (d : Int) + 1)).zero from rfl,
      act_zero_l, qc_zero, (M.toCh.deg _).zero_add, hy, ← qc_act M]
    simp only [qc_smul, qc_trans]
    rw [← (M.toCh.deg _).mul_smul, sgn_sq, (M.toCh.deg _).one_smul]

theorem castL {i j : Int} (h : i = j) (x : ((Lmod d hd).toCh.deg i).Carrier) :
    (qCast (F := (Lmod d hd).toCh.deg) h x).1 = x.1 := by subst h; rfl
theorem lv_add (j : Int) (x y : ((Lmod d hd).toCh.deg j).Carrier) :
    (((Lmod d hd).toCh.deg j).add x y).1 = x.1 + y.1 := rfl
theorem lv_neg (j : Int) (x : ((Lmod d hd).toCh.deg j).Carrier) :
    (((Lmod d hd).toCh.deg j).neg x).1 = -x.1 := rfl
theorem lv_smul (j : Int) (r : Rat) (x : ((Lmod d hd).toCh.deg j).Carrier) :
    (((Lmod d hd).toCh.deg j).smul r x).1 = r * x.1 := rfl
theorem lv_zero (j : Int) : (((Lmod d hd).toCh.deg j).zero).1 = 0 := rfl
theorem lv_d (j : Int) (x : ((Lmod d hd).toCh.deg j).Carrier) :
    (((Lmod d hd).toCh.d j).fn x).1 = 0 := rfl
theorem lv_act (p q : Int) (a : ((loopChainAlg d hd).toCh.deg p).Carrier) (x : ((Lmod d hd).toCh.deg q).Carrier) :
    ((Lmod d hd).act p q a x).1 = a.1 * x.1 := rfl

theorem part4a : ¬ IsAcyclic (Lmod d hd).toCh := by
  intro h
  obtain ⟨y, hy⟩ := h (-1) ⟨1, Or.inl (by norm_num)⟩ rfl
  have h2 : (0 : Rat) = 1 := congrArg Subtype.val hy
  norm_num at h2

theorem part4b : ∀ (n : Int), ∃ v : ((Lmod d hd).toCh.deg n).Carrier,
    ∀ x : ((Lmod d hd).toCh.deg n).Carrier, ∃ r : Rat, x = ((Lmod d hd).toCh.deg n).smul r v := by
  intro n
  by_cases h : n % (d : Int) = 0
  · refine ⟨⟨1, Or.inl h⟩, fun x => ⟨x.1, Subtype.ext ?_⟩⟩
    show x.1 = x.1 * 1; ring
  · refine ⟨⟨0, Or.inr rfl⟩, fun x => ⟨0, Subtype.ext ?_⟩⟩
    show x.1 = 0 * 0
    rcases x.2 with h' | h'
    · exact absurd h' h
    · rw [h']; ring

theorem part4c : IsAcyclic (dgHom (loopChainAlg d hd) (Pmod d hd) (Lmod d hd)) := by
  intro n f hf
  change GradedModMap (Pmod d hd) (Lmod d hd) (n + 1) at f
  have h1 := congrArg Subtype.val (evq hf (-(d : Int) - 1) (e1 d))
  rw [dgd, D_e1, hz_fn, lv_add, lv_neg, lv_smul, castL, castL, lv_smul, lv_d, lv_act, lg_val] at h1
  have hv0 : ((f.fn 0).fn (e0 d)).1 = 0 := by
    have hs1 := sgn_ne (n + 1)
    have hs2 := sgn_ne ((n + 1) * -(d : Int))
    have h3 : signInt (n + 1) * signInt ((n + 1) * -(d : Int)) * ((f.fn 0).fn (e0 d)).1 = 0 := by
      linarith
    rcases mul_eq_zero.mp h3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hs1
      · exact absurd h hs2
    · exact h
  refine ⟨mkMap (Lmod d hd) n
    ⟨-(signInt n * signInt (n * -(d : Int))) * ((f.fn (-(d : Int) - 1)).fn (e1 d)).1, ?_⟩
    ⟨0, Or.inr rfl⟩, ?_⟩
  · rcases ((f.fn (-(d : Int) - 1)).fn (e1 d)).2 with h | h
    · left
      rw [show (0 : Int) + n = ((-(d : Int) - 1) + (n + 1)) + 1 * (d : Int) by ring,
        Int.add_mul_emod_self_right]
      exact h
    · right; rw [h, mul_zero]
  · rw [dgd]
    apply ext_gen
    · rw [D_e0, mkMap_e0]; apply Subtype.ext; rw [castL, lv_d]; exact hv0.symm
    · rw [D_e1, mkMap_e0, mkMap_e1]; apply Subtype.ext
      rw [lv_add, lv_neg, lv_smul, castL, castL, lv_smul, lv_d, lv_act, lg_val]
      show (0 : Rat) + -(signInt n * (signInt (n * -(d : Int)) *
        (1 * (-(signInt n * signInt (n * -(d : Int))) * ((f.fn (-(d : Int) - 1)).fn (e1 d)).1)))) = _
      have a1 := sgn_sq n
      have a2 := sgn_sq (n * -(d : Int))
      linear_combination (signInt (n * -(d : Int)) * signInt (n * -(d : Int)) *
        ((f.fn (-(d : Int) - 1)).fn (e1 d)).1) * a1 + ((f.fn (-(d : Int) - 1)).fn (e1 d)).1 * a2

theorem part4d : ∀ (n : Int) (y : ((Lmod d hd).toCh.deg (-(d : Int) + n)).Carrier),
    ∃ x : ((Lmod d hd).toCh.deg n).Carrier, (Lmod d hd).act (-(d : Int)) n (loopGen d hd) x = y ∧
      ∀ x' : ((Lmod d hd).toCh.deg n).Carrier,
        (Lmod d hd).act (-(d : Int)) n (loopGen d hd) x' = y → x' = x := by
  intro n y
  have hm : n % (d : Int) = 0 ∨ y.1 = 0 := by
    rcases y.2 with h | h
    · left
      rw [show n = (-(d : Int) + n) + 1 * (d : Int) by ring, Int.add_mul_emod_self_right]
      exact h
    · right; exact h
  refine ⟨⟨y.1, hm⟩, Subtype.ext (one_mul _), fun x' hx' => Subtype.ext ?_⟩
  have h2 : 1 * x'.1 = y.1 := congrArg Subtype.val hx'
  rw [one_mul] at h2
  exact h2

end conc3

end OMA.P_mo_153344

theorem OMA.solution : type_of% @OMA.S_mo_153344.main := by
  intro d hd
  exact ⟨OMA.P_mo_153344.Pmod d hd, OMA.P_mo_153344.eps d hd, OMA.P_mo_153344.Phi d hd,
    OMA.P_mo_153344.Lmod d hd, OMA.P_mo_153344.part1, OMA.P_mo_153344.part2a,
    OMA.P_mo_153344.part2b, fun M h1 h2 => OMA.P_mo_153344.part3a M h1 h2,
    fun M h => OMA.P_mo_153344.part3b M h, OMA.P_mo_153344.part4a, fun _ _ => rfl,
    OMA.P_mo_153344.part4b, OMA.P_mo_153344.part4c, OMA.P_mo_153344.part4d⟩
