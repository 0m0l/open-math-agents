import OMAStatements.S_mo_302384
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_302384

namespace OMA.P_mo_302384

/-! ### A Mathlib commutative ring structure on every `CommRingData` -/

abbrev crOf (R : CommRingData) : CommRing R.El :=
  @CommRing.ofMinimalAxioms R.El ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
    R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm R.one_mul R.left_distrib

instance iCR (R : CommRingData) : CommRing R.El := crOf R

theorem aE (R : CommRingData) (a b : R.El) : R.add a b = a + b := rfl
theorem mE (R : CommRingData) (a b : R.El) : R.mul a b = a * b := rfl
theorem nE (R : CommRingData) (a : R.El) : R.neg a = -a := rfl
theorem zE (R : CommRingData) : R.zero = 0 := rfl
theorem oE (R : CommRingData) : R.one = 1 := rfl

section homs
variable {R S : CommRingData} (f : RingHomData R S)
theorem fA (a b : R.El) : f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
theorem fM (a b : R.El) : f.toFun (a * b) = f.toFun a * f.toFun b := f.map_mul a b
theorem fZ : f.toFun 0 = 0 := f.map_zero
theorem fO : f.toFun 1 = 1 := f.map_one
theorem unitImg (u : RingUnit R) : S.mul (f.toFun u.val) (f.toFun u.inv) = S.one := by
  rw [← f.map_mul, u.mul_inv, f.map_one]
end homs

theorem nzd_of_inv (R : CommRingData) (a b : R.El) (h : R.mul b a = R.one) :
    IsNonZeroDivisor R a := by
  intro x y hxy
  simp only [mE, oE] at h hxy
  linear_combination b * hxy - (x - y) * h

/-! ### The quadratic algebra `R[t]/(t² - E)` -/

def qx (R : CommRingData) (E : R.El) : CommRingData where
  El := R.El × R.El
  zero := (0, 0)
  one := (1, 0)
  add p q := (p.1 + q.1, p.2 + q.2)
  neg p := (-p.1, -p.2)
  mul p q := (p.1 * q.1 + E * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)
  add_assoc a b c := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)
  add_comm a b := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)
  zero_add a := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)
  add_left_neg a := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)
  mul_assoc a b c := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)
  mul_comm a b := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)
  one_mul a := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)
  left_distrib a b c := Prod.ext (by (try dsimp only); ring) (by (try dsimp only); ring)

def qinc (R : CommRingData) (E : R.El) : RingHomData R (qx R E) where
  toFun a := (a, 0)
  map_zero := rfl
  map_one := rfl
  map_add a b := Prod.ext rfl (by dsimp only [qx]; ring)
  map_mul a b := Prod.ext (by dsimp only [qx]; simp only [mE]; ring) (by dsimp only [qx]; ring)

def qhom {R S : CommRingData} (f : RingHomData R S) (E : R.El) (E' : S.El) (c : S.El)
    (h : f.toFun E = c * c * E') : RingHomData (qx R E) (qx S E') where
  toFun p := (f.toFun p.1, f.toFun p.2 * c)
  map_zero := Prod.ext (by dsimp only [qx]; rw [fZ]) (by dsimp only [qx]; rw [fZ]; ring)
  map_one := Prod.ext (by dsimp only [qx]; rw [fO]) (by dsimp only [qx]; rw [fZ]; ring)
  map_add a b := Prod.ext (by dsimp only [qx]; rw [fA]) (by dsimp only [qx]; rw [fA]; ring)
  map_mul a b := Prod.ext (by dsimp only [qx]; simp only [fA, fM, h]; ring)
    (by dsimp only [qx]; simp only [fA, fM]; ring)

def qtau (R : CommRingData) (E : R.El) : RingHomData (qx R E) (qx R E) where
  toFun p := (p.1, -p.2)
  map_zero := Prod.ext rfl (by dsimp only [qx]; ring)
  map_one := Prod.ext rfl (by dsimp only [qx]; ring)
  map_add a b := Prod.ext rfl (by dsimp only [qx]; ring)
  map_mul a b := Prod.ext (by dsimp only [qx]; ring) (by dsimp only [qx]; ring)

/-- Data from which a simply ramified double cover is built. -/
structure QData (U : CechCover) where
  e : ∀ i, (U.R i).El
  g : ∀ i j, RingUnit (U.R2 i j)
  inv2 : ∀ i, (U.R i).El
  two_inv2 : ∀ i, (U.R i).mul ((U.R i).add (U.R i).one (U.R i).one) (inv2 i) = (U.R i).one
  e_nzd : ∀ i, IsNonZeroDivisor (U.R i) (e i)
  e_nzd3 : ∀ i j k, IsNonZeroDivisor (U.R3 i j k) ((U.res13 i j k).toFun ((U.resR i k).toFun (e k)))
  coc : ∀ i j k, (U.R3 i j k).mul ((U.res12 i j k).toFun (g i j).val)
    ((U.res23 i j k).toFun (g j k).val) = (U.res13 i j k).toFun (g i k).val
  glue : ∀ i j, (U.resL i j).toFun (e i) = (g i j).val * (g i j).val * (U.resR i j).toFun (e j)

theorem h12 (U : CechCover) (Q : QData U) (i j k : U.Idx) :
    (U.res12 i j k).toFun ((U.resR i j).toFun (Q.e j)) =
      (U.res23 i j k).toFun (Q.g j k).val * (U.res23 i j k).toFun (Q.g j k).val *
        (U.res13 i j k).toFun ((U.resR i k).toFun (Q.e k)) := by
  rw [U.compatM, Q.glue j k, fM, fM, U.compatR]

theorem h23 (U : CechCover) (Q : QData U) (i j k : U.Idx) :
    (U.res23 i j k).toFun ((U.resR j k).toFun (Q.e k)) =
      1 * 1 * (U.res13 i j k).toFun ((U.resR i k).toFun (Q.e k)) := by
  rw [U.compatR]; ring

def mkDC (U : CechCover) (Q : QData U) : DoubleCover U where
  S i := qx (U.R i) (Q.e i)
  S2 i j := qx (U.R2 i j) ((U.resR i j).toFun (Q.e j))
  S3 i j k := qx (U.R3 i j k) ((U.res13 i j k).toFun ((U.resR i k).toFun (Q.e k)))
  pi i := qinc _ _
  pi2 i j := qinc _ _
  pi3 i j k := qinc _ _
  sResL i j := qhom (U.resL i j) _ _ (Q.g i j).val (Q.glue i j)
  sResR i j := qhom (U.resR i j) _ _ 1 (by ring)
  sRes12 i j k := qhom (U.res12 i j k) _ _ ((U.res23 i j k).toFun (Q.g j k).val) (h12 U Q i j k)
  sRes23 i j k := qhom (U.res23 i j k) _ _ 1 (h23 U Q i j k)
  sRes13 i j k := qhom (U.res13 i j k) _ _ 1 (by ring)
  pi_compatL i j x := Prod.ext rfl (by dsimp only [qhom, qinc]; rw [fZ]; ring)
  pi_compatR i j x := Prod.ext rfl (by dsimp only [qhom, qinc]; rw [fZ]; ring)
  s_compatL i j k x := Prod.ext (U.compatL i j k x.1) (by
    dsimp only [qhom]
    simp only [fM]
    rw [U.compatL i j k x.2, ← Q.coc i j k]
    simp only [mE]; ring)
  s_compatM i j k x := Prod.ext (U.compatM i j k x.1) (by
    dsimp only [qhom]
    simp only [fM, fO]
    rw [U.compatM i j k x.2]; ring)
  s_compatR i j k x := Prod.ext (U.compatR i j k x.1) (by
    dsimp only [qhom]
    simp only [fM, fO]
    rw [U.compatR i j k x.2])
  inv2 := Q.inv2
  two_inv2 := Q.two_inv2
  tau i := qtau _ _
  tau_involution i x := Prod.ext rfl (neg_neg _)
  tau_pi i a := Prod.ext rfl neg_zero
  t i := ((0 : (U.R i).El), (1 : (U.R i).El))
  tau_t i := Prod.ext neg_zero.symm rfl
  e := Q.e
  t_sq i := Prod.ext (by dsimp only [qx, qinc]; ring) (by dsimp only [qx, qinc]; ring)
  e_nzd := Q.e_nzd
  e_nzd3 := Q.e_nzd3
  t_nzd3 i j k := by
    intro x y hxy
    have hT : (qhom (U.res13 i j k) _ _ 1 (by ring)).toFun
        ((qhom (U.resR i k) (Q.e k) _ 1 (by ring)).toFun
          ((0 : (U.R k).El), (1 : (U.R k).El))) =
        ((0 : (U.R3 i j k).El), (1 : (U.R3 i j k).El)) := by
      apply Prod.ext
      · dsimp only [qhom]; rw [fZ, fZ]
      · dsimp only [qhom]; simp only [fM, fO]; ring
    change (qx _ _).mul _ x = (qx _ _).mul _ y at hxy
    rw [hT] at hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    dsimp only [qx] at h1 h2
    have hx1 : x.1 = y.1 := by linear_combination h2
    have hx2 : x.2 = y.2 := by
      apply Q.e_nzd3 i j k
      simp only [mE]
      linear_combination h1
    exact Prod.ext hx1 hx2
  pi3_inj i j k x y h := congrArg Prod.fst h
  pi3_compat12 i j k x := Prod.ext rfl (by dsimp only [qhom, qinc]; rw [fZ]; ring)
  pi3_compat23 i j k x := Prod.ext rfl (by dsimp only [qhom, qinc]; rw [fZ]; ring)
  pi3_compat13 i j k x := Prod.ext rfl (by dsimp only [qhom, qinc]; rw [fZ]; ring)
  pi2_inj i j x y h := congrArg Prod.fst h
  evenPart i s := s.1
  oddPart i s := s.2
  decomp i s := Prod.ext (by dsimp only [qx, qinc]; ring) (by dsimp only [qx, qinc]; ring)
  decomp_unique i a b a' b' h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [qx, qinc] at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  tTrans := Q.g
  t_glue i j := Prod.ext (by dsimp only [qhom, qx, qinc]; rw [fZ, fO, fZ]; ring)
    (by dsimp only [qhom, qx, qinc]; rw [fO, fZ, fO]; ring)

/-! ### Part 1: general double covers -/

theorem tcoc {U : CechCover} (D : DoubleCover U) (i j k : U.Idx) :
    (U.R3 i j k).mul ((U.res12 i j k).toFun (D.tTrans i j).val)
      ((U.res23 i j k).toFun (D.tTrans j k).val) = (U.res13 i j k).toFun (D.tTrans i k).val := by
  apply D.pi3_inj
  apply D.t_nzd3 i j k
  have c1 := D.s_compatL i j k (D.t i)
  have c2 := D.s_compatM i j k (D.t j)
  have c3 := D.s_compatR i j k (D.t k)
  rw [D.t_glue i k, (D.sRes13 i j k).map_mul, D.pi3_compat13] at c1
  rw [D.t_glue i j, (D.sRes12 i j k).map_mul, D.pi3_compat12, c2, D.t_glue j k,
    (D.sRes23 i j k).map_mul, D.pi3_compat23, c3] at c1
  rw [(D.pi3 i j k).map_mul]
  simp only [mE] at c1 ⊢
  linear_combination c1

def Fc {U : CechCover} (D : DoubleCover U) : CechPic U :=
  Quot.mk _ ⟨D.tTrans, tcoc D⟩

theorem sqF {U : CechCover} (D : DoubleCover U) :
    picMul U (Fc D) (Fc D) = divClass U (branchDiv D) := rfl

theorem partA {U : CechCover} (D : DoubleCover U) : ∀ i (s : (D.S i).El),
    ∃ q : (D.S i).El,
      (D.S i).add ((D.tau i).toFun s) ((D.S i).neg s) = (D.S i).mul q (D.t i) := by
  intro i s
  obtain ⟨a, b, hs⟩ : ∃ a b, s = (D.S i).add ((D.pi i).toFun a)
      ((D.S i).mul ((D.pi i).toFun b) (D.t i)) := ⟨_, _, D.decomp i s⟩
  subst hs
  refine ⟨(D.S i).neg ((D.S i).add ((D.pi i).toFun b) ((D.pi i).toFun b)), ?_⟩
  rw [(D.tau i).map_add, (D.tau i).map_mul, D.tau_pi, D.tau_pi, D.tau_t]
  simp only [aE, mE, nE]; ring

theorem partB {U : CechCover} (D : DoubleCover U) :
    ∀ i, doubleCoverNorm D i (D.t i) = (U.R i).neg (D.e i) := by
  intro i
  have hu := D.decomp_unique i (D.evenPart i (D.t i)) (D.oddPart i (D.t i))
    (U.R i).zero (U.R i).one (by
      rw [← D.decomp i (D.t i), (D.pi i).map_zero, (D.pi i).map_one]
      simp only [aE, mE, zE, oE]; ring)
  obtain ⟨h1, h2⟩ := hu
  show (U.R i).add ((U.R i).mul (D.evenPart i (D.t i)) (D.evenPart i (D.t i)))
    ((U.R i).neg ((U.R i).mul ((U.R i).mul (D.oddPart i (D.t i)) (D.oddPart i (D.t i)))
      (D.e i))) = _
  rw [h1, h2]
  simp only [aE, mE, nE, zE, oE]; ring

/-! ### Finite sums in `Fin 3` -/

theorem sF_zero (n : Nat) (f : Nat → Fin 3) (hf : ∀ k, k < n → f k = 0) :
    sumFin3 n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun k hk => hf k (by omega))
    have h2 := hf m (by omega)
    apply Fin.ext
    show ((sumFin3 m f).val + (f m).val) % 3 = (0 : Fin 3).val
    rw [h1, h2]; rfl

theorem sF_single (n : Nat) (f : Nat → Fin 3) (i : Nat) (hi : i < n)
    (hf : ∀ k, k < n → k ≠ i → f k = 0) : sumFin3 n f = f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    apply Fin.ext
    show ((sumFin3 m f).val + (f m).val) % 3 = (f i).val
    have hfi := (f i).isLt
    by_cases him : i = m
    · have h0 : sumFin3 m f = 0 := sF_zero m f (fun k hk => hf k (by omega) (by omega))
      rw [h0, ← him]
      simp <;> omega
    · rw [ih (by omega) (fun k hk hki => hf k (by omega) hki),
        hf m (by omega) (fun h => him h.symm)]
      simp <;> omega

/-! ### Monomials in `𝔽₃[t, u, u⁻¹]` -/

def monoR (k : Int) : RawPoly2 where
  coeff m n := if m = 0 ∧ n = k then ⟨1, by decide⟩ else ⟨0, by decide⟩
  bound := k.natAbs
  zero_outside m n h := by rw [if_neg (by omega)]

def mono (k : Int) : poly2Ring.El := Quot.mk _ (monoR k)

def cf (x : poly2Ring.El) : Nat → Int → Fin 3 := poly2Coeff x

theorem p2ext (x y : poly2Ring.El) (h : ∀ m n, cf x m n = cf y m n) : x = y := by
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  exact Quot.sound (funext fun m => funext fun n => h m n)

theorem shift (k : Int) (y : poly2Ring.El) (m : Nat) (n : Int) :
    cf (poly2Ring.mul (mono k) y) m n = cf y m (n - k) := by
  induction y using Quot.ind with | _ q =>
  show (rawPoly2Mul (monoR k) q).coeff m n = q.coeff m (n - k)
  dsimp only [rawPoly2Mul, monoR]
  rw [sF_single (m + 1) _ 0 (by omega)]
  · unfold sumInt3
    rw [sF_single _ _ (k.natAbs + k).toNat (by omega)]
    · have e1 : -((k.natAbs : Nat) : Int) + (((k.natAbs + k).toNat : Nat) : Int) = k := by omega
      rw [e1]
      apply Fin.ext
      have := (q.coeff m (n - k)).isLt
      simp <;> omega
    · intro k' _ hne
      apply Fin.ext
      have hne' : ¬ (-((k.natAbs : Nat) : Int) + (k' : Int) = k) := by omega
      simp only [hne', and_false, if_false]
      simp
  · intro a _ hne
    unfold sumInt3
    apply sF_zero
    intro k' _
    apply Fin.ext
    simp [hne]

theorem monoMul (a b : Int) : poly2Ring.mul (mono a) (mono b) = mono (a + b) := by
  apply p2ext; intro m n
  rw [shift]
  show (if m = 0 ∧ n - a = b then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) =
    if m = 0 ∧ n = a + b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  by_cases h : m = 0 ∧ n = a + b
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem mono0 : mono 0 = poly2Ring.one := p2ext _ _ (fun _ _ => rfl)

theorem monoInv (a b : Int) (h : a + b = 0) : poly2Ring.mul (mono a) (mono b) = poly2Ring.one := by
  rw [monoMul, h, mono0]

def uU : RingUnit poly2Ring := ⟨mono 1, mono (-1), monoInv 1 (-1) (by norm_num)⟩
def uI : RingUnit poly2Ring := ⟨mono (-1), mono 1, monoInv (-1) 1 (by norm_num)⟩

def u2N : poly2NonnegRing.El := ⟨mono 2, fun m n hn => by
  show (if m = 0 ∧ n = 2 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) = ⟨0, by decide⟩
  rw [if_neg (by omega)]⟩

theorem glueC (x : poly2NonnegRing.El) (m : Nat) (n : Int) :
    cf (hilb2Glue.toFun x) m n = cf (poly2Incl.toFun x) m (2 * (m : Int) - n) := by
  rcases x with ⟨x, hx⟩
  induction x using Quot.ind with | _ p => rfl

theorem glueU2 : hilb2Glue.toFun u2N = mono (-2) := by
  apply p2ext; intro m n
  rw [glueC]
  show (if m = 0 ∧ 2 * (m : Int) - n = 2 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) =
    if m = 0 ∧ n = -2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  by_cases h : m = 0 ∧ n = -2
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem rowZero (x y : poly2Ring.El) (hx : ∀ n, cf x 0 n = ⟨0, by decide⟩) :
    cf (poly2Ring.mul x y) 0 0 = ⟨0, by decide⟩ := by
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  show (rawPoly2Mul p q).coeff 0 0 = _
  dsimp only [rawPoly2Mul]
  apply sF_zero; intro a ha
  have ha0 : a = 0 := by omega
  subst ha0
  unfold sumInt3
  apply sF_zero; intro k _
  have h' : p.coeff 0 (-(p.bound : Int) + (k : Int)) = ⟨0, by decide⟩ := hx _
  apply Fin.ext
  simp [h']

theorem nnProp (x : poly2NonnegRing.El) :
    ∀ m n, n < 0 → cf (poly2Incl.toFun x) m n = ⟨0, by decide⟩ := x.property

/-- The key support argument: `u^k` with `k > 0` is not a product of a unit of the
first chart and a unit of the second chart. -/
theorem noTriv (k : Int) (hk : 0 < k) (a b : RingUnit poly2NonnegRing) :
    mono k ≠ poly2Ring.mul (poly2Incl.toFun a.val) (hilb2Glue.toFun b.val) := by
  intro H
  have hA := unitImg poly2Incl a
  have hB := unitImg hilb2Glue b
  have E : hilb2Glue.toFun b.val = poly2Ring.mul (mono k) (poly2Incl.toFun a.inv) := by
    simp only [mE, oE] at H hA ⊢
    linear_combination (-(poly2Incl.toFun a.inv)) * H + (-(hilb2Glue.toFun b.val)) * hA
  have Z : ∀ n, cf (hilb2Glue.toFun b.val) 0 n = ⟨0, by decide⟩ := by
    intro n
    by_cases hn : 0 < n
    · rw [glueC]; exact nnProp b.val 0 _ (by omega)
    · rw [E, shift]; exact nnProp a.inv 0 _ (by omega)
  have h00 : cf (poly2Ring.mul (hilb2Glue.toFun b.val) (hilb2Glue.toFun b.inv)) 0 0 =
      cf poly2Ring.one 0 0 := by rw [hB]
  rw [rowZero _ _ Z] at h00
  exact absurd (congrArg Fin.val h00) (by decide)

/-! ### Part 3: the concrete cover -/

theorem three0 : poly2Ring.add (poly2Ring.add poly2Ring.one poly2Ring.one) poly2Ring.one =
    poly2Ring.zero := by
  apply Quot.sound
  funext m n
  apply Fin.ext
  by_cases h : m = 0 ∧ n = 0 <;> simp [h]

theorem twoInv : poly2NonnegRing.mul (poly2NonnegRing.add poly2NonnegRing.one poly2NonnegRing.one)
    (poly2NonnegRing.add poly2NonnegRing.one poly2NonnegRing.one) = poly2NonnegRing.one := by
  have h3 : poly2NonnegRing.add (poly2NonnegRing.add poly2NonnegRing.one poly2NonnegRing.one)
      poly2NonnegRing.one = poly2NonnegRing.zero := Subtype.ext three0
  simp only [aE, mE, zE, oE] at h3 ⊢
  linear_combination h3

def e0 : Fin 2 → poly2NonnegRing.El := fun i => if i.val = 0 then poly2NonnegRing.one else u2N

def g0 : (i j : Fin 2) → RingUnit (hilb2Cover.R2 i j)
  | ⟨0, _⟩, ⟨0, _⟩ => unitOne poly2NonnegRing
  | ⟨0, _⟩, ⟨1, _⟩ => uU
  | ⟨1, _⟩, ⟨0, _⟩ => uI
  | ⟨1, _⟩, ⟨1, _⟩ => unitOne poly2NonnegRing
  | ⟨n + 2, h⟩, _ => absurd h (by omega)
  | ⟨0, _⟩, ⟨n + 2, h⟩ => absurd h (by omega)
  | ⟨1, _⟩, ⟨n + 2, h⟩ => absurd h (by omega)

theorem nzdOneN : IsNonZeroDivisor poly2NonnegRing poly2NonnegRing.one :=
  nzd_of_inv _ _ poly2NonnegRing.one (poly2NonnegRing.one_mul _)
theorem nzdOneL : IsNonZeroDivisor poly2Ring poly2Ring.one :=
  nzd_of_inv _ _ poly2Ring.one (poly2Ring.one_mul _)
theorem nzdGlue : IsNonZeroDivisor poly2Ring (hilb2Glue.toFun u2N) := by
  rw [glueU2]; exact nzd_of_inv _ _ (mono 2) (monoInv 2 (-2) (by norm_num))
theorem nzdU2N : IsNonZeroDivisor poly2NonnegRing u2N := by
  intro x y h
  apply Subtype.ext
  exact nzd_of_inv poly2Ring (mono 2) (mono (-2)) (monoInv (-2) 2 (by norm_num)) _ _
    (congrArg Subtype.val h)

theorem c010 : poly2Ring.mul (mono 1) (mono (-1)) = poly2Ring.one := monoInv 1 (-1) (by norm_num)
theorem c011 : poly2Ring.mul (mono 1) (hilb2Glue.toFun poly2NonnegRing.one) = mono 1 := by
  rw [hilb2Glue.map_one, poly2Ring.mul_comm, poly2Ring.one_mul]
theorem c100 : poly2Ring.mul (mono (-1)) poly2Ring.one = mono (-1) := by
  rw [poly2Ring.mul_comm, poly2Ring.one_mul]
theorem c101 : poly2Ring.mul (mono (-1)) (mono 1) = hilb2Glue.toFun poly2NonnegRing.one := by
  rw [hilb2Glue.map_one]; exact monoInv (-1) 1 (by norm_num)
theorem c110 : poly2Ring.mul (hilb2Glue.toFun poly2NonnegRing.one) (mono (-1)) = mono (-1) := by
  rw [hilb2Glue.map_one, poly2Ring.one_mul]

theorem gl00 : poly2NonnegRing.one = poly2NonnegRing.mul
    (poly2NonnegRing.mul poly2NonnegRing.one poly2NonnegRing.one) poly2NonnegRing.one := by
  rw [poly2NonnegRing.one_mul, poly2NonnegRing.one_mul]
theorem gl01 : poly2Ring.one = poly2Ring.mul (poly2Ring.mul (mono 1) (mono 1))
    (hilb2Glue.toFun u2N) := by
  rw [glueU2, monoMul, monoMul, show (1 : Int) + 1 + -2 = 0 by norm_num, mono0]
theorem gl10 : hilb2Glue.toFun u2N = poly2Ring.mul (poly2Ring.mul (mono (-1)) (mono (-1)))
    poly2Ring.one := by
  rw [glueU2, ← mono0, monoMul, monoMul, show (-1 : Int) + -1 + 0 = -2 by norm_num]
theorem gl11 : u2N = poly2NonnegRing.mul
    (poly2NonnegRing.mul poly2NonnegRing.one poly2NonnegRing.one) u2N := by
  rw [poly2NonnegRing.one_mul, poly2NonnegRing.one_mul]

def Q0 : QData hilb2Cover where
  e := e0
  g := g0
  inv2 _ := poly2NonnegRing.add poly2NonnegRing.one poly2NonnegRing.one
  two_inv2 _ := twoInv
  e_nzd i := by
    rcases i with ⟨_ | _ | i, hi⟩
    · exact nzdOneN
    · exact nzdU2N
    · omega
  e_nzd3 i j k := by
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
      rcases k with ⟨_ | _ | k, hk⟩
    all_goals (try omega)
    exacts [nzdOneN, nzdGlue, nzdOneL, nzdGlue, nzdOneL, nzdGlue, nzdOneL, nzdU2N]
  coc i j k := by
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
      rcases k with ⟨_ | _ | k, hk⟩
    all_goals (try omega)
    exacts [poly2NonnegRing.one_mul _, poly2Ring.one_mul _, c010, c011, c100, c101, c110,
      poly2NonnegRing.one_mul _]
  glue i j := by
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
    all_goals (try omega)
    exacts [gl00, gl01, gl10, gl11]

def v01 (c : CechCocycle hilb2Cover) : poly2Ring.El := (c.g (0 : Fin 2) (1 : Fin 2)).val

def Phi (c : CechCocycle hilb2Cover) : Prop :=
  ∃ a b : RingUnit poly2NonnegRing,
    v01 c = poly2Ring.mul (poly2Incl.toFun a.val) (hilb2Glue.toFun b.val)

def invU (u : RingUnit poly2NonnegRing) : RingUnit poly2NonnegRing :=
  ⟨u.inv, u.val, by rw [poly2NonnegRing.mul_comm]; exact u.mul_inv⟩

theorem PhiStep (h0 h1 : RingUnit poly2NonnegRing) (x1 x2 : poly2Ring.El)
    (H : x1 = poly2Ring.mul (poly2Ring.mul (poly2Incl.toFun h0.val) x2) (hilb2Glue.toFun h1.inv)) :
    (∃ a b : RingUnit poly2NonnegRing,
      x1 = poly2Ring.mul (poly2Incl.toFun a.val) (hilb2Glue.toFun b.val)) ↔
    (∃ a b : RingUnit poly2NonnegRing,
      x2 = poly2Ring.mul (poly2Incl.toFun a.val) (hilb2Glue.toFun b.val)) := by
  have hA := unitImg poly2Incl h0
  have hB := unitImg hilb2Glue h1
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨unitMul poly2NonnegRing (invU h0) a, unitMul poly2NonnegRing b h1, ?_⟩
    show x2 = poly2Ring.mul (poly2Incl.toFun (poly2NonnegRing.mul h0.inv a.val))
      (hilb2Glue.toFun (poly2NonnegRing.mul b.val h1.val))
    rw [poly2Incl.map_mul, hilb2Glue.map_mul]
    simp only [mE, oE] at H hA hB hab ⊢
    linear_combination (-(poly2Incl.toFun h0.inv * hilb2Glue.toFun h1.val)) * H +
      (poly2Incl.toFun h0.inv * hilb2Glue.toFun h1.val) * hab +
      (-(hilb2Glue.toFun h1.val * hilb2Glue.toFun h1.inv * x2)) * hA + (-x2) * hB
  · rintro ⟨a, b, hab⟩
    refine ⟨unitMul poly2NonnegRing h0 a, unitMul poly2NonnegRing b (invU h1), ?_⟩
    show x1 = poly2Ring.mul (poly2Incl.toFun (poly2NonnegRing.mul h0.val a.val))
      (hilb2Glue.toFun (poly2NonnegRing.mul b.val h1.inv))
    rw [poly2Incl.map_mul, hilb2Glue.map_mul]
    simp only [mE, oE] at H hab ⊢
    linear_combination H + (poly2Incl.toFun h0.val * hilb2Glue.toFun h1.inv) * hab

theorem PhiResp (c1 c2 : CechCocycle hilb2Cover) (hr : CechRel hilb2Cover c1 c2) :
    Phi c1 = Phi c2 := by
  obtain ⟨h, hh⟩ := hr
  exact propext (PhiStep (h (0 : Fin 2)) (h (1 : Fin 2)) (v01 c1) (v01 c2) (hh (0 : Fin 2) (1 : Fin 2)))

theorem phiOne : Quot.lift Phi PhiResp (picOne hilb2Cover) := by
  show Phi _
  refine ⟨unitOne _, unitOne _, ?_⟩
  show poly2Ring.one = poly2Ring.mul poly2Ring.one (hilb2Glue.toFun poly2NonnegRing.one)
  rw [hilb2Glue.map_one, poly2Ring.one_mul]

theorem part3 : ∃ (D : DoubleCover hilb2Cover) (F : CechPic hilb2Cover),
      picMul hilb2Cover F F = divClass hilb2Cover (branchDiv D) ∧
      F ≠ picOne hilb2Cover ∧
      divClass hilb2Cover (branchDiv D) ≠ picOne hilb2Cover := by
  refine ⟨mkDC hilb2Cover Q0, Fc (mkDC hilb2Cover Q0), sqF _, ?_, ?_⟩
  · intro hF
    have h1 := congrArg (Quot.lift Phi PhiResp) hF
    have hP : Phi ⟨(mkDC hilb2Cover Q0).tTrans, tcoc _⟩ := h1.mpr phiOne
    obtain ⟨a, b, hab⟩ := hP
    exact noTriv 1 (by norm_num) a b hab
  · intro hF
    have h1 := congrArg (Quot.lift Phi PhiResp) hF
    have hP : Phi ⟨(branchDiv (mkDC hilb2Cover Q0)).trans, _⟩ := h1.mpr phiOne
    obtain ⟨a, b, hab⟩ := hP
    exact noTriv (1 + 1) (by norm_num) a b ((monoMul 1 1).symm.trans hab)

end OMA.P_mo_302384

theorem OMA.solution : type_of% @OMA.S_mo_302384.main := by
  refine ⟨fun U D => ⟨OMA.P_mo_302384.partA D, OMA.P_mo_302384.partB D,
    ⟨OMA.P_mo_302384.Fc D, OMA.P_mo_302384.sqF D⟩⟩, ?_, OMA.P_mo_302384.part3⟩
  intro R inv2 b c h2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold quadTrace
    simp only [OMA.P_mo_302384.aE, OMA.P_mo_302384.mE, OMA.P_mo_302384.nE, OMA.P_mo_302384.zE,
      OMA.P_mo_302384.oE]
    ring
  · unfold quadMul quadDisc
    apply Prod.ext
    · simp only [OMA.P_mo_302384.aE, OMA.P_mo_302384.mE, OMA.P_mo_302384.nE,
        OMA.P_mo_302384.zE, OMA.P_mo_302384.oE]
      ring
    · simp only [OMA.P_mo_302384.aE, OMA.P_mo_302384.mE, OMA.P_mo_302384.nE,
        OMA.P_mo_302384.zE, OMA.P_mo_302384.oE]
      ring
  · intro p hp
    refine ⟨R.mul p.2 inv2, Prod.ext ?_ ?_⟩
    · unfold quadTrace at hp
      simp only [OMA.P_mo_302384.aE, OMA.P_mo_302384.mE, OMA.P_mo_302384.nE,
        OMA.P_mo_302384.zE, OMA.P_mo_302384.oE] at hp h2 ⊢
      linear_combination (-p.1) * h2 + inv2 * hp
    · simp only [OMA.P_mo_302384.aE, OMA.P_mo_302384.mE, OMA.P_mo_302384.nE,
        OMA.P_mo_302384.zE, OMA.P_mo_302384.oE] at h2 ⊢
      linear_combination (-p.2) * h2
