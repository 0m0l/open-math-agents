import OMAStatements.S_mo_199480
import Mathlib
-- Credit: @pankajarm

namespace OMA.X261w2B

open OMA.S_mo_199480

theorem natOdd_zmod2 (n : ℕ) (h : n % 2 = 1) : ((n : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_natCast, ← ZMod.natCast_mod, h]; rfl

def Odd8 (s : ZMod 8) : Prop := s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 7

instance (s : ZMod 8) : Decidable (Odd8 s) := by unfold Odd8; infer_instance

theorem intOdd_odd8 (n : ℤ) (h : n % 2 = 1) : Odd8 (n : ZMod 8) := by
  rw [show (n : ZMod 8) = ((n % 8 : ℤ) : ZMod 8) from (ZMod.intCast_mod n 8).symm]
  have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

theorem natOdd_odd8 (n : ℕ) (h : n % 2 = 1) : Odd8 ((n : ℤ) : ZMod 8) :=
  intOdd_odd8 n (by omega)

theorem odd8_sq : ∀ s : ZMod 8, Odd8 s → s * s = 1 := by decide

theorem odd8_mul : ∀ s t : ZMod 8, Odd8 s → Odd8 t → Odd8 (s * t) := by decide

def g8 (s : ZMod 8) : ZMod 2 := if s = 3 ∨ s = 5 then 1 else 0

theorem g8_mul : ∀ s t : ZMod 8, Odd8 s → Odd8 t → g8 (s * t) = g8 s + g8 t := by decide

/-- parity of the numerator, as an element of `ZMod 2` -/
def numPar : Z2Loc → ZMod 2 :=
  Quot.lift (fun x : RawZ2Loc => ((x.num : ℤ) : ZMod 2)) (by
    intro x y h
    have hx := natOdd_zmod2 x.den x.den_odd
    have hy := natOdd_zmod2 y.den y.den_odd
    have h' := congrArg (fun t : ℤ => (t : ZMod 2)) h
    simp only [Int.cast_mul] at h'
    rw [hx, hy, mul_one, mul_one] at h'
    exact h')

theorem unit_numPar (u : RingUnit ringZ2Loc) : numPar u.val = 1 := by
  have hu := u.mul_inv
  obtain ⟨x, hx⟩ := Quot.exists_rep u.val
  obtain ⟨y, hy⟩ := Quot.exists_rep u.inv
  rw [← hx, ← hy] at hu
  have h2 := congrArg numPar hu
  rw [← hx]
  change ((x.num * y.num : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) at h2
  change ((x.num : ℤ) : ZMod 2) = 1
  rw [Int.cast_mul] at h2
  generalize ((x.num : ℤ) : ZMod 2) = a at h2 ⊢
  generalize ((y.num : ℤ) : ZMod 2) = b at h2
  revert a b; decide

theorem part1 (u v : RingUnit ringZ2Loc) : ringZ2Loc.add u.val v.val ≠ ringZ2Loc.one := by
  intro h
  have hu := unit_numPar u
  have hv := unit_numPar v
  obtain ⟨x, hx⟩ := Quot.exists_rep u.val
  obtain ⟨y, hy⟩ := Quot.exists_rep v.val
  rw [← hx, ← hy] at h
  rw [← hx] at hu
  rw [← hy] at hv
  have h2 := congrArg numPar h
  change ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) at h2
  change ((x.num : ℤ) : ZMod 2) = 1 at hu
  change ((y.num : ℤ) : ZMod 2) = 1 at hv
  simp only [Int.cast_add, Int.cast_mul] at h2
  rw [hu, hv, natOdd_zmod2 _ x.den_odd, natOdd_zmod2 _ y.den_odd] at h2
  revert h2; decide

/-- the mod 8 character -/
def chi : Z2Loc → ZMod 2 :=
  Quot.lift (fun x : RawZ2Loc => g8 (((x.num * (x.den : ℤ)) : ℤ) : ZMod 8)) (by
    intro x y h
    show g8 _ = g8 _
    congr 1
    have hx := odd8_sq _ (natOdd_odd8 x.den x.den_odd)
    have hy := odd8_sq _ (natOdd_odd8 y.den y.den_odd)
    have h' := congrArg (fun t : ℤ => (t : ZMod 8)) h
    simp only [Int.cast_mul] at h' ⊢
    have : (x.num : ZMod 8) * (x.den : ℤ) * ((y.den : ℤ) * (y.den : ℤ))
        = (y.num : ZMod 8) * (y.den : ℤ) * ((x.den : ℤ) * (x.den : ℤ)) := by
      linear_combination ((x.den : ℤ) : ZMod 8) * ((y.den : ℤ) : ZMod 8) * h'
    rw [hx, hy, mul_one, mul_one] at this
    exact this)

theorem unit_odd8 (u : RingUnit ringZ2Loc) (x : RawZ2Loc) (hx : Quot.mk _ x = u.val) :
    Odd8 (((x.num * (x.den : ℤ)) : ℤ) : ZMod 8) := by
  have hu := unit_numPar u
  rw [← hx] at hu
  change ((x.num : ℤ) : ZMod 2) = 1 at hu
  have hnum : x.num % 2 = 1 := by
    rw [show (x.num : ZMod 2) = ((x.num % 2 : ℤ) : ZMod 2) from (ZMod.intCast_mod x.num 2).symm] at hu
    have : x.num % 2 = 0 ∨ x.num % 2 = 1 := by omega
    rcases this with h | h
    · rw [h] at hu; exact absurd hu (by decide)
    · exact h
  rw [Int.cast_mul]
  exact odd8_mul _ _ (intOdd_odd8 _ hnum) (natOdd_odd8 _ x.den_odd)

theorem chi_mul (u v : RingUnit ringZ2Loc) :
    chi (RingUnit.mul u v).val = chi u.val + chi v.val := by
  obtain ⟨x, hx⟩ := Quot.exists_rep u.val
  obtain ⟨y, hy⟩ := Quot.exists_rep v.val
  have ox := unit_odd8 u x hx
  have oy := unit_odd8 v y hy
  show chi (ringZ2Loc.mul u.val v.val) = _
  rw [← hx, ← hy]
  change g8 ((((x.num * y.num) * ((x.den * y.den : ℕ) : ℤ)) : ℤ) : ZMod 8) =
    g8 (((x.num * (x.den : ℤ)) : ℤ) : ZMod 8) + g8 (((y.num * (y.den : ℤ)) : ℤ) : ZMod 8)
  rw [← g8_mul _ _ ox oy]
  congr 1
  push_cast
  ring

def phi : K2Expr ringZ2Loc → ZMod 2
  | K2Expr.zero => 0
  | K2Expr.sym u v => chi u.val * chi v.val
  | K2Expr.add a b => phi a + phi b
  | K2Expr.neg a => - phi a

theorem phi_rel {a b : K2Expr ringZ2Loc} (h : K2Rel ringZ2Loc a b) : phi a = phi b := by
  induction h with
  | add_assoc a b c => simp only [phi]; ring
  | add_comm a b => simp only [phi]; ring
  | zero_add a => simp only [phi]; ring
  | add_left_neg a => simp only [phi]; ring
  | add_congr_left b _ ih => simp only [phi]; rw [ih]
  | add_congr_right a _ ih => simp only [phi]; rw [ih]
  | neg_congr _ ih => simp only [phi]; rw [ih]
  | bil_left u u' v => simp only [phi]; rw [chi_mul]; ring
  | bil_right u v v' => simp only [phi]; rw [chi_mul]; ring
  | steinberg u v hst => exact absurd hst (part1 u v)

def phiQ : MilnorK2 ringZ2Loc → ZMod 2 := Quot.lift phi (fun _ _ h => phi_rel h)

theorem part2 : k2Sym z2Five (RingUnit.neg z2Five) ≠ k2Zero := by
  intro h
  have h2 := congrArg phiQ h
  change chi (z2OfInt 5) * chi (ringZ2Loc.neg (z2OfInt 5)) = 0 at h2
  change g8 (((5 * ((1 : ℕ) : ℤ)) : ℤ) : ZMod 8) * g8 (((-5 * ((1 : ℕ) : ℤ)) : ℤ) : ZMod 8) = 0 at h2
  revert h2; decide


def kNeg {R : CommRing1} : MilnorK2 R → MilnorK2 R :=
  Quot.lift (fun e => Quot.mk _ (K2Expr.neg e)) (fun _ _ h => Quot.sound (K2Rel.neg_congr h))

instance instK2Add (R : CommRing1) : Add (MilnorK2 R) := ⟨k2Add⟩
instance instK2Zero (R : CommRing1) : Zero (MilnorK2 R) := ⟨k2Zero⟩
instance instK2Neg (R : CommRing1) : Neg (MilnorK2 R) := ⟨kNeg⟩

instance instK2Group (R : CommRing1) : AddCommGroup (MilnorK2 R) where
  add_assoc := by
    intro a b c
    induction a using Quot.ind
    induction b using Quot.ind
    induction c using Quot.ind
    exact Quot.sound (K2Rel.add_assoc _ _ _)
  zero_add := by
    intro a
    induction a using Quot.ind
    exact Quot.sound (K2Rel.zero_add _)
  add_zero := by
    intro a
    induction a using Quot.ind
    exact (Quot.sound (K2Rel.add_comm _ _)).trans (Quot.sound (K2Rel.zero_add _))
  add_comm := by
    intro a b
    induction a using Quot.ind
    induction b using Quot.ind
    exact Quot.sound (K2Rel.add_comm _ _)
  neg_add_cancel := by
    intro a
    induction a using Quot.ind
    exact Quot.sound (K2Rel.add_left_neg _)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sym_mul_left {R : CommRing1} (u u' v : RingUnit R) :
    (k2Sym (RingUnit.mul u u') v : MilnorK2 R) = k2Sym u v + k2Sym u' v :=
  Quot.sound (K2Rel.bil_left _ _ _)

theorem sym_mul_right {R : CommRing1} (u v v' : RingUnit R) :
    (k2Sym u (RingUnit.mul v v') : MilnorK2 R) = k2Sym u v + k2Sym u v' :=
  Quot.sound (K2Rel.bil_right _ _ _)

theorem sym_stein {R : CommRing1} (u v : RingUnit R) (h : R.add u.val v.val = R.one) :
    (k2Sym u v : MilnorK2 R) = 0 :=
  Quot.sound (K2Rel.steinberg _ _ h)

theorem unit_ext {R : CommRing1} (u v : RingUnit R) (h1 : u.val = v.val) (h2 : u.inv = v.inv) :
    u = v := by
  cases u; cases v; cases h1; cases h2; rfl

theorem sym_one_left {R : CommRing1} (u v : RingUnit R) (h : RingUnit.mul u u = u) :
    (k2Sym u v : MilnorK2 R) = 0 := by
  have := sym_mul_left u u v
  rw [h] at this
  exact (left_eq_add.mp this)

theorem sym_one_right {R : CommRing1} (u v : RingUnit R) (h : RingUnit.mul v v = v) :
    (k2Sym u v : MilnorK2 R) = 0 := by
  have := sym_mul_right u v v
  rw [h] at this
  exact (left_eq_add.mp this)

def rq (n : ℤ) (d : ℕ) (h : 0 < d) : RatQ := Quot.mk _ ⟨n, d, h⟩

def qOne : RingUnit ringRatQ := RingUnit.one ringRatQ

theorem qOne_mul : RingUnit.mul qOne qOne = qOne :=
  unit_ext _ _ (Quot.sound (by unfold RawRat.eqv; decide)) (Quot.sound (by unfold RawRat.eqv; decide))

def qF : RingUnit ringRatQ := ⟨rq 5 1 (by decide), rq 1 5 (by decide),
  Quot.sound (by unfold RawRat.eqv; decide)⟩
def qF' : RingUnit ringRatQ := ⟨rq 1 5 (by decide), rq 5 1 (by decide),
  Quot.sound (by unfold RawRat.eqv; decide)⟩
def qM4 : RingUnit ringRatQ := ⟨rq (-4) 1 (by decide), rq (-1) 4 (by decide),
  Quot.sound (by unfold RawRat.eqv; decide)⟩
def qP : RingUnit ringRatQ := ⟨rq 4 5 (by decide), rq 5 4 (by decide),
  Quot.sound (by unfold RawRat.eqv; decide)⟩
def qP' : RingUnit ringRatQ := ⟨rq 5 4 (by decide), rq 4 5 (by decide),
  Quot.sound (by unfold RawRat.eqv; decide)⟩

theorem map_five : z2LocToRat.mapUnit z2Five = qF :=
  unit_ext _ _ (Quot.sound (by unfold RawRat.eqv; decide)) (Quot.sound (by unfold RawRat.eqv; decide))

theorem map_negfive : z2LocToRat.mapUnit (RingUnit.neg z2Five) = RingUnit.mul qM4 qP' :=
  unit_ext _ _ (Quot.sound (by unfold RawRat.eqv; decide)) (Quot.sound (by unfold RawRat.eqv; decide))

theorem qFF' : RingUnit.mul qF qF' = qOne :=
  unit_ext _ _ (Quot.sound (by unfold RawRat.eqv; decide)) (Quot.sound (by unfold RawRat.eqv; decide))

theorem qPP' : RingUnit.mul qP qP' = qOne :=
  unit_ext _ _ (Quot.sound (by unfold RawRat.eqv; decide)) (Quot.sound (by unfold RawRat.eqv; decide))

theorem part3 : k2Map z2LocToRat (k2Sym z2Five (RingUnit.neg z2Five)) = k2Zero := by
  show (k2Sym (z2LocToRat.mapUnit z2Five) (z2LocToRat.mapUnit (RingUnit.neg z2Five)) :
    MilnorK2 ringRatQ) = 0
  rw [map_five, map_negfive, sym_mul_right]
  have s1 : (k2Sym qF qM4 : MilnorK2 ringRatQ) = 0 :=
    sym_stein _ _ (Quot.sound (by unfold RawRat.eqv; decide))
  have s2 : (k2Sym qF' qP : MilnorK2 ringRatQ) = 0 :=
    sym_stein _ _ (Quot.sound (by unfold RawRat.eqv; decide))
  have i1 : (k2Sym qF qP : MilnorK2 ringRatQ) + k2Sym qF qP' = 0 := by
    rw [← sym_mul_right, qPP']; exact sym_one_right _ _ qOne_mul
  have i2 : (k2Sym qF qP : MilnorK2 ringRatQ) + k2Sym qF' qP = 0 := by
    rw [← sym_mul_left, qFF']; exact sym_one_left _ _ qOne_mul
  rw [s2, add_zero] at i2
  rw [i2, zero_add] at i1
  rw [s1, i1, add_zero]

theorem all :
    (∀ u v : RingUnit ringZ2Loc, ringZ2Loc.add u.val v.val ≠ ringZ2Loc.one) ∧
    k2Sym z2Five (RingUnit.neg z2Five) ≠ k2Zero ∧
    k2Map z2LocToRat (k2Sym z2Five (RingUnit.neg z2Five)) = k2Zero ∧
    ¬ (∀ x y : MilnorK2 ringZ2Loc, k2Map z2LocToRat x = k2Map z2LocToRat y → x = y) :=
  ⟨part1, part2, part3, fun hinj => part2 (hinj _ k2Zero (part3.trans rfl))⟩

end OMA.X261w2B

theorem OMA.solution : type_of% @OMA.S_mo_199480.main := OMA.X261w2B.all
