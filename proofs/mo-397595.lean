import OMAStatements.S_mo_397595
import Mathlib
-- Credit: @pankajarm

namespace OMA.P397595
open OMA.S_mo_397595

section
variable (K : ComplexExpSystem)

theorem k_add_zero (a : K.R) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem k_mul_one (a : K.R) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

theorem k_right_distrib (a b c : K.R) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem k_cancel (x : K.R) (h : K.add x x = x) : x = K.zero := by
  have h2 : K.add (K.add x x) (K.neg x) = K.add x (K.neg x) := by rw [h]
  rw [K.add_assoc, K.add_comm x (K.neg x), K.add_left_neg, k_add_zero] at h2
  exact h2

theorem k_mul_zero (a : K.R) : K.mul a K.zero = K.zero := by
  apply k_cancel
  rw [← K.left_distrib, K.zero_add]

theorem k_zero_mul (a : K.R) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact k_mul_zero K a

instance kRing : CommRing K.R where
  zero := K.zero
  one := K.one
  add := K.add
  neg := K.neg
  mul := K.mul
  sub a b := K.add a (K.neg b)
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := k_add_zero K
  add_comm := K.add_comm
  neg_add_cancel := K.add_left_neg
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := k_mul_one K
  left_distrib := K.left_distrib
  right_distrib := k_right_distrib K
  zero_mul := k_zero_mul K
  mul_zero := k_mul_zero K
  mul_comm := K.mul_comm
  nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
  zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

instance kNontriv : Nontrivial K.R := ⟨⟨K.zero, K.one, K.zero_ne_one⟩⟩

noncomputable instance kOrd : LinearOrder K.R where
  le := K.le
  le_refl := K.le_refl
  le_trans := K.le_trans
  le_antisymm := K.le_antisymm
  le_total := K.le_total
  toDecidableLE := Classical.decRel _

end

section
variable {K : ComplexExpSystem}
@[simp] theorem kadd (a b : K.R) : K.add a b = a + b := rfl
@[simp] theorem kmul (a b : K.R) : K.mul a b = a * b := rfl
@[simp] theorem kneg (a : K.R) : K.neg a = -a := rfl
@[simp] theorem kzero : K.zero = (0 : K.R) := rfl
@[simp] theorem kone : K.one = (1 : K.R) := rfl
theorem kle (a b : K.R) : K.le a b ↔ a ≤ b := Iff.rfl
end

section
variable (K : ComplexExpSystem)

instance kOAM : IsOrderedAddMonoid K.R where
  add_le_add_left a b h c := by
    rw [add_comm a c, add_comm b c]; exact K.add_le_add_left a b c h

theorem k_zero_le_one : (0 : K.R) ≤ 1 := by
  rcases K.le_total 0 1 with h | h
  · exact h
  · have h1 : (0 : K.R) ≤ -1 := by
      have : (-1 + 1 : K.R) ≤ -1 + 0 := K.add_le_add_left 1 0 (-1) h
      simpa using this
    have : (0 : K.R) ≤ -1 * -1 := K.mul_nonneg (-1) (-1) h1 h1
    simpa using this

instance kZLO : ZeroLEOneClass K.R := ⟨k_zero_le_one K⟩

instance kIOR : IsOrderedRing K.R := IsOrderedRing.of_mul_nonneg K.mul_nonneg

theorem k_exists_inv (a : K.R) (h : a ≠ 0) : a * K.inv a = 1 := K.mul_inv_cancel a h

noncomputable instance kField : Field K.R :=
  Field.ofIsUnitOrEqZero (fun a => by
    by_cases h : a = 0
    · exact Or.inr h
    · exact Or.inl ⟨⟨a, K.inv a, K.mul_inv_cancel a h, by rw [mul_comm]; exact K.mul_inv_cancel a h⟩, rfl⟩)

instance kISOR : IsStrictOrderedRing K.R :=
  IsStrictOrderedRing.of_mul_pos (fun a b ha hb => by
    rcases lt_iff_le_and_ne.mp ha with ⟨ha1, ha2⟩
    rcases lt_iff_le_and_ne.mp hb with ⟨hb1, hb2⟩
    exact lt_of_le_of_ne (K.mul_nonneg a b ha1 hb1)
      (fun h => mul_ne_zero ha2.symm hb2.symm h.symm))

end

section
variable {K : ComplexExpSystem}

theorem kinv (a : K.R) (h : a ≠ 0) : K.inv a = a⁻¹ :=
  (eq_inv_of_mul_eq_one_right (K.mul_inv_cancel a h))

theorem raw_nat (n : Nat) : rawNatCast K.zero K.one K.add n = (n : K.R) := by
  induction n with
  | zero => simp [rawNatCast]
  | succ n ih => rw [rawNatCast, ih, Nat.cast_succ]; rfl

theorem knat (n : Nat) : K.natCast n = (n : K.R) := raw_nat n

theorem kint (m : Int) : K.intCast m = (m : K.R) := by
  cases m with
  | ofNat n => simp [ComplexExpSystem.intCast, knat]
  | negSucc n => simp [ComplexExpSystem.intCast, knat]

theorem ktwo : K.two = (2 : K.R) := by
  simp [ComplexExpSystem.two]; norm_num

theorem klt (a b : K.R) : K.lt a b ↔ a < b := by
  simp [ComplexExpSystem.lt, kle, lt_iff_le_and_ne]

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

def CC (K : ComplexExpSystem) : Type := K.R × K.R

section
variable (K : ComplexExpSystem)
open ComplexExpSystem

theorem ca1 (a b c : K.R × K.R) : K.cAdd (K.cAdd a b) c = K.cAdd a (K.cAdd b c) := by
  ext <;> simp [cAdd, rawCAdd] <;> ring
theorem ca2 (a : K.R × K.R) : K.cAdd K.cZero a = a := by
  ext <;> simp [cAdd, cZero, rawCAdd]
theorem ca3 (a : K.R × K.R) : K.cAdd a K.cZero = a := by
  ext <;> simp [cAdd, cZero, rawCAdd]
theorem ca4 (a b : K.R × K.R) : K.cAdd a b = K.cAdd b a := by
  ext <;> simp [cAdd, rawCAdd] <;> ring
theorem ca5 (a : K.R × K.R) : K.cAdd (K.cNeg a) a = K.cZero := by
  ext <;> simp [cAdd, cNeg, cZero, rawCAdd]
theorem cm1 (a b c : K.R × K.R) : K.cMul (K.cMul a b) c = K.cMul a (K.cMul b c) := by
  ext <;> simp [cMul, rawCMul] <;> ring
theorem cm2 (a : K.R × K.R) : K.cMul K.cOne a = a := by
  ext <;> simp [cMul, cOne, rawCMul]
theorem cm3 (a : K.R × K.R) : K.cMul a K.cOne = a := by
  ext <;> simp [cMul, cOne, rawCMul]
theorem cm4 (a b c : K.R × K.R) : K.cMul a (K.cAdd b c) = K.cAdd (K.cMul a b) (K.cMul a c) := by
  ext <;> simp [cMul, cAdd, rawCAdd, rawCMul] <;> ring
theorem cm5 (a b c : K.R × K.R) : K.cMul (K.cAdd a b) c = K.cAdd (K.cMul a c) (K.cMul b c) := by
  ext <;> simp [cMul, cAdd, rawCAdd, rawCMul] <;> ring
theorem cm6 (a : K.R × K.R) : K.cMul K.cZero a = K.cZero := by
  ext <;> simp [cMul, cZero, rawCMul]
theorem cm7 (a : K.R × K.R) : K.cMul a K.cZero = K.cZero := by
  ext <;> simp [cMul, cZero, rawCMul]
theorem cm8 (a b : K.R × K.R) : K.cMul a b = K.cMul b a := by
  ext <;> simp [cMul, rawCMul] <;> ring

instance ccRing : CommRing (CC K) where
  zero := K.cZero
  one := K.cOne
  add := K.cAdd
  neg := K.cNeg
  mul := K.cMul
  sub := K.cSub
  add_assoc := ca1 K
  zero_add := ca2 K
  add_zero := ca3 K
  add_comm := ca4 K
  neg_add_cancel := ca5 K
  mul_assoc := cm1 K
  one_mul := cm2 K
  mul_one := cm3 K
  left_distrib := cm4 K
  right_distrib := cm5 K
  zero_mul := cm6 K
  mul_zero := cm7 K
  mul_comm := cm8 K
  nsmul := @nsmulRec _ ⟨K.cZero⟩ ⟨K.cAdd⟩
  zsmul := @zsmulRec _ ⟨K.cZero⟩ ⟨K.cAdd⟩ ⟨K.cNeg⟩ (@nsmulRec _ ⟨K.cZero⟩ ⟨K.cAdd⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

end

section
variable {K : ComplexExpSystem}

def re (u : CC K) : K.R := Prod.fst (α := K.R) (β := K.R) u
def im (u : CC K) : K.R := Prod.snd (α := K.R) (β := K.R) u
def mk (a b : K.R) : CC K := (a, b)

theorem cc_ext {u v : CC K} (h1 : re u = re v) (h2 : im u = im v) : u = v :=
  Prod.ext h1 h2

@[simp] theorem re_add (u v : CC K) : re (u + v) = re u + re v := rfl
@[simp] theorem im_add (u v : CC K) : im (u + v) = im u + im v := rfl
@[simp] theorem re_mul (u v : CC K) : re (u * v) = re u * re v - im u * im v := rfl
@[simp] theorem im_mul (u v : CC K) : im (u * v) = re u * im v + im u * re v := rfl
@[simp] theorem re_neg (u : CC K) : re (-u) = - re u := rfl
@[simp] theorem im_neg (u : CC K) : im (-u) = - im u := rfl
@[simp] theorem re_sub (u v : CC K) : re (u - v) = re u - re v := rfl
@[simp] theorem im_sub (u v : CC K) : im (u - v) = im u - im v := rfl
@[simp] theorem re_zero : re (0 : CC K) = 0 := rfl
@[simp] theorem im_zero : im (0 : CC K) = 0 := rfl
@[simp] theorem re_one : re (1 : CC K) = 1 := rfl
@[simp] theorem im_one : im (1 : CC K) = 0 := rfl
@[simp] theorem re_mk (a b : K.R) : re (mk a b : CC K) = a := rfl
@[simp] theorem im_mk (a b : K.R) : im (mk a b : CC K) = b := rfl

theorem c_normSq_ne (u : CC K) (h : u ≠ 0) : re u * re u + im u * im u ≠ 0 := by
  intro h0
  apply h
  have a1 : re u = 0 := by nlinarith [mul_self_nonneg (re u), mul_self_nonneg (im u)]
  have a2 : im u = 0 := by nlinarith [mul_self_nonneg (re u), mul_self_nonneg (im u)]
  exact cc_ext (by simp [a1]) (by simp [a2])

def toC (x : K.R × K.R) : CC K := x

theorem toC_inj {x y : K.R × K.R} (h : toC x = toC y) : x = y := h

@[simp] theorem re_toC (x : K.R × K.R) : re (toC x) = x.1 := rfl
@[simp] theorem im_toC (x : K.R × K.R) : im (toC x) = x.2 := rfl

theorem re_cInv (u : K.R × K.R) : re (toC (K.cInv u)) = re (toC u) * K.inv (re (toC u) * re (toC u) + im (toC u) * im (toC u)) := rfl
theorem im_cInv (u : K.R × K.R) : im (toC (K.cInv u)) = - im (toC u) * K.inv (re (toC u) * re (toC u) + im (toC u) * im (toC u)) := rfl

def ofC (u : CC K) : K.R × K.R := u

theorem c_mul_cInv (u : K.R × K.R) (h : toC u ≠ 0) : toC u * toC (K.cInv u) = 1 := by
  have hn := c_normSq_ne (toC u) h
  have hn2 : re (toC u) ^ 2 + im (toC u) ^ 2 ≠ 0 := by rw [sq, sq]; exact hn
  apply cc_ext
  · simp only [re_mul, re_one, re_cInv, im_cInv]
    rw [kinv _ hn]; field_simp; ring
  · simp only [im_mul, im_one, re_cInv, im_cInv]
    rw [kinv _ hn]; field_simp; ring

instance ccNontriv : Nontrivial (CC K) := ⟨⟨0, 1, fun h => K.zero_ne_one (congrArg re h)⟩⟩

noncomputable instance ccField : Field (CC K) :=
  Field.ofIsUnitOrEqZero (fun a => by
    by_cases h : a = 0
    · exact Or.inr h
    · exact Or.inl ⟨⟨a, toC (K.cInv (ofC a)), c_mul_cInv (ofC a) h,
        by rw [mul_comm]; exact c_mul_cInv (ofC a) h⟩, rfl⟩)

@[simp] theorem toC_cInv (u : K.R × K.R) : toC (K.cInv u) = (toC u)⁻¹ := by
  by_cases h : toC u = 0
  · rw [h, inv_zero]
    apply cc_ext
    · rw [re_cInv, h]; simp
    · rw [im_cInv, h]; simp
  · exact eq_inv_of_mul_eq_one_right (c_mul_cInv u h)

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

section
variable {K : ComplexExpSystem}

noncomputable def ofR (r : K.R) : CC K := mk r 0
noncomputable def cI' : CC K := mk 0 1
noncomputable def cj (u : CC K) : CC K := mk (re u) (- im u)
def ex (z : CC K) : CC K := toC (K.exp (ofC z))

@[simp] theorem toC_ofC (u : CC K) : toC (ofC u) = u := rfl
@[simp] theorem toC_cMul (u v : K.R × K.R) : toC (K.cMul u v) = toC u * toC v := rfl
@[simp] theorem toC_cAdd (u v : K.R × K.R) : toC (K.cAdd u v) = toC u + toC v := rfl
@[simp] theorem toC_cNeg (u : K.R × K.R) : toC (K.cNeg u) = - toC u := rfl
@[simp] theorem toC_cSub (u v : K.R × K.R) : toC (K.cSub u v) = toC u - toC v := rfl
@[simp] theorem toC_cZero : toC K.cZero = (0 : CC K) := rfl
@[simp] theorem toC_cOne : toC K.cOne = (1 : CC K) := rfl
@[simp] theorem toC_cReal (r : K.R) : toC (K.cReal r) = ofR r := rfl
@[simp] theorem toC_cI : toC K.cI = (cI' : CC K) := rfl
@[simp] theorem toC_cConj (u : K.R × K.R) : toC (K.cConj u) = cj (toC u) := rfl
@[simp] theorem toC_exp (u : K.R × K.R) : toC (K.exp u) = ex (toC u) := rfl
@[simp] theorem toC_pair (a b : K.R) : toC ((a, b) : K.R × K.R) = mk a b := rfl

@[simp] theorem cAdd_fst (u v : K.R × K.R) : (K.cAdd u v).1 = u.1 + v.1 := rfl
@[simp] theorem cAdd_snd (u v : K.R × K.R) : (K.cAdd u v).2 = u.2 + v.2 := rfl
@[simp] theorem cZero_fst : (K.cZero).1 = (0 : K.R) := rfl
@[simp] theorem cZero_snd : (K.cZero).2 = (0 : K.R) := rfl

@[simp] theorem re_ofR (r : K.R) : re (ofR r : CC K) = r := rfl
@[simp] theorem im_ofR (r : K.R) : im (ofR r : CC K) = 0 := rfl
@[simp] theorem re_cI : re (cI' : CC K) = 0 := rfl
@[simp] theorem im_cI : im (cI' : CC K) = 1 := rfl
@[simp] theorem re_cj (u : CC K) : re (cj u) = re u := rfl
@[simp] theorem im_cj (u : CC K) : im (cj u) = - im u := rfl

theorem toC_ne {u : K.R × K.R} (h : u ≠ K.cZero) : toC u ≠ 0 := fun e => h (toC_inj e)

theorem toC_cNatPow (u : K.R × K.R) (n : Nat) : toC (K.cNatPow u n) = toC u ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

@[simp] theorem toC_cIntPow (u : K.R × K.R) (k : Int) : toC (K.cIntPow u k) = toC u ^ k := by
  cases k with
  | ofNat n => simp only [ComplexExpSystem.cIntPow, Int.ofNat_eq_natCast, zpow_natCast]; exact toC_cNatPow u n
  | negSucc n => simp only [ComplexExpSystem.cIntPow, zpow_negSucc, toC_cInv, toC_cNatPow]

theorem ofR_add (a b : K.R) : (ofR (a + b) : CC K) = ofR a + ofR b := by
  apply cc_ext <;> simp
theorem ofR_mul (a b : K.R) : (ofR (a * b) : CC K) = ofR a * ofR b := by
  apply cc_ext <;> simp
theorem ofR_neg (a : K.R) : (ofR (-a) : CC K) = - ofR a := by
  apply cc_ext <;> simp
theorem ofR_sub (a b : K.R) : (ofR (a - b) : CC K) = ofR a - ofR b := by
  apply cc_ext <;> simp
theorem ofR_one : (ofR 1 : CC K) = 1 := rfl
theorem ofR_zero : (ofR 0 : CC K) = 0 := rfl
theorem ofR_nat (n : Nat) : (ofR (n : K.R) : CC K) = (n : CC K) := by
  induction n with
  | zero => simp [ofR_zero]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ofR_add, ih, ofR_one]
theorem ofR_int (m : Int) : (ofR (m : K.R) : CC K) = (m : CC K) := by
  cases m with
  | ofNat n => simp only [Int.ofNat_eq_natCast, Int.cast_natCast, ofR_nat]
  | negSucc n => simp only [Int.cast_negSucc, ofR_neg, ofR_nat]

theorem ofR_two : (ofR 2 : CC K) = 2 := by
  have := ofR_nat (K := K) 2; simpa using this

theorem cI_sq : (cI' : CC K) * cI' = -1 := by
  apply cc_ext <;> simp

theorem ex_add (a b : CC K) : ex (a + b) = ex a * ex b := K.exp_add a b
theorem ex_zero : ex (0 : CC K) = 1 := K.exp_zero
theorem ex_mul_neg (z : CC K) : ex z * ex (-z) = 1 := by
  rw [← ex_add, add_neg_cancel, ex_zero]
theorem ex_ne (z : CC K) : ex z ≠ 0 := by
  intro h; have := ex_mul_neg z; rw [h, zero_mul] at this; exact zero_ne_one this
theorem ex_neg (z : CC K) : ex (-z) = (ex z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (ex_mul_neg z)
theorem ex_sub (a b : CC K) : ex (a - b) = ex a * (ex b)⁻¹ := by
  rw [sub_eq_add_neg, ex_add, ex_neg]
theorem ex_cj (z : CC K) : ex (cj z) = cj (ex z) := K.exp_conj z

theorem ex_ipi : ex (cI' * ofR K.pi : CC K) = -1 := by
  have h1 : (cI' * ofR K.pi : CC K) = mk 0 K.pi := by apply cc_ext <;> simp
  rw [h1]
  have := K.exp_i_pi
  apply cc_ext
  · show (K.exp (K.zero, K.pi)).1 = _
    rw [this]; simp
  · show (K.exp (K.zero, K.pi)).2 = _
    rw [this]; simp

theorem ex_nsmul (w : CC K) (n : Nat) : ex ((n : CC K) * w) = ex w ^ n := by
  induction n with
  | zero => simp [ex_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ex_add, ih, pow_succ]

theorem ex_zsmul (w : CC K) (m : Int) : ex ((m : CC K) * w) = ex w ^ m := by
  cases m with
  | ofNat n => simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]; exact ex_nsmul w n
  | negSucc n =>
    rw [Int.cast_negSucc, zpow_negSucc, neg_mul, ex_neg, ex_nsmul]

theorem ex_two_pi_i : ex (2 * ofR K.pi * cI' : CC K) = 1 := by
  have : (2 * ofR K.pi * cI' : CC K) = ((2 : Nat) : CC K) * (cI' * ofR K.pi) := by push_cast; ring
  rw [this, ex_nsmul, ex_ipi]; norm_num

theorem ex_int_period (m : Int) : ex ((m : CC K) * (2 * ofR K.pi * cI')) = 1 := by
  rw [ex_zsmul, ex_two_pi_i, one_zpow]

theorem ex_period {a b : CC K} (m : Int) (h : a = b + (m : CC K) * (2 * ofR K.pi * cI')) :
    ex a = ex b := by
  rw [h, ex_add, ex_int_period, mul_one]

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

theorem part4 : ∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
      (a1 a2 : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R),
      (IsCohomologous K g Γ a1 a2 →
        ∃ Φ : ((Fin g → K.R × K.R) → K.R × K.R) → ((Fin g → K.R × K.R) → K.R × K.R),
          (∀ θ, IsThetaFunction K g Γ a1 θ → IsThetaFunction K g Γ a2 (Φ θ)) ∧
          (∀ θ v, θ v = K.cZero ↔ Φ θ v = K.cZero)) ∧
      (∀ θ1 θ2, IsThetaFunction K g Γ a1 θ1 → IsThetaFunction K g Γ a2 θ2 →
        (∀ l v, Γ.mem l → a2 l v ≠ K.cZero → θ2 v ≠ K.cZero →
          K.cMul (θ1 (vecAdd K v l)) (K.cInv (θ2 (vecAdd K v l))) =
            K.cMul (mulCocycle K a1 (invCocycle K a2) l v)
                   (K.cMul (θ1 v) (K.cInv (θ2 v)))) ∧
        (a1 = a2 → ∀ l v, Γ.mem l → a1 l v ≠ K.cZero → θ2 v ≠ K.cZero →
          K.cMul (θ1 (vecAdd K v l)) (K.cInv (θ2 (vecAdd K v l))) =
            K.cMul (θ1 v) (K.cInv (θ2 v)))) := by
  intro K g Γ a1 a2
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hne, hrel⟩
    refine ⟨fun θ v => K.cMul (h v) (θ v), ?_, ?_⟩
    · intro θ hθ l v hl
      apply toC_inj
      simp only [toC_cMul]
      rw [hθ l v hl, hrel l v hl]
      simp only [toC_cMul, toC_cInv]
      have := toC_ne (hne v)
      field_simp
    · intro θ v
      constructor
      · intro e; apply toC_inj; simp only [toC_cMul, e, toC_cZero, mul_zero]
      · intro e
        have e2 := congrArg toC e
        simp only [toC_cMul, toC_cZero] at e2
        apply toC_inj
        rcases mul_eq_zero.mp e2 with h1 | h1
        · exact absurd h1 (toC_ne (hne v))
        · exact h1
  · intro θ1 θ2 h1 h2
    refine ⟨?_, ?_⟩
    · intro l v hl _ _
      apply toC_inj
      rw [h1 l v hl, h2 l v hl]
      simp only [toC_cMul, toC_cInv, mulCocycle, invCocycle]
      rw [mul_inv]; ring
    · rintro rfl l v hl ha _
      apply toC_inj
      rw [h1 l v hl, h2 l v hl]
      simp only [toC_cMul, toC_cInv]
      have := toC_ne ha
      rw [mul_inv]
      field_simp

end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

section
variable {K : ComplexExpSystem}

theorem cj_mul (a b : CC K) : cj (a * b) = cj a * cj b := by
  apply cc_ext <;> simp <;> ring
theorem cj_cj (a : CC K) : cj (cj a) = a := by
  apply cc_ext <;> simp
theorem cj_cI : cj (cI' : CC K) = - cI' := by
  apply cc_ext <;> simp
theorem cj_add (a b : CC K) : cj (a + b) = cj a + cj b := by
  apply cc_ext <;> simp; ring
theorem cj_ofR (r : K.R) : cj (ofR r : CC K) = ofR r := by
  apply cc_ext <;> simp
theorem mk_eq (a b : K.R) : (mk a b : CC K) = ofR a + ofR b * cI' := by
  apply cc_ext <;> simp
theorem cc_eta (u : CC K) : u = ofR (re u) + ofR (im u) * cI' := by
  apply cc_ext <;> simp

theorem vs_vs {g : Nat} (c d : K.R × K.R) (v : Fin g → K.R × K.R) :
    vecSmul K c (vecSmul K d v) = vecSmul K (K.cMul c d) v := by
  funext i; apply toC_inj; simp only [vecSmul, toC_cMul]; ring

theorem vs_add {g : Nat} (c : K.R × K.R) (u v : Fin g → K.R × K.R) :
    vecSmul K c (vecAdd K u v) = vecAdd K (vecSmul K c u) (vecSmul K c v) := by
  funext i; apply toC_inj; simp only [vecSmul, vecAdd, toC_cMul, toC_cAdd]; ring

theorem vs_decomp {g : Nat} (c : K.R × K.R) (v : Fin g → K.R × K.R) :
    vecSmul K c v = vecAdd K (vecSmul K (K.cReal c.1) v)
      (vecSmul K (K.cReal c.2) (vecSmul K K.cI v)) := by
  funext i; apply toC_inj
  simp only [vecSmul, vecAdd, toC_cMul, toC_cAdd, toC_cReal, toC_cI]
  have : toC c = ofR c.1 + ofR c.2 * cI' := cc_eta (toC c)
  rw [this]; ring

theorem vs_ii {g : Nat} (v : Fin g → K.R × K.R) :
    vecSmul K K.cI (vecSmul K K.cI v) = vecSmul K (K.cReal (-1)) v := by
  funext i; apply toC_inj
  simp only [vecSmul, toC_cMul, toC_cReal, toC_cI]
  rw [← mul_assoc, cI_sq, ofR_neg, ofR_one]

-- Hermitian form facts
theorem herm_smul_right {g : Nat} (H : HermitianForm K g) (c : K.R × K.R) (v w : Fin g → K.R × K.R) :
    toC (H.eval v (vecSmul K c w)) = cj (toC c) * toC (H.eval v w) := by
  rw [H.conj_symm, toC_cConj, H.smul_left, toC_cMul, cj_mul, H.conj_symm w v, toC_cConj]

-- Riemann form facts
theorem rf_smul {g : Nat} {Γ : Lattice K g} (E : RiemannForm K g Γ) (c : K.R × K.R)
    (v w : Fin g → K.R × K.R) :
    E.eval (vecSmul K c v) w = c.1 * E.eval v w + c.2 * E.eval (vecSmul K K.cI v) w := by
  rw [vs_decomp, E.add_left, E.smul_real_left, E.smul_real_left]; rfl

theorem rf_ii {g : Nat} {Γ : Lattice K g} (E : RiemannForm K g Γ) (v w : Fin g → K.R × K.R) :
    E.eval (vecSmul K K.cI (vecSmul K K.cI v)) w = - E.eval v w := by
  rw [vs_ii, E.smul_real_left]; simp

theorem part1 : ∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g),
      (∀ H : IntegralHermitianForm K g Γ,
        ∃ E : RiemannForm K g Γ,
          (∀ v w, E.eval v w = hermImEval K H.toHermitianForm v w) ∧
          (∀ v w, riemannHermEval K E v w = H.eval v w)) ∧
      (∀ E : RiemannForm K g Γ,
        ∃ H : IntegralHermitianForm K g Γ,
          (∀ v w, H.eval v w = riemannHermEval K E v w) ∧
          (∀ v w, hermImEval K H.toHermitianForm v w = E.eval v w)) := by
  intro K g Γ
  refine ⟨?_, ?_⟩
  · intro H
    refine ⟨{
      eval := fun v w => (H.eval v w).2
      add_left := fun u v w => by
        show im (toC (H.eval _ w)) = _
        rw [H.add_left, toC_cAdd, im_add]; rfl
      smul_real_left := fun r v w => by
        show im (toC (H.eval _ w)) = _
        rw [H.smul_left, toC_cMul, toC_cReal, im_mul]; simp
      skew := fun v w => by
        show im (toC (H.eval w v)) = _
        rw [H.conj_symm, toC_cConj, im_cj]; rfl
      cplx_compat := fun v w => by
        show im (toC (H.eval _ _)) = im (toC (H.eval v w))
        rw [H.smul_left, toC_cMul, herm_smul_right, toC_cI, cj_cI, ← mul_assoc]
        congr 1
        have : (cI' : CC K) * -cI' = 1 := by rw [mul_neg, cI_sq, neg_neg]
        rw [this, one_mul]
      int_on_lattice := fun v w hv hw => H.im_int v w hv hw }, fun v w => rfl, fun v w => ?_⟩
    apply toC_inj
    apply cc_ext
    · show im (toC (H.eval _ w)) = re (toC (H.eval v w))
      rw [H.smul_left, toC_cMul, toC_cI]; simp
    · rfl
  · intro E
    refine ⟨{
      eval := fun v w => (E.eval (vecSmul K K.cI v) w, E.eval v w)
      add_left := fun u v w => by
        rw [vs_add, E.add_left, E.add_left]; rfl
      smul_left := fun c v w => by
        apply toC_inj
        rw [vs_vs, ← cm8 K c K.cI, ← vs_vs, rf_smul, rf_smul E c, rf_ii]
        apply cc_ext <;> simp <;> ring
      conj_symm := fun v w => by
        apply toC_inj
        have e1 : E.eval (vecSmul K K.cI w) v = E.eval (vecSmul K K.cI v) w := by
          rw [← E.cplx_compat (vecSmul K K.cI w) v, rf_ii, E.skew]; simp
        apply cc_ext
        · simp only [toC_pair, re_mk, toC_cConj, re_cj]; exact e1
        · simp only [toC_pair, im_mk, toC_cConj, im_cj]; rw [E.skew]; rfl
      im_int := fun v w hv hw => E.int_on_lattice v w hv hw }, fun v w => rfl, fun v w => rfl⟩

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

section
variable {K : ComplexExpSystem}

theorem hf_add_left {g : Nat} (H : HermitianForm K g) (u v w : Fin g → K.R × K.R) :
    toC (H.eval (vecAdd K u v) w) = toC (H.eval u w) + toC (H.eval v w) := by
  rw [H.add_left]; rfl

theorem hf_symm {g : Nat} (H : HermitianForm K g) (v w : Fin g → K.R × K.R) :
    toC (H.eval w v) = cj (toC (H.eval v w)) := by
  rw [H.conj_symm]; rfl

theorem hf_add_right {g : Nat} (H : HermitianForm K g) (u v w : Fin g → K.R × K.R) :
    toC (H.eval u (vecAdd K v w)) = toC (H.eval u v) + toC (H.eval u w) := by
  rw [hf_symm, hf_add_left, cj_add, ← hf_symm, ← hf_symm]

@[simp] theorem re_intC (m : Int) : re ((m : CC K)) = (m : K.R) := by
  rw [← ofR_int]; rfl
@[simp] theorem im_intC (m : Int) : im ((m : CC K)) = 0 := by
  rw [← ofR_int]; rfl
@[simp] theorem re_two : re (2 : CC K) = 2 := by
  rw [← ofR_two]; rfl
@[simp] theorem im_two : im (2 : CC K) = 0 := by
  rw [← ofR_two]; rfl

theorem halfPi_eq : K.mul K.pi (K.inv K.two) = K.pi / 2 := by
  rw [ktwo, kinv _ two_ne_zero]; rfl

theorem unit_ne {u : K.R × K.R} (h : K.isUnitCircle u) : toC u ≠ 0 := by
  intro e
  have h2 := congrArg toC h
  simp only [toC_cMul, toC_cConj, toC_cOne, e, zero_mul] at h2
  exact zero_ne_one h2

theorem toC_pair_im (x : K.R) : toC ((K.zero, x) : K.R × K.R) = ofR x * cI' := by
  apply cc_ext <;> simp

theorem canon_toC {g : Nat} {Γ : Lattice K g} (D : AppellHumbertDatum K g Γ)
    (l v : Fin g → K.R × K.R) :
    toC (canonicalCocycle K D l v) = toC (D.α.val l) *
      ex (ofR K.pi * toC (D.H.eval v l) + ofR (K.pi / 2) * toC (D.H.eval l l)) := by
  simp only [canonicalCocycle, toC_cMul, toC_exp, toC_cAdd, toC_cReal]
  rw [halfPi_eq]

theorem mulLaw_toC {g : Nat} {Γ : Lattice K g} {H : IntegralHermitianForm K g Γ}
    (α : SemiCharacter K g Γ H) (l m : Fin g → K.R × K.R) (hl : Γ.mem l) (hm : Γ.mem m) :
    toC (α.val (vecAdd K l m)) = toC (α.val l) * toC (α.val m) *
      ex (ofR (K.pi * im (toC (H.eval l m))) * cI') := by
  rw [α.mul_law l m hl hm]
  simp only [toC_cMul, toC_exp]
  rw [toC_pair_im]; rfl

theorem canon_ne {g : Nat} {Γ : Lattice K g} (D : AppellHumbertDatum K g Γ)
    (l v : Fin g → K.R × K.R) (hl : Γ.mem l) : toC (canonicalCocycle K D l v) ≠ 0 := by
  rw [canon_toC]
  exact mul_ne_zero (unit_ne (D.α.unit l hl)) (ex_ne _)

theorem canon_cocycle {g : Nat} {Γ : Lattice K g} (D : AppellHumbertDatum K g Γ) :
    IsFactorOfAutomorphy K g Γ (canonicalCocycle K D) := by
  refine ⟨fun l v hl e => canon_ne D l v hl (by rw [e]; rfl), ?_⟩
  intro l m v hl hm
  apply toC_inj
  obtain ⟨n, hn⟩ := D.H.im_int l m hl hm
  rw [toC_cMul, canon_toC, canon_toC, canon_toC, mulLaw_toC D.α l m hl hm]
  simp only [hf_add_left, hf_add_right]
  have hX : im (toC (D.H.eval l m)) = (n : K.R) := by rw [← kint]; exact hn
  have hs := hf_symm D.H.toHermitianForm l m
  rw [hs]
  set X := toC (D.H.eval l m) with hXdef
  set A := toC (D.H.eval v l)
  set B := toC (D.H.eval v m)
  set P := toC (D.H.eval l l)
  set Q := toC (D.H.eval m m)
  have key : ofR (K.pi * im X) * cI' + (ofR K.pi * (A + B) + ofR (K.pi / 2) * (P + cj X + (X + Q))) =
      (ofR K.pi * (A + cj X) + ofR (K.pi / 2) * P + (ofR K.pi * B + ofR (K.pi / 2) * Q)) +
        (n : CC K) * (2 * ofR K.pi * cI') := by
    apply cc_ext
    · simp only [re_add, re_mul, im_mul, im_add, re_ofR, im_ofR, re_cI, im_cI, re_cj, im_cj, re_intC, im_intC,
        re_two, im_two, hX]
      ring
    · simp only [im_add, im_mul, re_mul, re_ofR, im_ofR, re_cI, im_cI, re_cj, im_cj, re_intC, im_intC,
        re_two, im_two, re_add, hX]
      ring
  calc toC (D.α.val l) * toC (D.α.val m) * ex (ofR (K.pi * im X) * cI') *
        ex (ofR K.pi * (A + B) + ofR (K.pi / 2) * (P + cj X + (X + Q)))
      = toC (D.α.val l) * toC (D.α.val m) * ex (ofR (K.pi * im X) * cI' +
        (ofR K.pi * (A + B) + ofR (K.pi / 2) * (P + cj X + (X + Q)))) := by
          rw [ex_add (ofR (K.pi * im X) * cI')]; ring
    _ = toC (D.α.val l) * toC (D.α.val m) * ex ((ofR K.pi * (A + cj X) + ofR (K.pi / 2) * P +
          (ofR K.pi * B + ofR (K.pi / 2) * Q))) := by rw [ex_period n key]
    _ = _ := by rw [ex_add (ofR K.pi * (A + cj X) + ofR (K.pi / 2) * P)]; ring

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

section
variable {K : ComplexExpSystem} {g : Nat} {Γ : Lattice K g}

theorem unit_toC {u : K.R × K.R} (h : K.isUnitCircle u) : toC u * cj (toC u) = 1 := by
  have := congrArg toC h
  simpa using this

theorem unit_of_toC {u : K.R × K.R} (h : toC u * cj (toC u) = 1) : K.isUnitCircle u := by
  apply toC_inj; simpa using h

def addH (H1 H2 : IntegralHermitianForm K g Γ) : IntegralHermitianForm K g Γ where
  eval v w := K.cAdd (H1.eval v w) (H2.eval v w)
  add_left u v w := by
    apply toC_inj
    simp only [toC_cAdd]
    rw [hf_add_left H1.toHermitianForm, hf_add_left H2.toHermitianForm]; ring
  smul_left c v w := by
    apply toC_inj
    rw [H1.smul_left, H2.smul_left]
    simp only [toC_cAdd, toC_cMul]; ring
  conj_symm v w := by
    apply toC_inj
    simp only [toC_cAdd, toC_cConj]
    rw [hf_symm H1.toHermitianForm v w, hf_symm H2.toHermitianForm v w, cj_add]
  im_int v w hv hw := by
    obtain ⟨n1, h1⟩ := H1.im_int v w hv hw
    obtain ⟨n2, h2⟩ := H2.im_int v w hv hw
    refine ⟨n1 + n2, ?_⟩
    show K.add (H1.eval v w).2 (H2.eval v w).2 = _
    rw [h1, h2, kint, kint, kint]; push_cast; rfl

theorem addH_toC (H1 H2 : IntegralHermitianForm K g Γ) (v w : Fin g → K.R × K.R) :
    toC ((addH H1 H2).eval v w) = toC (H1.eval v w) + toC (H2.eval v w) := rfl

def addD (D1 D2 : AppellHumbertDatum K g Γ) : AppellHumbertDatum K g Γ where
  H := addH D1.H D2.H
  α := {
    val := fun l => K.cMul (D1.α.val l) (D2.α.val l)
    unit := fun l hl => by
      apply unit_of_toC
      have h1 := unit_toC (D1.α.unit l hl)
      have h2 := unit_toC (D2.α.unit l hl)
      simp only [toC_cMul, cj_mul]
      linear_combination (toC (D2.α.val l) * cj (toC (D2.α.val l))) * h1 + h2
    mul_law := fun l m hl hm => by
      apply toC_inj
      simp only [toC_cMul]
      rw [mulLaw_toC D1.α l m hl hm, mulLaw_toC D2.α l m hl hm, toC_exp, toC_pair_im]
      have : ofR (K.mul K.pi ((addH D1.H D2.H).eval l m).2) * cI' =
          ofR (K.pi * im (toC (D1.H.eval l m))) * cI' + ofR (K.pi * im (toC (D2.H.eval l m))) * cI' := by
        apply cc_ext <;> simp [addH] <;> ring
      rw [this, ex_add]; ring }

theorem addD_toC (D1 D2 : AppellHumbertDatum K g Γ) (v w : Fin g → K.R × K.R) :
    toC ((addD D1 D2).H.eval v w) = toC (D1.H.eval v w) + toC (D2.H.eval v w) := rfl

theorem addD_canon (D1 D2 : AppellHumbertDatum K g Γ) (l v : Fin g → K.R × K.R) :
    canonicalCocycle K (addD D1 D2) l v =
      mulCocycle K (canonicalCocycle K D1) (canonicalCocycle K D2) l v := by
  apply toC_inj
  simp only [mulCocycle, toC_cMul]
  rw [canon_toC, canon_toC, canon_toC, addD_toC, addD_toC]
  have : toC ((addD D1 D2).α.val l) = toC (D1.α.val l) * toC (D2.α.val l) := rfl
  rw [this]
  rw [show ofR K.pi * (toC (D1.H.eval v l) + toC (D2.H.eval v l)) +
      ofR (K.pi / 2) * (toC (D1.H.eval l l) + toC (D2.H.eval l l)) =
      (ofR K.pi * toC (D1.H.eval v l) + ofR (K.pi / 2) * toC (D1.H.eval l l)) +
      (ofR K.pi * toC (D2.H.eval v l) + ofR (K.pi / 2) * toC (D2.H.eval l l)) by ring, ex_add]
  ring

def zeroH : IntegralHermitianForm K g Γ where
  eval _ _ := K.cZero
  add_left _ _ _ := by apply toC_inj; simp
  smul_left _ _ _ := by apply toC_inj; simp
  conj_symm _ _ := by
    apply toC_inj; simp only [toC_cConj, toC_cZero]; apply cc_ext <;> simp
  im_int _ _ _ _ := ⟨0, by rw [kint]; simp⟩

def charD (χ : LatticeChar K g Γ) : AppellHumbertDatum K g Γ where
  H := zeroH
  α := {
    val := χ.val
    unit := χ.unit
    mul_law := fun l m hl hm => by
      apply toC_inj
      rw [χ.map_add l m hl hm]
      simp only [toC_cMul, toC_exp]
      have : toC ((K.zero, K.mul K.pi ((zeroH : IntegralHermitianForm K g Γ).eval l m).2) : K.R × K.R) = 0 := by
        apply cc_ext <;> simp [zeroH, ComplexExpSystem.cZero]
      rw [this, ex_zero, mul_one] }

theorem charD_canon (χ : LatticeChar K g Γ) (l v : Fin g → K.R × K.R) :
    canonicalCocycle K (charD χ) l v = χ.val l := by
  apply toC_inj
  rw [canon_toC]
  have h0 : ∀ a b, toC ((charD χ).H.eval a b) = 0 := fun _ _ => rfl
  rw [h0, h0]; simp only [mul_zero, add_zero, ex_zero, mul_one]; rfl

def trivChar : LatticeChar K g Γ where
  val _ := K.cOne
  unit _ _ := by apply unit_of_toC; apply cc_ext <;> simp [cj]
  map_add _ _ _ _ := by apply toC_inj; simp

def smulD (D0 : AppellHumbertDatum K g Γ) : Nat → AppellHumbertDatum K g Γ
  | 0 => charD trivChar
  | k + 1 => addD (smulD D0 k) D0

theorem smulD_toC (D0 : AppellHumbertDatum K g Γ) (k : Nat) (v w : Fin g → K.R × K.R) :
    toC ((smulD D0 k).H.eval v w) = (k : CC K) * toC (D0.H.eval v w) := by
  induction k with
  | zero => show (0 : CC K) = _; simp
  | succ k ih => rw [smulD, addD_toC, ih]; push_cast; ring

theorem part2 : ∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g),
      (∀ D : AppellHumbertDatum K g Γ,
        IsFactorOfAutomorphy K g Γ (canonicalCocycle K D)) ∧
      (∀ D1 D2 : AppellHumbertDatum K g Γ,
        ∃ D12 : AppellHumbertDatum K g Γ,
          (∀ v w, D12.H.eval v w = K.cAdd (D1.H.eval v w) (D2.H.eval v w)) ∧
          (∀ l v, Γ.mem l →
            canonicalCocycle K D12 l v =
              mulCocycle K (canonicalCocycle K D1) (canonicalCocycle K D2) l v)) ∧
      (∀ χ : LatticeChar K g Γ,
        ∃ D : AppellHumbertDatum K g Γ,
          (∀ v w, D.H.eval v w = K.cZero) ∧
          (∀ l v, Γ.mem l → canonicalCocycle K D l v = χ.val l)) := by
  intro K g Γ
  refine ⟨canon_cocycle, fun D1 D2 => ⟨addD D1 D2, fun v w => rfl, fun l v _ => addD_canon D1 D2 l v⟩,
    fun χ => ⟨charD χ, fun v w => rfl, fun l v _ => charD_canon χ l v⟩⟩

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

section
variable {K : ComplexExpSystem}

noncomputable def EE (τ : CC K) (d : ℤ) (c : CC K) (mn : ℤ × ℤ) (z : CC K) : CC K :=
  -(2 * ofR K.pi * cI') * ((mn.2 : CC K) * ((d : CC K) * z - c)) -
    ofR K.pi * cI' * (((d * mn.2 * mn.2 : ℤ) : CC K) * τ)

theorem ofR_kint (m : ℤ) : (ofR (K.intCast m) : CC K) = (m : CC K) := by
  rw [kint, ofR_int]

theorem ell_toC (τ : K.R × K.R) (d : ℤ) (c : K.R × K.R) (mn : ℤ × ℤ) (z : K.R × K.R) :
    toC (ellipticCocycle K τ d c mn z) = ex (EE (toC τ) d (toC c) mn (toC z)) := by
  simp only [ellipticCocycle, toC_exp, toC_cSub, toC_cNeg, toC_cMul, toC_cReal, toC_cI, ofR_kint]
  congr 1
  rw [ktwo, kmul, ofR_mul, ofR_two]
  unfold EE; ring

theorem shift_toC (τ : K.R × K.R) (mn : ℤ × ℤ) (z : K.R × K.R) :
    toC (ellShift K τ mn z) = toC z + ((mn.1 : CC K) + (mn.2 : CC K) * toC τ) := by
  simp only [ellShift, toC_cAdd, toC_cMul, toC_cReal, ofR_kint]

theorem p5a (τ : K.R × K.R) (d : Int) (c : K.R × K.R) (mn1 mn2 : Int × Int) (z : K.R × K.R) :
    ellipticCocycle K τ d c (mn1.1 + mn2.1, mn1.2 + mn2.2) z =
      K.cMul (ellipticCocycle K τ d c mn1 (ellShift K τ mn2 z)) (ellipticCocycle K τ d c mn2 z) := by
  apply toC_inj
  rw [toC_cMul, ell_toC, ell_toC, ell_toC, shift_toC, ← ex_add]
  apply ex_period (d * mn1.2 * mn2.1)
  unfold EE; push_cast; ring

theorem p5b (τ : K.R × K.R) (d : Int) (c : K.R × K.R) (k l : Int) :
    let c' := K.cAdd c (K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ))
    let h := fun z =>
      K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)
    ∀ mn z, ellipticCocycle K τ d c' mn z =
      K.cMul (ellipticCocycle K τ d c mn z)
             (K.cMul (h (ellShift K τ mn z)) (K.cInv (h z))) := by
  intro c' h mn z
  apply toC_inj
  simp only [c', h, toC_cMul, toC_cInv, toC_exp, ell_toC, toC_cAdd, toC_cReal, toC_cI, shift_toC,
    ofR_kint]
  rw [← ex_neg, ← ex_add, ← ex_add]
  apply ex_period (mn.2 * k - l * mn.1)
  rw [ktwo, kmul, kmul, ofR_mul, ofR_mul, ofR_two, ofR_kint]
  unfold EE; push_cast; ring

theorem sub_shift (τ : K.R × K.R) (mn : ℤ × ℤ) (z p : K.R × K.R) :
    K.cSub (ellShift K τ mn z) p = ellShift K τ mn (K.cSub z p) := by
  apply toC_inj; simp only [toC_cSub, shift_toC]; ring

theorem divAJ_toC (D : EllipticDivisor K) (k : ℤ) (p : K.R × K.R) :
    toC (divAJ K ((k, p) :: D)) = (k : CC K) * toC p + toC (divAJ K D) := by
  simp only [divAJ, toC_cAdd, toC_cMul, toC_cReal, ofR_kint]

theorem p5c_core (τ : K.R × K.R) (ϑ : (K.R × K.R) → K.R × K.R)
    (hϑ : ∀ mn z, ϑ (ellShift K τ mn z) = K.cMul (ellipticCocycle K τ 1 K.cZero mn z) (ϑ z)) :
    ∀ (D : EllipticDivisor K) (mn : Int × Int) (z : K.R × K.R),
      thetaProduct K ϑ D (ellShift K τ mn z) =
        K.cMul (ellipticCocycle K τ (divDeg D) (divAJ K D) mn z) (thetaProduct K ϑ D z) := by
  intro D
  induction D with
  | nil =>
    intro mn z
    apply toC_inj
    simp only [thetaProduct, toC_cMul, toC_cOne, ell_toC, divDeg, divAJ, toC_cZero]
    have : EE (toC τ) 0 (0 : CC K) mn (toC z) = 0 := by unfold EE; push_cast; ring
    rw [this, ex_zero, mul_one]
  | cons kp rest ih =>
    intro mn z
    obtain ⟨k, p⟩ := kp
    apply toC_inj
    simp only [thetaProduct]
    rw [sub_shift, hϑ, ih]
    simp only [toC_cMul, toC_cIntPow, ell_toC]
    rw [divAJ_toC, mul_zpow, ← ex_zsmul]
    simp only [divDeg]
    have : (k : CC K) * EE (toC τ) 1 (toC K.cZero) mn (toC (K.cSub z p)) +
        EE (toC τ) (divDeg rest) (toC (divAJ K rest)) mn (toC z) =
        EE (toC τ) (k + divDeg rest) ((k : CC K) * toC p + toC (divAJ K rest)) mn (toC z) := by
      simp only [toC_cSub, toC_cZero]
      unfold EE; push_cast; ring
    rw [← this, ex_add]; ring

theorem part5 : ∀ (K : ComplexExpSystem) (τ : K.R × K.R),
      (∀ (d : Int) (c : K.R × K.R) (mn1 mn2 : Int × Int) (z : K.R × K.R),
        ellipticCocycle K τ d c (mn1.1 + mn2.1, mn1.2 + mn2.2) z =
          K.cMul (ellipticCocycle K τ d c mn1 (ellShift K τ mn2 z))
                 (ellipticCocycle K τ d c mn2 z)) ∧
      (∀ (d : Int) (c : K.R × K.R) (k l : Int),
        let c' := K.cAdd c (K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ))
        let h := fun z =>
          K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)
        ∀ mn z, ellipticCocycle K τ d c' mn z =
          K.cMul (ellipticCocycle K τ d c mn z)
                 (K.cMul (h (ellShift K τ mn z)) (K.cInv (h z)))) ∧
      (∀ (ϑ : (K.R × K.R) → K.R × K.R),
        (∀ mn z, ϑ (ellShift K τ mn z) = K.cMul (ellipticCocycle K τ 1 K.cZero mn z) (ϑ z)) →
        (∀ (D : EllipticDivisor K) (mn : Int × Int) (z : K.R × K.R),
          (∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero) →
          thetaProduct K ϑ D (ellShift K τ mn z) =
            K.cMul (ellipticCocycle K τ (divDeg D) (divAJ K D) mn z)
                   (thetaProduct K ϑ D z)) ∧
        (∀ (d : Int) (c : K.R × K.R),
          ∃ D : EllipticDivisor K,
            divDeg D = d ∧
            divAJ K D = c ∧
            ∀ mn z, ϑ z ≠ K.cZero → ϑ (K.cSub z c) ≠ K.cZero →
              thetaProduct K ϑ D (ellShift K τ mn z) =
                K.cMul (ellipticCocycle K τ d c mn z) (thetaProduct K ϑ D z)) ∧
        (∀ (D : EllipticDivisor K) (k l : Int),
          divDeg D = 0 →
          divAJ K D = K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ) →
          let f := fun z =>
            K.cMul
              (K.exp (K.cNeg (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)))
              (thetaProduct K ϑ D z)
          ∀ mn z, (∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero) →
            f (ellShift K τ mn z) = f z)) := by
  intro K τ
  refine ⟨p5a τ, p5b τ, fun ϑ hϑ => ⟨fun D mn z _ => p5c_core τ ϑ hϑ D mn z, ?_, ?_⟩⟩
  · intro d c
    have hdeg : divDeg ([(d - 1, K.cZero), (1, c)] : EllipticDivisor K) = d := by
      simp only [divDeg]; ring
    have hAJ : divAJ K ([(d - 1, K.cZero), (1, c)] : EllipticDivisor K) = c := by
      apply toC_inj
      rw [divAJ_toC, divAJ_toC]
      simp only [divAJ, toC_cZero]; push_cast; ring
    refine ⟨[(d - 1, K.cZero), (1, c)], hdeg, hAJ, fun mn z _ _ => ?_⟩
    rw [p5c_core τ ϑ hϑ, hdeg, hAJ]
  · intro D k l hdeg hAJ f mn z _
    apply toC_inj
    simp only [f, toC_cMul, toC_exp, toC_cNeg, toC_cReal, toC_cI]
    rw [p5c_core τ ϑ hϑ, hdeg, hAJ, toC_cMul, ell_toC, ← mul_assoc, ← ex_add]
    congr 1
    apply ex_period (mn.2 * k - l * mn.1)
    simp only [toC_cAdd, toC_cMul, toC_cReal, ofR_kint, shift_toC]
    rw [ktwo, kmul, kmul, ofR_mul, ofR_mul, ofR_two, ofR_kint]
    unfold EE; push_cast; ring

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

section
variable {K : ComplexExpSystem} {g : Nat}

def toV (v : Fin g → K.R × K.R) : Fin g → CC K := fun i => toC (v i)
def ofV (a : Fin g → CC K) : Fin g → K.R × K.R := fun i => ofC (a i)

noncomputable def Hc (H : HermitianForm K g) (a b : Fin g → CC K) : CC K :=
  toC (H.eval (ofV a) (ofV b))

theorem Hc_add (H : HermitianForm K g) (a b w : Fin g → CC K) :
    Hc H (a + b) w = Hc H a w + Hc H b w := by
  unfold Hc
  rw [← hf_add_left]; rfl

theorem Hc_smul (H : HermitianForm K g) (c : CC K) (a w : Fin g → CC K) :
    Hc H (c • a) w = c * Hc H a w := by
  unfold Hc
  have := H.smul_left (ofC c) (ofV a) (ofV w)
  exact congrArg toC this

theorem Hc_symm (H : HermitianForm K g) (a b : Fin g → CC K) : Hc H b a = cj (Hc H a b) := by
  unfold Hc; rw [hf_symm]

theorem Hc_zero (H : HermitianForm K g) (w : Fin g → CC K) : Hc H 0 w = 0 := by
  have := Hc_add H 0 0 w
  rw [add_zero] at this
  linear_combination -this

theorem Hc_sum_left (H : HermitianForm K g) (s : Finset (Fin g)) (f : Fin g → Fin g → CC K)
    (w : Fin g → CC K) : Hc H (∑ i ∈ s, f i) w = ∑ i ∈ s, Hc H (f i) w := by
  induction s using Finset.induction_on with
  | empty => simp [Hc_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Hc_add, ih]

theorem Hc_sum_right (H : HermitianForm K g) (s : Finset (Fin g)) (f : Fin g → Fin g → CC K)
    (w : Fin g → CC K) : Hc H w (∑ i ∈ s, f i) = ∑ i ∈ s, Hc H w (f i) := by
  rw [Hc_symm, Hc_sum_left]
  induction s using Finset.induction_on with
  | empty => simp [cj]; apply cc_ext <;> simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cj_add, ih, ← Hc_symm]

theorem Hc_smul_right (H : HermitianForm K g) (c : CC K) (a w : Fin g → CC K) :
    Hc H w (c • a) = cj c * Hc H w a := by
  rw [Hc_symm, Hc_smul, cj_mul, ← Hc_symm]

noncomputable def eb (i : Fin g) : Fin g → CC K := Pi.single i 1

theorem decomp (a : Fin g → CC K) : a = ∑ i, a i • eb i := by
  funext j
  simp [eb, Finset.sum_apply, Pi.single_apply]

theorem Hc_expand (H : HermitianForm K g) (a : Fin g → CC K) :
    Hc H a a = ∑ i, ∑ j, a i * cj (a j) * Hc H (eb i) (eb j) := by
  conv_lhs => rw [decomp a]
  rw [Hc_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hc_smul, Hc_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hc_smul_right]; ring

theorem re_sum (s : Finset (Fin g)) (f : Fin g → CC K) : re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, re_add, ih]

theorem term_bound (x y h : CC K) :
    -((|re h| + |im h|) * ((re x ^ 2 + im x ^ 2) + (re y ^ 2 + im y ^ 2))) ≤ re (x * cj y * h) := by
  set S := (re x ^ 2 + im x ^ 2) + (re y ^ 2 + im y ^ 2)
  have hS : 0 ≤ S := by positivity
  have e : re (x * cj y * h) = (re x * re y + im x * im y) * re h - (im x * re y - re x * im y) * im h := by
    simp only [re_mul, im_mul, re_cj, im_cj]; ring
  have h1 : |re x * re y + im x * im y| ≤ S / 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (re x + re y), sq_nonneg (im x + im y)],
     by nlinarith [sq_nonneg (re x - re y), sq_nonneg (im x - im y)]⟩
  have h2 : |im x * re y - re x * im y| ≤ S / 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (im x + re y), sq_nonneg (re x - im y)],
     by nlinarith [sq_nonneg (im x - re y), sq_nonneg (re x + im y)]⟩
  have t1 : -((re x * re y + im x * im y) * re h) ≤ S / 2 * |re h| := by
    calc -((re x * re y + im x * im y) * re h) ≤ |(re x * re y + im x * im y) * re h| := neg_le_abs _
      _ = |re x * re y + im x * im y| * |re h| := abs_mul _ _
      _ ≤ S / 2 * |re h| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have t2 : (im x * re y - re x * im y) * im h ≤ S / 2 * |im h| := by
    calc (im x * re y - re x * im y) * im h ≤ |(im x * re y - re x * im y) * im h| := le_abs_self _
      _ = |im x * re y - re x * im y| * |im h| := abs_mul _ _
      _ ≤ S / 2 * |im h| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have t3 : 0 ≤ S * (|re h| + |im h|) := by positivity
  rw [e]
  nlinarith

noncomputable def Nv (a : Fin g → CC K) : K.R := ∑ i, (re (a i) ^ 2 + im (a i) ^ 2)

theorem Nv_nonneg (a : Fin g → CC K) : 0 ≤ Nv a := by
  unfold Nv; positivity

theorem Ni_le (a : Fin g → CC K) (i : Fin g) : re (a i) ^ 2 + im (a i) ^ 2 ≤ Nv a := by
  unfold Nv
  exact Finset.single_le_sum (f := fun i => re (a i) ^ 2 + im (a i) ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i)

theorem herm_lower (H : HermitianForm K g) : ∃ M : K.R, 0 ≤ M ∧
    ∀ a : Fin g → CC K, -(M * Nv a) ≤ re (Hc H a a) := by
  refine ⟨2 * ∑ i, ∑ j, (|re (Hc H (eb i) (eb j))| + |im (Hc H (eb i) (eb j))|), by positivity, ?_⟩
  intro a
  rw [Hc_expand, re_sum]
  simp only [re_sum]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have tb := term_bound (a i) (a j) (Hc H (eb i) (eb j))
  have hi := Ni_le a i
  have hj := Ni_le a j
  have hc : 0 ≤ |re (Hc H (eb i) (eb j))| + |im (Hc H (eb i) (eb j))| := by positivity
  nlinarith

end
end OMA.P397595
namespace OMA.P397595
open OMA.S_mo_397595

section
variable {K : ComplexExpSystem}

theorem finSumR_eq : ∀ {g : Nat} (f : Fin g → K.R), finSumR K f = ∑ i, f i
  | 0, f => by simp [finSumR]
  | n + 1, f => by rw [Fin.sum_univ_castSucc, ← finSumR_eq]; rfl

theorem vecNormSq_eq {g : Nat} (v : Fin g → K.R × K.R) : vecNormSq K v = Nv (toV v) := by
  unfold vecNormSq Nv
  rw [finSumR_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ComplexExpSystem.cNormSq, kadd, kmul, toV, re_toC, im_toC]; ring

@[simp] theorem re_natC (n : Nat) : re ((n : CC K)) = (n : K.R) := by
  rw [← ofR_nat]; rfl
@[simp] theorem im_natC (n : Nat) : im ((n : CC K)) = 0 := by
  rw [← ofR_nat]; rfl

theorem Nv_pos {g : Nat} (v : Fin g → K.R × K.R) (h : ∃ i, v i ≠ K.cZero) : 0 < Nv (toV v) := by
  obtain ⟨i, hi⟩ := h
  have h1 := c_normSq_ne (toC (v i)) (toC_ne hi)
  have h2 : 0 ≤ re (toC (v i)) * re (toC (v i)) + im (toC (v i)) * im (toC (v i)) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h3 := Ni_le (toV v) i
  simp only [toV] at h3
  have h4 : 0 < re (toC (v i)) * re (toC (v i)) + im (toC (v i)) * im (toC (v i)) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  nlinarith

theorem part3 : ∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
      (D0 : AppellHumbertDatum K g Γ),
      IsCoercivePolarization K g Γ D0.H →
      ∀ D : AppellHumbertDatum K g Γ,
        ∃ D1 D2 : AppellHumbertDatum K g Γ,
          IsPositiveDefinite K g D1.H.toHermitianForm ∧
          IsPositiveDefinite K g D2.H.toHermitianForm ∧
          ∀ l v, Γ.mem l →
            canonicalCocycle K D l v =
              mulCocycle K (canonicalCocycle K D1) (invCocycle K (canonicalCocycle K D2)) l v := by
  intro K g Γ D0 hco D
  obtain ⟨c, hc, hcv⟩ := hco
  have hc' : (0 : K.R) < c := (klt _ _).mp hc
  have hcv' : ∀ v, c * Nv (toV v) ≤ re (toC (D0.H.eval v v)) := by
    intro v; have := hcv v; rw [← vecNormSq_eq]; exact this
  obtain ⟨M, hM0, hM⟩ := herm_lower D.H.toHermitianForm
  obtain ⟨n, hn⟩ := K.archimedean ((M + 1) / c)
  have hn' : (M + 1) / c ≤ (n : K.R) := by rw [← raw_nat]; exact hn
  have hkc : M + 1 ≤ ((n + 1 : Nat) : K.R) * c := by
    rw [div_le_iff₀ hc'] at hn'
    push_cast; nlinarith
  have hk0 : (0 : K.R) < ((n + 1 : Nat) : K.R) := by positivity
  refine ⟨addD D (smulD D0 (n + 1)), smulD D0 (n + 1), ?_, ?_, ?_⟩
  · intro v hv
    rw [klt]
    have hN := Nv_pos v hv
    have e1 : (((addD D (smulD D0 (n + 1))).H.eval v v).1 : K.R) =
        re (toC (D.H.eval v v)) + ((n + 1 : Nat) : K.R) * re (toC (D0.H.eval v v)) := by
      show re (toC ((addD D (smulD D0 (n + 1))).H.eval v v)) = _
      rw [addD_toC, smulD_toC, re_add, re_mul, re_natC, im_natC, zero_mul, sub_zero]
    show (0 : K.R) < _
    rw [e1]
    have a1 := hM (toV v)
    have a2 := hcv' v
    have a3 : ((n + 1 : Nat) : K.R) * (c * Nv (toV v)) ≤
        ((n + 1 : Nat) : K.R) * re (toC (D0.H.eval v v)) :=
      mul_le_mul_of_nonneg_left a2 hk0.le
    have a4 : Hc D.H.toHermitianForm (toV v) (toV v) = toC (D.H.eval v v) := rfl
    rw [a4] at a1
    nlinarith
  · intro v hv
    rw [klt]
    have hN := Nv_pos v hv
    show (0 : K.R) < re (toC ((smulD D0 (n + 1)).H.eval v v))
    rw [smulD_toC, re_mul, re_natC, im_natC, zero_mul, sub_zero]
    have a2 := hcv' v
    have : 0 < c * Nv (toV v) := mul_pos hc' hN
    have := mul_pos hk0 this
    nlinarith
  · intro l v hl
    apply toC_inj
    simp only [mulCocycle, invCocycle, toC_cMul, toC_cInv]
    rw [addD_canon]
    simp only [mulCocycle, toC_cMul]
    have := canon_ne (smulD D0 (n + 1)) l v hl
    field_simp

end
end OMA.P397595

open OMA.P397595 in
theorem OMA.solution : type_of% @OMA.S_mo_397595.main :=
  ⟨part1, part2, part3, part4, part5⟩
