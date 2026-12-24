import OMAStatements.S_mo_262955
import Mathlib

open OMA.S_mo_262955

namespace Kaplan

variable (M : IntMod)

local instance : Std.Associative M.add := ⟨M.add_assoc⟩
local instance : Std.Commutative M.add := ⟨M.add_comm⟩

lemma az (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma cancel {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c := by
  have e := congrArg (M.add (M.neg a)) h
  rwa [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg a), M.add_neg_cancel,
    M.zero_add, M.zero_add] at e

lemma twice (x : M.carrier) : M.smul 2 x = M.add x x := by
  rw [show (2 : ℤ) = 1 + 1 by rfl, M.add_smul, M.one_smul]

variable (L : HTypeLieAlg)

lemma bz (x : L.V.carrier) : L.bracket L.V.zero x = L.Z.zero := by
  apply cancel L.Z (a := L.bracket L.V.zero x)
  rw [← L.bracket_add_left, L.V.zero_add, az]

lemma zb (x : L.V.carrier) : L.bracket x L.V.zero = L.Z.zero := by
  apply cancel L.Z (a := L.bracket x L.V.zero)
  rw [← L.bracket_add_right, L.V.zero_add, az]

lemma alt (x y : L.V.carrier) :
    L.Z.add (L.bracket x y) (L.bracket y x) = L.Z.zero := by
  have h := L.bracket_self (L.V.add x y)
  rwa [L.bracket_add_left, L.bracket_add_right, L.bracket_add_right,
    L.bracket_self, L.bracket_self, L.Z.zero_add, az] at h

lemma bn (x y : L.V.carrier) : L.bracket x (L.V.neg y) = L.bracket y x := by
  apply cancel L.Z (a := L.bracket x y)
  rw [← L.bracket_add_right, L.V.add_neg_cancel, zb, alt]

lemma iz (z : L.Z.carrier) : L.ipZ L.Z.zero z = 0 := by
  have h := L.ipZ_add_left L.Z.zero L.Z.zero z
  rw [L.Z.zero_add] at h
  omega

lemma skew (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) y = -L.ipV x (L.J z y) := by
  rw [L.ipV_symm x, L.J_adj, L.J_adj, L.ipZ_symm z, L.ipZ_symm z]
  have h := L.ipZ_add_left (L.bracket x y) (L.bracket y x) z
  rw [alt, iz] at h
  omega

lemma compJ (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y := by
  rw [skew, L.J_sq, L.ipV_symm x, L.ipV_smul_left, L.ipV_symm y]
  ring

lemma pairJ (z : L.Z.carrier) (x : L.V.carrier) :
    L.ipZ (L.bracket x (L.J z x)) z = L.ipZ z z * L.ipV x x := by
  rw [L.ipZ_symm, ← L.J_adj, compJ]

lemma cliff (z w : L.Z.carrier) (x : L.V.carrier) :
    L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) =
      L.V.smul (-(2 * L.ipZ z w)) x := by
  have h := L.J_sq (L.Z.add z w) x
  simp only [L.J_add_left, L.J_add_right, L.J_sq, L.ipZ_add_left] at h
  rw [L.ipZ_symm z (L.Z.add z w), L.ipZ_symm w (L.Z.add z w),
    L.ipZ_add_left, L.ipZ_add_left, L.ipZ_symm w z] at h
  rw [show -(L.ipZ z z + L.ipZ z w + (L.ipZ z w + L.ipZ w w)) =
    (-L.ipZ z z + -L.ipZ w w) + -(2 * L.ipZ z w) by ring,
    L.V.add_smul, L.V.add_smul] at h
  apply cancel L.V (a := L.V.add (L.V.smul (-L.ipZ z z) x) (L.V.smul (-L.ipZ w w) x))
  rw [← h]
  ac_rfl

lemma comm (p q : HTypeElem L) :
    hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1)) := by
  have e : L.V.add (L.V.add p.1 q.1) (L.V.neg p.1) = q.1 := by
    rw [L.V.add_comm p.1, L.V.add_assoc, L.V.add_neg_cancel, az]
  simp only [hComm, hMul, hInv, e, L.V.add_neg_cancel, L.bracket_add_left,
    bn, L.bracket_self, L.Z.zero_add, az, twice, Prod.mk.injEq, true_and]
  calc
    _ = L.Z.add (L.Z.add (L.Z.add p.2 (L.Z.neg p.2)) (L.Z.add q.2 (L.Z.neg q.2)))
        (L.Z.add (L.bracket p.1 q.1) (L.bracket p.1 q.1)) := by ac_rfl
    _ = _ := by rw [L.Z.add_neg_cancel, L.Z.add_neg_cancel, L.Z.zero_add, L.Z.zero_add]

lemma center (hd : IsPosDef L) (hne : ∃ z : L.Z.carrier, z ≠ L.Z.zero)
    (p : HTypeElem L) :
    (∀ q : HTypeElem L, hMul L p q = hMul L q p) ↔ p.1 = L.V.zero := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hne
    let y := L.J z p.1
    have e := congrArg Prod.snd (h (y, L.Z.zero))
    simp only [hMul, az, L.Z.zero_add] at e
    have a := L.ipZ_add_left (L.bracket p.1 y) (L.bracket y p.1) z
    rw [alt, iz, ← cancel L.Z e] at a
    apply hd.1
    have b : L.ipZ (L.bracket p.1 y) z = 0 := by omega
    rw [show y = L.J z p.1 by rfl, pairJ] at b
    exact (mul_eq_zero.mp b).resolve_left (fun f => hz (hd.2 z f))
  · intro h q
    simp only [hMul, h, bz, zb, L.V.zero_add, az, L.Z.add_comm]

lemma ivR (a : ℤ) (x y : L.V.carrier) :
    L.ipV x (L.V.smul a y) = a * L.ipV x y := by
  rw [L.ipV_symm, L.ipV_smul_left, L.ipV_symm y]

lemma izR (a : ℤ) (x y : L.Z.carrier) :
    L.ipZ x (L.Z.smul a y) = a * L.ipZ x y := by
  rw [L.ipZ_symm, L.ipZ_smul_left, L.ipZ_symm y]

lemma grad (p : HTypeElem L) :
    L.ipV (kaplanGrad L p) (kaplanGrad L p) = L.ipV p.1 p.1 * koranyi4 L p := by
  have ha (x y z : L.V.carrier) :
      L.ipV x (L.V.add y z) = L.ipV x y + L.ipV x z := by
    rw [L.ipV_symm, L.ipV_add_left, L.ipV_symm y, L.ipV_symm z]
  have h := skew L p.2 p.1 p.1
  rw [L.ipV_symm p.1] at h
  have hz : L.ipV (L.J p.2 p.1) p.1 = 0 := by omega
  simp only [kaplanGrad, koranyi4, L.ipV_add_left, ha, L.ipV_smul_left, ivR,
    compJ, hz, L.ipV_symm p.1 (L.J p.2 p.1)]
  ring

abbrev modOf (A : Type) [AddCommGroup A] : IntMod where
  carrier := A
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := fun (a : ℤ) x => a • x
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ

def flat (A : Type) [AddCommGroup A] (f : A → A → ℤ)
    (hs : ∀ x y, f x y = f y x)
    (ha : ∀ x y z, f (x + y) z = f x z + f y z)
    (hm : ∀ (a : ℤ) x y, f (a • x) y = a * f x y) : HTypeLieAlg where
  V := modOf Unit
  Z := modOf A
  ipV := fun _ _ => 0
  ipZ := f
  ipV_symm := by intros; rfl
  ipV_add_left := by intros; rfl
  ipV_smul_left := by intros; exact (mul_zero _).symm
  ipZ_symm := hs
  ipZ_add_left := ha
  ipZ_smul_left := hm
  bracket := fun _ _ => (0 : A)
  bracket_self := by intros; rfl
  bracket_add_left := by intros; exact (zero_add (0 : A)).symm
  bracket_add_right := by intros; exact (zero_add (0 : A)).symm
  bracket_smul_left := by intro a x y; exact (smul_zero a : a • (0 : A) = 0).symm
  J := fun _ _ => ()
  J_add_left := by intros; rfl
  J_add_right := by intros; rfl
  J_smul_right := by intros; rfl
  J_adj := by
    intro z x y
    change 0 = f z 0
    rw [hs]
    have h := ha 0 0 z
    rw [zero_add] at h
    omega
  J_sq := by intros; rfl

def line := flat ℤ (· * ·) mul_comm add_mul (by intros; simp [mul_assoc])

abbrev Triple := ℤ × ℤ × ℤ

def dot (x y : Triple) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def space := flat Triple dot
  (by intros; unfold dot; ring)
  (by intros; simp [dot]; ring)
  (by intros; simp [dot]; ring)

lemma positive : IsPosDef space := by
  constructor
  · intro x _; rfl
  · change ∀ x : Triple, dot x x = 0 → x = 0
    rintro ⟨a,b,c⟩ h
    change a*a + b*b + c*c = 0 at h
    have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst a b c
    rfl

lemma brR (t : ℤ) (x y : L.V.carrier) :
    L.bracket x (L.V.smul t y) = L.Z.smul t (L.bracket x y) := by
  apply cancel L.Z (a := L.bracket (L.V.smul t y) x)
  rw [alt, L.bracket_smul_left, ← L.Z.smul_add, alt]
  have e := L.Z.smul_add t L.Z.zero L.Z.zero
  rw [L.Z.zero_add] at e
  apply cancel L.Z (a := L.Z.smul t L.Z.zero)
  rw [az, ← e]

end Kaplan

open Kaplan

theorem OMA.solution : type_of% @OMA.S_mo_262955.main := by
  refine ⟨fun L => ⟨skew L, cliff L, compJ L, pairJ L⟩, ?_, ?_, ?_⟩
  · intro L
    refine ⟨?_, ?_, comm L, ?_, center L⟩
    · intro p q r
      simp only [hMul, L.bracket_add_left, L.bracket_add_right, L.V.add_assoc,
        Prod.mk.injEq, true_and]
      letI : Std.Associative L.Z.add := ⟨L.Z.add_assoc⟩
      letI : Std.Commutative L.Z.add := ⟨L.Z.add_comm⟩
      ac_rfl
    · intro p
      have n (M : IntMod) (x : M.carrier) : M.add (M.neg x) x = M.zero := by
        rw [M.add_comm, M.add_neg_cancel]
      have b : L.bracket (L.V.neg p.1) p.1 = L.Z.zero := by
        have e := alt L p.1 (L.V.neg p.1)
        rwa [bn, L.bracket_self, L.Z.zero_add] at e
      simp only [hMul, hOne, hInv, bz, zb, bn, b, L.bracket_self, L.V.zero_add,
        L.Z.zero_add, az, L.V.add_neg_cancel, L.Z.add_neg_cancel, n, Prod.mk.eta,
        and_self]
    · intro p q r
      rw [Kaplan.comm, Kaplan.comm]
      simp only [bz, twice, L.Z.zero_add, hOne]
  · intro L t p q
    refine ⟨?_, ?_, grad L p⟩
    · simp only [hDilate, hMul, L.V.smul_add, L.Z.smul_add,
        L.bracket_smul_left, brR, L.Z.mul_smul]
    · simp only [koranyi4, hDilate, L.ipV_smul_left, L.ipZ_smul_left, ivR, izR]
      ring
  · refine ⟨line, space, ⟨?_, ?_⟩, ?_, positive, ?_⟩
    · intro x _; rfl
    · change ∀ x : ℤ, x * x = 0 → x = 0
      simp
    · refine ⟨(1 : ℤ), by change (1 : ℤ) ≠ 0; decide, ?_⟩
      change ∀ z : ℤ, ∃ c : ℤ, z = c • (1 : ℤ)
      intro z
      exact ⟨z, by simp⟩
    · refine ⟨((1,0,0) : Triple), ((0,1,0) : Triple), ((0,0,1) : Triple),
        rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro a b c
      change a • ((1,0,0) : Triple) + b • ((0,1,0) : Triple) +
        c • ((0,0,1) : Triple) = (0,0,0) → _
      simp
