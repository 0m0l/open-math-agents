import OMAStatements.S_mo_14860
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_14860

namespace OMA.MoG14860

theorem azmul (A : AssocAlg) (x : A.car) : A.mul A.zero x = A.zero := by
  have h1 : A.add (A.mul A.zero x) (A.mul A.zero x) = A.add (A.mul A.zero x) A.zero := by
    rw [← A.right_distrib, A.zero_add, A.add_zero]
  have h2 := congrArg (A.add (A.neg (A.mul A.zero x))) h1
  rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg _) _, A.add_neg_cancel,
      A.zero_add, A.zero_add] at h2
  exact h2

theorem amulz (A : AssocAlg) (x : A.car) : A.mul x A.zero = A.zero := by
  have h1 : A.add (A.mul x A.zero) (A.mul x A.zero) = A.add (A.mul x A.zero) A.zero := by
    rw [← A.left_distrib, A.zero_add, A.add_zero]
  have h2 := congrArg (A.add (A.neg (A.mul x A.zero))) h1
  rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg _) _, A.add_neg_cancel,
      A.zero_add, A.zero_add] at h2
  exact h2

instance instRingCar (A : AssocAlg) : Ring A.car where
  add := A.add
  zero := A.zero
  neg := A.neg
  mul := A.mul
  one := A.one
  sub := A.sub
  sub_eq_add_neg := fun _ _ => rfl
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := fun x => by
    show A.add (A.neg x) x = A.zero
    rw [A.add_comm]; exact A.add_neg_cancel x
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one
  left_distrib := A.left_distrib
  right_distrib := A.right_distrib
  zero_mul := azmul A
  mul_zero := amulz A
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)


theorem add_d (A : AssocAlg) (x y : A.car) : A.add x y = x + y := rfl
theorem mul_d (A : AssocAlg) (x y : A.car) : A.mul x y = x * y := rfl
theorem neg_d (A : AssocAlg) (x : A.car) : A.neg x = -x := rfl
theorem sub_d (A : AssocAlg) (x y : A.car) : A.sub x y = x - y := rfl
theorem zero_d (A : AssocAlg) : A.zero = 0 := rfl
theorem one_d (A : AssocAlg) : A.one = 1 := rfl

theorem isDer_iff (A : AssocAlg) (f : A.car → A.car) : IsDer A f ↔
    ((∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, f (x * y) = x * f y + f x * y)) := Iff.rfl

theorem isCenter_iff (A : AssocAlg) (a : A.car) : IsCenter A a ↔ ∀ x, a * x = x * a := Iff.rfl

theorem dzero {R : Type} [Ring R] (f : R → R) (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have := h 0 0
  simpa using this

theorem dneg {R : Type} [Ring R] (f : R → R) (h : ∀ x y, f (x + y) = f x + f y) (x : R) :
    f (-x) = -f x := by
  have := h x (-x)
  rw [add_neg_cancel, dzero f h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem dsub {R : Type} [Ring R] (f : R → R) (h : ∀ x y, f (x + y) = f x + f y) (x y : R) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, h, dneg f h, ← sub_eq_add_neg]

theorem part1 : part1_gerstenhaber := by
  intro A
  simp only [isDer_iff, isCenter_iff, delta0, delta1, gBracket11, gBracket10, gCup01, addC1,
    add_d, mul_d, neg_d, sub_d, zero_d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x y; noncomm_ring
  · refine fun a => ⟨fun x y => by noncomm_ring, fun x y => by noncomm_ring⟩
  · rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [hf1, hg1]; abel
    · simp only [hf1, hg1, hf2, hg2]; noncomm_ring
  · intro f x; exact sub_self _
  · intro f g x; exact (neg_sub _ _).symm
  · rintro f g h x ⟨hf1, -⟩ ⟨hg1, -⟩ ⟨hh1, -⟩
    simp only [dsub f hf1, dsub g hg1, dsub h hh1]; abel
  · rintro f a ⟨hf1, hf2⟩ x
    simp only [dsub f hf1, hf2]; noncomm_ring
  · rintro f a ⟨-, hf2⟩ ha x
    have := congrArg f (ha x)
    simp only [hf2] at this
    rw [ha (f x), add_comm (x * f a)] at this
    exact add_left_cancel this
  · rintro a f ha ⟨hf1, hf2⟩
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · rw [hf1, mul_add]
    · rw [hf2, mul_add, ← mul_assoc a x, ha x]; noncomm_ring
  · intro a b ha x
    rw [← mul_assoc x a b, ← ha x]; noncomm_ring
  · rintro f g a ⟨hf1, hf2⟩ - ha x
    simp only [hf2]; noncomm_ring


section M2
variable (A : AssocAlg)

theorem mext {X Y : (mat2Of A).car} (h1 : X.m11 = Y.m11) (h2 : X.m12 = Y.m12)
    (h3 : X.m21 = Y.m21) (h4 : X.m22 = Y.m22) : X = Y := by
  obtain ⟨a, b, c, d⟩ := X
  obtain ⟨e, f, g, h⟩ := Y
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4; rfl

theorem add11 (X Y : (mat2Of A).car) : (X + Y).m11 = X.m11 + Y.m11 := rfl
theorem add12 (X Y : (mat2Of A).car) : (X + Y).m12 = X.m12 + Y.m12 := rfl
theorem add21 (X Y : (mat2Of A).car) : (X + Y).m21 = X.m21 + Y.m21 := rfl
theorem add22 (X Y : (mat2Of A).car) : (X + Y).m22 = X.m22 + Y.m22 := rfl
theorem sub11 (X Y : (mat2Of A).car) : (X - Y).m11 = X.m11 - Y.m11 := rfl
theorem sub12 (X Y : (mat2Of A).car) : (X - Y).m12 = X.m12 - Y.m12 := rfl
theorem sub21 (X Y : (mat2Of A).car) : (X - Y).m21 = X.m21 - Y.m21 := rfl
theorem sub22 (X Y : (mat2Of A).car) : (X - Y).m22 = X.m22 - Y.m22 := rfl
theorem neg11 (X : (mat2Of A).car) : (-X).m11 = -X.m11 := rfl
theorem neg12 (X : (mat2Of A).car) : (-X).m12 = -X.m12 := rfl
theorem neg21 (X : (mat2Of A).car) : (-X).m21 = -X.m21 := rfl
theorem neg22 (X : (mat2Of A).car) : (-X).m22 = -X.m22 := rfl
theorem mul11 (X Y : (mat2Of A).car) : (X * Y).m11 = X.m11 * Y.m11 + X.m12 * Y.m21 := rfl
theorem mul12 (X Y : (mat2Of A).car) : (X * Y).m12 = X.m11 * Y.m12 + X.m12 * Y.m22 := rfl
theorem mul21 (X Y : (mat2Of A).car) : (X * Y).m21 = X.m21 * Y.m11 + X.m22 * Y.m21 := rfl
theorem mul22 (X Y : (mat2Of A).car) : (X * Y).m22 = X.m21 * Y.m12 + X.m22 * Y.m22 := rfl
theorem zero11 : (0 : (mat2Of A).car).m11 = 0 := rfl
theorem zero12 : (0 : (mat2Of A).car).m12 = 0 := rfl
theorem zero21 : (0 : (mat2Of A).car).m21 = 0 := rfl
theorem zero22 : (0 : (mat2Of A).car).m22 = 0 := rfl
theorem one11 : (1 : (mat2Of A).car).m11 = 1 := rfl
theorem one12 : (1 : (mat2Of A).car).m12 = 0 := rfl
theorem one21 : (1 : (mat2Of A).car).m21 = 0 := rfl
theorem one22 : (1 : (mat2Of A).car).m22 = 1 := rfl
theorem phi0_11 (a : A.car) : (phi0 A a).m11 = a := rfl
theorem phi0_12 (a : A.car) : (phi0 A a).m12 = 0 := rfl
theorem phi0_21 (a : A.car) : (phi0 A a).m21 = 0 := rfl
theorem phi0_22 (a : A.car) : (phi0 A a).m22 = a := rfl
theorem phi1_11 (f : A.car → A.car) (X : (mat2Of A).car) : (phi1 A f X).m11 = f X.m11 := rfl
theorem phi1_12 (f : A.car → A.car) (X : (mat2Of A).car) : (phi1 A f X).m12 = f X.m12 := rfl
theorem phi1_21 (f : A.car → A.car) (X : (mat2Of A).car) : (phi1 A f X).m21 = f X.m21 := rfl
theorem phi1_22 (f : A.car → A.car) (X : (mat2Of A).car) : (phi1 A f X).m22 = f X.m22 := rfl

def u11 : (mat2Of A).car := ⟨1, 0, 0, 0⟩
def u12 : (mat2Of A).car := ⟨0, 1, 0, 0⟩
def u21 : (mat2Of A).car := ⟨0, 0, 1, 0⟩
def u22 : (mat2Of A).car := ⟨0, 0, 0, 1⟩
def ue (x : A.car) : (mat2Of A).car := ⟨x, 0, 0, 0⟩

theorem u11_m11 : ((u11 A) : (mat2Of A).car).m11 = 1 := rfl
theorem u11_m12 : ((u11 A) : (mat2Of A).car).m12 = 0 := rfl
theorem u11_m21 : ((u11 A) : (mat2Of A).car).m21 = 0 := rfl
theorem u11_m22 : ((u11 A) : (mat2Of A).car).m22 = 0 := rfl
theorem u12_m11 : ((u12 A) : (mat2Of A).car).m11 = 0 := rfl
theorem u12_m12 : ((u12 A) : (mat2Of A).car).m12 = 1 := rfl
theorem u12_m21 : ((u12 A) : (mat2Of A).car).m21 = 0 := rfl
theorem u12_m22 : ((u12 A) : (mat2Of A).car).m22 = 0 := rfl
theorem u21_m11 : ((u21 A) : (mat2Of A).car).m11 = 0 := rfl
theorem u21_m12 : ((u21 A) : (mat2Of A).car).m12 = 0 := rfl
theorem u21_m21 : ((u21 A) : (mat2Of A).car).m21 = 1 := rfl
theorem u21_m22 : ((u21 A) : (mat2Of A).car).m22 = 0 := rfl
theorem u22_m11 : ((u22 A) : (mat2Of A).car).m11 = 0 := rfl
theorem u22_m12 : ((u22 A) : (mat2Of A).car).m12 = 0 := rfl
theorem u22_m21 : ((u22 A) : (mat2Of A).car).m21 = 0 := rfl
theorem u22_m22 : ((u22 A) : (mat2Of A).car).m22 = 1 := rfl
theorem ue_m11 (x : A.car) : (ue A x).m11 = x := rfl
theorem ue_m12 (x : A.car) : (ue A x).m12 = 0 := rfl
theorem ue_m21 (x : A.car) : (ue A x).m21 = 0 := rfl
theorem ue_m22 (x : A.car) : (ue A x).m22 = 0 := rfl
end M2

section P2
variable (A : AssocAlg)

theorem scal (Y : (mat2Of A).car) (h1 : Y * u11 A = u11 A * Y) (h2 : Y * u12 A = u12 A * Y) :
    Y = phi0 A Y.m11 := by
  have e1 := congrArg Mat2.m12 h1
  have e2 := congrArg Mat2.m21 h1
  have e3 := congrArg Mat2.m12 h2
  simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] at e1 e2 e3
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] <;> first | rfl | exact e1 | exact e1.symm | exact e2 | exact e2.symm | exact e3 | exact e3.symm

theorem phi0_mul (a b : A.car) : phi0 A (a * b) = phi0 A a * phi0 A b := by
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

theorem phi0_add (a b : A.car) : phi0 A (a + b) = phi0 A a + phi0 A b := by
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

theorem phi1_delta0 (a : A.car) (X : (mat2Of A).car) :
    phi1 A (delta0 A a) X = delta0 (mat2Of A) (phi0 A a) X := by
  simp only [delta0, sub_d, mul_d]
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] <;> rfl

theorem phi1_der (f : A.car → A.car) (hf : IsDer A f) : IsDer (mat2Of A) (phi1 A f) := by
  rw [isDer_iff] at hf ⊢
  obtain ⟨hf1, hf2⟩ := hf
  refine ⟨fun X Y => ?_, fun X Y => ?_⟩ <;> apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero, hf1, hf2] <;> abel

theorem pr1 : u11 A * u11 A = u11 A := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr2 : u12 A * u11 A = 0 := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr3 : u11 A * u21 A = 0 := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr4 : u11 A * u12 A = u12 A := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr5 : u12 A * u12 A = 0 := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr6 : u12 A * u21 A = u11 A := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr7 : u21 A * u11 A = u21 A := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr8 : u21 A * u21 A = 0 := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr9 : u11 A * u22 A = 0 := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr10 : u12 A * u22 A = u12 A := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr11 : u22 A * u11 A = 0 := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem pr12 : u22 A * u21 A = u21 A := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
theorem prone : u11 A * u11 A + u21 A * u12 A = 1 := by apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

theorem decomp (X : (mat2Of A).car) : X = phi0 A X.m11 * u11 A + phi0 A X.m12 * u12 A +
    phi0 A X.m21 * u21 A + phi0 A X.m22 * u22 A := by
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

theorem phi0_comm_u11 (a : A.car) : phi0 A a * u11 A = u11 A * phi0 A a := by
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

theorem phi0_comm_u12 (a : A.car) : phi0 A a * u12 A = u12 A * phi0 A a := by
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

theorem phi0_comm_u21 (a : A.car) : phi0 A a * u21 A = u21 A * phi0 A a := by
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

theorem phi0_comm_u22 (a : A.car) : phi0 A a * u22 A = u22 A * phi0 A a := by
  apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]

end P2

theorem keyW {R : Type} [Ring R] (E : R → R) (hE2 : ∀ x y, E (x * y) = x * E y + E x * y)
    (a b c p : R) (h1 : a * a + b * c = 1) :
    (E a * a + E b * c) * p - p * (E a * a + E b * c) =
      E p + (E a * (a * p) + E b * (c * p) - E (p * a) * a - E (p * b) * c) := by
  have : (E a * a + E b * c) * p - p * (E a * a + E b * c) -
      (E p + (E a * (a * p) + E b * (c * p) - E (p * a) * a - E (p * b) * c)) =
      E p * (a * a + b * c) - E p := by
    rw [hE2 p a, hE2 p b]; noncomm_ring
  rw [h1, mul_one, sub_self, sub_eq_zero] at this
  exact this

theorem surj (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car) (hE : IsDer (mat2Of A) E) :
    ∃ D : A.car → A.car, ∃ W : (mat2Of A).car, IsDer A D ∧
      ∀ X, E X = addC1 (mat2Of A) (phi1 A D) (delta0 (mat2Of A) W) X := by
  rw [isDer_iff] at hE
  obtain ⟨hE1, hE2⟩ := hE
  have E0 : E 0 = 0 := dzero E hE1
  obtain ⟨W, hW⟩ : ∃ W : (mat2Of A).car, W = E (u11 A) * u11 A + E (u21 A) * u12 A := ⟨_, rfl⟩
  have k11 := keyW E hE2 (u11 A) (u21 A) (u12 A) (u11 A) (prone A)
  have k12 := keyW E hE2 (u11 A) (u21 A) (u12 A) (u12 A) (prone A)
  have k21 := keyW E hE2 (u11 A) (u21 A) (u12 A) (u21 A) (prone A)
  have k22 := keyW E hE2 (u11 A) (u21 A) (u12 A) (u22 A) (prone A)
  have F11 : E (u11 A) = W * u11 A - u11 A * W := by
    rw [hW, k11, pr1, pr2, pr3, E0]; simp only [mul_zero, zero_mul]; abel
  have F12 : E (u12 A) = W * u12 A - u12 A * W := by
    rw [hW, k12, pr4, pr5, pr2, pr6, E0]; simp only [mul_zero, zero_mul]; abel
  have F21 : E (u21 A) = W * u21 A - u21 A * W := by
    rw [hW, k21, pr3, pr6, pr7, pr8, E0]; simp only [mul_zero, zero_mul]; abel
  have F22 : E (u22 A) = W * u22 A - u22 A * W := by
    rw [hW, k22, pr9, pr10, pr11, pr12, E0]; simp only [mul_zero, zero_mul]; abel
  obtain ⟨F, hF⟩ : ∃ F : (mat2Of A).car → (mat2Of A).car, ∀ X, F X = E X - (W * X - X * W) :=
    ⟨_, fun _ => rfl⟩
  have hF1 : ∀ X Y, F (X + Y) = F X + F Y := by
    intro X Y; rw [hF, hF, hF, hE1]; noncomm_ring
  have hF2 : ∀ X Y, F (X * Y) = X * F Y + F X * Y := by
    intro X Y; rw [hF, hF, hF, hE2]; noncomm_ring
  have Fu : ∀ p, E p = W * p - p * W → F p = 0 := fun p h => by rw [hF, h, sub_self]
  have G11 := Fu _ F11
  have G12 := Fu _ F12
  have G21 := Fu _ F21
  have G22 := Fu _ F22
  have comm : ∀ a p, F p = 0 → phi0 A a * p = p * phi0 A a →
      F (phi0 A a) * p = p * F (phi0 A a) := by
    intro a p hp hc
    have h1 := hF2 (phi0 A a) p
    have h2 := hF2 p (phi0 A a)
    rw [hc, h2, hp, mul_zero, zero_mul, add_zero, zero_add] at h1
    exact h1.symm
  have hFs : ∀ a, F (phi0 A a) = phi0 A (F (phi0 A a)).m11 := fun a =>
    scal A _ (comm a _ G11 (phi0_comm_u11 A a)) (comm a _ G12 (phi0_comm_u12 A a))
  refine ⟨fun a => (F (phi0 A a)).m11, W, ?_, ?_⟩
  · rw [isDer_iff]
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [phi0_add, hF1]; rfl
    · rw [phi0_mul, hF2, hFs a, hFs b]
      simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
  · intro X
    simp only [addC1, delta0, add_d, sub_d, mul_d]
    have hX : F X = phi1 A (fun a => (F (phi0 A a)).m11) X := by
      conv_lhs => rw [decomp A X]
      simp only [hF1, hF2, G11, G12, G21, G22, mul_zero, zero_add]
      rw [hFs X.m11, hFs X.m12, hFs X.m21, hFs X.m22]
      apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero]
    rw [← hX, hF]; abel

theorem part2 : part2_morita_invariance := by
  intro A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [isCenter_iff] at ha ⊢
    intro X
    apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] <;> exact ha _
  · intro X hX
    rw [isCenter_iff] at hX ⊢
    intro x
    have := congrArg Mat2.m11 (hX (ue A x))
    simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] at this
    exact this
  · intro a; rfl
  · intro X hX
    rw [isCenter_iff] at hX
    exact (scal A X (hX _) (hX _)).symm
  · intro a b
    simp only [mul_d]
    exact phi0_mul A a b
  · exact phi1_der A
  · exact phi1_delta0 A
  · intro f g X
    simp only [gBracket11, sub_d]
    apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] <;> rfl
  · intro f a hf
    rw [isDer_iff] at hf
    simp only [gBracket10]
    apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero, dzero f hf.1]
  · intro a f X
    simp only [gCup01, mul_d]
    apply mext <;> simp only [add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] <;> rfl
  · intro f hf
    constructor
    · rintro ⟨W, hW⟩
      refine ⟨W.m11, fun x => ?_⟩
      have := congrArg Mat2.m11 (hW (ue A x))
      simp only [delta0, sub_d, mul_d, add11, add12, add21, add22, sub11, sub12, sub21, sub22, neg11, neg12, neg21, neg22, mul11, mul12, mul21, mul22, zero11, zero12, zero21, zero22, one11, one12, one21, one22, phi0_11, phi0_12, phi0_21, phi0_22, phi1_11, phi1_12, phi1_21, phi1_22, u11_m11, u11_m12, u11_m21, u11_m22, u12_m11, u12_m12, u12_m21, u12_m22, u21_m11, u21_m12, u21_m21, u21_m22, u22_m11, u22_m12, u22_m21, u22_m22, ue_m11, ue_m12, ue_m21, ue_m22, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, sub_self, neg_zero] at this ⊢
      exact this
    · rintro ⟨a, ha⟩
      refine ⟨phi0 A a, fun X => ?_⟩
      rw [← phi1_delta0]
      have : f = delta0 A a := funext ha
      rw [this]
  · intro E hE
    exact surj A E hE

theorem part3 : part3_witnesses := by
  have hcomm : ∀ p q : dualNumAlg.car, dualNumAlg.mul p q = dualNumAlg.mul q p := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [dualNumAlg, DualNum.mk.injEq]
    constructor <;> ring
  have hd0 : ∀ a x, delta0 dualNumAlg a x = dualNumAlg.zero := by
    intro a x
    simp only [delta0, AssocAlg.sub]
    rw [hcomm]
    exact dualNumAlg.add_neg_cancel _
  have hder : IsDer dualNumAlg eulerDer := by
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, b⟩ ⟨c, d⟩ <;>
      simp only [dualNumAlg, eulerDer, DualNum.mk.injEq] <;> constructor <;> first | trivial | ring
  have hni : ¬ IsInnerDer dualNumAlg eulerDer := by
    rintro ⟨a, ha⟩
    have := congrArg DualNum.b ((ha dualX).trans (hd0 a dualX))
    revert this
    decide
  refine ⟨fun x => hcomm _ _, hder, hni, phi1_der _ _ hder,
    fun h => hni (((part2 dualNumAlg).2.2.2.2.2.2.2.2.2.2.1 eulerDer hder).1 h), rfl, ?_, hd0,
    ⟨⟨dualE12, fun _ => rfl⟩, ?_⟩⟩
  · intro h
    have := congrArg (fun M : Mat2 DualNum => M.m11.b) h
    revert this
    decide
  · intro h
    have := congrArg (fun M : Mat2 DualNum => M.m11.a) h
    revert this
    decide

end OMA.MoG14860

theorem OMA.solution : type_of% @OMA.S_mo_14860.main :=
  ⟨OMA.MoG14860.part1, OMA.MoG14860.part2, OMA.MoG14860.part3⟩
