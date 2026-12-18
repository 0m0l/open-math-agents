import OMAStatements.S_mo_272663
import Mathlib
-- Credit: @pankajarm

namespace OMA.X239w3E
open OMA.S_mo_272663

section
variable {R : Type} (rR : CRingInv6 R)

theorem add_zero' (a : R) : rR.add a rR.zero = a := by rw [rR.add_comm]; exact rR.zero_add a

theorem mul_one' (a : R) : rR.mul a rR.one = a := by rw [rR.mul_comm]; exact rR.one_mul a

theorem right_distrib' (a b c : R) : rR.mul (rR.add a b) c = rR.add (rR.mul a c) (rR.mul b c) := by
  rw [rR.mul_comm, rR.left_distrib, rR.mul_comm c a, rR.mul_comm c b]

theorem cancel_self (x : R) (h : rR.add x x = x) : x = rR.zero := by
  have e := congrArg (rR.add (rR.neg x)) h
  rw [← rR.add_assoc, rR.neg_add, rR.zero_add] at e
  exact e

theorem mul_zero' (a : R) : rR.mul a rR.zero = rR.zero := by
  apply cancel_self rR
  rw [← rR.left_distrib, rR.zero_add]

theorem zero_mul' (a : R) : rR.mul rR.zero a = rR.zero := by
  rw [rR.mul_comm]; exact mul_zero' rR a

def toAddCommGroup : AddCommGroup R where
  add := rR.add
  zero := rR.zero
  neg := rR.neg
  add_assoc := rR.add_assoc
  zero_add := rR.zero_add
  add_zero := add_zero' rR
  nsmul := @nsmulRec R ⟨rR.zero⟩ ⟨rR.add⟩
  zsmul := @zsmulRec R ⟨rR.zero⟩ ⟨rR.add⟩ ⟨rR.neg⟩ (@nsmulRec R ⟨rR.zero⟩ ⟨rR.add⟩)
  neg_add_cancel := rR.neg_add
  add_comm := rR.add_comm

def toCommRing : CommRing R :=
  { toAddCommGroup rR with
    mul := rR.mul
    one := rR.one
    mul_assoc := rR.mul_assoc
    one_mul := rR.one_mul
    mul_one := mul_one' rR
    left_distrib := rR.left_distrib
    right_distrib := right_distrib' rR
    zero_mul := zero_mul' rR
    mul_zero := mul_zero' rR
    mul_comm := rR.mul_comm }

end

structure Compat {R : Type} [CommRing R] (rR : CRingInv6 R) : Prop where
  add : ∀ x y, rR.add x y = x + y
  mul : ∀ x y, rR.mul x y = x * y
  neg : ∀ x, rR.neg x = -x
  zero : rR.zero = 0
  one : rR.one = 1
  h2 : 2 * rR.inv2 = 1
  h3 : 3 * rR.inv3 = 1

theorem compat_of {R : Type} (rR : CRingInv6 R) : @Compat R (toCommRing rR) rR := by
  letI := toCommRing rR
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, ?_, ?_⟩
  · rw [← one_add_one_eq_two]; exact rR.two_mul_inv2
  · rw [← two_add_one_eq_three, ← one_add_one_eq_two]; exact rR.three_mul_inv3

section
variable {R : Type} [CommRing R] (rR : CRingInv6 R)

theorem p2_ext {p q : Poly2Deg4 R} (h1 : p.c00 = q.c00) (h2 : p.c10 = q.c10) (h3 : p.c01 = q.c01)
    (h4 : p.c20 = q.c20) (h5 : p.c11 = q.c11) (h6 : p.c02 = q.c02) (h7 : p.c30 = q.c30)
    (h8 : p.c21 = q.c21) (h9 : p.c12 = q.c12) (h10 : p.c03 = q.c03) (h11 : p.c40 = q.c40)
    (h12 : p.c31 = q.c31) (h13 : p.c22 = q.c22) (h14 : p.c13 = q.c13) (h15 : p.c04 = q.c04) :
    p = q := by
  obtain ⟨⟩ := p; obtain ⟨⟩ := q
  simp only [Poly2Deg4.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem f2_ext {p q : Form2 R} (h1 : p.w01 = q.w01) (h2 : p.w02 = q.w02) (h3 : p.w03 = q.w03)
    (h4 : p.w12 = q.w12) (h5 : p.w13 = q.w13) (h6 : p.w23 = q.w23) : p = q := by
  obtain ⟨⟩ := p; obtain ⟨⟩ := q
  simp only [Form2.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem f1_ext {p q : Form1 R} (h1 : p.f0 = q.f0) (h2 : p.f1 = q.f1) (h3 : p.f2 = q.f2)
    (h4 : p.f3 = q.f3) : p = q := by
  obtain ⟨⟩ := p; obtain ⟨⟩ := q
  simp only [Form1.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

theorem v3_ext {p q : Vec3 R} (h1 : p.v0 = q.v0) (h2 : p.v1 = q.v1) (h3 : p.v2 = q.v2) :
    p = q := by
  obtain ⟨⟩ := p; obtain ⟨⟩ := q
  simp only [Vec3.mk.injEq]
  exact ⟨h1, h2, h3⟩

theorem part1 (hc : Compat rR) (w : Form2 R) (b : Vec3 R) :
      hodgeStar2 rR (hodgeStar2 rR w) = w ∧
      projSD rR (projSD rR w) = projSD rR w ∧
      projASD rR (projASD rR w) = projASD rR w ∧
      hodgeStar2 rR (projSD rR w) = projSD rR w ∧
      hodgeStar2 rR (projASD rR w) = form2Neg rR (projASD rR w) ∧
      form2Add rR (projSD rR w) (projASD rR w) = w ∧
      piASD rR (iotaASD rR b) = b ∧
      iotaASD rR (piASD rR w) = projASD rR w := by
  have h2 := hc.h2
  have h3 := hc.h3
  obtain ⟨w01, w02, w03, w12, w13, w23⟩ := w
  obtain ⟨b0, b1, b2⟩ := b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply f2_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
  · apply f2_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w01 + 9*rR.inv2*rR.inv3^2*w23) * h2 + (-6*rR.inv2^2*rR.inv3*w01 - 6*rR.inv2^2*rR.inv3*w23 - 2*rR.inv2^2*w01 - 2*rR.inv2^2*w23 + 3*rR.inv2*rR.inv3*w01 + 3*rR.inv2*rR.inv3*w23 + rR.inv2*w01 + rR.inv2*w23) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w02 - 9*rR.inv2*rR.inv3^2*w13) * h2 + (-6*rR.inv2^2*rR.inv3*w02 + 6*rR.inv2^2*rR.inv3*w13 - 2*rR.inv2^2*w02 + 2*rR.inv2^2*w13 + 3*rR.inv2*rR.inv3*w02 - 3*rR.inv2*rR.inv3*w13 + rR.inv2*w02 - rR.inv2*w13) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w03 + 9*rR.inv2*rR.inv3^2*w12) * h2 + (-6*rR.inv2^2*rR.inv3*w03 - 6*rR.inv2^2*rR.inv3*w12 - 2*rR.inv2^2*w03 - 2*rR.inv2^2*w12 + 3*rR.inv2*rR.inv3*w03 + 3*rR.inv2*rR.inv3*w12 + rR.inv2*w03 + rR.inv2*w12) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w03 + 9*rR.inv2*rR.inv3^2*w12) * h2 + (-6*rR.inv2^2*rR.inv3*w03 - 6*rR.inv2^2*rR.inv3*w12 - 2*rR.inv2^2*w03 - 2*rR.inv2^2*w12 + 3*rR.inv2*rR.inv3*w03 + 3*rR.inv2*rR.inv3*w12 + rR.inv2*w03 + rR.inv2*w12) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (-9*rR.inv2*rR.inv3^2*w02 + 9*rR.inv2*rR.inv3^2*w13) * h2 + (6*rR.inv2^2*rR.inv3*w02 - 6*rR.inv2^2*rR.inv3*w13 + 2*rR.inv2^2*w02 - 2*rR.inv2^2*w13 - 3*rR.inv2*rR.inv3*w02 + 3*rR.inv2*rR.inv3*w13 - rR.inv2*w02 + rR.inv2*w13) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w01 + 9*rR.inv2*rR.inv3^2*w23) * h2 + (-6*rR.inv2^2*rR.inv3*w01 - 6*rR.inv2^2*rR.inv3*w23 - 2*rR.inv2^2*w01 - 2*rR.inv2^2*w23 + 3*rR.inv2*rR.inv3*w01 + 3*rR.inv2*rR.inv3*w23 + rR.inv2*w01 + rR.inv2*w23) * h3
  · apply f2_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w01 - 9*rR.inv2*rR.inv3^2*w23) * h2 + (-6*rR.inv2^2*rR.inv3*w01 + 6*rR.inv2^2*rR.inv3*w23 - 2*rR.inv2^2*w01 + 2*rR.inv2^2*w23 + 3*rR.inv2*rR.inv3*w01 - 3*rR.inv2*rR.inv3*w23 + rR.inv2*w01 - rR.inv2*w23) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w02 + 9*rR.inv2*rR.inv3^2*w13) * h2 + (-6*rR.inv2^2*rR.inv3*w02 - 6*rR.inv2^2*rR.inv3*w13 - 2*rR.inv2^2*w02 - 2*rR.inv2^2*w13 + 3*rR.inv2*rR.inv3*w02 + 3*rR.inv2*rR.inv3*w13 + rR.inv2*w02 + rR.inv2*w13) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w03 - 9*rR.inv2*rR.inv3^2*w12) * h2 + (-6*rR.inv2^2*rR.inv3*w03 + 6*rR.inv2^2*rR.inv3*w12 - 2*rR.inv2^2*w03 + 2*rR.inv2^2*w12 + 3*rR.inv2*rR.inv3*w03 - 3*rR.inv2*rR.inv3*w12 + rR.inv2*w03 - rR.inv2*w12) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (-9*rR.inv2*rR.inv3^2*w03 + 9*rR.inv2*rR.inv3^2*w12) * h2 + (6*rR.inv2^2*rR.inv3*w03 - 6*rR.inv2^2*rR.inv3*w12 + 2*rR.inv2^2*w03 - 2*rR.inv2^2*w12 - 3*rR.inv2*rR.inv3*w03 + 3*rR.inv2*rR.inv3*w12 - rR.inv2*w03 + rR.inv2*w12) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (9*rR.inv2*rR.inv3^2*w02 + 9*rR.inv2*rR.inv3^2*w13) * h2 + (-6*rR.inv2^2*rR.inv3*w02 - 6*rR.inv2^2*rR.inv3*w13 - 2*rR.inv2^2*w02 - 2*rR.inv2^2*w13 + 3*rR.inv2*rR.inv3*w02 + 3*rR.inv2*rR.inv3*w13 + rR.inv2*w02 + rR.inv2*w13) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (-9*rR.inv2*rR.inv3^2*w01 + 9*rR.inv2*rR.inv3^2*w23) * h2 + (6*rR.inv2^2*rR.inv3*w01 - 6*rR.inv2^2*rR.inv3*w23 + 2*rR.inv2^2*w01 - 2*rR.inv2^2*w23 - 3*rR.inv2*rR.inv3*w01 + 3*rR.inv2*rR.inv3*w23 - rR.inv2*w01 + rR.inv2*w23) * h3
  · apply f2_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
  · apply f2_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
  · apply f2_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*rR.inv3*w01) * h2 + (-2*rR.inv2*w01 + w01) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*rR.inv3*w02) * h2 + (-2*rR.inv2*w02 + w02) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*rR.inv3*w03) * h2 + (-2*rR.inv2*w03 + w03) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*rR.inv3*w12) * h2 + (-2*rR.inv2*w12 + w12) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*rR.inv3*w13) * h2 + (-2*rR.inv2*w13 + w13) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*rR.inv3*w23) * h2 + (-2*rR.inv2*w23 + w23) * h3
  · apply v3_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*b0*rR.inv3) * h2 + (-2*b0*rR.inv2 + b0) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*b1*rR.inv3) * h2 + (-2*b1*rR.inv2 + b1) * h3
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*b2*rR.inv3) * h2 + (-2*b2*rR.inv2 + b2) * h3
  · apply f2_ext
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [hodgeStar2, projSD, projASD, form2Smul, form2Add, form2Neg, piASD, iotaASD, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring

theorem part2 (hc : Compat rR) (xi : Form1 R) (N : R)
    (hN0 : rR.mul (form1Dot rR xi xi) N = rR.one) :
      (∀ f : R, sym1 rR xi (sym0 rR xi f) = ⟨rR.zero, rR.zero, rR.zero⟩) ∧
      (∀ f : R, symHomotopy1 rR xi N (sym0 rR xi f) = f) ∧
      (∀ alpha : Form1 R,
        form1Add rR
          (sym0 rR xi (symHomotopy1 rR xi N alpha))
          (symHomotopy2 rR xi N (sym1 rR xi alpha)) = alpha) ∧
      (∀ beta : Vec3 R,
        sym1 rR xi (symHomotopy2 rR xi N beta) = beta) := by
  have h2 := hc.h2
  have h3 := hc.h3
  obtain ⟨x0, x1, x2, x3⟩ := xi
  have hN : ((x0 * x0 + x1 * x1) + (x2 * x2 + x3 * x3)) * N = 1 := by
    simp only [form1Dot, hc.add, hc.mul, hc.neg, hc.zero, hc.one] at hN0
    exact hN0
  refine ⟨fun f => ?_, fun f => ?_, fun alpha => ?_, fun beta => ?_⟩
  · apply v3_ext
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try ring
  · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (f) * hN
  · obtain ⟨a0, a1, a2, a3⟩ := alpha
    apply f1_ext
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*N*a0*rR.inv3*x1^2 + 3*N*a0*rR.inv3*x2^2 + 3*N*a0*rR.inv3*x3^2 - 3*N*a1*rR.inv3*x0*x1 - 3*N*a2*rR.inv3*x0*x2 - 3*N*a3*rR.inv3*x0*x3) * h2 + (-2*N*a0*rR.inv2*x1^2 - 2*N*a0*rR.inv2*x2^2 - 2*N*a0*rR.inv2*x3^2 + N*a0*x1^2 + N*a0*x2^2 + N*a0*x3^2 + 2*N*a1*rR.inv2*x0*x1 - N*a1*x0*x1 + 2*N*a2*rR.inv2*x0*x2 - N*a2*x0*x2 + 2*N*a3*rR.inv2*x0*x3 - N*a3*x0*x3) * h3 + (a0) * hN
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (-3*N*a0*rR.inv3*x0*x1 + 3*N*a1*rR.inv3*x0^2 + 3*N*a1*rR.inv3*x2^2 + 3*N*a1*rR.inv3*x3^2 - 3*N*a2*rR.inv3*x1*x2 - 3*N*a3*rR.inv3*x1*x3) * h2 + (2*N*a0*rR.inv2*x0*x1 - N*a0*x0*x1 - 2*N*a1*rR.inv2*x0^2 - 2*N*a1*rR.inv2*x2^2 - 2*N*a1*rR.inv2*x3^2 + N*a1*x0^2 + N*a1*x2^2 + N*a1*x3^2 + 2*N*a2*rR.inv2*x1*x2 - N*a2*x1*x2 + 2*N*a3*rR.inv2*x1*x3 - N*a3*x1*x3) * h3 + (a1) * hN
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (-3*N*a0*rR.inv3*x0*x2 - 3*N*a1*rR.inv3*x1*x2 + 3*N*a2*rR.inv3*x0^2 + 3*N*a2*rR.inv3*x1^2 + 3*N*a2*rR.inv3*x3^2 - 3*N*a3*rR.inv3*x2*x3) * h2 + (2*N*a0*rR.inv2*x0*x2 - N*a0*x0*x2 + 2*N*a1*rR.inv2*x1*x2 - N*a1*x1*x2 - 2*N*a2*rR.inv2*x0^2 - 2*N*a2*rR.inv2*x1^2 - 2*N*a2*rR.inv2*x3^2 + N*a2*x0^2 + N*a2*x1^2 + N*a2*x3^2 + 2*N*a3*rR.inv2*x2*x3 - N*a3*x2*x3) * h3 + (a2) * hN
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (-3*N*a0*rR.inv3*x0*x3 - 3*N*a1*rR.inv3*x1*x3 - 3*N*a2*rR.inv3*x2*x3 + 3*N*a3*rR.inv3*x0^2 + 3*N*a3*rR.inv3*x1^2 + 3*N*a3*rR.inv3*x2^2) * h2 + (2*N*a0*rR.inv2*x0*x3 - N*a0*x0*x3 + 2*N*a1*rR.inv2*x1*x3 - N*a1*x1*x3 + 2*N*a2*rR.inv2*x2*x3 - N*a2*x2*x3 - 2*N*a3*rR.inv2*x0^2 - 2*N*a3*rR.inv2*x1^2 - 2*N*a3*rR.inv2*x2^2 + N*a3*x0^2 + N*a3*x1^2 + N*a3*x2^2) * h3 + (a3) * hN
  · obtain ⟨c0, c1, c2⟩ := beta
    apply v3_ext
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*N*c0*rR.inv3*x0^2 + 3*N*c0*rR.inv3*x1^2 + 3*N*c0*rR.inv3*x2^2 + 3*N*c0*rR.inv3*x3^2) * h2 + (-2*N*c0*rR.inv2*x0^2 - 2*N*c0*rR.inv2*x1^2 - 2*N*c0*rR.inv2*x2^2 - 2*N*c0*rR.inv2*x3^2 + N*c0*x0^2 + N*c0*x1^2 + N*c0*x2^2 + N*c0*x3^2) * h3 + (c0) * hN
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*N*c1*rR.inv3*x0^2 + 3*N*c1*rR.inv3*x1^2 + 3*N*c1*rR.inv3*x2^2 + 3*N*c1*rR.inv3*x3^2) * h2 + (-2*N*c1*rR.inv2*x0^2 - 2*N*c1*rR.inv2*x1^2 - 2*N*c1*rR.inv2*x2^2 - 2*N*c1*rR.inv2*x3^2 + N*c1*x0^2 + N*c1*x1^2 + N*c1*x2^2 + N*c1*x3^2) * h3 + (c1) * hN
    · simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Smul, form1Add, form1Dot, wedge11, piASD, iotaASD, interior12, subR, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
      try linear_combination (3*N*c2*rR.inv3*x0^2 + 3*N*c2*rR.inv3*x1^2 + 3*N*c2*rR.inv3*x2^2 + 3*N*c2*rR.inv3*x3^2) * h2 + (-2*N*c2*rR.inv2*x0^2 - 2*N*c2*rR.inv2*x1^2 - 2*N*c2*rR.inv2*x2^2 - 2*N*c2*rR.inv2*x3^2 + N*c2*x0^2 + N*c2*x1^2 + N*c2*x2^2 + N*c2*x3^2) * h3 + (c2) * hN
theorem expLin_eq (hc : Compat rR) (a b : R) :
    p2ExpLin rR a b = ⟨(1), (a), (b), (a^2*rR.inv2), (a*b), (b^2*rR.inv2), (a^3*rR.inv2*rR.inv3), (a^2*b*rR.inv2), (a*b^2*rR.inv2), (b^3*rR.inv2*rR.inv3), (a^4*rR.inv2^3*rR.inv3), (a^3*b*rR.inv2*rR.inv3), (a^2*b^2*rR.inv2^2), (a*b^3*rR.inv2*rR.inv3), (b^4*rR.inv2^3*rR.inv3)⟩ := by
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (3*a*b*rR.inv3) * h2 + (-2*a*b*rR.inv2 + a*b) * h3
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (a^2*b*rR.inv2) * h3
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (a*b^2*rR.inv2) * h3
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (18*a^3*b*rR.inv2^2*rR.inv3^3 + 3*a^3*b*rR.inv2*rR.inv3^2) * h2 + (-12*a^3*b*rR.inv2^3*rR.inv3^2 - 4*a^3*b*rR.inv2^3*rR.inv3 + 6*a^3*b*rR.inv2^2*rR.inv3^2 + a^3*b*rR.inv2*rR.inv3) * h3
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (27*a^2*b^2*rR.inv2^2*rR.inv3^3) * h2 + (-18*a^2*b^2*rR.inv2^3*rR.inv3^2 - 6*a^2*b^2*rR.inv2^3*rR.inv3 + 9*a^2*b^2*rR.inv2^2*rR.inv3^2 + 3*a^2*b^2*rR.inv2^2*rR.inv3 + a^2*b^2*rR.inv2^2) * h3
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (18*a*b^3*rR.inv2^2*rR.inv3^3 + 3*a*b^3*rR.inv2*rR.inv3^2) * h2 + (-12*a*b^3*rR.inv2^3*rR.inv3^2 - 4*a*b^3*rR.inv2^3*rR.inv3 + 6*a*b^3*rR.inv2^2*rR.inv3^2 + a*b^3*rR.inv2*rR.inv3) * h3
  · simp only [p2ExpLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem toddLin_eq (hc : Compat rR) (b4 a b : R) :
    p2ToddLin rR b4 a b = ⟨(1), (a*rR.inv2), (b*rR.inv2), (a^2*rR.inv2^2*rR.inv3), (a*b*rR.inv2*rR.inv3), (b^2*rR.inv2^2*rR.inv3), (0), (0), (0), (0), (a^4*b4), (4*a^3*b*b4), (6*a^2*b^2*b4), (4*a*b^3*b4), (b^4*b4)⟩ := by
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (3*a*b*rR.inv2*rR.inv3^2) * h2 + (-2*a*b*rR.inv2^2*rR.inv3 + a*b*rR.inv2*rR.inv3) * h3
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2ToddLin, p2Mul, p2Add, p2Const, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem ch_eq (hc : Compat rR) :
    chSelfDualSymbol rR = ⟨(0), (0), (0), (0), (-2), (0), (0), (0), (0), (0), (0), (-rR.inv3), (rR.inv2), (-rR.inv3), (0)⟩ := by
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (-rR.inv3) * h2
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (9*rR.inv2*rR.inv3^2) * h2 + (-6*rR.inv2^2*rR.inv3 - 2*rR.inv2^2 + 3*rR.inv2*rR.inv3 + rR.inv2) * h3
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (-rR.inv3) * h2
  · simp only [chSelfDualSymbol, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem part4a (hc : Compat rR) :
    chSelfDualSymbol rR =
      p2Add rR (p2Mul rR (p2Sub rR (p2Const rR rR.one) (p2ExpLin rR rR.one rR.zero))
        (p2Sub rR (p2Const rR rR.one) (p2ExpLin rR rR.zero (rR.neg rR.one))))
        (p2Mul rR (p2Sub rR (p2Const rR rR.one) (p2ExpLin rR (rR.neg rR.one) rR.zero))
        (p2Sub rR (p2Const rR rR.one) (p2ExpLin rR rR.zero rR.one))) := by
  rw [ch_eq rR hc]
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (rR.inv3) * h2
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (-9*rR.inv2*rR.inv3^2) * h2 + (6*rR.inv2^2*rR.inv3 + 2*rR.inv2^2 - 3*rR.inv2*rR.inv3 - rR.inv2) * h3
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (rR.inv3) * h2
  · simp only [p2Mul, p2Sub, p2Add, p2Neg, p2Const, expLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem tdP12 (hc : Compat rR) (b4 : R) :
    p2Mul rR (p2ToddLin rR b4 rR.one rR.zero) (p2ToddLin rR b4 (rR.neg rR.one) rR.zero) = ⟨(1), (0), (0), (-rR.inv2^2*rR.inv3), (0), (0), (0), (0), (0), (0), (2*b4 + rR.inv2^4*rR.inv3^2), (0), (0), (0), (0)⟩ := by
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (rR.inv2^2) * h3
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem tdP34 (hc : Compat rR) (b4 : R) :
    p2Mul rR (p2ToddLin rR b4 rR.zero rR.one) (p2ToddLin rR b4 rR.zero (rR.neg rR.one)) = ⟨(1), (0), (0), (0), (0), (-rR.inv2^2*rR.inv3), (0), (0), (0), (0), (0), (0), (0), (0), (2*b4 + rR.inv2^4*rR.inv3^2)⟩ := by
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (rR.inv2^2) * h3
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, toddLin_eq rR hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem td_eq (hc : Compat rR) (b4 : R) :
    tdComplexTangent rR b4 = ⟨(1), (0), (0), (-rR.inv2^2*rR.inv3), (0), (-rR.inv2^2*rR.inv3), (0), (0), (0), (0), (2*b4 + rR.inv2^4*rR.inv3^2), (0), (rR.inv2^4*rR.inv3^2), (0), (2*b4 + rR.inv2^4*rR.inv3^2)⟩ := by
  unfold tdComplexTangent
  rw [tdP12 rR hc, tdP34 rR hc]
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem part4b (hc : Compat rR) (b4 : R) :
    p2Mul rR (chSelfDualSymbol rR) (tdComplexTangent rR b4) =
        p2Mul rR (p2Euler rR)
          (p2Add rR (p2Const rR (rR.neg (rR.add rR.one rR.one)))
            (p2Sub rR (p2Mul rR (p2Const rR rR.inv2) (p2Euler rR))
                      (p2Mul rR (p2Const rR (rR.mul rR.inv2 rR.inv3)) (p2Pontryagin1 rR)))) := by
  rw [ch_eq rR hc, td_eq rR hc]
  have h2 := hc.h2
  have h3 := hc.h3
  apply p2_ext
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (3*rR.inv2*rR.inv3^2 + rR.inv3) * h2 + (-2*rR.inv2^2*rR.inv3 + rR.inv2*rR.inv3) * h3
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try linear_combination (3*rR.inv2*rR.inv3^2 + rR.inv3) * h2 + (-2*rR.inv2^2*rR.inv3 + rR.inv2*rR.inv3) * h3
  · simp only [p2Mul, p2Add, p2Sub, p2Neg, p2Const, p2Euler, p2Pontryagin1, hc.add, hc.mul, hc.neg, hc.zero, hc.one]
    try ring

theorem natR_eq (hc : Compat rR) : ∀ n : Nat, natR rR n = (n : R)
  | 0 => by simp [natR, hc.zero]
  | n + 1 => by rw [natR, hc.add, natR_eq hc n, hc.one]; push_cast; ring

theorem intR_eq (hc : Compat rR) : ∀ z : Int, intR rR z = (z : R)
  | Int.ofNat n => by rw [intR, natR_eq rR hc]; simp
  | Int.negSucc n => by rw [intR, hc.neg, natR_eq rR hc, Int.cast_negSucc]

theorem part4c (hc : Compat rR) (c2 : R) :
    chSU2Adjoint rR c2 = ⟨natR rR 3, rR.neg (rR.mul (natR rR 4) c2)⟩ := by
  simp only [chSU2Adjoint, cohomMul, chSU2Fund, subR, natR_eq rR hc, hc.add, hc.mul, hc.neg,
    hc.one, CohomEven4.mk.injEq]
  constructor <;> push_cast <;> ring

theorem part4d (hc : Compat rR) (b1 b2p b2m k : Int) :
    (cohomMul rR (chSU2Adjoint rR (rR.neg (intR rR k)))
      (ahsUntwistedClass rR (intR rR (2 - 2 * b1 + b2p + b2m))
        (rR.mul (natR rR 3) (intR rR (b2p - b2m))))).deg4 =
      intR rR (3 * (1 - b1 + b2m) - 8 * k) := by
  have h2 := hc.h2
  have h3 := hc.h3
  simp only [chSU2Adjoint, cohomMul, chSU2Fund, ahsUntwistedClass, subR, natR_eq rR hc,
    intR_eq rR hc, hc.add, hc.mul, hc.neg, hc.one]
  push_cast
  linear_combination (3 * (1 - (b1 : R) + b2m)) * h2 - (3 * rR.inv2 * ((b2p : R) - b2m)) * h3

theorem part3 (hc : Compat rR) :
      (∀ (G : GaugeConnection rR) (s : G.O0), G.Pminus (G.dA1 (G.dA0 s)) = G.adFminus s) ∧
      (∀ w : Vec3 R,
        (∀ s : Vec3 R, su2Bracket rR w s = ⟨rR.zero, rR.zero, rR.zero⟩) ↔
          w = ⟨rR.zero, rR.zero, rR.zero⟩) ∧
      (∀ (G : GaugeConnection rR) (t : R) (a : G.O1),
        G.Pminus (G.perturbedCurv t a) =
          G.add2 (G.add2 (G.Pminus G.F0) (G.smul2 t (G.Pminus (G.dA1 a))))
                 (G.smul2 (rR.mul t t) (G.Pminus (G.quadCurv a)))) := by
  refine ⟨fun G s => by rw [G.dA_sq, G.Pminus_adF], fun w => ?_, fun G t a => ?_⟩
  · obtain ⟨w0, w1, w2⟩ := w
    constructor
    · intro h
      have e1 := h ⟨rR.one, rR.zero, rR.zero⟩
      have e2 := h ⟨rR.zero, rR.one, rR.zero⟩
      simp only [su2Bracket, subR, Vec3.mk.injEq, hc.add, hc.mul, hc.neg, hc.zero, hc.one] at e1 e2
      obtain ⟨-, e12, e13⟩ := e1
      obtain ⟨-, -, e23⟩ := e2
      simp only [Vec3.mk.injEq, hc.zero]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination e23
      · linear_combination -e13
      · linear_combination e12
    · intro hw s
      simp only [Vec3.mk.injEq, hc.zero] at hw
      obtain ⟨rfl, rfl, rfl⟩ := hw
      simp only [su2Bracket, subR, Vec3.mk.injEq, hc.add, hc.mul, hc.neg, hc.zero]
      refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [G.perturbedCurv_eq, G.Pminus_add, G.Pminus_add, G.Pminus_smul, G.Pminus_smul]

end

end OMA.X239w3E

open OMA.X239w3E in
theorem OMA.solution : type_of% @OMA.S_mo_272663.main := by
  refine ⟨fun R rR w b => ?_, fun R rR xi N hN => ?_, fun R rR => ?_, fun R rR b4 => ?_⟩
  · letI := toCommRing rR
    exact part1 rR (compat_of rR) w b
  · letI := toCommRing rR
    exact part2 rR (compat_of rR) xi N hN
  · letI := toCommRing rR
    exact part3 rR (compat_of rR)
  · letI := toCommRing rR
    exact ⟨part4a rR (compat_of rR), part4b rR (compat_of rR) b4, part4c rR (compat_of rR),
      fun b1 b2p b2m k => part4d rR (compat_of rR) b1 b2p b2m k⟩
