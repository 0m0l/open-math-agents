import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-
A quaternionic triple of complex structures with any coefficients: a cyclic family of
infinitesimal rotations of the Clifford curvature tensor is zero.

Proof. Write the rotated structures through one skew trilinear form. For x and a unit vector u
orthogonal to the quaternionic line of x, finitely many instances of the cyclic identity on the
eight vectors x, J x, u, J u give (c1 + c2) g12 = 0 and g12(x) = g23(J2 x) = - g13(J1 x), where
g_ab is the symmetric part of the rotation. So all g_ab vanish, the derived Jacobi operators
vanish, and polarization with both cyclic identities gives zero.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H1

open scoped BigOperators
open Matrix

variable {n : ℕ}

lemma lin0 {f : (Fin n → ℝ) →ₗ[ℝ] ℝ} (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 := by
  have : f = 0 := LinearMap.pi_ext' fun i => by
    ext
    simpa using h i
  rw [this, LinearMap.zero_apply]

lemma lin1 {f : (Fin n → ℝ) → ℝ} (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r * f x) (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 :=
  lin0 (f := { toFun := f, map_add' := ha, map_smul' := hs }) h x

lemma ext5 {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (a1 : ∀ x y p q r b, F (x + y) p q r b = F x p q r b + F y p q r b)
    (a2 : ∀ x p y q r b, F x (p + y) q r b = F x p q r b + F x y q r b)
    (a3 : ∀ x p q y r b, F x p (q + y) r b = F x p q r b + F x p y r b)
    (a4 : ∀ x p q r y b, F x p q (r + y) b = F x p q r b + F x p q y b)
    (a5 : ∀ x p q r b y, F x p q r (b + y) = F x p q r b + F x p q r y)
    (s1 : ∀ (t : ℝ) x p q r b, F (t • x) p q r b = t * F x p q r b)
    (s2 : ∀ (t : ℝ) x p q r b, F x (t • p) q r b = t * F x p q r b)
    (s3 : ∀ (t : ℝ) x p q r b, F x p (t • q) r b = t * F x p q r b)
    (s4 : ∀ (t : ℝ) x p q r b, F x p q (t • r) b = t * F x p q r b)
    (s5 : ∀ (t : ℝ) x p q r b, F x p q r (t • b) = t * F x p q r b)
    (h : ∀ l i j k w, F (Pi.single l 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      (Pi.single w 1) = 0) (x p q r b : Fin n → ℝ) : F x p q r b = 0 :=
  lin1 (f := fun x => F x p q r b) (fun _ _ => a1 _ _ _ _ _ _) (fun _ _ => s1 _ _ _ _ _ _)
    (fun l => lin1 (f := fun p => F _ p q r b) (fun _ _ => a2 _ _ _ _ _ _)
      (fun _ _ => s2 _ _ _ _ _ _)
      (fun i => lin1 (f := fun q => F _ _ q r b) (fun _ _ => a3 _ _ _ _ _ _)
        (fun _ _ => s3 _ _ _ _ _ _)
        (fun j => lin1 (f := fun r => F _ _ _ r b) (fun _ _ => a4 _ _ _ _ _ _)
          (fun _ _ => s4 _ _ _ _ _ _)
          (fun k => lin1 (f := fun b => F _ _ _ _ b) (fun _ _ => a5 _ _ _ _ _ _)
            (fun _ _ => s5 _ _ _ _ _ _) (fun w => h l i j k w) b) r) q) p) x

section

/-- The rotated structure K = J A - A J as a form, for a skew trilinear form of the A's. -/
def Ka (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x u v : Fin n → ℝ) : ℝ :=
  -(α x (J *ᵥ u) v + α x u (J *ᵥ v))

/-- The cyclic sum for one structure. -/
def Ph (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x p q r b : Fin n → ℝ) : ℝ :=
  (Ka J α x p b * (q ⬝ᵥ J *ᵥ r) + (p ⬝ᵥ J *ᵥ b) * Ka J α x q r -
      (Ka J α x q b * (p ⬝ᵥ J *ᵥ r) + (q ⬝ᵥ J *ᵥ b) * Ka J α x p r) -
      2 * (Ka J α x p q * (r ⬝ᵥ J *ᵥ b) + (p ⬝ᵥ J *ᵥ q) * Ka J α x r b)) +
    (Ka J α p q b * (x ⬝ᵥ J *ᵥ r) + (q ⬝ᵥ J *ᵥ b) * Ka J α p x r -
      (Ka J α p x b * (q ⬝ᵥ J *ᵥ r) + (x ⬝ᵥ J *ᵥ b) * Ka J α p q r) -
      2 * (Ka J α p q x * (r ⬝ᵥ J *ᵥ b) + (q ⬝ᵥ J *ᵥ x) * Ka J α p r b)) +
    (Ka J α q x b * (p ⬝ᵥ J *ᵥ r) + (x ⬝ᵥ J *ᵥ b) * Ka J α q p r -
      (Ka J α q p b * (x ⬝ᵥ J *ᵥ r) + (p ⬝ᵥ J *ᵥ b) * Ka J α q x r) -
      2 * (Ka J α q x p * (r ⬝ᵥ J *ᵥ b) + (x ⬝ᵥ J *ᵥ p) * Ka J α q r b))

set_option maxHeartbeats 2000000 in
lemma u1 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    c1 * Ka J1 α x u x = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x u (J1 *ᵥ u) (J1 *ᵥ x) (J1 *ᵥ u)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (1/3) * h0

set_option maxHeartbeats 2000000 in
lemma r1 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    (c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x) - (c2 * Ka J2 α (J2 *ᵥ x) (J3 *ᵥ (J2 *ᵥ x)) (J2 *ᵥ x) + c3 * Ka J3 α (J2 *ᵥ x) (J2 *ᵥ (J2 *ᵥ x)) (J2 *ᵥ x)) = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J2 *ᵥ x) (J3 *ᵥ x) (J1 *ᵥ x) (J3 *ᵥ x)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (1/3) * h0

set_option maxHeartbeats 2000000 in
lemma r2 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    (c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x) + (c1 * Ka J1 α (J1 *ᵥ x) (J3 *ᵥ (J1 *ᵥ x)) (J1 *ᵥ x) + c3 * Ka J3 α (J1 *ᵥ x) (J1 *ᵥ (J1 *ᵥ x)) (J1 *ᵥ x)) = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J1 *ᵥ x) (J3 *ᵥ x) x (J1 *ᵥ x)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (1/3) * h0

end

section

set_option maxHeartbeats 2000000 in
lemma g12 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    4 * (c1 * Ka J1 α x (J2 *ᵥ u) u) - 3 * (c1 * Ka J1 α x (J2 *ᵥ x) x) + c2 * Ka J2 α x (J1 *ᵥ x) x = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J1 *ᵥ x) (J3 *ᵥ x) u (J1 *ᵥ u)
  have h1 := B x (J2 *ᵥ x) (J3 *ᵥ x) (J1 *ᵥ u) (J3 *ᵥ u)
  have h2 := B x u (J1 *ᵥ u) x (J2 *ᵥ x)
  have h3 := B x u (J1 *ᵥ u) (J1 *ᵥ x) (J3 *ᵥ x)
  have h4 := B x u (J1 *ᵥ u) u (J2 *ᵥ u)
  have h5 := B x u (J1 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h6 := B x u (J2 *ᵥ u) (J2 *ᵥ x) (J3 *ᵥ x)
  have h7 := B x (J1 *ᵥ u) (J3 *ᵥ u) (J2 *ᵥ x) (J3 *ᵥ x)
  have h8 := B x (J2 *ᵥ u) (J3 *ᵥ u) x (J2 *ᵥ x)
  have h9 := B x (J2 *ᵥ u) (J3 *ᵥ u) u (J2 *ᵥ u)
  have h10 := B x (J2 *ᵥ u) (J3 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h11 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) x (J3 *ᵥ x)
  have h12 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) u (J3 *ᵥ u)
  have h13 := B (J1 *ᵥ x) u (J3 *ᵥ u) u (J1 *ᵥ u)
  have h14 := B (J1 *ᵥ x) u (J3 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h15 := B (J1 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) u (J1 *ᵥ u)
  have h16 := B (J1 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h17 := B (J2 *ᵥ x) u (J3 *ᵥ u) u (J2 *ᵥ u)
  have h18 := B (J2 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h19 := B (J3 *ᵥ x) u (J3 *ᵥ u) x (J3 *ᵥ x)
  have h20 := B (J3 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) x (J3 *ᵥ x)
  have h21 := B (J1 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u) x (J3 *ᵥ u)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h1
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h2
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h3
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h4
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h5
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h6
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h7
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h8
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h9
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h10
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h11
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h12
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h13
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h14
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h15
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h16
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h17
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h18
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h19
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h20
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h21
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (-3/8) * h0 +
    (3/8) * h1 +
    (15/32) * h2 +
    (-1/8) * h3 +
    (-9/32) * h4 +
    (9/32) * h5 +
    (-1/32) * h6 +
    (3/32) * h7 +
    (17/32) * h8 +
    (-9/32) * h9 +
    (5/32) * h10 +
    (-1/4) * h11 +
    (3/8) * h12 +
    (-1/32) * h13 +
    (-3/32) * h14 +
    (-3/32) * h15 +
    (-1/32) * h16 +
    (-1/8) * h17 +
    (1/8) * h18 +
    (-3/32) * h19 +
    (-3/32) * h20 +
    (1/16) * h21

end

section

set_option maxHeartbeats 2000000 in
lemma g21 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    4 * (c2 * Ka J2 α x (J1 *ᵥ u) u) - 3 * (c2 * Ka J2 α x (J1 *ᵥ x) x) + c1 * Ka J1 α x (J2 *ᵥ x) x = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J1 *ᵥ x) (J3 *ᵥ x) u (J1 *ᵥ u)
  have h1 := B x (J2 *ᵥ x) (J3 *ᵥ x) u (J2 *ᵥ u)
  have h2 := B x u (J1 *ᵥ u) (J1 *ᵥ x) (J3 *ᵥ x)
  have h3 := B x u (J2 *ᵥ u) x (J1 *ᵥ x)
  have h4 := B x u (J2 *ᵥ u) (J2 *ᵥ x) (J3 *ᵥ x)
  have h5 := B x u (J2 *ᵥ u) u (J1 *ᵥ u)
  have h6 := B x u (J2 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h7 := B x (J1 *ᵥ u) (J3 *ᵥ u) x (J1 *ᵥ x)
  have h8 := B x (J1 *ᵥ u) (J3 *ᵥ u) u (J1 *ᵥ u)
  have h9 := B x (J1 *ᵥ u) (J3 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h10 := B x (J2 *ᵥ u) (J3 *ᵥ u) (J1 *ᵥ x) (J3 *ᵥ x)
  have h11 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) x (J3 *ᵥ x)
  have h12 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) u (J3 *ᵥ u)
  have h13 := B (J1 *ᵥ x) u (J3 *ᵥ u) u (J1 *ᵥ u)
  have h14 := B (J1 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h15 := B (J2 *ᵥ x) u (J3 *ᵥ u) u (J2 *ᵥ u)
  have h16 := B (J2 *ᵥ x) u (J3 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h17 := B (J2 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) u (J2 *ᵥ u)
  have h18 := B (J2 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h19 := B (J3 *ᵥ x) u (J3 *ᵥ u) x (J3 *ᵥ x)
  have h20 := B (J3 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) x (J3 *ᵥ x)
  have h21 := B u (J2 *ᵥ u) (J3 *ᵥ u) x (J2 *ᵥ u)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h1
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h2
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h3
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h4
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h5
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h6
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h7
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h8
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h9
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h10
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h11
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h12
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h13
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h14
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h15
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h16
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h17
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h18
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h19
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h20
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h21
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (3/8) * h0 +
    (3/8) * h1 +
    (1/32) * h2 +
    (13/32) * h3 +
    (1/8) * h4 +
    (-9/32) * h5 +
    (-5/32) * h6 +
    (-19/32) * h7 +
    (9/32) * h8 +
    (9/32) * h9 +
    (3/32) * h10 +
    (1/4) * h11 +
    (-3/8) * h12 +
    (1/8) * h13 +
    (1/8) * h14 +
    (1/32) * h15 +
    (-3/32) * h16 +
    (3/32) * h17 +
    (-1/32) * h18 +
    (3/32) * h19 +
    (3/32) * h20 +
    (1/16) * h21

end

section

/-- A five-linear form with the symmetries of a covariant derivative of a curvature tensor
vanishes when its derived Jacobi operators vanish. -/
lemma polar {V : Type} [AddCommGroup V] {G : V → V → V → V → V → ℝ}
    (a1 : ∀ x y p q r b, G (x + y) p q r b = G x p q r b + G y p q r b)
    (a2 : ∀ x p y q r b, G x (p + y) q r b = G x p q r b + G x y q r b)
    (a3 : ∀ x p q y r b, G x p (q + y) r b = G x p q r b + G x p y r b)
    (a4 : ∀ x p q r y b, G x p q (r + y) b = G x p q r b + G x p q y b)
    (a5 : ∀ x p q r b y, G x p q r (b + y) = G x p q r b + G x p q r y)
    (a : ∀ x p q r b, G x p q r b + G x q p r b = 0)
    (s : ∀ x p q r b, G x p q r b - G x r b p q = 0)
    (b1 : ∀ x p q r b, G x p q r b + G x q r p b + G x r p q b = 0)
    (b2 : ∀ x p q r b, G x p q r b + G p q x r b + G q x p r b = 0)
    (T : ∀ x y, G x y x x y = 0) (e0 e1 e2 e3 e4 : V) : G e0 e1 e2 e3 e4 = 0 := by
  have t2 : ∀ x p b, G x p x x b = 0 := by
    intro x p b
    have h := T x (p + b)
    simp only [a2, a5] at h
    linarith [T x p, T x b, s x b x x p, a x x p b x, a x x p x b, s x x p b x, a x b x x p,
      s x x p x b, a x p x b x, s x p x b x]
  have t3 : ∀ y w x1 x2 x3, G x1 y x2 x3 w + G x1 y x3 x2 w + G x2 y x1 x3 w + G x2 y x3 x1 w +
      G x3 y x1 x2 w + G x3 y x2 x1 w = 0 := by
    intro y w x1 x2 x3
    have h1 := t2 (x1 + x2 + x3) y w
    have h2 := t2 (x1 + x2) y w
    have h3 := t2 (x1 + x3) y w
    have h4 := t2 (x2 + x3) y w
    simp only [a1, a3, a4] at h1 h2 h3 h4
    linarith [t2 x1 y w, t2 x2 y w, t2 x3 y w]
  linear_combination (1/3) * a e0 e1 e2 e3 e4 +
    (1/3) * s e0 e1 e2 e3 e4 +
    (1/6) * b1 e0 e1 e2 e3 e4 +
    (1/12) * b2 e0 e1 e2 e3 e4 +
    (1/6) * s e0 e1 e2 e4 e3 +
    (-1/12) * b2 e0 e1 e2 e4 e3 +
    (-1/12) * a e0 e1 e3 e2 e4 +
    (1/12) * s e0 e1 e3 e2 e4 +
    (-1/12) * b1 e0 e1 e3 e2 e4 +
    (1/12) * s e0 e1 e4 e2 e3 +
    (-1/12) * b2 e0 e3 e1 e2 e4 +
    (1/12) * b2 e0 e3 e2 e1 e4 +
    (1/6) * a e0 e3 e4 e1 e2 +
    (1/6) * b2 e0 e3 e4 e1 e2 +
    (-1/12) * a e0 e3 e4 e2 e1 +
    (1/6) * s e0 e3 e4 e2 e1 +
    (-1/12) * b2 e0 e3 e4 e2 e1 +
    (1/12) * s e0 e4 e3 e2 e1 +
    (1/12) * s e1 e0 e3 e2 e4 +
    (1/12) * b2 e1 e2 e3 e0 e4 +
    (-1/12) * a e2 e0 e1 e3 e4 +
    (1/12) * a e2 e0 e1 e4 e3 +
    (-1/12) * a e2 e1 e3 e0 e4 +
    (1/12) * s e2 e1 e4 e0 e3 +
    (-1/6) * a e3 e0 e4 e1 e2 +
    (1/6) * s e3 e0 e4 e1 e2 +
    (1/12) * a e3 e0 e4 e2 e1 +
    (1/12) * s e3 e2 e1 e0 e4 +
    (1/12) * a e4 e0 e1 e2 e3 +
    (-1/12) * b1 e4 e0 e1 e2 e3 +
    (1/12) * s e4 e0 e3 e2 e1 +
    (1/6) * s e4 e1 e2 e0 e3 +
    (-1/12) * t3 e1 e3 e0 e2 e4 +
    (1/12) * t3 e1 e4 e0 e2 e3 +
    (1/12) * t3 e2 e3 e0 e1 e4 +
    (-1/12) * t3 e2 e4 e0 e1 e3

end

section

/-- The derivative form for one structure. -/
def Dv (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x p q r b : Fin n → ℝ) : ℝ :=
  Ka J α x p b * (q ⬝ᵥ J *ᵥ r) + (p ⬝ᵥ J *ᵥ b) * Ka J α x q r -
      (Ka J α x q b * (p ⬝ᵥ J *ᵥ r) + (q ⬝ᵥ J *ᵥ b) * Ka J α x p r) -
      2 * (Ka J α x p q * (r ⬝ᵥ J *ᵥ b) + (p ⬝ᵥ J *ᵥ q) * Ka J α x r b)

lemma ph_eq (J : Matrix (Fin n) (Fin n) ℝ) (α) (x p q r b : Fin n → ℝ) :
    Ph J α x p q r b = Dv J α x p q r b + Dv J α p q x r b + Dv J α q x p r b := by
  simp only [Ph, Dv]

lemma form (A : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    ∃ α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ,
      ∀ x u v, α x u v = ∑ l, x l * (u ⬝ᵥ A l *ᵥ v) := by
  refine ⟨∑ l, (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (Matrix.toBilin' (A l)),
    fun x u v => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (Matrix.toBilin'_apply' (A l) u v)

variable (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)

lemma dv1 (x y p q r b : Fin n → ℝ) :
    Dv J α (x + y) p q r b = Dv J α x p q r b + Dv J α y p q r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply]; ring
lemma dv2 (x p y q r b : Fin n → ℝ) :
    Dv J α x (p + y) q r b = Dv J α x p q r b + Dv J α x y q r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv3 (x p q y r b : Fin n → ℝ) :
    Dv J α x p (q + y) r b = Dv J α x p q r b + Dv J α x p y r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv4 (x p q r y b : Fin n → ℝ) :
    Dv J α x p q (r + y) b = Dv J α x p q r b + Dv J α x p q y b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv5 (x p q r b y : Fin n → ℝ) :
    Dv J α x p q r (b + y) = Dv J α x p q r b + Dv J α x p q r y := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma ds1 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α (t • x) p q r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
lemma ds2 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x (t • p) q r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds3 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p (t • q) r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds4 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p q (t • r) b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds5 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p q r (t • b) = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring

variable {J α}

lemma sd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u v : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

lemma dbasis (hJ : J.transpose = -J) {A : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hα : ∀ x u v, α x u v = ∑ l, x l * (u ⬝ᵥ A l *ᵥ v)) (q i j k l : Fin n) :
    Dv J α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      (J * A q - A q * J) i l * J j k + J i l * (J * A q - A q * J) j k -
        ((J * A q - A q * J) j l * J i k + J j l * (J * A q - A q * J) i k) -
        2 * ((J * A q - A q * J) i j * J k l + J i j * (J * A q - A q * J) k l) := by
  have h1 : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := fun M i j => by simp
  have h2 : ∀ (u v : Fin n → ℝ), α (Pi.single q 1) u v = u ⬝ᵥ A q *ᵥ v := fun u v => by
    rw [hα]; simp [Pi.single_apply]
  have h3 : ∀ i j : Fin n, Ka J α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1) =
      (J * A q - A q * J) i j := by
    intro i j
    rw [Ka, h2, h2, Matrix.sub_apply, ← h1 (J * A q), ← h1 (A q * J), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, sd hJ (Pi.single i 1), dotProduct_comm (A q *ᵥ _)]
    ring
  simp only [Dv, h1, h3]

lemma d_a (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) : Dv J α x p q r b + Dv J α x q p r b = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x q p, hJ q p]; ring
lemma d_s (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) : Dv J α x p q r b - Dv J α x r b p q = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x r q, hJ r q, k x b p, hJ b p, k x b q, hJ b q, k x r p, hJ r p]; ring
lemma d_b (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) :
    Dv J α x p q r b + Dv J α x q r p b + Dv J α x r p q b = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x r q, hJ r q, k x q p, hJ q p, k x r p, hJ r p]; ring
lemma d_t (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x y : Fin n → ℝ) : Dv J α x y x x y = 6 * (Ka J α x y x * (y ⬝ᵥ J *ᵥ x)) := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  have k0 : ∀ x u, Ka J α x u u = 0 := fun x u => by linarith [k x u u]
  have w0 : ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun u => by linarith [hJ u u]
  simp only [Dv, k0, w0]
  rw [k x x y, hJ x y]; ring

end

section

/-- A quaternionic triple with a cyclic family of rotations. -/
structure Tr (J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (c1 c2 c3 : ℝ) : Prop where
  m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v
  m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v
  m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v)
  m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)
  m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v
  m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v
  m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v
  m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)
  m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v
  g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)
  g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v)
  g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v)
  sk : ∀ z u v, α z u v = -α z v u
  B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b + c3 * Ph J3 α x p q r b = 0

variable {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ}
  {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ} {c1 c2 c3 : ℝ}

lemma Tr.cyc (h : Tr J1 J2 J3 α c1 c2 c3) : Tr J2 J3 J1 α c2 c3 c1 :=
  ⟨h.m22, h.m23, h.m21, h.m32, h.m33, h.m31, h.m12, h.m13, h.m11, h.g2, h.g3, h.g1, h.sk,
    fun x p q r b => by linarith [h.B x p q r b]⟩

lemma pos {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)

lemma scale {x u : Fin n → ℝ} (hx : x ≠ 0) (hu : u ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ (t • u) ⬝ᵥ (t • u) = x ⬝ᵥ x := by
  have h1 := pos hx
  have h2 := pos hu
  have h3 : 0 < (x ⬝ᵥ x) / (u ⬝ᵥ u) := div_pos h1 h2
  refine ⟨Real.sqrt ((x ⬝ᵥ x) / (u ⬝ᵥ u)), (Real.sqrt_pos.2 h3).ne', ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt h3.le, div_mul_cancel₀ _ h2.ne']

lemma exu (hn : 4 < n) (J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ u : Fin n → ℝ, u ⬝ᵥ u = x ⬝ᵥ x ∧ u ⬝ᵥ x = 0 ∧ u ⬝ᵥ J1 *ᵥ x = 0 ∧ u ⬝ᵥ J2 *ᵥ x = 0 ∧
      u ⬝ᵥ J3 *ᵥ x = 0 := by
  have hk := LinearMap.ker_ne_bot_of_finrank_lt
    (f := (Matrix.of ![x, J1 *ᵥ x, J2 *ᵥ x, J3 *ᵥ x]).mulVecLin) (by simpa using hn)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
  have h0 : x ⬝ᵥ u = 0 := congrFun hu 0
  have h1 : (J1 *ᵥ x) ⬝ᵥ u = 0 := congrFun hu 1
  have h2 : (J2 *ᵥ x) ⬝ᵥ u = 0 := congrFun hu 2
  have h3 : (J3 *ᵥ x) ⬝ᵥ u = 0 := congrFun hu 3
  rw [dotProduct_comm] at h0 h1 h2 h3
  obtain ⟨t, -, ht⟩ := scale hx hu0
  exact ⟨t • u, ht, by rw [smul_dotProduct, h0, smul_zero], by rw [smul_dotProduct, h1, smul_zero],
    by rw [smul_dotProduct, h2, smul_zero], by rw [smul_dotProduct, h3, smul_zero]⟩

lemma Tr.anti (h : Tr J1 J2 J3 α c1 c2 c3) (x u : Fin n → ℝ) :
    Ka J2 α x (J1 *ᵥ u) u = -Ka J1 α x (J2 *ᵥ u) u := by
  simp only [Ka, h.m21, h.m12, map_neg, LinearMap.neg_apply]
  linarith [h.sk x (J1 *ᵥ u) (J2 *ᵥ u)]

lemma Tr.L1 (h : Tr J1 J2 J3 α c1 c2 c3) (hn : 4 < n) (x : Fin n → ℝ) :
    (c1 + c2) * (c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x) = 0 := by
  by_cases hx : x = 0
  · simp [hx, Ka]
  obtain ⟨u, gu, gux, u1, u2, u3⟩ := exu hn J1 J2 J3 hx
  have a := g12 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  have b := g21 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  rw [h.anti] at a
  rw [h.anti, h.anti] at b
  rw [h.anti]
  linear_combination c2 * a + c1 * b

lemma Tr.gam (h : Tr J1 J2 J3 α c1 c2 c3) (hn : 4 < n) (x : Fin n → ℝ) :
    c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x = 0 := by
  by_cases hx : x = 0
  · simp [hx, Ka]
  obtain ⟨u, gu, gux, u1, u2, u3⟩ := exu hn J1 J2 J3 hx
  have a := r1 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  have b := r2 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  have e1 := h.L1 hn x
  have e2 := h.cyc.L1 hn (J2 *ᵥ x)
  have e3 := h.cyc.cyc.L1 hn (J1 *ᵥ x)
  have e4 := h.anti x x
  generalize Ka J1 α x (J2 *ᵥ x) x = b1 at *
  generalize Ka J2 α x (J1 *ᵥ x) x = b2 at *
  generalize hγ : c1 * b1 + c2 * b2 = γ at *
  have f2 : (c2 + c3) * γ = 0 := by linear_combination (c2 + c3) * a + e2
  have f3 : (c3 + c1) * γ = 0 := by linear_combination (c3 + c1) * b - e3
  have h1 : c1 * γ = 0 := by linear_combination (e1 + f3 - f2) / 2
  have h2 : c2 * γ = 0 := by linear_combination (e1 + f2 - f3) / 2
  have : γ * γ = 0 := by linear_combination (-γ) * hγ + b1 * h1 + b2 * h2
  exact mul_self_eq_zero.1 this

lemma Tr.per (h : Tr J1 J2 J3 α c1 c2 c3) {x u : Fin n → ℝ} (hx : x ≠ 0) (gux : u ⬝ᵥ x = 0)
    (h1 : u ⬝ᵥ J1 *ᵥ x = 0) (h2 : u ⬝ᵥ J2 *ᵥ x = 0) (h3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    c1 * Ka J1 α x u x = 0 := by
  by_cases hu : u = 0
  · simp [hu, Ka]
  obtain ⟨t, ht, gu⟩ := scale hx hu
  have a := OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H1.u1 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu (by rw [smul_dotProduct, gux, smul_zero])
    (by rw [smul_dotProduct, h1, smul_zero]) (by rw [smul_dotProduct, h2, smul_zero])
    (by rw [smul_dotProduct, h3, smul_zero])
  refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_left ht
  rw [← a]
  simp only [Ka, Matrix.mulVec_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The value of the first structure on a general vector. -/
lemma Tr.val (h : Tr J1 J2 J3 α c1 c2 c3) {x : Fin n → ℝ} (hx : x ≠ 0) (y : Fin n → ℝ) :
    c1 * Ka J1 α x y x * (x ⬝ᵥ x) = c1 * ((y ⬝ᵥ J2 *ᵥ x) * Ka J1 α x (J2 *ᵥ x) x +
      (y ⬝ᵥ J3 *ᵥ x) * Ka J1 α x (J3 *ᵥ x) x) := by
  have hp := (pos hx).ne'
  have w0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      x ⬝ᵥ J *ᵥ x = 0 := fun h => by
    have := h x x
    rw [dotProduct_comm] at this
    linarith
  have x1 := w0 h.g1
  have x2 := w0 h.g2
  have x3 := w0 h.g3
  obtain ⟨u, hu⟩ : ∃ u, u = (x ⬝ᵥ x) • y - (y ⬝ᵥ x) • x - (y ⬝ᵥ J1 *ᵥ x) • (J1 *ᵥ x) -
    (y ⬝ᵥ J2 *ᵥ x) • (J2 *ᵥ x) - (y ⬝ᵥ J3 *ᵥ x) • (J3 *ᵥ x) := ⟨_, rfl⟩
  have k := h.per (u := u) hx
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3]
        ring)
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3,
          h.m11, h.m21, h.m31, dotProduct_neg]
        ring)
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3,
          h.m12, h.m22, h.m32, dotProduct_neg]
        ring)
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3,
          h.m13, h.m23, h.m33, dotProduct_neg]
        ring)
  have s0 : ∀ v, α x v v = 0 := fun v => by linarith [h.sk x v v]
  have k1 : Ka J1 α x (J1 *ᵥ x) x = 0 := by
    simp only [Ka, h.m11, map_neg, LinearMap.neg_apply, s0]; ring
  have k2 : Ka J1 α x x x = 0 := by
    simp only [Ka]; linarith [h.sk x (J1 *ᵥ x) x]
  have k3 : Ka J1 α x u x = (x ⬝ᵥ x) * Ka J1 α x y x - (y ⬝ᵥ x) * Ka J1 α x x x -
      (y ⬝ᵥ J1 *ᵥ x) * Ka J1 α x (J1 *ᵥ x) x - (y ⬝ᵥ J2 *ᵥ x) * Ka J1 α x (J2 *ᵥ x) x -
      (y ⬝ᵥ J3 *ᵥ x) * Ka J1 α x (J3 *ᵥ x) x := by
    simp only [hu, Ka, Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [k3, k1, k2] at k
  linear_combination k

lemma Tr.jac (h : Tr J1 J2 J3 α c1 c2 c3) (hn : 4 < n) (x y : Fin n → ℝ) :
    c1 * (Ka J1 α x y x * (y ⬝ᵥ J1 *ᵥ x)) + c2 * (Ka J2 α x y x * (y ⬝ᵥ J2 *ᵥ x)) +
      c3 * (Ka J3 α x y x * (y ⬝ᵥ J3 *ᵥ x)) = 0 := by
  by_cases hx : x = 0
  · simp [hx, Ka]
  refine (mul_eq_zero.1 (?_ : (x ⬝ᵥ x) * _ = 0)).resolve_left (pos hx).ne'
  linear_combination (y ⬝ᵥ J1 *ᵥ x) * h.val hx y + (y ⬝ᵥ J2 *ᵥ x) * h.cyc.val hx y +
    (y ⬝ᵥ J3 *ᵥ x) * h.cyc.cyc.val hx y +
    (y ⬝ᵥ J1 *ᵥ x) * (y ⬝ᵥ J2 *ᵥ x) * h.gam hn x +
    (y ⬝ᵥ J2 *ᵥ x) * (y ⬝ᵥ J3 *ᵥ x) * h.cyc.gam hn x +
    (y ⬝ᵥ J3 *ᵥ x) * (y ⬝ᵥ J1 *ᵥ x) * h.cyc.cyc.gam hn x

lemma main3 (hn : 4 < n) (a1 : J1.transpose = -J1) (a2 : J2.transpose = -J2)
    (b1 : J1 * J1 = -1) (b2 : J2 * J2 = -1) (b3 : J1 * J2 = -(J2 * J1)) (e : J3 = J1 * J2)
    {A : Fin n → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ q, (A q).transpose = -A q)
    {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hD : ∀ q i j k l, D q i j k l =
      c1 * ((J1 * A q - A q * J1) i l * J1 j k + J1 i l * (J1 * A q - A q * J1) j k -
        ((J1 * A q - A q * J1) j l * J1 i k + J1 j l * (J1 * A q - A q * J1) i k) -
        2 * ((J1 * A q - A q * J1) i j * J1 k l + J1 i j * (J1 * A q - A q * J1) k l)) +
      c2 * ((J2 * A q - A q * J2) i l * J2 j k + J2 i l * (J2 * A q - A q * J2) j k -
        ((J2 * A q - A q * J2) j l * J2 i k + J2 j l * (J2 * A q - A q * J2) i k) -
        2 * ((J2 * A q - A q * J2) i j * J2 k l + J2 i j * (J2 * A q - A q * J2) k l)) +
      c3 * ((J3 * A q - A q * J3) i l * J3 j k + J3 i l * (J3 * A q - A q * J3) j k -
        ((J3 * A q - A q * J3) j l * J3 i k + J3 j l * (J3 * A q - A q * J3) i k) -
        2 * ((J3 * A q - A q * J3) i j * J3 k l + J3 i j * (J3 * A q - A q * J3) k l)))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) (q i j k l : Fin n) :
    D q i j k l = 0 := by
  obtain ⟨α, hα⟩ := form A
  have a3 : J3.transpose = -J3 := by
    rw [e, Matrix.transpose_mul, a1, a2, neg_mul_neg, b3, neg_neg]
  have m31 : J3 * J1 = J2 := by
    rw [e, b3, neg_mul, mul_assoc, b1]; simp
  have m13 : J1 * J3 = -J2 := by rw [e, ← mul_assoc, b1]; simp
  have m23 : J2 * J3 = J1 := by
    rw [e, b3, mul_neg, ← mul_assoc, b2]; simp
  have m32 : J3 * J2 = -J1 := by rw [e, mul_assoc, b2]; simp
  have m33 : J3 * J3 = -1 := by
    calc J3 * J3 = J3 * J1 * J2 := by rw [mul_assoc, ← e]
      _ = -1 := by rw [m31, b2]
  have m21 : J2 * J1 = -J3 := by rw [e, b3, neg_neg]
  have gg : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, J.transpose = -J →
      ∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v) := fun hJ u v => by
    rw [dotProduct_comm]; exact sd hJ v u
  have sk : ∀ z u v, α z u v = -α z v u := fun z u v => by
    rw [hα, hα, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [sd (hA l) u v]; ring
  have dG : ∀ q i j k l, c1 * Dv J1 α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1)
      (Pi.single k 1) (Pi.single l 1) + c2 * Dv J2 α (Pi.single q 1) (Pi.single i 1)
      (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) + c3 * Dv J3 α (Pi.single q 1)
      (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) = D q i j k l := by
    intro q i j k l
    rw [dbasis a1 hα, dbasis a2 hα, dbasis a3 hα, hD]
  have hT : Tr J1 J2 J3 α c1 c2 c3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gg a1, gg a2, gg a3, sk, ?_⟩
    · intro v; rw [Matrix.mulVec_mulVec, b1, Matrix.neg_mulVec, Matrix.one_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, ← e]
    · intro v; rw [Matrix.mulVec_mulVec, m13, Matrix.neg_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, m21, Matrix.neg_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, b2, Matrix.neg_mulVec, Matrix.one_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, m23]
    · intro v; rw [Matrix.mulVec_mulVec, m31]
    · intro v; rw [Matrix.mulVec_mulVec, m32, Matrix.neg_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, m33, Matrix.neg_mulVec, Matrix.one_mulVec]
    · simp only [ph_eq]
      refine ext5 (F := fun x p q r b =>
        c1 * (Dv J1 α x p q r b + Dv J1 α p q x r b + Dv J1 α q x p r b) +
        c2 * (Dv J2 α x p q r b + Dv J2 α p q x r b + Dv J2 α q x p r b) +
        c3 * (Dv J3 α x p q r b + Dv J3 α p q x r b + Dv J3 α q x p r b))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      iterate 5 (intros; simp only [dv1, dv2, dv3, dv4, dv5]; ring)
      iterate 5 (intros; simp only [ds1, ds2, ds3, ds4, ds5]; ring)
      intro l i j k b
      have := hB l i j k b
      rw [← dG, ← dG, ← dG] at this
      linear_combination this
  have w1 := sd a1
  have w2 := sd a2
  have w3 := sd a3
  rw [← dG]
  refine polar (G := fun x p q r b => c1 * Dv J1 α x p q r b + c2 * Dv J2 α x p q r b +
    c3 * Dv J3 α x p q r b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
  · intros; simp only [dv1]; ring
  · intros; simp only [dv2]; ring
  · intros; simp only [dv3]; ring
  · intros; simp only [dv4]; ring
  · intros; simp only [dv5]; ring
  · intro x p q r b
    linear_combination c1 * d_a w1 sk x p q r b + c2 * d_a w2 sk x p q r b +
      c3 * d_a w3 sk x p q r b
  · intro x p q r b
    linear_combination c1 * d_s w1 sk x p q r b + c2 * d_s w2 sk x p q r b +
      c3 * d_s w3 sk x p q r b
  · intro x p q r b
    linear_combination c1 * d_b w1 sk x p q r b + c2 * d_b w2 sk x p q r b +
      c3 * d_b w3 sk x p q r b
  · intro x p q r b
    have := hT.B x p q r b
    simp only [ph_eq] at this
    linear_combination this
  · intro x y
    simp only [d_t w1 sk, d_t w2 sk, d_t w3 sk]
    linear_combination 6 * hT.jac hn x y

lemma final (hn : 4 < n) {c : Fin 3 → ℝ} {J : Fin 3 → Matrix (Fin n) (Fin n) ℝ}
    {A : Fin n → Matrix (Fin n) (Fin n) ℝ} {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (hq : ∃ s t r, s ≠ t ∧ t ≠ r ∧ s ≠ r ∧ (J s * J t = J r ∨ J s * J t = -J r))
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l =
        ∑ s, c s * ((J s * A q - A q * J s) i l * J s j k + J s i l * (J s * A q - A q * J s) j k -
          ((J s * A q - A q * J s) j l * J s i k + J s j l * (J s * A q - A q * J s) i k) -
          2 * ((J s * A q - A q * J s) i j * J s k l + J s i j * (J s * A q - A q * J s) k l)))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∀ q i j k l, D q i j k l = 0 := by
  obtain ⟨s, t, r, hst, htr, hsr, h⟩ := hq
  have hu : ∀ s t r : Fin 3, s ≠ t → t ≠ r → s ≠ r → (Finset.univ : Finset (Fin 3)) = {s, t, r} := by
    decide
  have hs : ∀ f : Fin 3 → ℝ, ∑ s, f s = f s + f t + f r := fun f => by
    rw [hu s t r hst htr hsr, Finset.sum_insert (by simp [hst, hsr]),
      Finset.sum_insert (by simp [htr]), Finset.sum_singleton, add_assoc]
  refine main3 (c1 := c s) (c2 := c t) (c3 := c r) (J1 := J s) (J2 := J t) (J3 := J s * J t) hn
    (hJ1 s) (hJ1 t) (hJ2 s) (hJ2 t) (hJ3 s t hst) rfl hA (fun q i j k l => ?_) hB
  rw [hD, hs]
  rcases h with h | h
  · rw [h]
  · rw [h]
    simp only [neg_mul, mul_neg, Matrix.sub_apply, Matrix.neg_apply]
    ring

end

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n hn _ c J A D hJ1 hJ2 hJ3 hq hA hD hB
  exact final (by omega) hJ1 hJ2 hJ3 hq hA hD hB

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H1.main
