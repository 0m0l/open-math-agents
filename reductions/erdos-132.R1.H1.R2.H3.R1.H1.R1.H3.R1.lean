import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1

/-!
# The extension step, one hypothesis per shape family

Four of the seven points avoid the largest distance `c`, so they use only `a < b`: squared distances
`a², b²` of four planar points have Cayley–Menger determinant 0, and of the 64 colourings this leaves
six shapes (`shapes`): a square, four vertices of a regular pentagon, two kites with b² = (2 + √3) a²,
an equilateral triangle with its centre, and a rhombus of two equilateral triangles. `main` finds the
shape and hands the seven points to the hypothesis for that shape:
- H1: square and pentagon,
- H2: the two kites,
- H3: the triangle with its centre,
- H4: the rhombus.
Each hypothesis says the three further points (distances to the four in {a, b, c}) cannot complete the
set with at least eight pairs at distance `b`. Proofs: Cayley–Menger determinants of the shape with
one and two further points leave a few patterns (exact `linear_combination` certificates); for the
triangle and the rhombus three points remain only as the hexagon with its centre, which has six pairs
at distance `b`.
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1 of step erdos-132.R1.H1.R2.H3.R1.H1.R1.H3
-- Credit: @MisterElmo
-- `dist_sq_eq` is copied from proofs/erdos-132.R1.H1.R2.H1.lean (@yhay81).

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1

/-- No seven-point configuration extends a square (b = √2 a) and four vertices of a regular pentagon. -/
def H1 : Prop :=
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ)
      (p0 p1 p2 p3 r1 r2 r3 : EuclideanSpace ℝ (Fin 2)),
      0 < a → a < b → b < c → (b^2) = 2*(a^2) →
      dist p0 p1 = a → dist p0 p2 = b → dist p0 p3 = a → dist p1 p2 = a → dist p1 p3 = b → dist p2 p3 = a →
      (∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        dist x y = a ∨ dist x y = b ∨ dist x y = c) →
      (dist r1 r2 = a ∨ dist r1 r2 = b ∨ dist r1 r2 = c) →
      (dist r1 r3 = a ∨ dist r1 r3 = b ∨ dist r1 r3 = c) →
      (dist r2 r3 = a ∨ dist r2 r3 = b ∨ dist r2 r3 = c) →
      (∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3) →
      8 ≤ pairMultiplicity A b → False) ∧
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ)
      (p0 p1 p2 p3 r1 r2 r3 : EuclideanSpace ℝ (Fin 2)),
      0 < a → a < b → b < c → (b^2)^2 - 3*(a^2)*(b^2) + (a^2)^2 = 0 →
      dist p0 p1 = a → dist p0 p2 = b → dist p0 p3 = b → dist p1 p2 = a → dist p1 p3 = b → dist p2 p3 = a →
      (∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        dist x y = a ∨ dist x y = b ∨ dist x y = c) →
      (dist r1 r2 = a ∨ dist r1 r2 = b ∨ dist r1 r2 = c) →
      (dist r1 r3 = a ∨ dist r1 r3 = b ∨ dist r1 r3 = c) →
      (dist r2 r3 = a ∨ dist r2 r3 = b ∨ dist r2 r3 = c) →
      (∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3) →
      8 ≤ pairMultiplicity A b → False)

/-- No seven-point configuration extends the first kite with b² = (2 + √3) a² and the second kite with b² = (2 + √3) a². -/
def H2 : Prop :=
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ)
      (p0 p1 p2 p3 r1 r2 r3 : EuclideanSpace ℝ (Fin 2)),
      0 < a → a < b → b < c → (b^2)^2 - 4*(a^2)*(b^2) + (a^2)^2 = 0 →
      dist p0 p1 = a → dist p0 p2 = a → dist p0 p3 = a → dist p1 p2 = a → dist p1 p3 = b → dist p2 p3 = b →
      (∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        dist x y = a ∨ dist x y = b ∨ dist x y = c) →
      (dist r1 r2 = a ∨ dist r1 r2 = b ∨ dist r1 r2 = c) →
      (dist r1 r3 = a ∨ dist r1 r3 = b ∨ dist r1 r3 = c) →
      (dist r2 r3 = a ∨ dist r2 r3 = b ∨ dist r2 r3 = c) →
      (∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3) →
      8 ≤ pairMultiplicity A b → False) ∧
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ)
      (p0 p1 p2 p3 r1 r2 r3 : EuclideanSpace ℝ (Fin 2)),
      0 < a → a < b → b < c → (b^2)^2 - 4*(a^2)*(b^2) + (a^2)^2 = 0 →
      dist p0 p1 = a → dist p0 p2 = a → dist p0 p3 = b → dist p1 p2 = b → dist p1 p3 = b → dist p2 p3 = b →
      (∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        dist x y = a ∨ dist x y = b ∨ dist x y = c) →
      (dist r1 r2 = a ∨ dist r1 r2 = b ∨ dist r1 r2 = c) →
      (dist r1 r3 = a ∨ dist r1 r3 = b ∨ dist r1 r3 = c) →
      (dist r2 r3 = a ∨ dist r2 r3 = b ∨ dist r2 r3 = c) →
      (∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3) →
      8 ≤ pairMultiplicity A b → False)

/-- No seven-point configuration extends an equilateral triangle with its centre. -/
def H3 : Prop :=
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ)
      (p0 p1 p2 p3 r1 r2 r3 : EuclideanSpace ℝ (Fin 2)),
      0 < a → a < b → b < c → (b^2) = 3*(a^2) →
      dist p0 p1 = a → dist p0 p2 = a → dist p0 p3 = a → dist p1 p2 = b → dist p1 p3 = b → dist p2 p3 = b →
      (∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        dist x y = a ∨ dist x y = b ∨ dist x y = c) →
      (dist r1 r2 = a ∨ dist r1 r2 = b ∨ dist r1 r2 = c) →
      (dist r1 r3 = a ∨ dist r1 r3 = b ∨ dist r1 r3 = c) →
      (dist r2 r3 = a ∨ dist r2 r3 = b ∨ dist r2 r3 = c) →
      (∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3) →
      8 ≤ pairMultiplicity A b → False)

/-- No seven-point configuration extends a rhombus of two equilateral triangles. -/
def H4 : Prop :=
    (∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ)
      (p0 p1 p2 p3 r1 r2 r3 : EuclideanSpace ℝ (Fin 2)),
      0 < a → a < b → b < c → (b^2) = 3*(a^2) →
      dist p0 p1 = a → dist p0 p2 = a → dist p0 p3 = a → dist p1 p2 = a → dist p1 p3 = a → dist p2 p3 = b →
      (∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        dist x y = a ∨ dist x y = b ∨ dist x y = c) →
      (dist r1 r2 = a ∨ dist r1 r2 = b ∨ dist r1 r2 = c) →
      (dist r1 r3 = a ∨ dist r1 r3 = b ∨ dist r1 r3 = c) →
      (dist r2 r3 = a ∨ dist r2 r3 = b ∨ dist r2 r3 = c) →
      (∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3) →
      8 ≤ pairMultiplicity A b → False)

lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma sd_comm (p q : EuclideanSpace ℝ (Fin 2)) : dist p q ^ 2 = dist q p ^ 2 := by rw [dist_comm]

lemma dsq {p q : EuclideanSpace ℝ (Fin 2)} {x : ℝ} (hx : 0 ≤ x) (h : dist p q ^ 2 = x ^ 2) : dist p q = x := by
  have h0 := dist_nonneg (x := p) (y := q)
  nlinarith [sq_nonneg (dist p q - x), sq_nonneg (dist p q + x)]

set_option maxHeartbeats 0 in
/-- Cayley–Menger: four points of the plane span no volume. -/
lemma cm_zero (p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2)) :
    let x01 := dist p0 p1 ^ 2; let x02 := dist p0 p2 ^ 2; let x03 := dist p0 p3 ^ 2
    let x12 := dist p1 p2 ^ 2; let x13 := dist p1 p3 ^ 2; let x23 := dist p2 p3 ^ 2
    (-2)*x01^2*x23 + (-2)*x01*x02*x12 + 2*x01*x02*x13 + 2*x01*x02*x23 + 2*x01*x03*x12 + (-2)*x01*x03*x13 + 2*x01*x03*x23 + 2*x01*x12*x23 + 2*x01*x13*x23 + (-2)*x01*x23^2 + (-2)*x02^2*x13 + 2*x02*x03*x12 + 2*x02*x03*x13 + (-2)*x02*x03*x23 + 2*x02*x12*x13 + (-2)*x02*x13^2 + 2*x02*x13*x23 + (-2)*x03^2*x12 + (-2)*x03*x12^2 + 2*x03*x12*x13 + 2*x03*x12*x23 + (-2)*x12*x13*x23 = 0 := by
  simp only [dist_sq_eq]
  ring

lemma cm_of {p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2)} {x01 x02 x03 x12 x13 x23 : ℝ} (h01 : dist p0 p1 ^ 2 = x01)
    (h02 : dist p0 p2 ^ 2 = x02) (h03 : dist p0 p3 ^ 2 = x03) (h12 : dist p1 p2 ^ 2 = x12) (h13 : dist p1 p3 ^ 2 = x13)
    (h23 : dist p2 p3 ^ 2 = x23) : (-2)*x01^2*x23 + (-2)*x01*x02*x12 + 2*x01*x02*x13 + 2*x01*x02*x23 + 2*x01*x03*x12 + (-2)*x01*x03*x13 + 2*x01*x03*x23 + 2*x01*x12*x23 + 2*x01*x13*x23 + (-2)*x01*x23^2 + (-2)*x02^2*x13 + 2*x02*x03*x12 + 2*x02*x03*x13 + (-2)*x02*x03*x23 + 2*x02*x12*x13 + (-2)*x02*x13^2 + 2*x02*x13*x23 + (-2)*x03^2*x12 + (-2)*x03*x12^2 + 2*x03*x12*x13 + 2*x03*x12*x23 + (-2)*x12*x13*x23 = 0 := by
  subst h01 h02 h03 h12 h13 h23
  exact cm_zero p0 p1 p2 p3

set_option maxHeartbeats 0 in
/-- Four points with squared distances in `{X, Y}` (`X < Y`) form one of six shapes. -/
lemma shapes (q0 q1 q2 q3 : EuclideanSpace ℝ (Fin 2)) (X Y : ℝ) (hX : 0 < X) (hXY : X < Y)
    (h01 : dist q0 q1 ^ 2 = X ∨ dist q0 q1 ^ 2 = Y) (h02 : dist q0 q2 ^ 2 = X ∨ dist q0 q2 ^ 2 = Y) (h03 : dist q0 q3 ^ 2 = X ∨ dist q0 q3 ^ 2 = Y) (h12 : dist q1 q2 ^ 2 = X ∨ dist q1 q2 ^ 2 = Y) (h13 : dist q1 q3 ^ 2 = X ∨ dist q1 q3 ^ 2 = Y) (h23 : dist q2 q3 ^ 2 = X ∨ dist q2 q3 ^ 2 = Y) :
    (∃ p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2), (∀ x, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) ∧
      (∀ x, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 → x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) ∧
      (Y = 2*X) ∧ dist p0 p1 ^ 2 = X ∧ dist p0 p2 ^ 2 = Y ∧ dist p0 p3 ^ 2 = X ∧ dist p1 p2 ^ 2 = X ∧ dist p1 p3 ^ 2 = Y ∧ dist p2 p3 ^ 2 = X) ∨
    (∃ p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2), (∀ x, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) ∧
      (∀ x, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 → x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) ∧
      (Y^2 - 3*X*Y + X^2 = 0) ∧ dist p0 p1 ^ 2 = X ∧ dist p0 p2 ^ 2 = Y ∧ dist p0 p3 ^ 2 = Y ∧ dist p1 p2 ^ 2 = X ∧ dist p1 p3 ^ 2 = Y ∧ dist p2 p3 ^ 2 = X) ∨
    (∃ p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2), (∀ x, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) ∧
      (∀ x, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 → x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) ∧
      (Y^2 - 4*X*Y + X^2 = 0) ∧ dist p0 p1 ^ 2 = X ∧ dist p0 p2 ^ 2 = X ∧ dist p0 p3 ^ 2 = X ∧ dist p1 p2 ^ 2 = X ∧ dist p1 p3 ^ 2 = Y ∧ dist p2 p3 ^ 2 = Y) ∨
    (∃ p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2), (∀ x, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) ∧
      (∀ x, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 → x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) ∧
      (Y^2 - 4*X*Y + X^2 = 0) ∧ dist p0 p1 ^ 2 = X ∧ dist p0 p2 ^ 2 = X ∧ dist p0 p3 ^ 2 = Y ∧ dist p1 p2 ^ 2 = Y ∧ dist p1 p3 ^ 2 = Y ∧ dist p2 p3 ^ 2 = Y) ∨
    (∃ p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2), (∀ x, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) ∧
      (∀ x, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 → x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) ∧
      (Y = 3*X) ∧ dist p0 p1 ^ 2 = X ∧ dist p0 p2 ^ 2 = X ∧ dist p0 p3 ^ 2 = X ∧ dist p1 p2 ^ 2 = Y ∧ dist p1 p3 ^ 2 = Y ∧ dist p2 p3 ^ 2 = Y) ∨
    (∃ p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2), (∀ x, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) ∧
      (∀ x, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 → x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) ∧
      (Y = 3*X) ∧ dist p0 p1 ^ 2 = X ∧ dist p0 p2 ^ 2 = X ∧ dist p0 p3 ^ 2 = X ∧ dist p1 p2 ^ 2 = X ∧ dist p1 p3 ^ 2 = X ∧ dist p2 p3 ^ 2 = Y) := by
  rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;> rcases h03 with h03 | h03 <;> rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rcases h23 with h23 | h23
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (4) * (X) * (X) * (X) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (X) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨q0, q1, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h02, h03, h12, h13, h23⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (X) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨q0, q2, q1, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h02, h01, h03, (sd_comm _ _).trans h12, h23, h13⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q0, q1, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h02, h03, h12, h13, h23⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (X) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨q0, q3, q1, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h03, h01, h02, (sd_comm _ _).trans h13, (sd_comm _ _).trans h23, h12⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q0, q1, q3, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h03, h02, h13, h12, (sd_comm _ _).trans h23⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q0, q2, q3, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h02, h03, h01, h23, (sd_comm _ _).trans h12, (sd_comm _ _).trans h13⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (Y) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨q0, q1, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h02, h03, h12, h13, h23⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (X) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨q1, q2, q0, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h12, (sd_comm _ _).trans h01, h13, (sd_comm _ _).trans h02, h23, h03⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q1, q0, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h01, h12, h13, h02, h03, h23⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q2, q0, q1, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h02, (sd_comm _ _).trans h12, h23, h01, h03, h13⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + (-3)*Y) * (X) * (X) = 0 := by linear_combination e
    have k0 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_lt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (4) * (Y) * (Y) * (2*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (4:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 2*X := by linear_combination ((-1)) * hR0
    exact Or.inl (⟨q0, q1, q3, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h03, h02, h13, h12, (sd_comm _ _).trans h23⟩)
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q2, q0, q1, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h02, (sd_comm _ _).trans h12, h23, h01, h03, h13⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q1, q0, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h01, h12, h13, h02, h03, h23⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q0, q1, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h02, h03, h12, h13, h23⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (X) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨q1, q3, q0, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h13, (sd_comm _ _).trans h01, h12, (sd_comm _ _).trans h03, (sd_comm _ _).trans h23, h02⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q1, q0, q3, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h01, h13, h12, h03, h02, (sd_comm _ _).trans h23⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (4) * (Y) * (Y) * (2*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (4:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 2*X := by linear_combination ((-1)) * hR0
    exact Or.inl (⟨q0, q1, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h02, h03, h12, h13, h23⟩)
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q2, q1, q0, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h12, (sd_comm _ _).trans h02, h23, (sd_comm _ _).trans h01, h13, h03⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q3, q0, q1, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h03, (sd_comm _ _).trans h13, (sd_comm _ _).trans h23, h01, h02, h12⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + (-3)*Y) * (X) * (X) = 0 := by linear_combination e
    have k0 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_lt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q1, q0, q3, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h01, h13, h12, h03, h02, (sd_comm _ _).trans h23⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q0, q1, q3, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h03, h02, h13, h12, (sd_comm _ _).trans h23⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q1, q2, q3, q0, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h12, h13, (sd_comm _ _).trans h01, h23, (sd_comm _ _).trans h02, (sd_comm _ _).trans h03⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (Y) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨q1, q0, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h01, h12, h13, h02, h03, h23⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q0, q1, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h02, h03, h12, h13, h23⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q1, q0, q2, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h01, h12, h13, h02, h03, h23⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q0, q1, q3, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h01, h03, h02, h13, h12, (sd_comm _ _).trans h23⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q1, q0, q3, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h01, h13, h12, h03, h02, (sd_comm _ _).trans h23⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-4)) * (X + (-2)*Y) * (X) * (X) = 0 := by linear_combination e
    have k0 : X + (-2)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-4):ℝ) ≠ 0)) (ne_of_lt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X) * (X + (-3)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_lt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (X) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨q2, q3, q0, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h23, (sd_comm _ _).trans h02, (sd_comm _ _).trans h12, (sd_comm _ _).trans h03, (sd_comm _ _).trans h13, h01⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (4) * (Y) * (Y) * (2*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (4:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 2*X := by linear_combination ((-1)) * hR0
    exact Or.inl (⟨q0, q2, q1, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h02, h01, h03, (sd_comm _ _).trans h12, h23, h13⟩)
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q2, q0, q3, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h02, h23, (sd_comm _ _).trans h12, h03, h01, (sd_comm _ _).trans h13⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q1, q2, q0, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h12, (sd_comm _ _).trans h01, h13, (sd_comm _ _).trans h02, h23, h03⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q3, q0, q2, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h03, (sd_comm _ _).trans h23, (sd_comm _ _).trans h13, h02, h01, (sd_comm _ _).trans h12⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q1, q3, q0, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h13, (sd_comm _ _).trans h01, h12, (sd_comm _ _).trans h03, (sd_comm _ _).trans h23, h02⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + (-3)*Y) * (X) * (X) = 0 := by linear_combination e
    have k0 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_lt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q0, q2, q3, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h02, h03, h01, h23, (sd_comm _ _).trans h12, (sd_comm _ _).trans h13⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q2, q1, q3, q0, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h12, h23, (sd_comm _ _).trans h02, h13, (sd_comm _ _).trans h01, (sd_comm _ _).trans h03⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q0, q2, q1, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h02, h01, h03, (sd_comm _ _).trans h12, h23, h13⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (Y) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨q2, q0, q1, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h02, (sd_comm _ _).trans h12, h23, h01, h03, h13⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q2, q0, q1, q3, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h02, (sd_comm _ _).trans h12, h23, h01, h03, h13⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q0, q2, q3, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h02, h03, h01, h23, (sd_comm _ _).trans h12, (sd_comm _ _).trans h13⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-4)) * (X + (-2)*Y) * (X) * (X) = 0 := by linear_combination e
    have k0 : X + (-2)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-4):ℝ) ≠ 0)) (ne_of_lt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q2, q0, q3, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h02, h23, (sd_comm _ _).trans h12, h03, h01, (sd_comm _ _).trans h13⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X) * (X + (-3)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_lt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inl (⟨q3, q1, q2, q0, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h13, (sd_comm _ _).trans h23, (sd_comm _ _).trans h03, h12, (sd_comm _ _).trans h01, (sd_comm _ _).trans h02⟩)))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q0, q3, q1, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h03, h01, h02, (sd_comm _ _).trans h13, (sd_comm _ _).trans h23, h12⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + Y) * (X^2 + (-3)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < X + Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 3*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inl (⟨q0, q3, q2, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h03, h02, h01, (sd_comm _ _).trans h23, (sd_comm _ _).trans h13, (sd_comm _ _).trans h12⟩))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-4)) * (X + (-2)*Y) * (X) * (X) = 0 := by linear_combination e
    have k0 : X + (-2)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-4):ℝ) ≠ 0)) (ne_of_lt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (2) * (Y) * (Y) * (3*X + (-1)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1))
    have hR : Y = 3*X := by linear_combination ((-1)) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨q3, q0, q1, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h03, (sd_comm _ _).trans h13, (sd_comm _ _).trans h23, h01, h02, h12⟩)))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q3, q0, q1, q2, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h03, (sd_comm _ _).trans h13, (sd_comm _ _).trans h23, h01, h02, h12⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q3, q0, q2, q1, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h03, (sd_comm _ _).trans h23, (sd_comm _ _).trans h13, h02, h01, (sd_comm _ _).trans h12⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X) * (X + (-3)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_lt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (X + (-3)*Y) * (X) * (X) = 0 := by linear_combination e
    have k0 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_lt k0)) (ne_of_gt k1)) (ne_of_gt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q1, q2, q3, q0, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, h12, h13, (sd_comm _ _).trans h01, h23, (sd_comm _ _).trans h02, (sd_comm _ _).trans h03⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q2, q1, q3, q0, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h12, h23, (sd_comm _ _).trans h02, h13, (sd_comm _ _).trans h01, (sd_comm _ _).trans h03⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X) * (X + (-3)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_lt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X^2 + (-4)*X*Y + Y^2) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY)]
    have hR0 := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0))
    have hR : Y^2 - 4*X*Y + X^2 = 0 := by linear_combination (1) * hR0
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨q3, q1, q2, q0, by rintro x (rfl | rfl | rfl | rfl) <;> simp, by rintro x (rfl | rfl | rfl | rfl) <;> simp, hR, (sd_comm _ _).trans h13, (sd_comm _ _).trans h23, (sd_comm _ _).trans h03, h12, (sd_comm _ _).trans h01, (sd_comm _ _).trans h02⟩))))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X) * (X + (-3)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_lt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : ((-2)) * (Y) * (X) * (X + (-3)*Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < X := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : X + (-3)*Y < 0 := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-2):ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_lt k2))
  ·
    have e := cm_of h01 h02 h03 h12 h13 h23
    have hF : (4) * (Y) * (Y) * (Y) = 0 := by linear_combination e
    have k0 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k1 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    have k2 : 0 < Y := by nlinarith [mul_pos hX hX, mul_pos hX (sub_pos.2 hXY), mul_pos (sub_pos.2 hXY) (sub_pos.2 hXY)]
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4:ℝ) ≠ 0)) (ne_of_gt k0)) (ne_of_gt k1)) (ne_of_gt k2))

/-- Moving the four points to their relabelled names keeps the seven-point list. -/
lemma relabel {α : Type*} {x q0 q1 q2 q3 p0 p1 p2 p3 r1 r2 r3 : α}
    (hp : x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3)
    (h : x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 ∨ x = r1 ∨ x = r2 ∨ x = r3) :
    x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3 := by
  have k : (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) →
      x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3 := by
    rintro (k | k | k | k)
    exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inr (Or.inr (Or.inl k)))]
  rcases h with h | h | h | h | h
  · exact k (hp (Or.inl h))
  · exact k (hp (Or.inr (Or.inl h)))
  · exact k (hp (Or.inr (Or.inr (Or.inl h))))
  · exact k (hp (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

set_option maxHeartbeats 0 in
theorem finish (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (q0 q1 q2 q3 r1 r2 r3 : EuclideanSpace ℝ (Fin 2))
    (hQQ : ∀ x y, (x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) → (y = q0 ∨ y = q1 ∨ y = q2 ∨ y = q3) → x ≠ y →
      dist x y ^ 2 = a^2 ∨ dist x y ^ 2 = b^2)
    (hQR : ∀ x, (x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
      dist x y = a ∨ dist x y = b ∨ dist x y = c)
    (t12 : dist r1 r2 = a ∨ dist r1 r2 = b ∨ dist r1 r2 = c) (t13 : dist r1 r3 = a ∨ dist r1 r3 = b ∨ dist r1 r3 = c)
    (t23 : dist r2 r3 = a ∨ dist r2 r3 = b ∨ dist r2 r3 = c)
    (n01 : q0 ≠ q1) (n02 : q0 ≠ q2) (n03 : q0 ≠ q3) (n12 : q1 ≠ q2) (n13 : q1 ≠ q3) (n23 : q2 ≠ q3)
    (hA : ∀ x ∈ A, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 ∨ x = r1 ∨ x = r2 ∨ x = r3)
    (hcnt : 8 ≤ pairMultiplicity A b) : False := by
  have hX : 0 < a^2 := pow_pos ha 2
  have hXY : a^2 < b^2 := by nlinarith [mul_pos (sub_pos.2 hab) (add_pos ha (ha.trans hab))]
  have q01 := hQQ q0 q1 (by simp) (by simp) n01
  have q02 := hQQ q0 q2 (by simp) (by simp) n02
  have q03 := hQQ q0 q3 (by simp) (by simp) n03
  have q12 := hQQ q1 q2 (by simp) (by simp) n12
  have q13 := hQQ q1 q3 (by simp) (by simp) n13
  have q23 := hQQ q2 q3 (by simp) (by simp) n23
  rcases shapes q0 q1 q2 q3 (a^2) (b^2) hX hXY q01 q02 q03 q12 q13 q23 with
    ⟨p0, p1, p2, p3, hp, hq, hR, e01, e02, e03, e12, e13, e23⟩ | ⟨p0, p1, p2, p3, hp, hq, hR, e01, e02, e03, e12, e13, e23⟩ | ⟨p0, p1, p2, p3, hp, hq, hR, e01, e02, e03, e12, e13, e23⟩ | ⟨p0, p1, p2, p3, hp, hq, hR, e01, e02, e03, e12, e13, e23⟩ | ⟨p0, p1, p2, p3, hp, hq, hR, e01, e02, e03, e12, e13, e23⟩ | ⟨p0, p1, p2, p3, hp, hq, hR, e01, e02, e03, e12, e13, e23⟩
  all_goals
    have hA' : ∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3 :=
      fun x hx => relabel (hp x) (hA x hx)
    have g : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        dist x y = a ∨ dist x y = b ∨ dist x y = c := fun x hx y hy => hQR x (hq x hx) y hy
  · exact h1.1 A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR (dsq (h := e01) (by linarith)) (dsq (h := e02) (by linarith)) (dsq (h := e03) (by linarith)) (dsq (h := e12) (by linarith)) (dsq (h := e13) (by linarith)) (dsq (h := e23) (by linarith)) g t12 t13 t23 hA' hcnt
  · exact h1.2 A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR (dsq (h := e01) (by linarith)) (dsq (h := e02) (by linarith)) (dsq (h := e03) (by linarith)) (dsq (h := e12) (by linarith)) (dsq (h := e13) (by linarith)) (dsq (h := e23) (by linarith)) g t12 t13 t23 hA' hcnt
  · exact h2.1 A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR (dsq (h := e01) (by linarith)) (dsq (h := e02) (by linarith)) (dsq (h := e03) (by linarith)) (dsq (h := e12) (by linarith)) (dsq (h := e13) (by linarith)) (dsq (h := e23) (by linarith)) g t12 t13 t23 hA' hcnt
  · exact h2.2 A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR (dsq (h := e01) (by linarith)) (dsq (h := e02) (by linarith)) (dsq (h := e03) (by linarith)) (dsq (h := e12) (by linarith)) (dsq (h := e13) (by linarith)) (dsq (h := e23) (by linarith)) g t12 t13 t23 hA' hcnt
  · exact h3 A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR (dsq (h := e01) (by linarith)) (dsq (h := e02) (by linarith)) (dsq (h := e03) (by linarith)) (dsq (h := e12) (by linarith)) (dsq (h := e13) (by linarith)) (dsq (h := e23) (by linarith)) g t12 t13 t23 hA' hcnt
  · exact h4 A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR (dsq (h := e01) (by linarith)) (dsq (h := e02) (by linarith)) (dsq (h := e03) (by linarith)) (dsq (h := e12) (by linarith)) (dsq (h := e13) (by linarith)) (dsq (h := e23) (by linarith)) g t12 t13 t23 hA' hcnt

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 A h7 hD3 c hc hmax hall Q hQA hQ4 hQc
  have hE2 : ((A.offDiag.image (fun p => dist p.1 p.2)).erase c).card = 2 := by
    rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨a0, b0, hab0, hDe⟩ := Finset.card_eq_two.mp hE2
  have hmemD : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
    fun x hx y hy hxy => Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  have hthree : ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d = c ∨ d = a0 ∨ d = b0 := by
    intro d hd
    by_cases h : d = c
    · exact Or.inl h
    · have hm : d ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c := Finset.mem_erase.mpr ⟨h, hd⟩
      rw [hDe] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Or.inr hm
  have ha0 : a0 ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c := by rw [hDe]; simp
  have hb0 : b0 ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c := by rw [hDe]; simp
  have hpos : ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), 0 < d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2
  have hlt : ∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c, 0 < d ∧ d < c := fun d hd =>
    ⟨hpos d (Finset.mem_of_mem_erase hd),
      lt_of_le_of_ne (hmax d (Finset.mem_of_mem_erase hd)) (Finset.ne_of_mem_erase hd)⟩
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have hQe : (Q.erase q0).card = 3 := by rw [Finset.card_erase_of_mem hq0]; omega
  obtain ⟨q1, q2, q3, n12, n13, n23, hQ3⟩ := Finset.card_eq_three.mp hQe
  have m1 : q1 ∈ Q.erase q0 := by rw [hQ3]; simp
  have m2 : q2 ∈ Q.erase q0 := by rw [hQ3]; simp
  have m3 : q3 ∈ Q.erase q0 := by rw [hQ3]; simp
  have n01 : q0 ≠ q1 := fun h => (Finset.mem_erase.mp m1).1 h.symm
  have n02 : q0 ≠ q2 := fun h => (Finset.mem_erase.mp m2).1 h.symm
  have n03 : q0 ≠ q3 := fun h => (Finset.mem_erase.mp m3).1 h.symm
  have hR3 : (A \ Q).card = 3 := by rw [Finset.card_sdiff_of_subset hQA]; omega
  obtain ⟨r1, r2, r3, s12, s13, s23, hRe⟩ := Finset.card_eq_three.mp hR3
  have k1 : r1 ∈ A \ Q := by rw [hRe]; simp
  have k2 : r2 ∈ A \ Q := by rw [hRe]; simp
  have k3 : r3 ∈ A \ Q := by rw [hRe]; simp
  have hQl : ∀ x, x ∈ Q ↔ (x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3) := by
    intro x
    constructor
    · intro hx
      by_cases h : x = q0
      · exact Or.inl h
      · have hm : x ∈ Q.erase q0 := Finset.mem_erase.mpr ⟨h, hx⟩
        rw [hQ3] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact Or.inr hm
    · rintro (rfl | rfl | rfl | rfl)
      exacts [hq0, (Finset.mem_erase.mp m1).2, (Finset.mem_erase.mp m2).2, (Finset.mem_erase.mp m3).2]
  have hRl : ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) → y ∈ A ∧ y ∉ Q := by
    rintro y (rfl | rfl | rfl)
    exacts [Finset.mem_sdiff.mp k1, Finset.mem_sdiff.mp k2, Finset.mem_sdiff.mp k3]
  have hA : ∀ x ∈ A, x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 ∨ x = r1 ∨ x = r2 ∨ x = r3 := by
    intro x hx
    by_cases h : x ∈ Q
    · rcases (hQl x).mp h with k | k | k | k
      exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inr (Or.inr (Or.inl k)))]
    · have hm : x ∈ A \ Q := Finset.mem_sdiff.mpr ⟨hx, h⟩
      rw [hRe] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
  have hd3 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = a0 ∨ dist x y = b0 ∨ dist x y = c := by
    intro x hx y hy hxy
    rcases hthree _ (hmemD x hx y hy hxy) with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have main : ∀ a b : ℝ, 0 < a → a < b → b < c → (∀ d, d = a0 ∨ d = b0 → d = a ∨ d = b) →
      8 ≤ pairMultiplicity A b → False := by
    intro a b ha hab hbc hsw hcnt
    have hd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = a ∨ dist x y = b ∨ dist x y = c := by
      intro x hx y hy hxy
      rcases hd3 x hx y hy hxy with h | h | h
      · rcases hsw _ (Or.inl h) with k | k
        exacts [Or.inl k, Or.inr (Or.inl k)]
      · rcases hsw _ (Or.inr h) with k | k
        exacts [Or.inl k, Or.inr (Or.inl k)]
      · exact Or.inr (Or.inr h)
    have hRR : ∀ x y, (x = r1 ∨ x = r2 ∨ x = r3) → (y = r1 ∨ y = r2 ∨ y = r3) → x ≠ y →
        dist x y = a ∨ dist x y = b ∨ dist x y = c :=
      fun x y hx hy hxy => hd x (hRl x hx).1 y (hRl y hy).1 hxy
    refine finish h1 h2 h3 h4 A a b c ha hab hbc q0 q1 q2 q3 r1 r2 r3 ?_ ?_
      (hRR r1 r2 (by simp) (by simp) s12) (hRR r1 r3 (by simp) (by simp) s13)
      (hRR r2 r3 (by simp) (by simp) s23) n01 n02 n03 n12 n13 n23 hA hcnt
    · intro x y hx hy hxy
      have hxQ := (hQl x).mpr hx
      have hyQ := (hQl y).mpr hy
      rcases hd x (hQA hxQ) y (hQA hyQ) hxy with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
      · exact absurd h (hQc x hxQ y hyQ)
    · intro x hx y hy
      have hxQ := (hQl x).mpr hx
      obtain ⟨hyA, hyQ⟩ := hRl y hy
      have hxy : x ≠ y := fun e => hyQ (e ▸ hxQ)
      exact hd x (hQA hxQ) y hyA hxy
  rcases lt_or_gt_of_ne hab0 with h | h
  · exact main a0 b0 (hlt a0 ha0).1 h (hlt b0 hb0).2 (fun d hd => hd)
      (hall b0 (Finset.mem_of_mem_erase hb0) (Finset.ne_of_mem_erase hb0))
  · exact main b0 a0 (hlt b0 hb0).1 h (hlt a0 ha0).2 (fun d hd => hd.symm)
      (hall a0 (Finset.mem_of_mem_erase ha0) (Finset.ne_of_mem_erase ha0))

end OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1
