import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1
-- Credit: @MisterElmo
-- `dist_sq_eq` is copied from proofs/erdos-132.R1.H1.R2.H1.lean (@yhay81).
--
-- Proof. Squared distances X = a², Y = b², Z = c² (0 < X < Y < Z). Four planar points have Cayley–Menger
-- determinant 0 (`cm_zero`, one polynomial identity). For the shape, each further point has squared
-- distances to it in {X, Y, Z}: determinants of shape triples plus the point refute all but a few of
-- the 81 patterns (`single_*`); determinants of shape pairs plus two further points refute all but a
-- few pairs (`pair_*`); no three further points are pairwise consistent
-- (`shape_*`). Each refuted case is an exact `linear_combination` certificate (computed with sympy)
-- and sign facts.

open Finset
open scoped Classical

namespace Erdos132N7Ext

abbrev Pt := EuclideanSpace ℝ (Fin 2)

noncomputable def sd (p q : Pt) : ℝ := dist p q ^ 2

lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma sd_comm (p q : Pt) : sd p q = sd q p := by unfold sd; rw [dist_comm]

set_option maxHeartbeats 0 in
/-- Cayley–Menger: four points of the plane span no volume. -/
lemma cm_zero (p0 p1 p2 p3 : Pt) :
    let x01 := sd p0 p1; let x02 := sd p0 p2; let x03 := sd p0 p3
    let x12 := sd p1 p2; let x13 := sd p1 p3; let x23 := sd p2 p3
    (-2)*x01^2*x23 + (-2)*x01*x02*x12 + 2*x01*x02*x13 + 2*x01*x02*x23 + 2*x01*x03*x12 + (-2)*x01*x03*x13 + 2*x01*x03*x23 + 2*x01*x12*x23 + 2*x01*x13*x23 + (-2)*x01*x23^2 + (-2)*x02^2*x13 + 2*x02*x03*x12 + 2*x02*x03*x13 + (-2)*x02*x03*x23 + 2*x02*x12*x13 + (-2)*x02*x13^2 + 2*x02*x13*x23 + (-2)*x03^2*x12 + (-2)*x03*x12^2 + 2*x03*x12*x13 + 2*x03*x12*x23 + (-2)*x12*x13*x23 = 0 := by
  simp only [sd, dist_sq_eq]
  ring

lemma cm_of {p0 p1 p2 p3 : Pt} {x01 x02 x03 x12 x13 x23 : ℝ} (h01 : sd p0 p1 = x01)
    (h02 : sd p0 p2 = x02) (h03 : sd p0 p3 = x03) (h12 : sd p1 p2 = x12) (h13 : sd p1 p3 = x13)
    (h23 : sd p2 p3 = x23) : (-2)*x01^2*x23 + (-2)*x01*x02*x12 + 2*x01*x02*x13 + 2*x01*x02*x23 + 2*x01*x03*x12 + (-2)*x01*x03*x13 + 2*x01*x03*x23 + 2*x01*x12*x23 + 2*x01*x13*x23 + (-2)*x01*x23^2 + (-2)*x02^2*x13 + 2*x02*x03*x12 + 2*x02*x03*x13 + (-2)*x02*x03*x23 + 2*x02*x12*x13 + (-2)*x02*x13^2 + 2*x02*x13*x23 + (-2)*x03^2*x12 + (-2)*x03*x12^2 + 2*x03*x12*x13 + 2*x03*x12*x23 + (-2)*x12*x13*x23 = 0 := by
  subst h01 h02 h03 h12 h13 h23
  exact cm_zero p0 p1 p2 p3

lemma sd_of_dist {p q : Pt} {x : ℝ} (h : dist p q = x) : sd p q = x ^ 2 := by unfold sd; rw [h]

lemma dsq {p q : Pt} {x : ℝ} (hx : 0 ≤ x) (h : sd p q = x ^ 2) : dist p q = x := by
  have h0 := dist_nonneg (x := p) (y := q)
  unfold sd at h
  nlinarith [sq_nonneg (dist p q - x), sq_nonneg (dist p q + x)]

/-- Pairs at distance `b` among seven listed points, read off a table of distance labels. -/
lemma count7 (A : Finset Pt) (x0 x1 x2 x3 x4 x5 x6 : Pt)
    (hA : ∀ x ∈ A, x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4 ∨ x = x5 ∨ x = x6)
    (v : Fin 3 → ℝ) (hv : Function.Injective v) (T : Fin 7 → Fin 7 → Fin 3)
    (hT : ∀ i j : Fin 7, i ≠ j →
      dist (![x0, x1, x2, x3, x4, x5, x6] i) (![x0, x1, x2, x3, x4, x5, x6] j) = v (T i j)) (k : Fin 3) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = v k)).card ≤
      (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧ T ij.1 ij.2 = k)).card := by
  set f : Fin 7 → Pt := ![x0, x1, x2, x3, x4, x5, x6] with hf
  have hAf : ∀ x ∈ A, ∃ i, f i = x := by
    intro x hx
    rcases hA x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
  calc (A.offDiag.filter (fun p => dist p.1 p.2 = v k)).card
      ≤ ((univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧ T ij.1 ij.2 = k)).image
          (fun ij => (f ij.1, f ij.2))).card := by
        apply Finset.card_le_card
        rintro ⟨x, y⟩ hxy
        rw [Finset.mem_filter, Finset.mem_offDiag] at hxy
        obtain ⟨⟨hx, hy, hne⟩, hd⟩ := hxy
        obtain ⟨i, rfl⟩ := hAf x hx
        obtain ⟨j, rfl⟩ := hAf y hy
        have hij : i ≠ j := fun h => hne (by rw [h])
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij,
          hv ((hT i j hij).symm.trans hd)⟩, rfl⟩
    _ ≤ _ := Finset.card_image_le

set_option maxHeartbeats 0 in
/-- One further point next to the kite. -/
lemma single_kite (p0 p1 p2 p3 r : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y^2 - 4*X*Y + X^2 = 0) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = X) (h03 : sd p0 p3 = X) (h12 : sd p1 p2 = X) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = Y)
    (h0 : sd p0 r = X ∨ sd p0 r = Y ∨ sd p0 r = Z) (h1 : sd p1 r = X ∨ sd p1 r = Y ∨ sd p1 r = Z) (h2 : sd p2 r = X ∨ sd p2 r = Y ∨ sd p2 r = Z) (h3 : sd p3 r = X ∨ sd p3 r = Y ∨ sd p3 r = Z) :
    (sd p0 r = Y ∧ sd p1 r = X ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = X ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = Y ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) := by
  have hlo : (93/25)*X < Y := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hXY).le, mul_pos hX hX]
  have sg0 : 0 < X := hX
  have sg1 : 0 < Z := by linarith
  have sg2 : 3*X + (-1)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg3 : X + (-1)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg4 : 2*X + (-1)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg5 : 0 < 4*X^2 + 2*X*Z + Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg6 : 0 < X^2 + (-4)*X*Z + Z^2 := by nlinarith [mul_pos (sub_pos.2 hYZ) (show (0:ℝ) < Z + Y - 4*X by linarith), hR]
  have sg7 : X^2 + (-3)*Z^2 < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg8 : 10*X^2 + X*Z + (-1)*Z^2 < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg9 : 0 < 8*X + Z := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg10 : 0 < 8*X^2 + (-49)*X*Z + 21*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg11 : 0 < 4*X^2 + (-15)*X*Z + 5*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg12 : 0 < 14*X^2 + (-47)*X*Z + 23*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg13 : 0 < 8*X^2 + (-9)*X*Z + 3*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg14 : 0 < 6*X^2 + (-5)*X*Z + 5*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg15 : 0 < 8*X^2 + (-21)*X*Z + 7*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg16 : 0 < 4*X^2 + (-35)*X*Z + 15*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg17 : X + (-3)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg18 : 0 < X^2 + 5*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg19 : 11*X + (-5)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg20 : 2*X + (-3)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    have e0 := cm_of h01 h02 h0 h12 h1 h2
    have e1 := cm_of h01 h03 h0 h13 h1 h3
    have e2 := cm_of h02 h03 h0 h23 h2 h3
    have e3 := cm_of h12 h13 h1 h23 h2 h3
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((5/8)) * e0 + ((-3/8)) * e2 + ((-1/8)) * e3 + ((-1/4)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((-1/2)) * e1 + ((-1/4)) * e2 + ((1/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((3/8)) * e1 + ((-3/4)) * e2 + ((-1/8)) * e3 + ((3/4)*X + (-1/4)*Y + (-3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-3/4)) * e2 + ((-3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((5/8)) * e0 + ((-3/8)) * e1 + ((-1/8)) * e3 + ((-1/4)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((-1/4)) * e1 + ((-1/2)) * e2 + ((1/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-3/4)) * e1 + ((3/8)) * e2 + ((-1/8)) * e3 + ((3/4)*X + (-1/4)*Y + (-3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((2/3)*X) * e0 + ((-7/12)*X + (1/6)*Y) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((11/4)) * e1 + ((3/4)) * e3 + ((11/2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e1 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X + (-1)*Z) * (4*X^2 + 2*X*Z + Z^2) = 0 := by
      linear_combination ((-7/4)*X + (-2)*Y + (-1/2)*Z) * e0 + ((-13/4)*X + (1/2)*Y + (3/2)*Z) * e1 + ((9/2)*X + (-3/4)*Y) * e3 + ((-3/2)*Y^2 + 3*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg4)) (ne_of_gt sg5))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e2 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e1 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-3/4)) * e1 + ((-3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X + (-1)*Z) * (4*X^2 + 2*X*Z + Z^2) = 0 := by
      linear_combination ((-7/4)*X + (-2)*Y + (-1/2)*Z) * e0 + ((-13/4)*X + (1/2)*Y + (3/2)*Z) * e2 + ((9/2)*X + (-3/4)*Y) * e3 + ((-3/2)*Y^2 + 3*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg4)) (ne_of_gt sg5))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e1 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e2 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X^2 + (-3)*Z^2) = 0 := by
      linear_combination ((1/2)) * e0 + ((-2)) * e1 + ((-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((7/10)) * e0 + ((-1/20)) * e1 + ((-1/2)) * e3 + ((-1/5)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (10*X^2 + X*Z + (-1)*Z^2) = 0 := by
      linear_combination ((-7)) * e0 + ((1/2)) * e1 + ((-1)) * e3 + ((-11)*X + 2*Y + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((5/12)) * e1 + ((-7/6)) * e2 + ((-2/3)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((13/12)*X + (3/4)*Y) * e0 + ((-19/12)*X + (5/12)*Y) * e1 + ((-5/12)*Y) * e2
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination ((115/12)*X + (29/6)*Y + (-203/8)*Z) * e0 + ((-307/12)*X + (89/24)*Y + (101/24)*Z) * e1 + ((715/24)*X + (-1)*Y + (-113/24)*Z) * e2 + ((77/6)*Y^2 + (-101/12)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg9))
    exact Or.inl (⟨h0, h1, h2, h3, hrel⟩)
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-49)*X*Z + 21*Z^2) = 0 := by
      linear_combination ((-14)) * e0 + ((-5/2)) * e1 + ((7/2)) * e2 + ((-13)*X + 4*Y + (-7)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-15)*X*Z + 5*Z^2) = 0 := by
      linear_combination ((-15/4)) * e0 + ((-1/2)) * e1 + ((5/4)) * e2 + ((-9/2)*X + (3/2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg11))
  ·
    exfalso
    have hF : (1) * (X) * (14*X^2 + (-47)*X*Z + 23*Z^2) = 0 := by
      linear_combination ((-7)) * e0 + ((-9/2)) * e1 + (5) * e2 + ((-5)) * e3 + ((-9)*X + 2*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg12))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((-7/6)) * e1 + ((5/12)) * e2 + ((-2/3)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((13/12)*X + (3/4)*Y) * e0 + ((-5/12)*Y) * e1 + ((-19/12)*X + (5/12)*Y) * e2
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination ((115/12)*X + (29/6)*Y + (-203/8)*Z) * e0 + ((715/24)*X + (-1)*Y + (-113/24)*Z) * e1 + ((-307/12)*X + (89/24)*Y + (101/24)*Z) * e2 + ((77/6)*Y^2 + (-101/12)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg9))
    exact Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + ((-3/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-11/4)) * e0 + ((3/4)) * e3 + ((-9/2)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-9)*X*Z + 3*Z^2) = 0 := by
      linear_combination ((-16)) * e0 + ((-6)) * e1 + ((9/2)) * e3 + ((-24)*X + (-12)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg13))
  ·
    exfalso
    have hF : (1) * (X) * (6*X^2 + (-5)*X*Z + 5*Z^2) = 0 := by
      linear_combination ((-5)) * e0 + ((-7)) * e1 + ((5/2)) * e2 + ((-13)*X + (-4)*Y + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg14))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination ((-16)*X + (-453/4)*Y + 14*Z) * e0 + (24*X + (-16)*Y + 69*Z) * e1 + ((229/4)*X + (-45/4)*Y + (-29/2)*Z) * e2 + ((109/4)*Y) * e3 + ((109/2)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg9))
    exact Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-21)*X*Z + 7*Z^2) = 0 := by
      linear_combination ((-8)) * e0 + ((9/2)) * e1 + ((-5/2)) * e2 + ((5/2)) * e3 + ((-8)*X + 4*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg15))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-49)*X*Z + 21*Z^2) = 0 := by
      linear_combination ((-14)) * e0 + ((7/2)) * e1 + ((-5/2)) * e2 + ((-13)*X + 4*Y + (-7)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-15)*X*Z + 5*Z^2) = 0 := by
      linear_combination ((-15/4)) * e0 + ((5/4)) * e1 + ((-1/2)) * e2 + ((-9/2)*X + (3/2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg11))
  ·
    exfalso
    have hF : (1) * (X) * (14*X^2 + (-47)*X*Z + 23*Z^2) = 0 := by
      linear_combination ((-7)) * e0 + (5) * e1 + ((-9/2)) * e2 + ((-5)) * e3 + ((-9)*X + 2*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg12))
  ·
    exfalso
    have hF : (1) * (X) * (6*X^2 + (-5)*X*Z + 5*Z^2) = 0 := by
      linear_combination ((-5)) * e0 + ((5/2)) * e1 + ((-7)) * e2 + ((-13)*X + (-4)*Y + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg14))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination ((-16)*X + (-453/4)*Y + 14*Z) * e0 + ((229/4)*X + (-45/4)*Y + (-29/2)*Z) * e1 + (24*X + (-16)*Y + 69*Z) * e2 + ((109/4)*Y) * e3 + ((109/2)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg9))
    exact Or.inr (Or.inr (Or.inr (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-21)*X*Z + 7*Z^2) = 0 := by
      linear_combination ((-8)) * e0 + ((-5/2)) * e1 + ((9/2)) * e2 + ((5/2)) * e3 + ((-8)*X + 4*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg15))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/4)*X + (-7/4)*Y + (1/2)*Z) * e0 + ((1/12)*X + (1/6)*Y + (-5/12)*Z) * e1 + ((-5/12)*X + (3/4)*Y + (-1/12)*Z) * e3 + ((-5/6)*X*Z + (2/3)*Y^2 + (-2)*Y*Z + (5/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) * (X) = 0 := by
      linear_combination ((-71/2)*Y + (71/4)*Z) * e0 + ((41/2)*X + (15/2)*Y + (-13)*Z) * e1 + (15*X + (11/2)*Y + (-19/4)*Z) * e3 + ((73/2)*X*Z + 15*Y^2 + (-26)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-105/2)*Y + (-1/2)*Z) * e0 + ((95/2)*X + (-39/4)*Y) * e1 + ((211/4)*X + 11*Y + (-43/4)*Z) * e3 + ((-10)*X*Y + (209/2)*X*Z + (-39)*Y^2 + 39*Y*Z + (-39/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-35)*X*Z + 15*Z^2) = 0 := by
      linear_combination ((-15/2)) * e0 + ((-5/2)) * e1 + ((5/2)) * e2 + (2) * e3 + ((-2)*X + 4*Y + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg16))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-3)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + ((-1/2)) * e1 + ((1/2)) * e2 + ((-1/2)) * e3 + ((-2)*X + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg17)) (ne_of_lt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + 5*Z^2) = 0 := by
      linear_combination ((23/4)) * e0 + ((-2)) * e1 + ((-11/2)) * e2 + ((-3/4)) * e3 + ((17/2)*X + (-3/2)*Y + (-15)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg18))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-35)*X*Z + 15*Z^2) = 0 := by
      linear_combination ((-15/2)) * e0 + ((5/2)) * e1 + ((-5/2)) * e2 + (2) * e3 + ((-2)*X + 4*Y + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg16))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-3)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + ((1/2)) * e1 + ((-1/2)) * e2 + ((-1/2)) * e3 + ((-2)*X + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg17)) (ne_of_lt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + 5*Z^2) = 0 := by
      linear_combination ((23/4)) * e0 + ((-11/2)) * e1 + ((-2)) * e2 + ((-3/4)) * e3 + ((17/2)*X + (-3/2)*Y + (-15)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg18))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/2)*X + Y + (-1/2)*Z) * e0 + (2*X + (-1)*Y) * e1 + ((-1/3)*X + (1/6)*Y + (-1/4)*Z) * e3 + ((-1/3)*X^2 + X*Z + (-2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-33/4)*Y + (-1/2)*Z) * e0 + ((21/4)*X + (1/2)*Y) * e1 + ((17/2)*X + (-5/2)*Y + (11/4)*Z) * e3 + (11*X*Y + (-1)*X*Z + Y^2 + (-1)*Y*Z + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1)) * e1 + (X + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-3)*Z) * (11*X + (-5)*Z) = 0 := by
      linear_combination ((-5)) * e0 + ((-3/2)) * e1 + ((-5/2)) * e2 + ((3/2)) * e3 + ((-1)*X + 3*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg17)) (ne_of_lt sg19))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (2*X + (-3)*Z) = 0 := by
      linear_combination ((3/4)) * e0 + ((-1/4)) * e1 + ((-9/4)) * e2 + ((1/4)) * e3 + ((3/2)*X + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg20))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1)) * e1 + ((-1/2)) * e2 + (X + (-3)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-3)*Z) * (11*X + (-5)*Z) = 0 := by
      linear_combination ((-5)) * e0 + ((-5/2)) * e1 + ((-3/2)) * e2 + ((3/2)) * e3 + ((-1)*X + 3*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg17)) (ne_of_lt sg19))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (2*X + (-3)*Z) = 0 := by
      linear_combination ((3/4)) * e0 + ((-9/4)) * e1 + ((-1/4)) * e2 + ((1/4)) * e3 + ((3/2)*X + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg20))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/2)) * e1 + ((-1)) * e2 + (X + (-3)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-3)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg17)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X + (-3)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg17)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X + (-3)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg17)) (ne_of_gt sg0)) (ne_of_gt sg0))

set_option maxHeartbeats 0 in
/-- Two further points next to the kite. -/
lemma pair_kite (p0 p1 p2 p3 r s : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y^2 - 4*X*Y + X^2 = 0) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = X) (h03 : sd p0 p3 = X) (h12 : sd p1 p2 = X) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = Y)
    (hr : (sd p0 r = Y ∧ sd p1 r = X ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = X ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = Y ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0))
    (hs : (sd p0 s = Y ∧ sd p1 s = X ∧ sd p2 s = Y ∧ sd p3 s = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 s = Y ∧ sd p1 s = Y ∧ sd p2 s = X ∧ sd p3 s = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 s = Y ∧ sd p1 s = Y ∧ sd p2 s = Z ∧ sd p3 s = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 s = Y ∧ sd p1 s = Z ∧ sd p2 s = Y ∧ sd p3 s = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0))
    (hrs : sd r s = X ∨ sd r s = Y ∨ sd r s = Z) :
    (sd p0 r = Y ∧ sd p1 r = X ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ sd p0 s = Y ∧ sd p1 s = Y ∧ sd p2 s = X ∧ sd p3 s = Z ∧ sd r s = Z) ∨ (sd p0 r = Y ∧ sd p1 r = X ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ sd p0 s = Y ∧ sd p1 s = Y ∧ sd p2 s = Z ∧ sd p3 s = Y ∧ sd r s = Y) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = X ∧ sd p3 r = Z ∧ sd p0 s = Y ∧ sd p1 s = X ∧ sd p2 s = Y ∧ sd p3 s = Z ∧ sd r s = Z) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = X ∧ sd p3 r = Z ∧ sd p0 s = Y ∧ sd p1 s = Z ∧ sd p2 s = Y ∧ sd p3 s = Y ∧ sd r s = Y) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ sd p0 s = Y ∧ sd p1 s = X ∧ sd p2 s = Y ∧ sd p3 s = Z ∧ sd r s = Y) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = Y ∧ sd p3 r = Y ∧ sd p0 s = Y ∧ sd p1 s = Y ∧ sd p2 s = X ∧ sd p3 s = Z ∧ sd r s = Y) := by
  have hlo : (93/25)*X < Y := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hXY).le, mul_pos hX hX]
  have sg0 : 0 < Z := by linarith
  have sg1 : 0 < X := hX
  rcases hr with ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ <;> rcases hs with ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ <;> rcases hrs with hx | hx | hx
  all_goals
    have e0 := cm_of h01 r0 s0 r1 s1 hx
    have e1 := cm_of h02 r0 s0 r2 s2 hx
    have e2 := cm_of h03 r0 s0 r3 s3 hx
    have e3 := cm_of h12 r1 s1 r2 s2 hx
    have e4 := cm_of h13 r1 s1 r3 s3 hx
    have e5 := cm_of h23 r2 s2 r3 s3 hx
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-1/16)) * e1 + ((-3/8)) * e2 + ((1/8)) * e4 + ((1/8)) * e5 + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((25/16)) * e0 + ((-1)) * e1 + ((11/16)) * e2 + ((-19/16)) * e4 + ((1/8)) * e5 + (Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-1/4)) * e1 + ((-1)) * e2 + ((1/2)) * e4 + ((1/2)) * e5 + ((-1/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-35/48)) * e0 + ((1/16)) * e2 + ((25/96)) * e3 + ((-1/8)) * e4 + ((-17/24)*X + (-5/12)*Y + (-1/4)*Z) * hR + ((-1/8)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((5/2)) * e2 + ((-1/3)) * e3 + ((-5/3)) * e4 + ((1/3)*X + (-10/3)*Z) * hR + ((5/3)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/7)) * e0 + ((-37/63)) * e1 + ((5/42)) * e3 + ((1/7)) * e4 + ((-1/126)) * e5 + ((-79/63)*X + (3/7)*Y + (115/63)*Z) * hR + ((-53/63)*Y + (-2/63)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-2)) * e0 + ((-9/10)) * e1 + ((17/20)) * e3 + ((1/2)) * e4 + ((1/4)) * e5 + ((-9/10)*Y + (-14/5)*Z) * hR + ((-1/10)*Y + (1/2)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/21)) * e0 + ((-11/42)) * e1 + ((-1/42)) * e2 + ((-5/21)) * e5 + ((-26/21)*X + (-11/21)*Y + (22/21)*Z) * hR + ((-13/21)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((7/5)) * e0 + ((-6/5)) * e1 + ((-16/5)) * e2 + ((3/2)) * e5 + ((-18/5)*Y + Z) * hR + ((-3/5)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/2)) * e0 + ((-1/6)) * e1 + ((-1/3)) * e2 + ((-1/6)) * e4 + ((1/3)) * e5 + ((4/3)*Z) * hR + ((2/3)*Y + (-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-35/48)) * e0 + ((1/16)) * e2 + ((25/96)) * e3 + ((-1/8)) * e4 + ((-17/24)*X + (-5/12)*Y + (-1/4)*Z) * hR + ((-1/8)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((5/2)) * e2 + ((-1/3)) * e3 + ((-5/3)) * e4 + ((1/3)*X + (-10/3)*Z) * hR + ((5/3)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/4)) * e1 + ((-3/8)) * e2 + ((1/8)) * e4 + ((1/8)) * e5 + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1)) * e0 + ((25/16)) * e1 + ((11/16)) * e2 + ((1/8)) * e4 + ((-19/16)) * e5 + (Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/4)) * e1 + ((-1)) * e2 + ((1/2)) * e4 + ((1/2)) * e5 + ((-1/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-11/42)) * e0 + ((-1/21)) * e1 + ((-1/42)) * e2 + ((-5/21)) * e4 + ((-26/21)*X + (-11/21)*Y + (22/21)*Z) * hR + ((-13/21)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-6/5)) * e0 + ((7/5)) * e1 + ((-16/5)) * e2 + ((3/2)) * e4 + ((-18/5)*Y + Z) * hR + ((-3/5)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/6)) * e0 + ((3/2)) * e1 + ((-1/3)) * e2 + ((1/3)) * e4 + ((-1/6)) * e5 + ((4/3)*Z) * hR + ((2/3)*Y + (-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-37/63)) * e0 + ((3/7)) * e1 + ((5/42)) * e3 + ((-1/126)) * e4 + ((1/7)) * e5 + ((-79/63)*X + (3/7)*Y + (115/63)*Z) * hR + ((-53/63)*Y + (-2/63)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/10)) * e0 + ((-2)) * e1 + ((17/20)) * e3 + ((1/4)) * e4 + ((1/2)) * e5 + ((-9/10)*Y + (-14/5)*Z) * hR + ((-1/10)*Y + (1/2)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/7)) * e0 + ((-37/63)) * e1 + ((5/42)) * e3 + ((1/7)) * e4 + ((-1/126)) * e5 + ((-79/63)*X + (3/7)*Y + (115/63)*Z) * hR + ((-53/63)*Y + (-2/63)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-2)) * e0 + ((-9/10)) * e1 + ((17/20)) * e3 + ((1/2)) * e4 + ((1/4)) * e5 + ((-9/10)*Y + (-14/5)*Z) * hR + ((-1/10)*Y + (1/2)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-11/42)) * e0 + ((-1/21)) * e1 + ((-1/42)) * e2 + ((-5/21)) * e4 + ((-26/21)*X + (-11/21)*Y + (22/21)*Z) * hR + ((-13/21)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-6/5)) * e0 + ((7/5)) * e1 + ((-16/5)) * e2 + ((3/2)) * e4 + ((-18/5)*Y + Z) * hR + ((-3/5)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/6)) * e0 + ((3/2)) * e1 + ((-1/3)) * e2 + ((1/3)) * e4 + ((-1/6)) * e5 + ((4/3)*Z) * hR + ((2/3)*Y + (-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-13/80)) * e0 + ((-1/4)) * e1 + ((1/40)) * e4 + ((1/8)) * e5 + ((-13/20)*X) * hR + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/2)) * e0 + ((-1/2)) * e1 + ((25/16)) * e4 + ((1/8)) * e5 + ((-7)*Y + Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1)) * e0 + ((1/19)) * e1 + ((13/38)) * e4 + ((3/38)) * e5 + ((-37/19)*Z) * hR + ((5/19)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-23/174)) * e0 + ((-11/58)) * e2 + ((-1/174)) * e3 + ((10/87)) * e4 + ((-2/3)*X + (-5/87)*Y + (8/87)*Z) * hR + ((-14/87)*X + (-1/87)*Y + (-2/87)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-550/59)) * e0 + ((-222/59)) * e2 + ((7/59)) * e3 + ((191/118)) * e4 + ((-840/59)*X + (-1086/59)*Y + (1627/59)*Z) * hR + ((210/59)*X + (-951/59)*Y + (28/59)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-626/933)) * e0 + ((-395/622)) * e2 + ((110/933)) * e3 + ((122/311)) * e4 + ((-180/311)*X + (-80/933)*Y + (-1084/933)*Z) * hR + ((45/311)*X + (-520/933)*Y + (220/933)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/21)) * e0 + ((-11/42)) * e1 + ((-1/42)) * e2 + ((-5/21)) * e5 + ((-26/21)*X + (-11/21)*Y + (22/21)*Z) * hR + ((-13/21)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((7/5)) * e0 + ((-6/5)) * e1 + ((-16/5)) * e2 + ((3/2)) * e5 + ((-18/5)*Y + Z) * hR + ((-3/5)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/2)) * e0 + ((-1/6)) * e1 + ((-1/3)) * e2 + ((-1/6)) * e4 + ((1/3)) * e5 + ((4/3)*Z) * hR + ((2/3)*Y + (-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-37/63)) * e0 + ((3/7)) * e1 + ((5/42)) * e3 + ((-1/126)) * e4 + ((1/7)) * e5 + ((-79/63)*X + (3/7)*Y + (115/63)*Z) * hR + ((-53/63)*Y + (-2/63)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/10)) * e0 + ((-2)) * e1 + ((17/20)) * e3 + ((1/4)) * e4 + ((1/2)) * e5 + ((-9/10)*Y + (-14/5)*Z) * hR + ((-1/10)*Y + (1/2)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-23/174)) * e0 + ((-11/58)) * e2 + ((-1/174)) * e3 + ((10/87)) * e4 + ((-2/3)*X + (-5/87)*Y + (8/87)*Z) * hR + ((-14/87)*X + (-1/87)*Y + (-2/87)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-550/59)) * e0 + ((-222/59)) * e2 + ((7/59)) * e3 + ((191/118)) * e4 + ((-840/59)*X + (-1086/59)*Y + (1627/59)*Z) * hR + ((210/59)*X + (-951/59)*Y + (28/59)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-626/933)) * e0 + ((-395/622)) * e2 + ((110/933)) * e3 + ((122/311)) * e4 + ((-180/311)*X + (-80/933)*Y + (-1084/933)*Z) * hR + ((45/311)*X + (-520/933)*Y + (220/933)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((-13/80)) * e1 + ((1/8)) * e4 + ((1/40)) * e5 + ((-13/20)*X) * hR + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-9/2)) * e1 + ((1/8)) * e4 + ((25/16)) * e5 + ((-7)*Y + Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/19)) * e0 + ((-1)) * e1 + ((3/38)) * e4 + ((13/38)) * e5 + ((-37/19)*Z) * hR + ((5/19)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))

set_option maxHeartbeats 0 in
theorem shape_kite (A : Finset Pt) (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (p0 p1 p2 p3 r1 r2 r3 : Pt) (hR : (b^2)^2 - 4*(a^2)*(b^2) + (a^2)^2 = 0)
    (h01 : sd p0 p1 = (a^2)) (h02 : sd p0 p2 = (a^2)) (h03 : sd p0 p3 = (a^2)) (h12 : sd p1 p2 = (a^2)) (h13 : sd p1 p3 = (b^2)) (h23 : sd p2 p3 = (b^2))
    (g10 : sd p0 r1 = a^2 ∨ sd p0 r1 = b^2 ∨ sd p0 r1 = c^2) (g11 : sd p1 r1 = a^2 ∨ sd p1 r1 = b^2 ∨ sd p1 r1 = c^2) (g12 : sd p2 r1 = a^2 ∨ sd p2 r1 = b^2 ∨ sd p2 r1 = c^2) (g13 : sd p3 r1 = a^2 ∨ sd p3 r1 = b^2 ∨ sd p3 r1 = c^2)
    (g20 : sd p0 r2 = a^2 ∨ sd p0 r2 = b^2 ∨ sd p0 r2 = c^2) (g21 : sd p1 r2 = a^2 ∨ sd p1 r2 = b^2 ∨ sd p1 r2 = c^2) (g22 : sd p2 r2 = a^2 ∨ sd p2 r2 = b^2 ∨ sd p2 r2 = c^2) (g23 : sd p3 r2 = a^2 ∨ sd p3 r2 = b^2 ∨ sd p3 r2 = c^2)
    (g30 : sd p0 r3 = a^2 ∨ sd p0 r3 = b^2 ∨ sd p0 r3 = c^2) (g31 : sd p1 r3 = a^2 ∨ sd p1 r3 = b^2 ∨ sd p1 r3 = c^2) (g32 : sd p2 r3 = a^2 ∨ sd p2 r3 = b^2 ∨ sd p2 r3 = c^2) (g33 : sd p3 r3 = a^2 ∨ sd p3 r3 = b^2 ∨ sd p3 r3 = c^2)
    (t12 : sd r1 r2 = a^2 ∨ sd r1 r2 = b^2 ∨ sd r1 r2 = c^2) (t13 : sd r1 r3 = a^2 ∨ sd r1 r3 = b^2 ∨ sd r1 r3 = c^2) (t23 : sd r2 r3 = a^2 ∨ sd r2 r3 = b^2 ∨ sd r2 r3 = c^2)
    (hA : ∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3)
    (hcnt : 8 ≤ OMA.S_erdos_132.pairMultiplicity A b) : False := by
  have hX : 0 < a^2 := pow_pos ha 2
  have hXY : a^2 < b^2 := by nlinarith [mul_pos (sub_pos.2 hab) (add_pos ha (ha.trans hab))]
  have hYZ : b^2 < c^2 := by nlinarith [mul_pos (sub_pos.2 hbc) (add_pos (ha.trans hab) (ha.trans (hab.trans hbc)))]
  have s1 := single_kite p0 p1 p2 p3 r1 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g10 g11 g12 g13
  have s2 := single_kite p0 p1 p2 p3 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g20 g21 g22 g23
  have s3 := single_kite p0 p1 p2 p3 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g30 g31 g32 g33
  have q12 := pair_kite p0 p1 p2 p3 r1 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s2 t12
  have q13 := pair_kite p0 p1 p2 p3 r1 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s3 t13
  have q23 := pair_kite p0 p1 p2 p3 r2 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s2 s3 t23
  have na := ha.le
  have nb := (ha.trans hab).le
  have nc := (ha.trans (hab.trans hbc)).le
  have hv : Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; linarith)
  rcases q12 with ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ <;> rcases q13 with ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ <;> (try (exfalso; linarith)) <;>
    rcases q23 with ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ <;> (try (exfalso; linarith))

set_option maxHeartbeats 0 in
/-- One further point next to the kite2. -/
lemma single_kite2 (p0 p1 p2 p3 r : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y^2 - 4*X*Y + X^2 = 0) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = X) (h03 : sd p0 p3 = Y) (h12 : sd p1 p2 = Y) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = Y)
    (h0 : sd p0 r = X ∨ sd p0 r = Y ∨ sd p0 r = Z) (h1 : sd p1 r = X ∨ sd p1 r = Y ∨ sd p1 r = Z) (h2 : sd p2 r = X ∨ sd p2 r = Y ∨ sd p2 r = Z) (h3 : sd p3 r = X ∨ sd p3 r = Y ∨ sd p3 r = Z) :
    (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = X ∧ sd p1 r = Y ∧ sd p2 r = X ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) := by
  have hlo : (93/25)*X < Y := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hXY).le, mul_pos hX hX]
  have sg0 : 0 < X := hX
  have sg1 : 0 < Z := by linarith
  have sg2 : 0 < 8*X + Z := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg3 : X + (-3)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg4 : 2*X + (-1)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg5 : 0 < 8*X^2 + (-33)*X*Z + 15*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg6 : 0 < X^2 + (-4)*X*Z + 2*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg7 : 7*X^2 + (-3)*Z^2 < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg8 : X + (-1)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg9 : 8*X^2 + 15*X*Z + (-5)*Z^2 < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg10 : 0 < X + Z := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg11 : 2*X + (-7)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg12 : 3*X + (-1)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg13 : 0 < 8*X^2 + (-3)*X*Z + Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg14 : 0 < 4*X^2 + (-11)*X*Z + 11*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg15 : 0 < X + 5*Z := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg16 : 0 < 2*X + Z := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg17 : 8*X + (-11)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg18 : 2*X + (-3)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg19 : 0 < 29*X^2 + (-82)*X*Z + 35*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg20 : 0 < 3*X^2 + (-8)*X*Z + 3*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg21 : 0 < 3*X^2 + (-16)*X*Z + 12*Z^2 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg22 : X + (-4)*Z < 0 := by
    have he : 0 < Z - (93/25)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    have e0 := cm_of h01 h02 h0 h12 h1 h2
    have e1 := cm_of h01 h03 h0 h13 h1 h3
    have e2 := cm_of h02 h03 h0 h23 h2 h3
    have e3 := cm_of h12 h13 h1 h23 h2 h3
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((-1/2)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((1/4)) * e1 + ((3/2)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/2)*X + (7/2)*Y + (11/4)*Z) * e0 + ((11/4)*Y + (-1/2)*Z) * e1 + ((-23/4)*X + (1/2)*Y) * e3 + (3*X*Y + (-1)*X*Z + Y^2 + (-1)*Y*Z + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((13/12)*X + (3/4)*Y) * e0 + ((-19/12)*X + (5/12)*Y) * e2 + ((-5/12)*Y) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((9/4)) * e0 + ((-11/4)) * e1 + ((3/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination (16*X + (-8)*Y + 21*Z) * e0 + ((-32)*X + (-49/4)*Y + (-23)*Z) * e1 + ((81/4)*X + (-45/4)*Y + (45/2)*Z) * e2 + ((45/4)*Y) * e3 + ((45/2)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg2))
    exact Or.inl (⟨h0, h1, h2, h3, hrel⟩)
  ·
    exfalso
    have hF : (1) * (X) * (X + (-3)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + (1) * e1 + ((-1/2)) * e2 + ((1/2)) * e3 + (Y + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg3)) (ne_of_lt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-33)*X*Z + 15*Z^2) = 0 := by
      linear_combination ((-15/2)) * e0 + ((-1)) * e1 + ((-3/2)) * e2 + ((3/2)) * e3 + ((-9)*X + 3*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg5))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + 2*Z^2) = 0 := by
      linear_combination ((-3/4)) * e0 + ((-1/4)) * e1 + ((-1/4)) * e2 + ((1/4)) * e3 + ((-1)*X + (1/2)*Y + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((13/12)*X + (3/4)*Y) * e0 + ((-19/12)*X + (5/12)*Y) * e1 + ((-5/12)*Y) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((9/4)) * e0 + ((-11/4)) * e2 + ((3/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination (16*X + (-8)*Y + 21*Z) * e0 + ((81/4)*X + (-45/4)*Y + (45/2)*Z) * e1 + ((-32)*X + (-49/4)*Y + (-23)*Z) * e2 + ((45/4)*Y) * e3 + ((45/2)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg2))
    exact Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((7/4)) * e0 + ((-1/2)) * e1 + ((1/4)) * e3 + ((5/2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((5/2)) * e0 + ((-2)) * e1 + ((1/4)) * e3 + (X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (7*X^2 + (-3)*Z^2) = 0 := by
      linear_combination ((-14)*Z) * e0 + ((-3/2)*Z) * e1 + ((-9/2)*X) * e3 + ((-7)*X*Z + (-31)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg7))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-3)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + ((-1/2)) * e1 + (1) * e2 + ((1/2)) * e3 + (Y + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg3)) (ne_of_lt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-33)*X*Z + 15*Z^2) = 0 := by
      linear_combination ((-15/2)) * e0 + ((-3/2)) * e1 + ((-1)) * e2 + ((3/2)) * e3 + ((-9)*X + 3*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg5))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-4)*X*Z + 2*Z^2) = 0 := by
      linear_combination ((-3/4)) * e0 + ((-1/4)) * e1 + ((-1/4)) * e2 + ((1/4)) * e3 + ((-1)*X + (1/2)*Y + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-3/2)*Y + (5/4)*Z) * e0 + ((-1/2)*Z) * e1 + ((1/2)*Y + (-3/4)*Z) * e3 + ((-1)*X*Z + Y^2 + (-7/2)*Y*Z + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination (2*Y) * e0 + ((3/4)*Y + (-3/4)*Z) * e1 + ((-2)*X + (3/4)*Z) * e3 + ((3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)*X + Y + (3/4)*Z) * e0 + (Y + (-3/4)*Z) * e1 + ((-3)*X + (1/4)*Y + (3/4)*Z) * e3 + ((1/2)*Y^2 + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((-1/2)) * e1 + (2) * e3 + (2*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((13/6)*X + (-7/12)*Y) * e0 + ((-2)*X + (7/6)*Y) * e1 + (X^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/12)*X + (-1/6)*Y) * e0 + ((-7/8)*X + (9/8)*Y + (-1/2)*Z) * e1 + ((7/8)*X + (-7/8)*Y) * e3 + ((-1/6)*Y^2 + (3/4)*Y*Z + (-7/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/3)) * e0 + ((-5/12)) * e2 + ((1/3)) * e3 + ((-4/3)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-11/8)) * e0 + ((11/8)) * e1 + ((-5/8)) * e2 + ((-7/4)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (8*X^2 + 15*X*Z + (-5)*Z^2) = 0 := by
      linear_combination (16) * e0 + ((-10)) * e1 + ((15/2)) * e2 + (24*X + 12*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg9))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + (1) * e1 + (1) * e2 + ((-1)) * e3 + (3*X + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10)) (ne_of_lt sg4))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination ((-58)*X + (63/4)*Y + (-1/2)*Z) * e0 + ((-60)*X + 26*Y + (-393/4)*Z) * e1 + ((849/4)*X + (-115/2)*Y) * e2 + ((-84)*X^2 + 171*X*Z + (-114)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg2))
    exact Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : (1) * (X) * (2*X + (-7)*Z) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-3)) * e1 + (11) * e2 + ((-11)) * e3 + (5*X + (-8)*Y + Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg11)) (ne_of_lt sg12))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/3)) * e0 + ((-5/12)) * e1 + ((1/3)) * e3 + ((-4/3)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-11/8)) * e0 + ((-5/8)) * e1 + ((11/8)) * e2 + ((-7/4)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (8*X^2 + 15*X*Z + (-5)*Z^2) = 0 := by
      linear_combination (16) * e0 + ((15/2)) * e1 + ((-10)) * e2 + (24*X + 12*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg9))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-11/20)) * e1 + ((1/5)) * e3 + ((-6/5)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((11/2)) * e0 + ((-15/2)) * e1 + ((11/4)) * e3 + (X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-33/4)*Z) * e0 + ((-9/4)*X + (33/4)*Y + (-1/2)*Z) * e1 + ((3/4)*X + (-11/4)*Y) * e3 + ((-9/2)*X*Z + (-11/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-5/2)) * e1 + ((-3/2)) * e2 + ((3/2)) * e3 + ((-8)*X + (-1)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg13))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-11)*X*Z + 11*Z^2) = 0 := by
      linear_combination ((-11/2)) * e0 + ((-8)) * e1 + ((-11/2)) * e2 + ((11/2)) * e3 + (4*X + (-22)*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg14))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X + 5*Z) = 0 := by
      linear_combination ((-5/2)) * e1 + ((-2)) * e2 + (2) * e3 + ((-8)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg15))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + (1) * e1 + (1) * e2 + ((-1)) * e3 + (3*X + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10)) (ne_of_lt sg4))
  ·
    have hrel : 4*X^2 + (-8)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (8*X + Z) * (4*X^2 + (-8)*X*Z + Z^2) = 0 := by
        linear_combination ((-58)*X + (63/4)*Y + (-1/2)*Z) * e0 + ((849/4)*X + (-115/2)*Y) * e1 + ((-60)*X + 26*Y + (-393/4)*Z) * e2 + ((-84)*X^2 + 171*X*Z + (-114)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg2))
    exact Or.inr (Or.inr (Or.inr (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : (1) * (X) * (2*X + (-7)*Z) * (3*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + (11) * e1 + ((-3)) * e2 + ((-11)) * e3 + (5*X + (-8)*Y + Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg11)) (ne_of_lt sg12))
  ·
    exfalso
    have hF : (1) * (X) * (8*X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-3/2)) * e1 + ((-5/2)) * e2 + ((3/2)) * e3 + ((-8)*X + (-1)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg13))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-11)*X*Z + 11*Z^2) = 0 := by
      linear_combination ((-11/2)) * e0 + ((-11/2)) * e1 + ((-8)) * e2 + ((11/2)) * e3 + (4*X + (-22)*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg14))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X + 5*Z) = 0 := by
      linear_combination ((-2)) * e1 + ((-5/2)) * e2 + (2) * e3 + ((-8)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg15))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((275/4)*X + (-75/4)*Y + (-9)*Z) * e0 + (14*Y) * e1 + ((-283/4)*X + (21/4)*Y + 9*Z) * e3 + (52*X*Y + (-73/2)*Y^2 + (-20)*Y*Z + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-7/12)*Y + (13/6)*Z) * e0 + ((1/2)*Y + (-13/6)*Z) * e1 + ((1/6)*X + (7/12)*Y) * e3 + ((-1/6)*Y^2 + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((27/44)*Z) * e0 + ((-7/44)*X + (-13/22)*Y + (-27/44)*Z) * e1 + ((7/44)*X + (13/22)*Y + (-7/44)*Z) * e3 + ((-7/22)*X*Z + (-3/11)*Y*Z + (-5/22)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-5/8)*X + (-7/8)*Y + (11/8)*Z) * e0 + ((-11/8)*Z) * e1 + ((5/8)*Z) * e3 + ((-11/4)*X*Z + (-1/2)*Y*Z + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/6)*X + (-5/8)*Y + (13/24)*Z) * e0 + ((1/24)*Y + (-13/24)*Z) * e1 + ((5/8)*Z) * e3 + ((-1/12)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/6)*X + (-2/3)*Y + (7/12)*Z) * e0 + ((-1)*Z) * e1 + ((5/12)*Z) * e3 + ((-1/2)*Y*Z + (-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-1)*Z) * (2*X + Z) * (X) * (X) = 0 := by
      linear_combination ((-2)*X + (33/8)*Y + (-19/8)*Z) * e0 + ((19/8)*X + (-5/4)*Y + (19/8)*Z) * e2 + ((-3/2)*X + (5/4)*Y + (-39/8)*Z) * e3 + ((3/2)*X^2 + (-15/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg4)) (ne_of_gt sg16)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (8*X + (-11)*Z) * (X) * (X) = 0 := by
      linear_combination ((55/8)) * e0 + ((-33/4)) * e1 + ((11/8)) * e2 + ((9/4)) * e3 + ((23/4)*X + (11/4)*Y + (-11/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg17)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + ((-3/2)) * e1 + ((1/2)) * e3 + (X + Y + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg8)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (2*X + (-3)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-3/4)) * e0 + ((-1/4)) * e1 + ((-3/4)) * e2 + ((1/4)) * e3 + ((-1)*X + (1/2)*Y + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg18)) (ne_of_lt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (29*X^2 + (-82)*X*Z + 35*Z^2) = 0 := by
      linear_combination ((-27/2)) * e0 + ((-1/2)) * e1 + ((-4)) * e2 + ((1/2)) * e3 + (2*X + Y + (-29)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg19))
  ·
    exfalso
    have hF : (1) * (X) * (3*X^2 + (-8)*X*Z + 3*Z^2) = 0 := by
      linear_combination ((-3/2)) * e0 + ((-1/2)) * e1 + ((-1)) * e2 + ((1/2)) * e3 + (Y + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg20))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-1)*Z) * (2*X + Z) * (X) * (X) = 0 := by
      linear_combination ((-2)*X + (33/8)*Y + (-19/8)*Z) * e0 + ((19/8)*X + (-5/4)*Y + (19/8)*Z) * e1 + ((-3/2)*X + (5/4)*Y + (-39/8)*Z) * e3 + ((3/2)*X^2 + (-15/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg4)) (ne_of_gt sg16)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (8*X + (-11)*Z) * (X) * (X) = 0 := by
      linear_combination ((55/8)) * e0 + ((11/8)) * e1 + ((-33/4)) * e2 + ((9/4)) * e3 + ((23/4)*X + (11/4)*Y + (-11/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg17)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + ((-3/2)) * e2 + ((1/2)) * e3 + (X + Y + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg8)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-2)*X + (-23/4)*Y) * e0 + ((25/4)*Y) * e1 + ((-32)*X + 11*Y + (-9/2)*Z) * e3 + ((-43)*X*Y + Y^2 + (-27/2)*Y*Z + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/2)*Y + 2*Z) * e0 + ((-3)*Y + (-2)*Z) * e1 + ((-3/2)*X + (9/4)*Z) * e3 + ((-3)*Y^2 + Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) * (X) = 0 := by
      linear_combination ((21/44)*Z) * e0 + ((-15/11)*Z) * e1 + ((7/22)*X + (-5/11)*Y + (39/44)*Z) * e3 + ((21/22)*Y*Z + (-19/11)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-1)) * e0 + ((1/2)) * e2 + (X + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg8)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (3*X^2 + (-16)*X*Z + 12*Z^2) = 0 := by
      linear_combination ((-35/4)) * e0 + ((3/4)) * e1 + ((11/4)) * e2 + ((-3/4)) * e3 + (3*X + (3/2)*Y + (-16)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg21))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-4)*Z) * (X + (-1)*Z) = 0 := by
      linear_combination ((-2)) * e0 + ((1/2)) * e2 + (X + (-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg22)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : (1) * (X) * (2*X + (-3)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-3/4)) * e0 + ((-3/4)) * e1 + ((-1/4)) * e2 + ((1/4)) * e3 + ((-1)*X + (1/2)*Y + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg18)) (ne_of_lt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (29*X^2 + (-82)*X*Z + 35*Z^2) = 0 := by
      linear_combination ((-27/2)) * e0 + ((-4)) * e1 + ((-1/2)) * e2 + ((1/2)) * e3 + (2*X + Y + (-29)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg19))
  ·
    exfalso
    have hF : (1) * (X) * (3*X^2 + (-8)*X*Z + 3*Z^2) = 0 := by
      linear_combination ((-3/2)) * e0 + ((-1)) * e1 + ((-1/2)) * e2 + ((1/2)) * e3 + (Y + (-5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg20))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-1)) * e0 + ((1/2)) * e1 + (X + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg8)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (3*X^2 + (-16)*X*Z + 12*Z^2) = 0 := by
      linear_combination ((-35/4)) * e0 + ((11/4)) * e1 + ((3/4)) * e2 + ((-3/4)) * e3 + (3*X + (3/2)*Y + (-16)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg21))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-4)*Z) * (X + (-1)*Z) = 0 := by
      linear_combination ((-2)) * e0 + ((1/2)) * e1 + (X + (-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg22)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((45/4)*Y + (-1/4)*Z) * e0 + ((-9/4)*X + (21/2)*Y + (-1/2)*Z) * e1 + ((-15/2)*X + (-1)*Y) * e3 + ((-9)*X^2 + 7*X*Z + (-2)*Y^2 + (53/2)*Y*Z + (-5/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-8)*X + (-3/4)*Y + (43/4)*Z) * e0 + (8*X + (-2)*Y + (-1/2)*Z) * e1 + (11*X + (-11/4)*Y) * e3 + ((-11/2)*Y^2 + (41/2)*Y*Z + 16*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X + (-3)*Z) * (X) * (X) = 0 := by
      linear_combination ((3/2)) * e0 + ((3/2)) * e1 + ((-1/2)) * e3 + ((-1)*X + (-1)*Y + 6*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg3)) (ne_of_gt sg0)) (ne_of_gt sg0))

set_option maxHeartbeats 0 in
/-- Two further points next to the kite2. -/
lemma pair_kite2 (p0 p1 p2 p3 r s : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y^2 - 4*X*Y + X^2 = 0) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = X) (h03 : sd p0 p3 = Y) (h12 : sd p1 p2 = Y) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = Y)
    (hr : (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = X ∧ sd p1 r = Y ∧ sd p2 r = X ∧ sd p3 r = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0))
    (hs : (sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Y ∧ sd p3 s = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 s = X ∧ sd p1 s = Y ∧ sd p2 s = X ∧ sd p3 s = Z ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 s = Y ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0) ∨ (sd p0 s = Y ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = Y ∧ 4*X^2 + (-8)*X*Z + Z^2 = 0))
    (hrs : sd r s = X ∨ sd r s = Y ∨ sd r s = Z) :
    (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ sd p0 s = Y ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = Y ∧ sd r s = Y) ∨ (sd p0 r = X ∧ sd p1 r = Y ∧ sd p2 r = X ∧ sd p3 r = Z ∧ sd p0 s = Y ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = Y ∧ sd r s = Y) ∨ (sd p0 r = Y ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Y ∧ sd p3 s = Z ∧ sd r s = Y) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = Y ∧ sd p0 s = X ∧ sd p1 s = Y ∧ sd p2 s = X ∧ sd p3 s = Z ∧ sd r s = Y) := by
  have hlo : (93/25)*X < Y := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hXY).le, mul_pos hX hX]
  have sg0 : 0 < Z := by linarith
  have sg1 : 0 < X := hX
  rcases hr with ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ <;> rcases hs with ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ <;> rcases hrs with hx | hx | hx
  all_goals
    have e0 := cm_of h01 r0 s0 r1 s1 hx
    have e1 := cm_of h02 r0 s0 r2 s2 hx
    have e2 := cm_of h03 r0 s0 r3 s3 hx
    have e3 := cm_of h12 r1 s1 r2 s2 hx
    have e4 := cm_of h13 r1 s1 r3 s3 hx
    have e5 := cm_of h23 r2 s2 r3 s3 hx
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((7/48)) * e0 + ((1/4)) * e1 + ((-1/4)) * e2 + ((-5/24)) * e3 + ((1/8)) * e5 + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-5/16)) * e0 + ((45/16)) * e1 + ((-1/2)) * e2 + ((-31/16)) * e3 + ((1/8)) * e5 + (Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-1/4)) * e1 + ((-1/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((21/64)) * e0 + ((1/16)) * e2 + ((-5/64)) * e3 + ((-1/8)) * e4 + ((15/32)*X + (-5/32)*Y + (-1/4)*Z) * hR + ((-1/8)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((-1/5)) * e2 + ((-7/12)) * e3 + ((2/15)) * e4 + ((-8/15)*Y + (4/15)*Z) * hR + ((-2/15)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((83/148)) * e0 + ((-23/296)) * e2 + ((-7/74)) * e3 + ((-1/148)) * e4 + ((27/74)*X + (-7/37)*Y + (31/148)*Z) * hR + ((7/74)*X + (-1/148)*Y + (-25/148)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((13/37)) * e0 + ((-9/74)) * e1 + ((6/37)) * e2 + ((57/37)) * e3 + ((-7/74)) * e5 + ((105/37)*X + (-13/37)*Y + (-3/37)*Z) * hR + ((33/37)*Y + (-14/37)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((-1/4)) * e1 + ((2/3)) * e2 + ((-1/6)) * e3 + ((-1/12)) * e5 + ((4/3)*X + (1/6)*Y + (-4/3)*Z) * hR + ((5/6)*Y + (-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((17/43)) * e0 + ((3/43)) * e1 + ((29/86)) * e2 + ((-14/43)) * e3 + ((1/172)) * e4 + ((-41/86)) * e5 + ((6/43)*X + (-57/86)*Z) * hR + ((1/43)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((35/48)) * e0 + ((1/4)) * e1 + ((1/3)) * e2 + ((-41/96)) * e3 + ((-1/32)) * e4 + ((-25/96)) * e5 + ((1/4)*X + (1/4)*Y + (3/8)*Z) * hR + ((-1/8)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((55/73)) * e0 + ((-11/146)) * e1 + ((-57/146)) * e2 + ((-43/146)) * e3 + ((-7/146)) * e4 + ((43/146)) * e5 + ((13/73)*X + (-36/73)*Y + (32/73)*Z) * hR + ((-7/73)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((21/64)) * e0 + ((1/16)) * e2 + ((-5/64)) * e3 + ((-1/8)) * e4 + ((15/32)*X + (-5/32)*Y + (-1/4)*Z) * hR + ((-1/8)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((-1/5)) * e2 + ((-7/12)) * e3 + ((2/15)) * e4 + ((-8/15)*Y + (4/15)*Z) * hR + ((-2/15)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((83/148)) * e0 + ((-23/296)) * e2 + ((-7/74)) * e3 + ((-1/148)) * e4 + ((27/74)*X + (-7/37)*Y + (31/148)*Z) * hR + ((7/74)*X + (-1/148)*Y + (-25/148)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((7/48)) * e1 + ((-1/4)) * e2 + ((-5/24)) * e3 + ((1/8)) * e4 + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((45/16)) * e0 + ((-5/16)) * e1 + ((-1/2)) * e2 + ((-31/16)) * e3 + ((1/8)) * e4 + (Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/4)) * e1 + ((-1/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/43)) * e0 + ((17/43)) * e1 + ((29/86)) * e2 + ((-14/43)) * e3 + ((-41/86)) * e4 + ((1/172)) * e5 + ((6/43)*X + (-57/86)*Z) * hR + ((1/43)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((35/48)) * e1 + ((1/3)) * e2 + ((-41/96)) * e3 + ((-25/96)) * e4 + ((-1/32)) * e5 + ((1/4)*X + (1/4)*Y + (3/8)*Z) * hR + ((-1/8)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-11/146)) * e0 + ((55/73)) * e1 + ((-57/146)) * e2 + ((-43/146)) * e3 + ((43/146)) * e4 + ((-7/146)) * e5 + ((13/73)*X + (-36/73)*Y + (32/73)*Z) * hR + ((-7/73)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/74)) * e0 + ((13/37)) * e1 + ((6/37)) * e2 + ((57/37)) * e3 + ((-7/74)) * e4 + ((105/37)*X + (-13/37)*Y + (-3/37)*Z) * hR + ((33/37)*Y + (-14/37)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((2/3)) * e1 + ((2/3)) * e2 + ((-1/6)) * e3 + ((-1/12)) * e4 + ((4/3)*X + (1/6)*Y + (-4/3)*Z) * hR + ((5/6)*Y + (-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((13/37)) * e0 + ((-9/74)) * e1 + ((6/37)) * e2 + ((57/37)) * e3 + ((-7/74)) * e5 + ((105/37)*X + (-13/37)*Y + (-3/37)*Z) * hR + ((33/37)*Y + (-14/37)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((-1/4)) * e1 + ((2/3)) * e2 + ((-1/6)) * e3 + ((-1/12)) * e5 + ((4/3)*X + (1/6)*Y + (-4/3)*Z) * hR + ((5/6)*Y + (-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/43)) * e0 + ((17/43)) * e1 + ((29/86)) * e2 + ((-14/43)) * e3 + ((-41/86)) * e4 + ((1/172)) * e5 + ((6/43)*X + (-57/86)*Z) * hR + ((1/43)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((35/48)) * e1 + ((1/3)) * e2 + ((-41/96)) * e3 + ((-25/96)) * e4 + ((-1/32)) * e5 + ((1/4)*X + (1/4)*Y + (3/8)*Z) * hR + ((-1/8)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-11/146)) * e0 + ((55/73)) * e1 + ((-57/146)) * e2 + ((-43/146)) * e3 + ((43/146)) * e4 + ((-7/146)) * e5 + ((13/73)*X + (-36/73)*Y + (32/73)*Z) * hR + ((-7/73)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((13/64)) * e0 + ((-29/64)) * e1 + ((-1/64)) * e2 + ((13/64)) * e3 + ((1/8)) * e5 + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/2)) * e0 + ((-1/2)) * e1 + ((1/16)) * e2 + ((-1)) * e4 + ((1/8)) * e5 + (Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/2)) * e1 + ((1/4)) * e2 + ((1/2)) * e3 + ((-3/4)) * e4 + ((-1/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-578/319)) * e0 + ((-156/319)) * e2 + ((-9/319)) * e3 + ((1409/638)) * e4 + ((-238/319)*X) * hR + ((-234/319)*X + (271/319)*Y + (-36/319)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((127/74)) * e0 + ((69/74)) * e2 + ((-21/148)) * e3 + ((232/37)) * e4 + ((567/37)*X + (432/37)*Y + (-1034/37)*Z) * hR + ((-147/37)*X + (612/37)*Y + (-21/37)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((74/43)) * e0 + ((3/86)) * e2 + ((-12/43)) * e3 + ((16/43)) * e4 + ((115/43)*Z) * hR + ((-12/43)*X + (51/43)*Y + (-24/43)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((17/43)) * e0 + ((3/43)) * e1 + ((29/86)) * e2 + ((-14/43)) * e3 + ((1/172)) * e4 + ((-41/86)) * e5 + ((6/43)*X + (-57/86)*Z) * hR + ((1/43)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((35/48)) * e0 + ((1/4)) * e1 + ((1/3)) * e2 + ((-41/96)) * e3 + ((-1/32)) * e4 + ((-25/96)) * e5 + ((1/4)*X + (1/4)*Y + (3/8)*Z) * hR + ((-1/8)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((55/73)) * e0 + ((-11/146)) * e1 + ((-57/146)) * e2 + ((-43/146)) * e3 + ((-7/146)) * e4 + ((43/146)) * e5 + ((13/73)*X + (-36/73)*Y + (32/73)*Z) * hR + ((-7/73)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/74)) * e0 + ((13/37)) * e1 + ((6/37)) * e2 + ((57/37)) * e3 + ((-7/74)) * e4 + ((105/37)*X + (-13/37)*Y + (-3/37)*Z) * hR + ((33/37)*Y + (-14/37)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((2/3)) * e1 + ((2/3)) * e2 + ((-1/6)) * e3 + ((-1/12)) * e4 + ((4/3)*X + (1/6)*Y + (-4/3)*Z) * hR + ((5/6)*Y + (-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-578/319)) * e0 + ((-156/319)) * e2 + ((-9/319)) * e3 + ((1409/638)) * e4 + ((-238/319)*X) * hR + ((-234/319)*X + (271/319)*Y + (-36/319)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((127/74)) * e0 + ((69/74)) * e2 + ((-21/148)) * e3 + ((232/37)) * e4 + ((567/37)*X + (432/37)*Y + (-1034/37)*Z) * hR + ((-147/37)*X + (612/37)*Y + (-21/37)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((74/43)) * e0 + ((3/86)) * e2 + ((-12/43)) * e3 + ((16/43)) * e4 + ((115/43)*Z) * hR + ((-12/43)*X + (51/43)*Y + (-24/43)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-29/64)) * e0 + ((13/64)) * e1 + ((-1/64)) * e2 + ((13/64)) * e3 + ((1/8)) * e4 + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((3/2)) * e1 + ((1/16)) * e2 + ((1/8)) * e4 + ((-1)) * e5 + (Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-13/8)) * e0 + ((1/8)) * e1 + ((-1/8)) * e2 + ((7/8)) * e3 + ((3/4)) * e4 + ((-1/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))

set_option maxHeartbeats 0 in
theorem shape_kite2 (A : Finset Pt) (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (p0 p1 p2 p3 r1 r2 r3 : Pt) (hR : (b^2)^2 - 4*(a^2)*(b^2) + (a^2)^2 = 0)
    (h01 : sd p0 p1 = (a^2)) (h02 : sd p0 p2 = (a^2)) (h03 : sd p0 p3 = (b^2)) (h12 : sd p1 p2 = (b^2)) (h13 : sd p1 p3 = (b^2)) (h23 : sd p2 p3 = (b^2))
    (g10 : sd p0 r1 = a^2 ∨ sd p0 r1 = b^2 ∨ sd p0 r1 = c^2) (g11 : sd p1 r1 = a^2 ∨ sd p1 r1 = b^2 ∨ sd p1 r1 = c^2) (g12 : sd p2 r1 = a^2 ∨ sd p2 r1 = b^2 ∨ sd p2 r1 = c^2) (g13 : sd p3 r1 = a^2 ∨ sd p3 r1 = b^2 ∨ sd p3 r1 = c^2)
    (g20 : sd p0 r2 = a^2 ∨ sd p0 r2 = b^2 ∨ sd p0 r2 = c^2) (g21 : sd p1 r2 = a^2 ∨ sd p1 r2 = b^2 ∨ sd p1 r2 = c^2) (g22 : sd p2 r2 = a^2 ∨ sd p2 r2 = b^2 ∨ sd p2 r2 = c^2) (g23 : sd p3 r2 = a^2 ∨ sd p3 r2 = b^2 ∨ sd p3 r2 = c^2)
    (g30 : sd p0 r3 = a^2 ∨ sd p0 r3 = b^2 ∨ sd p0 r3 = c^2) (g31 : sd p1 r3 = a^2 ∨ sd p1 r3 = b^2 ∨ sd p1 r3 = c^2) (g32 : sd p2 r3 = a^2 ∨ sd p2 r3 = b^2 ∨ sd p2 r3 = c^2) (g33 : sd p3 r3 = a^2 ∨ sd p3 r3 = b^2 ∨ sd p3 r3 = c^2)
    (t12 : sd r1 r2 = a^2 ∨ sd r1 r2 = b^2 ∨ sd r1 r2 = c^2) (t13 : sd r1 r3 = a^2 ∨ sd r1 r3 = b^2 ∨ sd r1 r3 = c^2) (t23 : sd r2 r3 = a^2 ∨ sd r2 r3 = b^2 ∨ sd r2 r3 = c^2)
    (hA : ∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3)
    (hcnt : 8 ≤ OMA.S_erdos_132.pairMultiplicity A b) : False := by
  have hX : 0 < a^2 := pow_pos ha 2
  have hXY : a^2 < b^2 := by nlinarith [mul_pos (sub_pos.2 hab) (add_pos ha (ha.trans hab))]
  have hYZ : b^2 < c^2 := by nlinarith [mul_pos (sub_pos.2 hbc) (add_pos (ha.trans hab) (ha.trans (hab.trans hbc)))]
  have s1 := single_kite2 p0 p1 p2 p3 r1 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g10 g11 g12 g13
  have s2 := single_kite2 p0 p1 p2 p3 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g20 g21 g22 g23
  have s3 := single_kite2 p0 p1 p2 p3 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g30 g31 g32 g33
  have q12 := pair_kite2 p0 p1 p2 p3 r1 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s2 t12
  have q13 := pair_kite2 p0 p1 p2 p3 r1 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s3 t13
  have q23 := pair_kite2 p0 p1 p2 p3 r2 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s2 s3 t23
  have na := ha.le
  have nb := (ha.trans hab).le
  have nc := (ha.trans (hab.trans hbc)).le
  have hv : Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; linarith)
  rcases q12 with ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ <;> rcases q13 with ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ <;> (try (exfalso; linarith)) <;>
    rcases q23 with ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ <;> (try (exfalso; linarith))

end Erdos132N7Ext

open Erdos132N7Ext in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1.H2 := by
  refine ⟨?_, ?_⟩
  · intro A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR e0 e1 e2 e3 e4 e5 hQR t12 t13 t23 hA hcnt
    have hs : ∀ {x y : Pt}, (dist x y = a ∨ dist x y = b ∨ dist x y = c) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := by
      intro x y h
      rcases h with h | h | h
      · exact Or.inl (sd_of_dist h)
      · exact Or.inr (Or.inl (sd_of_dist h))
      · exact Or.inr (Or.inr (sd_of_dist h))
    have g : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := fun x hx y hy => hs (hQR x hx y hy)
    exact shape_kite A a b c ha hab hbc p0 p1 p2 p3 r1 r2 r3 hR (sd_of_dist e0) (sd_of_dist e1) (sd_of_dist e2) (sd_of_dist e3) (sd_of_dist e4) (sd_of_dist e5)
      (g p0 (by simp) r1 (by simp)) (g p1 (by simp) r1 (by simp)) (g p2 (by simp) r1 (by simp)) (g p3 (by simp) r1 (by simp)) (g p0 (by simp) r2 (by simp)) (g p1 (by simp) r2 (by simp)) (g p2 (by simp) r2 (by simp)) (g p3 (by simp) r2 (by simp)) (g p0 (by simp) r3 (by simp)) (g p1 (by simp) r3 (by simp)) (g p2 (by simp) r3 (by simp)) (g p3 (by simp) r3 (by simp))
      (hs t12) (hs t13) (hs t23) hA hcnt
  · intro A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR e0 e1 e2 e3 e4 e5 hQR t12 t13 t23 hA hcnt
    have hs : ∀ {x y : Pt}, (dist x y = a ∨ dist x y = b ∨ dist x y = c) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := by
      intro x y h
      rcases h with h | h | h
      · exact Or.inl (sd_of_dist h)
      · exact Or.inr (Or.inl (sd_of_dist h))
      · exact Or.inr (Or.inr (sd_of_dist h))
    have g : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := fun x hx y hy => hs (hQR x hx y hy)
    exact shape_kite2 A a b c ha hab hbc p0 p1 p2 p3 r1 r2 r3 hR (sd_of_dist e0) (sd_of_dist e1) (sd_of_dist e2) (sd_of_dist e3) (sd_of_dist e4) (sd_of_dist e5)
      (g p0 (by simp) r1 (by simp)) (g p1 (by simp) r1 (by simp)) (g p2 (by simp) r1 (by simp)) (g p3 (by simp) r1 (by simp)) (g p0 (by simp) r2 (by simp)) (g p1 (by simp) r2 (by simp)) (g p2 (by simp) r2 (by simp)) (g p3 (by simp) r2 (by simp)) (g p0 (by simp) r3 (by simp)) (g p1 (by simp) r3 (by simp)) (g p2 (by simp) r3 (by simp)) (g p3 (by simp) r3 (by simp))
      (hs t12) (hs t13) (hs t23) hA hcnt
