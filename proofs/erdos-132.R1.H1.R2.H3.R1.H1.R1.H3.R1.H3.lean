import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1
-- Credit: @MisterElmo
-- `dist_sq_eq` is copied from proofs/erdos-132.R1.H1.R2.H1.lean (@yhay81).
--
-- Proof. Squared distances X = a², Y = b², Z = c² (0 < X < Y < Z). Four planar points have Cayley–Menger
-- determinant 0 (`cm_zero`, one polynomial identity). For the shape, each further point has squared
-- distances to it in {X, Y, Z}: determinants of shape triples plus the point refute all but a few of
-- the 81 patterns (`single_*`); determinants of shape pairs plus two further points refute all but a
-- few pairs (`pair_*`); no three further points are pairwise consistent, except the hexagon with its centre, which has only six pairs at distance b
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
/-- One further point next to the tric. -/
lemma single_tric (p0 p1 p2 p3 r : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y = 3*X) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = X) (h03 : sd p0 p3 = X) (h12 : sd p1 p2 = Y) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = Y)
    (h0 : sd p0 r = X ∨ sd p0 r = Y ∨ sd p0 r = Z) (h1 : sd p1 r = X ∨ sd p1 r = Y ∨ sd p1 r = Z) (h2 : sd p2 r = X ∨ sd p2 r = Y ∨ sd p2 r = Z) (h3 : sd p3 r = X ∨ sd p3 r = Y ∨ sd p3 r = Z) :
    (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = X) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ 4*X + (-1)*Z = 0) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = X ∧ 4*X + (-1)*Z = 0) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ 4*X + (-1)*Z = 0) := by
  have sg0 : 0 < X := hX
  have sg1 : X + (-1)*Z < 0 := by
    have he : 0 < Z - 3*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg2 : 0 < Z := by linarith
  have sg3 : 0 < X + Z := by
    have he : 0 < Z - 3*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg4 : 0 < 21*X^2 + Z^2 := by
    have he : 0 < Z - 3*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg5 : 0 < 5*X^2 + Z^2 := by
    have he : 0 < Z - 3*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg6 : 0 < 9*X^2 + Z^2 := by
    have he : 0 < Z - 3*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg7 : 3*X^2 + (-1)*Z^2 < 0 := by
    have he : 0 < Z - 3*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    have e0 := cm_of h01 h02 h0 h12 h1 h2
    have e1 := cm_of h01 h03 h0 h13 h1 h3
    have e2 := cm_of h02 h03 h0 h23 h2 h3
    have e3 := cm_of h12 h13 h1 h23 h2 h3
  ·
    exact Or.inl (⟨h0, h1, h2, h3⟩)
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((-1/2)) * e1 + ((1/4)) * e3 + ((1/2)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    have hrel : 4*X + (-1)*Z = 0 := by
      have hF : (1) * (X) * (X + (-1)*Z) * (4*X + (-1)*Z) = 0 := by
        linear_combination ((3/2)) * e0 + ((-2)) * e1 + ((1/2)) * e3 + ((-1)*X*Z + Y^2 + (-1)*Y*Z + Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1))
    exact Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((3/4)) * e1 + ((1/4)) * e3 + ((1/2)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/16)) * e3 + ((-11/8)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((3/8)) * e0 + ((-3/8)) * e1 + ((-11/16)) * e2 + ((3/16)) * e3 + ((3/8)*X*Y + (-1/2)*X*Z + (3/8)*Y^2 + (-17/8)*Y*Z + (3/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    have hrel : 4*X + (-1)*Z = 0 := by
      have hF : (1) * (X) * (X + (-1)*Z) * (4*X + (-1)*Z) = 0 := by
        linear_combination ((-2)) * e0 + ((3/2)) * e1 + ((1/2)) * e3 + ((-1)*X*Z + Y^2 + (-1)*Y*Z + Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1))
    exact Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((3/8)) * e1 + ((-11/16)) * e2 + ((3/16)) * e3 + ((3/8)*X*Y + (-1/2)*X*Z + (3/8)*Y^2 + (-17/8)*Y*Z + (3/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((-11/24)) * e2 + ((1/8)) * e3 + ((7/12)*X*Y + (2/3)*X*Z + (1/4)*Y^2 + (-1/2)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((3/4)) * e2 + ((1/4)) * e3 + ((1/2)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/16)) * e3 + ((-11/8)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((3/8)) * e0 + ((-11/16)) * e1 + ((-3/8)) * e2 + ((3/16)) * e3 + ((3/8)*X*Y + (-1/2)*X*Z + (3/8)*Y^2 + (-17/8)*Y*Z + (3/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e1 + ((1/16)) * e3 + ((-11/8)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/54)) * e0 + ((1/108)) * e3 + ((-1/3)*X^2 + (-1/9)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e1 + ((1/12)) * e3 + ((-2)*Y*Z + (1/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-11/16)) * e0 + ((3/8)) * e1 + ((-3/8)) * e2 + ((3/16)) * e3 + ((3/8)*X*Y + (-1/2)*X*Z + (3/8)*Y^2 + (-17/8)*Y*Z + (3/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((1/12)) * e3 + ((-2)*Y*Z + (1/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e2 + ((1/12)) * e3 + ((1/6)*Y^2 + (-2/3)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    have hrel : 4*X + (-1)*Z = 0 := by
      have hF : (1) * (X) * (X + (-1)*Z) * (4*X + (-1)*Z) = 0 := by
        linear_combination ((-2)) * e0 + ((3/2)) * e2 + ((1/2)) * e3 + ((-1)*X*Z + Y^2 + (-1)*Y*Z + Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1))
    exact Or.inr (Or.inr (Or.inr (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((-11/16)) * e1 + ((3/8)) * e2 + ((3/16)) * e3 + ((3/8)*X*Y + (-1/2)*X*Z + (3/8)*Y^2 + (-17/8)*Y*Z + (3/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((-11/24)) * e1 + ((1/8)) * e3 + ((7/12)*X*Y + (2/3)*X*Z + (1/4)*Y^2 + (-1/2)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-11/16)) * e0 + ((-3/8)) * e1 + ((3/8)) * e2 + ((3/16)) * e3 + ((3/8)*X*Y + (-1/2)*X*Z + (3/8)*Y^2 + (-17/8)*Y*Z + (3/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((1/12)) * e3 + ((-2)*Y*Z + (1/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e1 + ((1/12)) * e3 + ((1/6)*Y^2 + (-2/3)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-11/24)) * e0 + ((1/2)) * e1 + ((1/8)) * e3 + ((7/12)*X*Y + (2/3)*X*Z + (1/4)*Y^2 + (-1/2)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/12)) * e3 + ((1/6)*Y^2 + (-2/3)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-1/6)) * e0 + ((2/27)) * e3 + ((1/3)*X^2 + (1/9)*X*Y + (4/27)*Y^2 + (-4/9)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/36)) * e0 + ((1/18)) * e3 + ((-1/3)*X^2 + (-1/9)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((-1/2)) * e1 + ((-1)) * e3 + ((-4)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-4/9)) * e0 + ((5/12)) * e1 + ((-11/36)) * e3 + ((-5/18)*X^2 + (1/9)*X*Y + (5/9)*X*Z + (-13/18)*Y^2 + (-2/9)*Y*Z + (-11/18)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1/4)) * e1 + ((-1)) * e3 + ((-4)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-5/4)) * e2 + ((1/4)) * e3 + ((-7/2)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (3) * e0 + ((-3)) * e1 + ((31/4)) * e2 + ((-7/4)) * e3 + ((-4)*X*Z + 6*Y^2 + 13*Y*Z + (-7/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((5/12)) * e0 + ((-4/9)) * e1 + ((-11/36)) * e3 + ((-5/18)*X^2 + (1/9)*X*Y + (5/9)*X*Z + (-13/18)*Y^2 + (-2/9)*Y*Z + (-11/18)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3)) * e0 + (3) * e1 + ((31/4)) * e2 + ((-7/4)) * e3 + ((-4)*X*Z + 6*Y^2 + 13*Y*Z + (-7/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((4/3)) * e0 + ((-49/36)) * e2 + ((3/4)) * e3 + ((-8/9)*X^2 + (1/9)*X*Y + (16/9)*X*Z + (25/18)*Y^2 + (-2/9)*Y*Z + (-11/9)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1/4)) * e2 + ((-1)) * e3 + ((-4)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-5/4)) * e1 + ((1/4)) * e3 + ((-7/2)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (3) * e0 + ((31/4)) * e1 + ((-3)) * e2 + ((-7/4)) * e3 + ((-4)*X*Z + 6*Y^2 + 13*Y*Z + (-7/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-5/4)) * e0 + ((-1/2)) * e1 + ((1/4)) * e3 + ((-7/2)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/6)) * e0 + ((1/36)) * e3 + ((-1/3)*X^2 + (-4/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((-1/12)) * e1 + ((1/36)) * e3 + ((-1/3)*X^2 + (-1/3)*Y^2 + (-1/6)*Y*Z + (1/18)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((31/4)) * e0 + (3) * e1 + ((-3)) * e2 + ((-7/4)) * e3 + ((-4)*X*Z + 6*Y^2 + 13*Y*Z + (-7/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((-1/12)) * e1 + ((1/36)) * e3 + ((-1/3)*X^2 + (-1/3)*Y^2 + (-1/6)*Y*Z + (1/18)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (21*X^2 + Z^2) = 0 := by
      linear_combination ((-4)) * e0 + ((1/2)) * e2 + ((2/3)) * e3 + ((-7)*X^2 + (-14/3)*Y^2 + (-22/3)*Y*Z + (7/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((5/12)) * e0 + ((-4/9)) * e2 + ((-11/36)) * e3 + ((-5/18)*X^2 + (1/9)*X*Y + (5/9)*X*Z + (-13/18)*Y^2 + (-2/9)*Y*Z + (-11/18)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3)) * e0 + ((31/4)) * e1 + (3) * e2 + ((-7/4)) * e3 + ((-4)*X*Z + 6*Y^2 + 13*Y*Z + (-7/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((4/3)) * e0 + ((-49/36)) * e1 + ((3/4)) * e3 + ((-8/9)*X^2 + (1/9)*X*Y + (16/9)*X*Z + (25/18)*Y^2 + (-2/9)*Y*Z + (-11/9)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((31/4)) * e0 + ((-3)) * e1 + (3) * e2 + ((-7/4)) * e3 + ((-4)*X*Z + 6*Y^2 + 13*Y*Z + (-7/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((-1/12)) * e2 + ((1/36)) * e3 + ((-1/3)*X^2 + (-1/3)*Y^2 + (-1/6)*Y*Z + (1/18)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (21*X^2 + Z^2) = 0 := by
      linear_combination ((-4)) * e0 + ((1/2)) * e1 + ((2/3)) * e3 + ((-7)*X^2 + (-14/3)*Y^2 + (-22/3)*Y*Z + (7/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-49/36)) * e0 + ((4/3)) * e1 + ((3/4)) * e3 + ((-8/9)*X^2 + (1/9)*X*Y + (16/9)*X*Z + (25/18)*Y^2 + (-2/9)*Y*Z + (-11/9)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (21*X^2 + Z^2) = 0 := by
      linear_combination ((1/2)) * e0 + ((-4)) * e1 + ((2/3)) * e3 + ((-7)*X^2 + (-14/3)*Y^2 + (-22/3)*Y*Z + (7/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (5*X^2 + Z^2) = 0 := by
      linear_combination ((-1/6)) * e0 + ((4/27)) * e3 + ((-5/3)*X^2 + (-4/9)*X*Y + (-10/27)*Y^2 + (-2/9)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg5))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-1)*Z) = 0 := by
      linear_combination ((-1/6)) * e0 + ((1/3)*X*Z + (-1/3)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/12)) * e1 + ((1/18)) * e3 + ((-1/18)*X^2 + (1/18)*X*Y + (1/9)*Y^2 + (-1/2)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-1/3)) * e0 + ((1/2)) * e1 + ((2/3)*X*Z + (1/3)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/4)) * e1 + ((1/18)) * e3 + ((-1/18)*X^2 + (1/18)*X*Y + (1/9)*Y^2 + (-1/2)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-5/12)) * e0 + ((1/4)) * e2 + ((1/18)) * e3 + ((5/18)*X^2 + (-2/3)*X*Y + (1/2)*Y^2 + (-1/2)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((3/4)) * e1 + ((7/4)) * e2 + ((-1/4)) * e3 + ((-2)*X*Y + X*Z + (-1/2)*Y^2 + 6*Y*Z + (-2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/3)) * e1 + ((2/3)*X*Z + (1/3)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((-3/4)) * e1 + ((7/4)) * e2 + ((-1/4)) * e3 + ((-2)*X*Y + X*Z + (-1/2)*Y^2 + 6*Y*Z + (-2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((7/3)) * e2 + ((-1/3)) * e3 + ((-4/3)*X*Y + (2/3)*X*Z + (-2/3)*Y^2 + 7*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/4)) * e2 + ((1/18)) * e3 + ((-1/18)*X^2 + (1/18)*X*Y + (1/9)*Y^2 + (-1/2)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-5/12)) * e0 + ((1/4)) * e1 + ((1/18)) * e3 + ((5/18)*X^2 + (-2/3)*X*Y + (1/2)*Y^2 + (-1/2)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((7/4)) * e1 + ((3/4)) * e2 + ((-1/4)) * e3 + ((-2)*X*Y + X*Z + (-1/2)*Y^2 + 6*Y*Z + (-2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-5/12)) * e1 + ((1/18)) * e3 + ((5/18)*X^2 + (-2/3)*X*Y + (1/2)*Y^2 + (-1/2)*Y*Z + (-1/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/108)) * e3 + ((-1/3)*X^2 + (-1/9)*X*Y + (-1/27)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (9*X^2 + Z^2) = 0 := by
      linear_combination ((-3/2)) * e1 + ((1/3)) * e3 + ((-3)*X^2 + (-5)*Y*Z + (2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((7/4)) * e0 + ((-3/4)) * e1 + ((3/4)) * e2 + ((-1/4)) * e3 + ((-2)*X*Y + X*Z + (-1/2)*Y^2 + 6*Y*Z + (-2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (9*X^2 + Z^2) = 0 := by
      linear_combination ((-3/2)) * e0 + ((1/3)) * e3 + ((-3)*X^2 + (-5)*Y*Z + (2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : ((-1)) * (X) * (3*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + (1) * e2 + (X^2 + Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/3)) * e2 + ((2/3)*X*Z + (1/3)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((7/4)) * e1 + ((-3/4)) * e2 + ((-1/4)) * e3 + ((-2)*X*Y + X*Z + (-1/2)*Y^2 + 6*Y*Z + (-2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((1/2)) * e0 + ((7/3)) * e1 + ((-1/3)) * e3 + ((-4/3)*X*Y + (2/3)*X*Z + (-2/3)*Y^2 + 7*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((7/4)) * e0 + ((3/4)) * e1 + ((-3/4)) * e2 + ((-1/4)) * e3 + ((-2)*X*Y + X*Z + (-1/2)*Y^2 + 6*Y*Z + (-2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg2)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (9*X^2 + Z^2) = 0 := by
      linear_combination ((-3/2)) * e0 + ((1/3)) * e3 + ((-3)*X^2 + (-5)*Y*Z + (2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg6))
  ·
    exfalso
    have hF : ((-1)) * (X) * (3*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + (1) * e1 + (X^2 + Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((7/3)) * e0 + ((1/2)) * e1 + ((-1/3)) * e3 + ((-4/3)*X*Y + (2/3)*X*Z + (-2/3)*Y^2 + 7*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg1)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X) * (3*X^2 + (-1)*Z^2) = 0 := by
      linear_combination (1) * e0 + ((-1/2)) * e1 + (X^2 + Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/6)) * e0 + ((1/3)*X^2 + (-1/3)*X*Z + (1/3)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))

set_option maxHeartbeats 0 in
/-- Two further points next to the tric. -/
lemma pair_tric (p0 p1 p2 p3 r s : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y = 3*X) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = X) (h03 : sd p0 p3 = X) (h12 : sd p1 p2 = Y) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = Y)
    (hr : (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = X) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ 4*X + (-1)*Z = 0) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = X ∧ 4*X + (-1)*Z = 0) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ 4*X + (-1)*Z = 0))
    (hs : (sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = X) ∨ (sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = Z ∧ 4*X + (-1)*Z = 0) ∨ (sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = X ∧ 4*X + (-1)*Z = 0) ∨ (sd p0 s = X ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = X ∧ 4*X + (-1)*Z = 0))
    (hrs : sd r s = X ∨ sd r s = Y ∨ sd r s = Z) :
    (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = X ∧ sd r s = Y) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ sd p0 s = X ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = X ∧ sd r s = Y) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = X ∧ sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = Z ∧ sd r s = Y) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = X ∧ sd p0 s = X ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = X ∧ sd r s = Y) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = Z ∧ sd r s = Y) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = X ∧ sd r s = Y) := by
  have sg0 : 0 < X := hX
  have sg1 : 0 < Z := by linarith
  rcases hr with ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ <;> rcases hs with ⟨s0, s1, s2, s3⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ <;> rcases hrs with hx | hx | hx
  all_goals
    have e0 := cm_of h01 r0 s0 r1 s1 hx
    have e1 := cm_of h02 r0 s0 r2 s2 hx
    have e2 := cm_of h03 r0 s0 r3 s3 hx
    have e3 := cm_of h12 r1 s1 r2 s2 hx
    have e4 := cm_of h13 r1 s1 r3 s3 hx
    have e5 := cm_of h23 r2 s2 r3 s3 hx
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e0 + ((-1/36)) * e3 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-1/4)) * e3 + ((1/2)*X*Z + (-1/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e0 + ((-1/36)) * e3 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e2 + ((-1/4)) * e4 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e0 + ((-1/36)) * e4 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e1
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e1 + ((-1/36)) * e5 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/2)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e0 + ((-1/36)) * e3 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e2 + ((-1/4)) * e4 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e0 + ((-1/36)) * e3 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/32)) * e0 + ((3/32)) * e2 + ((-5/96)) * e3 + ((-3/32)) * e4 + ((-1/3)*X^2 + (-1/9)*X*Y + (-19/72)*Y*Z + (1/12)*Z^2) * hR + ((1/36)*Y^2) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exact Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e1
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exact Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/2)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e0 + ((-1/36)) * e4 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exact Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e0 + ((-1/36)) * e4 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/32)) * e0 + ((3/32)) * e1 + ((-3/32)) * e3 + ((-5/96)) * e4 + ((-1/3)*X^2 + (-1/9)*X*Y + (-19/72)*Y*Z + (1/12)*Z^2) * hR + ((1/36)*Y^2) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e2
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/2)) * e2 + ((-1/4)) * e4 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e1
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e1 + ((-1/36)) * e5 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/2)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e1
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/2)) * e1 + ((-1/4)) * e3 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e2
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/2)) * e2 + ((-1/4)) * e4 + ((-1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e1
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e1 + ((-1/36)) * e5 + ((-1/3)*X^2 + (-1/9)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/32)) * e0 + ((-1/32)) * e1 + ((-3/32)) * e3 + ((-5/96)) * e5 + ((-1/3)*X^2 + (-1/9)*X*Y + (-19/72)*Y*Z + (1/12)*Z^2) * hR + ((1/36)*Y^2) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))

set_option maxHeartbeats 0 in
theorem shape_tric (A : Finset Pt) (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (p0 p1 p2 p3 r1 r2 r3 : Pt) (hR : (b^2) = 3*(a^2))
    (h01 : sd p0 p1 = (a^2)) (h02 : sd p0 p2 = (a^2)) (h03 : sd p0 p3 = (a^2)) (h12 : sd p1 p2 = (b^2)) (h13 : sd p1 p3 = (b^2)) (h23 : sd p2 p3 = (b^2))
    (g10 : sd p0 r1 = a^2 ∨ sd p0 r1 = b^2 ∨ sd p0 r1 = c^2) (g11 : sd p1 r1 = a^2 ∨ sd p1 r1 = b^2 ∨ sd p1 r1 = c^2) (g12 : sd p2 r1 = a^2 ∨ sd p2 r1 = b^2 ∨ sd p2 r1 = c^2) (g13 : sd p3 r1 = a^2 ∨ sd p3 r1 = b^2 ∨ sd p3 r1 = c^2)
    (g20 : sd p0 r2 = a^2 ∨ sd p0 r2 = b^2 ∨ sd p0 r2 = c^2) (g21 : sd p1 r2 = a^2 ∨ sd p1 r2 = b^2 ∨ sd p1 r2 = c^2) (g22 : sd p2 r2 = a^2 ∨ sd p2 r2 = b^2 ∨ sd p2 r2 = c^2) (g23 : sd p3 r2 = a^2 ∨ sd p3 r2 = b^2 ∨ sd p3 r2 = c^2)
    (g30 : sd p0 r3 = a^2 ∨ sd p0 r3 = b^2 ∨ sd p0 r3 = c^2) (g31 : sd p1 r3 = a^2 ∨ sd p1 r3 = b^2 ∨ sd p1 r3 = c^2) (g32 : sd p2 r3 = a^2 ∨ sd p2 r3 = b^2 ∨ sd p2 r3 = c^2) (g33 : sd p3 r3 = a^2 ∨ sd p3 r3 = b^2 ∨ sd p3 r3 = c^2)
    (t12 : sd r1 r2 = a^2 ∨ sd r1 r2 = b^2 ∨ sd r1 r2 = c^2) (t13 : sd r1 r3 = a^2 ∨ sd r1 r3 = b^2 ∨ sd r1 r3 = c^2) (t23 : sd r2 r3 = a^2 ∨ sd r2 r3 = b^2 ∨ sd r2 r3 = c^2)
    (hA : ∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3)
    (hcnt : 8 ≤ OMA.S_erdos_132.pairMultiplicity A b) : False := by
  have hX : 0 < a^2 := pow_pos ha 2
  have hXY : a^2 < b^2 := by nlinarith [mul_pos (sub_pos.2 hab) (add_pos ha (ha.trans hab))]
  have hYZ : b^2 < c^2 := by nlinarith [mul_pos (sub_pos.2 hbc) (add_pos (ha.trans hab) (ha.trans (hab.trans hbc)))]
  have s1 := single_tric p0 p1 p2 p3 r1 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g10 g11 g12 g13
  have s2 := single_tric p0 p1 p2 p3 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g20 g21 g22 g23
  have s3 := single_tric p0 p1 p2 p3 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g30 g31 g32 g33
  have q12 := pair_tric p0 p1 p2 p3 r1 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s2 t12
  have q13 := pair_tric p0 p1 p2 p3 r1 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s3 t13
  have q23 := pair_tric p0 p1 p2 p3 r2 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s2 s3 t23
  have na := ha.le
  have nb := (ha.trans hab).le
  have nc := (ha.trans (hab.trans hbc)).le
  have hv : Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; linarith)
  rcases q12 with ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ <;> rcases q13 with ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ <;> (try (exfalso; linarith)) <;>
    rcases q23 with ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ <;> (try (exfalso; linarith))
  ·
    have hT : ∀ i j : Fin 7, i ≠ j → dist (![p0, p1, p2, p3, r1, r2, r3] i) (![p0, p1, p2, p3, r1, r2, r3] j) =
        ![a, b, c] ((![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 2], ![0, 1, 0, 1, 0, 2, 0], ![0, 1, 1, 0, 2, 0, 0], ![0, 0, 0, 2, 0, 1, 1], ![0, 0, 2, 0, 1, 0, 1], ![0, 2, 0, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) i j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact dsq (x := a) na h01
      · exact dsq (x := a) na h02
      · exact dsq (x := a) na h03
      · exact dsq (x := a) na u0
      · exact dsq (x := a) na v0
      · exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na h01
      · exact absurd rfl hij
      · exact dsq (x := b) nb h12
      · exact dsq (x := b) nb h13
      · exact dsq (x := a) na u1
      · exact dsq (x := a) na v1
      · exact dsq (x := c) nc z1
      · rw [dist_comm]; exact dsq (x := a) na h02
      · rw [dist_comm]; exact dsq (x := b) nb h12
      · exact absurd rfl hij
      · exact dsq (x := b) nb h23
      · exact dsq (x := a) na u2
      · exact dsq (x := c) nc v2
      · exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := a) na h03
      · rw [dist_comm]; exact dsq (x := b) nb h13
      · rw [dist_comm]; exact dsq (x := b) nb h23
      · exact absurd rfl hij
      · exact dsq (x := c) nc u3
      · exact dsq (x := a) na v3
      · exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := a) na u0
      · rw [dist_comm]; exact dsq (x := a) na u1
      · rw [dist_comm]; exact dsq (x := a) na u2
      · rw [dist_comm]; exact dsq (x := c) nc u3
      · exact absurd rfl hij
      · exact dsq (x := b) nb uv
      · exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := a) na v0
      · rw [dist_comm]; exact dsq (x := a) na v1
      · rw [dist_comm]; exact dsq (x := c) nc v2
      · rw [dist_comm]; exact dsq (x := a) na v3
      · rw [dist_comm]; exact dsq (x := b) nb uv
      · exact absurd rfl hij
      · exact dsq (x := b) nb yw
      · rw [dist_comm]; exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := c) nc z1
      · rw [dist_comm]; exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := b) nb yw
      · exact absurd rfl hij
    have hc := count7 A p0 p1 p2 p3 r1 r2 r3 hA ![a, b, c] hv _ hT 1
    have hcard : (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧
        (![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 2], ![0, 1, 0, 1, 0, 2, 0], ![0, 1, 1, 0, 2, 0, 0], ![0, 0, 0, 2, 0, 1, 1], ![0, 0, 2, 0, 1, 0, 1], ![0, 2, 0, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) ij.1 ij.2 = 1)).card = 12 := by decide
    have hle : (A.offDiag.filter (fun p => dist p.1 p.2 = b)).card ≤ 12 := le_trans hc (le_of_eq hcard)
    have hpm : OMA.S_erdos_132.pairMultiplicity A b ≤ 12 / 2 := by
      unfold OMA.S_erdos_132.pairMultiplicity
      exact Nat.div_le_div_right hle
    omega
  ·
    have hT : ∀ i j : Fin 7, i ≠ j → dist (![p0, p1, p2, p3, r1, r2, r3] i) (![p0, p1, p2, p3, r1, r2, r3] j) =
        ![a, b, c] ((![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 2, 0], ![0, 1, 0, 1, 0, 0, 2], ![0, 1, 1, 0, 2, 0, 0], ![0, 0, 0, 2, 0, 1, 1], ![0, 2, 0, 0, 1, 0, 1], ![0, 0, 2, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) i j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact dsq (x := a) na h01
      · exact dsq (x := a) na h02
      · exact dsq (x := a) na h03
      · exact dsq (x := a) na u0
      · exact dsq (x := a) na v0
      · exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na h01
      · exact absurd rfl hij
      · exact dsq (x := b) nb h12
      · exact dsq (x := b) nb h13
      · exact dsq (x := a) na u1
      · exact dsq (x := c) nc v1
      · exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := a) na h02
      · rw [dist_comm]; exact dsq (x := b) nb h12
      · exact absurd rfl hij
      · exact dsq (x := b) nb h23
      · exact dsq (x := a) na u2
      · exact dsq (x := a) na v2
      · exact dsq (x := c) nc z2
      · rw [dist_comm]; exact dsq (x := a) na h03
      · rw [dist_comm]; exact dsq (x := b) nb h13
      · rw [dist_comm]; exact dsq (x := b) nb h23
      · exact absurd rfl hij
      · exact dsq (x := c) nc u3
      · exact dsq (x := a) na v3
      · exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := a) na u0
      · rw [dist_comm]; exact dsq (x := a) na u1
      · rw [dist_comm]; exact dsq (x := a) na u2
      · rw [dist_comm]; exact dsq (x := c) nc u3
      · exact absurd rfl hij
      · exact dsq (x := b) nb uv
      · exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := a) na v0
      · rw [dist_comm]; exact dsq (x := c) nc v1
      · rw [dist_comm]; exact dsq (x := a) na v2
      · rw [dist_comm]; exact dsq (x := a) na v3
      · rw [dist_comm]; exact dsq (x := b) nb uv
      · exact absurd rfl hij
      · exact dsq (x := b) nb yw
      · rw [dist_comm]; exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := c) nc z2
      · rw [dist_comm]; exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := b) nb yw
      · exact absurd rfl hij
    have hc := count7 A p0 p1 p2 p3 r1 r2 r3 hA ![a, b, c] hv _ hT 1
    have hcard : (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧
        (![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 2, 0], ![0, 1, 0, 1, 0, 0, 2], ![0, 1, 1, 0, 2, 0, 0], ![0, 0, 0, 2, 0, 1, 1], ![0, 2, 0, 0, 1, 0, 1], ![0, 0, 2, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) ij.1 ij.2 = 1)).card = 12 := by decide
    have hle : (A.offDiag.filter (fun p => dist p.1 p.2 = b)).card ≤ 12 := le_trans hc (le_of_eq hcard)
    have hpm : OMA.S_erdos_132.pairMultiplicity A b ≤ 12 / 2 := by
      unfold OMA.S_erdos_132.pairMultiplicity
      exact Nat.div_le_div_right hle
    omega
  ·
    have hT : ∀ i j : Fin 7, i ≠ j → dist (![p0, p1, p2, p3, r1, r2, r3] i) (![p0, p1, p2, p3, r1, r2, r3] j) =
        ![a, b, c] ((![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 2], ![0, 1, 0, 1, 2, 0, 0], ![0, 1, 1, 0, 0, 2, 0], ![0, 0, 2, 0, 0, 1, 1], ![0, 0, 0, 2, 1, 0, 1], ![0, 2, 0, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) i j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact dsq (x := a) na h01
      · exact dsq (x := a) na h02
      · exact dsq (x := a) na h03
      · exact dsq (x := a) na u0
      · exact dsq (x := a) na v0
      · exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na h01
      · exact absurd rfl hij
      · exact dsq (x := b) nb h12
      · exact dsq (x := b) nb h13
      · exact dsq (x := a) na u1
      · exact dsq (x := a) na v1
      · exact dsq (x := c) nc z1
      · rw [dist_comm]; exact dsq (x := a) na h02
      · rw [dist_comm]; exact dsq (x := b) nb h12
      · exact absurd rfl hij
      · exact dsq (x := b) nb h23
      · exact dsq (x := c) nc u2
      · exact dsq (x := a) na v2
      · exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := a) na h03
      · rw [dist_comm]; exact dsq (x := b) nb h13
      · rw [dist_comm]; exact dsq (x := b) nb h23
      · exact absurd rfl hij
      · exact dsq (x := a) na u3
      · exact dsq (x := c) nc v3
      · exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := a) na u0
      · rw [dist_comm]; exact dsq (x := a) na u1
      · rw [dist_comm]; exact dsq (x := c) nc u2
      · rw [dist_comm]; exact dsq (x := a) na u3
      · exact absurd rfl hij
      · exact dsq (x := b) nb uv
      · exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := a) na v0
      · rw [dist_comm]; exact dsq (x := a) na v1
      · rw [dist_comm]; exact dsq (x := a) na v2
      · rw [dist_comm]; exact dsq (x := c) nc v3
      · rw [dist_comm]; exact dsq (x := b) nb uv
      · exact absurd rfl hij
      · exact dsq (x := b) nb yw
      · rw [dist_comm]; exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := c) nc z1
      · rw [dist_comm]; exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := b) nb yw
      · exact absurd rfl hij
    have hc := count7 A p0 p1 p2 p3 r1 r2 r3 hA ![a, b, c] hv _ hT 1
    have hcard : (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧
        (![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 2], ![0, 1, 0, 1, 2, 0, 0], ![0, 1, 1, 0, 0, 2, 0], ![0, 0, 2, 0, 0, 1, 1], ![0, 0, 0, 2, 1, 0, 1], ![0, 2, 0, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) ij.1 ij.2 = 1)).card = 12 := by decide
    have hle : (A.offDiag.filter (fun p => dist p.1 p.2 = b)).card ≤ 12 := le_trans hc (le_of_eq hcard)
    have hpm : OMA.S_erdos_132.pairMultiplicity A b ≤ 12 / 2 := by
      unfold OMA.S_erdos_132.pairMultiplicity
      exact Nat.div_le_div_right hle
    omega
  ·
    have hT : ∀ i j : Fin 7, i ≠ j → dist (![p0, p1, p2, p3, r1, r2, r3] i) (![p0, p1, p2, p3, r1, r2, r3] j) =
        ![a, b, c] ((![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 2, 0], ![0, 1, 0, 1, 2, 0, 0], ![0, 1, 1, 0, 0, 0, 2], ![0, 0, 2, 0, 0, 1, 1], ![0, 2, 0, 0, 1, 0, 1], ![0, 0, 0, 2, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) i j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact dsq (x := a) na h01
      · exact dsq (x := a) na h02
      · exact dsq (x := a) na h03
      · exact dsq (x := a) na u0
      · exact dsq (x := a) na v0
      · exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na h01
      · exact absurd rfl hij
      · exact dsq (x := b) nb h12
      · exact dsq (x := b) nb h13
      · exact dsq (x := a) na u1
      · exact dsq (x := c) nc v1
      · exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := a) na h02
      · rw [dist_comm]; exact dsq (x := b) nb h12
      · exact absurd rfl hij
      · exact dsq (x := b) nb h23
      · exact dsq (x := c) nc u2
      · exact dsq (x := a) na v2
      · exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := a) na h03
      · rw [dist_comm]; exact dsq (x := b) nb h13
      · rw [dist_comm]; exact dsq (x := b) nb h23
      · exact absurd rfl hij
      · exact dsq (x := a) na u3
      · exact dsq (x := a) na v3
      · exact dsq (x := c) nc z3
      · rw [dist_comm]; exact dsq (x := a) na u0
      · rw [dist_comm]; exact dsq (x := a) na u1
      · rw [dist_comm]; exact dsq (x := c) nc u2
      · rw [dist_comm]; exact dsq (x := a) na u3
      · exact absurd rfl hij
      · exact dsq (x := b) nb uv
      · exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := a) na v0
      · rw [dist_comm]; exact dsq (x := c) nc v1
      · rw [dist_comm]; exact dsq (x := a) na v2
      · rw [dist_comm]; exact dsq (x := a) na v3
      · rw [dist_comm]; exact dsq (x := b) nb uv
      · exact absurd rfl hij
      · exact dsq (x := b) nb yw
      · rw [dist_comm]; exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := c) nc z3
      · rw [dist_comm]; exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := b) nb yw
      · exact absurd rfl hij
    have hc := count7 A p0 p1 p2 p3 r1 r2 r3 hA ![a, b, c] hv _ hT 1
    have hcard : (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧
        (![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 2, 0], ![0, 1, 0, 1, 2, 0, 0], ![0, 1, 1, 0, 0, 0, 2], ![0, 0, 2, 0, 0, 1, 1], ![0, 2, 0, 0, 1, 0, 1], ![0, 0, 0, 2, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) ij.1 ij.2 = 1)).card = 12 := by decide
    have hle : (A.offDiag.filter (fun p => dist p.1 p.2 = b)).card ≤ 12 := le_trans hc (le_of_eq hcard)
    have hpm : OMA.S_erdos_132.pairMultiplicity A b ≤ 12 / 2 := by
      unfold OMA.S_erdos_132.pairMultiplicity
      exact Nat.div_le_div_right hle
    omega
  ·
    have hT : ∀ i j : Fin 7, i ≠ j → dist (![p0, p1, p2, p3, r1, r2, r3] i) (![p0, p1, p2, p3, r1, r2, r3] j) =
        ![a, b, c] ((![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 2, 0, 0], ![0, 1, 0, 1, 0, 0, 2], ![0, 1, 1, 0, 0, 2, 0], ![0, 2, 0, 0, 0, 1, 1], ![0, 0, 0, 2, 1, 0, 1], ![0, 0, 2, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) i j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact dsq (x := a) na h01
      · exact dsq (x := a) na h02
      · exact dsq (x := a) na h03
      · exact dsq (x := a) na u0
      · exact dsq (x := a) na v0
      · exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na h01
      · exact absurd rfl hij
      · exact dsq (x := b) nb h12
      · exact dsq (x := b) nb h13
      · exact dsq (x := c) nc u1
      · exact dsq (x := a) na v1
      · exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := a) na h02
      · rw [dist_comm]; exact dsq (x := b) nb h12
      · exact absurd rfl hij
      · exact dsq (x := b) nb h23
      · exact dsq (x := a) na u2
      · exact dsq (x := a) na v2
      · exact dsq (x := c) nc z2
      · rw [dist_comm]; exact dsq (x := a) na h03
      · rw [dist_comm]; exact dsq (x := b) nb h13
      · rw [dist_comm]; exact dsq (x := b) nb h23
      · exact absurd rfl hij
      · exact dsq (x := a) na u3
      · exact dsq (x := c) nc v3
      · exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := a) na u0
      · rw [dist_comm]; exact dsq (x := c) nc u1
      · rw [dist_comm]; exact dsq (x := a) na u2
      · rw [dist_comm]; exact dsq (x := a) na u3
      · exact absurd rfl hij
      · exact dsq (x := b) nb uv
      · exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := a) na v0
      · rw [dist_comm]; exact dsq (x := a) na v1
      · rw [dist_comm]; exact dsq (x := a) na v2
      · rw [dist_comm]; exact dsq (x := c) nc v3
      · rw [dist_comm]; exact dsq (x := b) nb uv
      · exact absurd rfl hij
      · exact dsq (x := b) nb yw
      · rw [dist_comm]; exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := c) nc z2
      · rw [dist_comm]; exact dsq (x := a) na z3
      · rw [dist_comm]; exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := b) nb yw
      · exact absurd rfl hij
    have hc := count7 A p0 p1 p2 p3 r1 r2 r3 hA ![a, b, c] hv _ hT 1
    have hcard : (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧
        (![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 2, 0, 0], ![0, 1, 0, 1, 0, 0, 2], ![0, 1, 1, 0, 0, 2, 0], ![0, 2, 0, 0, 0, 1, 1], ![0, 0, 0, 2, 1, 0, 1], ![0, 0, 2, 0, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) ij.1 ij.2 = 1)).card = 12 := by decide
    have hle : (A.offDiag.filter (fun p => dist p.1 p.2 = b)).card ≤ 12 := le_trans hc (le_of_eq hcard)
    have hpm : OMA.S_erdos_132.pairMultiplicity A b ≤ 12 / 2 := by
      unfold OMA.S_erdos_132.pairMultiplicity
      exact Nat.div_le_div_right hle
    omega
  ·
    have hT : ∀ i j : Fin 7, i ≠ j → dist (![p0, p1, p2, p3, r1, r2, r3] i) (![p0, p1, p2, p3, r1, r2, r3] j) =
        ![a, b, c] ((![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 2, 0, 0], ![0, 1, 0, 1, 0, 2, 0], ![0, 1, 1, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 1, 1], ![0, 0, 2, 0, 1, 0, 1], ![0, 0, 0, 2, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) i j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact dsq (x := a) na h01
      · exact dsq (x := a) na h02
      · exact dsq (x := a) na h03
      · exact dsq (x := a) na u0
      · exact dsq (x := a) na v0
      · exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na h01
      · exact absurd rfl hij
      · exact dsq (x := b) nb h12
      · exact dsq (x := b) nb h13
      · exact dsq (x := c) nc u1
      · exact dsq (x := a) na v1
      · exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := a) na h02
      · rw [dist_comm]; exact dsq (x := b) nb h12
      · exact absurd rfl hij
      · exact dsq (x := b) nb h23
      · exact dsq (x := a) na u2
      · exact dsq (x := c) nc v2
      · exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := a) na h03
      · rw [dist_comm]; exact dsq (x := b) nb h13
      · rw [dist_comm]; exact dsq (x := b) nb h23
      · exact absurd rfl hij
      · exact dsq (x := a) na u3
      · exact dsq (x := a) na v3
      · exact dsq (x := c) nc z3
      · rw [dist_comm]; exact dsq (x := a) na u0
      · rw [dist_comm]; exact dsq (x := c) nc u1
      · rw [dist_comm]; exact dsq (x := a) na u2
      · rw [dist_comm]; exact dsq (x := a) na u3
      · exact absurd rfl hij
      · exact dsq (x := b) nb uv
      · exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := a) na v0
      · rw [dist_comm]; exact dsq (x := a) na v1
      · rw [dist_comm]; exact dsq (x := c) nc v2
      · rw [dist_comm]; exact dsq (x := a) na v3
      · rw [dist_comm]; exact dsq (x := b) nb uv
      · exact absurd rfl hij
      · exact dsq (x := b) nb yw
      · rw [dist_comm]; exact dsq (x := a) na z0
      · rw [dist_comm]; exact dsq (x := a) na z1
      · rw [dist_comm]; exact dsq (x := a) na z2
      · rw [dist_comm]; exact dsq (x := c) nc z3
      · rw [dist_comm]; exact dsq (x := b) nb xz
      · rw [dist_comm]; exact dsq (x := b) nb yw
      · exact absurd rfl hij
    have hc := count7 A p0 p1 p2 p3 r1 r2 r3 hA ![a, b, c] hv _ hT 1
    have hcard : (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧
        (![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 2, 0, 0], ![0, 1, 0, 1, 0, 2, 0], ![0, 1, 1, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 1, 1], ![0, 0, 2, 0, 1, 0, 1], ![0, 0, 0, 2, 1, 1, 0]] : Fin 7 → Fin 7 → Fin 3) ij.1 ij.2 = 1)).card = 12 := by decide
    have hle : (A.offDiag.filter (fun p => dist p.1 p.2 = b)).card ≤ 12 := le_trans hc (le_of_eq hcard)
    have hpm : OMA.S_erdos_132.pairMultiplicity A b ≤ 12 / 2 := by
      unfold OMA.S_erdos_132.pairMultiplicity
      exact Nat.div_le_div_right hle
    omega

end Erdos132N7Ext

open Erdos132N7Ext in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1.H3 := by
  intro A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR e0 e1 e2 e3 e4 e5 hQR t12 t13 t23 hA hcnt
  have hs : ∀ {x y : Pt}, (dist x y = a ∨ dist x y = b ∨ dist x y = c) →
      sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := by
    intro x y h
    rcases h with h | h | h
    · exact Or.inl (sd_of_dist h)
    · exact Or.inr (Or.inl (sd_of_dist h))
    · exact Or.inr (Or.inr (sd_of_dist h))
  have g : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
      sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := fun x hx y hy => hs (hQR x hx y hy)
  exact shape_tric A a b c ha hab hbc p0 p1 p2 p3 r1 r2 r3 hR (sd_of_dist e0) (sd_of_dist e1) (sd_of_dist e2) (sd_of_dist e3) (sd_of_dist e4) (sd_of_dist e5)
    (g p0 (by simp) r1 (by simp)) (g p1 (by simp) r1 (by simp)) (g p2 (by simp) r1 (by simp)) (g p3 (by simp) r1 (by simp)) (g p0 (by simp) r2 (by simp)) (g p1 (by simp) r2 (by simp)) (g p2 (by simp) r2 (by simp)) (g p3 (by simp) r2 (by simp)) (g p0 (by simp) r3 (by simp)) (g p1 (by simp) r3 (by simp)) (g p2 (by simp) r3 (by simp)) (g p3 (by simp) r3 (by simp))
    (hs t12) (hs t13) (hs t23) hA hcnt
