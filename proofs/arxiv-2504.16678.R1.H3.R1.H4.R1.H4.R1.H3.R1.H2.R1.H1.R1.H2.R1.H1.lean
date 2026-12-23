import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
The matrix form of the Hodge-Riemann inequality for 5 vectors in dimension 4.

-- Credit: @bigdegenenergy

The family has exactly one linear dependence a. All 4 by 4 minors are proportional to the entries
of a, and B is a multiple of the matrix a i * a j. The support of a has 3, 4 or 5 elements. In each
case the wall equations reduce the claim to an explicit quadratic form in 3 or 4 variables.
-/

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.S_arxiv_2504_16678

/-- The matrix with rows u (f i). -/
private def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of ξ at u (f i) in the basis u ∘ f (Cramer rule). -/
private noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- ξ lies in no hyperplane spanned by members of the family. -/
private def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- The matrix with rows u (g 0), u (g 1), u (g 2), ν. -/
private def wallRows {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![u (g 0), u (g 1), u (g 2), ν]

/-- The sign of the coordinate of η at row i of wallRows u g ν (Cramer rule). -/
private noncomputable def wallSign {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν η : Space 4)
    (i : Fin 4) : ℝ :=
  Real.sign (((wallRows u g ν).updateRow i η).det * (wallRows u g ν).det)

open Classical in
/-- The density at η of the product of the class (A, B) with the constant mass 1, on the hyperplane
orthogonal to ν, up to a positive factor. -/
private noncomputable def wallSum {ι : Type} [Fintype ι] (u : ι → Space 4) (ν η : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ g : Fin 3 → ι, if ∀ p, dot ν (u (g p)) = 0 then
    |(wallRows u g ν).det| *
      (A (g 0) (g 1) + wallSign u g ν η 0 * wallSign u g ν η 1 * B (g 0) (g 1)) else 0

/-- The product of the class (A, B) with the constant mass 1 is zero. -/
private def wallZero {ι : Type} [Fintype ι] (u : ι → Space 4) (A B : ι → ι → ℝ) : Prop :=
  ∀ ν : Space 4, ν ≠ 0 → ∀ η : Space 4, dot ν η = 0 →
    (∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 → η ∉ Submodule.span ℝ {u i, u j}) →
    wallSum u ν η A B = 0

/-- The Hodge value of the class (A, B). -/
private noncomputable def matHodge {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ f : Fin 4 → ι, |(rows u f).det| *
    ((A (f 0) (f 1) + vsign u ξ f 0 * vsign u ξ f 1 * B (f 0) (f 1)) *
      (A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * B (f 2) (f 3)))

lemma dot_comm' {n : ℕ} (a b : Space n) : dot a b = dot b a := by
  simp [dot, mul_comm]

/-- The linear functional dot ν. -/
private def dotL {n : ℕ} (ν : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun v := dot ν v
  map_add' v w := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma dot_self_pos {n : ℕ} {ν : Space n} (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.2 hj⟩

lemma det_wall_sum {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) (c : Fin 3 → ℝ)
    (p : Fin 3) :
    ((wallRows u g ν).updateRow p.castSucc (∑ q, c q • u (g q))).det =
      c p * (wallRows u g ν).det := by
  have h := Matrix.det_updateRow_sum (wallRows u g ν) p.castSucc (Fin.snoc c 0 : Fin 4 → ℝ)
  have e : ∑ k, (Fin.snoc c 0 : Fin 4 → ℝ) k • (wallRows u g ν) k = ∑ q, c q • u (g q) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
    rfl
  rw [e] at h
  rw [h, Fin.snoc_castSucc, smul_eq_mul]

/-! ### Quadratic forms -/

lemma psd3 (a b c p q r x y z : ℝ) (ha : 0 < a) (h2 : 0 < a * b - p ^ 2)
    (h3 : 0 ≤ a * b * c + 2 * p * q * r - a * r ^ 2 - b * q ^ 2 - c * p ^ 2) :
    0 ≤ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * p * x * y + 2 * q * x * z + 2 * r * y * z := by
  have key : a * (a * b - p ^ 2) *
      (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * p * x * y + 2 * q * x * z + 2 * r * y * z) =
      (a * b - p ^ 2) * (a * x + p * y + q * z) ^ 2 +
        ((a * b - p ^ 2) * y + (a * r - p * q) * z) ^ 2 +
        a * (a * b * c + 2 * p * q * r - a * r ^ 2 - b * q ^ 2 - c * p ^ 2) * z ^ 2 := by ring
  have hpos : 0 < a * (a * b - p ^ 2) := mul_pos ha h2
  refine (mul_nonneg_iff_of_pos_left hpos).1 ?_
  rw [key]
  have := mul_nonneg (mul_nonneg ha.le h3) (sq_nonneg z)
  have := mul_nonneg h2.le (sq_nonneg (a * x + p * y + q * z))
  positivity

lemma nonpos_of_pos_mul {s t : ℝ} (hs : 0 < s) (h : s * t ≤ 0) : t ≤ 0 := by
  by_contra hc
  exact absurd (mul_pos hs (not_le.1 hc)) (not_lt.2 h)

lemma quad4 (d0 d1 d2 d3 x0 x1 x2 x3 : ℝ) (h0 : 0 < d0) (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3)
    (h : (d1 + d2 + d3) * x0 + (d0 + d2 + d3) * x1 + (d0 + d1 + d3) * x2 +
      (d0 + d1 + d2) * x3 = 0) :
    (d2 + d3) * x0 * x1 + (d1 + d3) * x0 * x2 + (d1 + d2) * x0 * x3 + (d0 + d3) * x1 * x2 +
      (d0 + d2) * x1 * x3 + (d0 + d1) * x2 * x3 ≤ 0 := by
  have hp := psd3 ((d2 + d3) * (d0 + d2 + d3)) ((d1 + d3) * (d0 + d1 + d3))
    ((d1 + d2) * (d0 + d1 + d2)) ((d0*d3 + 2*d1*d2 + d1*d3 + d2*d3 + d3^2)/2)
    ((d0*d2 + d1*d2 + 2*d1*d3 + d2^2 + d2*d3)/2) ((d0*d1 + d1^2 + d1*d2 + d1*d3 + 2*d2*d3)/2)
    x1 x2 x3 (by positivity) (by
      have : (d2 + d3) * (d0 + d2 + d3) * ((d1 + d3) * (d0 + d1 + d3)) -
        ((d0*d3 + 2*d1*d2 + d1*d3 + d2*d3 + d3^2)/2) ^ 2 =
        (4*d0^2*d1*d2 + 4*d0^2*d1*d3 + 4*d0^2*d2*d3 + 3*d0^2*d3^2 + 4*d0*d1^2*d2 + 4*d0*d1^2*d3 +
          4*d0*d1*d2^2 + 12*d0*d1*d2*d3 + 10*d0*d1*d3^2 + 4*d0*d2^2*d3 + 10*d0*d2*d3^2 + 6*d0*d3^3 +
          4*d1^2*d2*d3 + 3*d1^2*d3^2 + 4*d1*d2^2*d3 + 10*d1*d2*d3^2 + 6*d1*d3^3 + 3*d2^2*d3^2 +
          6*d2*d3^3 + 3*d3^4)/4 := by ring
      rw [this]; positivity) (by
      have : (d2 + d3) * (d0 + d2 + d3) * ((d1 + d3) * (d0 + d1 + d3)) *
          ((d1 + d2) * (d0 + d1 + d2)) +
          2 * ((d0*d3 + 2*d1*d2 + d1*d3 + d2*d3 + d3^2)/2) *
            ((d0*d2 + d1*d2 + 2*d1*d3 + d2^2 + d2*d3)/2) *
            ((d0*d1 + d1^2 + d1*d2 + d1*d3 + 2*d2*d3)/2) -
          (d2 + d3) * (d0 + d2 + d3) * ((d0*d1 + d1^2 + d1*d2 + d1*d3 + 2*d2*d3)/2) ^ 2 -
          (d1 + d3) * (d0 + d1 + d3) * ((d0*d2 + d1*d2 + 2*d1*d3 + d2^2 + d2*d3)/2) ^ 2 -
          (d1 + d2) * (d0 + d1 + d2) * ((d0*d3 + 2*d1*d2 + d1*d3 + d2*d3 + d3^2)/2) ^ 2 =
        3*(d1 + d2 + d3)*(d0 + d1 + d2 + d3)*(d0^2*d1*d2 + d0^2*d1*d3 + d0^2*d2*d3 + d0*d1^2*d2 +
          d0*d1^2*d3 + d0*d1*d2^2 + d0*d1*d3^2 + d0*d2^2*d3 + d0*d2*d3^2 + d1^2*d2*d3 +
          d1*d2^2*d3 + d1*d2*d3^2)/4 := by ring
      rw [this]; positivity)
  have hs : 0 < d1 + d2 + d3 := by positivity
  refine nonpos_of_pos_mul hs ?_
  linear_combination ((d2 + d3) * x1 + (d1 + d3) * x2 + (d1 + d2) * x3) * h + hp

lemma quad3 (d0 d1 d2 x0 x1 x2 : ℝ) (h0 : 0 < d0) (h1 : 0 < d1) (h2 : 0 < d2)
    (h : (d1 + d2) * x0 + (d0 + d2) * x1 + (d0 + d1) * x2 = 0) :
    d0 * x1 * x2 + d1 * x0 * x2 + d2 * x0 * x1 ≤ 0 := by
  have hs : 0 < d1 + d2 := by positivity
  have hp : 0 ≤ d0 * d2 * x1 ^ 2 + d0 * d1 * x2 ^ 2 + (d2 * x1 + d1 * x2) ^ 2 := by positivity
  refine nonpos_of_pos_mul hs ?_
  linear_combination (d1 * x2 + d2 * x1) * h + hp

/-- The inequality for a support of 3 elements. -/
lemma final3 (d0 d1 d2 w g a0 a1 a2 b0 b1 b2 : ℝ) (h0 : 0 < d0) (h1 : 0 < d1) (h2 : 0 < d2)
    (e0 : a0 + b0 + g = 0) (e1 : a1 + b1 + g = 0) (e2 : a2 + b2 + g = 0)
    (ea : w + d0 * (a1 + a2) + d1 * (a0 + a2) + d2 * (a0 + a1) = 0)
    (eb : w + d0 * (b1 + b2) + d1 * (b0 + b2) + d2 * (b0 + b1) = 0) :
    0 ≤ w * g + d0 * (a1 * b2 + b1 * a2) + d1 * (a0 * b2 + b0 * a2) +
      d2 * (a0 * b1 + b0 * a1) := by
  obtain rfl : b0 = -g - a0 := by linarith
  obtain rfl : b1 = -g - a1 := by linarith
  obtain rfl : b2 = -g - a2 := by linarith
  have hw : w = g * (d0 + d1 + d2) := by linarith
  subst hw
  have q := quad3 d0 d1 d2 (a0 + g / 2) (a1 + g / 2) (a2 + g / 2) h0 h1 h2 (by linarith)
  have hg : 0 ≤ g ^ 2 * (d0 + d1 + d2) := by positivity
  nlinarith [q, hg, mul_comm g (g * (d0 + d1 + d2) + d0 * (a1 + a2) + d1 * (a0 + a2) + d2 * (a0 + a1)),
    congrArg (fun t => g * t) ea]

lemma sign_mul' (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
    norm_num

lemma mul_sign (a : ℝ) : a * Real.sign a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, abs_of_neg ha]; ring
  · simp
  · rw [Real.sign_of_pos ha, abs_of_pos ha]; ring

lemma sign_three (z0 z1 z2 : ℝ) (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    Real.sign (z1 - z0) * Real.sign (z2 - z0) + Real.sign (z0 - z1) * Real.sign (z2 - z1) +
      Real.sign (z0 - z2) * Real.sign (z1 - z2) = 1 := by
  have hp : ∀ a b : ℝ, a < b → Real.sign (b - a) = 1 := fun a b h =>
    Real.sign_of_pos (sub_pos.2 h)
  have hn : ∀ a b : ℝ, a < b → Real.sign (a - b) = -1 := fun a b h =>
    Real.sign_of_neg (sub_neg.2 h)
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h02 with b | b <;>
    rcases lt_or_gt_of_ne h12 with c | c <;>
    first
      | (exfalso; linarith)
      | (rw [hp _ _ a, hn _ _ a, hp _ _ b, hn _ _ b, hp _ _ c, hn _ _ c]; norm_num)

/-- The sign of the coordinate at p of the point with coordinates y, in the basis that omits m. -/
private noncomputable def sg (a y : Fin 5 → ℝ) (m p : Fin 5) : ℝ :=
  Real.sign (y p - a p * (y m / a m))

lemma sign_planar (a y : Fin 5 → ℝ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h01 : y 0 / a 0 ≠ y 1 / a 1) (h02 : y 0 / a 0 ≠ y 2 / a 2) (h12 : y 1 / a 1 ≠ y 2 / a 2) :
    |a 0| * (sg a y 0 1 * sg a y 0 2 * (a 1 * a 2)) + |a 1| * (sg a y 1 0 * sg a y 1 2 * (a 0 * a 2)) +
      |a 2| * (sg a y 2 0 * sg a y 2 1 * (a 0 * a 1)) = |a 0| * |a 1| * |a 2| := by
  have e : ∀ m p, a p ≠ 0 → sg a y m p = Real.sign (a p) * Real.sign (y p / a p - y m / a m) := by
    intro m p hp
    unfold sg
    rw [← sign_mul']
    congr 1
    field_simp
  rw [e 0 1 h1, e 0 2 h2, e 1 0 h0, e 1 2 h2, e 2 0 h0, e 2 1 h1]
  have s := sign_three _ _ _ h01 h02 h12
  have m0 := mul_sign (a 0)
  have m1 := mul_sign (a 1)
  have m2 := mul_sign (a 2)
  generalize Real.sign (y 1 / a 1 - y 0 / a 0) = s10 at *
  generalize Real.sign (y 2 / a 2 - y 0 / a 0) = s20 at *
  generalize Real.sign (y 0 / a 0 - y 1 / a 1) = s01 at *
  generalize Real.sign (y 2 / a 2 - y 1 / a 1) = s21 at *
  generalize Real.sign (y 0 / a 0 - y 2 / a 2) = s02 at *
  generalize Real.sign (y 1 / a 1 - y 2 / a 2) = s12 at *
  have r : |a 0| * |a 1| * |a 2| * (s10 * s20 + s01 * s21 + s02 * s12) = |a 0| * |a 1| * |a 2| := by
    rw [s, mul_one]
  rw [← r]
  calc _ = |a 0| * ((a 1 * Real.sign (a 1)) * (a 2 * Real.sign (a 2)) * (s10 * s20)) +
        |a 1| * ((a 0 * Real.sign (a 0)) * (a 2 * Real.sign (a 2)) * (s01 * s21)) +
        |a 2| * ((a 0 * Real.sign (a 0)) * (a 1 * Real.sign (a 1)) * (s02 * s12)) := by ring
    _ = _ := by rw [m0, m1, m2]; ring

/-! ### Finite sums -/

lemma sum_fun3 {κ : Type} [Fintype κ] [DecidableEq κ] (F : (Fin 3 → κ) → ℝ) :
    ∑ f, F f = ∑ i, ∑ j, ∑ k, F ![i, j, k] := by
  let e : (Fin 3 → κ) ≃ κ × κ × κ :=
    { toFun := fun h => (h 0, h 1, h 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun h => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sum_fun4 {κ : Type} [Fintype κ] [DecidableEq κ] (F : (Fin 4 → κ) → ℝ) :
    ∑ f, F f = ∑ i, ∑ j, ∑ k, ∑ l, F ![i, j, k, l] := by
  let e : (Fin 4 → κ) ≃ κ × κ × κ × κ :=
    { toFun := fun h => (h 0, h 1, h 2, h 3)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun h => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

lemma comb4 (G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (Δ : Fin 5 → ℝ) (s : Fin 5 → Fin 5 → ℝ)
    (A B : Fin 5 → Fin 5 → ℝ) (U : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hU : ∀ m i j, U m i j = A i j + A j i + s m i * s m j * (B i j + B j i))
    (h1 : ∀ i k l, G i i k l = 0) (h2 : ∀ i j l, G i j i l = 0) (h3 : ∀ i j k, G i j k i = 0)
    (h4 : ∀ i j l, G i j j l = 0) (h5 : ∀ i j k, G i j k j = 0) (h6 : ∀ i j k, G i j k k = 0)
    (hG : ∀ i j k l m, [i, j, k, l, m].Nodup → G i j k l =
      Δ m * ((A i j + s m i * s m j * B i j) * (A k l + s m k * s m l * B k l))) :
    ∑ i, ∑ j, ∑ k, ∑ l, G i j k l = 2 * (Δ 0 * (U 0 1 2 * U 0 3 4 + U 0 1 3 * U 0 2 4 + U 0 1 4 * U 0 2 3) +
      Δ 1 * (U 1 0 2 * U 1 3 4 + U 1 0 3 * U 1 2 4 + U 1 0 4 * U 1 2 3) +
      Δ 2 * (U 2 0 1 * U 2 3 4 + U 2 0 3 * U 2 1 4 + U 2 0 4 * U 2 1 3) +
      Δ 3 * (U 3 0 1 * U 3 2 4 + U 3 0 2 * U 3 1 4 + U 3 0 4 * U 3 1 2) +
      Δ 4 * (U 4 0 1 * U 4 2 3 + U 4 0 2 * U 4 1 3 + U 4 0 3 * U 4 1 2)) := by
  simp only [Fin.sum_univ_five, h1, h2, h3, h4, h5, h6, zero_add, add_zero]
  simp only [hG 0 1 2 3 4 (by decide), hG 0 1 2 4 3 (by decide), hG 0 1 3 2 4 (by decide), hG 0 1 3 4 2 (by decide), hG 0 1 4 2 3 (by decide), hG 0 1 4 3 2 (by decide), hG 0 2 1 3 4 (by decide), hG 0 2 1 4 3 (by decide), hG 0 2 3 1 4 (by decide), hG 0 2 3 4 1 (by decide), hG 0 2 4 1 3 (by decide), hG 0 2 4 3 1 (by decide), hG 0 3 1 2 4 (by decide), hG 0 3 1 4 2 (by decide), hG 0 3 2 1 4 (by decide), hG 0 3 2 4 1 (by decide), hG 0 3 4 1 2 (by decide), hG 0 3 4 2 1 (by decide), hG 0 4 1 2 3 (by decide), hG 0 4 1 3 2 (by decide), hG 0 4 2 1 3 (by decide), hG 0 4 2 3 1 (by decide), hG 0 4 3 1 2 (by decide), hG 0 4 3 2 1 (by decide), hG 1 0 2 3 4 (by decide), hG 1 0 2 4 3 (by decide), hG 1 0 3 2 4 (by decide), hG 1 0 3 4 2 (by decide), hG 1 0 4 2 3 (by decide), hG 1 0 4 3 2 (by decide), hG 1 2 0 3 4 (by decide), hG 1 2 0 4 3 (by decide), hG 1 2 3 0 4 (by decide), hG 1 2 3 4 0 (by decide), hG 1 2 4 0 3 (by decide), hG 1 2 4 3 0 (by decide), hG 1 3 0 2 4 (by decide), hG 1 3 0 4 2 (by decide), hG 1 3 2 0 4 (by decide), hG 1 3 2 4 0 (by decide), hG 1 3 4 0 2 (by decide), hG 1 3 4 2 0 (by decide), hG 1 4 0 2 3 (by decide), hG 1 4 0 3 2 (by decide), hG 1 4 2 0 3 (by decide), hG 1 4 2 3 0 (by decide), hG 1 4 3 0 2 (by decide), hG 1 4 3 2 0 (by decide), hG 2 0 1 3 4 (by decide), hG 2 0 1 4 3 (by decide), hG 2 0 3 1 4 (by decide), hG 2 0 3 4 1 (by decide), hG 2 0 4 1 3 (by decide), hG 2 0 4 3 1 (by decide), hG 2 1 0 3 4 (by decide), hG 2 1 0 4 3 (by decide), hG 2 1 3 0 4 (by decide), hG 2 1 3 4 0 (by decide), hG 2 1 4 0 3 (by decide), hG 2 1 4 3 0 (by decide), hG 2 3 0 1 4 (by decide), hG 2 3 0 4 1 (by decide), hG 2 3 1 0 4 (by decide), hG 2 3 1 4 0 (by decide), hG 2 3 4 0 1 (by decide), hG 2 3 4 1 0 (by decide), hG 2 4 0 1 3 (by decide), hG 2 4 0 3 1 (by decide), hG 2 4 1 0 3 (by decide), hG 2 4 1 3 0 (by decide), hG 2 4 3 0 1 (by decide), hG 2 4 3 1 0 (by decide), hG 3 0 1 2 4 (by decide), hG 3 0 1 4 2 (by decide), hG 3 0 2 1 4 (by decide), hG 3 0 2 4 1 (by decide), hG 3 0 4 1 2 (by decide), hG 3 0 4 2 1 (by decide), hG 3 1 0 2 4 (by decide), hG 3 1 0 4 2 (by decide), hG 3 1 2 0 4 (by decide), hG 3 1 2 4 0 (by decide), hG 3 1 4 0 2 (by decide), hG 3 1 4 2 0 (by decide), hG 3 2 0 1 4 (by decide), hG 3 2 0 4 1 (by decide), hG 3 2 1 0 4 (by decide), hG 3 2 1 4 0 (by decide), hG 3 2 4 0 1 (by decide), hG 3 2 4 1 0 (by decide), hG 3 4 0 1 2 (by decide), hG 3 4 0 2 1 (by decide), hG 3 4 1 0 2 (by decide), hG 3 4 1 2 0 (by decide), hG 3 4 2 0 1 (by decide), hG 3 4 2 1 0 (by decide), hG 4 0 1 2 3 (by decide), hG 4 0 1 3 2 (by decide), hG 4 0 2 1 3 (by decide), hG 4 0 2 3 1 (by decide), hG 4 0 3 1 2 (by decide), hG 4 0 3 2 1 (by decide), hG 4 1 0 2 3 (by decide), hG 4 1 0 3 2 (by decide), hG 4 1 2 0 3 (by decide), hG 4 1 2 3 0 (by decide), hG 4 1 3 0 2 (by decide), hG 4 1 3 2 0 (by decide), hG 4 2 0 1 3 (by decide), hG 4 2 0 3 1 (by decide), hG 4 2 1 0 3 (by decide), hG 4 2 1 3 0 (by decide), hG 4 2 3 0 1 (by decide), hG 4 2 3 1 0 (by decide), hG 4 3 0 1 2 (by decide), hG 4 3 0 2 1 (by decide), hG 4 3 1 0 2 (by decide), hG 4 3 1 2 0 (by decide), hG 4 3 2 0 1 (by decide), hG 4 3 2 1 0 (by decide)]
  simp only [hU]
  ring

lemma comb34 (G : Fin 4 → Fin 4 → Fin 4 → ℝ) (Δ : Fin 4 → ℝ) (s : Fin 4 → Fin 4 → ℝ)
    (A B : Fin 4 → Fin 4 → ℝ) (U : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hU : ∀ m i j, U m i j = A i j + A j i + s m i * s m j * (B i j + B j i))
    (h1 : ∀ i k, G i i k = 0) (h2 : ∀ i j, G i j i = 0) (h3 : ∀ i j, G i j j = 0)
    (hG : ∀ i j k m, [i, j, k, m].Nodup → G i j k =
      Δ m * (A i j + s m i * s m j * B i j)) :
    ∑ i, ∑ j, ∑ k, G i j k = Δ 0 * (U 0 1 2 + U 0 1 3 + U 0 2 3) + Δ 1 * (U 1 0 2 + U 1 0 3 + U 1 2 3) + Δ 2 * (U 2 0 1 + U 2 0 3 + U 2 1 3) + Δ 3 * (U 3 0 1 + U 3 0 2 + U 3 1 2) := by
  simp only [Fin.sum_univ_four, h1, h2, h3, zero_add, add_zero]
  simp only [hG 0 1 2 3 (by decide), hG 0 1 3 2 (by decide), hG 0 2 1 3 (by decide), hG 0 2 3 1 (by decide), hG 0 3 1 2 (by decide), hG 0 3 2 1 (by decide), hG 1 0 2 3 (by decide), hG 1 0 3 2 (by decide), hG 1 2 0 3 (by decide), hG 1 2 3 0 (by decide), hG 1 3 0 2 (by decide), hG 1 3 2 0 (by decide), hG 2 0 1 3 (by decide), hG 2 0 3 1 (by decide), hG 2 1 0 3 (by decide), hG 2 1 3 0 (by decide), hG 2 3 0 1 (by decide), hG 2 3 1 0 (by decide), hG 3 0 1 2 (by decide), hG 3 0 2 1 (by decide), hG 3 1 0 2 (by decide), hG 3 1 2 0 (by decide), hG 3 2 0 1 (by decide), hG 3 2 1 0 (by decide)]
  simp only [hU]
  ring

lemma comb3 (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (Δ : ℝ) (s : Fin 3 → ℝ) (A B : Fin 3 → Fin 3 → ℝ)
    (h1 : ∀ i k, G i i k = 0) (h2 : ∀ i j, G i j i = 0) (h3 : ∀ i j, G i j j = 0)
    (hG : ∀ i j k, [i, j, k].Nodup → G i j k = Δ * (A i j + s i * s j * B i j)) :
    ∑ i, ∑ j, ∑ k, G i j k = Δ * ((A 0 1 + A 1 0 + s 0 * s 1 * (B 0 1 + B 1 0)) +
      (A 0 2 + A 2 0 + s 0 * s 2 * (B 0 2 + B 2 0)) +
      (A 1 2 + A 2 1 + s 1 * s 2 * (B 1 2 + B 2 1))) := by
  simp only [Fin.sum_univ_three, h1, h2, h3, zero_add, add_zero]
  simp only [hG 0 1 2 (by decide), hG 0 2 1 (by decide), hG 1 0 2 (by decide), hG 1 2 0 (by decide), hG 2 0 1 (by decide), hG 2 1 0 (by decide)]
  ring

lemma sum_wall {r : ℕ} (φ : Fin r → Fin 5) (hφ : Function.Injective φ) (W : (Fin 3 → Fin 5) → ℝ)
    (h0 : ∀ g : Fin 3 → Fin 5, (∃ p, g p ∉ Set.range φ) → W g = 0) :
    ∑ g, W g = ∑ h : Fin 3 → Fin r, W (φ ∘ h) := by
  symm
  refine Fintype.sum_of_injective (fun h : Fin 3 → Fin r => φ ∘ h) hφ.comp_left _ _ ?_ fun _ => rfl
  intro g hg
  refine h0 g ?_
  by_contra hc
  push Not at hc
  choose h hh using hc
  exact hg ⟨h, funext hh⟩

lemma sum_five (i j k l m : Fin 5) (nd : [i, j, k, l, m].Nodup) {M : Type} [AddCommMonoid M]
    (F : Fin 5 → M) : ∑ x, F x = F i + F j + F k + F l + F m := by
  have hinj : Function.Injective ![i, j, k, l, m] := by
    have := List.nodup_ofFn.1 (show (List.ofFn ![i, j, k, l, m]).Nodup by simpa [List.ofFn_succ] using nd)
    exact this
  have hs := (Finite.injective_iff_surjective.1 hinj)
  rw [← (Equiv.ofBijective _ ⟨hinj, hs⟩).sum_comp, Fin.sum_univ_five]
  rfl

/-! ### Minors of a family with one dependence -/

lemma det_rep {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) (p q : Fin n) (h : p ≠ q)
    (e : f p = f q) : (rows u f).det = 0 :=
  Matrix.det_zero_of_row_eq h (by show u (f p) = u (f q); rw [e])

lemma inj_miss {i j k l m : Fin 5} (nd : [i, j, k, l, m].Nodup) :
    Function.Injective ![i, j, k, l] ∧ ∀ p, ![i, j, k, l] p ≠ m := by
  have h1 : (List.ofFn ![i, j, k, l] ++ [m]).Nodup := by simpa [List.ofFn_succ] using nd
  rw [List.nodup_append] at h1
  refine ⟨List.nodup_ofFn.1 h1.1, fun p => ?_⟩
  exact h1.2.2 _ ((List.mem_ofFn' _ _).2 ⟨p, rfl⟩) _ (by simp)

lemma surj_miss (f : Fin 4 → Fin 5) (hf : Function.Injective f) (m : Fin 5) (hm : ∀ p, f p ≠ m)
    (x : Fin 5) (hx : x ≠ m) : ∃ q, f q = x := by
  have h : Finset.univ.image f = Finset.univ.erase m := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_erase.2 ⟨hm p, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ hf]; simp
  have : x ∈ Finset.univ.image f := by rw [h]; simp [hx]
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 this
  exact ⟨q, hq⟩

lemma abs_det_perm (u : Fin 5 → Space 4) (f f' : Fin 4 → Fin 5) (hf : Function.Injective f)
    (hf' : Function.Injective f') (m : Fin 5) (hm : ∀ p, f p ≠ m) (hm' : ∀ p, f' p ≠ m) :
    |(rows u f').det| = |(rows u f).det| := by
  choose σ hσ using fun p => surj_miss f hf m hm (f' p) (hm' p)
  have hσi : Function.Injective σ := fun p q h => hf' (by rw [← hσ p, ← hσ q, h])
  have e : rows u f' = (rows u f).submatrix (Equiv.ofBijective σ
      (Finite.injective_iff_bijective.1 hσi)) id := by
    ext p q
    simp [rows, hσ]
  rw [e, Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective σ
    (Finite.injective_iff_bijective.1 hσi))) with h | h <;> rw [h] <;> simp

lemma abs_det (u : Fin 5 → Space 4) (a : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0)
    (f : Fin 4 → Fin 5) (hf : Function.Injective f) (m : Fin 5) (hm : ∀ p, f p ≠ m) :
    |a 0| * |(rows u f).det| = |a m| * |(rows u Fin.succ).det| := by
  by_cases h0 : m = 0
  · subst h0
    rw [abs_det_perm u Fin.succ f (Fin.succ_injective 4) hf 0 (fun p => Fin.succ_ne_zero p) hm]
  obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 h0
  have hinj : Function.Injective (Function.update (Fin.succ : Fin 4 → Fin 5) p 0) := by
    intro x y h
    by_cases hx : x = p <;> by_cases hy : y = p
    · rw [hx, hy]
    · rw [hx, Function.update_self, Function.update_of_ne hy] at h
      exact absurd h.symm (Fin.succ_ne_zero y)
    · rw [hy, Function.update_self, Function.update_of_ne hx] at h
      exact absurd h (Fin.succ_ne_zero x)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy] at h
      exact Fin.succ_injective 4 h
  have hmiss : ∀ q, Function.update (Fin.succ : Fin 4 → Fin 5) p 0 q ≠ p.succ := by
    intro q
    by_cases hq : q = p
    · rw [hq, Function.update_self]; exact (Fin.succ_ne_zero p).symm
    · rw [Function.update_of_ne hq]; exact fun h => hq (Fin.succ_injective 4 h)
  rw [abs_det_perm u _ f hinj hf p.succ hmiss hm]
  have e : rows u (Function.update (Fin.succ : Fin 4 → Fin 5) p 0) =
      (rows u Fin.succ).updateRow p (u 0) := by
    ext q r
    by_cases hq : q = p
    · subst hq; simp [rows]
    · simp [rows, hq]
  have h1 := Matrix.det_updateRow_sum (rows u Fin.succ) p (fun q => a q.succ)
  have h2 : ∑ q, a q.succ • rows u Fin.succ q = (-a 0) • u 0 := by
    rw [Fin.sum_univ_succ] at ha
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right ha
  rw [h2, Matrix.det_updateRow_smul] at h1
  rw [e, ← abs_mul, ← abs_mul]
  rw [show a p.succ * (rows u Fin.succ).det = -(a 0 * ((rows u Fin.succ).updateRow p (u 0)).det) by
    simp only [smul_eq_mul] at h1; linarith, abs_neg]

lemma coords (u : Fin 5 → Space 4) (a y : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0)
    (f : Fin 4 → Fin 5) (hf : Function.Injective f) (m : Fin 5) (hm : ∀ p, f p ≠ m)
    (ham : a m ≠ 0) :
    ∑ i, y i • u i = ∑ p, (y (f p) - a (f p) * (y m / a m)) • u (f p) := by
  have h1 : ∑ i, y i • u i = ∑ i, (y i - a i * (y m / a m)) • u i := by
    have : ∑ i, (a i * (y m / a m)) • u i = 0 := by
      have := congrArg (fun v => (y m / a m) • v) ha
      simp only [smul_zero, Finset.smul_sum, smul_smul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [this, sub_zero]
  rw [h1]
  symm
  refine Fintype.sum_of_injective f hf _ _ ?_ fun _ => rfl
  intro i hi
  have him : i = m := by
    by_contra h
    exact hi (surj_miss f hf m hm i h)
  subst him
  rw [show y i - a i * (y i / a i) = 0 by field_simp; ring, zero_smul]

lemma sign_sq (c D : ℝ) (hD : D ≠ 0) : Real.sign (c * D * D) = Real.sign c := by
  rw [mul_assoc, sign_mul', Real.sign_of_pos (mul_self_pos.2 hD), mul_one]

lemma vsign_eq (u : Fin 5 → Space 4) (a y : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0)
    (f : Fin 4 → Fin 5) (hf : Function.Injective f) (m : Fin 5) (hm : ∀ p, f p ≠ m)
    (ham : a m ≠ 0) (hD : (rows u f).det ≠ 0) (p : Fin 4) :
    vsign u (∑ i, y i • u i) f p = sg a y m (f p) := by
  unfold vsign sg
  have h := Matrix.det_updateRow_sum (rows u f) p (fun q => y (f q) - a (f q) * (y m / a m))
  have e : ∑ q, (y (f q) - a (f q) * (y m / a m)) • rows u f q = ∑ i, y i • u i :=
    (coords u a y ha f hf m hm ham).symm
  rw [e] at h
  rw [h, smul_eq_mul, sign_sq _ _ hD]

/-! ### The Hodge value of a family with one dependence -/

/-- The value of the class at the pair (i, j) in the basis that omits m. -/
private noncomputable def UU (a y : Fin 5 → ℝ) (A B : Fin 5 → Fin 5 → ℝ) (m i j : Fin 5) : ℝ :=
  A i j + A j i + sg a y m i * sg a y m j * (B i j + B j i)

lemma hodge_five (u : Fin 5 → Space 4) (a y : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0) (h0 : a 0 ≠ 0)
    (A B : Fin 5 → Fin 5 → ℝ) (Δ : Fin 5 → ℝ)
    (hΔ : ∀ m, Δ m = |a m| * (|(rows u Fin.succ).det| / |a 0|)) (U : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hU : U = UU a y A B) :
    matHodge u (∑ i, y i • u i) A B = 2 * (Δ 0 * (U 0 1 2 * U 0 3 4 + U 0 1 3 * U 0 2 4 + U 0 1 4 * U 0 2 3) +
      Δ 1 * (U 1 0 2 * U 1 3 4 + U 1 0 3 * U 1 2 4 + U 1 0 4 * U 1 2 3) +
      Δ 2 * (U 2 0 1 * U 2 3 4 + U 2 0 3 * U 2 1 4 + U 2 0 4 * U 2 1 3) +
      Δ 3 * (U 3 0 1 * U 3 2 4 + U 3 0 2 * U 3 1 4 + U 3 0 4 * U 3 1 2) +
      Δ 4 * (U 4 0 1 * U 4 2 3 + U 4 0 2 * U 4 1 3 + U 4 0 3 * U 4 1 2)) := by
  have hz : ∀ (f : Fin 4 → Fin 5) (p q : Fin 4) (t : ℝ), p ≠ q → f p = f q →
      |(rows u f).det| * t = 0 := fun f p q t h e => by
    rw [det_rep u f p q h e, abs_zero, zero_mul]
  unfold matHodge
  rw [sum_fun4]
  refine comb4 _ Δ (sg a y) A B U (fun m i j => by rw [hU]; rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i k l => hz _ 0 1 _ (by decide) rfl
  · exact fun i k l => hz _ 0 2 _ (by decide) rfl
  · exact fun i k l => hz _ 0 3 _ (by decide) rfl
  · exact fun i k l => hz _ 1 2 _ (by decide) rfl
  · exact fun i k l => hz _ 1 3 _ (by decide) rfl
  · exact fun i k l => hz _ 2 3 _ (by decide) rfl
  · intro i j k l m nd
    obtain ⟨hf, hm⟩ := inj_miss nd
    have hd : |(rows u ![i, j, k, l]).det| = Δ m := by
      have := abs_det u a ha _ hf m hm
      rw [hΔ, ← mul_div_assoc, ← this]
      field_simp
    rw [hd]
    by_cases hD : (rows u ![i, j, k, l]).det = 0
    · rw [← hd, hD, abs_zero, zero_mul, zero_mul]
    have ham : a m ≠ 0 := by
      intro h
      rw [hΔ, h, abs_zero, zero_mul] at hd
      exact hD (abs_eq_zero.1 hd)
    simp only [vsign_eq u a y ha _ hf m hm ham hD]
    rfl

/-! ### Wall equations -/

lemma wall_det {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (w : ι) (ν : Space 4) (hν : ν ≠ 0)
    (hg : ∀ p, dot ν (u (g p)) = 0) :
    (wallRows u g ν).det * dot ν (u w) = (rows u ![g 0, g 1, g 2, w]).det * dot ν ν := by
  have e1 : ∀ v, (wallRows u g ν).updateRow 3 v = Matrix.of ![u (g 0), u (g 1), u (g 2), v] := by
    intro v
    ext p q
    fin_cases p <;> simp [wallRows, Matrix.updateRow_apply]
  have h0 : ((wallRows u g ν).updateRow 3 (dot ν (u w) • ν + (-dot ν ν) • u w)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨ν, hν, ?_⟩
    rw [e1]
    have hx : dot ν (dot ν (u w) • ν + (-dot ν ν) • u w) = 0 := by
      have := map_add (dotL ν) (dot ν (u w) • ν) ((-dot ν ν) • u w)
      rw [map_smul, map_smul] at this
      refine this.trans ?_
      change dot ν (u w) * dot ν ν + -dot ν ν * dot ν (u w) = 0
      ring
    funext p
    fin_cases p
    · exact (dot_comm' _ _).trans (hg 0)
    · exact (dot_comm' _ _).trans (hg 1)
    · exact (dot_comm' _ _).trans (hg 2)
    · exact (dot_comm' _ _).trans hx
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, e1, e1] at h0
  have h1 : (Matrix.of ![u (g 0), u (g 1), u (g 2), u w] : Matrix (Fin 4) (Fin 4) ℝ) =
      rows u ![g 0, g 1, g 2, w] := by
    ext p q
    fin_cases p <;> rfl
  rw [h1] at h0
  change dot ν (u w) * (wallRows u g ν).det + _ = 0 at h0
  linear_combination h0

lemma wall_term (u : Fin 5 → Space 4) (a y : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0) (h0 : a 0 ≠ 0)
    (A B : Fin 5 → Fin 5 → ℝ) (δ : ℝ) (hδ : δ = |(rows u Fin.succ).det| / |a 0|)
    (g : Fin 3 → Fin 5) (n w : Fin 5) (nd : [g 0, g 1, g 2, w, n].Nodup) (ν : Space 4) (hν : ν ≠ 0)
    (hg : ∀ p, dot ν (u (g p)) = 0) (hw : dot ν (u w) ≠ 0) (hη : dot ν (∑ i, y i • u i) = 0) :
    |(wallRows u g ν).det| * (A (g 0) (g 1) + wallSign u g ν (∑ i, y i • u i) 0 *
        wallSign u g ν (∑ i, y i • u i) 1 * B (g 0) (g 1)) =
      dot ν ν / |dot ν (u w)| * δ * (|a n| * (A (g 0) (g 1) + sg a y n (g 0) * sg a y n (g 1) *
        B (g 0) (g 1))) := by
  obtain ⟨hf, hm⟩ := inj_miss nd
  have hp := dot_self_pos hν
  have hd : |(wallRows u g ν).det| = dot ν ν / |dot ν (u w)| * δ * |a n| := by
    have h1 := congrArg abs (wall_det u g w ν hν hg)
    rw [abs_mul, abs_mul, abs_of_pos hp] at h1
    have h2 := abs_det u a ha _ hf n hm
    have h3 : |a 0| ≠ 0 := abs_ne_zero.2 h0
    have h4 : |dot ν (u w)| ≠ 0 := abs_ne_zero.2 hw
    rw [hδ]
    field_simp
    calc _ = |a 0| * (|(wallRows u g ν).det| * |dot ν (u w)|) := by ring
      _ = dot ν ν * (|a 0| * |(rows u ![g 0, g 1, g 2, w]).det|) := by rw [h1]; ring
      _ = _ := by rw [h2]; ring
  by_cases hD : (wallRows u g ν).det = 0
  · rw [← mul_assoc, ← hd, hD, abs_zero, zero_mul, zero_mul]
  have ham : a n ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at hd
    exact hD (abs_eq_zero.1 hd)
  have hc := coords u a y ha _ hf n hm ham
  rw [Fin.sum_univ_four] at hc
  change _ = (y (g 0) - a (g 0) * (y n / a n)) • u (g 0) + (y (g 1) - a (g 1) * (y n / a n)) • u (g 1) +
    (y (g 2) - a (g 2) * (y n / a n)) • u (g 2) + (y w - a w * (y n / a n)) • u w at hc
  have hcw : y w - a w * (y n / a n) = 0 := by
    have h := congrArg (dotL ν) hc
    simp only [map_add, map_smul, smul_eq_mul] at h
    change dot ν _ = _ * dot ν (u (g 0)) + _ * dot ν (u (g 1)) + _ * dot ν (u (g 2)) +
      _ * dot ν (u w) at h
    rw [hη, hg, hg, hg] at h
    simp only [mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hw
  rw [hcw, zero_smul, add_zero] at hc
  have hs : ∀ p : Fin 3, wallSign u g ν (∑ i, y i • u i) p.castSucc = sg a y n (g p) := by
    intro p
    unfold wallSign sg
    have h := det_wall_sum u g ν (fun q => y (g q) - a (g q) * (y n / a n)) p
    rw [Fin.sum_univ_three, ← hc] at h
    rw [h, sign_sq _ _ hD]
  have s0 : wallSign u g ν (∑ i, y i • u i) 0 = sg a y n (g 0) := hs 0
  have s1 : wallSign u g ν (∑ i, y i • u i) 1 = sg a y n (g 1) := hs 1
  rw [s0, s1, hd]
  ring

lemma exists_normal (u : Fin 5 → Space 4) (f : Fin 4 → Fin 5) (hD : (rows u f).det ≠ 0) :
    ∃ ν : Space 4, dot ν (u (f 0)) = 0 ∧ dot ν (u (f 1)) = 0 ∧ dot ν (u (f 2)) = 0 ∧
      dot ν (u (f 3)) = 1 := by
  have hu : IsUnit (rows u f).det := isUnit_iff_ne_zero.2 hD
  have h : (rows u f).mulVec ((rows u f)⁻¹.mulVec (Pi.single 3 1)) = Pi.single 3 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hp : ∀ p, dot ((rows u f)⁻¹.mulVec (Pi.single 3 1)) (u (f p)) =
      (Pi.single 3 1 : Fin 4 → ℝ) p := fun p => by
    exact (dot_comm' _ _).trans (congrFun h p)
  exact ⟨_, by rw [hp]; simp, by rw [hp]; simp, by rw [hp]; simp, by rw [hp]; simp⟩

lemma not_mem_pair (u : Fin 5 → Space 4) (a y : Fin 5 → ℝ)
    (hdep : ∀ c : Fin 5 → ℝ, ∑ i, c i • u i = 0 → ∃ t, ∀ i, c i = t * a i) (p q : Fin 5)
    (h : ∀ t, ∃ z, z ≠ p ∧ z ≠ q ∧ y z ≠ t * a z) :
    ∑ i, y i • u i ∉ Submodule.span ℝ {u p, u q} := by
  intro hm
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.1 hm
  obtain ⟨t, ht⟩ := hdep (fun i => y i - (if i = p then r else 0) - (if i = q then s else 0)) (by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← hrs]; abel)
  obtain ⟨z, h1, h2, h3⟩ := h t
  have := ht z
  simp only [if_neg h1, if_neg h2, sub_zero] at this
  exact h3 this

lemma dot_rel (u : Fin 5 → Space 4) (a : Fin 5 → ℝ) (ν : Space 4) :
    dot ν (∑ i, a i • u i) = ∑ i, a i * dot ν (u i) := by
  have := map_sum (dotL ν) (fun i => a i • u i) Finset.univ
  simp only [map_smul, smul_eq_mul] at this
  exact this

/-- The wall that contains exactly the three vectors i, j, k. -/
lemma wall_three (u : Fin 5 → Space 4) (a : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0) (h0 : a 0 ≠ 0)
    (hdep : ∀ c : Fin 5 → ℝ, ∑ i, c i • u i = 0 → ∃ t, ∀ i, c i = t * a i)
    (hD : (rows u Fin.succ).det ≠ 0) (A B : Fin 5 → Fin 5 → ℝ) (hz : wallZero u A B)
    (i j k w n : Fin 5) (nd : [i, j, k, w, n].Nodup) (haw : a w ≠ 0) (han : a n ≠ 0) :
    (A i j + A j i) + (A i k + A k i) + (A j k + A k j) = 0 ∧ B i j + B j i = 0 ∧
      B i k + B k i = 0 ∧ B j k + B k j = 0 := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |(rows u Fin.succ).det| / |a 0| := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (abs_pos.2 hD) (abs_pos.2 h0)
  obtain ⟨hf, hm⟩ := inj_miss nd
  have hDf : (rows u ![i, j, k, w]).det ≠ 0 := by
    intro h
    have := abs_det u a ha _ hf n hm
    rw [h, abs_zero, mul_zero] at this
    exact (mul_ne_zero (abs_ne_zero.2 han) (abs_ne_zero.2 hD)) this.symm
  obtain ⟨ν, hi, hj, hk, hw⟩ := exists_normal u _ hDf
  change dot ν (u i) = 0 at hi
  change dot ν (u j) = 0 at hj
  change dot ν (u k) = 0 at hk
  change dot ν (u w) = 1 at hw
  have hν : ν ≠ 0 := by
    rintro rfl
    simp [dot] at hw
  have hn : dot ν (u n) ≠ 0 := by
    intro h
    have e := dot_rel u a ν
    rw [ha, sum_five i j k w n nd, hi, hj, hk, hw, h] at e
    simp [dot] at e
    exact haw e.symm
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at nd'
  obtain ⟨⟨ij, ik, iw, im⟩, ⟨jk, jw, jm⟩, ⟨kw, km⟩, wm⟩ := nd'
  have hall : ∀ x, x = i ∨ x = j ∨ x = k ∨ x = w ∨ x = n := by
    intro x
    by_cases hx : x = n
    · simp [hx]
    · obtain ⟨q, hq⟩ := surj_miss _ hf n hm x hx
      fin_cases q <;> simp at hq <;> simp [hq]
  have key : ∀ s : Fin 3 → ℝ, (∀ p, s p = 1 ∨ s p = -1) →
      (A i j + A j i + s 0 * s 1 * (B i j + B j i)) + (A i k + A k i + s 0 * s 2 * (B i k + B k i)) +
        (A j k + A k j + s 1 * s 2 * (B j k + B k j)) = 0 := by
    intro s hs
    obtain ⟨y, hy⟩ : ∃ y : Fin 5 → ℝ, y = fun x => if x = i then s 0 else if x = j then s 1 else
      if x = k then s 2 else 0 := ⟨_, rfl⟩
    have yi : y i = s 0 := by simp [hy]
    have yj : y j = s 1 := by simp [hy, Ne.symm ij]
    have yk : y k = s 2 := by simp [hy, Ne.symm ik, Ne.symm jk]
    have yw : y w = 0 := by simp [hy, Ne.symm iw, Ne.symm jw, Ne.symm kw]
    have yn : y n = 0 := by simp [hy, Ne.symm im, Ne.symm jm, Ne.symm km]
    have hsn : ∀ p, s p ≠ 0 := fun p => by rcases hs p with h | h <;> rw [h] <;> norm_num
    have hη : dot ν (∑ x, y x • u x) = 0 := by
      rw [dot_rel, sum_five i j k w n nd, hi, hj, hk, yw, yn]; ring
    have hgen : ∀ p q, dot ν (u p) = 0 → dot ν (u q) = 0 →
        ∑ x, y x • u x ∉ Submodule.span ℝ {u p, u q} := by
      intro p q hp hq
      have pw : w ≠ p := by rintro rfl; rw [hw] at hp; exact one_ne_zero hp
      have qw : w ≠ q := by rintro rfl; rw [hw] at hq; exact one_ne_zero hq
      have pn : n ≠ p := by rintro rfl; exact hn hp
      have qn : n ≠ q := by rintro rfl; exact hn hq
      refine not_mem_pair u a y hdep p q fun t => ?_
      by_cases ht : t = 0
      · subst ht
        simp only [zero_mul]
        by_cases h1 : i ≠ p ∧ i ≠ q
        · exact ⟨i, h1.1, h1.2, by rw [yi]; exact hsn 0⟩
        by_cases h2 : j ≠ p ∧ j ≠ q
        · exact ⟨j, h2.1, h2.2, by rw [yj]; exact hsn 1⟩
        refine ⟨k, ?_, ?_, by rw [yk]; exact hsn 2⟩
        · rintro rfl
          have a1 : i = q := by
            by_contra h; exact h1 ⟨ik, h⟩
          have a2 : j = q := by
            by_contra h; exact h2 ⟨jk, h⟩
          exact ij (a1.trans a2.symm)
        · rintro rfl
          have a1 : i = p := by
            by_contra h; exact h1 ⟨h, ik⟩
          have a2 : j = p := by
            by_contra h; exact h2 ⟨h, jk⟩
          exact ij (a1.trans a2.symm)
      · exact ⟨n, pn, qn, by rw [yn]; exact (mul_ne_zero ht han).symm⟩
    have h := hz ν hν _ hη hgen
    unfold wallSum at h
    have hφ : Function.Injective ![i, j, k] := by
      refine List.nodup_ofFn.1 ?_
      simp [List.ofFn_succ, ij, ik, jk]
    have hperp : ∀ p, dot ν (u (![i, j, k] p)) = 0 := by
      intro p; fin_cases p
      · exact hi
      · exact hj
      · exact hk
    have hp3 : ∀ h : Fin 3 → Fin 3, ∀ x, dot ν (u ((![i, j, k] ∘ h) x)) = 0 :=
      fun h x => hperp (h x)
    rw [sum_wall ![i, j, k] hφ _ (by
      rintro g ⟨p, hp⟩
      refine if_neg fun hc => ?_
      have hc := hc p
      rcases hall (g p) with e | e | e | e | e
      · exact hp ⟨0, e.symm⟩
      · exact hp ⟨1, e.symm⟩
      · exact hp ⟨2, e.symm⟩
      · rw [e, hw] at hc; exact one_ne_zero hc
      · rw [e] at hc; exact hn hc), sum_fun3] at h
    have hz3 : ∀ (g : Fin 3 → Fin 5) (p q : Fin 3) (t : ℝ), p ≠ q → g p = g q →
        |(wallRows u g ν).det| * t = 0 := fun g p q t hpq e => by
      have : (wallRows u g ν).det = 0 := by
        refine Matrix.det_zero_of_row_eq (i := p.castSucc) (j := q.castSucc)
          (fun h => hpq (Fin.castSucc_injective 3 h)) ?_
        have hr : ∀ p : Fin 3, wallRows u g ν p.castSucc = u (g p) := by
          intro p; fin_cases p <;> rfl
        rw [hr, hr, e]
      rw [this, abs_zero, zero_mul]
    rw [comb3 _ (dot ν ν / |dot ν (u w)| * δ * |a n|) s (fun p q => A (![i, j, k] p) (![i, j, k] q))
      (fun p q => B (![i, j, k] p) (![i, j, k] q)) ?_ ?_ ?_ ?_] at h
    · refine (mul_eq_zero.1 h).resolve_left ?_
      have := dot_self_pos hν
      rw [hw, abs_one, div_one]
      exact mul_ne_zero (mul_ne_zero this.ne' hδ0.ne') (abs_ne_zero.2 han)
    · intro p q
      rw [if_pos (hp3 _)]
      exact hz3 _ 0 1 _ (by decide) rfl
    · intro p q
      rw [if_pos (hp3 _)]
      exact hz3 _ 0 2 _ (by decide) rfl
    · intro p q
      rw [if_pos (hp3 _)]
      exact hz3 _ 1 2 _ (by decide) rfl
    · intro p q r npq
      rw [if_pos (hp3 _)]
      have nd2 : [(![i, j, k] ∘ ![p, q, r]) 0, (![i, j, k] ∘ ![p, q, r]) 1,
          (![i, j, k] ∘ ![p, q, r]) 2, w, n].Nodup := by
        change [![i, j, k] p, ![i, j, k] q, ![i, j, k] r, w, n].Nodup
        have hw' : ∀ p, ![i, j, k] p ≠ w := by
          intro p; fin_cases p
          · exact iw
          · exact jw
          · exact kw
        have hn' : ∀ p, ![i, j, k] p ≠ n := by
          intro p; fin_cases p
          · exact im
          · exact jm
          · exact km
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true] at npq ⊢
        exact ⟨⟨hφ.ne npq.1.1, hφ.ne npq.1.2, hw' _, hn' _⟩, ⟨hφ.ne npq.2, hw' _, hn' _⟩,
          ⟨hw' _, hn' _⟩, wm⟩
      rw [wall_term u a y ha h0 A B δ hδ _ n w nd2 ν hν (hp3 _) (by rw [hw]; exact one_ne_zero) hη]
      have hsg : ∀ p, sg a y n (![i, j, k] p) = s p := by
        intro p
        have hyp : y (![i, j, k] p) = s p := by
          fin_cases p
          · exact yi
          · exact yj
          · exact yk
        unfold sg
        rw [yn, zero_div, mul_zero, sub_zero, hyp]
        rcases hs p with h | h <;> rw [h]
        · exact Real.sign_one
        · rw [Real.sign_neg, Real.sign_one]
      change _ * (|a n| * (A (![i, j, k] p) (![i, j, k] q) + sg a y n (![i, j, k] p) *
        sg a y n (![i, j, k] q) * B (![i, j, k] p) (![i, j, k] q))) = _
      rw [hsg, hsg]
      ring
  have k1 := key ![1, 1, 1] (by intro p; fin_cases p <;> simp)
  have k2 := key ![-1, 1, 1] (by intro p; fin_cases p <;> simp)
  have k3 := key ![1, -1, 1] (by intro p; fin_cases p <;> simp)
  have k4 := key ![1, 1, -1] (by intro p; fin_cases p <;> simp)
  simp at k1 k2 k3 k4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The wall that contains all vectors except w. -/
lemma wall_four (u : Fin 5 → Space 4) (a y : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0) (h0 : a 0 ≠ 0)
    (hdep : ∀ c : Fin 5 → ℝ, ∑ i, c i • u i = 0 → ∃ t, ∀ i, c i = t * a i)
    (hD : (rows u Fin.succ).det ≠ 0) (A B : Fin 5 → Fin 5 → ℝ) (hz : wallZero u A B)
    (U : Fin 5 → Fin 5 → Fin 5 → ℝ) (hU : U = UU a y A B)
    (i j k l w : Fin 5) (nd : [i, j, k, l, w].Nodup) (haw : a w = 0) (hal : a l ≠ 0) (yw : y w = 0)
    (hy : ∀ p q t, ∃ z, z ≠ p ∧ z ≠ q ∧ y z ≠ t * a z) :
    |a i| * (U i j k + U i j l + U i k l) + |a j| * (U j i k + U j i l + U j k l) +
      |a k| * (U k i j + U k i l + U k j l) + |a l| * (U l i j + U l i k + U l j k) = 0 := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |(rows u Fin.succ).det| / |a 0| := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (abs_pos.2 hD) (abs_pos.2 h0)
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at nd'
  obtain ⟨⟨ij, ik, il, iw⟩, ⟨jk, jl, jw⟩, ⟨kl, kw⟩, lw⟩ := nd'
  have nd1 : [i, j, k, w, l].Nodup := by
    simp [ij, ik, il, iw, jk, jl, jw, kl, kw, Ne.symm lw]
  obtain ⟨hf, hm⟩ := inj_miss nd1
  have hDf : (rows u ![i, j, k, w]).det ≠ 0 := by
    intro h
    have := abs_det u a ha _ hf l hm
    rw [h, abs_zero, mul_zero] at this
    exact (mul_ne_zero (abs_ne_zero.2 hal) (abs_ne_zero.2 hD)) this.symm
  obtain ⟨ν, hi, hj, hk, hw⟩ := exists_normal u _ hDf
  change dot ν (u i) = 0 at hi
  change dot ν (u j) = 0 at hj
  change dot ν (u k) = 0 at hk
  change dot ν (u w) = 1 at hw
  have hν : ν ≠ 0 := by
    rintro rfl
    simp [dot] at hw
  have hl : dot ν (u l) = 0 := by
    have e := dot_rel u a ν
    rw [ha, sum_five i j k w l nd1, hi, hj, hk, hw, haw] at e
    simp [dot] at e
    rcases e with e | e
    · exact absurd e hal
    · exact e
  obtain ⟨hφ, hφw⟩ := inj_miss nd
  have hall : ∀ x, x ≠ w → x ∈ Set.range ![i, j, k, l] := fun x hx =>
    surj_miss _ hφ w hφw x hx
  have hη : dot ν (∑ x, y x • u x) = 0 := by
    rw [dot_rel, sum_five i j k l w nd, hi, hj, hk, hl, yw]; ring
  have h := hz ν hν _ hη fun p q _ _ => not_mem_pair u a y hdep p q (hy p q)
  unfold wallSum at h
  have hperp : ∀ p, dot ν (u (![i, j, k, l] p)) = 0 := by
    intro p; fin_cases p
    · exact hi
    · exact hj
    · exact hk
    · exact hl
  have hp3 : ∀ h : Fin 3 → Fin 4, ∀ x, dot ν (u ((![i, j, k, l] ∘ h) x)) = 0 :=
    fun h x => hperp (h x)
  rw [sum_wall ![i, j, k, l] hφ _ (by
    rintro g ⟨p, hp⟩
    refine if_neg fun hc => ?_
    have hc := hc p
    by_cases e : g p = w
    · rw [e, hw] at hc; exact one_ne_zero hc
    · exact hp (hall _ e)), sum_fun3] at h
  have hz3 : ∀ (g : Fin 3 → Fin 5) (p q : Fin 3) (t : ℝ), p ≠ q → g p = g q →
      |(wallRows u g ν).det| * t = 0 := fun g p q t hpq e => by
    have : (wallRows u g ν).det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := p.castSucc) (j := q.castSucc)
        (fun h => hpq (Fin.castSucc_injective 3 h)) ?_
      have hr : ∀ p : Fin 3, wallRows u g ν p.castSucc = u (g p) := by
        intro p; fin_cases p <;> rfl
      rw [hr, hr, e]
    rw [this, abs_zero, zero_mul]
  rw [comb34 _ (fun m => dot ν ν / |dot ν (u w)| * δ * |a (![i, j, k, l] m)|)
    (fun m p => sg a y (![i, j, k, l] m) (![i, j, k, l] p))
    (fun p q => A (![i, j, k, l] p) (![i, j, k, l] q))
    (fun p q => B (![i, j, k, l] p) (![i, j, k, l] q))
    (fun m p q => U (![i, j, k, l] m) (![i, j, k, l] p) (![i, j, k, l] q))
    (fun m p q => by rw [hU]; rfl) ?_ ?_ ?_ ?_] at h
  · have hc : dot ν ν / |dot ν (u w)| * δ ≠ 0 := by
      have := dot_self_pos hν
      rw [hw, abs_one, div_one]
      exact mul_ne_zero this.ne' hδ0.ne'
    change dot ν ν / |dot ν (u w)| * δ * |a i| * (U i j k + U i j l + U i k l) +
      dot ν ν / |dot ν (u w)| * δ * |a j| * (U j i k + U j i l + U j k l) +
      dot ν ν / |dot ν (u w)| * δ * |a k| * (U k i j + U k i l + U k j l) +
      dot ν ν / |dot ν (u w)| * δ * |a l| * (U l i j + U l i k + U l j k) = 0 at h
    generalize dot ν ν / |dot ν (u w)| * δ = c at h hc
    have h' : c * (|a i| * (U i j k + U i j l + U i k l) + |a j| * (U j i k + U j i l + U j k l) +
        |a k| * (U k i j + U k i l + U k j l) + |a l| * (U l i j + U l i k + U l j k)) = 0 := by
      rw [← h]; ring
    exact (mul_eq_zero.1 h').resolve_left hc
  · intro p q
    rw [if_pos (hp3 _)]
    exact hz3 _ 0 1 _ (by decide) rfl
  · intro p q
    rw [if_pos (hp3 _)]
    exact hz3 _ 0 2 _ (by decide) rfl
  · intro p q
    rw [if_pos (hp3 _)]
    exact hz3 _ 1 2 _ (by decide) rfl
  · intro p q r m npq
    rw [if_pos (hp3 _)]
    have nd2 : [(![i, j, k, l] ∘ ![p, q, r]) 0, (![i, j, k, l] ∘ ![p, q, r]) 1,
        (![i, j, k, l] ∘ ![p, q, r]) 2, w, ![i, j, k, l] m].Nodup := by
      change [![i, j, k, l] p, ![i, j, k, l] q, ![i, j, k, l] r, w, ![i, j, k, l] m].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true] at npq ⊢
      exact ⟨⟨hφ.ne npq.1.1, hφ.ne npq.1.2.1, hφw _, hφ.ne npq.1.2.2⟩,
        ⟨hφ.ne npq.2.1.1, hφw _, hφ.ne npq.2.1.2⟩, ⟨hφw _, hφ.ne npq.2.2⟩, (hφw _).symm⟩
    rw [wall_term u a y ha h0 A B δ hδ _ _ w nd2 ν hν (hp3 _)
      (by rw [hw]; exact one_ne_zero) hη]
    exact (mul_assoc _ _ _).symm

/-- The test points used in the walls are generic. -/
lemma gen3 (a : Fin 5 → ℝ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 = 0)
    (h4 : a 4 = 0) (r s : ℝ) (hrs : r ≠ 0 ∨ s ≠ 0) :
    ∀ p q t, ∃ z, z ≠ p ∧ z ≠ q ∧ (![0, a 1, 2 * a 2, r, s] : Fin 5 → ℝ) z ≠ t * a z := by
  intro p q t
  by_contra hcon
  push Not at hcon
  have c0 : (0 : Fin 5) ≠ p → (0 : Fin 5) ≠ q → t = 0 := fun x y => by
    have h : (0 : ℝ) = t * a 0 := hcon 0 x y
    exact (mul_eq_zero.1 h.symm).resolve_right h0
  have c1 : (1 : Fin 5) ≠ p → (1 : Fin 5) ≠ q → t = 1 := fun x y => by
    have h : a 1 = t * a 1 := hcon 1 x y
    exact mul_right_cancel₀ h1 (by rw [one_mul]; exact h.symm)
  have c2 : (2 : Fin 5) ≠ p → (2 : Fin 5) ≠ q → t = 2 := fun x y => by
    have h : 2 * a 2 = t * a 2 := hcon 2 x y
    exact mul_right_cancel₀ h2 h.symm
  have c3 : (3 : Fin 5) ≠ p → (3 : Fin 5) ≠ q → r = 0 := fun x y => by
    have h : r = t * a 3 := hcon 3 x y
    rw [h, h3, mul_zero]
  have c4 : (4 : Fin 5) ≠ p → (4 : Fin 5) ≠ q → s = 0 := fun x y => by
    have h : s = t * a 4 := hcon 4 x y
    rw [h, h4, mul_zero]
  have hcase : ((0 ≠ p ∧ 0 ≠ q) ∧ (1 ≠ p ∧ 1 ≠ q)) ∨ ((0 ≠ p ∧ 0 ≠ q) ∧ (2 ≠ p ∧ 2 ≠ q)) ∨
      ((1 ≠ p ∧ 1 ≠ q) ∧ (2 ≠ p ∧ 2 ≠ q)) ∨ ((3 ≠ p ∧ 3 ≠ q) ∧ (4 ≠ p ∧ 4 ≠ q)) := by
    clear hcon c0 c1 c2 c3 c4
    revert p q
    decide
  rcases hcase with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · have := c0 x.1 x.2; have := c1 y.1 y.2; linarith
  · have := c0 x.1 x.2; have := c2 y.1 y.2; linarith
  · have := c1 x.1 x.2; have := c2 y.1 y.2; linarith
  · rcases hrs with h | h
    · exact h (c3 x.1 x.2)
    · exact h (c4 y.1 y.2)

lemma gen4 (a : Fin 5 → ℝ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    ∀ p q t, ∃ z, z ≠ p ∧ z ≠ q ∧
      (![0, a 1, 2 * a 2, 3 * a 3, 0] : Fin 5 → ℝ) z ≠ t * a z := by
  intro p q t
  by_contra hcon
  push Not at hcon
  have c0 : (0 : Fin 5) ≠ p → (0 : Fin 5) ≠ q → t = 0 := fun x y => by
    have h : (0 : ℝ) = t * a 0 := hcon 0 x y
    exact (mul_eq_zero.1 h.symm).resolve_right h0
  have c1 : (1 : Fin 5) ≠ p → (1 : Fin 5) ≠ q → t = 1 := fun x y => by
    have h : a 1 = t * a 1 := hcon 1 x y
    exact mul_right_cancel₀ h1 (by rw [one_mul]; exact h.symm)
  have c2 : (2 : Fin 5) ≠ p → (2 : Fin 5) ≠ q → t = 2 := fun x y => by
    have h : 2 * a 2 = t * a 2 := hcon 2 x y
    exact mul_right_cancel₀ h2 h.symm
  have c3 : (3 : Fin 5) ≠ p → (3 : Fin 5) ≠ q → t = 3 := fun x y => by
    have h : 3 * a 3 = t * a 3 := hcon 3 x y
    exact mul_right_cancel₀ h3 h.symm
  have hcase : ((0 ≠ p ∧ 0 ≠ q) ∧ (1 ≠ p ∧ 1 ≠ q)) ∨ ((0 ≠ p ∧ 0 ≠ q) ∧ (2 ≠ p ∧ 2 ≠ q)) ∨
      ((1 ≠ p ∧ 1 ≠ q) ∧ (2 ≠ p ∧ 2 ≠ q)) ∨ ((0 ≠ p ∧ 0 ≠ q) ∧ (3 ≠ p ∧ 3 ≠ q)) ∨
      ((1 ≠ p ∧ 1 ≠ q) ∧ (3 ≠ p ∧ 3 ≠ q)) ∨ ((2 ≠ p ∧ 2 ≠ q) ∧ (3 ≠ p ∧ 3 ≠ q)) := by
    clear hcon c0 c1 c2 c3
    revert p q
    decide
  rcases hcase with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · have := c0 x.1 x.2; have := c1 y.1 y.2; linarith
  · have := c0 x.1 x.2; have := c2 y.1 y.2; linarith
  · have := c1 x.1 x.2; have := c2 y.1 y.2; linarith
  · have := c0 x.1 x.2; have := c3 y.1 y.2; linarith
  · have := c1 x.1 x.2; have := c3 y.1 y.2; linarith
  · have := c2 x.1 x.2; have := c3 y.1 y.2; linarith

/-! ### The inequality on the index set Fin 5 -/

lemma five_fin (u : Fin 5 → Space 4) (a y : Fin 5 → ℝ) (ha : ∑ i, a i • u i = 0)
    (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h34 : a 3 = 0 → a 4 = 0)
    (hdep : ∀ c : Fin 5 → ℝ, ∑ i, c i • u i = 0 → ∃ t, ∀ i, c i = t * a i)
    (hD : (rows u Fin.succ).det ≠ 0) (hξ : generic u (∑ i, y i • u i))
    (A B : Fin 5 → Fin 5 → ℝ) (t : ℝ) (hB : ∀ i j, B i j = t * (a i * a j)) (hz : wallZero u A B) :
    0 ≤ matHodge u (∑ i, y i • u i) A B := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |(rows u Fin.succ).det| / |a 0| := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (abs_pos.2 hD) (abs_pos.2 h0)
  have w3 := wall_three u a ha h0 hdep hD A B hz
  rw [hodge_five u a y ha h0 A B (fun m => |a m| * δ) (fun m => by rw [hδ]) _ rfl]
  have d0 := abs_pos.2 h0
  have d1 := abs_pos.2 h1
  have d2 := abs_pos.2 h2
  by_cases h3 : a 3 = 0
  · -- support of 3 elements
    have h4 := h34 h3
    obtain ⟨p0, -⟩ := w3 0 3 4 1 2 (by decide) h1 h2
    obtain ⟨p1, -⟩ := w3 1 3 4 0 2 (by decide) h0 h2
    obtain ⟨p2, -⟩ := w3 2 3 4 0 1 (by decide) h0 h1
    have B3 : ∀ i, B i 3 = 0 := fun i => by rw [hB, h3]; ring
    have B3' : ∀ i, B 3 i = 0 := fun i => by rw [hB, h3]; ring
    have B4 : ∀ i, B i 4 = 0 := fun i => by rw [hB, h4]; ring
    have B4' : ∀ i, B 4 i = 0 := fun i => by rw [hB, h4]; ring
    have c1 : (2 : ℝ) * a 2 / a 2 = 2 := by field_simp
    have ne12 : (1 : ℝ) ≠ 2 := by norm_num
    have s3 := sign_planar a ![0, a 1, 2 * a 2, 1, 0] h0 h1 h2
      (by change 0 / a 0 ≠ a 1 / a 1; rw [zero_div, div_self h1]; norm_num)
      (by change 0 / a 0 ≠ 2 * a 2 / a 2; rw [zero_div, c1]; norm_num)
      (by change a 1 / a 1 ≠ 2 * a 2 / a 2; rw [div_self h1, c1]; norm_num)
    have s4 := sign_planar a ![0, a 1, 2 * a 2, 0, 1] h0 h1 h2
      (by change 0 / a 0 ≠ a 1 / a 1; rw [zero_div, div_self h1]; norm_num)
      (by change 0 / a 0 ≠ 2 * a 2 / a 2; rw [zero_div, c1]; norm_num)
      (by change a 1 / a 1 ≠ 2 * a 2 / a 2; rw [div_self h1, c1]; norm_num)
    have hyne : ∀ m p : Fin 5, m ≠ p → p.val < 3 → m.val < 3 → y m / a m ≠ y p / a p := by
      intro m p hmp hp3 hm3 he
      have ham : a m ≠ 0 := by
        fin_cases m <;> first | exact h0 | exact h1 | exact h2 | (exfalso; revert hm3; decide)
      have hap : a p ≠ 0 := by
        fin_cases p <;> first | exact h0 | exact h1 | exact h2 | (exfalso; revert hp3; decide)
      have hinj := Fin.succAbove_right_injective (p := m)
      have hmiss : ∀ q, m.succAbove q ≠ m := fun q => Fin.succAbove_ne m q
      have hdet : (rows u m.succAbove).det ≠ 0 := by
        intro h
        have := abs_det u a ha _ hinj m hmiss
        rw [h, abs_zero, mul_zero] at this
        exact (mul_ne_zero (abs_ne_zero.2 ham) (abs_ne_zero.2 hD)) this.symm
      obtain ⟨q, hq⟩ := surj_miss _ hinj m hmiss p hmp.symm
      refine hξ m.succAbove q hdet ?_
      have h := Matrix.det_updateRow_sum (rows u m.succAbove) q
        (fun q => y (m.succAbove q) - a (m.succAbove q) * (y m / a m))
      have e : ∑ q, (y (m.succAbove q) - a (m.succAbove q) * (y m / a m)) • rows u m.succAbove q =
          ∑ i, y i • u i := (coords u a y ha _ hinj m hmiss ham).symm
      rw [e, hq, he, show y p - a p * (y p / a p) = 0 by field_simp; ring, zero_smul] at h
      exact h
    have s := sign_planar a y h0 h1 h2 (hyne 0 1 (by decide) (by decide) (by decide))
      (hyne 0 2 (by decide) (by decide) (by decide)) (hyne 1 2 (by decide) (by decide) (by decide))
    have w4 := wall_four u a ![0, a 1, 2 * a 2, 1, 0] ha h0 hdep hD A B hz _ rfl 1 2 3 0 4
      (by decide) h4 h0 rfl (gen3 a h0 h1 h2 h3 h4 1 0 (Or.inl one_ne_zero))
    have w5 := wall_four u a ![0, a 1, 2 * a 2, 0, 1] ha h0 hdep hD A B hz _ rfl 1 2 4 0 3
      (by decide) h3 h0 rfl (gen3 a h0 h1 h2 h3 h4 0 1 (Or.inr one_ne_zero))
    simp only [UU, B3, B3', B4, B4', add_zero, mul_zero, h3, h4, abs_zero, zero_mul] at w4 w5 ⊢
    simp only [hB] at w4 w5 ⊢
    have f := final3 |a 0| |a 1| |a 2|
      (|a 0| * (A 1 2 + A 2 1) + |a 1| * (A 0 2 + A 2 0) + |a 2| * (A 0 1 + A 1 0) +
        2 * t * (|a 0| * |a 1| * |a 2|)) (A 3 4 + A 4 3)
      (A 0 3 + A 3 0) (A 1 3 + A 3 1) (A 2 3 + A 3 2) (A 0 4 + A 4 0) (A 1 4 + A 4 1)
      (A 2 4 + A 4 2) d0 d1 d2 (by linarith) (by linarith) (by linarith)
      (by linear_combination w4 - 2 * t * s3) (by linear_combination w5 - 2 * t * s4)
    have f2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ0.le) f
    linear_combination f2 - 2 * δ * (A 3 4 + A 4 3) * 2 * t * s
  have d3 := abs_pos.2 h3
  by_cases h4 : a 4 = 0
  · -- support of 4 elements
    obtain ⟨p01, b01, -, -⟩ := w3 0 1 4 2 3 (by decide) h2 h3
    obtain ⟨p02, -, -, -⟩ := w3 0 2 4 1 3 (by decide) h1 h3
    obtain ⟨p03, -, -, -⟩ := w3 0 3 4 1 2 (by decide) h1 h2
    obtain ⟨p12, -, -, -⟩ := w3 1 2 4 0 3 (by decide) h0 h3
    obtain ⟨p13, -, -, -⟩ := w3 1 3 4 0 2 (by decide) h0 h2
    obtain ⟨p23, -, -, -⟩ := w3 2 3 4 0 1 (by decide) h0 h1
    have ht : t = 0 := by
      rw [hB, hB] at b01
      have : t * (a 0 * a 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero h0 h1)
    have B0 : ∀ i j, B i j = 0 := fun i j => by rw [hB, ht, zero_mul]
    have w4 := wall_four u a ![0, a 1, 2 * a 2, 3 * a 3, 0] ha h0 hdep hD A B hz _ rfl 0 1 2 3 4
      (by decide) h4 h3 rfl (gen4 a h0 h1 h2 h3)
    simp only [UU, B0, add_zero, mul_zero, h4, abs_zero, zero_mul] at w4 ⊢
    have q := quad4 |a 0| |a 1| |a 2| |a 3| (A 0 4 + A 4 0) (A 1 4 + A 4 1) (A 2 4 + A 4 2)
      (A 3 4 + A 4 3) d0 d1 d2 d3 (by
        linear_combination (-1/2 : ℝ) * w4 + (1/2 : ℝ) * (|a 2| + |a 3|) * p01 +
          (1/2 : ℝ) * (|a 1| + |a 3|) * p02 + (1/2 : ℝ) * (|a 1| + |a 2|) * p03 +
          (1/2 : ℝ) * (|a 0| + |a 3|) * p12 + (1/2 : ℝ) * (|a 0| + |a 2|) * p13 +
          (1/2 : ℝ) * (|a 0| + |a 1|) * p23)
    have e01 : A 0 1 + A 1 0 = -(A 0 4 + A 4 0) - (A 1 4 + A 4 1) := by linarith
    have e02 : A 0 2 + A 2 0 = -(A 0 4 + A 4 0) - (A 2 4 + A 4 2) := by linarith
    have e03 : A 0 3 + A 3 0 = -(A 0 4 + A 4 0) - (A 3 4 + A 4 3) := by linarith
    have e12 : A 1 2 + A 2 1 = -(A 1 4 + A 4 1) - (A 2 4 + A 4 2) := by linarith
    have e13 : A 1 3 + A 3 1 = -(A 1 4 + A 4 1) - (A 3 4 + A 4 3) := by linarith
    have e23 : A 2 3 + A 3 2 = -(A 2 4 + A 4 2) - (A 3 4 + A 4 3) := by linarith
    rw [e01, e02, e03, e12, e13, e23]
    have f2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ0.le) (neg_nonneg.2 q)
    linear_combination f2
  · -- support of 5 elements
    obtain ⟨p012, b01, b02, b12⟩ := w3 0 1 2 3 4 (by decide) h3 h4
    obtain ⟨p013, -, b03, b13⟩ := w3 0 1 3 2 4 (by decide) h2 h4
    obtain ⟨p014, -, b04, b14⟩ := w3 0 1 4 2 3 (by decide) h2 h3
    obtain ⟨p023, -, -, b23⟩ := w3 0 2 3 1 4 (by decide) h1 h4
    obtain ⟨p024, -, -, b24⟩ := w3 0 2 4 1 3 (by decide) h1 h3
    obtain ⟨p034, -, -, b34⟩ := w3 0 3 4 1 2 (by decide) h1 h2
    obtain ⟨p123, -⟩ := w3 1 2 3 0 4 (by decide) h0 h4
    obtain ⟨p124, -⟩ := w3 1 2 4 0 3 (by decide) h0 h3
    obtain ⟨p134, -⟩ := w3 1 3 4 0 2 (by decide) h0 h2
    obtain ⟨p234, -⟩ := w3 2 3 4 0 1 (by decide) h0 h1
    have e01 : A 0 1 + A 1 0 = 0 := by linarith
    have e02 : A 0 2 + A 2 0 = 0 := by linarith
    have e03 : A 0 3 + A 3 0 = 0 := by linarith
    have e04 : A 0 4 + A 4 0 = 0 := by linarith
    have e12 : A 1 2 + A 2 1 = 0 := by linarith
    have e13 : A 1 3 + A 3 1 = 0 := by linarith
    have e14 : A 1 4 + A 4 1 = 0 := by linarith
    have e23 : A 2 3 + A 3 2 = 0 := by linarith
    have e24 : A 2 4 + A 4 2 = 0 := by linarith
    have e34 : A 3 4 + A 4 3 = 0 := by linarith
    simp only [UU, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34, b01, b02, b03, b04, b12, b13,
      b14, b23, b24, b34, mul_zero, add_zero, le_refl]

/-! ### Relabelling -/

lemma relabel : ∀ P : Fin 5 → Bool, (∀ p q, p ≠ q → ∃ z, z ≠ p ∧ z ≠ q ∧ P z = true) →
    ∃ σ : Equiv.Perm (Fin 5), P (σ 0) = true ∧ P (σ 1) = true ∧ P (σ 2) = true ∧
      (P (σ 3) = false → P (σ 4) = false) := by
  decide +kernel

lemma sum_relabel {ι : Type} [Fintype ι] {r : ℕ} (e : Fin 5 ≃ ι) (F : (Fin r → ι) → ℝ) :
    ∑ f, F f = ∑ g : Fin r → Fin 5, F (fun p => e (g p)) :=
  ((Equiv.arrowCongr (Equiv.refl (Fin r)) e).sum_comp F).symm

lemma five (ι : Type) [Fintype ι] (hc : Fintype.card ι = 5) (u : ι → Space 4)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space 4) (hξ : generic u ξ) (A B : ι → ι → ℝ)
    (hr : ∀ i, ∑ j, B i j • u j = 0) (hcol : ∀ j, ∑ i, B i j • u i = 0) (hz : wallZero u A B) :
    0 ≤ matHodge u ξ A B := by
  classical
  have hnli : ¬ LinearIndependent ℝ u := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hc, Module.finrank_fin_fun] at this
    omega
  obtain ⟨a, ha, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hnli
  obtain e₀ : Fin 5 ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨σ, s0, s1, s2, s34⟩ := relabel (fun x => decide (a (e₀ x) ≠ 0)) (by
    intro p q hpq
    by_contra hcon
    push Not at hcon
    have hz' : ∀ z, z ≠ p → z ≠ q → a (e₀ z) = 0 := by
      intro z h1 h2
      have := hcon z h1 h2
      simpa using this
    have hs : a (e₀ p) • u (e₀ p) + a (e₀ q) • u (e₀ q) = 0 := by
      rw [← ha, ← e₀.sum_comp]
      symm
      refine Finset.sum_eq_add p q hpq ?_ (by simp) (by simp)
      rintro z - ⟨h1, h2⟩
      rw [hz' z h1 h2, zero_smul]
    obtain ⟨hp0, hq0⟩ := LinearIndependent.pair_iff.1 (hind (e₀ p) (e₀ q)
      fun h => hpq (e₀.injective h)) _ _ hs
    obtain ⟨z, rfl⟩ := e₀.surjective i₀
    by_cases h1 : z = p
    · exact hi₀ (h1 ▸ hp0)
    by_cases h2 : z = q
    · exact hi₀ (h2 ▸ hq0)
    exact hi₀ (hz' z h1 h2))
  obtain ⟨e, he⟩ : ∃ e : Fin 5 ≃ ι, e = σ.trans e₀ := ⟨_, rfl⟩
  have hx : ∀ x, e x = e₀ (σ x) := fun x => by rw [he]; rfl
  have h0 : a (e 0) ≠ 0 := by rw [hx]; simpa using s0
  have h1 : a (e 1) ≠ 0 := by rw [hx]; simpa using s1
  have h2 : a (e 2) ≠ 0 := by rw [hx]; simpa using s2
  have h34 : a (e 3) = 0 → a (e 4) = 0 := by
    rw [hx, hx]; simpa using s34
  have ha' : ∑ x, a (e x) • u (e x) = 0 := by
    rw [← ha]; exact e.sum_comp fun i => a i • u i
  have hsp' : ⊤ ≤ Submodule.span ℝ (Set.range fun p : Fin 4 => u (e p.succ)) := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective i
    refine Fin.cases ?_ (fun p => ?_) x
    · rw [Fin.sum_univ_succ] at ha'
      have h : u (e 0) = (-(a (e 0))⁻¹) • ∑ p : Fin 4, a (e p.succ) • u (e p.succ) := by
        rw [eq_neg_of_add_eq_zero_right ha', smul_neg, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ h0, one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
    · exact Submodule.subset_span ⟨p, rfl⟩
  have hli : LinearIndependent ℝ (fun p : Fin 4 => u (e p.succ)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp' (by simp)
  have hD : (rows (fun x => u (e x)) Fin.succ).det ≠ 0 := by
    have h : LinearIndependent ℝ (rows (fun x => u (e x)) Fin.succ) := hli
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero
  have hdep : ∀ c : Fin 5 → ℝ, ∑ x, c x • u (e x) = 0 → ∃ t, ∀ x, c x = t * a (e x) := by
    intro c hc0
    refine ⟨c 0 / a (e 0), ?_⟩
    have h : ∑ x, (c x - c 0 / a (e 0) * a (e x)) • u (e x) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hc0, mul_smul, ← Finset.smul_sum, ha', smul_zero,
        sub_zero]
    have hz0 : c 0 - c 0 / a (e 0) * a (e 0) = 0 := by field_simp; ring
    rw [Fin.sum_univ_succ, hz0, zero_smul, zero_add] at h
    have h' := Fintype.linearIndependent_iff.1 hli _ h
    intro x
    refine Fin.cases ?_ (fun p => ?_) x
    · linarith
    · have := h' p; linarith
  obtain ⟨t, ht⟩ : ∃ t, ∀ x z, B (e x) (e z) = t * (a (e x) * a (e z)) := by
    have hrow : ∀ x, ∃ b, ∀ z, B (e x) (e z) = b * a (e z) := fun x =>
      hdep (fun z => B (e x) (e z)) (by
        rw [← hr (e x)]; exact e.sum_comp fun j => B (e x) j • u j)
    choose b hb using hrow
    obtain ⟨t, ht⟩ := hdep (fun x => B (e x) (e 0)) (by
      rw [← hcol (e 0)]; exact e.sum_comp fun i => B i (e 0) • u i)
    refine ⟨t / a (e 0), fun x z => ?_⟩
    have h3 : b x = t * a (e x) / a (e 0) := by
      rw [eq_div_iff h0, ← hb x 0]; exact ht x
    rw [hb, h3]
    ring
  obtain ⟨y, hy⟩ : ∃ y : Fin 5 → ℝ, ξ = ∑ x, y x • u (e x) := by
    have : ξ ∈ Submodule.span ℝ (Set.range u) := by rw [hsp]; trivial
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
    exact ⟨fun x => y (e x), by rw [← hy]; exact (e.sum_comp fun i => y i • u i).symm⟩
  have hξ' : generic (fun x => u (e x)) (∑ x, y x • u (e x)) := by
    rw [← hy]
    exact fun f p h => hξ (fun q => e (f q)) p h
  have hz' : wallZero (fun x => u (e x)) (fun x z => A (e x) (e z)) (fun x z => B (e x) (e z)) := by
    intro ν hν η hη hgen
    have h := hz ν hν η hη fun i j hi hj => by
      have := hgen (e.symm i) (e.symm j)
      simp only [Equiv.apply_symm_apply] at this
      exact this hi hj
    unfold wallSum at h
    rw [sum_relabel e] at h
    exact h
  have key := five_fin (fun x => u (e x)) (fun x => a (e x)) y ha' h0 h1 h2 h34 hdep hD hξ' _ _ t ht hz'
  rw [← hy] at key
  unfold matHodge at key ⊢
  rw [sum_relabel e]
  exact key

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro ι _ hc u hind hsp ξ hξ A B hr hcol hz
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1.five ι hc u hind hsp ξ hξ A B hr hcol hz
