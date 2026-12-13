import OMAStatements.S_mo_512731
import Mathlib

-- Original formalization of the Center-Area Lemma (MathOverflow 512731).
-- Prior work: David R. MacIver (2026), The Center-Area Lemma (reciprocal-force proof strategy).
-- Self-contained proof via 2D Fourier-Motzkin separation, compact area minimization,
-- explicit 4D dual-basis Farkas multipliers, and algebraic rational-cotangent certificates.

namespace CenterArea512731

noncomputable section

abbrev Vec := ℝ × ℝ

def dot (u v : Vec) : ℝ := u.1 * v.1 + u.2 * v.2

def det (u v : Vec) : ℝ := u.1 * v.2 - u.2 * v.1

def rot90 (u : Vec) : Vec := (-u.2, u.1)

def normSq (u : Vec) : ℝ := u.1 ^ 2 + u.2 ^ 2

def unitVec (t : ℝ) : Vec := (Real.cos t, Real.sin t)

def threshold (t : ℝ) : ℝ := (1 + |Real.cos t| + |Real.sin t|) / 2

def openSq (c : Vec) (t : ℝ) : Set Vec :=
  {p | |(p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t| < 1 / 2 ∧
       |(p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t| < 1 / 2}

def IsAxis (t : ℝ) (n : Vec) : Prop :=
  ∃ m : ℤ, n = unitVec (t + (m : ℝ) * (Real.pi / 2))

/-! ### Section 1: Basic vector and threshold identities -/

private lemma normSq_unitVec (t : ℝ) : normSq (unitVec t) = 1 := by
  simp only [normSq, unitVec, Real.cos_sq_add_sin_sq]

private lemma normSq_rot90 (u : Vec) : normSq (rot90 u) = normSq u := by
  simp only [normSq, rot90]; ring

private lemma dot_sq_add_det_sq (u v : Vec) :
    dot u v ^ 2 + det u v ^ 2 = normSq u * normSq v := by
  simp only [dot, det, normSq]; ring

private lemma abs_dot_le_of_unit {u v : Vec} (hu : normSq u = 1) (hv : normSq v = 1) :
    |dot u v| ≤ 1 := by
  have h1 : dot u v ^ 2 ≤ 1 := by
    have := dot_sq_add_det_sq u v
    rw [hu, hv] at this
    nlinarith [sq_nonneg (det u v)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_det_le_of_unit {u v : Vec} (hu : normSq u = 1) (hv : normSq v = 1) :
    |det u v| ≤ 1 := by
  have h1 : det u v ^ 2 ≤ 1 := by
    have := dot_sq_add_det_sq u v
    rw [hu, hv] at this
    nlinarith [sq_nonneg (dot u v)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma dot_unitVec (a b : ℝ) :
    dot (unitVec a) (unitVec b) = Real.cos (b - a) := by
  simp only [dot, unitVec, Real.cos_sub]; ring

private lemma det_unitVec (a b : ℝ) :
    det (unitVec a) (unitVec b) = Real.sin (b - a) := by
  simp only [det, unitVec, Real.sin_sub]; ring

private lemma one_le_abs_cos_add_abs_sin (t : ℝ) :
    1 ≤ |Real.cos t| + |Real.sin t| := by
  have hsq : (|Real.cos t| + |Real.sin t|) ^ 2 ≥ 1 := by
    have hcs := Real.cos_sq_add_sin_sq t
    have h1 : |Real.cos t| ^ 2 = Real.cos t ^ 2 := sq_abs _
    have h2 : |Real.sin t| ^ 2 = Real.sin t ^ 2 := sq_abs _
    nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
  nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]

private lemma one_le_threshold (t : ℝ) : 1 ≤ threshold t := by
  unfold threshold
  linarith [one_le_abs_cos_add_abs_sin t]

private lemma threshold_neg (t : ℝ) : threshold (-t) = threshold t := by
  simp only [threshold, Real.cos_neg, Real.sin_neg, abs_neg]

private lemma threshold_add_pi_div_two (t : ℝ) :
    threshold (t + Real.pi / 2) = threshold t := by
  simp only [threshold, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg]
  ring

private lemma threshold_sub_pi_div_two (t : ℝ) :
    threshold (t - Real.pi / 2) = threshold t := by
  have h := threshold_add_pi_div_two (t - Real.pi / 2)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma threshold_add_int_mul_pi_div_two (t : ℝ) (m : ℤ) :
    threshold (t + (m : ℝ) * (Real.pi / 2)) = threshold t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + (((k : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) =
        (t + ((k : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    rw [h, threshold_add_pi_div_two, ih]
  | pred k ih =>
    have h : t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2) =
        (t + ((-(k : ℤ) : ℤ) : ℝ) * (Real.pi / 2)) - Real.pi / 2 := by push_cast; ring
    rw [h, threshold_sub_pi_div_two, ih]

private lemma threshold_of_axes {α β : ℝ} {n₁ n₂ : Vec}
    (h₁ : IsAxis α n₁) (h₂ : IsAxis β n₂) :
    (1 + |dot n₁ n₂| + |det n₁ n₂|) / 2 = threshold (β - α) := by
  rcases h₁ with ⟨m₁, rfl⟩
  rcases h₂ with ⟨m₂, rfl⟩
  rw [dot_unitVec, det_unitVec]
  have hdiff : (β + (m₂ : ℝ) * (Real.pi / 2)) - (α + (m₁ : ℝ) * (Real.pi / 2)) =
      (β - α) + ((m₂ - m₁ : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
  rw [hdiff]
  exact threshold_add_int_mul_pi_div_two (β - α) (m₂ - m₁)

private lemma isAxis_normSq {t : ℝ} {n : Vec} (hn : IsAxis t n) : normSq n = 1 := by
  rcases hn with ⟨m, rfl⟩
  exact normSq_unitVec _

private lemma isAxis_same_det_pos {t : ℝ} {n₁ n₂ : Vec}
    (h₁ : IsAxis t n₁) (h₂ : IsAxis t n₂) (hpos : 0 < det n₁ n₂) :
    det n₁ n₂ = 1 ∧ dot n₁ n₂ = 0 := by
  rcases h₁ with ⟨m₁, rfl⟩
  rcases h₂ with ⟨m₂, rfl⟩
  rw [det_unitVec] at hpos ⊢
  rw [dot_unitVec]
  have hdiff : (t + (m₂ : ℝ) * (Real.pi / 2)) - (t + (m₁ : ℝ) * (Real.pi / 2)) =
      ((m₂ - m₁ : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
  rw [hdiff] at hpos ⊢
  set k : ℤ := m₂ - m₁
  have hmod : ∃ q : ℤ, k = 4 * q + (k % 4) := ⟨k / 4, by omega⟩
  rcases hmod with ⟨q, hq⟩
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hper : ∀ r : ℤ,
      Real.sin (((4 * q + r : ℤ) : ℝ) * (Real.pi / 2)) = Real.sin ((r : ℝ) * (Real.pi / 2)) ∧
      Real.cos (((4 * q + r : ℤ) : ℝ) * (Real.pi / 2)) = Real.cos ((r : ℝ) * (Real.pi / 2)) := by
    intro r
    have heq : ((4 * q + r : ℤ) : ℝ) * (Real.pi / 2) =
        (r : ℝ) * (Real.pi / 2) + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [heq, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  rw [hq] at hpos ⊢
  rcases hr with hr | hr | hr | hr <;> rw [hr] at hpos ⊢ <;>
    rcases hper (k % 4) with ⟨hs, hc⟩ <;> rw [hr] at hs hc <;>
    (rw [hs] at hpos ⊢; rw [hc])
  · norm_num at hpos
  · norm_num
  · norm_num [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at hpos
  · have h3 : ((3 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by push_cast; ring
    rw [h3, Real.sin_add_pi, Real.sin_pi_div_two] at hpos
    linarith

private lemma threshold_subadditive_quarter {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 2) :
    threshold (x + y) + 1 ≤ threshold x + threshold y := by
  have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx1⟩
  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hcy : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy1⟩
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
  have h1x : 1 ≤ Real.cos x + Real.sin x := by
    have := one_le_abs_cos_add_abs_sin x
    rwa [abs_of_nonneg hcx, abs_of_nonneg hsx] at this
  have h1y : 1 ≤ Real.cos y + Real.sin y := by
    have := one_le_abs_cos_add_abs_sin y
    rwa [abs_of_nonneg hcy, abs_of_nonneg hsy] at this
  have hcx1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcy1 : Real.cos y ≤ 1 := Real.cos_le_one y
  by_cases hxy : x + y ≤ Real.pi / 2
  · have hcxy : 0 ≤ Real.cos (x + y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxy⟩
    have hsxy : 0 ≤ Real.sin (x + y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [threshold, threshold, threshold, abs_of_nonneg hcx, abs_of_nonneg hsx,
      abs_of_nonneg hcy, abs_of_nonneg hsy, abs_of_nonneg hcxy, abs_of_nonneg hsxy,
      Real.cos_add, Real.sin_add]
    have key : (Real.cos x + Real.sin x) + (Real.cos y + Real.sin y) - 1 -
        (Real.cos x * Real.cos y - Real.sin x * Real.sin y +
          Real.sin x * Real.cos y + Real.cos x * Real.sin y) =
        (1 - Real.cos x) * Real.sin y + (1 - Real.cos y) * Real.sin x +
          (Real.sin x * Real.sin y - (1 - Real.cos x) * (1 - Real.cos y)) := by ring
    have t1 : 0 ≤ (1 - Real.cos x) * Real.sin y := mul_nonneg (by linarith) hsy
    have t2 : 0 ≤ (1 - Real.cos y) * Real.sin x := mul_nonneg (by linarith) hsx
    have t3 : (1 - Real.cos x) * (1 - Real.cos y) ≤ Real.sin x * Real.sin y :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hsx
    linarith
  · push Not at hxy
    have hcxy : Real.cos (x + y) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hxy.le (by linarith)
    have hsxy : 0 ≤ Real.sin (x + y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [threshold, threshold, threshold, abs_of_nonneg hcx, abs_of_nonneg hsx,
      abs_of_nonneg hcy, abs_of_nonneg hsy, abs_of_nonpos hcxy, abs_of_nonneg hsxy,
      Real.cos_add, Real.sin_add]
    have key : (Real.cos x + Real.sin x) + (Real.cos y + Real.sin y) - 1 -
        (-(Real.cos x * Real.cos y - Real.sin x * Real.sin y) +
          (Real.sin x * Real.cos y + Real.cos x * Real.sin y)) =
        (1 - Real.sin x) * Real.cos y + (1 - Real.sin y) * Real.cos x +
          (Real.cos x * Real.cos y - (1 - Real.sin x) * (1 - Real.sin y)) := by ring
    have hsx1 : Real.sin x ≤ 1 := Real.sin_le_one x
    have hsy1 : Real.sin y ≤ 1 := Real.sin_le_one y
    have t1 : 0 ≤ (1 - Real.sin x) * Real.cos y := mul_nonneg (by linarith) hcy
    have t2 : 0 ≤ (1 - Real.sin y) * Real.cos x := mul_nonneg (by linarith) hcx
    have t3 : (1 - Real.sin x) * (1 - Real.sin y) ≤ Real.cos x * Real.cos y :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hcx
    linarith

private lemma reduce_quarter (a : ℝ) :
    ∃ (k : ℤ) (x : ℝ), a = x + (k : ℝ) * (Real.pi / 2) ∧ 0 ≤ x ∧ x ≤ Real.pi / 2 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  set k : ℤ := ⌊a / (Real.pi / 2)⌋
  refine ⟨k, a - (k : ℝ) * (Real.pi / 2), by ring, ?_, ?_⟩
  · have h1 : (k : ℝ) ≤ a / (Real.pi / 2) := Int.floor_le _
    have h2 : (k : ℝ) * (Real.pi / 2) ≤ a := (le_div_iff₀ hpi).mp h1
    linarith
  · have h1 : a / (Real.pi / 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : a < ((k : ℝ) + 1) * (Real.pi / 2) := (div_lt_iff₀ hpi).mp h1
    linarith

private lemma threshold_subadditive (a b : ℝ) :
    threshold (a + b) + 1 ≤ threshold a + threshold b := by
  rcases reduce_quarter a with ⟨ka, x, ha, hx0, hx1⟩
  rcases reduce_quarter b with ⟨kb, y, hb, hy0, hy1⟩
  have hab : a + b = (x + y) + ((ka + kb : ℤ) : ℝ) * (Real.pi / 2) := by
    rw [ha, hb]; push_cast; ring
  rw [hab, ha, hb, threshold_add_int_mul_pi_div_two,
    threshold_add_int_mul_pi_div_two, threshold_add_int_mul_pi_div_two]
  exact threshold_subadditive_quarter hx0 hx1 hy0 hy1

/-! ### Section 2: 2D Separating Axis Theorem via Fourier-Motzkin -/

private lemma openSq_add_pi_div_two (c : Vec) (t : ℝ) :
    openSq c (t + Real.pi / 2) = openSq c t := by
  ext p
  simp only [openSq, Set.mem_ofPred_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · have : (p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t =
        -((p.2 - c.2) * -Real.sin t - (p.1 - c.1) * Real.cos t) := by ring
    rwa [this, abs_neg]
  · have : (p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t =
        (p.1 - c.1) * -Real.sin t + (p.2 - c.2) * Real.cos t := by ring
    rwa [this]
  · have : (p.1 - c.1) * -Real.sin t + (p.2 - c.2) * Real.cos t =
        (p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t := by ring
    rwa [this]
  · have : (p.2 - c.2) * -Real.sin t - (p.1 - c.1) * Real.cos t =
        -((p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t) := by ring
    rwa [this, abs_neg]

private lemma openSq_add_int_mul_pi_div_two (c : Vec) (t : ℝ) (m : ℤ) :
    openSq c (t + (m : ℝ) * (Real.pi / 2)) = openSq c t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + (((k : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) =
        (t + ((k : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    rw [h, openSq_add_pi_div_two, ih]
  | pred k ih =>
    have h : t + ((-(k : ℤ) : ℤ) : ℝ) * (Real.pi / 2) =
        (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    rw [← ih, h, openSq_add_pi_div_two]

private lemma exists_common_point_fm {c s w1 w2 : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hw1 : |w1| < (1 + c + s) / 2)
    (hw2 : |w2| < (1 + c + s) / 2)
    (hwu : |c * w1 + s * w2| < (1 + c + s) / 2)
    (hwv : |-s * w1 + c * w2| < (1 + c + s) / 2) :
    ∃ x y : ℝ, |x| < 1 / 2 ∧ |y| < 1 / 2 ∧
      |c * (x - w1) + s * (y - w2)| < 1 / 2 ∧
      |-s * (x - w1) + c * (y - w2)| < 1 / 2 := by
  by_cases hs0 : s = 0
  · have hc1 : c = 1 := by nlinarith [hc, hs0, hcs]
    rw [hs0, hc1] at hw1 hw2 hwu hwv ⊢
    rw [abs_lt] at hw1 hw2
    refine ⟨w1 / 2, w2 / 2, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  by_cases hc0 : c = 0
  · have hs1 : s = 1 := by nlinarith [hs, hc0, hcs]
    rw [hc0, hs1] at hw1 hw2 hwu hwv ⊢
    rw [abs_lt] at hw1 hw2
    refine ⟨w1 / 2, w2 / 2, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  set wu := c * w1 + s * w2
  set wv := -s * w1 + c * w2
  have hw1_eq : w1 = c * wu - s * wv := by
    dsimp only [wu, wv]; linear_combination -w1 * hcs
  have hw2_eq : w2 = s * wu + c * wv := by
    dsimp only [wu, wv]; linear_combination -w2 * hcs
  have hw1' := abs_lt.mp hw1
  have hw2' := abs_lt.mp hw2
  have hwu' := abs_lt.mp hwu
  have hwv' := abs_lt.mp hwv
  set xl0 : ℝ := -(1 / 2)
  set xl1 : ℝ := w1 - (c + s) / 2
  set xl2 : ℝ := (wu - (1 + s) / 2) / c
  set xl3 : ℝ := -(wv + (1 + c) / 2) / s
  set xu0 : ℝ := 1 / 2
  set xu1 : ℝ := w1 + (c + s) / 2
  set xu2 : ℝ := (wu + (1 + s) / 2) / c
  set xu3 : ℝ := (-wv + (1 + c) / 2) / s
  have h00 : xl0 < xu0 := by dsimp only [xl0, xu0]; linarith
  have h01 : xl0 < xu1 := by dsimp only [xl0, xu1]; linarith
  have h02 : xl0 < xu2 := by
    dsimp only [xl0, xu2]; rw [lt_div_iff₀ hcpos]; linarith
  have h03 : xl0 < xu3 := by
    dsimp only [xl0, xu3]; rw [lt_div_iff₀ hspos]; linarith
  have h10 : xl1 < xu0 := by dsimp only [xl1, xu0]; linarith
  have h11 : xl1 < xu1 := by dsimp only [xl1, xu1]; linarith
  have h12 : xl1 < xu2 := by
    dsimp only [xl1, xu2]; rw [lt_div_iff₀ hcpos]
    have hsw2 := mul_lt_mul_of_pos_left hw2'.1 hspos
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hcpos
    dsimp only [wu]; linarith
  have h13 : xl1 < xu3 := by
    dsimp only [xl1, xu3]; rw [lt_div_iff₀ hspos]
    have hcw2 := mul_lt_mul_of_pos_left hw2'.2 hcpos
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hspos
    dsimp only [wv]; linarith
  have h20 : xl2 < xu0 := by
    dsimp only [xl2, xu0]; rw [div_lt_iff₀ hcpos]; linarith
  have h21 : xl2 < xu1 := by
    dsimp only [xl2, xu1]; rw [div_lt_iff₀ hcpos]
    have hsw2 := mul_lt_mul_of_pos_left hw2'.2 hspos
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hcpos
    dsimp only [wu]; linarith
  have h22 : xl2 < xu2 := by
    dsimp only [xl2, xu2]; rw [div_lt_div_iff_of_pos_right hcpos]; linarith
  have h23 : xl2 < xu3 := by
    dsimp only [xl2, xu3]; rw [div_lt_div_iff₀ hcpos hspos]
    linarith [hw2_eq, hw2'.2, hcs]
  have h30 : xl3 < xu0 := by
    dsimp only [xl3, xu0]; rw [div_lt_iff₀ hspos]; linarith
  have h31 : xl3 < xu1 := by
    dsimp only [xl3, xu1]; rw [div_lt_iff₀ hspos]
    have hcw2 := mul_lt_mul_of_pos_left hw2'.1 hcpos
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hspos
    dsimp only [wv]; linarith
  have h32 : xl3 < xu2 := by
    dsimp only [xl3, xu2]; rw [div_lt_div_iff₀ hspos hcpos]
    linarith [hw2_eq, hw2'.1, hcs]
  have h33 : xl3 < xu3 := by
    dsimp only [xl3, xu3]; rw [div_lt_div_iff_of_pos_right hspos]; linarith
  set XL := max (max xl0 xl1) (max xl2 xl3)
  set XU := min (min xu0 xu1) (min xu2 xu3)
  have hXLU : XL < XU := by
    simp only [XL, XU, lt_min_iff, max_lt_iff]
    exact ⟨⟨⟨⟨h00, h10⟩, ⟨h20, h30⟩⟩, ⟨⟨h01, h11⟩, ⟨h21, h31⟩⟩⟩,
           ⟨⟨⟨h02, h12⟩, ⟨h22, h32⟩⟩, ⟨⟨h03, h13⟩, ⟨h23, h33⟩⟩⟩⟩
  set x := (XL + XU) / 2
  have hxL : XL < x := by dsimp only [x]; linarith
  have hxU : x < XU := by dsimp only [x]; linarith
  have hxl0 : xl0 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hxL
  have hxl1 : xl1 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hxL
  have hxl2 : xl2 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hxL
  have hxl3 : xl3 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hxL
  have hxu0 : x < xu0 := lt_of_lt_of_le hxU (le_trans (min_le_left _ _) (min_le_left _ _))
  have hxu1 : x < xu1 := lt_of_lt_of_le hxU (le_trans (min_le_left _ _) (min_le_right _ _))
  have hxu2 : x < xu2 := lt_of_lt_of_le hxU (le_trans (min_le_right _ _) (min_le_left _ _))
  have hxu3 : x < xu3 := lt_of_lt_of_le hxU (le_trans (min_le_right _ _) (min_le_right _ _))
  have hxl2' : wu - (1 + s) / 2 < c * x := by linarith [(div_lt_iff₀ hcpos).mp hxl2]
  have hxu2' : c * x < wu + (1 + s) / 2 := by linarith [(lt_div_iff₀ hcpos).mp hxu2]
  have hxl3' : -(wv + (1 + c) / 2) < s * x := by linarith [(div_lt_iff₀ hspos).mp hxl3]
  have hxu3' : s * x < -wv + (1 + c) / 2 := by linarith [(lt_div_iff₀ hspos).mp hxu3]
  set yl0 : ℝ := -(1 / 2)
  set yl1 : ℝ := (wu - 1 / 2 - c * x) / s
  set yl2 : ℝ := (wv - 1 / 2 + s * x) / c
  set yu0 : ℝ := 1 / 2
  set yu1 : ℝ := (wu + 1 / 2 - c * x) / s
  set yu2 : ℝ := (wv + 1 / 2 + s * x) / c
  have hy00 : yl0 < yu0 := by dsimp only [yl0, yu0]; linarith
  have hy01 : yl0 < yu1 := by dsimp only [yl0, yu1]; rw [lt_div_iff₀ hspos]; linarith
  have hy02 : yl0 < yu2 := by dsimp only [yl0, yu2]; rw [lt_div_iff₀ hcpos]; linarith
  have hy10 : yl1 < yu0 := by dsimp only [yl1, yu0]; rw [div_lt_iff₀ hspos]; linarith
  have hy11 : yl1 < yu1 := by
    dsimp only [yl1, yu1]; rw [div_lt_div_iff_of_pos_right hspos]; linarith
  have hy12 : yl1 < yu2 := by
    dsimp only [yl1, yu2]; rw [div_lt_div_iff₀ hspos hcpos]
    dsimp only [xl1] at hxl1
    have hkey : c * (wu - 1 / 2 - c * x) - s * (wv + 1 / 2 + s * x) =
        (c * wu - s * wv) - (c ^ 2 + s ^ 2) * x - (c + s) / 2 := by ring
    rw [← hw1_eq, hcs] at hkey
    linarith
  have hy20 : yl2 < yu0 := by dsimp only [yl2, yu0]; rw [div_lt_iff₀ hcpos]; linarith
  have hy21 : yl2 < yu1 := by
    dsimp only [yl2, yu1]; rw [div_lt_div_iff₀ hcpos hspos]
    dsimp only [xu1] at hxu1
    have hkey : s * (wv - 1 / 2 + s * x) - c * (wu + 1 / 2 - c * x) =
        -(c * wu - s * wv) + (c ^ 2 + s ^ 2) * x - (c + s) / 2 := by ring
    rw [← hw1_eq, hcs] at hkey
    linarith
  have hy22 : yl2 < yu2 := by
    dsimp only [yl2, yu2]; rw [div_lt_div_iff_of_pos_right hcpos]; linarith
  set YL := max yl0 (max yl1 yl2)
  set YU := min yu0 (min yu1 yu2)
  have hYLU : YL < YU := by
    simp only [YL, YU, lt_min_iff, max_lt_iff]
    exact ⟨⟨hy00, ⟨hy10, hy20⟩⟩, ⟨⟨hy01, ⟨hy11, hy21⟩⟩, ⟨hy02, ⟨hy12, hy22⟩⟩⟩⟩
  set y := (YL + YU) / 2
  have hyL : YL < y := by dsimp only [y]; linarith
  have hyU : y < YU := by dsimp only [y]; linarith
  have hyl0 : yl0 < y := lt_of_le_of_lt (le_max_left _ _) hyL
  have hyl1 : yl1 < y := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hyL
  have hyl2 : yl2 < y := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hyL
  have hyu0 : y < yu0 := lt_of_lt_of_le hyU (min_le_left _ _)
  have hyu1 : y < yu1 := lt_of_lt_of_le hyU (le_trans (min_le_right _ _) (min_le_left _ _))
  have hyu2 : y < yu2 := lt_of_lt_of_le hyU (le_trans (min_le_right _ _) (min_le_right _ _))
  have hyl1' : wu - 1 / 2 - c * x < s * y := by linarith [(div_lt_iff₀ hspos).mp hyl1]
  have hyu1' : s * y < wu + 1 / 2 - c * x := by linarith [(lt_div_iff₀ hspos).mp hyu1]
  have hyl2' : wv - 1 / 2 + s * x < c * y := by linarith [(div_lt_iff₀ hcpos).mp hyl2]
  have hyu2' : c * y < wv + 1 / 2 + s * x := by linarith [(lt_div_iff₀ hcpos).mp hyu2]
  refine ⟨x, y, abs_lt.mpr ⟨hxl0, hxu0⟩, abs_lt.mpr ⟨hyl0, hyu0⟩, ?_, ?_⟩
  · rw [abs_lt]; dsimp only [wu, xl0, xu0, yl0, yu0] at hyl1' hyu1' ⊢; constructor <;> linarith
  · rw [abs_lt]; dsimp only [wv, xl0, xu0, yl0, yu0] at hyl2' hyu2' ⊢; constructor <;> linarith

private lemma exists_separating_branch {P Q : Vec} {α β : ℝ}
    (hdisj : Disjoint (openSq P α) (openSq Q β)) :
    ∃ n : Vec, (IsAxis α n ∨ IsAxis β n) ∧
      threshold (β - α) ≤ dot (Q - P) n := by
  rcases reduce_quarter (β - α) with ⟨k, δ, hδ, hδ0, hδ1⟩
  have hcosδ : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ1⟩
  have hsinδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  have hthr : threshold (β - α) = (1 + Real.cos δ + Real.sin δ) / 2 := by
    rw [hδ, threshold_add_int_mul_pi_div_two]
    simp only [threshold, abs_of_nonneg hcosδ, abs_of_nonneg hsinδ]
  set d : Vec := Q - P
  set w1 : ℝ := d.1 * Real.cos α + d.2 * Real.sin α
  set w2 : ℝ := d.2 * Real.cos α - d.1 * Real.sin α
  set wu : ℝ := Real.cos δ * w1 + Real.sin δ * w2
  set wv : ℝ := -Real.sin δ * w1 + Real.cos δ * w2
  have hwu_eq : wu = d.1 * Real.cos (α + δ) + d.2 * Real.sin (α + δ) := by
    simp only [wu, w1, w2, Real.cos_add, Real.sin_add]; ring
  have hwv_eq : wv = d.2 * Real.cos (α + δ) - d.1 * Real.sin (α + δ) := by
    simp only [wv, w1, w2, Real.cos_add, Real.sin_add]; ring
  have hnot : ¬ (|w1| < (1 + Real.cos δ + Real.sin δ) / 2 ∧
      |w2| < (1 + Real.cos δ + Real.sin δ) / 2 ∧
      |wu| < (1 + Real.cos δ + Real.sin δ) / 2 ∧
      |wv| < (1 + Real.cos δ + Real.sin δ) / 2) := by
    rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨x, y, hx, hy, hxu, hyv⟩ :=
      exists_common_point_fm hcosδ hsinδ (Real.cos_sq_add_sin_sq δ) h1 h2 h3 h4
    set p : Vec := (P.1 + x * Real.cos α - y * Real.sin α,
                    P.2 + x * Real.sin α + y * Real.cos α)
    have hpP : p ∈ openSq P α := by
      refine ⟨?_, ?_⟩
      · have : (p.1 - P.1) * Real.cos α + (p.2 - P.2) * Real.sin α = x := by
          dsimp only [p]; linear_combination x * Real.cos_sq_add_sin_sq α
        rwa [this]
      · have : (p.2 - P.2) * Real.cos α - (p.1 - P.1) * Real.sin α = y := by
          dsimp only [p]; linear_combination y * Real.cos_sq_add_sin_sq α
        rwa [this]
    have hβeq : β = (α + δ) + (k : ℝ) * (Real.pi / 2) := by linarith
    have hpQ : p ∈ openSq Q β := by
      rw [hβeq, openSq_add_int_mul_pi_div_two]
      refine ⟨?_, ?_⟩
      · have : (p.1 - Q.1) * Real.cos (α + δ) + (p.2 - Q.2) * Real.sin (α + δ) =
            Real.cos δ * (x - w1) + Real.sin δ * (y - w2) := by
          dsimp only [p, w1, w2, d, Prod.fst_sub, Prod.snd_sub]
          rw [Real.cos_add, Real.sin_add]
          linear_combination (x * Real.cos δ + y * Real.sin δ) * Real.cos_sq_add_sin_sq α
        rwa [this]
      · have : (p.2 - Q.2) * Real.cos (α + δ) - (p.1 - Q.1) * Real.sin (α + δ) =
            -Real.sin δ * (x - w1) + Real.cos δ * (y - w2) := by
          dsimp only [p, w1, w2, d, Prod.fst_sub, Prod.snd_sub]
          rw [Real.cos_add, Real.sin_add]
          linear_combination (-x * Real.sin δ + y * Real.cos δ) * Real.cos_sq_add_sin_sq α
        rwa [this]
    exact Set.disjoint_left.mp hdisj hpP hpQ
  have hge : threshold (β - α) ≤ |w1| ∨ threshold (β - α) ≤ |w2| ∨
      threshold (β - α) ≤ |wu| ∨ threshold (β - α) ≤ |wv| := by
    rw [hthr]; by_contra h; push Not at h
    exact hnot ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hneg_unit : ∀ t : ℝ, (-(unitVec t).1, -(unitVec t).2) =
      unitVec (t + ((2 : ℤ) : ℝ) * (Real.pi / 2)) := by
    intro t
    have h2 : t + ((2 : ℤ) : ℝ) * (Real.pi / 2) = t + Real.pi := by push_cast; ring
    simp only [unitVec, h2, Real.cos_add_pi, Real.sin_add_pi]
  have hrot_unit : ∀ t : ℝ, (-Real.sin t, Real.cos t) =
      unitVec (t + ((1 : ℤ) : ℝ) * (Real.pi / 2)) := by
    intro t
    have h1 : t + ((1 : ℤ) : ℝ) * (Real.pi / 2) = t + Real.pi / 2 := by push_cast; ring
    simp only [unitVec, h1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hrot3_unit : ∀ t : ℝ, (Real.sin t, -Real.cos t) =
      unitVec (t + ((3 : ℤ) : ℝ) * (Real.pi / 2)) := by
    intro t
    have h3 : t + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (t + Real.pi / 2) + Real.pi := by push_cast; ring
    simp only [unitVec, h3, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
  have hβ_axis : ∀ m : ℤ, IsAxis β (unitVec ((α + δ) + (m : ℝ) * (Real.pi / 2))) := by
    intro m
    refine ⟨m - k, ?_⟩
    congr 1; push_cast; linarith
  rcases hge with h1 | h2 | h3 | h4
  · rcases le_abs.mp h1 with h1p | h1n
    · refine ⟨unitVec α, Or.inl ⟨0, by simp⟩, ?_⟩
      have : dot (Q - P) (unitVec α) = w1 := by simp only [dot, unitVec, w1, d]
      linarith
    · refine ⟨unitVec (α + ((2 : ℤ) : ℝ) * (Real.pi / 2)), Or.inl ⟨2, rfl⟩, ?_⟩
      rw [← hneg_unit α]
      have : dot (Q - P) (-(unitVec α).1, -(unitVec α).2) = -w1 := by
        simp only [dot, unitVec, w1, d]; ring
      linarith
  · rcases le_abs.mp h2 with h2p | h2n
    · refine ⟨unitVec (α + ((1 : ℤ) : ℝ) * (Real.pi / 2)), Or.inl ⟨1, rfl⟩, ?_⟩
      rw [← hrot_unit α]
      have : dot (Q - P) (-Real.sin α, Real.cos α) = w2 := by
        simp only [dot, w2, d]; ring
      linarith
    · refine ⟨unitVec (α + ((3 : ℤ) : ℝ) * (Real.pi / 2)), Or.inl ⟨3, rfl⟩, ?_⟩
      rw [← hrot3_unit α]
      have : dot (Q - P) (Real.sin α, -Real.cos α) = -w2 := by
        simp only [dot, w2, d]; ring
      linarith
  · rcases le_abs.mp h3 with h3p | h3n
    · refine ⟨unitVec (α + δ), Or.inr (by simpa using hβ_axis 0), ?_⟩
      have : dot (Q - P) (unitVec (α + δ)) = wu := by
        rw [hwu_eq]; simp only [dot, unitVec, d]
      linarith
    · refine ⟨unitVec ((α + δ) + ((2 : ℤ) : ℝ) * (Real.pi / 2)), Or.inr (hβ_axis 2), ?_⟩
      rw [← hneg_unit (α + δ)]
      have : dot (Q - P) (-(unitVec (α + δ)).1, -(unitVec (α + δ)).2) = -wu := by
        rw [hwu_eq]; simp only [dot, unitVec, d]; ring
      linarith
  · rcases le_abs.mp h4 with h4p | h4n
    · refine ⟨unitVec ((α + δ) + ((1 : ℤ) : ℝ) * (Real.pi / 2)), Or.inr (hβ_axis 1), ?_⟩
      rw [← hrot_unit (α + δ)]
      have : dot (Q - P) (-Real.sin (α + δ), Real.cos (α + δ)) = wv := by
        rw [hwv_eq]; simp only [dot, d]; ring
      linarith
    · refine ⟨unitVec ((α + δ) + ((3 : ℤ) : ℝ) * (Real.pi / 2)), Or.inr (hβ_axis 3), ?_⟩
      rw [← hrot3_unit (α + δ)]
      have : dot (Q - P) (Real.sin (α + δ), -Real.cos (α + δ)) = -wv := by
        rw [hwv_eq]; simp only [dot, d]; ring
      linarith

/-! ### Section 3: Non-obtuse triangle bounds and compact minimizer -/

private lemma normSq_ge_one_of_dot {d n : Vec} (hn : normSq n = 1) (hd : 1 ≤ dot d n) :
    1 ≤ normSq d := by
  have h := dot_sq_add_det_sq d n
  rw [hn] at h
  nlinarith [sq_nonneg (det d n)]

private lemma nonobtuse_long_side_area {x y z : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : z ≤ x + y) (hyz : x ≤ y + z) (hzx : y ≤ z + x)
    (hbig : 2 ≤ x ∨ 2 ≤ y ∨ 2 ≤ z) :
    4 ≤ 4 * x * y - (x + y - z) ^ 2 := by
  have hsym : ∀ a b c : ℝ, 1 ≤ a → 1 ≤ b → 2 ≤ c → a ≤ c → b ≤ c → c ≤ a + b →
      4 ≤ 4 * a * b - (a + b - c) ^ 2 := by
    intro a b c ha hb hc hac hbc hcab
    by_cases h2 : max a b ≤ 2
    · have ha2 : a ≤ 2 := le_trans (le_max_left _ _) h2
      have hb2 : b ≤ 2 := le_trans (le_max_right _ _) h2
      have hsub : (a + b - c) ^ 2 ≤ (a + b - 2) ^ 2 := by nlinarith
      have hab : (a - b) ^ 2 ≤ 4 * (a - 1) + 4 * (b - 1) := by
        by_cases hle : a ≤ b <;> nlinarith
      nlinarith
    · push Not at h2
      rcases lt_max_iff.mp h2 with ha2 | hb2
      · have hsub : (a + b - c) ^ 2 ≤ b ^ 2 := by nlinarith
        nlinarith
      · have hsub : (a + b - c) ^ 2 ≤ a ^ 2 := by nlinarith
        nlinarith
  have hident1 : 4 * x * y - (x + y - z) ^ 2 = 4 * y * z - (y + z - x) ^ 2 := by ring
  have hident2 : 4 * x * y - (x + y - z) ^ 2 = 4 * z * x - (z + x - y) ^ 2 := by ring
  rcases le_total x y with hxy_le | hyx_le
  · rcases le_total y z with hyz_le | hzy_le
    · have hz2 : 2 ≤ z := by rcases hbig with h | h | h <;> linarith
      exact hsym x y z hx hy hz2 (by linarith) hyz_le hxy
    · have hy2 : 2 ≤ y := by rcases hbig with h | h | h <;> linarith
      rw [hident2]
      exact hsym z x y hz hx hy2 hzy_le hxy_le hzx
  · rcases le_total x z with hxz_le | hzx_le
    · have hz2 : 2 ≤ z := by rcases hbig with h | h | h <;> linarith
      exact hsym x y z hx hy hz2 hxz_le (by linarith) hxy
    · have hx2 : 2 ≤ x := by rcases hbig with h | h | h <;> linarith
      rw [hident1]
      exact hsym y z x hy hz hx2 hyx_le hzx_le hyz

private lemma acute_and_bounded {P2 P3 : Vec}
    (h1 : 1 ≤ normSq P2) (h2 : 1 ≤ normSq (P3 - P2)) (h3 : 1 ≤ normSq (-P3))
    (ha1 : 0 ≤ dot P2 P3)
    (ha2 : 0 ≤ dot (-P2) (P3 - P2))
    (ha3 : 0 ≤ dot (-P3) (P2 - P3))
    (hd0 : 0 ≤ det P2 P3) (hd1 : det P2 P3 < 1) :
    normSq P2 < 2 ∧ normSq (P3 - P2) < 2 ∧ normSq (-P3) < 2 ∧
    0 < det P2 P3 ∧
    0 < dot P2 P3 ∧ 0 < dot (-P2) (P3 - P2) ∧ 0 < dot (-P3) (P2 - P3) := by
  set x := normSq P2
  set y := normSq (-P3)
  set z := normSq (P3 - P2)
  have hdot1 : 2 * dot P2 P3 = x + y - z := by
    simp only [x, y, z, dot, normSq, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
  have hdot2 : 2 * dot (-P2) (P3 - P2) = x + z - y := by
    simp only [x, y, z, dot, normSq, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
  have hdot3 : 2 * dot (-P3) (P2 - P3) = y + z - x := by
    simp only [x, y, z, dot, normSq, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
  have harea : 4 * det P2 P3 ^ 2 = 4 * x * y - (x + y - z) ^ 2 := by
    simp only [x, y, z, det, normSq, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
  have hxy : z ≤ x + y := by linarith
  have hyz : x ≤ y + z := by linarith
  have hzx : y ≤ z + x := by linarith
  have hdet_sq_lt : det P2 P3 ^ 2 < 1 := by nlinarith [hd0, hd1]
  have hlt4 : 4 * x * y - (x + y - z) ^ 2 < 4 := by linarith
  have hno2 : ¬ (2 ≤ x ∨ 2 ≤ y ∨ 2 ≤ z) := by
    intro hbig
    linarith [nonobtuse_long_side_area h1 h3 h2 hxy hyz hzx hbig]
  push Not at hno2
  have hpos_det : 0 < det P2 P3 := by
    have h4pos : 0 < 4 * x * y - (x + y - z) ^ 2 := by
      have hsub : (x + y - z) ^ 2 ≤ (x + y - 1) ^ 2 := by
        have h1' : 0 ≤ x + y - z := by linarith
        have h2' : x + y - z ≤ x + y - 1 := by linarith
        nlinarith [h1', h2']
      have hdiff : 4 * x * y - (x + y - 1) ^ 2 =
          2 * (x - 1) + 2 * (y - 1) - (x - y) ^ 2 + 3 := by ring
      have hxy_sq : (x - y) ^ 2 < 1 := by
        have hx1 : 1 ≤ x := h1
        have hx2 : x < 2 := hno2.1
        have hy1 : 1 ≤ y := h3
        have hy2 : y < 2 := hno2.2.1
        have hpos_p : 0 < (1 - (x - y)) * (1 + (x - y)) :=
          mul_pos (by linarith) (by linarith)
        have hident_p : (1 - (x - y)) * (1 + (x - y)) = 1 - (x - y) ^ 2 := by ring
        linarith
      linarith
    exact lt_of_le_of_ne hd0 (fun h0 => by rw [← h0] at harea; linarith)
  have ha1_pos : 0 < dot P2 P3 := by
    by_contra h
    have h0 : dot P2 P3 = 0 := by linarith
    have hxy0 : x + y - z = 0 := by linarith
    have hxy1 : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le h1 h3
    rw [hxy0] at harea
    linarith
  have ha2_pos : 0 < dot (-P2) (P3 - P2) := by
    by_contra h
    have h0 : dot (-P2) (P3 - P2) = 0 := by linarith
    have hxz0 : x + z - y = 0 := by linarith
    have hxz1 : 1 ≤ x * z := one_le_mul_of_one_le_of_one_le h1 h2
    have harea2 : 4 * det P2 P3 ^ 2 = 4 * x * z - (x + z - y) ^ 2 := by rw [harea]; ring
    rw [hxz0] at harea2
    linarith
  have ha3_pos : 0 < dot (-P3) (P2 - P3) := by
    by_contra h
    have h0 : dot (-P3) (P2 - P3) = 0 := by linarith
    have hyz0 : y + z - x = 0 := by linarith
    have hyz1 : 1 ≤ y * z := one_le_mul_of_one_le_of_one_le h3 h2
    have harea3 : 4 * det P2 P3 ^ 2 = 4 * y * z - (y + z - x) ^ 2 := by rw [harea]; ring
    rw [hyz0] at harea3
    linarith
  exact ⟨hno2.1, hno2.2.2, hno2.2.1, hpos_det, ha1_pos, ha2_pos, ha3_pos⟩

/-! ### Section 4: First-order optimality and explicit 4D Farkas multipliers -/

private lemma halfplane_ray {g m : Vec} (hm : normSq m = 1)
    (hopt : ∀ w : Vec, 0 ≤ dot w m → 0 ≤ dot w g) :
    g = (dot g m * m.1, dot g m * m.2) ∧ 0 ≤ dot g m := by
  have hm_ge : 0 ≤ dot m g := hopt m (by simp only [dot, normSq] at hm ⊢; linarith)
  have hrot1 : 0 ≤ dot (rot90 m) g := hopt (rot90 m) (by simp only [dot, rot90]; linarith)
  have hrot2 : 0 ≤ dot (-rot90 m) g := hopt (-rot90 m) (by
    simp only [dot, rot90, Prod.fst_neg, Prod.snd_neg]; linarith)
  have hrot0 : dot (rot90 m) g = 0 := by
    simp only [dot, rot90, Prod.fst_neg, Prod.snd_neg] at hrot1 hrot2 ⊢; linarith
  have hgm : dot g m = dot m g := by simp only [dot]; ring
  refine ⟨Prod.ext ?_ ?_, by linarith⟩
  · simp only [dot, rot90, normSq] at hm hrot0 ⊢
    linear_combination -g.1 * hm - m.2 * hrot0
  · simp only [dot, rot90, normSq] at hm hrot0 ⊢
    linear_combination -g.2 * hm + m.1 * hrot0

private lemma first_order_opt
    {n1 n2 n3 : Vec} {H1 H2 H3 D0 : ℝ} {P2 P3 : Vec}
    (hKmin : ∀ Q2 Q3 : Vec,
      H1 ≤ dot Q2 n1 → H2 ≤ dot (Q3 - Q2) n2 → H3 ≤ dot (-Q3) n3 →
      0 ≤ dot Q2 Q3 → 0 ≤ dot (-Q2) (Q3 - Q2) → 0 ≤ dot (-Q3) (Q2 - Q3) →
      0 ≤ det Q2 Q3 → det Q2 Q3 ≤ D0 →
      det P2 P3 ≤ det Q2 Q3)
    (h1 : H1 ≤ dot P2 n1) (h2 : H2 ≤ dot (P3 - P2) n2) (h3 : H3 ≤ dot (-P3) n3)
    (ha1 : 0 < dot P2 P3) (ha2 : 0 < dot (-P2) (P3 - P2)) (ha3 : 0 < dot (-P3) (P2 - P3))
    (hd0 : 0 < det P2 P3) (hd_le : det P2 P3 ≤ D0)
    (v1 v2 : Vec)
    (hv1 : dot P2 n1 = H1 → 0 ≤ dot v1 n1)
    (hv2 : dot (P3 - P2) n2 = H2 → 0 ≤ dot (v2 - v1) n2)
    (hv3 : dot (-P3) n3 = H3 → 0 ≤ dot (-v2) n3) :
    0 ≤ det v1 P3 + det P2 v2 := by
  by_contra hneg
  push Not at hneg
  set dg := det v1 P3 + det P2 v2
  have hquad_pos : ∀ a b c : ℝ, 0 < a → ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ →
      0 < a + b * t + c * t ^ 2 := by
    intro a b c ha
    set M := |b| + |c| + 1
    have hM : 0 < M := by positivity
    refine ⟨min 1 (a / (2 * M)), by positivity, fun t ht0 ht1 => ?_⟩
    have ht_le1 : t ≤ 1 := le_trans ht1 (min_le_left _ _)
    have ht_lea : t ≤ a / (2 * M) := le_trans ht1 (min_le_right _ _)
    have hbt : |b * t| ≤ |b| * t := by rw [abs_mul, abs_of_pos ht0]
    have hct : |c * t ^ 2| ≤ |c| * t := by
      rw [abs_mul, abs_pow, abs_of_pos ht0]
      have ht2 : t ^ 2 ≤ t := by nlinarith [ht0, ht_le1]
      exact mul_le_mul_of_nonneg_left ht2 (abs_nonneg c)
    have hsum : (|b| + |c|) * t ≤ a / 2 := by
      have : M * t ≤ a / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp ht_lea
        linarith
      nlinarith [ht0, this]
    have h1' := (abs_le.mp hbt).1
    have h2' := (abs_le.mp hct).1
    linarith
  have hlin_ge : ∀ a b H : ℝ, H ≤ a → (a = H → 0 ≤ b) →
      ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → H ≤ a + t * b := by
    intro a b H ha hab
    by_cases heq : a = H
    · exact ⟨1, one_pos, fun t ht _ => by linarith [mul_nonneg ht.le (hab heq)]⟩
    · have hlt : H < a := lt_of_le_of_ne ha (Ne.symm heq)
      refine ⟨(a - H) / (|b| + 1), by positivity, fun t ht0 ht1 => ?_⟩
      have h1' : t * (|b| + 1) ≤ a - H := (le_div_iff₀ (by positivity : (0 : ℝ) < |b| + 1)).mp ht1
      have h2' : -(t * |b|) ≤ t * b := by
        have hb := (abs_le.mp (le_refl |b|)).1
        have := mul_le_mul_of_nonneg_left hb ht0.le
        linarith
      linarith
  obtain ⟨t1, ht1, hL1⟩ := hlin_ge (dot P2 n1) (dot v1 n1) H1 h1 hv1
  obtain ⟨t2, ht2, hL2⟩ := hlin_ge (dot (P3 - P2) n2) (dot (v2 - v1) n2) H2 h2 hv2
  obtain ⟨t3, ht3, hL3⟩ := hlin_ge (dot (-P3) n3) (dot (-v2) n3) H3 h3 hv3
  obtain ⟨ta1, hta1, hA1⟩ := hquad_pos (dot P2 P3) (dot v1 P3 + dot P2 v2) (dot v1 v2) ha1
  obtain ⟨ta2, hta2, hA2⟩ := hquad_pos (dot (-P2) (P3 - P2))
    (dot (-v1) (P3 - P2) + dot (-P2) (v2 - v1)) (dot (-v1) (v2 - v1)) ha2
  obtain ⟨ta3, hta3, hA3⟩ := hquad_pos (dot (-P3) (P2 - P3))
    (dot (-v2) (P2 - P3) + dot (-P3) (v1 - v2)) (dot (-v2) (v1 - v2)) ha3
  obtain ⟨tdp, htdp, hDp⟩ := hquad_pos (det P2 P3) dg (det v1 v2) hd0
  set tdec := (-dg) / (2 * (|det v1 v2| + 1))
  have hndg : 0 < -dg := by linarith
  have htdec : 0 < tdec := by positivity
  set t := min (min (min t1 t2) (min t3 tdec)) (min (min ta1 ta2) (min ta3 tdp))
  have ht : 0 < t := by positivity
  have hQ1 : H1 ≤ dot (P2 + (t * v1.1, t * v1.2)) n1 := by
    have : dot (P2 + (t * v1.1, t * v1.2)) n1 = dot P2 n1 + t * dot v1 n1 := by
      simp only [dot, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; exact hL1 t ht (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hQ2 : H2 ≤ dot ((P3 + (t * v2.1, t * v2.2)) - (P2 + (t * v1.1, t * v1.2))) n2 := by
    have : dot ((P3 + (t * v2.1, t * v2.2)) - (P2 + (t * v1.1, t * v1.2))) n2 =
        dot (P3 - P2) n2 + t * dot (v2 - v1) n2 := by
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact hL2 t ht (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hQ3 : H3 ≤ dot (-(P3 + (t * v2.1, t * v2.2))) n3 := by
    have : dot (-(P3 + (t * v2.1, t * v2.2))) n3 = dot (-P3) n3 + t * dot (-v2) n3 := by
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring
    rw [this]; exact hL3 t ht (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hQA1 : 0 ≤ dot (P2 + (t * v1.1, t * v1.2)) (P3 + (t * v2.1, t * v2.2)) := by
    have : dot (P2 + (t * v1.1, t * v1.2)) (P3 + (t * v2.1, t * v2.2)) =
        dot P2 P3 + (dot v1 P3 + dot P2 v2) * t + dot v1 v2 * t ^ 2 := by
      simp only [dot, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; exact le_of_lt (hA1 t ht (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hQA2 : 0 ≤ dot (-(P2 + (t * v1.1, t * v1.2)))
      ((P3 + (t * v2.1, t * v2.2)) - (P2 + (t * v1.1, t * v1.2))) := by
    have : dot (-(P2 + (t * v1.1, t * v1.2)))
        ((P3 + (t * v2.1, t * v2.2)) - (P2 + (t * v1.1, t * v1.2))) =
        dot (-P2) (P3 - P2) + (dot (-v1) (P3 - P2) + dot (-P2) (v2 - v1)) * t +
        dot (-v1) (v2 - v1) * t ^ 2 := by
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_neg, Prod.snd_neg]; ring
    rw [this]; exact le_of_lt (hA2 t ht (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
  have hQA3 : 0 ≤ dot (-(P3 + (t * v2.1, t * v2.2)))
      ((P2 + (t * v1.1, t * v1.2)) - (P3 + (t * v2.1, t * v2.2))) := by
    have : dot (-(P3 + (t * v2.1, t * v2.2)))
        ((P2 + (t * v1.1, t * v1.2)) - (P3 + (t * v2.1, t * v2.2))) =
        dot (-P3) (P2 - P3) + (dot (-v2) (P2 - P3) + dot (-P3) (v1 - v2)) * t +
        dot (-v2) (v1 - v2) * t ^ 2 := by
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_neg, Prod.snd_neg]; ring
    rw [this]; exact le_of_lt (hA3 t ht (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hdet_eq : det (P2 + (t * v1.1, t * v1.2)) (P3 + (t * v2.1, t * v2.2)) =
      det P2 P3 + dg * t + det v1 v2 * t ^ 2 := by
    simp only [dg, det, Prod.fst_add, Prod.snd_add]; ring
  have hQdp : 0 ≤ det (P2 + (t * v1.1, t * v1.2)) (P3 + (t * v2.1, t * v2.2)) := by
    rw [hdet_eq]
    exact le_of_lt (hDp t ht (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hQdec : det (P2 + (t * v1.1, t * v1.2)) (P3 + (t * v2.1, t * v2.2)) < det P2 P3 := by
    rw [hdet_eq]
    have ht_le : t ≤ tdec := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hmul : t * (2 * (|det v1 v2| + 1)) ≤ -dg :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|det v1 v2| + 1))).mp ht_le
    have hle_abs : det v1 v2 ≤ |det v1 v2| := le_abs_self _
    have hquad : det v1 v2 * t ≤ -dg / 2 := by nlinarith
    nlinarith
  have hmin := hKmin _ _ hQ1 hQ2 hQ3 hQA1 hQA2 hQA3 hQdp (le_trans hQdec.le hd_le)
  linarith

private lemma all_three_active
    {n1 n2 n3 : Vec} {H1 H2 H3 : ℝ} {P2 P3 : Vec}
    (hn1 : normSq n1 = 1) (hn2 : normSq n2 = 1) (hn3 : normSq n3 = 1)
    (hH1 : 1 ≤ H1) (hH2 : 1 ≤ H2) (hH3 : 1 ≤ H3)
    (h1 : H1 ≤ dot P2 n1) (h2 : H2 ≤ dot (P3 - P2) n2) (h3 : H3 ≤ dot (-P3) n3)
    (hd1 : det P2 P3 < 1)
    (hopt : ∀ v1 v2 : Vec,
      (dot P2 n1 = H1 → 0 ≤ dot v1 n1) →
      (dot (P3 - P2) n2 = H2 → 0 ≤ dot (v2 - v1) n2) →
      (dot (-P3) n3 = H3 → 0 ≤ dot (-v2) n3) →
      0 ≤ det v1 P3 + det P2 v2) :
    dot P2 n1 = H1 ∧ dot (P3 - P2) n2 = H2 ∧ dot (-P3) n3 = H3 := by
  have hd1_sq : 1 ≤ normSq P2 := normSq_ge_one_of_dot hn1 (le_trans hH1 h1)
  have hd2_sq : 1 ≤ normSq (P3 - P2) := normSq_ge_one_of_dot hn2 (le_trans hH2 h2)
  have hd3_sq : 1 ≤ normSq (-P3) := normSq_ge_one_of_dot hn3 (le_trans hH3 h3)
  have hdeg_P2 : dot P2 n1 = H1 ∨ dot (P3 - P2) n2 = H2 := by
    by_contra h; push_neg at h
    have := hopt (-rot90 (-P3)) (0, 0) (fun he => absurd he h.1)
      (fun he => absurd he h.2) (fun _ => by simp [dot])
    have heval : det (-rot90 (-P3)) P3 + det P2 (0, 0) = -normSq (-P3) := by
      simp only [det, rot90, normSq, Prod.fst_neg, Prod.snd_neg]; ring
    linarith
  have hdeg_P3 : dot (P3 - P2) n2 = H2 ∨ dot (-P3) n3 = H3 := by
    by_contra h; push_neg at h
    have := hopt (0, 0) (-rot90 P2) (fun _ => by simp [dot])
      (fun he => absurd he h.1) (fun he => absurd he h.2)
    have heval : det (0, 0) P3 + det P2 (-rot90 P2) = -normSq P2 := by
      simp only [det, rot90, normSq, Prod.fst_neg, Prod.snd_neg]; ring
    linarith
  have hdeg_P1 : dot P2 n1 = H1 ∨ dot (-P3) n3 = H3 := by
    by_contra h; push_neg at h
    set w := -rot90 (P3 - P2)
    have := hopt (-w) (-w) (fun he => absurd he h.1)
      (fun _ => by simp [dot]) (fun he => absurd he h.2)
    have heval : det (-w) P3 + det P2 (-w) = -normSq (P3 - P2) := by
      simp only [w, det, rot90, normSq, Prod.fst_neg, Prod.snd_neg,
        Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have hA1 : dot P2 n1 = H1 := by
    by_contra hne1
    have hact2 : dot (P3 - P2) n2 = H2 := hdeg_P2.resolve_left hne1
    have hact3 : dot (-P3) n3 = H3 := hdeg_P1.resolve_left hne1
    have hhp : ∀ w : Vec, 0 ≤ dot w (-n2) → 0 ≤ dot w (rot90 (-P3)) := by
      intro w hw
      have := hopt w (0, 0) (fun he => absurd he hne1)
        (fun _ => by
          have : dot ((0, 0) - w) n2 = dot w (-n2) := by
            simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
          linarith)
        (fun _ => by simp [dot])
      have heq : dot w (rot90 (-P3)) = det w P3 + det P2 (0, 0) := by
        simp only [dot, det, rot90, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    have hmn : normSq (-n2) = 1 := by simp only [normSq, Prod.fst_neg, Prod.snd_neg] at hn2 ⊢; linarith
    obtain ⟨hray, hμ0⟩ := halfplane_ray hmn hhp
    set μ := dot (rot90 (-P3)) (-n2)
    have hμsq : μ ^ 2 = normSq (-P3) := by
      have h1' : normSq (rot90 (-P3)) = normSq (-P3) := normSq_rot90 _
      have h2' : normSq (μ * (-n2).1, μ * (-n2).2) = μ ^ 2 * normSq (-n2) := by
        simp only [normSq]; ring
      rw [hray] at h1'; rw [h2', hmn, mul_one] at h1'; exact h1'
    have hμ1 : 1 ≤ μ := by nlinarith
    have hdet_eq : det P2 P3 = dot (rot90 (-P3)) (P2 - P3) := by
      simp only [det, dot, rot90, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]; ring
    have hdot_eq : dot (rot90 (-P3)) (P2 - P3) = μ * dot (P3 - P2) n2 := by
      rw [hray]; simp only [dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]; ring
    nlinarith
  have hA2 : dot (P3 - P2) n2 = H2 := by
    by_contra hne2
    have hact1 : dot P2 n1 = H1 := hdeg_P2.resolve_right hne2
    have hact3 : dot (-P3) n3 = H3 := hdeg_P3.resolve_left hne2
    have hhp : ∀ w : Vec, 0 ≤ dot w n1 → 0 ≤ dot w (rot90 (-P3)) := by
      intro w hw
      have := hopt w (0, 0) (fun _ => hw) (fun he => absurd he hne2)
        (fun _ => by simp [dot])
      have heq : dot w (rot90 (-P3)) = det w P3 + det P2 (0, 0) := by
        simp only [dot, det, rot90, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    obtain ⟨hray, hμ0⟩ := halfplane_ray hn1 hhp
    set μ := dot (rot90 (-P3)) n1
    have hμsq : μ ^ 2 = normSq (-P3) := by
      have h1' : normSq (rot90 (-P3)) = normSq (-P3) := normSq_rot90 _
      have h2' : normSq (μ * n1.1, μ * n1.2) = μ ^ 2 * normSq n1 := by
        simp only [normSq]; ring
      rw [hray] at h1'; rw [h2', hn1, mul_one] at h1'; exact h1'
    have hμ1 : 1 ≤ μ := by nlinarith
    have hdet_eq : det P2 P3 = dot (rot90 (-P3)) P2 := by
      simp only [det, dot, rot90, Prod.fst_neg, Prod.snd_neg]; ring
    have hdot_eq : dot (rot90 (-P3)) P2 = μ * dot P2 n1 := by
      rw [hray]; simp only [dot]; ring
    nlinarith
  have hA3 : dot (-P3) n3 = H3 := by
    by_contra hne3
    have hhp : ∀ w : Vec, 0 ≤ dot w n2 → 0 ≤ dot w (rot90 P2) := by
      intro w hw
      have := hopt (0, 0) w (fun _ => by simp [dot])
        (fun _ => by
          have : dot (w - (0, 0)) n2 = dot w n2 := by
            simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
          linarith)
        (fun he => absurd he hne3)
      have heq : dot w (rot90 P2) = det (0, 0) P3 + det P2 w := by
        simp only [dot, det, rot90]; ring
      linarith
    obtain ⟨hray, hμ0⟩ := halfplane_ray hn2 hhp
    set μ := dot (rot90 P2) n2
    have hμsq : μ ^ 2 = normSq P2 := by
      have h1' : normSq (rot90 P2) = normSq P2 := normSq_rot90 _
      have h2' : normSq (μ * n2.1, μ * n2.2) = μ ^ 2 * normSq n2 := by
        simp only [normSq]; ring
      rw [hray] at h1'; rw [h2', hn2, mul_one] at h1'; exact h1'
    have hμ1 : 1 ≤ μ := by nlinarith
    have hdet_eq : det P2 P3 = dot (rot90 P2) (P3 - P2) := by
      simp only [det, dot, rot90, Prod.fst_sub, Prod.snd_sub]; ring
    have hdot_eq : dot (rot90 P2) (P3 - P2) = μ * dot (P3 - P2) n2 := by
      rw [hray]; simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
    nlinarith
  exact ⟨hA1, hA2, hA3⟩

private lemma exists_multipliers_of_det_ne_zero
    {n1 n2 n3 g1 g2 : Vec}
    (hn1 : normSq n1 = 1) (hn2 : normSq n2 = 1) (hn3 : normSq n3 = 1)
    (hs1 : det n1 n2 ≠ 0)
    (hopt : ∀ v1 v2 : Vec,
      0 ≤ dot v1 n1 → 0 ≤ dot (v2 - v1) n2 → 0 ≤ dot (-v2) n3 →
      0 ≤ dot g1 v1 + dot g2 v2) :
    ∃ l1 l2 l3 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
      g1 = (l1 * n1.1 - l2 * n2.1, l1 * n1.2 - l2 * n2.2) ∧
      g2 = (l2 * n2.1 - l3 * n3.1, l2 * n2.2 - l3 * n3.2) := by
  set s1 := det n1 n2
  set s2 := det n2 n3
  set u1 : Vec := (-(rot90 n2).1 / s1, -(rot90 n2).2 / s1)
  set u2 : Vec := (-(rot90 n1).1 / s1, -(rot90 n1).2 / s1)
  set c32 := dot n3 n2
  set u3a : Vec := (-(c32 / s1) * (rot90 n1).1, -(c32 / s1) * (rot90 n1).2)
  set u3b : Vec := -n3
  set z1 : Vec := (-s2 * (rot90 n1).1, -s2 * (rot90 n1).2)
  set z2 : Vec := (s1 * (rot90 n3).1, s1 * (rot90 n3).2)
  set l1 := dot g1 u1 + dot g2 (0, 0)
  set l2 := dot g1 u2 + dot g2 (0, 0)
  set l3 := dot g1 u3a + dot g2 u3b
  have hl1 : 0 ≤ l1 := hopt u1 (0, 0)
    (by
      have : dot u1 n1 = 1 := by
        simp only [u1, dot, rot90]; field_simp [hs1]; simp only [s1, det]; ring
      linarith)
    (by
      have : dot ((0, 0) - u1) n2 = 0 := by
        simp only [u1, dot, rot90, Prod.fst_sub, Prod.snd_sub]; field_simp [hs1]; ring
      linarith)
    (by simp [dot])
  have hl2 : 0 ≤ l2 := hopt u2 (0, 0)
    (by
      have : dot u2 n1 = 0 := by
        simp only [u2, dot, rot90]; field_simp [hs1]; ring
      linarith)
    (by
      have : dot ((0, 0) - u2) n2 = 1 := by
        simp only [u2, dot, rot90, Prod.fst_sub, Prod.snd_sub]; field_simp [hs1]
        simp only [s1, det]; ring
      linarith)
    (by simp [dot])
  have hl3 : 0 ≤ l3 := hopt u3a u3b
    (by
      have : dot u3a n1 = 0 := by
        simp only [u3a, dot, rot90]; field_simp [hs1]; ring
      linarith)
    (by
      have : dot (u3b - u3a) n2 = 0 := by
        simp only [u3a, u3b, c32, dot, rot90, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_neg, Prod.snd_neg]
        field_simp [hs1]; simp only [s1, det]; ring
      linarith)
    (by
      have : dot (-u3b) n3 = 1 := by
        simp only [u3b, neg_neg, dot, normSq] at hn3 ⊢; linarith
      linarith)
  have hz_pos : 0 ≤ dot g1 z1 + dot g2 z2 := hopt z1 z2
    (by simp only [z1, dot, rot90]; linarith)
    (by
      have : dot (z2 - z1) n2 = 0 := by
        simp only [z1, z2, s1, s2, dot, det, rot90, Prod.fst_sub, Prod.snd_sub]; ring
      linarith)
    (by simp only [z2, dot, rot90, Prod.fst_neg, Prod.snd_neg]; linarith)
  have hz_neg : 0 ≤ dot g1 (-z1) + dot g2 (-z2) := hopt (-z1) (-z2)
    (by simp only [z1, dot, rot90, Prod.fst_neg, Prod.snd_neg]; linarith)
    (by
      have : dot (-z2 - -z1) n2 = 0 := by
        simp only [z1, z2, s1, s2, dot, det, rot90, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_neg, Prod.snd_neg]; ring
      linarith)
    (by simp only [z2, dot, rot90, Prod.fst_neg, Prod.snd_neg]; linarith)
  have hz0 : dot g1 z1 + dot g2 z2 = 0 := by
    have : dot g1 (-z1) + dot g2 (-z2) = -(dot g1 z1 + dot g2 z2) := by
      simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
    linarith
  refine ⟨l1, l2, l3, hl1, hl2, hl3, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · dsimp only [l1, l2, u1, u2, dot, rot90]
    field_simp [hs1]; simp only [s1, det]; ring
  · dsimp only [l1, l2, u1, u2, dot, rot90]
    field_simp [hs1]; simp only [s1, det]; ring
  · have hs1l2 : s1 * l2 = g1.1 * n1.2 - g1.2 * n1.1 := by
      dsimp only [l2, u2, dot, rot90]; field_simp [hs1]; ring
    have hs1l3 : s1 * l3 = c32 * (g1.1 * n1.2 - g1.2 * n1.1) - s1 * (g2.1 * n3.1 + g2.2 * n3.2) := by
      dsimp only [l3, u3a, u3b, dot, rot90, Prod.fst_neg, Prod.snd_neg]; field_simp [hs1]; ring
    have hstep : s1 * (g2.1 - (l2 * n2.1 - l3 * n3.1)) =
        -(dot g1 z1 + dot g2 z2) * n3.2 := by
      have hmul : s1 * (g2.1 - (l2 * n2.1 - l3 * n3.1)) =
          s1 * g2.1 - (s1 * l2) * n2.1 + (s1 * l3) * n3.1 := by ring
      rw [hmul, hs1l2, hs1l3]
      dsimp only [c32, z1, z2, s1, s2, dot, det, rot90]
      have hn3' : n3.1 ^ 2 + n3.2 ^ 2 = 1 := hn3
      linear_combination -((n1.1 * n2.2 - n1.2 * n2.1) * g2.1 - (g1.1 * n1.2 - g1.2 * n1.1) * n2.1) * hn3'
    rw [hz0, neg_zero, zero_mul] at hstep
    have h0 := (mul_eq_zero.mp hstep).resolve_left hs1
    linarith
  · have hs1l2 : s1 * l2 = g1.1 * n1.2 - g1.2 * n1.1 := by
      dsimp only [l2, u2, dot, rot90]; field_simp [hs1]; ring
    have hs1l3 : s1 * l3 = c32 * (g1.1 * n1.2 - g1.2 * n1.1) - s1 * (g2.1 * n3.1 + g2.2 * n3.2) := by
      dsimp only [l3, u3a, u3b, dot, rot90, Prod.fst_neg, Prod.snd_neg]; field_simp [hs1]; ring
    have hstep : s1 * (g2.2 - (l2 * n2.2 - l3 * n3.2)) =
        (dot g1 z1 + dot g2 z2) * n3.1 := by
      have hmul : s1 * (g2.2 - (l2 * n2.2 - l3 * n3.2)) =
          s1 * g2.2 - (s1 * l2) * n2.2 + (s1 * l3) * n3.2 := by ring
      rw [hmul, hs1l2, hs1l3]
      dsimp only [c32, z1, z2, s1, s2, dot, det, rot90]
      have hn3' : n3.1 ^ 2 + n3.2 ^ 2 = 1 := hn3
      linear_combination -((n1.1 * n2.2 - n1.2 * n2.1) * g2.2 - (g1.1 * n1.2 - g1.2 * n1.1) * n2.2) * hn3'
    rw [hz0, zero_mul] at hstep
    have h0 := (mul_eq_zero.mp hstep).resolve_left hs1
    linarith

private lemma exists_multipliers
    {n1 n2 n3 : Vec} {H1 H2 H3 : ℝ} {P2 P3 : Vec}
    (hn1 : normSq n1 = 1) (hn2 : normSq n2 = 1) (hn3 : normSq n3 = 1)
    (hH1 : 1 ≤ H1) (hH2 : 1 ≤ H2) (hH3 : 1 ≤ H3)
    (h1 : dot P2 n1 = H1) (h2 : dot (P3 - P2) n2 = H2) (h3 : dot (-P3) n3 = H3)
    (hb1 : normSq P2 < 2) (hb2 : normSq (P3 - P2) < 2) (hb3 : normSq (-P3) < 2)
    (hopt : ∀ v1 v2 : Vec,
      0 ≤ dot v1 n1 → 0 ≤ dot (v2 - v1) n2 → 0 ≤ dot (-v2) n3 →
      0 ≤ det v1 P3 + det P2 v2) :
    ∃ l1 l2 l3 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
      2 * det P2 P3 = l1 * H1 + l2 * H2 + l3 * H3 ∧
      H1 = l2 * det n1 n2 + l3 * det n3 n1 ∧
      H2 = l3 * det n2 n3 + l1 * det n1 n2 ∧
      H3 = l1 * det n3 n1 + l2 * det n2 n3 := by
  have hnot_par : det n1 n2 ≠ 0 ∨ det n2 n3 ≠ 0 ∨ det n3 n1 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨h12, h23, h31⟩
    have hpm : ∀ u v : Vec, normSq u = 1 → normSq v = 1 → det u v = 0 →
        v = u ∨ v = -u := by
      intro u v hu hv h0
      have hd2 : dot u v ^ 2 = 1 := by
        have := dot_sq_add_det_sq u v; rw [hu, hv, h0] at this; linarith
      have hd1 : dot u v = 1 ∨ dot u v = -1 := by
        have : (dot u v - 1) * (dot u v + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with ha | ha <;> [left; right] <;> linarith
      rcases hd1 with ha | ha
      · left; exact Prod.ext
          (by simp only [dot, det, normSq] at hu h0 ha ⊢; linear_combination -v.1 * hu + u.1 * ha - u.2 * h0)
          (by simp only [dot, det, normSq] at hu h0 ha ⊢; linear_combination -v.2 * hu + u.2 * ha + u.1 * h0)
      · right; exact Prod.ext
          (by simp only [dot, det, normSq, Prod.fst_neg] at hu h0 ha ⊢; linear_combination -v.1 * hu + u.1 * ha - u.2 * h0)
          (by simp only [dot, det, normSq, Prod.snd_neg] at hu h0 ha ⊢; linear_combination -v.2 * hu + u.2 * ha + u.1 * h0)
    have hsum0 : dot P2 n1 + dot (P3 - P2) n1 + dot (-P3) n1 = 0 := by
      simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
    rcases hpm n1 n2 hn1 hn2 h12 with hn2_eq | hn2_eq <;>
    rcases hpm n1 n3 hn1 hn3 (by simp only [det] at h31 ⊢; linarith) with hn3_eq | hn3_eq
    · rw [hn2_eq] at h2; rw [hn3_eq] at h3; linarith
    · rw [hn2_eq] at h2; rw [hn3_eq] at h3
      have hdot_ge : 2 ≤ dot (-P3) (-n1) := by
        simp only [dot, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3 hsum0 ⊢; linarith
      have hds := dot_sq_add_det_sq (-P3) (-n1)
      have hnn : normSq (-n1) = 1 := by simp only [normSq, Prod.fst_neg, Prod.snd_neg] at hn1 ⊢; linarith
      rw [hnn] at hds; nlinarith [hds, hdot_ge, hb3, sq_nonneg (det (-P3) (-n1))]
    · rw [hn2_eq] at h2; rw [hn3_eq] at h3
      have hdot_ge : 2 ≤ dot (P3 - P2) (-n1) := by
        simp only [dot, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3 hsum0 ⊢; linarith
      have hds := dot_sq_add_det_sq (P3 - P2) (-n1)
      have hnn : normSq (-n1) = 1 := by simp only [normSq, Prod.fst_neg, Prod.snd_neg] at hn1 ⊢; linarith
      rw [hnn] at hds; nlinarith [hds, hdot_ge, hb2, sq_nonneg (det (P3 - P2) (-n1))]
    · rw [hn2_eq] at h2; rw [hn3_eq] at h3
      have hdot_ge : 2 ≤ dot P2 n1 := by
        simp only [dot, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3 hsum0 ⊢; linarith
      have hds := dot_sq_add_det_sq P2 n1
      rw [hn1] at hds; nlinarith [hds, hdot_ge, hb1, sq_nonneg (det P2 n1)]
  have hmult : ∃ l1 l2 l3 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
      rot90 (-P3) = (l1 * n1.1 - l2 * n2.1, l1 * n1.2 - l2 * n2.2) ∧
      rot90 P2 = (l2 * n2.1 - l3 * n3.1, l2 * n2.2 - l3 * n3.2) := by
    have hopt_dot : ∀ v1 v2 : Vec,
        0 ≤ dot v1 n1 → 0 ≤ dot (v2 - v1) n2 → 0 ≤ dot (-v2) n3 →
        0 ≤ dot (rot90 (-P3)) v1 + dot (rot90 P2) v2 := by
      intro v1 v2 a1 a2 a3
      have := hopt v1 v2 a1 a2 a3
      have heq : dot (rot90 (-P3)) v1 + dot (rot90 P2) v2 = det v1 P3 + det P2 v2 := by
        simp only [dot, det, rot90, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    rcases hnot_par with hs1 | hs2 | hs3
    · exact exists_multipliers_of_det_ne_zero hn1 hn2 hn3 hs1 hopt_dot
    · have hopt2 : ∀ w1 w2 : Vec,
          0 ≤ dot w1 n2 → 0 ≤ dot (w2 - w1) n3 → 0 ≤ dot (-w2) n1 →
          0 ≤ dot (rot90 P2) w1 + dot (rot90 (P3 - P2)) w2 := by
        intro w1 w2 a1 a2 a3
        have := hopt (-w2) (w1 - w2) a3
          (by
            have : (w1 - w2) - (-w2) = w1 := by ext <;> simp
            rw [this]; exact a1)
          (by
            have : -(w1 - w2) = w2 - w1 := by ext <;> simp
            rw [this]; exact a2)
        have heq : dot (rot90 P2) w1 + dot (rot90 (P3 - P2)) w2 =
            det (-w2) P3 + det P2 (w1 - w2) := by
          simp only [dot, det, rot90, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      obtain ⟨l2, l3, l1, hl2, hl3, hl1, hg1, hg2⟩ :=
        exists_multipliers_of_det_ne_zero hn2 hn3 hn1 hs2 hopt2
      refine ⟨l1, l2, l3, hl1, hl2, hl3, ?_, hg1⟩
      have hsum : rot90 (-P3) = (-(rot90 P2).1 - (rot90 (P3 - P2)).1,
          -(rot90 P2).2 - (rot90 (P3 - P2)).2) := by
        ext <;> simp only [rot90, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [hsum, hg1, hg2]; ext <;> simp <;> ring
    · have hopt3 : ∀ w1 w2 : Vec,
          0 ≤ dot w1 n3 → 0 ≤ dot (w2 - w1) n1 → 0 ≤ dot (-w2) n2 →
          0 ≤ dot (rot90 (P3 - P2)) w1 + dot (rot90 (-P3)) w2 := by
        intro w1 w2 a1 a2 a3
        have := hopt (w2 - w1) (-w1) a2
          (by
            have : -w1 - (w2 - w1) = -w2 := by ext <;> simp <;> ring
            rw [this]; exact a3)
          (by simpa using a1)
        have heq : dot (rot90 (P3 - P2)) w1 + dot (rot90 (-P3)) w2 =
            det (w2 - w1) P3 + det P2 (-w1) := by
          simp only [dot, det, rot90, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      obtain ⟨l3, l1, l2, hl3, hl1, hl2, hg1, hg2⟩ :=
        exists_multipliers_of_det_ne_zero hn3 hn1 hn2 hs3 hopt3
      refine ⟨l1, l2, l3, hl1, hl2, hl3, hg2, ?_⟩
      have hsum : rot90 P2 = (-(rot90 (P3 - P2)).1 - (rot90 (-P3)).1,
          -(rot90 (P3 - P2)).2 - (rot90 (-P3)).2) := by
        ext <;> simp only [rot90, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [hsum, hg1, hg2]; ext <;> simp <;> ring
  obtain ⟨l1, l2, l3, hl1, hl2, hl3, hr3, hr1⟩ := hmult
  have hP3_1 : P3.2 = l1 * n1.1 - l2 * n2.1 := by
    have := congrArg Prod.fst hr3; simpa [rot90] using this
  have hP3_2 : -P3.1 = l1 * n1.2 - l2 * n2.2 := by
    have := congrArg Prod.snd hr3; simpa [rot90] using this
  have hP2_1 : -P2.2 = l2 * n2.1 - l3 * n3.1 := by
    have := congrArg Prod.fst hr1; simpa [rot90] using this
  have hP2_2 : P2.1 = l2 * n2.2 - l3 * n3.2 := by
    have := congrArg Prod.snd hr1; simpa [rot90] using this
  refine ⟨l1, l2, l3, hl1, hl2, hl3, ?_, ?_, ?_, ?_⟩
  · rw [← h1, ← h2, ← h3]
    simp only [det, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    linear_combination P2.1 * hP3_1 + P2.2 * hP3_2 + P3.1 * hP2_1 + P3.2 * hP2_2
  · rw [← h1]
    simp only [dot, det]
    linear_combination n1.1 * hP2_2 - n1.2 * hP2_1
  · rw [← h2]
    simp only [dot, det, Prod.fst_sub, Prod.snd_sub]
    linear_combination -n2.1 * hP3_2 + n2.2 * hP3_1 - n2.1 * hP2_2 + n2.2 * hP2_1
  · rw [← h3]
    simp only [dot, det, Prod.fst_neg, Prod.snd_neg]
    linear_combination n3.1 * hP3_2 - n3.2 * hP3_1

/-! ### Section 5: Pure-algebra endgame cases -/

private lemma cyclic_cot_ineq_all_le_one {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1)
    (hsum : u * v + v * w + w * u = 1) :
    4 ≤ (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  have huv : 0 < u + v := by linarith
  have hvw : 0 < v + w := by linarith
  have hwu : 0 < w + u := by linarith
  have hsplit : (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) - 3 =
      (1 - v) / (u + v) + (1 - w) / (v + w) + (1 - u) / (w + u) := by
    field_simp; ring
  have hcs : ((1 - v) + (1 - w) + (1 - u)) ^ 2 ≤
      ((1 - v) / (u + v) + (1 - w) / (v + w) + (1 - u) / (w + u)) *
      ((1 - v) * (u + v) + (1 - w) * (v + w) + (1 - u) * (w + u)) := by
    have hdiff : ((1 - v) / (u + v) + (1 - w) / (v + w) + (1 - u) / (w + u)) *
        ((1 - v) * (u + v) + (1 - w) * (v + w) + (1 - u) * (w + u)) -
        ((1 - v) + (1 - w) + (1 - u)) ^ 2 =
        (1 - v) * (1 - w) * ((u + v) - (v + w)) ^ 2 / ((u + v) * (v + w)) +
        (1 - w) * (1 - u) * ((v + w) - (w + u)) ^ 2 / ((v + w) * (w + u)) +
        (1 - u) * (1 - v) * ((w + u) - (u + v)) ^ 2 / ((w + u) * (u + v)) := by
      field_simp; ring
    have hnn : 0 ≤ (1 - v) * (1 - w) * ((u + v) - (v + w)) ^ 2 / ((u + v) * (v + w)) +
        (1 - w) * (1 - u) * ((v + w) - (w + u)) ^ 2 / ((v + w) * (w + u)) +
        (1 - u) * (1 - v) * ((w + u) - (u + v)) ^ 2 / ((w + u) * (u + v)) := by
      have h1 : 0 ≤ 1 - u := by linarith
      have h2 : 0 ≤ 1 - v := by linarith
      have h3 : 0 ≤ 1 - w := by linarith
      positivity
    linarith
  set S := u + v + w
  have hden_eq : (1 - v) * (u + v) + (1 - w) * (v + w) + (1 - u) * (w + u) =
      2 * S - S ^ 2 + 1 := by
    dsimp only [S]; linear_combination hsum
  have hden_pos : 0 < (1 - v) * (u + v) + (1 - w) * (v + w) + (1 - u) * (w + u) := by
    have ht1 : 0 ≤ (1 - v) * (u + v) := mul_nonneg (by linarith) huv.le
    have ht2 : 0 ≤ (1 - w) * (v + w) := mul_nonneg (by linarith) hvw.le
    have ht3 : 0 ≤ (1 - u) * (w + u) := mul_nonneg (by linarith) hwu.le
    by_cases h1 : v < 1
    · have : 0 < (1 - v) * (u + v) := mul_pos (by linarith) huv
      linarith
    · have hv_eq : v = 1 := by linarith
      have huw : 0 < u * w := mul_pos hu hw
      have h1u : u < 1 := by rw [hv_eq] at hsum; linarith
      have : 0 < (1 - u) * (w + u) := mul_pos (by linarith) hwu
      linarith
  have hsq : (1 - v) * (u + v) + (1 - w) * (v + w) + (1 - u) * (w + u) ≤
      ((1 - v) + (1 - w) + (1 - u)) ^ 2 := by
    rw [hden_eq]
    have : ((1 - v) + (1 - w) + (1 - u)) ^ 2 - (2 * S - S ^ 2 + 1) = 2 * (S - 2) ^ 2 := by
      dsimp only [S]; ring
    linarith [sq_nonneg (S - 2)]
  have hge1 : 1 ≤ (1 - v) / (u + v) + (1 - w) / (v + w) + (1 - u) / (w + u) := by
    by_contra hlt
    push Not at hlt
    have hmul := mul_lt_mul_of_pos_right hlt hden_pos
    linarith
  linarith

private lemma cyclic_cot_ineq_one_gt_one {u v w : ℝ}
    (hu : 1 < u) (hv : 0 < v) (hw : 0 < w)
    (hsum : u * v + v * w + w * u = 1) :
    4 ≤ u * (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  have huv : 0 < u + v := by linarith
  have hvw : 0 < v + w := by linarith
  have hwu : 0 < w + u := by linarith
  have huv_lt : u * v < 1 := by
    have : 0 < (v + u) * w := mul_pos (by linarith) hw
    linarith
  set x := u - 1
  have hx : 0 < x := by linarith
  set s := (1 - u * v) / (u * v)
  have hs : 0 < s := by positivity
  have hu_eq : u = 1 + x := by dsimp only [x]; ring
  have hv_eq : v = 1 / ((1 + x) * (1 + s)) := by
    have h1 : 1 + s = 1 / (u * v) := by
      dsimp only [s]; field_simp [ne_of_gt (by positivity : 0 < u * v)]; ring
    rw [← hu_eq, h1]; field_simp [ne_of_gt (by positivity : 0 < u), ne_of_gt hv]
  have hw_eq : w = (1 - u * v) / (u + v) := by
    field_simp [ne_of_gt huv]; linarith
  set P1 : ℝ := (1 + x) ^ 2 * (1 + s) + 1
  set Q2 : ℝ := 1 + (1 + x) ^ 2 * (1 + s) ^ 2
  set D3 : ℝ := (1 + x) * (1 + s) * (x ^ 2 + 2 * x + 2)
  have hP1 : 0 < P1 := by positivity
  have hQ2 : 0 < Q2 := by positivity
  have hD3 : 0 < D3 := by positivity
  have h1x : (0 : ℝ) < 1 + x := by positivity
  have h1s : (0 : ℝ) < 1 + s := by positivity
  have huv_xs : u + v = P1 / ((1 + x) * (1 + s)) := by
    rw [hu_eq, hv_eq]; dsimp only [P1]; field_simp [ne_of_gt h1x, ne_of_gt h1s]
  have hw_xs : w = s * (1 + x) / P1 := by
    rw [hw_eq, huv_xs, hu_eq, hv_eq]; field_simp [ne_of_gt h1x, ne_of_gt h1s, ne_of_gt hP1]; ring
  have hvw_xs : v + w = Q2 / ((1 + x) * (1 + s) * P1) := by
    rw [hv_eq, hw_xs]; dsimp only [P1, Q2]; field_simp [ne_of_gt h1x, ne_of_gt h1s, ne_of_gt hP1]; ring
  have hwu_xs : w + u = D3 / P1 := by
    rw [hw_xs, hu_eq]; dsimp only [P1, D3]; field_simp [ne_of_gt hP1]; ring
  have hT1 : u * (1 + u) / (u + v) = (1 + x) ^ 2 * (2 + x) * (1 + s) / P1 := by
    rw [huv_xs, hu_eq]; field_simp [ne_of_gt h1x, ne_of_gt h1s, ne_of_gt hP1]; ring
  have hT2 : (1 + v) / (v + w) = ((1 + x) * (1 + s) + 1) * P1 / Q2 := by
    rw [hvw_xs, hv_eq]; field_simp [ne_of_gt h1x, ne_of_gt h1s, ne_of_gt hP1, ne_of_gt hQ2]
  have hT3 : (1 + w) / (w + u) = (P1 + s * (1 + x)) / D3 := by
    rw [hwu_xs, hw_xs]; field_simp [ne_of_gt hP1, ne_of_gt hD3]
  have hnum_pos : (0 : ℝ) <
      2 * s ^ 4 * x ^ 8 + 13 * s ^ 4 * x ^ 7 + 38 * s ^ 4 * x ^ 6 + 65 * s ^ 4 * x ^ 5 +
      70 * s ^ 4 * x ^ 4 + 47 * s ^ 4 * x ^ 3 + 18 * s ^ 4 * x ^ 2 + 3 * s ^ 4 * x +
      8 * s ^ 3 * x ^ 8 + 53 * s ^ 3 * x ^ 7 + 161 * s ^ 3 * x ^ 6 + 289 * s ^ 3 * x ^ 5 +
      329 * s ^ 3 * x ^ 4 + 236 * s ^ 3 * x ^ 3 + 98 * s ^ 3 * x ^ 2 + 18 * s ^ 3 * x +
      12 * s ^ 2 * x ^ 8 + 81 * s ^ 2 * x ^ 7 + 256 * s ^ 2 * x ^ 6 + 482 * s ^ 2 * x ^ 5 +
      580 * s ^ 2 * x ^ 4 + 447 * s ^ 2 * x ^ 3 + 208 * s ^ 2 * x ^ 2 + 50 * s ^ 2 * x +
      4 * s ^ 2 +
      8 * s * x ^ 8 + 55 * s * x ^ 7 + 181 * s * x ^ 6 + 357 * s * x ^ 5 +
      453 * s * x ^ 4 + 370 * s * x ^ 3 + 184 * s * x ^ 2 + 48 * s * x + 4 * s +
      2 * x ^ 8 + 14 * x ^ 7 + 48 * x ^ 6 + 99 * x ^ 5 + 132 * x ^ 4 + 112 * x ^ 3 +
      56 * x ^ 2 + 12 * x := by positivity
  have hpoly_eq :
      (1 + x) ^ 2 * (2 + x) * (1 + s) * Q2 * D3 +
      ((1 + x) * (1 + s) + 1) * P1 ^ 2 * D3 +
      (P1 + s * (1 + x)) * P1 * Q2 - 4 * P1 * Q2 * D3 =
      2 * s ^ 4 * x ^ 8 + 13 * s ^ 4 * x ^ 7 + 38 * s ^ 4 * x ^ 6 + 65 * s ^ 4 * x ^ 5 +
      70 * s ^ 4 * x ^ 4 + 47 * s ^ 4 * x ^ 3 + 18 * s ^ 4 * x ^ 2 + 3 * s ^ 4 * x +
      8 * s ^ 3 * x ^ 8 + 53 * s ^ 3 * x ^ 7 + 161 * s ^ 3 * x ^ 6 + 289 * s ^ 3 * x ^ 5 +
      329 * s ^ 3 * x ^ 4 + 236 * s ^ 3 * x ^ 3 + 98 * s ^ 3 * x ^ 2 + 18 * s ^ 3 * x +
      12 * s ^ 2 * x ^ 8 + 81 * s ^ 2 * x ^ 7 + 256 * s ^ 2 * x ^ 6 + 482 * s ^ 2 * x ^ 5 +
      580 * s ^ 2 * x ^ 4 + 447 * s ^ 2 * x ^ 3 + 208 * s ^ 2 * x ^ 2 + 50 * s ^ 2 * x +
      4 * s ^ 2 +
      8 * s * x ^ 8 + 55 * s * x ^ 7 + 181 * s * x ^ 6 + 357 * s * x ^ 5 +
      453 * s * x ^ 4 + 370 * s * x ^ 3 + 184 * s * x ^ 2 + 48 * s * x + 4 * s +
      2 * x ^ 8 + 14 * x ^ 7 + 48 * x ^ 6 + 99 * x ^ 5 + 132 * x ^ 4 + 112 * x ^ 3 +
      56 * x ^ 2 + 12 * x := by
    dsimp only [P1, Q2, D3]; ring
  have hident : u * (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) - 4 =
      ((1 + x) ^ 2 * (2 + x) * (1 + s) * Q2 * D3 +
      ((1 + x) * (1 + s) + 1) * P1 ^ 2 * D3 +
      (P1 + s * (1 + x)) * P1 * Q2 - 4 * P1 * Q2 * D3) / (P1 * Q2 * D3) := by
    rw [hT1, hT2, hT3]
    field_simp [ne_of_gt hP1, ne_of_gt hQ2, ne_of_gt hD3]
  have hpos : 0 < u * (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) - 4 := by
    rw [hident, hpoly_eq]; exact div_pos hnum_pos (by positivity)
  linarith

private lemma cyclic_cot_ineq {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hsum : u * v + v * w + w * u = 1) :
    4 ≤ (1 + u) * max 1 u / (1 + u ^ 2) * (u + w) +
        (1 + v) * max 1 v / (1 + v ^ 2) * (u + v) +
        (1 + w) * max 1 w / (1 + w ^ 2) * (v + w) := by
  have huv : 0 < u + v := by linarith
  have hvw : 0 < v + w := by linarith
  have hwu : 0 < w + u := by linarith
  have h1u : 1 + u ^ 2 = (u + v) * (u + w) := by linear_combination -hsum
  have h1v : 1 + v ^ 2 = (v + w) * (u + v) := by linear_combination -hsum
  have h1w : 1 + w ^ 2 = (w + u) * (v + w) := by linear_combination -hsum
  have hrew : (1 + u) * max 1 u / (1 + u ^ 2) * (u + w) +
      (1 + v) * max 1 v / (1 + v ^ 2) * (u + v) +
      (1 + w) * max 1 w / (1 + w ^ 2) * (v + w) =
      (1 + u) * max 1 u / (u + v) +
      (1 + v) * max 1 v / (v + w) +
      (1 + w) * max 1 w / (w + u) := by
    rw [h1u, h1v, h1w]
    field_simp [ne_of_gt huv, ne_of_gt hvw, ne_of_gt hwu]
  rw [hrew]
  by_cases hu1 : 1 < u
  · have hv1 : v ≤ 1 := by
      have : 0 < v * w + w * u := by positivity
      nlinarith [hu1, hv, hsum, this]
    have hw1 : w ≤ 1 := by
      have : 0 < u * v + v * w := by positivity
      nlinarith [hu1, hw, hsum, this]
    rw [max_eq_right hu1.le, max_eq_left hv1, max_eq_left hw1]
    have h := cyclic_cot_ineq_one_gt_one hu1 hv hw hsum
    linarith [show (1 + u) * u / (u + v) = u * (1 + u) / (u + v) by ring,
      show (1 + v) * 1 / (v + w) = (1 + v) / (v + w) by ring,
      show (1 + w) * 1 / (w + u) = (1 + w) / (w + u) by ring]
  by_cases hv1 : 1 < v
  · have hu1' : u ≤ 1 := by
      have : 0 < v * w + w * u := by positivity
      nlinarith [hv1, hu, hsum, this]
    have hw1 : w ≤ 1 := by
      have : 0 < u * v + w * u := by positivity
      nlinarith [hv1, hw, hsum, this]
    rw [max_eq_left hu1', max_eq_right hv1.le, max_eq_left hw1]
    have h := cyclic_cot_ineq_one_gt_one hv1 hw hu (by linarith)
    linarith [show (1 + v) * v / (v + w) = v * (1 + v) / (v + w) by ring,
      show (1 + w) * 1 / (w + u) = (1 + w) / (w + u) by ring,
      show (1 + u) * 1 / (u + v) = (1 + u) / (u + v) by ring]
  by_cases hw1 : 1 < w
  · have hu1' : u ≤ 1 := by
      have : 0 < u * v + v * w := by positivity
      nlinarith [hw1, hu, hsum, this]
    have hv1' : v ≤ 1 := by
      have : 0 < u * v + w * u := by positivity
      nlinarith [hw1, hv, hsum, this]
    rw [max_eq_left hu1', max_eq_left hv1', max_eq_right hw1.le]
    have h := cyclic_cot_ineq_one_gt_one hw1 hu hv (by linarith)
    linarith [show (1 + w) * w / (w + u) = w * (1 + w) / (w + u) by ring,
      show (1 + u) * 1 / (u + v) = (1 + u) / (u + v) by ring,
      show (1 + v) * 1 / (v + w) = (1 + v) / (v + w) by ring]
  push Not at hu1 hv1 hw1
  rw [max_eq_left hu1, max_eq_left hv1, max_eq_left hw1]
  simpa using cyclic_cot_ineq_all_le_one hu hv hw hu1 hv1 hw1 hsum

private lemma half_cot_of_unit_pair {n1 n2 n3 : Vec}
    (hn1 : normSq n1 = 1) (hn2 : normSq n2 = 1) (hn3 : normSq n3 = 1)
    (hs1 : 0 < det n1 n2) (hs2 : 0 < det n2 n3) (hs3 : 0 < det n3 n1) :
    let u := (1 + dot n1 n2) / det n1 n2
    let v := (1 + dot n2 n3) / det n2 n3
    let w := (1 + dot n3 n1) / det n3 n1
    0 < u ∧ 0 < v ∧ 0 < w ∧ u * v + v * w + w * u = 1 ∧
    det n1 n2 = 2 * u / (1 + u ^ 2) ∧
    det n2 n3 = 2 * v / (1 + v ^ 2) ∧
    det n3 n1 = 2 * w / (1 + w ^ 2) ∧
    (1 + |dot n1 n2| + |det n1 n2|) / 2 = (1 + u) * max 1 u / (1 + u ^ 2) ∧
    (1 + |dot n2 n3| + |det n2 n3|) / 2 = (1 + v) * max 1 v / (1 + v ^ 2) ∧
    (1 + |dot n3 n1| + |det n3 n1|) / 2 = (1 + w) * max 1 w / (1 + w ^ 2) := by
  have hpair : ∀ a b : Vec, normSq a = 1 → normSq b = 1 → 0 < det a b →
      let q := (1 + dot a b) / det a b
      0 < q ∧ det a b = 2 * q / (1 + q ^ 2) ∧ dot a b = (q ^ 2 - 1) / (1 + q ^ 2) ∧
      (1 + |dot a b| + |det a b|) / 2 = (1 + q) * max 1 q / (1 + q ^ 2) := by
    intro a b ha hb hs
    have hcs : dot a b ^ 2 + det a b ^ 2 = 1 := by
      have := dot_sq_add_det_sq a b; rw [ha, hb] at this; linarith
    have hc1 : 0 < 1 + dot a b := by nlinarith
    set q := (1 + dot a b) / det a b
    have hq : 0 < q := div_pos hc1 hs
    have h1q : 1 + q ^ 2 = 2 * (1 + dot a b) / det a b ^ 2 := by
      dsimp only [q]; field_simp [ne_of_gt hs]; linarith
    have hs_eq : det a b = 2 * q / (1 + q ^ 2) := by
      rw [h1q]; dsimp only [q]; field_simp [ne_of_gt hs, ne_of_gt hc1]
    have hc_eq : dot a b = (q ^ 2 - 1) / (1 + q ^ 2) := by
      rw [h1q]; dsimp only [q]; field_simp [ne_of_gt hs, ne_of_gt hc1]; nlinarith
    refine ⟨hq, hs_eq, hc_eq, ?_⟩
    rw [abs_of_pos hs]
    by_cases hq1 : 1 ≤ q
    · have hcn : 0 ≤ dot a b := by
        rw [hc_eq]; exact div_nonneg (by nlinarith) (by positivity)
      rw [abs_of_nonneg hcn, max_eq_right hq1, hc_eq, hs_eq]
      field_simp [ne_of_gt (by positivity : 0 < 1 + q ^ 2)]; ring
    · push Not at hq1
      have hcn : dot a b ≤ 0 := by
        rw [hc_eq]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hq, hq1]) (by positivity)
      rw [abs_of_nonpos hcn, max_eq_left hq1.le, hc_eq, hs_eq]
      field_simp [ne_of_gt (by positivity : 0 < 1 + q ^ 2)]; ring
  obtain ⟨hu, hs1e, hc1e, hF1⟩ := hpair n1 n2 hn1 hn2 hs1
  obtain ⟨hv, hs2e, hc2e, hF2⟩ := hpair n2 n3 hn2 hn3 hs2
  obtain ⟨hw, hs3e, hc3e, hF3⟩ := hpair n3 n1 hn3 hn1 hs3
  set u := (1 + dot n1 n2) / det n1 n2
  set v := (1 + dot n2 n3) / det n2 n3
  set w := (1 + dot n3 n1) / det n3 n1
  have hc3_id : dot n3 n1 = dot n1 n2 * dot n2 n3 - det n1 n2 * det n2 n3 := by
    simp only [dot, det]
    have h2 : n2.1 ^ 2 + n2.2 ^ 2 = 1 := hn2
    linear_combination -(n1.1 * n3.1 + n1.2 * n3.2) * h2
  have hs3_id : det n3 n1 = -(det n1 n2 * dot n2 n3 + dot n1 n2 * det n2 n3) := by
    simp only [dot, det]
    have h2 : n2.1 ^ 2 + n2.2 ^ 2 = 1 := hn2
    linear_combination (n1.1 * n3.2 - n1.2 * n3.1) * h2
  have hs3_uv : det n3 n1 = 2 * (u + v) * (1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
    rw [hs3_id, hs1e, hc1e, hs2e, hc2e]
    field_simp [ne_of_gt (by positivity : 0 < 1 + u ^ 2),
      ne_of_gt (by positivity : 0 < 1 + v ^ 2)]
    ring
  have hc3_uv : 1 + dot n3 n1 = 2 * (1 - u * v) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
    rw [hc3_id, hs1e, hc1e, hs2e, hc2e]
    field_simp [ne_of_gt (by positivity : 0 < 1 + u ^ 2),
      ne_of_gt (by positivity : 0 < 1 + v ^ 2)]
    ring
  have huv_lt : u * v < 1 := by
    have hpos_num : 0 < 2 * (u + v) * (1 - u * v) := by
      have : 0 < 2 * (u + v) * (1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
        rw [← hs3_uv]; exact hs3
      exact (div_pos_iff_of_pos_right (by positivity)).mp this
    have huv : 0 < u + v := by linarith
    by_contra h
    push Not at h
    have : 2 * (u + v) * (1 - u * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hsum : u * v + v * w + w * u = 1 := by
    have hw_uv : w = (1 - u * v) / (u + v) := by
      dsimp only [w]
      rw [hc3_uv, hs3_uv]
      have h1uv : 1 - u * v ≠ 0 := by linarith
      have huv_ne : u + v ≠ 0 := by linarith
      field_simp [ne_of_gt (by positivity : 0 < 1 + u ^ 2),
        ne_of_gt (by positivity : 0 < 1 + v ^ 2), huv_ne, h1uv]
    rw [hw_uv]
    have huv_ne : u + v ≠ 0 := by linarith
    field_simp [huv_ne]
    ring
  exact ⟨hu, hv, hw, hsum, hs1e, hs2e, hs3e, hF1, hF2, hF3⟩

private lemma transitive_dual_cert {r B C l1 l2 l3 : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hsub : (1 + (1 - r ^ 2) / (1 + r ^ 2) + 2 * r / (1 + r ^ 2)) / 2 + 1 ≤ B + C)
    (heq1 : (1 + (1 - r ^ 2) / (1 + r ^ 2) + 2 * r / (1 + r ^ 2)) / 2 =
        (1 - r ^ 2) / (1 + r ^ 2) * l2 + l3)
    (heq2 : B = (1 - r ^ 2) / (1 + r ^ 2) * l1 + 2 * r / (1 + r ^ 2) * l3)
    (heq3 : C = l1 + 2 * r / (1 + r ^ 2) * l2) :
    2 ≤ (1 + (1 - r ^ 2) / (1 + r ^ 2) + 2 * r / (1 + r ^ 2)) / 2 * l1 + B * l2 + C * l3 := by
  set c := (1 - r ^ 2) / (1 + r ^ 2)
  set s := 2 * r / (1 + r ^ 2)
  set A := (1 + c + s) / 2
  set α := r / ((r + 1) * (r ^ 2 + 1))
  set β := (r ^ 2 + r + 1) / (2 * (r + 1))
  set K := r * (1 - r) * (3 - 2 * r + 2 * r ^ 2 - r ^ 3) / (2 * (r ^ 2 + 1) ^ 2)
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hK : 0 ≤ K := by
    have hpoly : 0 ≤ 3 - 2 * r + 2 * r ^ 2 - r ^ 3 := by nlinarith
    have h1r : 0 ≤ 1 - r := by linarith
    positivity
  have hcert : A * l1 + l2 + l3 - 2 = α * (C - 1) + β * (B + C - A - 1) + K := by
    rw [heq2, heq3]
    have hl3_eq : l3 = A - c * l2 := by linarith
    rw [hl3_eq]
    dsimp only [A, c, s, α, β, K]
    field_simp [ne_of_gt (by positivity : 0 < 1 + r ^ 2),
      ne_of_gt (by positivity : 0 < r + 1), ne_of_gt (by positivity : 0 < r ^ 2 + 1)]
    ring
  have hsum_ge2 : 2 ≤ A * l1 + l2 + l3 := by nlinarith
  nlinarith

private lemma endgame_algebra
    {α β γ : ℝ} {n1 n2 n3 : Vec} {H1 H2 H3 l1 l2 l3 : ℝ}
    (ho1 : IsAxis α n1 ∨ IsAxis β n1)
    (ho2 : IsAxis β n2 ∨ IsAxis γ n2)
    (ho3 : IsAxis γ n3 ∨ IsAxis α n3)
    (hH1 : H1 = threshold (β - α))
    (hH2 : H2 = threshold (γ - β))
    (hH3 : H3 = threshold (α - γ))
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (heq1 : H1 = l2 * det n1 n2 + l3 * det n3 n1)
    (heq2 : H2 = l3 * det n2 n3 + l1 * det n1 n2)
    (heq3 : H3 = l1 * det n3 n1 + l2 * det n2 n3) :
    2 ≤ l1 * H1 + l2 * H2 + l3 * H3 := by
  have hn1 : normSq n1 = 1 := by rcases ho1 with h | h <;> exact isAxis_normSq h
  have hn2 : normSq n2 = 1 := by rcases ho2 with h | h <;> exact isAxis_normSq h
  have hn3 : normSq n3 = 1 := by rcases ho3 with h | h <;> exact isAxis_normSq h
  have hH1_ge : 1 ≤ H1 := hH1 ▸ one_le_threshold _
  have hH2_ge : 1 ≤ H2 := hH2 ▸ one_le_threshold _
  have hH3_ge : 1 ≤ H3 := hH3 ▸ one_le_threshold _
  set s1 := det n1 n2
  set s2 := det n2 n3
  set s3 := det n3 n1
  have hs1_le : s1 ≤ 1 := (abs_le.mp (abs_det_le_of_unit hn1 hn2)).2
  have hs2_le : s2 ≤ 1 := (abs_le.mp (abs_det_le_of_unit hn2 hn3)).2
  have hs3_le : s3 ≤ 1 := (abs_le.mp (abs_det_le_of_unit hn3 hn1)).2
  by_cases hs1p : s1 ≤ 0
  · have hl3_ge : 1 ≤ l3 := by
      have h1' : l2 * s1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl2 hs1p
      have h2' : l3 * s3 ≤ l3 := mul_le_of_le_one_right hl3 hs3_le
      linarith
    have hl12_ge : 1 ≤ l1 + l2 := by
      have h1' : l1 * s3 ≤ l1 := mul_le_of_le_one_right hl1 hs3_le
      have h2' : l2 * s2 ≤ l2 := mul_le_of_le_one_right hl2 hs2_le
      linarith
    linarith [mul_le_mul_of_nonneg_left hH1_ge hl1, mul_le_mul_of_nonneg_left hH2_ge hl2,
      mul_le_mul_of_nonneg_left hH3_ge hl3]
  by_cases hs2p : s2 ≤ 0
  · have hl1_ge : 1 ≤ l1 := by
      have h1' : l3 * s2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl3 hs2p
      have h2' : l1 * s1 ≤ l1 := mul_le_of_le_one_right hl1 hs1_le
      linarith
    have hl23_ge : 1 ≤ l2 + l3 := by
      have h1' : l2 * s1 ≤ l2 := mul_le_of_le_one_right hl2 hs1_le
      have h2' : l3 * s3 ≤ l3 := mul_le_of_le_one_right hl3 hs3_le
      linarith
    linarith [mul_le_mul_of_nonneg_left hH1_ge hl1, mul_le_mul_of_nonneg_left hH2_ge hl2,
      mul_le_mul_of_nonneg_left hH3_ge hl3]
  by_cases hs3p : s3 ≤ 0
  · have hl2_ge : 1 ≤ l2 := by
      have h1' : l1 * s3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl1 hs3p
      have h2' : l2 * s2 ≤ l2 := mul_le_of_le_one_right hl2 hs2_le
      linarith
    have hl31_ge : 1 ≤ l3 + l1 := by
      have h1' : l3 * s2 ≤ l3 := mul_le_of_le_one_right hl3 hs2_le
      have h2' : l1 * s1 ≤ l1 := mul_le_of_le_one_right hl1 hs1_le
      linarith
    linarith [mul_le_mul_of_nonneg_left hH1_ge hl1, mul_le_mul_of_nonneg_left hH2_ge hl2,
      mul_le_mul_of_nonneg_left hH3_ge hl3]
  push Not at hs1p hs2p hs3p
  have htrans : ∀ (a b c : ℝ) (m1 m2 m3 : Vec) (A B C μ1 μ2 μ3 : ℝ),
      IsAxis a m1 → IsAxis a m3 → (IsAxis b m2 ∨ IsAxis c m2) →
      A = threshold (b - a) → B = threshold (c - b) → C = threshold (a - c) →
      0 ≤ μ1 → 0 ≤ μ2 → 0 ≤ μ3 →
      0 < det m1 m2 → 0 < det m2 m3 → 0 < det m3 m1 →
      A = μ2 * det m1 m2 + μ3 * det m3 m1 →
      B = μ3 * det m2 m3 + μ1 * det m1 m2 →
      C = μ1 * det m3 m1 + μ2 * det m2 m3 →
      2 ≤ μ1 * A + μ2 * B + μ3 * C := by
    intro a b c m1 m2 m3 A B C μ1 μ2 μ3 hm1 hm3 hm2 hA hB hC hμ1 hμ2 hμ3
      ht1 ht2 ht3 hte1 hte2 hte3
    have hm1n := isAxis_normSq hm1
    have hm3n := isAxis_normSq hm3
    have hm2n : normSq m2 = 1 := by rcases hm2 with h | h <;> exact isAxis_normSq h
    have ⟨hdet31, hdot31⟩ := isAxis_same_det_pos hm3 hm1 ht3
    have hm1_1 : m1.1 = -m3.2 := by
      have h1 : dot m3 m1 = 0 := hdot31
      have h2 : det m3 m1 = 1 := hdet31
      simp only [dot, det, normSq] at hm3n h1 h2
      linear_combination -m1.1 * hm3n + m3.1 * h1 - m3.2 * h2
    have hm1_2 : m1.2 = m3.1 := by
      have h1 : dot m3 m1 = 0 := hdot31
      have h2 : det m3 m1 = 1 := hdet31
      simp only [dot, det, normSq] at hm3n h1 h2
      linear_combination -m1.2 * hm3n + m3.2 * h1 + m3.1 * h2
    have ht12_sq : det m1 m2 ^ 2 + det m2 m3 ^ 2 = 1 := by
      simp only [det, normSq] at hm2n hm3n ⊢
      rw [hm1_1, hm1_2]
      linear_combination (m3.1 ^ 2 + m3.2 ^ 2) * hm2n + hm3n
    have hdot12_eq : |dot m1 m2| = det m2 m3 := by
      have : dot m1 m2 = -det m2 m3 := by
        simp only [dot, det]; rw [hm1_1, hm1_2]; ring
      rw [this, abs_neg, abs_of_pos ht2]
    have hdot32_eq : |dot m3 m2| = det m1 m2 := by
      have : dot m3 m2 = -det m1 m2 := by
        simp only [dot, det]; rw [hm1_1, hm1_2]; ring
      rw [this, abs_neg, abs_of_pos ht1]
    set r := det m2 m3 / (1 + det m1 m2)
    have hr0 : 0 < r := div_pos ht2 (by linarith)
    have hr1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one (by linarith)]
      have hsq_le1 : det m2 m3 ^ 2 ≤ 1 := by linarith [sq_nonneg (det m1 m2)]
      have hle1 : det m2 m3 ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : 1 < det m2 m3 * det m2 m3 := by
          have := mul_lt_mul hgt hgt.le zero_lt_one ht2.le
          linarith
        have : det m2 m3 ^ 2 = det m2 m3 * det m2 m3 := sq _
        linarith
      linarith
    have h1r2 : 1 + r ^ 2 = 2 / (1 + det m1 m2) := by
      dsimp only [r]; field_simp [ne_of_gt (by linarith : 0 < 1 + det m1 m2)]; linarith
    have ht1_r : det m1 m2 = (1 - r ^ 2) / (1 + r ^ 2) := by
      rw [h1r2]; dsimp only [r]
      field_simp [ne_of_gt (by linarith : 0 < 1 + det m1 m2)]; linear_combination ht12_sq
    have ht2_r : det m2 m3 = 2 * r / (1 + r ^ 2) := by
      rw [h1r2]; dsimp only [r]
      field_simp [ne_of_gt (by linarith : 0 < 1 + det m1 m2)]
    rcases hm2 with hm2b | hm2c
    · have hA_val : A = (1 + (1 - r ^ 2) / (1 + r ^ 2) + 2 * r / (1 + r ^ 2)) / 2 := by
        rw [hA, ← threshold_of_axes hm1 hm2b, hdot12_eq, abs_of_pos ht1, ht1_r, ht2_r]; ring
      have hsub : A + 1 ≤ B + C := by
        rw [hA, hB, hC]
        have := threshold_subadditive (b - c) (c - a)
        have h1 : (b - c) + (c - a) = b - a := by ring
        rw [h1, show b - c = -(c - b) by ring, show c - a = -(a - c) by ring,
          threshold_neg, threshold_neg] at this
        linarith
      have hres := transitive_dual_cert hr0 hr1 hμ1 hμ2 hμ3
        (hB ▸ one_le_threshold _) (hC ▸ one_le_threshold _)
        (hA_val ▸ hsub)
        (by rw [← hA_val, hte1, hdet31, ht1_r]; ring)
        (by rw [hte2, ht1_r, ht2_r]; ring)
        (by rw [hte3, hdet31, ht2_r]; ring)
      rw [← hA_val] at hres
      linarith
    · set r' := (1 - r) / (1 + r)
      have hr'0 : 0 < r' := div_pos (by linarith) (by linarith)
      have hr'1 : r' < 1 := by
        dsimp only [r']; rw [div_lt_one (by linarith)]; linarith
      have ht2_r' : det m2 m3 = (1 - r' ^ 2) / (1 + r' ^ 2) := by
        rw [ht2_r]; dsimp only [r']; field_simp [ne_of_gt (by linarith : 0 < 1 + r)]; ring
      have ht1_r' : det m1 m2 = 2 * r' / (1 + r' ^ 2) := by
        rw [ht1_r]; dsimp only [r']; field_simp [ne_of_gt (by linarith : 0 < 1 + r)]; ring
      have hC_val : C = (1 + (1 - r' ^ 2) / (1 + r' ^ 2) + 2 * r' / (1 + r' ^ 2)) / 2 := by
        rw [hC, ← threshold_neg, show -(a - c) = c - a by ring,
          ← threshold_of_axes hm3 hm2c, hdot32_eq]
        have hdet_m32 : |det m3 m2| = det m2 m3 := by
          have : det m3 m2 = -det m2 m3 := by simp only [det]; ring
          rw [this, abs_neg, abs_of_pos ht2]
        rw [hdet_m32, ht1_r', ht2_r']; ring
      have hsub : C + 1 ≤ B + A := by
        rw [hA, hB, hC]
        have := threshold_subadditive (a - b) (b - c)
        have h1 : (a - b) + (b - c) = a - c := by ring
        rw [h1, show a - b = -(b - a) by ring, show b - c = -(c - b) by ring,
          threshold_neg, threshold_neg] at this
        linarith
      have hres := transitive_dual_cert hr'0 hr'1 hμ3 hμ2 hμ1
        (hB ▸ one_le_threshold _) (hA ▸ one_le_threshold _)
        (hC_val ▸ hsub)
        (by rw [← hC_val, hte3, hdet31, ht2_r']; ring)
        (by rw [hte2, ht1_r', ht2_r']; ring)
        (by rw [hte1, hdet31, ht1_r']; ring)
      rw [← hC_val] at hres
      linarith
  rcases ho1 with ho1α | ho1β <;> rcases ho2 with ho2β | ho2γ <;> rcases ho3 with ho3γ | ho3α
  · obtain ⟨hu, hv, hw, hsum, hs1e, hs2e, hs3e, hF1, hF2, hF3⟩ :=
      half_cot_of_unit_pair hn1 hn2 hn3 hs1p hs2p hs3p
    set u := (1 + dot n1 n2) / det n1 n2
    set v := (1 + dot n2 n3) / det n2 n3
    set w := (1 + dot n3 n1) / det n3 n1
    have hH1F : H1 = (1 + u) * max 1 u / (1 + u ^ 2) := by
      rw [hH1, ← threshold_of_axes ho1α ho2β, hF1]
    have hH2F : H2 = (1 + v) * max 1 v / (1 + v ^ 2) := by
      rw [hH2, ← threshold_of_axes ho2β ho3γ, hF2]
    have hH3F : H3 = (1 + w) * max 1 w / (1 + w ^ 2) := by
      rw [hH3, ← threshold_of_axes ho3γ ho1α, hF3]
    have hwt : 2 * (l1 + l2 + l3) = H1 * (u + w) + H2 * (u + v) + H3 * (v + w) := by
      rw [heq1, heq2, heq3]; dsimp only [s1, s2, s3]; rw [hs1e, hs2e, hs3e]
      have h1u : 1 + u ^ 2 = (u + v) * (u + w) := by linear_combination -hsum
      have h1v : 1 + v ^ 2 = (v + w) * (u + v) := by linear_combination -hsum
      have h1w : 1 + w ^ 2 = (w + u) * (v + w) := by linear_combination -hsum
      rw [h1u, h1v, h1w]
      field_simp [ne_of_gt (by linarith : 0 < u + v),
        ne_of_gt (by linarith : 0 < v + w), ne_of_gt (by linarith : 0 < w + u)]
      ring
    have hineq : 4 ≤ H1 * (u + w) + H2 * (u + v) + H3 * (v + w) := by
      rw [hH1F, hH2F, hH3F]; exact cyclic_cot_ineq hu hv hw hsum
    have hsuml : 2 ≤ l1 + l2 + l3 := by linarith
    linarith [mul_le_mul_of_nonneg_left hH1_ge hl1, mul_le_mul_of_nonneg_left hH2_ge hl2,
      mul_le_mul_of_nonneg_left hH3_ge hl3]
  · exact htrans α β γ n1 n2 n3 H1 H2 H3 l1 l2 l3 ho1α ho3α (Or.inl ho2β)
      hH1 hH2 hH3 hl1 hl2 hl3 hs1p hs2p hs3p heq1 heq2 heq3
  · have h := htrans γ α β n3 n1 n2 H3 H1 H2 l3 l1 l2 ho3γ ho2γ (Or.inl ho1α)
      hH3 hH1 hH2 hl3 hl1 hl2 hs3p hs1p hs2p heq3 heq1 heq2
    linarith
  · exact htrans α β γ n1 n2 n3 H1 H2 H3 l1 l2 l3 ho1α ho3α (Or.inr ho2γ)
      hH1 hH2 hH3 hl1 hl2 hl3 hs1p hs2p hs3p heq1 heq2 heq3
  · have h := htrans β γ α n2 n3 n1 H2 H3 H1 l2 l3 l1 ho2β ho1β (Or.inl ho3γ)
      hH2 hH3 hH1 hl2 hl3 hl1 hs2p hs3p hs1p heq2 heq3 heq1
    linarith
  · have h := htrans β γ α n2 n3 n1 H2 H3 H1 l2 l3 l1 ho2β ho1β (Or.inr ho3α)
      hH2 hH3 hH1 hl2 hl3 hl1 hs2p hs3p hs1p heq2 heq3 heq1
    linarith
  · have h := htrans γ α β n3 n1 n2 H3 H1 H2 l3 l1 l2 ho3γ ho2γ (Or.inr ho1β)
      hH3 hH1 hH2 hl3 hl1 hl2 hs3p hs1p hs2p heq3 heq1 heq2
    linarith
  · obtain ⟨hu, hv, hw, hsum, hs1e, hs2e, hs3e, hF1, hF2, hF3⟩ :=
      half_cot_of_unit_pair hn1 hn2 hn3 hs1p hs2p hs3p
    set u := (1 + dot n1 n2) / det n1 n2
    set v := (1 + dot n2 n3) / det n2 n3
    set w := (1 + dot n3 n1) / det n3 n1
    have hH1F : H1 = (1 + w) * max 1 w / (1 + w ^ 2) := by
      rw [hH1, ← threshold_of_axes ho3α ho1β, hF3]
    have hH2F : H2 = (1 + u) * max 1 u / (1 + u ^ 2) := by
      rw [hH2, ← threshold_of_axes ho1β ho2γ, hF1]
    have hH3F : H3 = (1 + v) * max 1 v / (1 + v ^ 2) := by
      rw [hH3, ← threshold_of_axes ho2γ ho3α, hF2]
    have hwt : 2 * (l1 + l2 + l3) = H1 * (u + w) + H2 * (u + v) + H3 * (v + w) := by
      rw [heq1, heq2, heq3]; dsimp only [s1, s2, s3]; rw [hs1e, hs2e, hs3e]
      have h1u : 1 + u ^ 2 = (u + v) * (u + w) := by linear_combination -hsum
      have h1v : 1 + v ^ 2 = (v + w) * (u + v) := by linear_combination -hsum
      have h1w : 1 + w ^ 2 = (w + u) * (v + w) := by linear_combination -hsum
      rw [h1u, h1v, h1w]
      field_simp [ne_of_gt (by linarith : 0 < u + v),
        ne_of_gt (by linarith : 0 < v + w), ne_of_gt (by linarith : 0 < w + u)]
      ring
    have hineq := cyclic_cot_ineq hw hv hu (by linarith)
    have hmatch : H1 * (u + w) + H2 * (u + v) + H3 * (v + w) =
        (1 + w) * max 1 w / (1 + w ^ 2) * (w + u) +
        (1 + v) * max 1 v / (1 + v ^ 2) * (w + v) +
        (1 + u) * max 1 u / (1 + u ^ 2) * (v + u) := by
      rw [hH1F, hH2F, hH3F]; ring
    have hsuml : 2 ≤ l1 + l2 + l3 := by linarith
    linarith [mul_le_mul_of_nonneg_left hH1_ge hl1, mul_le_mul_of_nonneg_left hH2_ge hl2,
      mul_le_mul_of_nonneg_left hH3_ge hl3]

/-! ### Section 6: Assembly -/

private lemma norm_le_two_of_normSq_lt_two {p : Vec} (hp : normSq p < 2) : ‖p‖ ≤ 2 := by
  rw [Prod.norm_def]
  have h1 : p.1 ^ 2 ≤ 4 := by unfold normSq at hp; linarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ 4 := by unfold normSq at hp; linarith [sq_nonneg p.1]
  exact max_le
    (abs_le.mpr ⟨by nlinarith [h1], by nlinarith [h1]⟩)
    (abs_le.mpr ⟨by nlinarith [h2], by nlinarith [h2]⟩)

private lemma main_oriented (A B C : Vec) (α β γ : ℝ)
    (hAB : Disjoint (openSq A α) (openSq B β))
    (hAC : Disjoint (openSq A α) (openSq C γ))
    (hBC : Disjoint (openSq B β) (openSq C γ))
    (haA : 0 ≤ dot (B - A) (C - A))
    (haB : 0 ≤ dot (A - B) (C - B))
    (haC : 0 ≤ dot (A - C) (B - C))
    (hpos : 0 ≤ det (B - A) (C - A)) :
    1 ≤ det (B - A) (C - A) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n1, ho1, hsep1⟩ := exists_separating_branch hAB
  obtain ⟨n2, ho2, hsep2⟩ := exists_separating_branch hBC
  obtain ⟨n3, ho3, hsep3⟩ := exists_separating_branch hAC.symm
  set H1 := threshold (β - α)
  set H2 := threshold (γ - β)
  set H3 := threshold (α - γ)
  set D0 := det (B - A) (C - A)
  have hn1 : normSq n1 = 1 := by rcases ho1 with h | h <;> exact isAxis_normSq h
  have hn2 : normSq n2 = 1 := by rcases ho2 with h | h <;> exact isAxis_normSq h
  have hn3 : normSq n3 = 1 := by rcases ho3 with h | h <;> exact isAxis_normSq h
  have hH1 : 1 ≤ H1 := one_le_threshold _
  have hH2 : 1 ≤ H2 := one_le_threshold _
  have hH3 : 1 ≤ H3 := one_le_threshold _
  set K : Set (Vec × Vec) :=
    {x | H1 ≤ dot x.1 n1 ∧ H2 ≤ dot (x.2 - x.1) n2 ∧ H3 ≤ dot (-x.2) n3 ∧
      0 ≤ dot x.1 x.2 ∧ 0 ≤ dot (-x.1) (x.2 - x.1) ∧ 0 ≤ dot (-x.2) (x.1 - x.2) ∧
      0 ≤ det x.1 x.2 ∧ det x.1 x.2 ≤ D0}
  have hx0 : (B - A, C - A) ∈ K := by
    refine ⟨hsep1, ?_, ?_, haA, ?_, ?_, hpos, le_refl _⟩
    · have : (C - A) - (B - A) = C - B := by ext <;> simp
      rw [this]; exact hsep2
    · have : -(C - A) = A - C := by ext <;> simp
      rw [this]; exact hsep3
    · have h1' : -(B - A) = A - B := by ext <;> simp
      have h2' : (C - A) - (B - A) = C - B := by ext <;> simp
      rw [h1', h2']; exact haB
    · have h1' : -(C - A) = A - C := by ext <;> simp
      have h2' : (B - A) - (C - A) = B - C := by ext <;> simp
      rw [h1', h2']; exact haC
  have hKclosed : IsClosed K := by
    have hc1 : IsClosed {x : Vec × Vec | H1 ≤ dot x.1 n1} :=
      isClosed_le continuous_const (by unfold dot; fun_prop)
    have hc2 : IsClosed {x : Vec × Vec | H2 ≤ dot (x.2 - x.1) n2} :=
      isClosed_le continuous_const (by unfold dot; fun_prop)
    have hc3 : IsClosed {x : Vec × Vec | H3 ≤ dot (-x.2) n3} :=
      isClosed_le continuous_const (by unfold dot; fun_prop)
    have hc4 : IsClosed {x : Vec × Vec | 0 ≤ dot x.1 x.2} :=
      isClosed_le continuous_const (by unfold dot; fun_prop)
    have hc5 : IsClosed {x : Vec × Vec | 0 ≤ dot (-x.1) (x.2 - x.1)} :=
      isClosed_le continuous_const (by unfold dot; fun_prop)
    have hc6 : IsClosed {x : Vec × Vec | 0 ≤ dot (-x.2) (x.1 - x.2)} :=
      isClosed_le continuous_const (by unfold dot; fun_prop)
    have hc7 : IsClosed {x : Vec × Vec | 0 ≤ det x.1 x.2} :=
      isClosed_le continuous_const (by unfold det; fun_prop)
    have hc8 : IsClosed {x : Vec × Vec | det x.1 x.2 ≤ D0} :=
      isClosed_le (by unfold det; fun_prop) continuous_const
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter (hc6.inter (hc7.inter hc8))))))
  have hKbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Vec × Vec)]
    refine ⟨2, fun x hx => ?_⟩
    rcases hx with ⟨h1, h2, h3, ha1, ha2, ha3, hd0, hdle⟩
    have hns1 := normSq_ge_one_of_dot hn1 (le_trans hH1 h1)
    have hns2 := normSq_ge_one_of_dot hn2 (le_trans hH2 h2)
    have hns3 := normSq_ge_one_of_dot hn3 (le_trans hH3 h3)
    have hbd := acute_and_bounded hns1 hns2 hns3 ha1 ha2 ha3 hd0 (lt_of_le_of_lt hdle hlt)
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Prod.norm_def]
    refine max_le (norm_le_two_of_normSq_lt_two hbd.1) ?_
    have h3' : normSq x.2 < 2 := by
      have := hbd.2.2.1; simp only [normSq, Prod.fst_neg, Prod.snd_neg] at this ⊢; linarith
    exact norm_le_two_of_normSq_lt_two h3'
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKbdd
  have hcont : ContinuousOn (fun x : Vec × Vec => det x.1 x.2) K :=
    (show Continuous (fun x : Vec × Vec => det x.1 x.2) by unfold det; fun_prop).continuousOn
  obtain ⟨⟨P2, P3⟩, hPmem, hPmin⟩ := hKcomp.exists_isMinOn ⟨_, hx0⟩ hcont
  rcases hPmem with ⟨h1, h2, h3, ha1, ha2, ha3, hd0, hdle⟩
  have hDlt : det P2 P3 < 1 := lt_of_le_of_lt hdle hlt
  have hns1 := normSq_ge_one_of_dot hn1 (le_trans hH1 h1)
  have hns2 := normSq_ge_one_of_dot hn2 (le_trans hH2 h2)
  have hns3 := normSq_ge_one_of_dot hn3 (le_trans hH3 h3)
  obtain ⟨hb1, hb2, hb3, hDpos, ha1p, ha2p, ha3p⟩ :=
    acute_and_bounded hns1 hns2 hns3 ha1 ha2 ha3 hd0 hDlt
  have hKmin' : ∀ Q2 Q3 : Vec,
      H1 ≤ dot Q2 n1 → H2 ≤ dot (Q3 - Q2) n2 → H3 ≤ dot (-Q3) n3 →
      0 ≤ dot Q2 Q3 → 0 ≤ dot (-Q2) (Q3 - Q2) → 0 ≤ dot (-Q3) (Q2 - Q3) →
      0 ≤ det Q2 Q3 → det Q2 Q3 ≤ D0 → det P2 P3 ≤ det Q2 Q3 :=
    fun Q2 Q3 a1 a2 a3 a4 a5 a6 a7 a8 =>
      hPmin (show (Q2, Q3) ∈ K from ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩)
  have hfo := first_order_opt hKmin' h1 h2 h3 ha1p ha2p ha3p hDpos hdle
  obtain ⟨hA1, hA2, hA3⟩ := all_three_active hn1 hn2 hn3 hH1 hH2 hH3 h1 h2 h3 hDlt hfo
  have hfo_all : ∀ v1 v2 : Vec,
      0 ≤ dot v1 n1 → 0 ≤ dot (v2 - v1) n2 → 0 ≤ dot (-v2) n3 →
      0 ≤ det v1 P3 + det P2 v2 :=
    fun v1 v2 a1 a2 a3 => hfo v1 v2 (fun _ => a1) (fun _ => a2) (fun _ => a3)
  obtain ⟨l1, l2, l3, hl1, hl2, hl3, heuler, hs_eq1, hs_eq2, hs_eq3⟩ :=
    exists_multipliers hn1 hn2 hn3 hH1 hH2 hH3 hA1 hA2 hA3 hb1 hb2 hb3 hfo_all
  have hge2 := endgame_algebra ho1 ho2 ho3 rfl rfl rfl hl1 hl2 hl3 hs_eq1 hs_eq2 hs_eq3
  linarith

end

end CenterArea512731

theorem OMA.solution : type_of% @OMA.S_mo_512731.main := by
  intro A B C α β γ ⟨hAB, hAC, hBC⟩ haA haB haC
  have hle : 1 ≤ |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| := by
    by_cases hsign : 0 ≤ CenterArea512731.det (B - A) (C - A)
    · have h := CenterArea512731.main_oriented A B C α β γ hAB hAC hBC
        (by simpa [CenterArea512731.dot] using haA)
        (by simpa [CenterArea512731.dot] using haB)
        (by simpa [CenterArea512731.dot] using haC) hsign
      have heq : CenterArea512731.det (B - A) (C - A) =
          (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := rfl
      rw [heq] at h hsign
      rwa [abs_of_nonneg hsign]
    · push Not at hsign
      have hsign' : 0 ≤ CenterArea512731.det (C - A) (B - A) := by
        simp only [CenterArea512731.det, Prod.fst_sub, Prod.snd_sub] at hsign ⊢; linarith
      have h := CenterArea512731.main_oriented A C B α γ β hAC hAB hBC.symm
        (by simp only [CenterArea512731.dot, Prod.fst_sub, Prod.snd_sub]; linarith)
        (by simp only [CenterArea512731.dot, Prod.fst_sub, Prod.snd_sub]; linarith)
        (by simp only [CenterArea512731.dot, Prod.fst_sub, Prod.snd_sub]; linarith) hsign'
      have heq : CenterArea512731.det (C - A) (B - A) =
          -((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) := by
        simp only [CenterArea512731.det, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq] at h
      have hneg : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) < 0 := hsign
      rwa [abs_of_neg hneg]
  linarith
