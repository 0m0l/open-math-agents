import OMAStatements.S_mo_508711

open OMA.S_mo_508711 MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_508711

private noncomputable def coneSum (a b r s : ℝ) : ℂ :=
  (r : ℂ) * unitPoint a + (s : ℂ) * unitPoint b

private lemma norm_unit (a : ℝ) : ‖unitPoint a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

private lemma unit_add (a b : ℝ) : unitPoint (a + b) = unitPoint a * unitPoint b := by
  simp [unitPoint, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma unit_re (a : ℝ) : (unitPoint a).re = Real.cos a := by
  simp [unitPoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma unit_im (a : ℝ) : (unitPoint a).im = Real.sin a := by
  simp [unitPoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma rotate_coneSum (a b r s c : ℝ) :
    unitPoint (-c) * coneSum a b r s = coneSum (a - c) (b - c) r s := by
  simp only [coneSum, sub_eq_add_neg, unit_add]
  ring

private lemma norm_unit_sub (a b : ℝ) :
    ‖unitPoint a - unitPoint b‖ = 2 * |Real.sin ((a - b) / 2)| := by
  have ha : a = (a - b) + b := by ring
  conv_lhs => rw [ha, unit_add]
  have hf : unitPoint (a - b) * unitPoint b - unitPoint b =
      (unitPoint (a - b) - 1) * unitPoint b := by ring
  rw [hf, norm_mul, norm_unit, mul_one]
  unfold unitPoint
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma norm_unit_sub_le (a b : ℝ) : ‖unitPoint a - unitPoint b‖ ≤ |a - b| := by
  rw [norm_unit_sub, ← mul_div_cancel_left₀ |a - b| (show (2 : ℝ) ≠ 0 by norm_num)]
  have hs := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hs
  linarith

private lemma half_le_abs_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |x| / 2 ≤ |Real.sin x| := by
  have hp : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_four]
  calc
    _ ≤ (2 / Real.pi) * |x| := by simpa [div_eq_mul_inv, mul_comm] using
      (mul_le_mul_of_nonneg_right hp (abs_nonneg x))
    _ ≤ _ := Real.mul_abs_le_abs_sin hx

private lemma chord_lower {a b : ℝ} (hab : |a - b| ≤ Real.pi) :
    |a - b| / 2 ≤ ‖unitPoint a - unitPoint b‖ := by
  rw [norm_unit_sub]
  have hs : |(a - b) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hh := half_le_abs_sin hs
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hh
  linarith

private lemma cos_diff_bound (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ (|x| + |y|) * |x - y| / 2 := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_of_nonpos (show (-2 : ℝ) ≤ 0 by norm_num), neg_neg]
  have hx := Real.abs_sin_le_abs (x := (x + y) / 2)
  have hy := Real.abs_sin_le_abs (x := (x - y) / 2)
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hx hy
  calc
    _ ≤ 2 * ((|x| + |y|) / 2) * (|x - y| / 2) := by
      gcongr
      exact hx.trans (by linarith [abs_add_le x y])
    _ = _ := by ring

private lemma abs_cos_sub_one (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma norm_coneSum_le {a b r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖coneSum a b r s‖ ≤ r + s := by
  unfold coneSum
  simpa [norm_mul, norm_unit, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    abs_of_nonneg hs] using
    (norm_add_le ((r : ℂ) * unitPoint a) ((s : ℂ) * unitPoint b))

private lemma coneSum_sq (a b r s : ℝ) :
    (r + s) ^ 2 - ‖coneSum a b r s‖ ^ 2 = 2 * r * s * (1 - Real.cos (b - a)) := by
  have he : ‖unitPoint (-a) * coneSum a b r s‖ = ‖coneSum a b r s‖ := by
    rw [norm_mul, norm_unit, one_mul]
  rw [← he, rotate_coneSum, sub_self, Complex.sq_norm, Complex.normSq_apply]
  have hz : unitPoint 0 = 1 := by simp [unitPoint]
  simp only [coneSum, hz, mul_one, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, unit_re, unit_im]
  linear_combination -s ^ 2 * Real.sin_sq_add_cos_sq (b - a)

private lemma midpoint_error {δ a b r s : ℝ}
    (hδ : 0 ≤ δ) (hg : |b - a| ≤ 3 * δ) (hr : |s - r| ≤ δ ^ 2) :
    ‖coneSum a b r s -
      ((r + s) * Real.cos ((b - a) / 2) : ℝ) * unitPoint ((a + b) / 2)‖ ≤ 2 * δ ^ 3 := by
  let u := (a + b) / 2
  let v := (b - a) / 2
  have ha : a - u = -v := by dsimp [u, v]; ring
  have hb : b - u = v := by dsimp [u, v]; ring
  have huv : unitPoint (-u) * unitPoint u = 1 := by
    rw [← unit_add, neg_add_cancel]
    simp [unitPoint]
  change ‖coneSum a b r s - (((r + s) * Real.cos v : ℝ) : ℂ) * unitPoint u‖ ≤ _
  rw [← one_mul ‖_‖, ← norm_unit (-u), ← norm_mul, mul_sub, rotate_coneSum, ha, hb]
  have he :
      unitPoint (-u) * (((r + s) * Real.cos v : ℝ) : ℂ) * unitPoint u =
        (((r + s) * Real.cos v : ℝ) : ℂ) := by
    linear_combination (((r + s) * Real.cos v : ℝ) : ℂ) * huv
  rw [← mul_assoc, he]
  have hz : coneSum (-v) v r s - (((r + s) * Real.cos v : ℝ) : ℂ) =
      (((s - r) * Real.sin v : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [coneSum, Complex.mul_re, Complex.mul_im, unit_re, unit_im, Real.cos_neg,
        Real.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] <;> ring
  rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hv := Real.abs_sin_le_abs (x := v)
  dsimp [v] at hv
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hv
  calc
    _ ≤ δ ^ 2 * (2 * δ) := by
      gcongr
      linarith
    _ = _ := by ring

private lemma near_components {h t : ℝ} {p : Point} {z : ℂ} (hp : nearSum h p t z) :
    |p.1 - t| ≤ 2 * h ^ 2 ∧ ‖p.2 - z‖ ≤ 2 * h ^ 2 := by
  unfold nearSum at hp
  constructor
  · rw [← abs_of_nonneg (show 0 ≤ 2 * h ^ 2 by positivity), ← sq_le_sq]
    nlinarith [sq_nonneg ‖p.2 - z‖]
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).1
    nlinarith [sq_nonneg (p.1 - t)]

private lemma cos_gap_lower {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16)
    (hx : δ / 2 ≤ x) (hx' : x ≤ 3 * δ) (hy : δ / 2 ≤ y) (hy' : y ≤ 3 * δ) :
    δ * |x - y| / 8 ≤ |Real.cos x - Real.cos y| := by
  have hs : 0 ≤ (x + y) / 2 := by linarith
  have hs' : |(x + y) / 2| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg hs]
    linarith [Real.two_le_pi]
  have hd : |(x - y) / 2| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.two_le_pi]
  have hs₁ := half_le_abs_sin hs'
  have hd₁ := half_le_abs_sin hd
  rw [abs_of_nonneg hs] at hs₁
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hd₁
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_of_nonpos (show (-2 : ℝ) ≤ 0 by norm_num), neg_neg]
  calc
    _ = 2 * (δ / 4) * (|x - y| / 4) := by ring
    _ ≤ _ := by
      gcongr <;> linarith

private lemma abs_sq_sub_sq {x y E : ℝ} (hx : x ∈ Icc 0 4) (hy : y ∈ Icc 0 4)
    (hxy : |x - y| ≤ E) : |x ^ 2 - y ^ 2| ≤ 8 * E := by
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
    abs_of_nonneg (add_nonneg hx.1 hy.1), mul_comm 8]
  exact mul_le_mul hxy (by linarith [hx.2, hy.2]) (add_nonneg hx.1 hy.1)
    ((abs_nonneg _).trans hxy)

private lemma radial_defect {δ a b r s : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hr : r ∈ Icc 1 (1 + δ ^ 2))
    (hs : s ∈ Icc 1 (1 + δ ^ 2)) (hg : b - a ∈ Icc (δ / 2) (3 * δ)) :
    |(r + s) ^ 2 - ‖coneSum a b r s‖ ^ 2 - 2 * (1 - Real.cos (b - a))| ≤ 27 * δ ^ 4 := by
  have hd2 : δ ^ 2 ≤ 1 := by nlinarith
  have hp0 : 1 ≤ r * s := by
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ r * s := mul_le_mul hr.1 hs.1 zero_le_one (by linarith [hr.1])
  have hp1 : r * s ≤ 1 + 3 * δ ^ 2 := by
    calc
      _ ≤ (1 + δ ^ 2) * (1 + δ ^ 2) := mul_le_mul hr.2 hs.2 (by linarith [hs.1]) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hd2)]
  have hc0 := Real.cos_le_one (b - a)
  have hcsq : (b - a) ^ 2 ≤ (3 * δ) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith [hg.1]) hg.2 2
  have hc1 : 1 - Real.cos (b - a) ≤ (9 / 2) * δ ^ 2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := b - a)]
  rw [coneSum_sq, show 2 * r * s * (1 - Real.cos (b - a)) - 2 * (1 - Real.cos (b - a)) =
      2 * (r * s - 1) * (1 - Real.cos (b - a)) by ring,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))]
  calc
    _ ≤ 2 * (3 * δ ^ 2) * ((9 / 2) * δ ^ 2) := by
      gcongr <;> linarith
    _ = _ := by ring

private lemma norm_center_difference {x y : ℂ} {A B : ℝ} (hA : 1 ≤ A)
    (hx : ‖y‖ = 1) :
    ‖x - y‖ ≤ ‖(A : ℂ) * x - (B : ℂ) * y‖ + |A - B| := by
  have he : (A : ℂ) * (x - y) =
      ((A : ℂ) * x - (B : ℂ) * y) + (((B - A : ℝ) : ℂ) * y) := by
    push_cast
    ring
  have hn : ‖(A : ℂ)‖ = A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc
    ‖x - y‖ = 1 * ‖x - y‖ := by ring
    _ ≤ A * ‖x - y‖ := by gcongr
    _ = ‖(A : ℂ) * (x - y)‖ := by rw [norm_mul, hn]
    _ ≤ _ := by
      rw [he]
      convert norm_add_le ((A : ℂ) * x - (B : ℂ) * y) (((B - A : ℝ) : ℂ) * y) using 1
      rw [norm_mul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

private lemma triangle_sub (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- With angular separation of order δ and annulus width δ², both angles
are determined to within order δ³ by the thickened cone sum. -/
private lemma close_angles {δ a b r s a' b' r' s' : ℝ} {p : Point}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16)
    (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2))
    (ha' : a' ∈ Icc 0 (Real.pi / 2)) (hb' : b' ∈ Icc 0 (Real.pi / 2))
    (hr : r ∈ Icc 1 (1 + δ ^ 2)) (hs : s ∈ Icc 1 (1 + δ ^ 2))
    (hr' : r' ∈ Icc 1 (1 + δ ^ 2)) (hs' : s' ∈ Icc 1 (1 + δ ^ 2))
    (hg : b - a ∈ Icc (δ / 2) (3 * δ)) (hg' : b' - a' ∈ Icc (δ / 2) (3 * δ))
    (hp : nearSum (δ ^ 2) p (r + s) (coneSum a b r s))
    (hp' : nearSum (δ ^ 2) p (r' + s') (coneSum a' b' r' s')) :
    |a - a'| ≤ 3000 * δ ^ 3 ∧ |b - b'| ≤ 3000 * δ ^ 3 := by
  let t := r + s
  let t' := r' + s'
  let z := coneSum a b r s
  let z' := coneSum a' b' r' s'
  have hd2 : δ ^ 2 ≤ 1 := by nlinarith
  have hd4 : δ ^ 4 ≤ δ ^ 3 := by
    rw [show δ ^ 4 = δ ^ 3 * δ by ring]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have ht : t ∈ Icc 2 4 := ⟨by dsimp [t]; linarith [hr.1, hs.1],
    by dsimp [t]; linarith [hr.2, hs.2]⟩
  have ht' : t' ∈ Icc 2 4 := ⟨by dsimp [t']; linarith [hr'.1, hs'.1],
    by dsimp [t']; linarith [hr'.2, hs'.2]⟩
  have hz : ‖z‖ ∈ Icc 0 4 :=
    ⟨norm_nonneg _, (norm_coneSum_le (by linarith [hr.1]) (by linarith [hs.1])).trans ht.2⟩
  have hz' : ‖z'‖ ∈ Icc 0 4 :=
    ⟨norm_nonneg _, (norm_coneSum_le (by linarith [hr'.1]) (by linarith [hs'.1])).trans ht'.2⟩
  have hnear : |p.1 - t| ≤ 2 * δ ^ 4 ∧ ‖p.2 - z‖ ≤ 2 * δ ^ 4 := by
    simpa [← pow_mul] using near_components hp
  have hnear' : |p.1 - t'| ≤ 2 * δ ^ 4 ∧ ‖p.2 - z'‖ ≤ 2 * δ ^ 4 := by
    simpa [← pow_mul] using near_components hp'
  have htd : |t - t'| ≤ 4 * δ ^ 4 := by
    have ht0 := abs_sub_le t p.1 t'
    rw [abs_sub_comm t p.1] at ht0
    linarith [hnear.1, hnear'.1]
  have hzd : ‖z - z'‖ ≤ 4 * δ ^ 4 := by
    have hz0 := triangle_sub z p.2 z'
    rw [norm_sub_rev z p.2] at hz0
    linarith [hnear.2, hnear'.2]
  have htq := abs_sq_sub_sq (x := t) (y := t')
    ⟨by linarith [ht.1], ht.2⟩ ⟨by linarith [ht'.1], ht'.2⟩ htd
  have hzq := abs_sq_sub_sq hz hz' ((abs_norm_sub_norm_le z z').trans hzd)
  have hdef : |(t ^ 2 - ‖z‖ ^ 2) - (t' ^ 2 - ‖z'‖ ^ 2)| ≤ 64 * δ ^ 4 := by
    rw [show (t ^ 2 - ‖z‖ ^ 2) - (t' ^ 2 - ‖z'‖ ^ 2) =
      (t ^ 2 - t' ^ 2) + (-(‖z‖ ^ 2 - ‖z'‖ ^ 2)) by ring]
    have hh := abs_add_le (t ^ 2 - t' ^ 2) (-(‖z‖ ^ 2 - ‖z'‖ ^ 2))
    rw [abs_neg] at hh
    linarith
  let g := b - a
  let g' := b' - a'
  have hrad : |(t ^ 2 - ‖z‖ ^ 2) - 2 * (1 - Real.cos g)| ≤ 27 * δ ^ 4 :=
    radial_defect hδ hδ' hr hs hg
  have hrad' : |(t' ^ 2 - ‖z'‖ ^ 2) - 2 * (1 - Real.cos g')| ≤ 27 * δ ^ 4 :=
    radial_defect hδ hδ' hr' hs' hg'
  have hc : |Real.cos g - Real.cos g'| ≤ 60 * δ ^ 4 := by
    have he : 2 * (1 - Real.cos g') - 2 * (1 - Real.cos g) =
        2 * (Real.cos g - Real.cos g') := by ring
    have hh₁ := abs_sub_le (2 * (1 - Real.cos g')) (t' ^ 2 - ‖z'‖ ^ 2)
      (2 * (1 - Real.cos g))
    have hh₂ := abs_sub_le (t' ^ 2 - ‖z'‖ ^ 2) (t ^ 2 - ‖z‖ ^ 2)
      (2 * (1 - Real.cos g))
    rw [he, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
      abs_sub_comm (2 * (1 - Real.cos g')) (t' ^ 2 - ‖z'‖ ^ 2)] at hh₁
    rw [abs_sub_comm (t' ^ 2 - ‖z'‖ ^ 2) (t ^ 2 - ‖z‖ ^ 2)] at hh₂
    linarith [show 0 ≤ δ ^ 4 by positivity]
  have hgd : |g - g'| ≤ 480 * δ ^ 3 := by
    apply (mul_le_mul_iff_right₀ hδ).1
    have hh := (cos_gap_lower hδ hδ' hg.1 hg.2 hg'.1 hg'.2).trans hc
    nlinarith only [hh]
  let u := (a + b) / 2
  let u' := (a' + b') / 2
  let A := t * Real.cos (g / 2)
  let B := t' * Real.cos (g' / 2)
  have hA : 1 ≤ A := by
    have hg2 : (g / 2) ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        (pow_le_pow_left₀ (show 0 ≤ g / 2 by linarith [hg.1])
          (show g / 2 ≤ 1 by linarith [hg.2]) 2)
    have hc2 := Real.one_sub_sq_div_two_le_cos (x := g / 2)
    calc
      1 = 2 * (1 / 2) := by norm_num
      _ ≤ A := by dsimp [A]; gcongr <;> linarith [ht.1]
  have hAB : |A - B| ≤ 964 * δ ^ 3 := by
    have he : A - B =
        (t - t') * Real.cos (g / 2) + t' * (Real.cos (g / 2) - Real.cos (g' / 2)) := by
      dsimp [A, B]
      ring
    have hcd := Real.abs_cos_sub_cos_le (g / 2) (g' / 2)
    rw [show g / 2 - g' / 2 = (g - g') / 2 by ring, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hcd
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ t' by linarith [ht'.1])]
    calc
      _ ≤ (4 * δ ^ 4) * 1 + 4 * (240 * δ ^ 3) := by
        gcongr <;> first | exact Real.abs_cos_le_one _ | exact ht'.2 | linarith
      _ ≤ _ := by linarith
  have hgap : |b - a| ≤ 3 * δ := by rw [abs_of_nonneg (by linarith [hg.1])]; exact hg.2
  have hgap' : |b' - a'| ≤ 3 * δ := by
    rw [abs_of_nonneg (by linarith [hg'.1])]; exact hg'.2
  have hm : ‖z - (A : ℂ) * unitPoint u‖ ≤ 2 * δ ^ 3 :=
    midpoint_error hδ.le hgap (abs_le.mpr ⟨by linarith [hr.2, hs.1], by linarith [hr.1, hs.2]⟩)
  have hm' : ‖z' - (B : ℂ) * unitPoint u'‖ ≤ 2 * δ ^ 3 :=
    midpoint_error hδ.le hgap' (abs_le.mpr ⟨by linarith [hr'.2, hs'.1], by linarith [hr'.1, hs'.2]⟩)
  have hcent : ‖(A : ℂ) * unitPoint u - (B : ℂ) * unitPoint u'‖ ≤ 8 * δ ^ 3 := by
    have hh := (triangle_sub ((A : ℂ) * unitPoint u) z ((B : ℂ) * unitPoint u')).trans
      (add_le_add le_rfl (triangle_sub z z' ((B : ℂ) * unitPoint u')))
    rw [norm_sub_rev ((A : ℂ) * unitPoint u) z] at hh
    linarith
  have hud : |u - u'| ≤ 1944 * δ ^ 3 := by
    have h : |u - u'| ≤ Real.pi := by
      apply abs_le.mpr
      dsimp [u, u']
      exact ⟨by linarith [ha.1, hb.1, ha'.2, hb'.2, Real.pi_pos],
        by linarith [ha'.1, hb'.1, ha.2, hb.2, Real.pi_pos]⟩
    have h1 := (chord_lower h).trans (norm_center_difference (B := B) hA (norm_unit u'))
    linarith
  have h₁ : a - a' = (u - u') - (g - g') / 2 := by dsimp [u, u', g, g']; ring
  have h₂ : b - b' = (u - u') + (g - g') / 2 := by dsimp [u, u', g, g']; ring
  rw [h₁, h₂]
  have hdiv : |(g - g') / 2| ≤ 240 * δ ^ 3 := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hδ3 : 0 ≤ δ ^ 3 := by positivity
  exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩

/-- Rotate so the second sector points along the real axis, then subtract
time from the real coordinate. This removes the first-order radial motion. -/
private noncomputable def frame (B : ℝ) (p : Point) : ℝ × (ℝ × ℝ) :=
  let w := unitPoint (-B) * p.2 - (p.1 : ℂ)
  (p.1, (w.re, w.im))

private lemma frame_preserving (B : ℝ) : MeasurePreserving (frame B) := by
  have h₁ : MeasurePreserving
      (fun p : Point => (p.1, unitPoint (-B) * p.2 - (p.1 : ℂ))) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun (t : ℝ) (z : ℂ) => unitPoint (-B) * z - (t : ℂ)) ?_ ?_
    · exact (show Continuous (fun p : Point => unitPoint (-B) * p.2 - (p.1 : ℂ)) by
        fun_prop).measurable
    · filter_upwards [] with t
      have hrot : MeasurePreserving (fun z : ℂ => unitPoint (-B) * z) :=
        (rotation (Circle.exp (-B))).measurePreserving
      exact ((measurePreserving_add_right (volume : Measure ℂ) (-(t : ℂ))).comp hrot).map_eq
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    Complex.volume_preserving_equiv_real_prod).comp h₁

private def interval (x e : ℝ) : Set ℝ := Icc (x - e) (x + e)

private noncomputable def plate (δ A B : ℝ) : Set Point :=
  frame B ⁻¹' (interval 2 (4 * δ ^ 2) ×ˢ
    (interval (Real.cos (A - B) - 1) (40000 * δ ^ 4) ×ˢ
      interval (Real.sin (A - B)) (8 * δ ^ 2)))

private lemma measure_plate (δ A B : ℝ) : volume (plate δ A B) =
    ENNReal.ofReal (10240000 * δ ^ 8) := by
  unfold plate
  rw [(frame_preserving B).measure_preimage (by
    unfold interval
    exact (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).nullMeasurableSet)]
  change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) _ = _
  rw [Measure.prod_prod, Measure.prod_prod]
  unfold interval
  simp only [Real.volume_Icc]
  have hx : 2 + 4 * δ ^ 2 - (2 - 4 * δ ^ 2) = 8 * δ ^ 2 := by ring
  have hy : Real.cos (A - B) - 1 + 40000 * δ ^ 4 -
      (Real.cos (A - B) - 1 - 40000 * δ ^ 4) = 80000 * δ ^ 4 := by ring
  have hz : Real.sin (A - B) + 8 * δ ^ 2 - (Real.sin (A - B) - 8 * δ ^ 2) =
      16 * δ ^ 2 := by ring
  rw [hx, hy, hz, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 80000 * δ ^ 4),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * δ ^ 2)]
  congr 1
  ring

private lemma abs_rot_re (B : ℝ) (z w : ℂ) :
    |(unitPoint (-B) * z).re - (unitPoint (-B) * w).re| ≤ ‖z - w‖ := by
  rw [← Complex.sub_re, ← mul_sub]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_unit, one_mul])

private lemma abs_rot_im (B : ℝ) (z w : ℂ) :
    |(unitPoint (-B) * z).im - (unitPoint (-B) * w).im| ≤ ‖z - w‖ := by
  rw [← Complex.sub_im, ← mul_sub]
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_unit, one_mul])

private lemma near_plate {δ A B a b r s : ℝ} {p : Point}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hab : |A - B| ≤ 3 * δ)
    (ha : |a - A| ≤ δ ^ 2) (ha' : |a - A| ≤ 3000 * δ ^ 3) (hb : |b - B| ≤ δ ^ 2)
    (hr : r ∈ Icc 1 (1 + δ ^ 2)) (hs : s ∈ Icc 1 (1 + δ ^ 2))
    (hp : nearSum (δ ^ 2) p (r + s) (coneSum a b r s)) :
    p ∈ plate δ A B := by
  let z := coneSum a b r s
  have hd2 : δ ^ 2 ≤ δ := by nlinarith
  have hd4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr (show δ ^ 2 ≤ 1 by linarith))]
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hr2 : r ≤ 2 := by linarith [hr.2]
  have hs2 : s ≤ 2 := by linarith [hs.2]
  have hn : |p.1 - (r + s)| ≤ 2 * δ ^ 4 ∧ ‖p.2 - z‖ ≤ 2 * δ ^ 4 := by
    simpa [← pow_mul] using near_components hp
  have hτ : |p.1 - 2| ≤ 4 * δ ^ 2 := by
    have hh := abs_sub_le p.1 (r + s) 2
    rw [abs_of_nonneg (show 0 ≤ r + s - 2 by linarith [hr.1, hs.1])] at hh
    linarith [hn.1, hr.2, hs.2]
  have hre : (unitPoint (-B) * z).re =
      r * Real.cos (a - B) + s * Real.cos (b - B) := by
    rw [show z = coneSum a b r s from rfl, rotate_coneSum]
    simp [coneSum, Complex.mul_re, unit_re]
  have him : (unitPoint (-B) * z).im =
      r * Real.sin (a - B) + s * Real.sin (b - B) := by
    rw [show z = coneSum a b r s from rfl, rotate_coneSum]
    simp [coneSum, Complex.mul_im, unit_im]
  have hsin : |(unitPoint (-B) * z).im - Real.sin (A - B)| ≤ 5 * δ ^ 2 := by
    rw [him, show r * Real.sin (a - B) + s * Real.sin (b - B) - Real.sin (A - B) =
      (r * (Real.sin (a - B) - Real.sin (A - B)) + (r - 1) * Real.sin (A - B)) +
        s * Real.sin (b - B) by ring]
    have hx := Real.abs_sin_sub_sin_le (a - B) (A - B)
    rw [show a - B - (A - B) = a - A by ring] at hx
    have hy := Real.abs_sin_le_abs (x := b - B)
    have hz := Real.abs_sin_le_one (x := A - B)
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
    simp only [abs_mul, abs_of_nonneg hr0, abs_of_nonneg hs0,
      abs_of_nonneg (sub_nonneg.mpr hr.1)]
    calc
      _ ≤ 2 * δ ^ 2 + δ ^ 2 * 1 + 2 * δ ^ 2 := by
        gcongr <;> first | exact hx.trans ha | exact hy.trans hb | exact hz | linarith [hr.2]
      _ = _ := by ring
  have hcos : |(unitPoint (-B) * z).re - (r + s) - (Real.cos (A - B) - 1)| ≤
      30010 * δ ^ 4 := by
    rw [hre, show r * Real.cos (a - B) + s * Real.cos (b - B) - (r + s) -
        (Real.cos (A - B) - 1) =
      (r * (Real.cos (a - B) - Real.cos (A - B)) + (r - 1) * (Real.cos (A - B) - 1)) +
        s * (Real.cos (b - B) - 1) by ring]
    have haB : |a - B| ≤ 4 * δ := by
      linarith [abs_sub_le a A B]
    have hx := cos_diff_bound (a - B) (A - B)
    rw [show a - B - (A - B) = a - A by ring] at hx
    have hx' : |Real.cos (a - B) - Real.cos (A - B)| ≤ 15000 * δ ^ 4 := by
      refine hx.trans ?_
      calc
        _ ≤ (5 * δ + 5 * δ) * (3000 * δ ^ 3) / 2 := by
          gcongr <;> linarith
        _ = _ := by ring
    have hy : |Real.cos (b - B) - 1| ≤ δ ^ 4 / 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs, ← pow_mul] at hh
      norm_num at hh
      linarith [abs_cos_sub_one (b - B)]
    have hz : |Real.cos (A - B) - 1| ≤ 8 * δ ^ 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hh
      nlinarith [abs_cos_sub_one (A - B)]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
    simp only [abs_mul, abs_of_nonneg hr0, abs_of_nonneg hs0,
      abs_of_nonneg (sub_nonneg.mpr hr.1)]
    calc
      _ ≤ 2 * (15000 * δ ^ 4) + δ ^ 2 * (8 * δ ^ 2) + 2 * (δ ^ 4 / 2) := by
        gcongr <;> linarith [hr.2]
      _ ≤ _ := by nlinarith [show 0 ≤ δ ^ 4 by positivity]
  have hR := (abs_rot_re B p.2 z).trans hn.2
  have hI := (abs_rot_im B p.2 z).trans hn.2
  have hfinalI : |(unitPoint (-B) * p.2).im - Real.sin (A - B)| ≤ 8 * δ ^ 2 := by
    have hh := abs_sub_le (unitPoint (-B) * p.2).im (unitPoint (-B) * z).im (Real.sin (A - B))
    linarith [show 0 ≤ δ ^ 2 by positivity]
  have hfinalR : |(unitPoint (-B) * p.2).re - p.1 - (Real.cos (A - B) - 1)| ≤ 40000 * δ ^ 4 := by
    rw [show (unitPoint (-B) * p.2).re - p.1 - (Real.cos (A - B) - 1) =
      (((unitPoint (-B) * p.2).re - (unitPoint (-B) * z).re) - (p.1 - (r + s))) +
        ((unitPoint (-B) * z).re - (r + s) - (Real.cos (A - B) - 1)) by ring]
    have hh := abs_sub ((unitPoint (-B) * p.2).re - (unitPoint (-B) * z).re) (p.1 - (r + s))
    refine (abs_add_le _ ((unitPoint (-B) * z).re - (r + s) -
      (Real.cos (A - B) - 1))).trans ((add_le_add hh le_rfl).trans ?_)
    linarith [hn.1, show 0 ≤ δ ^ 4 by positivity]
  simp only [plate, mem_preimage, frame, mem_prod, interval, mem_Icc, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  exact ⟨⟨by linarith [(abs_le.mp hτ).1], by linarith [(abs_le.mp hτ).2]⟩,
    ⟨by linarith [(abs_le.mp hfinalR).1], by linarith [(abs_le.mp hfinalR).2]⟩,
    ⟨by linarith [(abs_le.mp hfinalI).1], by linarith [(abs_le.mp hfinalI).2]⟩⟩

private def edge (h : ℝ) (i : ℕ) (upper : Bool) : ℝ :=
  if upper then (i : ℝ) * h else ((i : ℝ) - 1) * h

private lemma angular_extent {h a : ℝ} {i : ℕ}
    (hh : 0 < h) (hi : i ∈ sectorIndices h) (ha : inSector h i a) :
    a ∈ Icc 0 (Real.pi / 2) := by
  have hi' := Finset.mem_Icc.mp hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi'.1
  have hi2 : (i : ℝ) ≤ Real.pi / (2 * h) :=
    (Nat.le_floor_iff (by positivity : 0 ≤ Real.pi / (2 * h))).mp hi'.2
  unfold inSector at ha
  refine ⟨(mul_nonneg (by linarith) hh.le).trans ha.1, ha.2.trans ?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < 2 * h)).mp hi2
  linarith

private lemma radial_extent {h r : ℝ} (hr : inAnnulus h 0 r) : r ∈ Icc 1 (1 + h) := by
  simpa [inAnnulus] using hr

private lemma gap_extent {δ a b : ℝ} {D i j : ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hD : (D : ℝ) * δ = 1)
    (hij : i < j) (hlo : D ≤ separation i j) (hhi : separation i j < 2 * D)
    (ha : inSector (δ ^ 2) i a) (hb : inSector (δ ^ 2) j b) :
    b - a ∈ Icc (δ / 2) (3 * δ) := by
  have hs : separation i j = j - i := by unfold separation; omega
  rw [hs] at hlo hhi
  have h₁ : (D : ℝ) ≤ (j : ℝ) - i := by
    have hn : D + i ≤ j := by omega
    exact_mod_cast (show (D : ℝ) ≤ (j : ℝ) - i from by
      have hc : (D : ℝ) + i ≤ j := by exact_mod_cast hn
      linarith)
  have h₂ : (j : ℝ) - i ≤ 2 * D := by
    have hn : j ≤ i + 2 * D := by omega
    have hc : (j : ℝ) ≤ i + 2 * D := by exact_mod_cast hn
    linarith
  have h₃ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg δ)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg δ)
  have hnorm : (D : ℝ) * δ ^ 2 = δ := by linear_combination δ * hD
  have hd : δ ^ 2 ≤ δ / 2 := by nlinarith
  unfold inSector at ha hb
  exact ⟨by nlinarith [ha.2, hb.1], by nlinarith [ha.1, hb.2]⟩

private lemma abs_edge {h a : ℝ} {i : ℕ} (ha : inSector h i a) (upper : Bool) :
    |a - edge h i upper| ≤ h := by
  unfold inSector at ha
  cases upper <;> simp only [edge, Bool.false_eq_true, if_false, if_true] <;>
    exact abs_le.mpr ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩

private lemma edge_close {h a a' E : ℝ} {i i' : ℕ}
    (hh : 0 ≤ h) (hne : i ≠ i') (ha : inSector h i a) (ha' : inSector h i' a')
    (hab : |a - a'| ≤ E) : ∃ upper, |a - edge h i upper| ≤ E := by
  unfold inSector at ha ha'
  have hle := abs_le.mp hab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
    have hm := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ (i' : ℝ) - 1 by linarith) hh
    refine ⟨true, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [edge, if_true] <;>
      linarith [ha.2, ha'.1, hle.1, hle.2, abs_nonneg (a - a')]
  · have hn : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hgt
    have hm := mul_le_mul_of_nonneg_right (show (i' : ℝ) ≤ (i : ℝ) - 1 by linarith) hh
    refine ⟨false, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      simp only [edge, Bool.false_eq_true, if_false] <;>
      linarith [ha.1, ha'.2, hle.1, hle.2, abs_nonneg (a - a')]

private lemma hit_mem {h : ℝ} {D : ℕ} {p : Point} {ij : ℕ × ℕ} :
    ij ∈ hits h 0 0 D p ↔
      ij.1 ∈ sectorIndices h ∧ ij.2 ∈ sectorIndices h ∧
        D ≤ separation ij.1 ij.2 ∧ separation ij.1 ij.2 < 2 * D ∧
        hit h 0 0 ij.1 ij.2 p := by
  classical
  simp [hits, and_assoc]

private lemma hit_swap {h : ℝ} {p : Point} {i j : ℕ} (hp : hit h 0 0 i j p) :
    hit h 0 0 j i p := by
  obtain ⟨a, b, r, s, ha, hb, hr, hs, hp⟩ := hp
  exact ⟨b, a, s, r, hb, ha, hs, hr, by simpa only [add_comm] using hp⟩

private lemma swap_mem {h : ℝ} {D : ℕ} {p : Point} {ij : ℕ × ℕ} (hp : ij ∈ hits h 0 0 D p) :
    ij.swap ∈ hits h 0 0 D p := by
  obtain ⟨hi, hj, hlo, hhi, hp⟩ := hit_mem.mp hp
  have he : separation ij.2 ij.1 = separation ij.1 ij.2 := by simp [separation, add_comm]
  exact hit_mem.mpr ⟨hj, hi, he ▸ hlo, he ▸ hhi, hit_swap hp⟩

private def ordered (ij : ℕ × ℕ) : ℕ × ℕ :=
  if ij.1 < ij.2 then ij else ij.swap

private lemma ordered_lt {h : ℝ} {D : ℕ} {p : Point} {ij : ℕ × ℕ} (hD : 0 < D)
    (hp : ij ∈ hits h 0 0 D p) : (ordered ij).1 < (ordered ij).2 := by
  have hsep := (hit_mem.mp hp).2.2.1
  unfold ordered separation at *
  split_ifs <;> simp_all <;> omega

private lemma ordered_mem {h : ℝ} {D : ℕ} {p : Point} {ij : ℕ × ℕ}
    (hp : ij ∈ hits h 0 0 D p) : ordered ij ∈ hits h 0 0 D p := by
  unfold ordered
  split_ifs
  · exact hp
  · exact swap_mem hp

private lemma ordered_two {h : ℝ} {D : ℕ} {p : Point} (hD : 0 < D)
    (hp : 2 < (hits h 0 0 D p).card) :
    ∃ u v : ℕ × ℕ, u ∈ hits h 0 0 D p ∧ v ∈ hits h 0 0 D p ∧
      u.1 < u.2 ∧ v.1 < v.2 ∧ u ≠ v := by
  have hnon : (hits h 0 0 D p).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hnon
  have hdiff : ∃ v ∈ hits h 0 0 D p, ordered v ≠ ordered u := by
    by_contra! he
    have hsub : hits h 0 0 D p ⊆ {ordered u, (ordered u).swap} := by
      intro v hv
      have hh := he v hv
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : v.1 < v.2
      · rw [show ordered v = v by simp [ordered, hlt]] at hh
        exact Or.inl hh
      · rw [show ordered v = v.swap by simp [ordered, hlt]] at hh
        exact Or.inr (by simpa using congrArg Prod.swap hh)
    have hcard := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  obtain ⟨v, hv, huv⟩ := hdiff
  exact ⟨ordered u, ordered v, ordered_mem hu, ordered_mem hv,
    ordered_lt hD hu, ordered_lt hD hv, Ne.symm huv⟩

/-- Two angular boundaries give four forward pairs and four reversed
pairs. Their common neighborhood has positive volume. -/
private lemma at_peak {δ : ℝ} {D : ℕ} (hδ : 0 < δ) (hD : (D : ℝ) * δ = 1)
    (hD16 : 16 ≤ D) :
    8 ≤ essSup (overlap (δ ^ 2) 0 0 D) volume := by
  classical
  let a := δ ^ 2
  let b := ((D : ℝ) + 2) * δ ^ 2
  let center : Point := (2, coneSum a b 1 1)
  let L := Finset.Icc (1 : ℕ) 2
  let R := Finset.Icc (D + 2) (D + 3)
  let U := L.product R
  let swapE : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨Prod.swap, Prod.swap_injective⟩
  let V := U.map swapE
  have hsize : (U ∪ V).card = 8 := by
    have hU : U.card = 4 := by
      simp [U, L, R, Finset.card_product, Nat.card_Icc]
    have hdis : Disjoint U V := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hi hj
      obtain ⟨⟨x, y⟩, hy, he⟩ := Finset.mem_map.mp hj
      change (y, x) = (i, j) at he
      cases he
      have hi' := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
      have hy' := Finset.mem_Icc.mp (Finset.mem_product.mp hy).2
      omega
    rw [Finset.card_union_of_disjoint hdis, Finset.card_map, hU]
  have hind : ∀ i : ℕ, 1 ≤ i → i ≤ D + 3 → i ∈ sectorIndices (δ ^ 2) := by
    intro i hi hi'
    apply Finset.mem_Icc.mpr
    refine ⟨hi, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    apply (le_div_iff₀ (by positivity)).2
    have hD16' : (16 : ℝ) ≤ D := by exact_mod_cast hD16
    have hii : (i : ℝ) ≤ (D : ℝ) + 3 := by exact_mod_cast hi'
    have hip : (i : ℝ) ≤ (D : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((D : ℝ) - 16)]
    have hDsq : (D : ℝ) ^ 2 * δ ^ 2 = 1 := by nlinarith only [congrArg (· ^ 2) hD]
    have hm := mul_le_mul_of_nonneg_right hip (sq_nonneg δ)
    linarith [Real.two_le_pi]
  have hpeak : ∀ p ∈ Metric.ball center (δ ^ 4), (8 : ℝ≥0∞) ≤ overlap (δ ^ 2) 0 0 D p := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp
    have hnear : nearSum (δ ^ 2) p 2 (coneSum a b 1 1) := by
      have hreal : |p.1 - 2| ≤ δ ^ 4 := by simpa [center, Real.norm_eq_abs] using hp.1.le
      have hcomp : ‖p.2 - coneSum a b 1 1‖ ≤ δ ^ 4 := hp.2.le
      have hreal' := pow_le_pow_left₀ (abs_nonneg _) hreal 2
      have hcomp' := pow_le_pow_left₀ (norm_nonneg _) hcomp 2
      rw [sq_abs] at hreal'
      unfold nearSum
      nlinarith [sq_nonneg (δ ^ 4)]
    have hsub : U ⊆ hits (δ ^ 2) 0 0 D p := by
      rintro ⟨i, j⟩ hj
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hj
      have hi := Finset.mem_Icc.mp hi
      have hj := Finset.mem_Icc.mp hj
      have hiR : (1 : ℝ) ≤ i ∧ (i : ℝ) ≤ 2 :=
        ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      have hjR : (D : ℝ) + 2 ≤ j ∧ (j : ℝ) ≤ (D : ℝ) + 3 :=
        ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
      refine hit_mem.mpr ⟨hind i hi.1 (by omega), hind j (by omega) hj.2, ?_, ?_, ?_⟩
      · unfold separation
        omega
      · unfold separation
        omega
      · refine ⟨a, b, 1, 1, ?_, ?_, ?_, ?_, ?_⟩
        · unfold inSector a
          constructor
          · simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (show (i : ℝ) - 1 ≤ 1 by linarith [hiR.2]) (sq_nonneg δ)
          · simpa only [one_mul] using mul_le_mul_of_nonneg_right hiR.1 (sq_nonneg δ)
        · unfold inSector b
          constructor <;> gcongr <;> linarith [hjR.1, hjR.2]
        · simp [inAnnulus, sq_nonneg]
        · simp [inAnnulus, sq_nonneg]
        · rw [show (1 : ℝ) + 1 = 2 by norm_num]
          simpa [coneSum] using hnear
    have hsub' : U ∪ V ⊆ hits (δ ^ 2) 0 0 D p := by
      intro ij hij
      rcases Finset.mem_union.mp hij with hi | hi
      · exact hsub hi
      · obtain ⟨ij', hij', rfl⟩ := Finset.mem_map.mp hi
        exact swap_mem (hsub hij')
    have hc := Finset.card_le_card hsub'
    rw [hsize] at hc
    unfold overlap
    exact_mod_cast hc
  by_contra! hlt
  have hae := ENNReal.ae_le_essSup (μ := volume) (overlap (δ ^ 2) 0 0 D)
  have hn : ∀ᵐ p ∂(volume : Measure Point), p ∉ Metric.ball center (δ ^ 4) :=
    hae.mono fun p hp hball => (not_le_of_gt hlt) ((hpeak p hball).trans hp)
  have hz : volume (Metric.ball center (δ ^ 4)) = 0 := by
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hn
  exact (Metric.measure_ball_pos volume center (show 0 < δ ^ 4 by positivity)).ne' hz

private def windowIndices (D : ℕ) : Finset ((ℕ × ℕ) × (Bool × Bool)) :=
  ((Finset.Icc 1 (2 * D ^ 2)).product (Finset.range (2 * D))).product Finset.univ

private noncomputable def window (δ : ℝ) (ij : (ℕ × ℕ) × (Bool × Bool)) : Set Point :=
  let i := ij.1.1
  let j := i + ij.1.2
  if ij.2.1 then
    plate δ (edge (δ ^ 2) j ij.2.2) (edge (δ ^ 2) i false)
  else
    plate δ (edge (δ ^ 2) i ij.2.2) (edge (δ ^ 2) j false)

private lemma edge_in_sector (h : ℝ) (hh : 0 ≤ h) (i : ℕ) (upper : Bool) :
    inSector h i (edge h i upper) := by
  have hle : ((i : ℝ) - 1) * h ≤ (i : ℝ) * h :=
    mul_le_mul_of_nonneg_right (by linarith) hh
  cases upper <;> simp [inSector, edge, hle]

private lemma edge_gap {δ : ℝ} {D i d : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16)
    (hD : (D : ℝ) * δ = 1) (hd : d < 2 * D) (u v : Bool) :
    |edge (δ ^ 2) i u - edge (δ ^ 2) (i + d) v| ≤ 3 * δ := by
  have hi := edge_in_sector (δ ^ 2) (sq_nonneg δ) i u
  have hj := edge_in_sector (δ ^ 2) (sq_nonneg δ) (i + d) v
  unfold inSector at hi hj
  push_cast at hj
  have hd' : (d : ℝ) ≤ 2 * D := by exact_mod_cast hd.le
  have hmul := mul_le_mul_of_nonneg_right hd' (sq_nonneg δ)
  have hnorm : (D : ℝ) * δ ^ 2 = δ := by linear_combination δ * hD
  have hnon : 0 ≤ (d : ℝ) * δ ^ 2 := by positivity
  apply abs_le.mpr
  exact ⟨by nlinarith [hi.1, hj.2], by nlinarith [hi.2, hj.1]⟩

private lemma sector_index_bound {δ : ℝ} {D i : ℕ} (hδ : 0 < δ)
    (hD : (D : ℝ) * δ = 1) (hi : i ∈ sectorIndices (δ ^ 2)) :
    i ≤ 2 * D ^ 2 := by
  have hf := (Nat.le_floor_iff (by positivity : 0 ≤ Real.pi / (2 * δ ^ 2))).mp
    (Finset.mem_Icc.mp hi).2
  have hi' := (le_div_iff₀ (by positivity : 0 < 2 * δ ^ 2)).mp hf
  have hDsq : (D : ℝ) ^ 2 * δ ^ 2 = 1 := by nlinarith only [congrArg (· ^ 2) hD]
  have h : (i : ℝ) * δ ^ 2 ≤ (2 * (D : ℝ) ^ 2) * δ ^ 2 := by
    nlinarith [Real.pi_lt_four]
  exact_mod_cast (mul_le_mul_iff_left₀ (sq_pos_of_pos hδ)).mp h

/-- Points above half the peak meet two distinct forward pairs. The
angular estimate puts one angle near an endpoint of its sector. -/
private lemma halfMax_subset {δ : ℝ} {D : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16)
    (hD : (D : ℝ) * δ = 1) (hD16 : 16 ≤ D) :
    halfMax (δ ^ 2) 0 0 D ⊆ ⋃ ij ∈ windowIndices D, window δ ij := by
  intro p hp
  have h4 : (4 : ℝ≥0∞) ≤ overlap (δ ^ 2) 0 0 D p := by
    change (1 / 2 : ℝ≥0∞) * essSup (overlap (δ ^ 2) 0 0 D) volume ≤ _ at hp
    have hh := mul_le_mul_of_nonneg_left (at_peak hδ hD hD16)
      (show 0 ≤ (1 / 2 : ℝ≥0∞) from zero_le)
    have hnum : (1 / 2 : ℝ≥0∞) * 8 = 4 := by
      rw [one_div, show (8 : ℝ≥0∞) = 2 * 4 by norm_num]
      exact ENNReal.inv_mul_cancel_left (by norm_num) (by simp)
    rw [hnum] at hh
    exact hh.trans hp
  have hcard : 4 ≤ (hits (δ ^ 2) 0 0 D p).card := by
    unfold overlap at h4
    exact_mod_cast h4
  obtain ⟨⟨i, j⟩, ⟨i', j'⟩, hu, hv, hij, hij', huv⟩ :=
    ordered_two (by omega : 0 < D) (show 2 < (hits (δ ^ 2) 0 0 D p).card by omega)
  obtain ⟨hi, hj, hlo, hhi, a, b, r, s, ha, hb, hr, hs, hz⟩ := hit_mem.mp hu
  obtain ⟨hi', hj', hlo', hhi', a', b', r', s', ha', hb', hr', hs', hz'⟩ := hit_mem.mp hv
  have hang := close_angles hδ hδ'
    (angular_extent (by positivity) hi ha) (angular_extent (by positivity) hj hb)
    (angular_extent (by positivity) hi' ha') (angular_extent (by positivity) hj' hb')
    (radial_extent hr) (radial_extent hs) (radial_extent hr') (radial_extent hs')
    (gap_extent hδ hδ' hD hij hlo hhi ha hb)
    (gap_extent hδ hδ' hD hij' hlo' hhi' ha' hb') hz hz'
  let d := j - i
  have hjd : i + d = j := by dsimp [d]; omega
  have hd : d < 2 * D := by
    change separation i j < 2 * D at hhi
    unfold separation at hhi
    dsimp [d]
    omega
  have hidx (f u : Bool) : ((i, d), (f, u)) ∈ windowIndices D := by
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_range.mpr hd⟩, Finset.mem_univ _⟩
    · exact (Finset.mem_Icc.mp hi).1
    · exact sector_index_bound hδ hD hi
  by_cases hs₁ : i = i'
  · have hs₂ : j ≠ j' := by
      intro h
      exact huv (Prod.ext hs₁ h)
    obtain ⟨u, hu⟩ := edge_close (sq_nonneg δ) hs₂ hb hb' hang.2
    refine mem_iUnion.mpr ⟨((i, d), (true, u)), mem_iUnion.mpr ⟨hidx true u, ?_⟩⟩
    simp only [window, if_true, hjd]
    have he := edge_gap (i := i) hδ hδ' hD hd false u
    rw [hjd, abs_sub_comm] at he
    refine near_plate hδ hδ' he (abs_edge hb u) hu (abs_edge ha false)
      (radial_extent hs) (radial_extent hr) ?_
    simpa only [coneSum, add_comm] using hz
  · obtain ⟨u, hu⟩ := edge_close (sq_nonneg δ) hs₁ ha ha' hang.1
    refine mem_iUnion.mpr ⟨((i, d), (false, u)), mem_iUnion.mpr ⟨hidx false u, ?_⟩⟩
    simp only [window, Bool.false_eq_true, if_false, hjd]
    have he := edge_gap (i := i) hδ hδ' hD hd u false
    rw [hjd] at he
    exact near_plate hδ hδ' he (abs_edge ha u) hu (abs_edge hb false)
      (radial_extent hr) (radial_extent hs) hz

private lemma halfMax_upper {δ : ℝ} {D : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16)
    (hD : (D : ℝ) * δ = 1) (hD16 : 16 ≤ D) :
    volume (halfMax (δ ^ 2) 0 0 D) ≤ ENNReal.ofReal (163840000 * δ ^ 5) := by
  have hc : (windowIndices D).card = 16 * D ^ 3 := by
    simp [windowIndices, Finset.card_product, Fintype.card_prod]
    ring
  calc
    _ ≤ ∑ ij ∈ windowIndices D, volume (window δ ij) :=
      (measure_mono (halfMax_subset hδ hδ' hD hD16)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ _ij ∈ windowIndices D, ENNReal.ofReal (10240000 * δ ^ 8) := by
      apply Finset.sum_congr rfl
      intro ij _
      unfold window
      split_ifs <;> apply measure_plate
    _ = ENNReal.ofReal (163840000 * δ ^ 5) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hc]
      push_cast
      congr 1
      have hE : (D : ℝ) ^ 3 * δ ^ 3 = 1 := by
        nlinarith only [congrArg (· ^ 3) hD]
      linear_combination (163840000 * δ ^ 5) * hE

private lemma scale_four_mul (m : ℕ) :
    scale (4 * m) = (1 / ((2 : ℝ) ^ m)) ^ 2 := by
  unfold scale
  rw [show 4 * m = (m * 2) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity),
    pow_mul, one_div_pow]

/-- At scales with j = 4k and δ = 2^(-k), the claimed lower bound has
order δ⁴, while the covering bound has order δ⁵. -/
lemma volume_claim_false : ¬ (type_of% @OMA.S_mo_508711.main) := by
  rintro ⟨C, hC, hvol⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 16 (163840000 / C))
  let D := (2 : ℕ) ^ m
  let δ := 1 / (D : ℝ)
  have hmD : m < D := Nat.lt_two_pow_self
  have hmD' : (m : ℝ) < D := by exact_mod_cast hmD
  have hD16 : 16 ≤ D := by
    have h : (16 : ℝ) < D := (lt_of_le_of_lt (le_max_left _ _) hm).trans hmD'
    exact_mod_cast h.le
  have hDp : 0 < (D : ℝ) := by positivity
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 16 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD16)
  have hD : (D : ℝ) * δ = 1 := by
    dsimp [δ]
    field_simp
  have hsmall : 163840000 * δ < C := by
    have hh : 163840000 / C < (D : ℝ) :=
      (lt_of_le_of_lt (le_max_right _ _) hm).trans hmD'
    have hmC := (div_lt_iff₀ hC).mp hh
    dsimp [δ]
    rw [mul_one_div, div_lt_iff₀ hDp]
    simpa only [mul_comm] using hmC
  have hs : scale (4 * m) = δ ^ 2 := by
    rw [scale_four_mul]
    simp [δ, D]
  have hzero : ((0 : ℕ) : ℝ) ≤ 1 / scale (4 * m) := by
    rw [hs, Nat.cast_zero]
    positivity
  have hl := hvol (4 * m) m 0 0 hzero hzero
  rw [hs] at hl
  have hu := halfMax_upper hδ hδ' hD hD16
  have hmEq : (2 : ℝ) ^ m = D := by simp [D]
  rw [hmEq] at hl
  have hl' := hl.trans hu
  have hopped : C * (D : ℝ) ^ 2 * (δ ^ 2) ^ 3 = C * δ ^ 4 := by
    have hsq : (D : ℝ) ^ 2 * δ ^ 2 = 1 := by nlinarith only [congrArg (· ^ 2) hD]
    linear_combination (C * δ ^ 4) * hsq
  rw [hopped] at hl'
  have hout := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 163840000 * δ ^ 5)).mp hl'
  have hlt : 163840000 * δ ^ 5 < C * δ ^ 4 := by
    calc
      _ = (163840000 * δ) * δ ^ 4 := by ring
      _ < _ := mul_lt_mul_of_pos_right hsmall (show 0 < δ ^ 4 by positivity)
  exact (not_lt.mpr hout) hlt

end OMA.P_mo_508711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508711.main) :=
  OMA.P_mo_508711.volume_claim_false
