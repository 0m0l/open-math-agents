import OMAStatements.S_mo_97853

open OMA.S_mo_97853

namespace OMA.P_mo_97853

open Set Metric MeasureTheory Complex Function
open scoped ENNReal NNReal Real

def omegaSet : Set ℂ := closedBall (-1 : ℂ) 1 ∪ closedBall (1 : ℂ) 1

noncomputable def normalVec (z : ℂ) : ℂ := if z.re < 0 then z + 1 else z - 1

lemma re_le_zero_of_mem_closedBall_neg_one {z : ℂ} (hz : z ∈ closedBall (-1 : ℂ) 1) :
    z.re ≤ 0 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖z - (-1 : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (z - (-1 : ℂ))]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  simp only [sub_neg_eq_add, add_re, one_re, add_im, one_im, add_zero] at h1
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma eq_zero_of_mem_closedBall_neg_one_of_re_eq_zero {z : ℂ}
    (hz : z ∈ closedBall (-1 : ℂ) 1) (hre : z.re = 0) : z = 0 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖z - (-1 : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (z - (-1 : ℂ))]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  simp only [sub_neg_eq_add, add_re, one_re, add_im, one_im, add_zero, hre] at h1
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hre him

lemma zero_le_re_of_mem_closedBall_one {z : ℂ} (hz : z ∈ closedBall (1 : ℂ) 1) :
    0 ≤ z.re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖z - (1 : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (z - (1 : ℂ))]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma eq_zero_of_mem_closedBall_one_of_re_eq_zero {z : ℂ}
    (hz : z ∈ closedBall (1 : ℂ) 1) (hre : z.re = 0) : z = 0 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖z - (1 : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (z - (1 : ℂ))]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, hre] at h1
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hre him

lemma re_lt_zero_of_mem_sphere_neg_one_ne_zero {z : ℂ}
    (hz : z ∈ sphere (-1 : ℂ) 1) (hne : z ≠ 0) : z.re < 0 := by
  have hle := re_le_zero_of_mem_closedBall_neg_one (sphere_subset_closedBall hz)
  exact lt_of_le_of_ne hle fun h => hne (eq_zero_of_mem_closedBall_neg_one_of_re_eq_zero
    (sphere_subset_closedBall hz) h)

lemma zero_lt_re_of_mem_sphere_one_ne_zero {z : ℂ}
    (hz : z ∈ sphere (1 : ℂ) 1) (hne : z ≠ 0) : 0 < z.re := by
  have hle := zero_le_re_of_mem_closedBall_one (sphere_subset_closedBall hz)
  exact lt_of_le_of_ne hle fun h => hne (eq_zero_of_mem_closedBall_one_of_re_eq_zero
    (sphere_subset_closedBall hz) h.symm)

lemma sphere_inter_sphere_eq_singleton :
    sphere (-1 : ℂ) 1 ∩ sphere (1 : ℂ) 1 = {0} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hre1 := re_le_zero_of_mem_closedBall_neg_one (sphere_subset_closedBall h1)
    have hre2 := zero_le_re_of_mem_closedBall_one (sphere_subset_closedBall h2)
    exact eq_zero_of_mem_closedBall_one_of_re_eq_zero (sphere_subset_closedBall h2)
      (le_antisymm hre1 hre2)
  · rintro rfl
    simp [mem_sphere, dist_eq_norm]

lemma frontier_omegaSet :
    frontier omegaSet = sphere (-1 : ℂ) 1 ∪ sphere (1 : ℂ) 1 := by
  have hclosed : IsClosed omegaSet := isClosed_closedBall.union isClosed_closedBall
  rw [hclosed.frontier_eq]
  ext z
  simp only [mem_diff, mem_union]
  constructor
  · rintro ⟨hz | hz, hnotint⟩
    · left
      rw [mem_sphere]
      rw [mem_closedBall] at hz
      refine le_antisymm hz ?_
      by_contra hlt
      push_neg at hlt
      have hsub : ball (-1 : ℂ) 1 ⊆ omegaSet :=
        ball_subset_closedBall.trans subset_union_left
      exact hnotint (mem_interior.mpr ⟨ball (-1 : ℂ) 1, hsub, isOpen_ball, hlt⟩)
    · right
      rw [mem_sphere]
      rw [mem_closedBall] at hz
      refine le_antisymm hz ?_
      by_contra hlt
      push_neg at hlt
      have hsub : ball (1 : ℂ) 1 ⊆ omegaSet :=
        ball_subset_closedBall.trans subset_union_right
      exact hnotint (mem_interior.mpr ⟨ball (1 : ℂ) 1, hsub, isOpen_ball, hlt⟩)
  · intro hz
    refine ⟨?_, ?_⟩
    · rcases hz with h | h
      · exact Or.inl (sphere_subset_closedBall h)
      · exact Or.inr (sphere_subset_closedBall h)
    · intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      rcases hint with ⟨ε, hε, hball⟩
      by_cases hz0 : z = 0
      · subst hz0
        set w : ℂ := ((ε / 2 : ℝ) : ℂ) * Complex.I
        have hwball : w ∈ ball (0 : ℂ) ε := by
          rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (by linarith)]
          linarith
        have hwre : w.re = 0 := by simp [w]
        have hwne : w ≠ 0 := by
          intro h
          have him := congr_arg Complex.im h
          simp [w] at him
          linarith
        rcases hball hwball with h1 | h2
        · exact hwne (eq_zero_of_mem_closedBall_neg_one_of_re_eq_zero h1 hwre)
        · exact hwne (eq_zero_of_mem_closedBall_one_of_re_eq_zero h2 hwre)
      · rcases hz with h1 | h2
        · have hre : z.re < 0 := re_lt_zero_of_mem_sphere_neg_one_ne_zero h1 hz0
          have hnorm : ‖z + 1‖ = 1 := by
            simpa [mem_sphere, dist_eq_norm, sub_neg_eq_add] using h1
          set δ : ℝ := min (ε / 2) (-z.re / 2)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          set w : ℂ := z + (δ : ℂ) * (z + 1)
          have hwball : w ∈ ball z ε := by
            rw [mem_ball, dist_eq_norm]
            have : w - z = (δ : ℂ) * (z + 1) := by ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, hnorm, mul_one]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hw1 : w ∉ closedBall (-1 : ℂ) 1 := by
            rw [mem_closedBall, dist_eq_norm, not_le]
            have : w - (-1 : ℂ) = ((1 + δ : ℝ) : ℂ) * (z + 1) := by
              simp only [w, ofReal_add, ofReal_one]; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hnorm, mul_one]
            linarith
          have hw2 : w ∉ closedBall (1 : ℂ) 1 := by
            intro hmem
            have hwre := zero_le_re_of_mem_closedBall_one hmem
            have hcalc : w.re = z.re + δ * (z.re + 1) := by
              simp [w, mul_re, add_re]
            have hδ_le : δ ≤ -z.re / 2 := min_le_right _ _
            have hz1 : z.re + 1 ≤ 1 := by linarith
            nlinarith
          rcases hball hwball with hm | hm
          · exact hw1 hm
          · exact hw2 hm
        · have hre : 0 < z.re := zero_lt_re_of_mem_sphere_one_ne_zero h2 hz0
          have hnorm : ‖z - 1‖ = 1 := by
            simpa [mem_sphere, dist_eq_norm] using h2
          set δ : ℝ := min (ε / 2) (z.re / 2)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          set w : ℂ := z + (δ : ℂ) * (z - 1)
          have hwball : w ∈ ball z ε := by
            rw [mem_ball, dist_eq_norm]
            have : w - z = (δ : ℂ) * (z - 1) := by ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, hnorm, mul_one]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hw2 : w ∉ closedBall (1 : ℂ) 1 := by
            rw [mem_closedBall, dist_eq_norm, not_le]
            have : w - (1 : ℂ) = ((1 + δ : ℝ) : ℂ) * (z - 1) := by
              simp only [w, ofReal_add, ofReal_one]; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hnorm, mul_one]
            linarith
          have hw1 : w ∉ closedBall (-1 : ℂ) 1 := by
            intro hmem
            have hwre := re_le_zero_of_mem_closedBall_neg_one hmem
            have hcalc : w.re = z.re + δ * (z.re - 1) := by
              simp [w, mul_re, sub_re]
            have hδ_le : δ ≤ z.re / 2 := min_le_right _ _
            have hz1 : -1 ≤ z.re - 1 := by linarith
            nlinarith
          rcases hball hwball with hm | hm
          · exact hw1 hm
          · exact hw2 hm

lemma unitDiskChartAt_of_mem_frontier_ne_zero {z : ℂ}
    (hz : z ∈ frontier omegaSet) (hne : z ≠ 0) :
    UnitDiskChartAt omegaSet (normalVec z) z := by
  rw [frontier_omegaSet] at hz
  rcases hz with h1 | h2
  · have hre : z.re < 0 := re_lt_zero_of_mem_sphere_neg_one_ne_zero h1 hne
    have hmem : z ∈ range (circleMap (-1 : ℂ) 1) := by
      rw [range_circleMap, abs_one]; exact h1
    rcases hmem with ⟨t, ht⟩
    refine ⟨-1, t, {w : ℂ | w.re < 0}, isOpen_lt Complex.continuous_re continuous_const, hre,
      ?_, ?_, ht, ?_, ?_⟩
    · ext w
      simp only [mem_inter_iff, mem_setOf_eq, omegaSet, mem_union]
      constructor
      · rintro ⟨hw, h | h⟩
        · exact ⟨hw, h⟩
        · linarith [zero_le_re_of_mem_closedBall_one h]
      · rintro ⟨hw, h⟩
        exact ⟨hw, Or.inl h⟩
    · ext w
      simp only [mem_inter_iff, mem_setOf_eq, frontier_omegaSet, mem_union]
      constructor
      · rintro ⟨hw, h | h⟩
        · exact ⟨hw, h⟩
        · linarith [zero_le_re_of_mem_closedBall_one (sphere_subset_closedBall h)]
      · rintro ⟨hw, h⟩
        exact ⟨hw, Or.inl h⟩
    · simp [normalVec, hre, sub_neg_eq_add]
    · have hderiv := hasDerivAt_circleMap (-1 : ℂ) 1 t
      have hEq : circleMap 0 1 t = normalVec z := by
        have : circleMap (-1 : ℂ) 1 t = -1 + circleMap 0 1 t := by simp [circleMap]
        rw [ht] at this
        simp only [normalVec, hre, ite_true]
        linear_combination -this
      rwa [hEq] at hderiv
  · have hre : 0 < z.re := zero_lt_re_of_mem_sphere_one_ne_zero h2 hne
    have hnotlt : ¬ z.re < 0 := not_lt.mpr hre.le
    have hmem : z ∈ range (circleMap (1 : ℂ) 1) := by
      rw [range_circleMap, abs_one]; exact h2
    rcases hmem with ⟨t, ht⟩
    refine ⟨1, t, {w : ℂ | 0 < w.re}, isOpen_lt continuous_const Complex.continuous_re, hre,
      ?_, ?_, ht, ?_, ?_⟩
    · ext w
      simp only [mem_inter_iff, mem_setOf_eq, omegaSet, mem_union]
      constructor
      · rintro ⟨hw, h | h⟩
        · linarith [re_le_zero_of_mem_closedBall_neg_one h]
        · exact ⟨hw, h⟩
      · rintro ⟨hw, h⟩
        exact ⟨hw, Or.inr h⟩
    · ext w
      simp only [mem_inter_iff, mem_setOf_eq, frontier_omegaSet, mem_union]
      constructor
      · rintro ⟨hw, h | h⟩
        · linarith [re_le_zero_of_mem_closedBall_neg_one (sphere_subset_closedBall h)]
        · exact ⟨hw, h⟩
      · rintro ⟨hw, h⟩
        exact ⟨hw, Or.inr h⟩
    · simp [normalVec, hnotlt]
    · have hderiv := hasDerivAt_circleMap (1 : ℂ) 1 t
      have hEq : circleMap 0 1 t = normalVec z := by
        have : circleMap (1 : ℂ) 1 t = 1 + circleMap 0 1 t := by simp [circleMap]
        rw [ht] at this
        simp only [normalVec, hnotlt, ite_false]
        linear_combination -this
      rwa [hEq] at hderiv

lemma injOn_circleMap_of_sub_lt (c : ℂ) {s : Set ℝ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, |x - y| < 2 * Real.pi) :
    InjOn (circleMap c 1) s := by
  intro x hx y hy hxy
  have hexp : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
    simpa [circleMap] using hxy
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨n, hn⟩
  have hreal : x = y + n * (2 * Real.pi) := by
    have him := congr_arg Complex.im hn
    simp [mul_im, add_im] at him
    linarith
  have hlt := hs x hx y hy
  rw [hreal, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have hnabs : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have hn0 : n = 0 := by
    have : (|n| : ℝ) < 1 := by exact_mod_cast hnabs
    have : |n| < 1 := by exact_mod_cast this
    rcases abs_lt.mp this with ⟨h1, h2⟩
    omega
  simp [hreal, hn0]

lemma injOn_circleMap_Ioc (c : ℂ) : InjOn (circleMap c 1) (Ioc 0 (2 * Real.pi)) := by
  apply injOn_circleMap_of_sub_lt
  intro x hx y hy
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma dist_circleMap_eq (c : ℂ) (x y : ℝ) :
    dist (circleMap c 1 x) (circleMap c 1 y) = 2 * |Real.sin ((x - y) / 2)| := by
  rw [dist_eq_norm]
  have h1 : circleMap c 1 x - circleMap c 1 y =
      Complex.exp (((x + y) / 2 : ℝ) * Complex.I) *
        (Complex.exp (((x - y) / 2 : ℝ) * Complex.I) -
          Complex.exp (-(((x - y) / 2 : ℝ) * Complex.I))) := by
    simp only [circleMap, ofReal_one, one_mul, add_sub_add_left_eq_sub, mul_sub, ← Complex.exp_add]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have h2 : Complex.exp (((x - y) / 2 : ℝ) * Complex.I) -
      Complex.exp (-(((x - y) / 2 : ℝ) * Complex.I)) =
      2 * Complex.I * Complex.sin ((x - y) / 2 : ℝ) := by
    rw [Complex.sin]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hne]
    simp only [Complex.I_sq]
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, h2, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]

lemma cos_mul_le_sin {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    Real.cos y * x ≤ Real.sin x := by
  set f : ℝ → ℝ := fun t => Real.sin t - Real.cos y * t
  have hmono : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn
    · exact ((Real.differentiable_sin.sub (differentiable_const _ |>.mul differentiable_id))).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt f (Real.cos t - Real.cos y) t := by
        have h1 : HasDerivAt (fun s => Real.sin s - Real.cos y * s)
            (Real.cos t - Real.cos y * 1) t :=
          (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).const_mul (Real.cos y))
        simpa only [f, mul_one] using h1
      rw [hd.deriv, sub_nonneg]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨ht.1.le, by linarith [ht.2, hxy, hy]⟩
        ⟨by linarith [hx0, hxy], by linarith [hy]⟩
        (by linarith [ht.2, hxy])
  have h0x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, Real.sin_zero, mul_zero, sub_zero, sub_nonneg] at h0x
  exact h0x

lemma antilipschitz_circleMap_on_interval (c : ℂ) {a b : ℝ}
    (hab : 0 ≤ b - a) (hlt : b - a < Real.pi) :
    AntilipschitzWith (Real.toNNReal ((Real.cos ((b - a) / 2))⁻¹))
      ((Ioc a b).restrict (circleMap c 1)) := by
  have hcos_pos : 0 < Real.cos ((b - a) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  change dist (x : ℝ) (y : ℝ) ≤
    ((Real.toNNReal ((Real.cos ((b - a) / 2))⁻¹) : ℝ≥0) : ℝ) *
      dist (circleMap c 1 x) (circleMap c 1 y)
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hcos_pos.le)]
  rw [dist_circleMap_eq, Real.dist_eq]
  have hdiff : |(x : ℝ) - (y : ℝ)| ≤ b - a := by
    rw [abs_le]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have hhalf_nonneg : 0 ≤ |(x : ℝ) - (y : ℝ)| / 2 := by positivity
  have hhalf_le : |(x : ℝ) - (y : ℝ)| / 2 ≤ (b - a) / 2 := by linarith
  have hle_pi2 : (b - a) / 2 ≤ Real.pi / 2 := by linarith
  have hsin_eq : |Real.sin (((x : ℝ) - (y : ℝ)) / 2)| = Real.sin (|(x : ℝ) - (y : ℝ)| / 2) := by
    have h1 : |((x : ℝ) - (y : ℝ)) / 2| = |(x : ℝ) - (y : ℝ)| / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have hpi : |((x : ℝ) - (y : ℝ)) / 2| ≤ Real.pi := by
      linarith [h1, hhalf_le, hle_pi2, Real.pi_pos]
    rcases le_or_gt 0 (((x : ℝ) - (y : ℝ)) / 2) with h | h
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (le_trans (le_abs_self _) hpi)), ← h1, abs_of_nonneg h]
    · have hneg : 0 ≤ -(((x : ℝ) - (y : ℝ)) / 2) := by linarith
      rw [← abs_neg, ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg
          (le_trans (neg_le_abs _) hpi)), ← h1, abs_of_neg h]
  rw [hsin_eq]
  have hbound := cos_mul_le_sin hhalf_nonneg hhalf_le hle_pi2
  rw [inv_mul_eq_div, le_div_iff₀ hcos_pos]
  linarith

lemma hausdorffMeasure_restrict_sphere (c : ℂ) :
    (Measure.hausdorffMeasure 1).restrict (sphere c 1) =
      Measure.map (circleMap c 1) (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  ext t ht
  rw [Measure.restrict_apply ht,
    Measure.map_apply (measurable_circleMap c 1) ht,
    Measure.restrict_apply (measurable_circleMap c 1 ht)]
  have hImg : t ∩ sphere c 1 = circleMap c 1 '' (circleMap c 1 ⁻¹' t ∩ Ioc 0 (2 * Real.pi)) := by
    rw [image_preimage_inter, image_circleMap_Ioc, abs_one]
  apply le_antisymm
  · rw [hImg]
    have hlip : LipschitzWith 1 (circleMap c 1) := by
      simpa using lipschitzWith_circleMap c 1
    calc
      Measure.hausdorffMeasure 1 (circleMap c 1 '' (circleMap c 1 ⁻¹' t ∩ Ioc 0 (2 * Real.pi)))
          ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) *
              Measure.hausdorffMeasure 1 (circleMap c 1 ⁻¹' t ∩ Ioc 0 (2 * Real.pi)) :=
            hlip.hausdorffMeasure_image_le zero_le_one _
      _ = volume (circleMap c 1 ⁻¹' t ∩ Ioc 0 (2 * Real.pi)) := by
            simp [MeasureTheory.hausdorffMeasure_real]
  · have hbound : ∀ n : ℕ, 3 ≤ n →
        volume (circleMap c 1 ⁻¹' t ∩ Ioc 0 (2 * Real.pi)) ≤
          ENNReal.ofReal ((Real.cos (Real.pi / n))⁻¹) *
            Measure.hausdorffMeasure 1 (t ∩ sphere c 1) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      set δ : ℝ := 2 * Real.pi / n
      have hδ_pos : 0 < δ := div_pos Real.two_pi_pos hn_pos
      have hδ_lt_pi : δ < Real.pi := by
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_lt_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
      have hhalf : δ / 2 = Real.pi / n := by simp [δ]; ring
      let I : Fin n → Set ℝ := fun k => Ioc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
      have hI_union : ⋃ k : Fin n, I k = Ioc 0 (2 * Real.pi) := by
        ext x
        simp only [mem_iUnion, I, mem_Ioc]
        constructor
        · rintro ⟨k, hk1, hk2⟩
          refine ⟨lt_of_le_of_lt (by positivity) hk1, ?_⟩
          have hk_le : ((k : ℝ) + 1) ≤ n := by exact_mod_cast k.isLt
          have : ((k : ℝ) + 1) * δ ≤ (n : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hk_le hδ_pos.le
          have hnδ : (n : ℝ) * δ = 2 * Real.pi := mul_div_cancel₀ _ hn_pos.ne'
          linarith
        · rintro ⟨hx0, hx2pi⟩
          set m : ℕ := Nat.ceil (x / δ) - 1
          have hxd_pos : 0 < x / δ := div_pos hx0 hδ_pos
          have hxd_le : x / δ ≤ n := by
            rw [div_le_iff₀ hδ_pos]
            have : (n : ℝ) * δ = 2 * Real.pi := mul_div_cancel₀ _ hn_pos.ne'
            linarith
          have hceil_pos : 1 ≤ Nat.ceil (x / δ) := Nat.one_le_iff_ne_zero.mpr <|
            (Nat.ceil_pos.mpr hxd_pos).ne'
          have hceil_le : Nat.ceil (x / δ) ≤ n := Nat.ceil_le.mpr hxd_le
          have hm_lt : m < n := by omega
          refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
          · have hm_lt_xd : (m : ℝ) < x / δ := by
              by_contra h
              push_neg at h
              have : Nat.ceil (x / δ) ≤ m := Nat.ceil_le.mpr h
              omega
            exact (lt_div_iff₀ hδ_pos).mp hm_lt_xd
          · have hm1 : ((m : ℝ) + 1) = (Nat.ceil (x / δ) : ℝ) := by
              have : m + 1 = Nat.ceil (x / δ) := by omega
              exact_mod_cast this
            rw [hm1]
            exact (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (x / δ))
      have hI_disj : Pairwise (Disjoint on I) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
          have : ((i : ℝ) + 1) * δ ≤ (j : ℝ) * δ :=
            mul_le_mul_of_nonneg_right this hδ_pos.le
          linarith [hxi.2, hxj.1]
        · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
          have : ((j : ℝ) + 1) * δ ≤ (i : ℝ) * δ :=
            mul_le_mul_of_nonneg_right this hδ_pos.le
          linarith [hxj.2, hxi.1]
      have hvol_sum :
          volume (circleMap c 1 ⁻¹' t ∩ Ioc 0 (2 * Real.pi)) =
            ∑ k : Fin n, volume (circleMap c 1 ⁻¹' t ∩ I k) := by
        rw [← hI_union, inter_iUnion, measure_iUnion, tsum_fintype]
        · exact fun i j hij => (hI_disj hij).mono inter_subset_right inter_subset_right
        · exact fun k => (measurable_circleMap c 1 ht).inter measurableSet_Ioc
      let A : Fin n → Set ℂ := fun k => circleMap c 1 '' I k
      have hA_meas : ∀ k : Fin n, MeasurableSet (A k) := by
        intro k
        have hsub : I k = Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ) \ {(k : ℝ) * δ} := by
          ext x
          simp only [I, mem_Ioc, mem_diff, mem_Icc, mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1.ne'⟩
          · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
        have hinj_cc : InjOn (circleMap c 1) (Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)) := by
          apply injOn_circleMap_of_sub_lt
          intro x hx y hy
          rw [abs_lt]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hδ_lt_pi, Real.pi_pos]
        have hAeq : A k =
            (circleMap c 1 '' Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)) \
              {circleMap c 1 ((k : ℝ) * δ)} := by
          simp only [A, hsub]
          have hmem_k : (k : ℝ) * δ ∈ Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ) :=
            ⟨le_rfl, by linarith⟩
          rw [hinj_cc.image_diff, inter_eq_right.mpr (singleton_subset_iff.mpr hmem_k),
            image_singleton]
        rw [hAeq]
        exact (isCompact_Icc.image (continuous_circleMap c 1)).isClosed.measurableSet.diff
          isClosed_singleton.measurableSet
      have hA_disj : Pairwise (Disjoint on A) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        have hx0 : x ∈ Ioc 0 (2 * Real.pi) := hI_union ▸ mem_iUnion.mpr ⟨i, hx⟩
        have hy0 : y ∈ Ioc 0 (2 * Real.pi) := hI_union ▸ mem_iUnion.mpr ⟨j, hy⟩
        have hxy : y = x := injOn_circleMap_Ioc c hy0 hx0 heq
        subst hxy
        exact Set.disjoint_left.mp (hI_disj hij) hx hy
      have hA_union : ⋃ k : Fin n, A k = sphere c 1 := by
        rw [← image_iUnion, hI_union, image_circleMap_Ioc, abs_one]
      have hH_sum :
          Measure.hausdorffMeasure 1 (t ∩ sphere c 1) =
            ∑ k : Fin n, Measure.hausdorffMeasure 1 (t ∩ A k) := by
        rw [← hA_union, inter_iUnion, measure_iUnion, tsum_fintype]
        · exact fun i j hij => (hA_disj hij).mono inter_subset_right inter_subset_right
        · exact fun k => ht.inter (hA_meas k)
      rw [hvol_sum, hH_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hlen : (((k : ℝ) + 1) * δ) - ((k : ℝ) * δ) = δ := by ring
      have hanti := antilipschitz_circleMap_on_interval c (a := (k : ℝ) * δ)
        (b := ((k : ℝ) + 1) * δ) (by linarith) (by linarith)
      set u : Set (I k) := Subtype.val ⁻¹' (circleMap c 1 ⁻¹' t ∩ I k)
      have hval_img : (Subtype.val : I k → ℝ) '' u = circleMap c 1 ⁻¹' t ∩ I k := by
        rw [Subtype.image_preimage_coe]
        exact inter_eq_self_of_subset_right inter_subset_right
      have hrest_img : ((I k).restrict (circleMap c 1)) '' u = t ∩ A k := by
        have : ((I k).restrict (circleMap c 1)) '' u =
            circleMap c 1 '' ((Subtype.val : I k → ℝ) '' u) := by
          rw [image_image]; rfl
        rw [this, hval_img, image_preimage_inter]
      have hle := hanti.le_hausdorffMeasure_image zero_le_one u
      have hiso : Measure.hausdorffMeasure 1 ((Subtype.val : I k → ℝ) '' u) =
          Measure.hausdorffMeasure 1 u :=
        Isometry.hausdorffMeasure_image (f := (Subtype.val : I k → ℝ)) (fun _ _ => rfl)
          (Or.inl zero_le_one) u
      rw [← hiso, hval_img, MeasureTheory.hausdorffMeasure_real, hrest_img, ENNReal.rpow_one] at hle
      change volume (circleMap c 1 ⁻¹' t ∩ I k) ≤
        ENNReal.ofReal ((Real.cos (((((k : ℝ) + 1) * δ) - ((k : ℝ) * δ)) / 2))⁻¹) *
          Measure.hausdorffMeasure 1 (t ∩ A k) at hle
      rw [hlen, hhalf] at hle
      exact hle
    have htend : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal ((Real.cos (Real.pi / n))⁻¹) *
          Measure.hausdorffMeasure 1 (t ∩ sphere c 1))
        Filter.atTop (nhds (1 * Measure.hausdorffMeasure 1 (t ∩ sphere c 1))) := by
      have hcos : Filter.Tendsto (fun n : ℕ => (Real.cos (Real.pi / n))⁻¹) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi / (n : ℝ))) Filter.atTop (nhds 1) := by
          simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp h0
        simpa using h1.inv₀ one_ne_zero
      have hofReal : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((Real.cos (Real.pi / n))⁻¹))
          Filter.atTop (nhds 1) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hcos
      by_cases htop : Measure.hausdorffMeasure 1 (t ∩ sphere c 1) = ⊤
      · rw [htop, ENNReal.mul_top one_ne_zero]
        refine tendsto_atTop_of_eventually_const (i₀ := 3) fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by positivity
        have hpi_n : Real.pi / n < Real.pi / 2 := by
          have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
          rw [div_lt_div_iff₀ hn_pos two_pos]
          nlinarith [Real.pi_pos]
        have hpos : 0 < (Real.cos (Real.pi / n))⁻¹ :=
          inv_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos], hpi_n⟩)
        exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'
      · exact ENNReal.Tendsto.mul_const hofReal (Or.inr htop)
    rw [one_mul] at htend
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨3, hbound⟩)

lemma boundaryLength_omegaSet_eq :
    boundaryLength omegaSet =
      Measure.map (circleMap (-1 : ℂ) 1) (volume.restrict (Ioc 0 (2 * Real.pi))) +
      Measure.map (circleMap (1 : ℂ) 1) (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  unfold boundaryLength hausdorffLength
  rw [frontier_omegaSet]
  have haedisj : AEDisjoint (Measure.hausdorffMeasure 1) (sphere (-1 : ℂ) 1) (sphere (1 : ℂ) 1) := by
    rw [AEDisjoint, sphere_inter_sphere_eq_singleton]
    exact (Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton 0
  rw [Measure.restrict_union₀ haedisj isClosed_sphere.measurableSet.nullMeasurableSet,
    hausdorffMeasure_restrict_sphere (-1), hausdorffMeasure_restrict_sphere 1]

lemma circle_first_variation (c : ℂ) {X : ℂ → ℂ} (hX : ContDiff ℝ 1 X) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      planeDot (fderiv ℝ X (circleMap c 1 t) (circleMap 0 1 t * Complex.I))
        (circleMap 0 1 t * Complex.I)) =
    ∫ t in (0 : ℝ)..2 * Real.pi,
      planeDot (X (circleMap c 1 t)) (circleMap 0 1 t) := by
  let φ : ℝ → ℝ := fun t => planeDot (X (circleMap c 1 t)) (circleMap 0 1 t * Complex.I)
  let g1 : ℝ → ℝ := fun t =>
    planeDot (fderiv ℝ X (circleMap c 1 t) (circleMap 0 1 t * Complex.I))
      (circleMap 0 1 t * Complex.I)
  let g2 : ℝ → ℝ := fun t => planeDot (X (circleMap c 1 t)) (circleMap 0 1 t)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt φ (g1 t - g2 t) t := by
    intro t _
    have hγ : HasDerivAt (circleMap c 1) (circleMap 0 1 t * Complex.I) t :=
      hasDerivAt_circleMap c 1 t
    have hXγ : HasDerivAt (fun s => X (circleMap c 1 s))
        (fderiv ℝ X (circleMap c 1 t) (circleMap 0 1 t * Complex.I)) t :=
      (hX.differentiable one_ne_zero (circleMap c 1 t)).hasFDerivAt.comp_hasDerivAt t hγ
    have hT : HasDerivAt (fun s => circleMap 0 1 s * Complex.I) (-(circleMap 0 1 t)) t := by
      have h0 := (hasDerivAt_circleMap 0 1 t).mul_const Complex.I
      have hsimp : circleMap 0 1 t * Complex.I * Complex.I = -(circleMap 0 1 t) := by
        rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
      rwa [hsimp] at h0
    have hre1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hXγ
    have hre2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hT
    have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hXγ
    have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hT
    have hsum := (hre1.mul hre2).add (him1.mul him2)
    have hEq :
        (fderiv ℝ X (circleMap c 1 t) (circleMap 0 1 t * Complex.I)).re *
          (circleMap 0 1 t * Complex.I).re +
          (X (circleMap c 1 t)).re * (-(circleMap 0 1 t)).re +
          ((fderiv ℝ X (circleMap c 1 t) (circleMap 0 1 t * Complex.I)).im *
            (circleMap 0 1 t * Complex.I).im +
            (X (circleMap c 1 t)).im * (-(circleMap 0 1 t)).im) =
        g1 t - g2 t := by
      simp only [g1, g2, planeDot, neg_re, neg_im]
      ring
    have hfun :
        (((⇑Complex.reCLM ∘ fun s => X (circleMap c 1 s)) *
            ⇑Complex.reCLM ∘ fun s => circleMap 0 1 s * Complex.I) +
          (⇑Complex.imCLM ∘ fun s => X (circleMap c 1 s)) *
            ⇑Complex.imCLM ∘ fun s => circleMap 0 1 s * Complex.I) = φ := by
      ext s
      rfl
    rw [hfun] at hsum
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, hEq] using hsum
  have hg1_cont : Continuous g1 := by
    have hfd : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
    have h1 : Continuous (fun t => fderiv ℝ X (circleMap c 1 t) (circleMap 0 1 t * Complex.I)) :=
      (hfd.comp (continuous_circleMap c 1)).clm_apply
        ((continuous_circleMap 0 1).mul continuous_const)
    have h2 : Continuous (fun t => circleMap 0 1 t * Complex.I) :=
      (continuous_circleMap 0 1).mul continuous_const
    exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
      ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))
  have hg2_cont : Continuous g2 := by
    have h1 : Continuous (fun t => X (circleMap c 1 t)) :=
      hX.continuous.comp (continuous_circleMap c 1)
    have h2 : Continuous (circleMap 0 1) := continuous_circleMap 0 1
    exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
      ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hg1_cont.sub hg2_cont).intervalIntegrable 0 (2 * Real.pi))
  have hper : φ (2 * Real.pi) = φ 0 := by
    simp [φ, circleMap]
  rw [hper, sub_self,
    intervalIntegral.integral_sub (hg1_cont.intervalIntegrable _ _) (hg2_cont.intervalIntegrable _ _),
    sub_eq_zero] at hftc
  exact hftc

lemma normalVec_circleMap_neg_one_ae :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      normalVec (circleMap (-1 : ℂ) 1 t) = circleMap 0 1 t := by
  have hnull : volume (circleMap (-1 : ℂ) 1 ⁻¹' {(0 : ℂ)} ∩ Ioc 0 (2 * Real.pi)) = 0 := by
    have hsub : (circleMap (-1 : ℂ) 1 ⁻¹' {(0 : ℂ)} ∩ Ioc 0 (2 * Real.pi)).Subsingleton := by
      intro x hx y hy
      exact injOn_circleMap_Ioc (-1) hx.2 hy.2 (hx.1.trans hy.1.symm)
    exact hsub.countable.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hae : ∀ᵐ t ∂volume, t ∉ circleMap (-1 : ℂ) 1 ⁻¹' {(0 : ℂ)} ∩ Ioc 0 (2 * Real.pi) := by
    rw [ae_iff]
    simp only [not_not]
    exact hnull
  filter_upwards [hae] with t ht htI
  have hne : circleMap (-1 : ℂ) 1 t ≠ 0 := by
    intro h0
    exact ht ⟨h0, htI⟩
  have hmem : circleMap (-1 : ℂ) 1 t ∈ sphere (-1 : ℂ) 1 := by
    have := (range_circleMap (-1 : ℂ) 1).subset (mem_range_self t)
    simpa using this
  have hre := re_lt_zero_of_mem_sphere_neg_one_ne_zero hmem hne
  simp only [normalVec, hre, ite_true]
  simp [circleMap]

lemma normalVec_circleMap_one_ae :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      normalVec (circleMap (1 : ℂ) 1 t) = circleMap 0 1 t := by
  have hnull : volume (circleMap (1 : ℂ) 1 ⁻¹' {(0 : ℂ)} ∩ Ioc 0 (2 * Real.pi)) = 0 := by
    have hsub : (circleMap (1 : ℂ) 1 ⁻¹' {(0 : ℂ)} ∩ Ioc 0 (2 * Real.pi)).Subsingleton := by
      intro x hx y hy
      exact injOn_circleMap_Ioc 1 hx.2 hy.2 (hx.1.trans hy.1.symm)
    exact hsub.countable.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hae : ∀ᵐ t ∂volume, t ∉ circleMap (1 : ℂ) 1 ⁻¹' {(0 : ℂ)} ∩ Ioc 0 (2 * Real.pi) := by
    rw [ae_iff]
    simp only [not_not]
    exact hnull
  filter_upwards [hae] with t ht htI
  have hne : circleMap (1 : ℂ) 1 t ≠ 0 := by
    intro h0
    exact ht ⟨h0, htI⟩
  have hmem : circleMap (1 : ℂ) 1 t ∈ sphere (1 : ℂ) 1 := by
    have := (range_circleMap (1 : ℂ) 1).subset (mem_range_self t)
    simpa using this
  have hre := zero_lt_re_of_mem_sphere_one_ne_zero hmem hne
  have hnotlt : ¬ (circleMap (1 : ℂ) 1 t).re < 0 := not_lt.mpr hre.le
  simp only [normalVec, hnotlt, ite_false]
  simp [circleMap]

lemma measurable_normalVec : Measurable normalVec := by
  unfold normalVec
  exact Measurable.ite
    (measurableSet_lt Complex.continuous_re.measurable measurable_const)
    (measurable_id.add measurable_const)
    (measurable_id.sub measurable_const)

end OMA.P_mo_97853

open OMA.P_mo_97853 Set Metric MeasureTheory Complex
open scoped ENNReal Real

theorem OMA.solution : type_of% @OMA.S_mo_97853.main := by
  refine ⟨omegaSet, normalVec, fun _ => (1 : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  · have hstar1 : StarConvex ℝ (0 : ℂ) (closedBall (-1 : ℂ) 1) :=
      (convex_closedBall (-1 : ℂ) 1).starConvex (by simp [mem_closedBall])
    have hstar2 : StarConvex ℝ (0 : ℂ) (closedBall (1 : ℂ) 1) :=
      (convex_closedBall (1 : ℂ) 1).starConvex (by simp [mem_closedBall])
    have hstar : StarConvex ℝ (0 : ℂ) omegaSet := hstar1.union hstar2
    have : ContractibleSpace omegaSet := hstar.contractibleSpace ⟨0, Or.inl (by simp)⟩
    exact SimplyConnectedSpace.ofContractible omegaSet
  · refine ⟨-1, mem_interior.mpr ⟨ball (-1 : ℂ) 1,
      ball_subset_closedBall.trans subset_union_left, isOpen_ball, mem_ball_self zero_lt_one⟩⟩
  · refine ⟨circleMap (-1 : ℂ) 1, circleMap (1 : ℂ) 1,
      by simpa using lipschitzWith_circleMap (-1 : ℂ) 1,
      by simpa using lipschitzWith_circleMap (1 : ℂ) 1, ?_⟩
    rw [frontier_omegaSet, range_circleMap, range_circleMap, abs_one]
  · rw [boundaryLength_omegaSet_eq]
    simp only [Measure.coe_add, Pi.add_apply, Measure.map_apply (measurable_circleMap _ _) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  · exact measurable_normalVec
  · have hnull : boundaryLength omegaSet {(0 : ℂ)} = 0 := by
      unfold boundaryLength hausdorffLength
      rw [Measure.restrict_apply isClosed_singleton.measurableSet]
      exact measure_mono_null inter_subset_left
        ((Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton 0)
    have hmem : ∀ᵐ z ∂boundaryLength omegaSet, z ∈ frontier omegaSet :=
      ae_restrict_mem (isClosed_frontier.measurableSet)
    have hne : ∀ᵐ z ∂boundaryLength omegaSet, z ≠ 0 := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hmem, hne] with z hz hzne
    exact unitDiskChartAt_of_mem_frontier_ne_zero hz hzne
  · exact memLp_top_const (1 : ℝ)
  · intro X hX
    set F : ℂ → ℝ := fun z =>
      planeDot (fderiv ℝ X z (normalVec z * Complex.I)) (normalVec z * Complex.I)
    set G : ℂ → ℝ := fun z => 1 * planeDot (X z) (normalVec z)
    have hF_meas : AEStronglyMeasurable F (boundaryLength omegaSet) := by
      have hfd : Measurable (fderiv ℝ X) := (hX.continuous_fderiv one_ne_zero).measurable
      have h1 : Measurable (fun z => fderiv ℝ X z (normalVec z * Complex.I)) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous.measurable.comp
          (hfd.prodMk (measurable_normalVec.mul measurable_const))
      have h2 : Measurable (fun z => normalVec z * Complex.I) :=
        measurable_normalVec.mul measurable_const
      exact (((Complex.continuous_re.measurable.comp h1).mul
        (Complex.continuous_re.measurable.comp h2)).add
        ((Complex.continuous_im.measurable.comp h1).mul
        (Complex.continuous_im.measurable.comp h2))).aestronglyMeasurable
    have hG_meas : AEStronglyMeasurable G (boundaryLength omegaSet) := by
      have h1 : Measurable X := hX.continuous.measurable
      exact (measurable_const.mul
        (((Complex.continuous_re.measurable.comp h1).mul
          (Complex.continuous_re.measurable.comp measurable_normalVec)).add
        ((Complex.continuous_im.measurable.comp h1).mul
          (Complex.continuous_im.measurable.comp measurable_normalVec)))).aestronglyMeasurable
    set μ1 : Measure ℂ := Measure.map (circleMap (-1 : ℂ) 1) (volume.restrict (Ioc 0 (2 * Real.pi)))
    set μ2 : Measure ℂ := Measure.map (circleMap (1 : ℂ) 1) (volume.restrict (Ioc 0 (2 * Real.pi)))
    have hF_meas1 : AEStronglyMeasurable F μ1 :=
      hF_meas.mono_measure (by rw [boundaryLength_omegaSet_eq]; exact Measure.le_add_right le_rfl)
    have hF_meas2 : AEStronglyMeasurable F μ2 :=
      hF_meas.mono_measure (by rw [boundaryLength_omegaSet_eq]; exact Measure.le_add_left le_rfl)
    have hG_meas1 : AEStronglyMeasurable G μ1 :=
      hG_meas.mono_measure (by rw [boundaryLength_omegaSet_eq]; exact Measure.le_add_right le_rfl)
    have hG_meas2 : AEStronglyMeasurable G μ2 :=
      hG_meas.mono_measure (by rw [boundaryLength_omegaSet_eq]; exact Measure.le_add_left le_rfl)
    have hF_int1 : Integrable F μ1 := by
      rw [integrable_map_measure hF_meas1 (measurable_circleMap _ _).aemeasurable]
      have hcont : Continuous (fun t =>
          planeDot (fderiv ℝ X (circleMap (-1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I))
            (circleMap 0 1 t * Complex.I)) := by
        have h1 : Continuous (fun t => fderiv ℝ X (circleMap (-1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I)) :=
          ((hX.continuous_fderiv one_ne_zero).comp (continuous_circleMap (-1 : ℂ) 1)).clm_apply
            ((continuous_circleMap 0 1).mul continuous_const)
        have h2 : Continuous (fun t => circleMap 0 1 t * Complex.I) :=
          (continuous_circleMap 0 1).mul continuous_const
        exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
          ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))
      have hint : Integrable (fun t =>
          planeDot (fderiv ℝ X (circleMap (-1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I))
            (circleMap 0 1 t * Complex.I)) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine hint.congr ?_
      filter_upwards [normalVec_circleMap_neg_one_ae] with t ht
      simp [F, ht]
    have hF_int2 : Integrable F μ2 := by
      rw [integrable_map_measure hF_meas2 (measurable_circleMap _ _).aemeasurable]
      have hcont : Continuous (fun t =>
          planeDot (fderiv ℝ X (circleMap (1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I))
            (circleMap 0 1 t * Complex.I)) := by
        have h1 : Continuous (fun t => fderiv ℝ X (circleMap (1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I)) :=
          ((hX.continuous_fderiv one_ne_zero).comp (continuous_circleMap (1 : ℂ) 1)).clm_apply
            ((continuous_circleMap 0 1).mul continuous_const)
        have h2 : Continuous (fun t => circleMap 0 1 t * Complex.I) :=
          (continuous_circleMap 0 1).mul continuous_const
        exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
          ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))
      have hint : Integrable (fun t =>
          planeDot (fderiv ℝ X (circleMap (1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I))
            (circleMap 0 1 t * Complex.I)) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine hint.congr ?_
      filter_upwards [normalVec_circleMap_one_ae] with t ht
      simp [F, ht]
    have hG_int1 : Integrable G μ1 := by
      rw [integrable_map_measure hG_meas1 (measurable_circleMap _ _).aemeasurable]
      have hcont : Continuous (fun t =>
          planeDot (X (circleMap (-1 : ℂ) 1 t)) (circleMap 0 1 t)) := by
        have h1 := hX.continuous.comp (continuous_circleMap (-1 : ℂ) 1)
        have h2 := continuous_circleMap 0 1
        exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
          ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))
      have hint : Integrable (fun t =>
          planeDot (X (circleMap (-1 : ℂ) 1 t)) (circleMap 0 1 t))
          (volume.restrict (Ioc 0 (2 * Real.pi))) :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine hint.congr ?_
      filter_upwards [normalVec_circleMap_neg_one_ae] with t ht
      simp [G, ht]
    have hG_int2 : Integrable G μ2 := by
      rw [integrable_map_measure hG_meas2 (measurable_circleMap _ _).aemeasurable]
      have hcont : Continuous (fun t =>
          planeDot (X (circleMap (1 : ℂ) 1 t)) (circleMap 0 1 t)) := by
        have h1 := hX.continuous.comp (continuous_circleMap (1 : ℂ) 1)
        have h2 := continuous_circleMap 0 1
        exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
          ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))
      have hint : Integrable (fun t =>
          planeDot (X (circleMap (1 : ℂ) 1 t)) (circleMap 0 1 t))
          (volume.restrict (Ioc 0 (2 * Real.pi))) :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine hint.congr ?_
      filter_upwards [normalVec_circleMap_one_ae] with t ht
      simp [G, ht]
    change (∫ z, F z ∂boundaryLength omegaSet) = ∫ z, G z ∂boundaryLength omegaSet
    rw [boundaryLength_omegaSet_eq, integral_add_measure hF_int1 hF_int2,
      integral_add_measure hG_int1 hG_int2]
    have heq1 : (∫ z, F z ∂μ1) = ∫ z, G z ∂μ1 := by
      rw [integral_map (measurable_circleMap _ _).aemeasurable hF_meas1,
        integral_map (measurable_circleMap _ _).aemeasurable hG_meas1]
      have hL : (∫ t, F (circleMap (-1 : ℂ) 1 t) ∂volume.restrict (Ioc 0 (2 * Real.pi))) =
          ∫ t in (0 : ℝ)..2 * Real.pi,
            planeDot (fderiv ℝ X (circleMap (-1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I))
              (circleMap 0 1 t * Complex.I) := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine integral_congr_ae ?_
        filter_upwards [normalVec_circleMap_neg_one_ae] with t ht
        simp [F, ht]
      have hR : (∫ t, G (circleMap (-1 : ℂ) 1 t) ∂volume.restrict (Ioc 0 (2 * Real.pi))) =
          ∫ t in (0 : ℝ)..2 * Real.pi,
            planeDot (X (circleMap (-1 : ℂ) 1 t)) (circleMap 0 1 t) := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine integral_congr_ae ?_
        filter_upwards [normalVec_circleMap_neg_one_ae] with t ht
        simp [G, ht]
      rw [hL, hR]
      exact circle_first_variation (-1) hX
    have heq2 : (∫ z, F z ∂μ2) = ∫ z, G z ∂μ2 := by
      rw [integral_map (measurable_circleMap _ _).aemeasurable hF_meas2,
        integral_map (measurable_circleMap _ _).aemeasurable hG_meas2]
      have hL : (∫ t, F (circleMap (1 : ℂ) 1 t) ∂volume.restrict (Ioc 0 (2 * Real.pi))) =
          ∫ t in (0 : ℝ)..2 * Real.pi,
            planeDot (fderiv ℝ X (circleMap (1 : ℂ) 1 t) (circleMap 0 1 t * Complex.I))
              (circleMap 0 1 t * Complex.I) := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine integral_congr_ae ?_
        filter_upwards [normalVec_circleMap_one_ae] with t ht
        simp [F, ht]
      have hR : (∫ t, G (circleMap (1 : ℂ) 1 t) ∂volume.restrict (Ioc 0 (2 * Real.pi))) =
          ∫ t in (0 : ℝ)..2 * Real.pi,
            planeDot (X (circleMap (1 : ℂ) 1 t)) (circleMap 0 1 t) := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine integral_congr_ae ?_
        filter_upwards [normalVec_circleMap_one_ae] with t ht
        simp [G, ht]
      rw [hL, hR]
      exact circle_first_variation 1 hX
    rw [heq1, heq2]
  · rw [integral_const, smul_eq_mul, mul_one, Measure.real, boundaryLength_omegaSet_eq]
    simp only [Measure.coe_add, Pi.add_apply, Measure.map_apply (measurable_circleMap _ _) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_add Real.two_pi_pos.le Real.two_pi_pos.le]
    rw [ENNReal.toReal_ofReal (by positivity)]
    linarith [Real.pi_pos]
