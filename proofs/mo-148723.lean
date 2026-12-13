import OMAStatements.S_mo_148723

namespace OMA.S_mo_148723

open MeasureTheory

section BumpHelpers

private noncomputable def unitRamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else s ^ 2 * (3 - 2 * s)

private noncomputable def unitRampDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 6 * s * (1 - s)

private lemma unitRamp_nonneg (s : ℝ) : 0 ≤ unitRamp s := by
  unfold unitRamp
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 := by linarith
    nlinarith

private lemma unitRamp_le_one (s : ℝ) : unitRamp s ≤ 1 := by
  unfold unitRamp
  split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 := by linarith
    have hdiff : 1 - s ^ 2 * (3 - 2 * s) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    have hp : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s) := by positivity
    linarith

private lemma unitRamp_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : unitRamp s = 0 := by
  simp [unitRamp, hs]

private lemma unitRamp_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : unitRamp s = 1 := by
  unfold unitRamp
  rw [if_neg (by linarith), if_pos hs]

private lemma abs_unitRampDeriv_le (s : ℝ) : |unitRampDeriv s| ≤ 3 / 2 := by
  unfold unitRampDeriv
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 := by linarith
    have h1 : 0 ≤ 6 * s * (1 - s) := by positivity
    have h2 : 6 * s * (1 - s) ≤ 3 / 2 := by
      have : 3 / 2 - 6 * s * (1 - s) = 6 * (s - 1 / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (s - 1 / 2)]
    rw [abs_of_nonneg h1]
    exact h2

private lemma hasDerivAt_unitRamp (s : ℝ) : HasDerivAt unitRamp (unitRampDeriv s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.eventually_of_mem (Iio_mem_nhds hs0) fun y hy =>
        unitRamp_eq_zero_of_nonpos (Set.mem_Iio.mp hy).le
    · simp [unitRampDeriv, hs0.le]
  · rw [hasDerivAt_iff_tendsto_slope]
    simp only [unitRampDeriv, le_refl, ↓reduceIte]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hm : Set.Ioo (-1 / 2 : ℝ) (min (1 / 2) (ε / 4)) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (lt_min (by norm_num) (by positivity))
    refine Filter.eventually_of_mem (nhdsWithin_le_nhds hm) fun y hy => ?_
    by_cases hy0 : y ≤ 0
    · simp [slope_def_field, unitRamp_eq_zero_of_nonpos hy0, unitRamp_eq_zero_of_nonpos le_rfl, hε]
    · have hy_pos : 0 < y := lt_of_not_ge hy0
      have hy1 : ¬ (1 ≤ y) := by linarith [hy.2, min_le_left (1 / 2) (ε / 4)]
      have heq : slope unitRamp 0 y = y * (3 - 2 * y) := by
        rw [slope_def_field, unitRamp_eq_zero_of_nonpos le_rfl, sub_zero, sub_zero]
        unfold unitRamp
        rw [if_neg hy0, if_neg hy1, div_eq_iff hy_pos.ne']
        ring
      rw [Real.dist_eq, sub_zero, heq,
        abs_of_pos (mul_pos hy_pos (by linarith [hy.2, min_le_left (1 / 2) (ε / 4)]))]
      have h3 : 3 - 2 * y ≤ 3 := by linarith
      calc y * (3 - 2 * y) ≤ y * 3 := by nlinarith
        _ < 3 * (ε / 4) := by linarith [hy.2, min_le_right (1 / 2) (ε / 4)]
        _ < ε := by linarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hp : HasDerivAt (fun y : ℝ => y ^ 2 * (3 - 2 * y)) (6 * s * (1 - s)) s := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by simpa using (hasDerivAt_pow 2 s)
        have h2 : HasDerivAt (fun y : ℝ => (3 : ℝ) - 2 * y) (-2) s := by
          have hd := (hasDerivAt_const s (3 : ℝ)).sub ((hasDerivAt_id s).const_mul (2 : ℝ))
          exact hd.congr_deriv (by ring)
        have hmul := h1.mul h2
        exact hmul.congr_deriv (by ring)
      refine (hp.congr_of_eventuallyEq ?_).congr_deriv ?_
      · exact Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1) fun y hy => by
          unfold unitRamp
          rw [if_neg (not_le.mpr hy.1), if_neg (not_le.mpr hy.2)]
      · unfold unitRampDeriv
        rw [if_neg (not_le.mpr hs0), if_neg (not_le.mpr hs1)]
    · rw [hasDerivAt_iff_tendsto_slope]
      simp only [unitRampDeriv]
      rw [if_neg (by norm_num), if_pos le_rfl]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hm : Set.Ioo (1 - min (1 / 2) (ε / 4)) (3 / 2 : ℝ) ∈ nhds (1 : ℝ) :=
        Ioo_mem_nhds (by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 4)])
          (by norm_num)
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds hm) fun y hy => ?_
      by_cases hy1 : 1 ≤ y
      · simp [slope_def_field, unitRamp_eq_one_of_one_le hy1, unitRamp_eq_one_of_one_le le_rfl, hε]
      · have hy_lt1 : y < 1 := lt_of_not_ge hy1
        have hy_pos : 0 < y := by linarith [hy.1, min_le_left (1 / 2) (ε / 4)]
        have heq : slope unitRamp 1 y = (1 - y) * (1 + 2 * y) := by
          rw [slope_def_field, unitRamp_eq_one_of_one_le le_rfl]
          unfold unitRamp
          rw [if_neg (not_le.mpr hy_pos), if_neg hy1]
          have hnum : y ^ 2 * (3 - 2 * y) - 1 = (y - 1) * ((1 - y) * (1 + 2 * y)) := by ring
          rw [hnum]
          field_simp [sub_ne_zero.mpr hy_lt1.ne]
        rw [Real.dist_eq, sub_zero, heq, abs_mul,
          abs_of_pos (sub_pos.mpr hy_lt1), abs_of_pos (by linarith)]
        have h12y : 1 + 2 * y ≤ 3 := by linarith [hy.2]
        calc (1 - y) * (1 + 2 * y) ≤ (1 - y) * 3 := by nlinarith
          _ < 3 * (ε / 4) := by linarith [hy.1, min_le_right (1 / 2) (ε / 4)]
          _ < ε := by linarith
    · refine ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
      · exact Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun y hy =>
          unitRamp_eq_one_of_one_le (Set.mem_Ioi.mp hy).le
      · unfold unitRampDeriv
        rw [if_neg (by linarith), if_pos hs1.le]

private lemma continuous_unitRamp : Continuous unitRamp :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_unitRamp s).continuousAt

private lemma continuous_unitRampDeriv : Continuous unitRampDeriv := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · refine ((continuous_const (y := (0 : ℝ))).continuousAt).congr (Filter.EventuallyEq.symm ?_)
    exact Filter.eventually_of_mem (Iio_mem_nhds hs0) fun y hy => by
      simp [unitRampDeriv, (Set.mem_Iio.mp hy).le]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 7), lt_min (by norm_num) (by positivity), fun {y} hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq]
    unfold unitRampDeriv
    rw [if_pos le_rfl, sub_zero]
    by_cases hy0 : y ≤ 0
    · rw [if_pos hy0]; simpa using hε
    · have hy_pos : 0 < y := lt_of_not_ge hy0
      have hy_lt : y < min (1 / 2) (ε / 7) := by simpa [abs_of_pos hy_pos] using hy
      have hy1 : ¬ (1 ≤ y) := by linarith [min_le_left (1 / 2) (ε / 7)]
      have hpos : 0 < 6 * y * (1 - y) := by
        have : 0 < 1 - y := by linarith [min_le_left (1 / 2) (ε / 7)]
        positivity
      rw [if_neg hy0, if_neg hy1, abs_of_pos hpos]
      calc 6 * y * (1 - y) ≤ 6 * y := by nlinarith
        _ < 6 * (ε / 7) := by linarith [min_le_right (1 / 2) (ε / 7)]
        _ < ε := by linarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hev : unitRampDeriv =ᶠ[nhds s] fun y => 6 * y * (1 - y) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1) fun y hy => by
          unfold unitRampDeriv
          rw [if_neg (not_le.mpr hy.1), if_neg (not_le.mpr hy.2)]
      exact (((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).continuousAt).congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 7), lt_min (by norm_num) (by positivity), fun {y} hy => ?_⟩
      rw [Real.dist_eq] at hy
      rw [Real.dist_eq]
      have h1_val : unitRampDeriv 1 = 0 := by
        unfold unitRampDeriv; rw [if_neg (by norm_num), if_pos le_rfl]
      rw [h1_val, sub_zero]
      have hy_pos : 0 < y := by linarith [min_le_left (1 / 2) (ε / 7), (abs_lt.mp hy).1]
      by_cases hy1 : 1 ≤ y
      · have hzero : unitRampDeriv y = 0 := by
          unfold unitRampDeriv; rw [if_neg (not_le.mpr hy_pos), if_pos hy1]
        rw [hzero]; simpa using hε
      · have hy_lt1 : y < 1 := lt_of_not_ge hy1
        have hy_gt : 1 - min (1 / 2) (ε / 7) < y := by linarith [(abs_lt.mp hy).1]
        have hpos : 0 < 6 * y * (1 - y) := by
          have : 0 < 1 - y := sub_pos.mpr hy_lt1
          positivity
        unfold unitRampDeriv
        rw [if_neg (not_le.mpr hy_pos), if_neg hy1, abs_of_pos hpos]
        calc 6 * y * (1 - y) ≤ 6 * (1 - y) := by nlinarith
          _ < 6 * (ε / 7) := by linarith [min_le_right (1 / 2) (ε / 7)]
          _ < ε := by linarith
    · refine ((continuous_const (y := (0 : ℝ))).continuousAt).congr (Filter.EventuallyEq.symm ?_)
      exact Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun y hy => by
        have hy1 : 1 < y := hy
        unfold unitRampDeriv
        rw [if_neg (by linarith), if_pos hy1.le]

private noncomputable def chi (R r : ℝ) : ℝ :=
  unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2)) * (1 - unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2)))

private noncomputable def chiDeriv (R r : ℝ) : ℝ :=
  unitRampDeriv ((r - 2 * R ^ 2) / (2 * R ^ 2)) / (2 * R ^ 2) *
    (1 - unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2))) -
  unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2)) *
    (unitRampDeriv ((r - 9 * R ^ 2) / (6 * R ^ 2)) / (6 * R ^ 2))

private lemma chi_nonneg (R r : ℝ) : 0 ≤ chi R r := by
  unfold chi
  exact mul_nonneg (unitRamp_nonneg _) (sub_nonneg.mpr (unitRamp_le_one _))

private lemma chi_le_one (R r : ℝ) : chi R r ≤ 1 := by
  unfold chi
  have ha := unitRamp_nonneg ((r - 2 * R ^ 2) / (2 * R ^ 2))
  have ha1 := unitRamp_le_one ((r - 2 * R ^ 2) / (2 * R ^ 2))
  have hb := sub_nonneg.mpr (unitRamp_le_one ((r - 9 * R ^ 2) / (6 * R ^ 2)))
  have hb1 : 1 - unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2)) ≤ 1 := by
    linarith [unitRamp_nonneg ((r - 9 * R ^ 2) / (6 * R ^ 2))]
  nlinarith

private lemma chi_eq_zero_left {R r : ℝ} (hR : 0 < R) (hr : r ≤ 2 * R ^ 2) : chi R r = 0 := by
  unfold chi
  have h1 : (r - 2 * R ^ 2) / (2 * R ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [unitRamp_eq_zero_of_nonpos h1, zero_mul]

private lemma chi_eq_zero_right {R r : ℝ} (hR : 0 < R) (hr : 15 * R ^ 2 ≤ r) : chi R r = 0 := by
  unfold chi
  have h1 : 1 ≤ (r - 9 * R ^ 2) / (6 * R ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [unitRamp_eq_one_of_one_le h1, sub_self, mul_zero]

private lemma chi_eq_one_mid {R r : ℝ} (hR : 0 < R) (hr1 : 4 * R ^ 2 ≤ r) (hr2 : r ≤ 9 * R ^ 2) :
    chi R r = 1 := by
  unfold chi
  have h1 : 1 ≤ (r - 2 * R ^ 2) / (2 * R ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : (r - 9 * R ^ 2) / (6 * R ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [unitRamp_eq_one_of_one_le h1, unitRamp_eq_zero_of_nonpos h2]
  norm_num

private lemma hasDerivAt_chi (R r : ℝ) :
    HasDerivAt (chi R) (chiDeriv R r) r := by
  have ha : HasDerivAt (fun y : ℝ => (y - 2 * R ^ 2) / (2 * R ^ 2)) (1 / (2 * R ^ 2)) r := by
    have hd := ((hasDerivAt_id r).sub (hasDerivAt_const r (2 * R ^ 2))).div_const (2 * R ^ 2)
    exact hd.congr_deriv (by ring)
  have hL : HasDerivAt (fun y => unitRamp ((y - 2 * R ^ 2) / (2 * R ^ 2)))
      (unitRampDeriv ((r - 2 * R ^ 2) / (2 * R ^ 2)) / (2 * R ^ 2)) r := by
    have hc := (hasDerivAt_unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2))).comp r ha
    exact hc.congr_deriv (by ring)
  have hb : HasDerivAt (fun y : ℝ => (y - 9 * R ^ 2) / (6 * R ^ 2)) (1 / (6 * R ^ 2)) r := by
    have hd := ((hasDerivAt_id r).sub (hasDerivAt_const r (9 * R ^ 2))).div_const (6 * R ^ 2)
    exact hd.congr_deriv (by ring)
  have hU : HasDerivAt (fun y => 1 - unitRamp ((y - 9 * R ^ 2) / (6 * R ^ 2)))
      (-(unitRampDeriv ((r - 9 * R ^ 2) / (6 * R ^ 2)) / (6 * R ^ 2))) r := by
    have hc := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2))).comp r hb)
    exact hc.congr_deriv (by ring)
  have hm := hL.mul hU
  exact hm.congr_deriv (by unfold chiDeriv; ring)

private lemma abs_chiDeriv_le (R r : ℝ) :
    |chiDeriv R r| ≤ 1 / R ^ 2 := by
  unfold chiDeriv
  have h1 : |unitRampDeriv ((r - 2 * R ^ 2) / (2 * R ^ 2))| ≤ 3 / 2 := abs_unitRampDeriv_le _
  have h2 : |unitRampDeriv ((r - 9 * R ^ 2) / (6 * R ^ 2))| ≤ 3 / 2 := abs_unitRampDeriv_le _
  have h3 : |1 - unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2))| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (unitRamp_le_one _))]
    linarith [unitRamp_nonneg ((r - 9 * R ^ 2) / (6 * R ^ 2))]
  have h4 : |unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2))| ≤ 1 := by
    rw [abs_of_nonneg (unitRamp_nonneg _)]
    exact unitRamp_le_one _
  calc |unitRampDeriv ((r - 2 * R ^ 2) / (2 * R ^ 2)) / (2 * R ^ 2) *
        (1 - unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2))) -
      unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2)) *
        (unitRampDeriv ((r - 9 * R ^ 2) / (6 * R ^ 2)) / (6 * R ^ 2))|
      ≤ |unitRampDeriv ((r - 2 * R ^ 2) / (2 * R ^ 2)) / (2 * R ^ 2) *
          (1 - unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2)))| +
        |unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2)) *
          (unitRampDeriv ((r - 9 * R ^ 2) / (6 * R ^ 2)) / (6 * R ^ 2))| := abs_sub _ _
    _ = |unitRampDeriv ((r - 2 * R ^ 2) / (2 * R ^ 2))| / (2 * R ^ 2) *
          |1 - unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2))| +
        |unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2))| *
          (|unitRampDeriv ((r - 9 * R ^ 2) / (6 * R ^ 2))| / (6 * R ^ 2)) := by
        simp [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * R ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 6 * R ^ 2)]
    _ ≤ ((3 / 2) / (2 * R ^ 2)) * 1 + 1 * ((3 / 2) / (6 * R ^ 2)) := by gcongr
    _ = 1 / R ^ 2 := by ring

private lemma continuous_chi (R : ℝ) : Continuous (chi R) := by
  have h1 : Continuous (fun r : ℝ => unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2))) :=
    continuous_unitRamp.comp ((continuous_id.sub (continuous_const (y := 2 * R ^ 2))).div_const _)
  have h2 : Continuous (fun r : ℝ => unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2))) :=
    continuous_unitRamp.comp ((continuous_id.sub (continuous_const (y := 9 * R ^ 2))).div_const _)
  exact h1.mul ((continuous_const (y := (1 : ℝ))).sub h2)

private lemma continuous_chiDeriv (R : ℝ) : Continuous (chiDeriv R) := by
  have hc1 : Continuous (fun r : ℝ => unitRampDeriv ((r - 2 * R ^ 2) / (2 * R ^ 2))) :=
    continuous_unitRampDeriv.comp ((continuous_id.sub (continuous_const (y := 2 * R ^ 2))).div_const _)
  have hc2 : Continuous (fun r : ℝ => unitRampDeriv ((r - 9 * R ^ 2) / (6 * R ^ 2))) :=
    continuous_unitRampDeriv.comp ((continuous_id.sub (continuous_const (y := 9 * R ^ 2))).div_const _)
  have hr1 : Continuous (fun r : ℝ => unitRamp ((r - 2 * R ^ 2) / (2 * R ^ 2))) :=
    continuous_unitRamp.comp ((continuous_id.sub (continuous_const (y := 2 * R ^ 2))).div_const _)
  have hr2 : Continuous (fun r : ℝ => unitRamp ((r - 9 * R ^ 2) / (6 * R ^ 2))) :=
    continuous_unitRamp.comp ((continuous_id.sub (continuous_const (y := 9 * R ^ 2))).div_const _)
  exact ((hc1.div_const _).mul ((continuous_const (y := (1 : ℝ))).sub hr2)).sub
    (hr1.mul (hc2.div_const _))

private noncomputable def phi {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  chi R (‖x‖ ^ 2)

private noncomputable def phiFDeriv {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (2 * chiDeriv R (‖x‖ ^ 2)) • (innerSL ℝ) x

private lemma continuous_phi {n : ℕ} (R : ℝ) : Continuous (phi (n := n) R) :=
  (continuous_chi R).comp (continuous_norm.pow 2)

private lemma hasFDerivAt_phi {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (phi R) (phiFDeriv R x) x := by
  have hc := (hasDerivAt_chi R (‖x‖ ^ 2)).comp_hasFDerivAt x (hasFDerivAt_id x).norm_sq
  refine hc.congr_fderiv ?_
  ext y
  simp [phiFDeriv]
  ring

private lemma continuous_phiFDeriv {n : ℕ} (R : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => phiFDeriv R x) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => 2 * chiDeriv R (‖x‖ ^ 2)) :=
    continuous_const.mul ((continuous_chiDeriv R).comp (continuous_norm.pow 2))
  exact h1.smul (innerSL ℝ).continuous

private noncomputable def psi (t : ℝ) : ℝ := 1 - unitRamp (2 * t - 1)

private noncomputable def psiDeriv (t : ℝ) : ℝ := -2 * unitRampDeriv (2 * t - 1)

private lemma psi_nonneg (t : ℝ) : 0 ≤ psi t := sub_nonneg.mpr (unitRamp_le_one _)

private lemma psi_le_one (t : ℝ) : psi t ≤ 1 := by
  unfold psi; linarith [unitRamp_nonneg (2 * t - 1)]

private lemma psi_eq_one_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : psi t = 1 := by
  unfold psi
  rw [unitRamp_eq_zero_of_nonpos (by linarith), sub_zero]

private lemma psi_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : psi t = 0 := by
  unfold psi
  rw [unitRamp_eq_one_of_one_le (by linarith), sub_self]

private lemma continuous_psi : Continuous psi :=
  continuous_const.sub (continuous_unitRamp.comp ((continuous_const.mul continuous_id).sub continuous_const))

private lemma hasDerivAt_psi (t : ℝ) : HasDerivAt psi (psiDeriv t) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    have hd := ((hasDerivAt_id t).const_mul (2 : ℝ)).sub (hasDerivAt_const t (1 : ℝ))
    exact hd.congr_deriv (by ring)
  have hc := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_unitRamp (2 * t - 1)).comp t hlin)
  exact hc.congr_deriv (by unfold psiDeriv; ring)

private lemma abs_psiDeriv_le (t : ℝ) : |psiDeriv t| ≤ 3 := by
  unfold psiDeriv
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  linarith [abs_unitRampDeriv_le (2 * t - 1)]

private lemma continuous_psiDeriv : Continuous psiDeriv :=
  continuous_const.mul (continuous_unitRampDeriv.comp ((continuous_const.mul continuous_id).sub continuous_const))

private noncomputable def eta {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  phi R x * psi t

end BumpHelpers

section LinearSpaceHelpers

private lemma coordVec_ofLp {n : ℕ} (i j : Fin n) :
    (coordVec n i).ofLp j = if j = i then 1 else 0 := by
  simp [coordVec]

private lemma euclidean_eq_sum_coordVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, x.ofLp i • coordVec n i := by
  ext j
  simp [coordVec_ofLp]

private lemma grad_norm_sq_eq_sum {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin n, (L (coordVec n i)) ^ 2 := by
  set S : ℝ := ∑ i : Fin n, (L (coordVec n i)) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin n), L y = ∑ i : Fin n, y.ofLp i * L (coordVec n i) := by
    intro y
    conv_lhs => rw [euclidean_eq_sum_coordVec y]
    simp [map_sum, map_smul, smul_eq_mul]
  have hle : ‖L‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    rw [Real.norm_eq_abs, hL_apply y]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => y.ofLp i) (fun i => L (coordVec n i))
    have hyn : ∑ i : Fin n, (y.ofLp i) ^ 2 = ‖y‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq y).symm
    rw [hyn] at hcs
    have hsq : (∑ i : Fin n, y.ofLp i * L (coordVec n i)) ^ 2 ≤ (Real.sqrt S * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS]
      nlinarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  have hge : Real.sqrt S ≤ ‖L‖ := by
    by_cases hS0 : S = 0
    · rw [hS0, Real.sqrt_zero]; exact norm_nonneg _
    · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
      let v : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, L (coordVec n i) • coordVec n i
      have hv_norm : ‖v‖ = Real.sqrt S := by
        have hv_sq : ‖v‖ ^ 2 = S := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hvi : v.ofLp i = L (coordVec n i) := by
            simp [v, coordVec_ofLp]
          rw [hvi, Real.norm_eq_abs, sq_abs]
        calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt S := by rw [hv_sq]
      have hLv : L v = S := by
        simp [v, map_sum, map_smul, smul_eq_mul, S]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hbound : S ≤ ‖L‖ * Real.sqrt S := by
        calc S = |L v| := by rw [hLv, abs_of_pos hSpos]
          _ = ‖L v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
          _ = ‖L‖ * Real.sqrt S := by rw [hv_norm]
      have hmul : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSpos.le
      nlinarith [Real.sqrt_pos.mpr hSpos]
  have hnorm_eq : ‖L‖ = Real.sqrt S := le_antisymm hle hge
  rw [hnorm_eq, Real.sq_sqrt hS]

private lemma phiFDeriv_norm_le {n : ℕ} {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖phiFDeriv R x‖ ≤ 8 / R := by
  by_cases hx : ‖x‖ ≥ 4 * R
  · have hχ : chiDeriv R (‖x‖ ^ 2) = 0 := by
      have h15 : 15 * R ^ 2 < ‖x‖ ^ 2 := by nlinarith
      have hU : chi R =ᶠ[nhds (‖x‖ ^ 2)] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds h15) fun y hy =>
          chi_eq_zero_right hR (Set.mem_Ioi.mp hy).le
      exact ((hasDerivAt_chi R (‖x‖ ^ 2)).congr_of_eventuallyEq hU.symm).unique
        (hasDerivAt_const (‖x‖ ^ 2) 0)
    simp [phiFDeriv, hχ]
    positivity
  · have hxlt : ‖x‖ < 4 * R := lt_of_not_ge hx
    unfold phiFDeriv
    rw [norm_smul, Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hinner : ‖(innerSL ℝ) x‖ ≤ ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      change |inner ℝ x y| ≤ ‖x‖ * ‖y‖
      exact abs_real_inner_le_norm x y
    have hχ : |chiDeriv R (‖x‖ ^ 2)| ≤ 1 / R ^ 2 := abs_chiDeriv_le R _
    calc 2 * |chiDeriv R (‖x‖ ^ 2)| * ‖(innerSL ℝ) x‖
        ≤ 2 * (1 / R ^ 2) * ‖x‖ := by gcongr
      _ ≤ 2 * (1 / R ^ 2) * (4 * R) := by gcongr
      _ = 8 / R := by field_simp [hR.ne']; norm_num

end LinearSpaceHelpers

section SmoothnessHelpers

private lemma isOpen_outer {n : ℕ} (R : ℝ) :
    IsOpen ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ) :=
  Metric.isClosed_closedBall.isOpen_compl

private noncomputable def D1 {n : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) → (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
  fderivWithin ℝ (Function.uncurry u)
    ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1)

private lemma uniqueDiffOn_outer_Icc {n : ℕ} (R : ℝ) :
    UniqueDiffOn ℝ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
  (isOpen_outer R).uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)

private lemma spatialGrad_eq_D1 {n : ℕ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    spatialGrad u x t v = D1 R u (x, t) (v, 0) := by
  have hx' : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by simpa using hx
  have h1 : HasFDerivWithinAt (Function.uncurry u) (D1 R u (x, t))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) (x, t) :=
    (hu.differentiableOn (by decide) (x, t) ⟨hx', ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin n) => (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ x :=
    (hasFDerivWithinAt_id x _).prodMk (hasFDerivWithinAt_const t x _)
  have h3 := h1.comp x h2 (fun y hy => Set.mem_prod.mpr ⟨hy, ht⟩)
  have h4 : HasFDerivAt (fun y => u y t)
      ((D1 R u (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) x :=
    h3.hasFDerivAt ((isOpen_outer R).mem_nhds hx')
  rw [spatialGrad, h4.fderiv]
  rfl

private lemma timeDeriv_eq_D1 {n : ℕ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv u x t = D1 R u (x, t) (0, 1) := by
  have hx' : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by simpa using hx
  have h1 : HasFDerivWithinAt (Function.uncurry u) (D1 R u (x, t))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) (x, t) :=
    (hu.differentiableOn (by decide) (x, t) ⟨hx', ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun s : ℝ => (x, s))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (Set.Icc (0 : ℝ) 1) t :=
    (hasFDerivWithinAt_const x t _).prodMk (hasFDerivWithinAt_id t _)
  have h3 : HasFDerivWithinAt (u x)
      ((D1 R u (x, t)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
      (Set.Icc (0 : ℝ) 1) t :=
    h1.comp t h2 (fun s hs => ⟨hx', hs⟩)
  have h4 := h3.hasDerivWithinAt
  exact h4.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma hasDerivAt_u_time {n : ℕ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (u x) (timeDeriv u x t) t := by
  have hx' : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by simpa using hx
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have h1 : HasFDerivWithinAt (Function.uncurry u) (D1 R u (x, t))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) (x, t) :=
    (hu.differentiableOn (by decide) (x, t) ⟨hx', ht'⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun s : ℝ => (x, s))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (Set.Icc (0 : ℝ) 1) t :=
    (hasFDerivWithinAt_const x t _).prodMk (hasFDerivWithinAt_id t _)
  have h3 : HasFDerivWithinAt (u x)
      ((D1 R u (x, t)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
      (Set.Icc (0 : ℝ) 1) t :=
    h1.comp t h2 (fun s hs => ⟨hx', hs⟩)
  have h4 := h3.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rwa [timeDeriv_eq_D1 hu hx ht']

private lemma hasFDerivAt_spatialGrad_coord {n : ℕ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    HasFDerivAt (fun y => spatialGrad u y t (coordVec n i))
      (fderiv ℝ (fun y => spatialGrad u y t (coordVec n i)) x) x := by
  have hx' : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by simpa using hx
  have hux : ContDiffOn ℝ 2 (fun y => u y t)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ :=
    hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => ⟨hy, ht⟩)
  have hux_at : ContDiffAt ℝ 2 (fun y => u y t) x :=
    hux.contDiffAt ((isOpen_outer R).mem_nhds hx')
  have hg_at : ContDiffAt ℝ 1 (fun y => spatialGrad u y t) x :=
    hux_at.fderiv_right (by norm_num)
  have hc : ContDiffAt ℝ 1 (fun y => spatialGrad u y t (coordVec n i)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (coordVec n i)).contDiff.contDiffAt.comp x hg_at
  exact (hc.differentiableAt (by decide)).hasFDerivAt

private noncomputable def D2 {n : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (i : Fin n) :
    (EuclideanSpace ℝ (Fin n) × ℝ) → (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
  fderivWithin ℝ (fun p => D1 R u p (coordVec n i, 0))
    ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1)

private lemma continuousOn_derivs {n : ℕ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv u p.1 p.2)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        spatialGrad u p.1 p.2 (coordVec n i))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1)) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ‖spatialGrad u p.1 p.2‖)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ (fun y => spatialGrad u y p.2 (coordVec n i)) p.1 (coordVec n i))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1)) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => spatialLaplacian u p.1 p.2)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hD1_cd : ContDiffOn ℝ 1 (D1 R u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu.fderivWithin (uniqueDiffOn_outer_Icc R) (by norm_num)
  have hD1_cont : ContinuousOn (D1 R u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hD1_cd.continuousOn
  have ht_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv u p.1 p.2)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine (hD1_cont.clm_apply (continuousOn_const (c := ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))))).congr
      fun p hp => ?_
    exact timeDeriv_eq_D1 hu (by simpa using hp.1) hp.2
  have hg_cont : ∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      spatialGrad u p.1 p.2 (coordVec n i))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro i
    refine (hD1_cont.clm_apply (continuousOn_const (c := (coordVec n i, (0 : ℝ))))).congr
      fun p hp => ?_
    exact spatialGrad_eq_D1 hu (by simpa using hp.1) hp.2 (coordVec n i)
  have hgn_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ‖spatialGrad u p.1 p.2‖)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hsum : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        Real.sqrt (∑ i : Fin n, (spatialGrad u p.1 p.2 (coordVec n i)) ^ 2))
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
      (continuousOn_finsetSum _ fun i _ => (hg_cont i).pow 2).sqrt
    refine hsum.congr fun p _ => ?_
    dsimp only
    rw [← grad_norm_sq_eq_sum (spatialGrad u p.1 p.2), Real.sqrt_sq (norm_nonneg _)]
  have hpartial2_cont : ∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fun y => spatialGrad u y p.2 (coordVec n i)) p.1 (coordVec n i))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro i
    have hgi_cd : ContDiffOn ℝ 1 (fun p => D1 R u p (coordVec n i, 0))
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (coordVec n i, (0 : ℝ))).contDiff.comp_contDiffOn hD1_cd
    have hD2_cont : ContinuousOn (D2 R u i)
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
      hgi_cd.continuousOn_fderivWithin (uniqueDiffOn_outer_Icc R) le_rfl
    refine (hD2_cont.clm_apply (continuousOn_const (c := (coordVec n i, (0 : ℝ))))).congr
      fun p hp => ?_
    have h1 : HasFDerivWithinAt (fun q => D1 R u q (coordVec n i, 0)) (D2 R u i p)
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) p :=
      (hgi_cd.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin n) => (y, p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ p.1 :=
      (hasFDerivWithinAt_id p.1 _).prodMk (hasFDerivWithinAt_const p.2 p.1 _)
    have h3 := h1.comp p.1 h2 (fun y hy => Set.mem_prod.mpr ⟨hy, hp.2⟩)
    have h4 : HasFDerivAt (fun y => D1 R u (y, p.2) (coordVec n i, 0))
        ((D2 R u i p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) p.1 :=
      h3.hasFDerivAt ((isOpen_outer R).mem_nhds hp.1)
    have heq : (fun y => spatialGrad u y p.2 (coordVec n i)) =ᶠ[nhds p.1]
        fun y => D1 R u (y, p.2) (coordVec n i, 0) :=
      Filter.eventually_of_mem ((isOpen_outer R).mem_nhds hp.1) fun y hy =>
        spatialGrad_eq_D1 hu (by simpa using hy) hp.2 (coordVec n i)
    rw [heq.fderiv_eq, h4.fderiv]
    rfl
  have hlap_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => spatialLaplacian u p.1 p.2)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hsum : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        ∑ i : Fin n, fderiv ℝ (fun y => spatialGrad u y p.2 (coordVec n i)) p.1 (coordVec n i))
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum _ fun i _ => hpartial2_cont i
    exact hsum
  exact ⟨ht_cont, hg_cont, hgn_cont, hpartial2_cont, hlap_cont⟩

end SmoothnessHelpers

section SpatialTimeIBP

private noncomputable def eLp (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable
  measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable

private def box (k : ℕ) (R : ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-4 * R) (4 * R)

private def cube (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' box n R

private lemma isCompact_box (k : ℕ) (R : ℝ) : IsCompact (box k R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma isCompact_cube (n : ℕ) (R : ℝ) : IsCompact (cube n R) := by
  have himg : (WithLp.toLp 2) '' box n R = cube n R := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x.ofLp, hx, rfl⟩⟩
    subst hyx; exact hy
  rw [← himg]
  exact (isCompact_box n R).image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

private lemma annulus_subset_cube {n : ℕ} {R r₁ r₂ : ℝ} (hR : 0 < R) (hr₂ : r₂ ≤ 4 * R) :
    annulus n r₁ r₂ ⊆ cube n R := by
  intro x hx i _
  have hsq : (x.ofLp i) ^ 2 ≤ (4 * R) ^ 2 := by
    have h1 : (x.ofLp i) ^ 2 ≤ ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun j => ‖x.ofLp j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← EuclideanSpace.norm_sq_eq x] at h1
    nlinarith [hx.2, norm_nonneg x, hR]
  have h_abs := abs_le_of_sq_le_sq' hsq (by linarith)
  exact ⟨by linarith [h_abs.1], h_abs.2⟩

private lemma phi_eq_zero_of_lt {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 5 / 4 * R) : phi R x = 0 := by
  apply chi_eq_zero_left hR
  nlinarith [norm_nonneg x]

private lemma phiFDeriv_eq_zero_of_lt {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 5 / 4 * R) : phiFDeriv R x = 0 := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 5 / 4 * R} :=
    isOpen_lt continuous_norm continuous_const
  have hev : phi R =ᶠ[nhds x] fun _ => 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => phi_eq_zero_of_lt hR hy
  exact ((hasFDerivAt_phi R x).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0 : ℝ) x)

private lemma phi_eq_zero_of_four_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 4 * R ≤ ‖x‖) : phi R x = 0 := by
  apply chi_eq_zero_right hR
  nlinarith

private lemma continuousOn_extPhi {n : ℕ} {R : ℝ} (hR : 0 < R)
    {G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hG : ContinuousOn G ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => if ‖p.1‖ ≤ R then 0 else phi R p.1 * G p)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro p hp
  by_cases hlt : ‖p.1‖ < 5 / 4 * R
  · have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | ‖q.1‖ < 5 / 4 * R} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have hmem : {q : EuclideanSpace ℝ (Fin n) × ℝ | ‖q.1‖ < 5 / 4 * R} ∈ nhds p :=
      hopen.mem_nhds hlt
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds hmem) fun q hq => ?_) ?_
    · show (if ‖q.1‖ ≤ R then (0 : ℝ) else phi R q.1 * G q) = 0
      split_ifs
      · rfl
      · simp [phi_eq_zero_of_lt hR hq]
    · show (if ‖p.1‖ ≤ R then (0 : ℝ) else phi R p.1 * G p) = 0
      split_ifs
      · rfl
      · simp [phi_eq_zero_of_lt hR hlt]
  · have hgt : R < ‖p.1‖ := by linarith
    have hp' : p ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨by simpa using hgt, hp.2⟩
    have hcont : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => phi R q.1 * G q)
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) p :=
      ((continuous_phi R).comp continuous_fst).continuousWithinAt.mul (hG p hp')
    have hmem : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ (Set.univ : Set ℝ) ∈ nhds p :=
      ((isOpen_outer R).prod isOpen_univ).mem_nhds ⟨hp'.1, trivial⟩
    have hnhds : nhdsWithin p ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) =
        nhdsWithin p (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
      have heq_set : (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∩
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.univ) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1 := by
        ext q; simp [and_comm]
      rw [← heq_set, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)]
    have hcont' : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => phi R q.1 * G q)
        (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) p := by
      dsimp only [ContinuousWithinAt] at hcont ⊢
      rwa [← hnhds]
    refine hcont'.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds hmem) fun q hq => ?_) ?_
    · dsimp only
      have hqgt : R < ‖q.1‖ := by simpa using hq.1
      rw [if_neg (not_le.mpr hqgt)]
    · rw [if_neg (not_le.mpr hgt)]

private noncomputable def spatialFlux {m : ℕ} (R : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ) (i : Fin (m + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if ‖x‖ ≤ R then 0 else (eta R x t) ^ 2 * u x t * spatialGrad u x t (coordVec (m + 1) i)

private noncomputable def spatialFluxDeriv {m : ℕ} (R : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ) (i : Fin (m + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if ‖x‖ ≤ R then 0 else
    2 * eta R x t * (phiFDeriv R x (coordVec (m + 1) i) * psi t) * u x t *
      spatialGrad u x t (coordVec (m + 1) i) +
    (eta R x t) ^ 2 * (spatialGrad u x t (coordVec (m + 1) i)) ^ 2 +
    (eta R x t) ^ 2 * u x t *
      fderiv ℝ (fun y => spatialGrad u y t (coordVec (m + 1) i)) x (coordVec (m + 1) i)

private lemma hasDerivAt_spatialFlux {m : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1))
    (i : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    HasDerivAt (fun r => spatialFlux R u i t (x₀ + r • coordVec (m + 1) i))
      (spatialFluxDeriv R u i t (x₀ + s • coordVec (m + 1) i)) s := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun r => x₀ + r • coordVec (m + 1) i
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ r, HasDerivAt γ (coordVec (m + 1) i) r := fun r =>
    (((hasDerivAt_id r).smul_const (coordVec (m + 1) i)).const_add x₀).congr_deriv (one_smul ℝ _)
  by_cases hlt : ‖γ s‖ < 5 / 4 * R
  · have hopen : IsOpen {r : ℝ | ‖γ r‖ < 5 / 4 * R} :=
      isOpen_lt (continuous_norm.comp hγ_cont) continuous_const
    have hev : (fun r => spatialFlux R u i t (γ r)) =ᶠ[nhds s] fun _ => 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun r hr => by
        dsimp only [spatialFlux]
        split_ifs
        · rfl
        · simp [eta, phi_eq_zero_of_lt hR hr]
    have hderiv0 : spatialFluxDeriv R u i t (γ s) = 0 := by
      dsimp only [spatialFluxDeriv]
      split_ifs
      · rfl
      · simp [eta, phi_eq_zero_of_lt hR hlt, phiFDeriv_eq_zero_of_lt hR hlt]
    rw [hderiv0]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have hgt : R < ‖γ s‖ := by linarith
    have hopen : IsOpen {r : ℝ | R < ‖γ r‖} :=
      isOpen_lt continuous_const (continuous_norm.comp hγ_cont)
    have hev : (fun r => spatialFlux R u i t (γ r)) =ᶠ[nhds s]
        fun r => (eta R (γ r) t) ^ 2 * u (γ r) t * spatialGrad u (γ r) t (coordVec (m + 1) i) :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun r hr => by
        dsimp only [spatialFlux]
        rw [if_neg (not_le.mpr hr)]
    have heta : HasDerivAt (fun r => eta R (γ r) t)
        (phiFDeriv R (γ s) (coordVec (m + 1) i) * psi t) s := by
      have hphi := (hasFDerivAt_phi R (γ s)).comp_hasDerivAt s (hγ_deriv s)
      simpa [eta] using hphi.mul_const (psi t)
    have heta2 : HasDerivAt (fun r => (eta R (γ r) t) ^ 2)
        (2 * eta R (γ s) t * (phiFDeriv R (γ s) (coordVec (m + 1) i) * psi t)) s :=
      (heta.pow 2).congr_deriv (by ring)
    have hu_spatial : HasDerivAt (fun r => u (γ r) t)
        (spatialGrad u (γ s) t (coordVec (m + 1) i)) s := by
      have hux : ContDiffOn ℝ 2 (fun y => u y t)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ :=
        hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => Set.mem_prod.mpr ⟨hy, ht⟩)
      have hf := ((hux.contDiffAt ((isOpen_outer R).mem_nhds (by simpa using hgt))).differentiableAt
        (by decide)).hasFDerivAt
      exact hf.comp_hasDerivAt s (hγ_deriv s)
    have hgrad : HasDerivAt (fun r => spatialGrad u (γ r) t (coordVec (m + 1) i))
        (fderiv ℝ (fun y => spatialGrad u y t (coordVec (m + 1) i)) (γ s) (coordVec (m + 1) i)) s :=
      (hasFDerivAt_spatialGrad_coord hu hgt ht i).comp_hasDerivAt s (hγ_deriv s)
    have hprod := (heta2.mul hu_spatial).mul hgrad
    have hderiv_val : spatialFluxDeriv R u i t (γ s) =
        (2 * eta R (γ s) t * (phiFDeriv R (γ s) (coordVec (m + 1) i) * psi t) * u (γ s) t +
          (eta R (γ s) t) ^ 2 * spatialGrad u (γ s) t (coordVec (m + 1) i)) *
          spatialGrad u (γ s) t (coordVec (m + 1) i) +
        (eta R (γ s) t) ^ 2 * u (γ s) t *
          fderiv ℝ (fun y => spatialGrad u y t (coordVec (m + 1) i)) (γ s) (coordVec (m + 1) i) := by
      dsimp only [spatialFluxDeriv]
      rw [if_neg (not_le.mpr hgt)]
      ring
    rw [hderiv_val]
    exact hprod.congr_of_eventuallyEq hev

private lemma integral_cube_spatialFluxDeriv_eq_zero {m : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1))
    (i : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in cube (m + 1) R, spatialFluxDeriv R u i t x = 0 := by
  have h1 : ∫ x in cube (m + 1) R, spatialFluxDeriv R u i t x =
      ∫ y in box (m + 1) R, spatialFluxDeriv R u i t (WithLp.toLp 2 y) :=
    (PiLp.volume_preserving_ofLp (Fin (m + 1))).setIntegral_preimage_emb
      (eLp (m + 1)).measurableEmbedding (fun y => spatialFluxDeriv R u i t (WithLp.toLp 2 y)) (box (m + 1) R)
  rw [h1]
  let π := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hbox_pre : π ⁻¹' (Set.Icc (-4 * R) (4 * R) ×ˢ box m R) = box (m + 1) R := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, box,
      Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro ⟨hyi, hyr⟩ k
      exact Fin.succAboveCases i hyi hyr k
    · intro hy
      exact ⟨hy i, fun j => hy (i.succAbove j)⟩
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).setIntegral_preimage_emb
    π.measurableEmbedding (fun p => spatialFluxDeriv R u i t (WithLp.toLp 2 (π.symm p)))
    (Set.Icc (-4 * R) (4 * R) ×ˢ box m R)
  rw [hbox_pre] at h2
  have h2_eq : ∀ x, π.symm ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i) x) = x :=
    π.symm_apply_apply
  simp_rw [h2_eq] at h2
  rw [h2]
  have ⟨_, hg_cont, _, hp2_cont, _⟩ := continuousOn_derivs hu
  have hG_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ =>
      2 * (psi t) ^ 2 * phiFDeriv R p.1 (coordVec (m + 1) i) * u p.1 p.2 *
        spatialGrad u p.1 p.2 (coordVec (m + 1) i) +
      phi R p.1 * (psi t) ^ 2 * (spatialGrad u p.1 p.2 (coordVec (m + 1) i)) ^ 2 +
      phi R p.1 * (psi t) ^ 2 * u p.1 p.2 *
        fderiv ℝ (fun y => spatialGrad u y p.2 (coordVec (m + 1) i)) p.1 (coordVec (m + 1) i))
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hphi_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ => phi R p.1)
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((continuous_phi R).comp continuous_fst).continuousOn
    have hpf_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ =>
        phiFDeriv R p.1 (coordVec (m + 1) i))
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
      (((continuous_phiFDeriv R).comp continuous_fst).clm_apply continuous_const).continuousOn
    exact (((((continuousOn_const.mul continuousOn_const).mul hpf_cont).mul hu.continuousOn).mul (hg_cont i)).add
      (((hphi_cont.mul continuousOn_const).mul ((hg_cont i).pow 2)))).add
      ((((hphi_cont.mul continuousOn_const).mul hu.continuousOn).mul (hp2_cont i)))
  have hdfd_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) => spatialFluxDeriv R u i t p) := by
    have hext := continuousOn_extPhi hR hG_cont
    have hslice : ContinuousOn (fun x => if ‖x‖ ≤ R then 0 else phi R x *
        (2 * (psi t) ^ 2 * phiFDeriv R x (coordVec (m + 1) i) * u x t *
          spatialGrad u x t (coordVec (m + 1) i) +
        phi R x * (psi t) ^ 2 * (spatialGrad u x t (coordVec (m + 1) i)) ^ 2 +
        phi R x * (psi t) ^ 2 * u x t *
          fderiv ℝ (fun y => spatialGrad u y t (coordVec (m + 1) i)) x (coordVec (m + 1) i))) Set.univ := by
      refine (hext.comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
        fun x _ => ⟨trivial, ht⟩).congr fun x _ => rfl
    rw [continuousOn_univ] at hslice
    refine hslice.congr fun x => ?_
    dsimp only [spatialFluxDeriv, eta]
    split_ifs <;> ring
  have hpi_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => π.symm p) := by
    refine continuous_pi fun k => ?_
    have h1 : Continuous (fun p : ℝ × (Fin m → ℝ) => (π.symm p) i) := by
      simpa [π] using continuous_fst
    have h2 : ∀ j : Fin m, Continuous (fun p : ℝ × (Fin m → ℝ) => (π.symm p) (i.succAbove j)) :=
      fun j => by
        have hc : Continuous (fun p : ℝ × (Fin m → ℝ) => p.2 j) :=
          (continuous_apply j).comp continuous_snd
        simpa [π] using hc
    exact Fin.succAboveCases i h1 h2 k
  have hcomp_cont : Continuous (fun p : ℝ × (Fin m → ℝ) =>
      spatialFluxDeriv R u i t (WithLp.toLp 2 (π.symm p))) :=
    hdfd_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp hpi_cont)
  have h_vol_prod_m : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume := rfl
  have h_int : IntegrableOn (fun p : ℝ × (Fin m → ℝ) =>
      spatialFluxDeriv R u i t (WithLp.toLp 2 (π.symm p)))
      (Set.Icc (-4 * R) (4 * R) ×ˢ box m R) (volume.prod volume) :=
    hcomp_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_box m R))
  rw [h_vol_prod_m, setIntegral_prod _ h_int]
  have h_int_swap : Integrable
      (Function.uncurry (fun s (z : Fin m → ℝ) =>
        spatialFluxDeriv R u i t (WithLp.toLp 2 (π.symm (s, z)))))
      ((volume.restrict (Set.Icc (-4 * R) (4 * R))).prod (volume.restrict (box m R))) := by
    rw [Measure.prod_restrict]
    exact h_int.integrable
  rw [integral_integral_swap h_int_swap]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -4 * R ≤ 4 * R)]
  let x₀ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (π.symm (0, z))
  have hline : ∀ r : ℝ, WithLp.toLp 2 (π.symm (r, z)) = x₀ + r • coordVec (m + 1) i := by
    intro r
    ext k
    have h1 : (WithLp.toLp 2 (π.symm (r, z))).ofLp i = (x₀ + r • coordVec (m + 1) i).ofLp i := by
      simp [x₀, π, coordVec_ofLp]
    have h2 : ∀ j : Fin m, (WithLp.toLp 2 (π.symm (r, z))).ofLp (i.succAbove j) =
        (x₀ + r • coordVec (m + 1) i).ofLp (i.succAbove j) := fun j => by
      simp [x₀, π, coordVec_ofLp, Fin.succAbove_ne]
    exact Fin.succAboveCases i h1 h2 k
  simp_rw [hline]
  have hd : ∀ r : ℝ,
      HasDerivAt (fun s => spatialFlux R u i t (x₀ + s • coordVec (m + 1) i))
        (spatialFluxDeriv R u i t (x₀ + r • coordVec (m + 1) i)) r :=
    fun r => hasDerivAt_spatialFlux hR hu i ht x₀ r
  have hint : IntervalIntegrable (fun r => spatialFluxDeriv R u i t (x₀ + r • coordVec (m + 1) i))
      volume (-4 * R) (4 * R) :=
    (hdfd_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r) hint]
  have hzero_end : ∀ r : ℝ, |r| = 4 * R → spatialFlux R u i t (x₀ + r • coordVec (m + 1) i) = 0 := by
    intro r hr
    have hnorm : 4 * R ≤ ‖x₀ + r • coordVec (m + 1) i‖ := by
      have hsq1 : (4 * R) ^ 2 ≤ ((x₀ + r • coordVec (m + 1) i).ofLp i) ^ 2 := by
        have hi : (x₀ + r • coordVec (m + 1) i).ofLp i = r := by simp [x₀, π, coordVec_ofLp]
        rw [hi, ← sq_abs r, hr]
      have hsq2 : ((x₀ + r • coordVec (m + 1) i).ofLp i) ^ 2 ≤ ‖x₀ + r • coordVec (m + 1) i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun k => ‖(x₀ + r • coordVec (m + 1) i).ofLp k‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (x₀ + r • coordVec (m + 1) i)]
    dsimp only [spatialFlux]
    split_ifs
    · rfl
    · simp [eta, phi_eq_zero_of_four_le hR hnorm]
  rw [hzero_end (4 * R) (by rw [abs_of_pos (by positivity)]),
    hzero_end (-4 * R) (by rw [show (-4 * R : ℝ) = -(4 * R) by ring, abs_neg, abs_of_pos (by positivity)]),
    sub_self]

private noncomputable def timeEnergy {n : ℕ} (R : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  if ‖x‖ ≤ R then 0 else
    (eta R x t) ^ 2 * u x t * timeDeriv u x t + eta R x t * (phi R x * psiDeriv t) * (u x t) ^ 2

private lemma integral_timeEnergy_le_zero {n : ℕ} {R : ℝ} (_hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u)
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ t in Set.Icc (0 : ℝ) 1, timeEnergy R u x t ≤ 0 := by
  by_cases hx : ‖x‖ ≤ R
  · have hzero : ∀ t, timeEnergy R u x t = 0 := fun t => if_pos hx
    simp [hzero]
  · have hgt : R < ‖x‖ := lt_of_not_ge hx
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcont_u : ContinuousOn (u x) (Set.Icc 0 1) :=
      hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by simpa using hgt, ht⟩)
    have hcont_eta : Continuous (fun t => eta R x t) := continuous_const.mul continuous_psi
    have ⟨ht_cont, _, _, _, _⟩ := continuousOn_derivs hu
    have hcont_te : ContinuousOn (fun t => timeEnergy R u x t) (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t => (eta R x t) ^ 2 * u x t * timeDeriv u x t +
          eta R x t * (phi R x * psiDeriv t) * (u x t) ^ 2) (Set.Icc 0 1) :=
        (((hcont_eta.continuousOn.pow 2).mul hcont_u).mul
          (ht_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by simpa using hgt, ht⟩))).add
          (((hcont_eta.continuousOn).mul (continuousOn_const.mul continuous_psiDeriv.continuousOn)).mul (hcont_u.pow 2))
      exact h1.congr fun t _ => by simp [timeEnergy, hx]
    have hcont_anti : ContinuousOn (fun t => (1 / 2 : ℝ) * (eta R x t) ^ 2 * (u x t) ^ 2) (Set.Icc 0 1) :=
      (continuousOn_const.mul (hcont_eta.continuousOn.pow 2)).mul (hcont_u.pow 2)
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => (1 / 2 : ℝ) * (eta R x s) ^ 2 * (u x s) ^ 2) (timeEnergy R u x t) t := by
      intro t ht
      have he : HasDerivAt (fun s => eta R x s) (phi R x * psiDeriv t) t := by
        simpa [eta] using (hasDerivAt_psi t).const_mul (phi R x)
      have he2 : HasDerivAt (fun s => (eta R x s) ^ 2) (2 * eta R x t * (phi R x * psiDeriv t)) t :=
        (he.pow 2).congr_deriv (by ring)
      have hu2 : HasDerivAt (fun s => (u x s) ^ 2) (2 * u x t * timeDeriv u x t) t :=
        ((hasDerivAt_u_time hu hgt ht).pow 2).congr_deriv (by ring)
      have hprod := (he2.const_mul (1 / 2 : ℝ)).mul hu2
      refine hprod.congr_deriv ?_
      dsimp only [timeEnergy]
      rw [if_neg hx]
      ring
    have hint : IntervalIntegrable (timeEnergy R u x) volume 0 1 :=
      hcont_te.intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_anti hderiv hint]
    have h1 : eta R x 1 = 0 := by simp [eta, psi_eq_zero_of_one_le le_rfl]
    rw [h1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_sub,
      Left.neg_nonpos_iff]
    positivity

end SpatialTimeIBP

end OMA.S_mo_148723

open OMA.S_mo_148723 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_148723.main := by
  intro n R hR C₀ hC₀
  have h_vol_prod : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) = volume.prod volume := rfl
  let K : ℝ := C₀ + C₀ ^ 2 + 3 + 4 * (8 / R) ^ 2
  have hK : 0 ≤ K := by positivity
  let C' : ℝ := Real.sqrt ((2 + 4 * K) * (MeasureTheory.volume (cube n R)).toReal + 1)
  have hC' : 0 < C' := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C', hC', fun u hu hineq => ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := annulus n (2 * R) (3 * R) ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  let T : Set (EuclideanSpace ℝ (Fin n) × ℝ) := annulus n R (4 * R) ×ˢ Set.Icc (0 : ℝ) 1
  set M := MeasureTheory.eLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2) ⊤
    (MeasureTheory.volume.restrict T)
  by_cases hMtop : M = ⊤
  · rw [hMtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC').ne']
    exact le_top
  · set m : ℝ := M.toReal
    have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
    have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMtop).symm
    have h_ae_u : ∀ᵐ p ∂(MeasureTheory.volume.restrict T), |u p.1 p.2| ≤ m := by
      have hae := MeasureTheory.ae_le_eLpNormEssSup (μ := MeasureTheory.volume.restrict T)
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      rw [← MeasureTheory.eLpNorm_exponent_top] at hae
      filter_upwards [hae] with p hp
      have h1 : ‖u p.1 p.2‖ₑ ≤ ENNReal.ofReal m := hp.trans_eq hM_eq
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hm_nonneg] at h1
      simpa [Real.norm_eq_abs] using h1
    have h_pt_open : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
        R < ‖p.1‖ → ‖p.1‖ < 4 * R → p.2 ∈ Set.Ioo (0 : ℝ) 1 → |u p.1 p.2| ≤ m := by
      intro p hp1 hp2 hp3
      by_contra hgt
      push Not at hgt
      let T₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        {x : EuclideanSpace ℝ (Fin n) | R < ‖x‖ ∧ ‖x‖ < 4 * R} ×ˢ Set.Ioo (0 : ℝ) 1
      have hT₀_open : IsOpen T₀ :=
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).prod isOpen_Ioo
      have hT₀_sub : T₀ ⊆ T := by
        intro q hq
        exact ⟨⟨hq.1.1, hq.1.2.le⟩, Set.Ioo_subset_Icc_self hq.2⟩
      have hp_T₀ : p ∈ T₀ := ⟨⟨hp1, hp2⟩, hp3⟩
      have hu_cont : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => |u q.1 q.2|) p :=
        (hu.continuousOn.continuousAt (Filter.mem_of_superset (hT₀_open.mem_nhds hp_T₀) fun q hq =>
          ⟨by simpa using hq.1.1, Set.Ioo_subset_Icc_self hq.2⟩)).abs
      rw [Metric.continuousAt_iff] at hu_cont
      obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hu_cont ((|u p.1 p.2| - m) / 2) (by linarith)
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hT₀_open p hp_T₀
      let δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hball_sub : Metric.ball p.1 (δ / 2) ×ˢ Metric.ball p.2 (δ / 2) ⊆ T := by
        intro q hq
        apply hT₀_sub
        apply hδ₂_sub
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (by simpa using hq.1) (by linarith [min_le_right δ₁ δ₂]),
          lt_of_lt_of_le (by simpa using hq.2) (by linarith [min_le_right δ₁ δ₂])⟩
      have hpos : 0 < (MeasureTheory.volume.restrict T)
          (Metric.ball p.1 (δ / 2) ×ˢ Metric.ball p.2 (δ / 2)) := by
        rw [MeasureTheory.Measure.restrict_apply
          ((Metric.isOpen_ball (x := p.1) (ε := δ / 2)).prod
            (Metric.isOpen_ball (x := p.2) (ε := δ / 2))).measurableSet,
          Set.inter_eq_self_of_subset_left hball_sub, h_vol_prod,
          MeasureTheory.Measure.prod_prod]
        exact ENNReal.mul_pos (Metric.measure_ball_pos _ p.1 (by positivity)).ne'
          (Metric.measure_ball_pos _ p.2 (by positivity)).ne'
      have h_all_gt : ∀ q ∈ Metric.ball p.1 (δ / 2) ×ˢ Metric.ball p.2 (δ / 2), m < |u q.1 q.2| := by
        intro q hq
        have hdist : dist q p < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_lt_of_le (by simpa using hq.1) (by linarith [min_le_left δ₁ δ₂]),
            lt_of_lt_of_le (by simpa using hq.2) (by linarith [min_le_left δ₁ δ₂])⟩
        have hdiff := hδ₁_lt hdist
        rw [Real.dist_eq] at hdiff
        linarith [(abs_lt.mp hdiff).1]
      have hnull : (MeasureTheory.volume.restrict T)
          (Metric.ball p.1 (δ / 2) ×ˢ Metric.ball p.2 (δ / 2)) = 0 := by
        refine MeasureTheory.measure_mono_null (fun q hq => ?_) h_ae_u
        exact not_le.mpr (h_all_gt q hq)
      exact hpos.ne' hnull
    have h_pt : ∀ x t, R < ‖x‖ → ‖x‖ < 4 * R → t ∈ Set.Icc (0 : ℝ) 1 → |u x t| ≤ m := by
      intro x t hx1 hx2 ht
      let seq : ℕ → ℝ := fun k => (1 - 1 / ((k : ℝ) + 2)) * t + (1 / ((k : ℝ) + 2)) * (1 / 2)
      have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Ioo (0 : ℝ) 1 := fun k => by
        have hk : 0 < (k : ℝ) + 2 := by positivity
        have h1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk]; linarith
        have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        dsimp only [seq]
        refine ⟨?_, ?_⟩
        · nlinarith only [ht.1, hpos, h1]
        · nlinarith only [ht.2, hpos, h1]
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t) := by
        have hzero : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul
          (tendsto_const_nhds (x := t))).add (hzero.mul (tendsto_const_nhds (x := (1 / 2 : ℝ))))
        simpa [seq] using hlim
      have hcont_t : ContinuousWithinAt (fun s => |u x s|) (Set.Icc (0 : ℝ) 1) t :=
        (hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun s hs => ⟨by simpa using hx1, hs⟩) t ht).abs
      exact le_of_tendsto (hcont_t.tendsto.comp
        (Filter.tendsto_inf.mpr ⟨hseq_tend, Filter.tendsto_principal.mpr
          (Filter.Eventually.of_forall fun k => Set.Ioo_subset_Icc_self (hseq_mem k))⟩))
        (Filter.Eventually.of_forall fun k => h_pt_open (x, seq k) hx1 hx2 (hseq_mem k))
    have ⟨ht_cont, hg_cont, hgn_cont, hp2_cont, hlap_cont⟩ := continuousOn_derivs hu
    let lhsFn : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p => if ‖p.1‖ ≤ R then 0 else (eta R p.1 p.2) ^ 2 * ‖spatialGrad u p.1 p.2‖ ^ 2
    let rhsSumFn : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p => if ‖p.1‖ ≤ R then 0 else
        (eta R p.1 p.2) ^ 2 * u p.1 p.2 * (timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2) +
        eta R p.1 p.2 * (phi R p.1 * psiDeriv p.2) * (u p.1 p.2) ^ 2 +
        2 * eta R p.1 p.2 * u p.1 p.2 *
          (∑ i : Fin n, (phiFDeriv R p.1 (coordVec n i) * psi p.2) * spatialGrad u p.1 p.2 (coordVec n i))
    have hlhs_cont : ContinuousOn lhsFn (cube n R ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hG : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          phi R p.1 * (psi p.2) ^ 2 * ‖spatialGrad u p.1 p.2‖ ^ 2)
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
        (((continuous_phi R).comp continuous_fst).continuousOn.mul
          ((continuous_psi.comp continuous_snd).continuousOn.pow 2)).mul (hgn_cont.pow 2)
      refine ((continuousOn_extPhi hR hG).mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).congr fun p _ => ?_
      dsimp only [lhsFn, eta]; split_ifs <;> ring
    have hrhs_cont : ContinuousOn rhsSumFn (cube n R ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hphi_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => phi R p.1)
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
        ((continuous_phi R).comp continuous_fst).continuousOn
      have hpsi_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => psi p.2)
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
        (continuous_psi.comp continuous_snd).continuousOn
      have hpsid_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => psiDeriv p.2)
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
        (continuous_psiDeriv.comp continuous_snd).continuousOn
      have hG : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          phi R p.1 * (psi p.2) ^ 2 * u p.1 p.2 * (timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2) +
          (psi p.2 * (phi R p.1 * psiDeriv p.2) * (u p.1 p.2) ^ 2) +
          2 * psi p.2 * u p.1 p.2 *
            (∑ i : Fin n, (phiFDeriv R p.1 (coordVec n i) * psi p.2) * spatialGrad u p.1 p.2 (coordVec n i)))
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hpf : ∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            phiFDeriv R p.1 (coordVec n i))
            ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) := fun i =>
          (((continuous_phiFDeriv R).comp continuous_fst).clm_apply continuous_const).continuousOn
        exact ((((hphi_cont.mul (hpsi_cont.pow 2)).mul hu.continuousOn).mul (ht_cont.add hlap_cont)).add
          (((hpsi_cont.mul (hphi_cont.mul hpsid_cont)).mul (hu.continuousOn.pow 2)))).add
          ((((continuousOn_const.mul hpsi_cont).mul hu.continuousOn).mul
            (continuousOn_finsetSum _ fun i _ => ((hpf i).mul hpsi_cont).mul (hg_cont i))))
      refine ((continuousOn_extPhi hR hG).mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).congr fun p _ => ?_
      dsimp only [rhsSumFn, eta]; split_ifs <;> ring
    have hint_lhs : IntegrableOn lhsFn (cube n R ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      hlhs_cont.integrableOn_compact ((isCompact_cube n R).prod isCompact_Icc)
    have hint_rhs : IntegrableOn rhsSumFn (cube n R ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      hrhs_cont.integrableOn_compact ((isCompact_cube n R).prod isCompact_Icc)
    have h_int_sum : IntegrableOn (fun p => lhsFn p + rhsSumFn p) (cube n R ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      hint_lhs.add hint_rhs
    have hint_comb : ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (lhsFn p + rhsSumFn p) ≤ 0 := by
      have h_time_int : ∀ x ∈ cube n R, ∫ t in Set.Icc (0 : ℝ) 1, timeEnergy R u x t ≤ 0 :=
        fun x _ => integral_timeEnergy_le_zero hR hu x
      have hte_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeEnergy R u p.1 p.2)
          (cube n R ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hphi_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => phi R p.1)
            ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
          ((continuous_phi R).comp continuous_fst).continuousOn
        have hpsi_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => psi p.2)
            ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
          (continuous_psi.comp continuous_snd).continuousOn
        have hpsid_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => psiDeriv p.2)
            ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
          (continuous_psiDeriv.comp continuous_snd).continuousOn
        have hG : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            phi R p.1 * (psi p.2) ^ 2 * u p.1 p.2 * timeDeriv u p.1 p.2 +
            psi p.2 * (phi R p.1 * psiDeriv p.2) * (u p.1 p.2) ^ 2)
            ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
          ((((hphi_cont.mul (hpsi_cont.pow 2)).mul hu.continuousOn).mul ht_cont).add
            ((hpsi_cont.mul (hphi_cont.mul hpsid_cont)).mul (hu.continuousOn.pow 2)))
        refine ((continuousOn_extPhi hR hG).mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).congr fun p _ => ?_
        dsimp only [timeEnergy, eta]; split_ifs <;> ring
      have h_te_integrable : IntegrableOn (fun p => timeEnergy R u p.1 p.2)
          (cube n R ×ˢ Set.Icc (0 : ℝ) 1) volume :=
        hte_cont.integrableOn_compact ((isCompact_cube n R).prod isCompact_Icc)
      have h_te_integrable_prod : IntegrableOn (fun p => timeEnergy R u p.1 p.2)
          (cube n R ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) := by
        rwa [← h_vol_prod]
      have h_time_total : ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, timeEnergy R u p.1 p.2 ≤ 0 := by
        rw [h_vol_prod, MeasureTheory.setIntegral_prod _ h_te_integrable_prod]
        exact MeasureTheory.setIntegral_nonpos (isCompact_cube n R).measurableSet h_time_int
      have h_space_total : ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (lhsFn p + rhsSumFn p - timeEnergy R u p.1 p.2) = 0 := by
        have h_diff_int : IntegrableOn (fun p => lhsFn p + rhsSumFn p - timeEnergy R u p.1 p.2)
            (cube n R ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) := by
          rw [← h_vol_prod]
          exact h_int_sum.sub h_te_integrable
        rw [h_vol_prod, MeasureTheory.setIntegral_prod _ h_diff_int]
        have h_swap : Integrable
            (Function.uncurry (fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) =>
              lhsFn (x, t) + rhsSumFn (x, t) - timeEnergy R u x t))
            ((volume.restrict (cube n R)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
          rw [MeasureTheory.Measure.prod_restrict]
          exact h_diff_int.integrable
        rw [MeasureTheory.integral_integral_swap h_swap]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        cases n with
        | zero =>
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
          dsimp only [lhsFn, rhsSumFn, timeEnergy]
          split_ifs
          · ring
          · simp [spatialLaplacian]
        | succ d =>
          have h_eq_sum : ∀ x, lhsFn (x, t) + rhsSumFn (x, t) - timeEnergy R u x t =
              ∑ i : Fin (d + 1), spatialFluxDeriv R u i t x := by
            intro x
            dsimp only [lhsFn, rhsSumFn, timeEnergy, spatialFluxDeriv]
            split_ifs with hx
            · simp
            · have hgn := grad_norm_sq_eq_sum (spatialGrad u x t)
              have hlap : spatialLaplacian u x t =
                  ∑ i : Fin (d + 1), fderiv ℝ (fun y => spatialGrad u y t (coordVec (d + 1) i)) x (coordVec (d + 1) i) := rfl
              rw [hgn, hlap, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
              have h_rearr : ∀ a b s1 s2 s3 : ℝ,
                  (s1 + ((a + s2 + b) + s3)) - (a + b) = s1 + s2 + s3 := fun _ _ _ _ _ => by ring
              rw [h_rearr, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
          simp_rw [h_eq_sum]
          have h_each_int : ∀ i ∈ Finset.univ, IntegrableOn (spatialFluxDeriv R u i t) (cube (d + 1) R) volume := by
            intro i _
            have hslice : ContinuousOn (spatialFluxDeriv R u i t) (cube (d + 1) R) := by
              -- directly from continuousOn_derivs + continuousOn_extPhi
              have hphi_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => phi R p.1)
                  ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
                ((continuous_phi R).comp continuous_fst).continuousOn
              have hpf_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
                  phiFDeriv R p.1 (coordVec (d + 1) i))
                  ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
                (((continuous_phiFDeriv R).comp continuous_fst).clm_apply continuous_const).continuousOn
              have hG : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
                  2 * (psi t) ^ 2 * phiFDeriv R p.1 (coordVec (d + 1) i) * u p.1 p.2 *
                    spatialGrad u p.1 p.2 (coordVec (d + 1) i) +
                  phi R p.1 * (psi t) ^ 2 * (spatialGrad u p.1 p.2 (coordVec (d + 1) i)) ^ 2 +
                  phi R p.1 * (psi t) ^ 2 * u p.1 p.2 *
                    fderiv ℝ (fun y => spatialGrad u y p.2 (coordVec (d + 1) i)) p.1 (coordVec (d + 1) i))
                  ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) :=
                (((((continuousOn_const.mul continuousOn_const).mul hpf_cont).mul hu.continuousOn).mul (hg_cont i)).add
                  (((hphi_cont.mul continuousOn_const).mul ((hg_cont i).pow 2)))).add
                  ((((hphi_cont.mul continuousOn_const).mul hu.continuousOn).mul (hp2_cont i)))
              refine ((continuousOn_extPhi hR hG).comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
                fun x _ => ⟨trivial, ht⟩).congr fun x _ => ?_
              dsimp only [spatialFluxDeriv, eta, Function.comp_apply, id_eq]; split_ifs <;> ring
            exact hslice.integrableOn_compact (isCompact_cube (d + 1) R)
          rw [MeasureTheory.integral_finsetSum _ h_each_int]
          exact Finset.sum_eq_zero fun i _ => integral_cube_spatialFluxDeriv_eq_zero hR hu i ht
      have h_split : ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (lhsFn p + rhsSumFn p - timeEnergy R u p.1 p.2) =
          (∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (lhsFn p + rhsSumFn p)) -
          (∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, timeEnergy R u p.1 p.2) :=
        MeasureTheory.integral_sub h_int_sum h_te_integrable
      linarith only [h_time_total, h_space_total, h_split]
    have h_pt_young : ∀ p ∈ cube n R ×ˢ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) * lhsFn p ≤ K * m ^ 2 + (lhsFn p + rhsSumFn p) := by
      intro p hp
      dsimp only [lhsFn, rhsSumFn]
      by_cases hx1 : ‖p.1‖ ≤ R
      · simp [hx1]; positivity
      · have hgt : R < ‖p.1‖ := lt_of_not_ge hx1
        rw [if_neg hx1, if_neg hx1]
        by_cases hx4 : 4 * R ≤ ‖p.1‖
        · have hphi0 : phi R p.1 = 0 := phi_eq_zero_of_four_le hR hx4
          have hpf0 : phiFDeriv R p.1 = 0 := by
            have h15 : 15 * R ^ 2 < ‖p.1‖ ^ 2 := by nlinarith only [hR, hx4]
            have hU : chi R =ᶠ[nhds (‖p.1‖ ^ 2)] fun _ => 0 :=
              Filter.eventually_of_mem (Ioi_mem_nhds h15) fun y hy =>
                chi_eq_zero_right hR (Set.mem_Ioi.mp hy).le
            have hχ : chiDeriv R (‖p.1‖ ^ 2) = 0 :=
              ((hasDerivAt_chi R (‖p.1‖ ^ 2)).congr_of_eventuallyEq hU.symm).unique
                (hasDerivAt_const (‖p.1‖ ^ 2) 0)
            simp [phiFDeriv, hχ]
          simp [eta, hphi0, hpf0]; positivity
        · have hlt4 : ‖p.1‖ < 4 * R := lt_of_not_ge hx4
          have hu_le : |u p.1 p.2| ≤ m := h_pt p.1 p.2 hgt hlt4 hp.2
          have hu_sq : (u p.1 p.2) ^ 2 ≤ m ^ 2 := by
            rw [← sq_abs (u p.1 p.2)]
            nlinarith only [abs_nonneg (u p.1 p.2), hm_nonneg, hu_le]
          set e := eta R p.1 p.2
          have he0 : 0 ≤ e := mul_nonneg (chi_nonneg _ _) (psi_nonneg _)
          have he1 : e ≤ 1 := mul_le_one₀ (chi_le_one _ _) (psi_nonneg _) (psi_le_one _)
          have hphi0 : 0 ≤ phi R p.1 := chi_nonneg _ _
          have hphi1 : phi R p.1 ≤ 1 := chi_le_one _ _
          have hpsi_abs : |psi p.2| ≤ 1 := by
            rw [abs_of_nonneg (psi_nonneg _)]; exact psi_le_one _
          have hpsid_abs : |psiDeriv p.2| ≤ 3 := abs_psiDeriv_le _
          have hineq_p := hineq p.1 p.2 hgt hp.2
          set G := ‖spatialGrad u p.1 p.2‖
          have hG0 : 0 ≤ G := norm_nonneg _
          have hterm1 : -(e ^ 2 * u p.1 p.2 * (timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2)) ≤
              (C₀ + C₀ ^ 2) * m ^ 2 + (1 / 4 : ℝ) * (e ^ 2 * G ^ 2) := by
            have h1 : -(e ^ 2 * u p.1 p.2 * (timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2)) ≤
                e ^ 2 * |u p.1 p.2| * |timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2| := by
              calc -(e ^ 2 * u p.1 p.2 * (timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2))
                  ≤ |e ^ 2 * u p.1 p.2 * (timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2)| := neg_le_abs _
                _ = e ^ 2 * |u p.1 p.2| * |timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg e)]
            have h2 : e ^ 2 * |u p.1 p.2| * |timeDeriv u p.1 p.2 + spatialLaplacian u p.1 p.2| ≤
                e ^ 2 * |u p.1 p.2| * (C₀ * (|u p.1 p.2| + G)) := by gcongr
            have h3 : e ^ 2 * |u p.1 p.2| * (C₀ * (|u p.1 p.2| + G)) =
                C₀ * (e ^ 2 * |u p.1 p.2| ^ 2) + e ^ 2 * (C₀ * |u p.1 p.2|) * G := by ring
            have h4 : e ^ 2 * (C₀ * |u p.1 p.2|) * G ≤
                (1 / 4 : ℝ) * (e ^ 2 * G ^ 2) + C₀ ^ 2 * (e ^ 2 * |u p.1 p.2| ^ 2) := by
              nlinarith only [sq_nonneg ((e * G) / 2 - C₀ * e * |u p.1 p.2|)]
            have h5 : e ^ 2 * |u p.1 p.2| ^ 2 ≤ m ^ 2 := by
              have he2 : e ^ 2 ≤ 1 := by nlinarith only [he0, he1]
              have hu2_abs : |u p.1 p.2| ^ 2 ≤ m ^ 2 := by rw [sq_abs]; exact hu_sq
              calc e ^ 2 * |u p.1 p.2| ^ 2 ≤ 1 * m ^ 2 :=
                    mul_le_mul he2 hu2_abs (sq_nonneg _) zero_le_one
                _ = m ^ 2 := one_mul _
            have h5a : C₀ * (e ^ 2 * |u p.1 p.2| ^ 2) ≤ C₀ * m ^ 2 := mul_le_mul_of_nonneg_left h5 hC₀
            have h5b : C₀ ^ 2 * (e ^ 2 * |u p.1 p.2| ^ 2) ≤ C₀ ^ 2 * m ^ 2 :=
              mul_le_mul_of_nonneg_left h5 (sq_nonneg C₀)
            linarith only [h1, h2, h3, h4, h5a, h5b]
          have hterm2 : -(e * (phi R p.1 * psiDeriv p.2) * (u p.1 p.2) ^ 2) ≤ 3 * m ^ 2 := by
            have h1 : -(e * (phi R p.1 * psiDeriv p.2) * (u p.1 p.2) ^ 2) ≤
                e * phi R p.1 * |psiDeriv p.2| * (u p.1 p.2) ^ 2 := by
              have hle := le_abs_self (-(e * (phi R p.1 * psiDeriv p.2) * (u p.1 p.2) ^ 2))
              rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg he0, abs_of_nonneg hphi0,
                abs_of_nonneg (sq_nonneg (u p.1 p.2))] at hle
              linarith only [hle]
            calc -(e * (phi R p.1 * psiDeriv p.2) * (u p.1 p.2) ^ 2)
                ≤ e * phi R p.1 * |psiDeriv p.2| * (u p.1 p.2) ^ 2 := h1
              _ ≤ 1 * 1 * 3 * m ^ 2 := by gcongr
              _ = 3 * m ^ 2 := by ring
          have hterm3 : -(2 * e * u p.1 p.2 *
              ∑ i : Fin n, (phiFDeriv R p.1 (coordVec n i) * psi p.2) * spatialGrad u p.1 p.2 (coordVec n i)) ≤
              4 * (8 / R) ^ 2 * m ^ 2 + (1 / 4 : ℝ) * (e ^ 2 * G ^ 2) := by
            have hcs_sq : (∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i)) ^ 2 ≤
                (8 / R * G) ^ 2 := by
              have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun i => phiFDeriv R p.1 (coordVec n i)) (fun i => spatialGrad u p.1 p.2 (coordVec n i))
              rw [← grad_norm_sq_eq_sum (phiFDeriv R p.1), ← grad_norm_sq_eq_sum (spatialGrad u p.1 p.2)] at h1
              have hpf : ‖phiFDeriv R p.1‖ ^ 2 ≤ (8 / R) ^ 2 := by
                have hpf_le := phiFDeriv_norm_le hR p.1
                exact sq_le_sq' (by linarith only [norm_nonneg (phiFDeriv R p.1), hpf_le, hR]) hpf_le
              calc (∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i)) ^ 2
                  ≤ ‖phiFDeriv R p.1‖ ^ 2 * G ^ 2 := h1
                _ ≤ (8 / R) ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right hpf (sq_nonneg G)
                _ = (8 / R * G) ^ 2 := by ring
            have hcs : |∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i)| ≤
                8 / R * G :=
              abs_le.mpr (abs_le_of_sq_le_sq' hcs_sq (by positivity))
            have hsum_eq : ∑ i : Fin n, (phiFDeriv R p.1 (coordVec n i) * psi p.2) * spatialGrad u p.1 p.2 (coordVec n i) =
                psi p.2 * ∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsum_eq]
            have h1 : -(2 * e * u p.1 p.2 * (psi p.2 *
                ∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i))) ≤
                2 * e * |u p.1 p.2| * (8 / R * G) := by
              have hle := le_abs_self (-(2 * e * u p.1 p.2 * (psi p.2 *
                  ∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i))))
              rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
                abs_of_nonneg he0] at hle
              calc -(2 * e * u p.1 p.2 * (psi p.2 *
                    ∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i)))
                  ≤ 2 * e * |u p.1 p.2| * (|psi p.2| *
                      |∑ i : Fin n, phiFDeriv R p.1 (coordVec n i) * spatialGrad u p.1 p.2 (coordVec n i)|) := hle
                _ ≤ 2 * e * |u p.1 p.2| * (1 * (8 / R * G)) := by gcongr
                _ = 2 * e * |u p.1 p.2| * (8 / R * G) := by ring
            have h2 : 2 * e * |u p.1 p.2| * (8 / R * G) ≤
                4 * (8 / R) ^ 2 * |u p.1 p.2| ^ 2 + (1 / 4 : ℝ) * (e ^ 2 * G ^ 2) := by
              nlinarith only [sq_nonneg ((e * G) / 2 - 2 * (8 / R) * |u p.1 p.2|)]
            have h3 : 4 * (8 / R) ^ 2 * |u p.1 p.2| ^ 2 ≤ 4 * (8 / R) ^ 2 * m ^ 2 := by
              rw [sq_abs]
              exact mul_le_mul_of_nonneg_left hu_sq (by positivity)
            linarith only [h1, h2, h3]
          have hK_eq : K * m ^ 2 = (C₀ + C₀ ^ 2) * m ^ 2 + 3 * m ^ 2 + 4 * (8 / R) ^ 2 * m ^ 2 := by
            dsimp only [K]; ring
          linarith only [hterm1, hterm2, hterm3, hK_eq]
    have hint_half_lhs : ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) * lhsFn p ≤
        (K * m ^ 2) * (MeasureTheory.volume (cube n R)).toReal := by
      have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) × ℝ => K * m ^ 2)
          (cube n R ×ˢ Set.Icc (0 : ℝ) 1) volume :=
        continuousOn_const.integrableOn_compact ((isCompact_cube n R).prod isCompact_Icc)
      have hint_sum := hint_const.add h_int_sum
      have h_mono := MeasureTheory.setIntegral_mono_on (hint_lhs.const_mul (1 / 2)) hint_sum
        ((isCompact_cube n R).prod isCompact_Icc).measurableSet h_pt_young
      simp only [Pi.add_apply] at h_mono
      have h_split_const : ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (K * m ^ 2 + (lhsFn p + rhsSumFn p)) =
          (∫ _ in cube n R ×ˢ Set.Icc (0 : ℝ) 1, K * m ^ 2) +
          (∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (lhsFn p + rhsSumFn p)) :=
        MeasureTheory.integral_add hint_const h_int_sum
      have hvol : (∫ _ in cube n R ×ˢ Set.Icc (0 : ℝ) 1, K * m ^ 2) =
          (K * m ^ 2) * (MeasureTheory.volume (cube n R)).toReal := by
        rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul, mul_comm]
        congr 1
        rw [h_vol_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
          sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, mul_one]
      linarith only [h_mono, h_split_const, hvol, hint_comb]
    have hgrad_S : ∫ p in S, ‖spatialGrad u p.1 p.2‖ ^ 2 ≤
        2 * K * (MeasureTheory.volume (cube n R)).toReal * m ^ 2 := by
      have hS_sub : S ⊆ cube n R ×ˢ Set.Icc (0 : ℝ) 1 := by
        intro p hp
        exact ⟨annulus_subset_cube hR (by linarith) hp.1, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
      have hS_meas' : MeasurableSet S :=
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet).prod measurableSet_Icc
      have h_eq_S : ∀ p ∈ S, ‖spatialGrad u p.1 p.2‖ ^ 2 = lhsFn p := by
        intro p hp
        have hxgt : R < ‖p.1‖ := by linarith [hp.1.1]
        have heta1 : eta R p.1 p.2 = 1 := by
          unfold eta phi
          rw [chi_eq_one_mid hR (by nlinarith [hp.1.1]) (by nlinarith [hp.1.2]),
            psi_eq_one_of_le_half hp.2.2, mul_one]
        dsimp only [lhsFn]
        rw [if_neg (not_le.mpr hxgt), heta1, one_pow, one_mul]
      have h_int_S : ∫ p in S, ‖spatialGrad u p.1 p.2‖ ^ 2 = ∫ p in S, lhsFn p :=
        MeasureTheory.setIntegral_congr_fun hS_meas' h_eq_S
      have h_le_cube : ∫ p in S, lhsFn p ≤ ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, lhsFn p := by
        refine MeasureTheory.setIntegral_mono_set hint_lhs ?_ hS_sub.eventuallyLE
        filter_upwards with p
        dsimp only [lhsFn]; split_ifs <;> positivity
      have h_int_half : ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) * lhsFn p =
          (1 / 2 : ℝ) * ∫ p in cube n R ×ˢ Set.Icc (0 : ℝ) 1, lhsFn p :=
        MeasureTheory.integral_const_mul _ _
      linarith only [h_int_S, h_le_cube, h_int_half, hint_half_lhs]
    have htotal_S : ∫ p in S, (|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖) ^ 2 ≤
        ((2 + 4 * K) * (MeasureTheory.volume (cube n R)).toReal) * m ^ 2 := by
      have hS_meas : MeasurableSet S :=
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet).prod measurableSet_Icc
      have hS_sub : S ⊆ cube n R ×ˢ Set.Icc (0 : ℝ) 1 := fun p hp =>
        ⟨annulus_subset_cube hR (by linarith) hp.1, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
      have hS_sub_U : S ⊆ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1 :=
        fun p hp => ⟨by simpa using (by linarith [hp.1.1] : R < ‖p.1‖), ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
      have h_int_tot : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          (|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖) ^ 2) S volume := by
        -- S ⊆ closedAnnulus × [0, 1/2] compact
        have hK_sub : S ⊆ {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2) :=
          fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
        have hK_comp : IsCompact ({x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := by
          have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} :=
            (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
          have h2 : {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ⊆ cube n R :=
            fun x hx => annulus_subset_cube (r₁ := R) (r₂ := 3 * R) hR (by linarith only [hR])
              ⟨by linarith only [hR, hx.1], hx.2⟩
          exact ((isCompact_cube n R).of_isClosed_subset h1 h2).prod isCompact_Icc
        have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            (|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖) ^ 2)
            ({x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :=
          ((hu.continuousOn.abs.add hgn_cont).pow 2).mono fun p hp =>
            Set.mem_prod.mpr ⟨by simpa using (by linarith [hp.1.1] : R < ‖p.1‖), ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
        exact (hcont.integrableOn_compact hK_comp).mono_set hK_sub
      have h_int_u2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (u p.1 p.2) ^ 2)
          S volume := by
        have hK_sub : S ⊆ {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2) :=
          fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
        have hK_comp : IsCompact ({x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := by
          have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} :=
            (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
          have h2 : {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ⊆ cube n R :=
            fun x hx => annulus_subset_cube (r₁ := R) (r₂ := 3 * R) hR (by linarith only [hR])
              ⟨by linarith only [hR, hx.1], hx.2⟩
          exact ((isCompact_cube n R).of_isClosed_subset h1 h2).prod isCompact_Icc
        exact ((hu.continuousOn.pow 2).mono fun p hp =>
          Set.mem_prod.mpr ⟨by simpa using (by linarith [hp.1.1] : R < ‖p.1‖),
            ⟨hp.2.1, by linarith [hp.2.2]⟩⟩).integrableOn_compact
          hK_comp |>.mono_set hK_sub
      have h_int_g2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ‖spatialGrad u p.1 p.2‖ ^ 2)
          S volume := by
        have heq_S : Set.EqOn (fun p => ‖spatialGrad u p.1 p.2‖ ^ 2) lhsFn S := fun p hp => by
          have hxgt : R < ‖p.1‖ := by linarith [hp.1.1]
          have heta1 : eta R p.1 p.2 = 1 := by
            unfold eta phi
            rw [chi_eq_one_mid hR (by nlinarith [hp.1.1]) (by nlinarith [hp.1.2]),
              psi_eq_one_of_le_half hp.2.2, mul_one]
          dsimp only [lhsFn]; rw [if_neg (not_le.mpr hxgt), heta1, one_pow, one_mul]
        exact (hint_lhs.mono_set hS_sub).congr_fun heq_S.symm hS_meas
      have h_mono := MeasureTheory.setIntegral_mono_on h_int_tot
        ((h_int_u2.const_mul 2).add (h_int_g2.const_mul 2)) hS_meas fun p _ => by
        dsimp only [Pi.add_apply]
        nlinarith only [sq_nonneg (|u p.1 p.2| - ‖spatialGrad u p.1 p.2‖), sq_abs (u p.1 p.2)]
      simp only [Pi.add_apply] at h_mono
      have h_u_S : ∫ p in S, (u p.1 p.2) ^ 2 ≤ (MeasureTheory.volume (cube n R)).toReal * m ^ 2 := by
        have h_int_m : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) × ℝ => m ^ 2)
            S volume :=
          (continuousOn_const.integrableOn_compact ((isCompact_cube n R).prod isCompact_Icc)).mono_set hS_sub
        have h1 := MeasureTheory.setIntegral_mono_on h_int_u2 h_int_m hS_meas fun p hp => by
          have hle := h_pt p.1 p.2 (by linarith [hp.1.1]) (by linarith [hp.1.2]) ⟨hp.2.1, by linarith [hp.2.2]⟩
          rw [← sq_abs (u p.1 p.2)]
          nlinarith only [abs_nonneg (u p.1 p.2), hm_nonneg, hle]
        have h2 : ∫ _ in S, m ^ 2 = (MeasureTheory.volume S).toReal * m ^ 2 := by
          rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul]
        have h3 : (MeasureTheory.volume S).toReal ≤ (MeasureTheory.volume (cube n R)).toReal := by
          have hle_m : MeasureTheory.volume S ≤ MeasureTheory.volume (cube n R ×ˢ Set.Icc (0 : ℝ) 1) :=
            MeasureTheory.measure_mono hS_sub
          have hfin_c : MeasureTheory.volume (cube n R ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ :=
            (((isCompact_cube n R).prod isCompact_Icc).measure_lt_top).ne
          have hto := ENNReal.toReal_mono hfin_c hle_m
          conv_rhs at hto =>
            rw [h_vol_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
              sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, mul_one]
          exact hto
        nlinarith only [sq_nonneg m, h1, h2, h3]
      rw [MeasureTheory.integral_add (h_int_u2.const_mul 2) (h_int_g2.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h_mono
      linarith only [h_mono, h_u_S, hgrad_S]
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), hM_eq,
      ← ENNReal.ofReal_mul hC'.le]
    have h_int_pos : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        (|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖) ^ 2) S volume := by
      have hK_sub : S ⊆ {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2) :=
        fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
      have hK_comp : IsCompact ({x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := by
        have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} :=
          (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
        have h2 : {x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ⊆ cube n R :=
          fun x hx => annulus_subset_cube (r₁ := R) (r₂ := 3 * R) hR (by linarith only [hR])
            ⟨by linarith only [hR, hx.1], hx.2⟩
        exact ((isCompact_cube n R).of_isClosed_subset h1 h2).prod isCompact_Icc
      have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          (|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖) ^ 2)
          ({x : EuclideanSpace ℝ (Fin n) | 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * R} ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :=
        ((hu.continuousOn.abs.add hgn_cont).pow 2).mono fun p hp =>
          Set.mem_prod.mpr ⟨by simpa using (by linarith [hp.1.1] : R < ‖p.1‖), ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
      exact (hcont.integrableOn_compact hK_comp).mono_set hK_sub
    have h_lint : ∫⁻ p in S, ‖|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((C' * m) ^ 2) := by
      have h_eq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
          ‖|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal ((|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖) ^ 2) := fun p => by
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp_rw [h_eq]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_pos
        (Filter.Eventually.of_forall fun _ => sq_nonneg _), ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
      have h_rhs_le : ((2 + 4 * K) * (MeasureTheory.volume (cube n R)).toReal) * m ^ 2 ≤ (C' * m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [sq_nonneg m]
      exact htotal_S.trans h_rhs_le
    rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
    calc (∫⁻ p in S, ‖|u p.1 p.2| + ‖spatialGrad u p.1 p.2‖‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal ((C' * m) ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow h_lint (by positivity)
      _ = ENNReal.ofReal (C' * m) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (mul_nonneg hC'.le hm_nonneg)]
