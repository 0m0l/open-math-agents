import OMAStatements.S_mo_429333

open Set MeasureTheory Filter Bornology
open scoped Topology ENNReal NNReal BigOperators

namespace MoSlit

def Om : Set (Fin 2 → ℝ) :=
  {x | -2 < x 0 ∧ x 0 < 2 ∧ -(1/2) < x 1 ∧ x 1 < 1/2 ∧ (x 1 ≠ 0 ∨ 0 < x 0)}

def wf (x : Fin 2 → ℝ) : ℝ := (x 0 + 1) ^ 2 - x 1 ^ 2 - 2 * x 0 * |x 1|

def yp : Fin 2 → ℝ := ![-1, 0]

theorem om_open : IsOpen Om := by
  have h0 : Continuous fun x : Fin 2 → ℝ => x 0 := continuous_apply 0
  have h1 : Continuous fun x : Fin 2 → ℝ => x 1 := continuous_apply 1
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_ne_fun h1 continuous_const).union (isOpen_lt continuous_const h0)))))

theorem conv_lt {lo u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : lo < u) (hv : lo < v) : lo < a * u + b * v := by
  obtain rfl : b = 1 - a := by linarith
  rcases eq_or_lt_of_le ha with h | h
  · subst h; linarith
  · nlinarith [mul_pos h (sub_pos.2 hu), mul_nonneg hb (sub_pos.2 hv).le]

theorem conv_gt {hi u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < hi) (hv : v < hi) : a * u + b * v < hi := by
  have := conv_lt (lo := -hi) (u := -u) (v := -v) ha hb hab (by linarith) (by linarith)
  linarith

theorem om_center : (![1, 0] : Fin 2 → ℝ) ∈ Om := by
  simp only [Om, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  norm_num

theorem om_star : StarConvex ℝ (![1, 0] : Fin 2 → ℝ) Om := by
  intro x hx a b ha hb hab
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  simp only [Om, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨conv_lt ha hb hab (by norm_num) h1, conv_gt ha hb hab (by norm_num) h2,
    conv_lt ha hb hab (by norm_num) h3, conv_gt ha hb hab (by norm_num) h4, ?_⟩
  rcases h5 with h5 | h5
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · right; subst hb0; simp only [zero_mul, add_zero, mul_one]; linarith
    · left; simp only [mul_zero, zero_add]; exact mul_ne_zero hb0.ne' h5
  · right; exact conv_lt ha hb hab (by norm_num) h5

theorem om_conn : IsConnected Om := (om_star.isPathConnected om_center).isConnected

theorem om_sub : Om ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 2 := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, -⟩ := hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [Fin.mk_one, Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem om_bdd : IsBounded Om := Metric.isBounded_closedBall.subset om_sub

theorem yp_front : yp ∈ frontier Om := by
  rw [om_open.frontier_eq]
  refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_, ?_⟩
  · refine ⟨![-1, min (ε / 2) (1 / 4)], ?_, ?_⟩
    · have hm : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
      have hm2 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      simp only [Om, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      refine ⟨by norm_num, by norm_num, by linarith, by linarith, Or.inl hm.ne'⟩
    · rw [dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · simp [yp, hε]
      · have hm : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
        have hm1 : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
        simp only [yp, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq,
          zero_sub, abs_neg, abs_of_pos hm]
        linarith
  · intro h
    obtain ⟨-, -, -, -, h5⟩ := h
    norm_num [yp] at h5

theorem wf_add (z : Fin 2 → ℝ) (a b : ℝ) :
    wf (z + ![a, b]) = (z 0 + a + 1) ^ 2 - (z 1 + b) ^ 2 - 2 * (z 0 + a) * |z 1 + b| := by
  simp [wf]

theorem poly_e0 (p : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    OMA.S_mo_429333.poly p Q ![t, 0] = p 0 * t + Q 0 0 * t * t := by
  simp [OMA.S_mo_429333.poly, Fin.sum_univ_two]

theorem poly_e0' (p : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    OMA.S_mo_429333.poly p Q ![-t, 0] = -(p 0 * t) + Q 0 0 * t * t := by
  simp [OMA.S_mo_429333.poly, Fin.sum_univ_two]

theorem poly_e1 (p : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    OMA.S_mo_429333.poly p Q ![0, t] = p 1 * t + Q 1 1 * t * t := by
  simp [OMA.S_mo_429333.poly, Fin.sum_univ_two]

theorem poly_e1' (p : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    OMA.S_mo_429333.poly p Q ![0, -t] = -(p 1 * t) + Q 1 1 * t * t := by
  simp [OMA.S_mo_429333.poly, Fin.sum_univ_two]

theorem key {z p : Fin 2 → ℝ} {Q : Fin 2 → Fin 2 → ℝ} {t : ℝ} (ht : 0 < t)
    (h1 : wf z + OMA.S_mo_429333.poly p Q ![t, 0] ≤ wf (z + ![t, 0]))
    (h2 : wf z + OMA.S_mo_429333.poly p Q ![-t, 0] ≤ wf (z + ![-t, 0]))
    (h3 : wf z + OMA.S_mo_429333.poly p Q ![0, t] ≤ wf (z + ![0, t]))
    (h4 : wf z + OMA.S_mo_429333.poly p Q ![0, -t] ≤ wf (z + ![0, -t]))
    (hs : wf (z + ![t, 0]) + wf (z + ![-t, 0]) + wf (z + ![0, t]) + wf (z + ![0, -t])
      ≤ 4 * wf z) :
    Q 0 0 + Q 1 1 ≤ 0 := by
  rw [poly_e0] at h1
  rw [poly_e0'] at h2
  rw [poly_e1] at h3
  rw [poly_e1'] at h4
  by_contra hc
  have hc' : 0 < Q 0 0 + Q 1 1 := lt_of_not_ge hc
  nlinarith [mul_pos hc' (mul_pos ht ht)]

theorem small_dist {ε a b : ℝ} (hε : 0 < ε) (ha : |a| < ε) (hb : |b| < ε) :
    dist (![a, b] : Fin 2 → ℝ) 0 < ε := by
  rw [dist_pi_lt_iff hε]
  intro i
  fin_cases i
  · simpa [Real.dist_eq] using ha
  · simpa [Real.dist_eq] using hb

theorem wf_super : OMA.S_mo_429333.Superharmonic Om wf := by
  intro z hz p Q hev
  rw [Fin.sum_univ_two]
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨-, -, -, -, h5⟩ := hz
  have t4 : ∀ t : ℝ, 0 < t → t < ε →
      (wf z + OMA.S_mo_429333.poly p Q ![t, 0] ≤ wf (z + ![t, 0])) ∧
      (wf z + OMA.S_mo_429333.poly p Q ![-t, 0] ≤ wf (z + ![-t, 0])) ∧
      (wf z + OMA.S_mo_429333.poly p Q ![0, t] ≤ wf (z + ![0, t])) ∧
      (wf z + OMA.S_mo_429333.poly p Q ![0, -t] ≤ wf (z + ![0, -t])) := by
    intro t ht htε
    have h1 : |t| < ε := by rw [abs_of_pos ht]; exact htε
    have h2 : |-t| < ε := by rw [abs_neg, abs_of_pos ht]; exact htε
    have h0 : |(0:ℝ)| < ε := by simpa using hε
    exact ⟨hb (small_dist hε h1 h0), hb (small_dist hε h2 h0), hb (small_dist hε h0 h1),
      hb (small_dist hε h0 h2)⟩
  rcases lt_trichotomy (z 1) 0 with hneg | hzero | hpos
  · set t := min (ε / 2) (-(z 1) / 2) with ht_def
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htz : t < -(z 1) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨h1, h2, h3, h4⟩ := t4 t ht htε
    refine key ht h1 h2 h3 h4 ?_
    rw [wf_add, wf_add, wf_add, wf_add]
    unfold wf
    rw [add_zero, abs_of_neg hneg, abs_of_neg (by linarith : z 1 + t < 0),
      abs_of_neg (by linarith : z 1 + -t < 0)]
    nlinarith
  · have hz0 : 0 < z 0 := by
      rcases h5 with h5 | h5
      · exact absurd hzero h5
      · exact h5
    set t := ε / 2 with ht_def
    have ht : 0 < t := by linarith
    have htε : t < ε := by linarith
    obtain ⟨h1, h2, h3, h4⟩ := t4 t ht htε
    refine key ht h1 h2 h3 h4 ?_
    rw [wf_add, wf_add, wf_add, wf_add]
    unfold wf
    rw [hzero, add_zero, zero_add, zero_add, abs_zero, abs_neg, abs_of_pos ht]
    nlinarith [mul_pos hz0 ht]
  · set t := min (ε / 2) (z 1 / 2) with ht_def
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htz : t < z 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨h1, h2, h3, h4⟩ := t4 t ht htε
    refine key ht h1 h2 h3 h4 ?_
    rw [wf_add, wf_add, wf_add, wf_add]
    unfold wf
    rw [add_zero, abs_of_pos hpos, abs_of_pos (by linarith : 0 < z 1 + t),
      abs_of_pos (by linarith : 0 < z 1 + -t)]
    nlinarith

theorem wf_cont : Continuous wf := by
  unfold wf
  fun_prop

theorem wf_lip_cb : LipschitzOnWith 18 wf (Metric.closedBall (0 : Fin 2 → ℝ) 2) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)] at hx hy
  have ax0 := abs_le.1 (by simpa [Real.norm_eq_abs] using hx 0)
  have ax1 := abs_le.1 (by simpa [Real.norm_eq_abs] using hx 1)
  have ay0 := abs_le.1 (by simpa [Real.norm_eq_abs] using hy 0)
  have ay1 := abs_le.1 (by simpa [Real.norm_eq_abs] using hy 1)
  have d0 : |x 0 - y 0| ≤ dist x y := by
    have := dist_le_pi_dist x y 0
    rwa [Real.dist_eq] at this
  have d1 : |x 1 - y 1| ≤ dist x y := by
    have := dist_le_pi_dist x y 1
    rwa [Real.dist_eq] at this
  have dd : |(|x 1| - |y 1|)| ≤ dist x y := (abs_abs_sub_abs_le_abs_sub _ _).trans d1
  have hd : 0 ≤ dist x y := dist_nonneg
  have e : wf x - wf y = (x 0 - y 0) * (x 0 + y 0 + 2) - (x 1 - y 1) * (x 1 + y 1)
      - 2 * ((x 0 - y 0) * |x 1| + y 0 * (|x 1| - |y 1|)) := by unfold wf; ring
  have b1 : |(x 0 - y 0) * (x 0 + y 0 + 2)| ≤ dist x y * 6 := by
    rw [abs_mul]
    exact mul_le_mul d0 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hd
  have b2 : |(x 1 - y 1) * (x 1 + y 1)| ≤ dist x y * 4 := by
    rw [abs_mul]
    exact mul_le_mul d1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hd
  have b3 : abs ((x 0 - y 0) * |x 1|) ≤ dist x y * 2 := by
    rw [abs_mul, abs_abs]
    exact mul_le_mul d0 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hd
  have b4 : |y 0 * (|x 1| - |y 1|)| ≤ 2 * dist x y := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) dd (abs_nonneg _) (by norm_num)
  rw [Real.dist_eq, e]
  have s1 := abs_sub ((x 0 - y 0) * (x 0 + y 0 + 2) - (x 1 - y 1) * (x 1 + y 1))
    (2 * ((x 0 - y 0) * |x 1| + y 0 * (|x 1| - |y 1|)))
  have s2 := abs_sub ((x 0 - y 0) * (x 0 + y 0 + 2)) ((x 1 - y 1) * (x 1 + y 1))
  have s3 := abs_add_le ((x 0 - y 0) * |x 1|) (y 0 * (|x 1| - |y 1|))
  rw [abs_mul, abs_two] at s1
  push_cast
  linarith

theorem wf_lip : ∃ K : ℝ≥0, LipschitzOnWith K wf (closure Om) :=
  ⟨18, wf_lip_cb.mono (closure_minimal om_sub Metric.isClosed_closedBall)⟩

theorem wf_yp : wf yp = 0 := by
  simp [wf, yp]

theorem wf_pos : ∀ z ∈ frontier Om, z ≠ yp → 0 < wf z := by
  intro z hz hne
  have hcl : z ∈ closure Om := frontier_subset_closure hz
  have hstrip : z ∈ {x : Fin 2 → ℝ | |x 1| ≤ 1 / 2} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le
      (continuous_abs.comp (continuous_apply 1)) continuous_const) hcl
    obtain ⟨-, -, h3, h4, -⟩ := hx
    show |x 1| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith
  have hs1 : |z 1| ≤ 1 / 2 := hstrip
  unfold wf
  rcases eq_or_ne (z 1) 0 with h | h
  · have h0 : z 0 + 1 ≠ 0 := by
      intro h0
      apply hne
      funext i
      fin_cases i
      · simp [yp]; linarith
      · simp [yp, h]
    rw [h, abs_zero]
    have := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at this
    linarith
  · have hs : 0 < |z 1| := abs_pos.2 h
    nlinarith [sq_nonneg (z 0 + 1 - |z 1|), sq_abs (z 1),
      mul_pos hs (by linarith : (0:ℝ) < 1 - |z 1|)]

end MoSlit

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429333.main) := by
  intro h
  obtain ⟨c, hc, r₀, hr₀, hb⟩ := h 2 (by norm_num) MoSlit.Om MoSlit.yp MoSlit.wf
    MoSlit.om_open MoSlit.om_conn MoSlit.om_bdd MoSlit.yp_front MoSlit.wf_cont.continuousOn
    MoSlit.wf_lip MoSlit.wf_super MoSlit.wf_yp MoSlit.wf_pos
  set r := min (r₀ / 2) (1 / 4) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hrr : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  have hle := hb r hr0 hrr
  have hsub : Metric.ball MoSlit.yp r \ MoSlit.Om ⊆ {f : Fin 2 → ℝ | f 1 = 0} := by
    rintro x ⟨hx, hxO⟩
    by_contra h1
    apply hxO
    rw [Metric.mem_ball, dist_pi_lt_iff hr0] at hx
    have e0 := hx 0
    have e1 := hx 1
    simp only [MoSlit.yp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq] at e0 e1
    rw [sub_zero] at e1
    have a0 := abs_lt.1 e0
    have a1 := abs_lt.1 e1
    exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inl h1⟩
  have hnull : volume (Metric.ball MoSlit.yp r \ MoSlit.Om) = 0 := by
    refine measure_mono_null hsub ?_
    rw [volume_pi]
    exact Measure.pi_hyperplane _ 1 0
  rw [hnull] at hle
  have hpos : 0 < volume (Metric.ball MoSlit.yp r) := Metric.measure_ball_pos volume _ hr0
  have hne : ENNReal.ofReal c * volume (Metric.ball MoSlit.yp r) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' hpos.ne'
  exact hne (le_zero_iff.1 hle)
