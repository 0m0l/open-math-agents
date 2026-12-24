import OMAStatements.S_mo_164903

open OMA.S_mo_164903
open Polynomial

namespace OMA.P_mo_164903

abbrev unitCircle : Set ℂ := Metric.sphere 0 1

lemma on_circle (z : ℂ) : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  simp [unitCircle]

lemma zeroSet_circle : zeroSet (fun z => Complex.normSq z - 1) = unitCircle := by
  ext z
  rw [on_circle]
  change Complex.normSq z - 1 = 0 ↔ ‖z‖ = 1
  rw [sub_eq_zero, Complex.normSq_eq_norm_sq, ← sq_eq_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

lemma circle_distance (z : ℂ) : Metric.infDist z unitCircle = |‖z‖ - 1| := by
  have h_one : (1 : ℂ) ∈ unitCircle := (on_circle _).mpr (by simp)
  apply le_antisymm
  · by_cases hz : z = 0
    · subst z
      simpa using (Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) h_one)
    · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hr_inv : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ hr.ne'
      let w : ℂ := ‖z‖⁻¹ • z
      have hw : w ∈ unitCircle := by
        rw [on_circle]
        simpa [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
          using hr_inv
      refine (Metric.infDist_le_dist_of_mem hw).trans_eq ?_
      rw [dist_eq_norm, show z - w = ((1 : ℝ) - ‖z‖⁻¹) • z by simp [w, sub_smul],
        norm_smul, Real.norm_eq_abs]
      calc
        |1 - ‖z‖⁻¹| * ‖z‖ = |(1 - ‖z‖⁻¹) * ‖z‖| := by
          rw [abs_mul, abs_of_nonneg hr.le]
        _ = |‖z‖ - 1| := by rw [sub_mul, one_mul, hr_inv]
  · refine (Metric.le_infDist ⟨1, h_one⟩).mpr ?_
    intro w hw
    rw [← (on_circle _).mp hw, dist_eq_norm]
    exact abs_norm_sub_norm_le z w

lemma norm_point_sq (u v : Polynomial ℝ) (t : ℝ) :
    ‖point u v t‖ ^ 2 = (u.eval t) ^ 2 + (v.eval t) ^ 2 := by
  rw [Complex.sq_norm, point, Complex.normSq_add_mul_I]

lemma continuous_error (u v : Polynomial ℝ) :
    Continuous fun t => Metric.infDist (point u v t) unitCircle := by
  apply (Metric.continuous_infDist_pt unitCircle).comp
  exact (Complex.continuous_ofReal.comp u.continuous).add
    ((Complex.continuous_ofReal.comp v.continuous).mul continuous_const)

lemma error_at_le (u v : Polynomial ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |‖point u v t‖ - 1| ≤ maxError unitCircle u v := by
  rw [← circle_distance]
  exact le_csSup (isCompact_Icc.bddAbove_image (continuous_error u v).continuousOn)
    (Set.mem_image_of_mem _ ht)

lemma error_le (u v : Polynomial ℝ) {B : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |‖point u v t‖ - 1| ≤ B) :
    maxError unitCircle u v ≤ B := by
  apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨t, ht, rfl⟩
  change Metric.infDist (point u v t) unitCircle ≤ B
  rw [circle_distance]
  exact h t ht

lemma chord_endpoints : Interpolates (1 - X) X 1 Complex.I := by
  simp [Interpolates, point]

lemma chord_error : maxError unitCircle (1 - X) X ≤ 1 / 3 := by
  apply error_le
  intro t ht
  have hsq := norm_point_sq (1 - X) X t
  simp only [eval_sub, eval_one, eval_X] at hsq
  have hnonneg := norm_nonneg (point (1 - X) X t)
  have hlo : 2 / 3 ≤ ‖point (1 - X) X t‖ := by
    apply (sq_le_sq₀ (by norm_num) hnonneg).mp
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hhi : ‖point (1 - X) X t‖ ≤ 1 := by
    apply (sq_le_sq₀ hnonneg (by norm_num)).mp
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Zero error would force both coordinates to be constant. -/
lemma positive_error (u v : Polynomial ℝ) (h : Interpolates u v 1 Complex.I) :
    0 < maxError unitCircle u v := by
  by_contra! hz
  have hsum : u ^ 2 + v ^ 2 = 1 := by
    apply eq_of_infinite_eval_eq
    refine (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono ?_
    intro t ht
    have habs := le_antisymm ((error_at_le u v ht).trans hz) (abs_nonneg _)
    have hnorm : ‖point u v t‖ = 1 := sub_eq_zero.mp (abs_eq_zero.mp habs)
    have hsq := norm_point_sq u v t
    rw [hnorm, one_pow] at hsq
    simpa only [Set.mem_ofPred_eq, eval_add, eval_pow, eval_one] using hsq.symm
  let n := max u.natDegree v.natDegree
  have hu : u.natDegree ≤ n := le_max_left _ _
  have hv : v.natDegree ≤ n := le_max_right _ _
  have hn : n = 0 := by
    by_contra hn
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (2 * n)) hsum
    simp only [coeff_add, coeff_pow_of_natDegree_le hu, coeff_pow_of_natDegree_le hv,
      coeff_one, mul_ne_zero (by norm_num : (2 : ℕ) ≠ 0) hn, if_false] at hc
    have huc : u.coeff n = 0 := by nlinarith [sq_nonneg (v.coeff n)]
    have hvc : v.coeff n = 0 := by nlinarith [sq_nonneg (u.coeff n)]
    rcases le_total u.natDegree v.natDegree with huv | hvu
    · have hn' : n = v.natDegree := max_eq_right huv
      rw [hn', coeff_natDegree, leadingCoeff_eq_zero] at hvc
      exact hn (by simpa [hvc] using hn')
    · have hn' : n = u.natDegree := max_eq_left hvu
      rw [hn', coeff_natDegree, leadingCoeff_eq_zero] at huc
      exact hn (by simpa [huc] using hn')
  have hu0 : u.natDegree = 0 := by omega
  have hv0 : v.natDegree = 0 := by omega
  have heq : point u v 0 = point u v 1 := by
    rw [eq_C_of_natDegree_eq_zero hu0, eq_C_of_natDegree_eq_zero hv0]
    simp [point]
  have hne : (1 : ℂ) ≠ Complex.I := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
  exact hne (h.1.symm.trans (heq.trans h.2))

/-- Multiply both coordinates by the same polynomial, which equals one at the endpoints. -/
noncomputable def correction (u v : Polynomial ℝ) : Polynomial ℝ :=
  C (1 / 2) * (C 3 - (u ^ 2 + v ^ 2))

lemma eval_correction (u v : Polynomial ℝ) (t : ℝ) :
    (correction u v).eval t = (3 - ‖point u v t‖ ^ 2) / 2 := by
  rw [norm_point_sq]
  simp [correction]
  ring

lemma corrected_point (u v : Polynomial ℝ) (t : ℝ) :
    point (correction u v * u) (correction u v * v) t =
      (correction u v).eval t • point u v t := by
  simp only [point, eval_mul, Complex.ofReal_mul, Complex.real_smul]
  ring

lemma correction_endpoints (u v : Polynomial ℝ) (h : Interpolates u v 1 Complex.I) :
    Interpolates (correction u v * u) (correction u v * v) 1 Complex.I := by
  rcases h with ⟨h₀, h₁⟩
  constructor
  · rw [corrected_point, eval_correction, h₀]
    norm_num
  · rw [corrected_point, eval_correction, h₁]
    norm_num

lemma radial_contraction {r : ℝ} (hr : 0 ≤ r) (h : |r - 1| ≤ 1 / 3) :
    |((3 - r ^ 2) / 2) * r - 1| ≤ (2 / 3) * |r - 1| := by
  have hr_le : r ≤ 4 / 3 := by linarith [(abs_le.mp h).2]
  have hid : ((3 - r ^ 2) / 2) * r - 1 = -((r + 2) / 2) * (r - 1) ^ 2 := by ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (r + 2) / 2),
    abs_of_nonneg (sq_nonneg (r - 1)), ← sq_abs (r - 1)]
  calc
    ((r + 2) / 2) * |r - 1| ^ 2 ≤ 2 * |r - 1| ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (2 / 3) * |r - 1| := by
      nlinarith [mul_nonneg (abs_nonneg (r - 1)) (sub_nonneg.mpr h)]

lemma corrected_error (u v : Polynomial ℝ) (h : maxError unitCircle u v ≤ 1 / 3) :
    maxError unitCircle (correction u v * u) (correction u v * v) ≤
      (2 / 3) * maxError unitCircle u v := by
  apply error_le
  intro t ht
  have ht_err := error_at_le u v ht
  have hb := ht_err.trans h
  have hr := norm_nonneg (point u v t)
  have hr_le : ‖point u v t‖ ≤ 4 / 3 := by linarith [(abs_le.mp hb).2]
  have hscale : 0 ≤ (3 - ‖point u v t‖ ^ 2) / 2 := by
    have hsq := (sq_le_sq₀ hr (by norm_num : (0 : ℝ) ≤ 4 / 3)).mpr hr_le
    nlinarith
  rw [corrected_point, norm_smul, eval_correction, Real.norm_eq_abs, abs_of_nonneg hscale]
  exact (radial_contraction hr hb).trans (mul_le_mul_of_nonneg_left ht_err (by norm_num))

end OMA.P_mo_164903

open OMA.P_mo_164903

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164903.main) := by
  intro h
  specialize h (fun z => Complex.normSq z - 1) 1 Complex.I
  rw [zeroSet_circle] at h
  have h_one : (1 : ℂ) ∈ unitCircle := (on_circle _).mpr (by simp)
  have h_I : Complex.I ∈ unitCircle := (on_circle _).mpr (by simp)
  have hrank : 1 < Module.rank ℝ ℂ :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; norm_num)
  have hc : IsConnected unitCircle := isConnected_sphere hrank 0 (by norm_num)
  have hcomp : Complex.I ∈ connectedComponentIn unitCircle 1 :=
    hc.isPreconnected.subset_connectedComponentIn h_one Set.Subset.rfl h_I
  obtain ⟨u, v, huv, hmin⟩ := h h_one hcomp
  have hb := (hmin _ _ chord_endpoints).trans chord_error
  have hbetter := corrected_error u v hb
  have hopt := (hmin _ _ (correction_endpoints u v huv)).trans hbetter
  linarith [positive_error u v huv]
