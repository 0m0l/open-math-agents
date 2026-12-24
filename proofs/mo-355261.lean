import OMAStatements.S_mo_355261

open OMA.S_mo_355261
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.P_mo_355261

private lemma rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hx.ne',
    ← Real.sqrt_eq_rpow]

/-- The flux of the p-Laplacian at p = 3/2. -/
noncomputable def radial : Flux 1 :=
  fun _ ξ => (Real.sqrt ‖ξ‖)⁻¹ • ξ

lemma radial_measurable : Measurable (Function.uncurry radial) := by
  change Measurable (fun q : SpaceTime 1 × Space 1 => (Real.sqrt ‖q.2‖)⁻¹ • q.2)
  have h : Measurable (fun q : SpaceTime 1 × Space 1 => Real.sqrt ‖q.2‖) :=
    (Real.continuous_sqrt.comp (continuous_norm.comp continuous_snd)).measurable
  exact h.inv.smul measurable_snd

lemma radial_bounds (Q : Set (SpaceTime 1)) :
    StructureBounds Q (3 / 2) 1 1 radial := by
  intro z _ ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have h₁ : (3 / 2 : ℝ) ≠ 0 := by norm_num
    have h₂ : (3 / 2 - 1 : ℝ) ≠ 0 := by norm_num
    simp [radial, Real.zero_rpow h₁, Real.zero_rpow h₂]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hs : 0 < Real.sqrt ‖ξ‖ := Real.sqrt_pos.2 hn
  have hmul : (Real.sqrt ‖ξ‖)⁻¹ * ‖ξ‖ = Real.sqrt ‖ξ‖ := by
    rw [← div_eq_inv_mul, div_eq_iff hs.ne']
    exact (Real.mul_self_sqrt hn.le).symm
  constructor
  · rw [one_mul, rpow_three_halves hn, radial, real_inner_smul_left,
      real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, hmul]
  · rw [one_mul, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), hmul]

lemma zero_solution (D : Set (Space 1)) (T : ℝ) :
    WeakSolution D 0 T (3 / 2) radial 0 0 := by
  refine ⟨?_, MemLp.zero, MemLp.zero, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨MemLp.zero, by simpa only [Pi.zero_apply, sub_zero, eLpNorm_zero']
      using (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := 𝓝[Ioo 0 T] t))⟩
  · exact Filter.Eventually.of_forall (fun t => by
      intro i φ hφ
      simp)
  · simpa [radial] using
      (locallyIntegrableOn_zero (ε'' := Space 1)
        (s := D ×ˢ Ioo (0 : ℝ) T) (μ := volume))
  · intro φ hφ
    simp [radial]

/-- The structural bounds force a square root lower bound along every ray. -/
lemma no_smooth_slice (F : Space 1 → Space 1)
    (hF : ContDiffAt ℝ 1 F 0)
    (hb : ∀ ξ, ‖ξ‖ ^ (3 / 2 : ℝ) ≤ inner ℝ (F ξ) ξ ∧
      ‖F ξ‖ ≤ ‖ξ‖ ^ (1 / 2 : ℝ)) : False := by
  have hF0 : F 0 = 0 := by
    apply norm_eq_zero.mp
    have h := (hb 0).2
    rw [norm_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
    exact le_antisymm h (norm_nonneg _)
  have hLower (ξ : Space 1) (hξ : 0 < ‖ξ‖) : Real.sqrt ‖ξ‖ ≤ ‖F ξ‖ := by
    apply le_of_mul_le_mul_right _ hξ
    rw [← rpow_three_halves hξ]
    exact (hb ξ).1.trans (real_inner_le_norm _ _)
  obtain ⟨K, U, hU, hLip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  let r : ℝ := min (δ / 2) (1 / ((K : ℝ) + 1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrK : r * ((K : ℝ) + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hrOne : r ≤ 1 := by nlinarith [mul_nonneg hr.le hK]
  have hrδ : r ^ 2 < δ := by
    have hrHalf : r ≤ δ / 2 := min_le_left _ _
    have hsq : r ^ 2 ≤ r := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hrOne hr.le
    linarith
  let ξ : Space 1 := (r ^ 2) • EuclideanSpace.single 0 (1 : ℝ)
  have hξ : ‖ξ‖ = r ^ 2 := by
    simp [ξ, norm_smul, Real.norm_eq_abs]
  have hξU : ξ ∈ U := hball (by simpa [Metric.mem_ball, dist_zero_right, hξ] using hrδ)
  have h0U : (0 : Space 1) ∈ U := hball (Metric.mem_ball_self hδ)
  have hUpper := lipschitzOnWith_iff_dist_le_mul.mp hLip ξ hξU 0 h0U
  rw [hF0, dist_zero_right, dist_zero_right, hξ] at hUpper
  have h := hLower ξ (by rw [hξ]; positivity)
  rw [hξ, Real.sqrt_sq hr.le] at h
  have hprod : r * 1 ≤ r * ((K : ℝ) * r) := by
    calc
      r * 1 = r := mul_one _
      _ ≤ (K : ℝ) * r ^ 2 := h.trans hUpper
      _ = r * ((K : ℝ) * r) := by ring
  have hOne := le_of_mul_le_mul_left hprod hr
  linarith [show r * ((K : ℝ) + 1) = (K : ℝ) * r + r by ring]

end OMA.P_mo_355261

open OMA.P_mo_355261

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355261.main) := by
  intro h
  let D : Set (Space 1) := Metric.ball 0 1
  have hD : IsOpen D := Metric.isOpen_ball
  have hD0 : (0 : Space 1) ∈ D := Metric.mem_ball_self (by norm_num)
  have hCompact : IsCompact (closure D) :=
    (isCompact_closedBall (0 : Space 1) 1).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨B, v, hB, _⟩ :=
    h 1 (by norm_num) univ isOpen_univ 4 (by norm_num) (3 / 2) (by norm_num)
      1 1 (by norm_num) (by norm_num) radial 0 0 radial_measurable
      (radial_bounds _) (zero_solution univ 4)
      D hD ⟨0, hD0⟩ hCompact (subset_univ _) 1 3 (by norm_num) (by norm_num) (by norm_num)
  let z : SpaceTime 1 := (0, 2)
  have hz : z ∈ (univ : Set (Space 1)) ×ˢ Ioo (0 : ℝ) 4 :=
    ⟨mem_univ _, by norm_num [z]⟩
  have hopen : IsOpen (((univ : Set (Space 1)) ×ˢ Ioo (0 : ℝ) 4) ×ˢ
      (univ : Set (Space 1))) :=
    (isOpen_univ.prod isOpen_Ioo).prod isOpen_univ
  have hAt : ContDiffAt ℝ 1 (Function.uncurry (B 0)) (z, 0) :=
    ((hB 0).1.contDiffAt (hopen.mem_nhds ⟨hz, mem_univ _⟩)).of_le (by simp)
  have hline : ContDiff ℝ 1 (fun ξ : Space 1 => (z, ξ)) :=
    contDiff_const.prodMk contDiff_id
  apply no_smooth_slice (B 0 z) (hAt.comp (0 : Space 1) hline.contDiffAt)
  intro ξ
  simpa [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num] using (hB 0).2.1 z hz ξ
