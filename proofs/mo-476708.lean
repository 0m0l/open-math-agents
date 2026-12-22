import OMAStatements.S_mo_476708
import Mathlib

open Filter Function Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_476708.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · let φ : ↥(Metric.ball (0 : ℂ) 1) → ℂ :=
      fun z => (1 - ‖(z : ℂ)‖)⁻¹ • (z : ℂ)
    let ψ : ℂ → ℂ := fun w => (1 + ‖w‖)⁻¹ • w
    have hz_norm (z : ↥(Metric.ball (0 : ℂ) 1)) : ‖(z : ℂ)‖ < 1 := by
      have hz := z.property
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz
    have hφnorm (z : ↥(Metric.ball (0 : ℂ) 1)) :
        ‖φ z‖ = ‖(z : ℂ)‖ / (1 - ‖(z : ℂ)‖) := by
      have hd : 0 < 1 - ‖(z : ℂ)‖ := sub_pos.mpr (hz_norm z)
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      rw [div_eq_mul_inv]
      ring
    have hψnorm (w : ℂ) : ‖ψ w‖ = ‖w‖ / (1 + ‖w‖) := by
      have hd : 0 < 1 + ‖w‖ := by positivity
      simp only [ψ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      rw [div_eq_mul_inv]
      ring
    have hψmem (w : ℂ) : ψ w ∈ Metric.ball (0 : ℂ) 1 := by
      have hd : 0 < 1 + ‖w‖ := by positivity
      rw [Metric.mem_ball, dist_zero_right, hψnorm]
      exact (div_lt_one hd).2 (by linarith [norm_nonneg w])
    refine ⟨{
      toFun := fun z => ⟨φ z, Set.mem_univ _⟩
      invFun := fun w => ⟨ψ (w : ℂ), hψmem _⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
    · intro z
      apply Subtype.ext
      change ψ (φ z) = (z : ℂ)
      have hd : 0 < 1 - ‖(z : ℂ)‖ := sub_pos.mpr (hz_norm z)
      simp only [ψ]
      rw [hφnorm]
      simp only [φ]
      rw [smul_smul]
      have hs :
          (1 + ‖(z : ℂ)‖ / (1 - ‖(z : ℂ)‖))⁻¹ * (1 - ‖(z : ℂ)‖)⁻¹ = 1 := by
        field_simp [hd.ne']
        ring
      rw [hs, one_smul]
    · intro w
      apply Subtype.ext
      change φ ⟨ψ (w : ℂ), hψmem _⟩ = (w : ℂ)
      have hd : 0 < 1 + ‖(w : ℂ)‖ := by positivity
      simp only [φ]
      rw [hψnorm]
      simp only [ψ]
      rw [smul_smul]
      have hs :
          (1 - ‖(w : ℂ)‖ / (1 + ‖(w : ℂ)‖))⁻¹ * (1 + ‖(w : ℂ)‖)⁻¹ = 1 := by
        field_simp [hd.ne']
        ring
      rw [hs, one_smul]
    · apply Continuous.subtype_mk
      change Continuous φ
      have hn : Continuous fun z : ↥(Metric.ball (0 : ℂ) 1) => ‖(z : ℂ)‖ :=
        continuous_subtype_val.norm
      have hd : Continuous fun z : ↥(Metric.ball (0 : ℂ) 1) => 1 - ‖(z : ℂ)‖ :=
        continuous_const.sub hn
      exact (hd.inv₀ fun z => (sub_pos.mpr (hz_norm z)).ne').smul continuous_subtype_val
    · apply Continuous.subtype_mk
      change Continuous fun w : ↥(Set.univ : Set ℂ) => ψ (w : ℂ)
      have hn : Continuous fun w : ↥(Set.univ : Set ℂ) => ‖(w : ℂ)‖ :=
        continuous_subtype_val.norm
      have hd : Continuous fun w : ↥(Set.univ : Set ℂ) => 1 + ‖(w : ℂ)‖ :=
        continuous_const.add hn
      exact (hd.inv₀ fun w => (show 0 < 1 + ‖(w : ℂ)‖ by positivity).ne').smul
        continuous_subtype_val
  · intro g hg hmap
    let G : ℂ → ℂ := Function.update g 0 (limUnder (𝓝[≠] (0 : ℂ)) g)
    have hGd : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := by
      apply Complex.differentiableOn_update_limUnder_of_isLittleO
        (Metric.ball_mem_nhds 0 zero_lt_one) hg
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hB : 0 < 1 + ‖g 0‖ := by positivity
      have hcB : 0 < c / (1 + ‖g 0‖) := div_pos hc hB
      have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      filter_upwards [hnorm.eventually (Iio_mem_nhds hcB),
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
        self_mem_nhdsWithin] with z hzc hzball hzne
      have hz0 : z ≠ 0 := by simpa using hzne
      have hzmem : z ∈ Metric.ball (0 : ℂ) 1 \ {0} := ⟨hzball, by simpa using hz0⟩
      have hgz : ‖g z‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hmap z hzmem
      have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hBz : (1 + ‖g 0‖) * ‖z‖ ≤ c := by
        have hlt := mul_lt_mul_of_pos_left hzc hB
        have heq : (1 + ‖g 0‖) * (c / (1 + ‖g 0‖)) = c := by
          field_simp [hB.ne']
        rw [heq] at hlt
        exact hlt.le
      calc
        ‖g z - g 0‖ ≤ ‖g z‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ 1 + ‖g 0‖ := add_le_add hgz.le le_rfl
        _ ≤ c * ‖z‖⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ hr).2 hBz
        _ = c * ‖(z - 0)⁻¹‖ := by simp [norm_inv]
    have hGg : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, G z = g z := by
      intro z hz
      have hz0 : z ≠ 0 := by simpa using hz.2
      simp [G, hz0]
    have hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ‖G z‖ < 1 := by
      intro z hz
      rw [hGg z hz]
      simpa [Metric.mem_ball, dist_zero_right] using hmap z hz
    have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hz (by norm_num)
    have hcont : ContinuousOn G (Metric.closedBall (0 : ℂ) (1 / 2)) :=
      hGd.continuousOn.mono hsub
    have hdiffcont : DiffContOnCl ℂ G (Metric.closedBall (0 : ℂ) (1 / 2)) := by
      refine ⟨hGd.mono hsub, ?_⟩
      rwa [Metric.isClosed_closedBall.closure_eq]
    have hne : (Metric.sphere (0 : ℂ) (1 / 2)).Nonempty := by
      refine ⟨((1 / 2 : ℝ) : ℂ), ?_⟩
      norm_num [Metric.mem_sphere, dist_zero_right, Complex.norm_real]
    have hcontS : ContinuousOn (fun z => ‖G z‖) (Metric.sphere (0 : ℂ) (1 / 2)) :=
      (hcont.mono Metric.sphere_subset_closedBall).norm
    obtain ⟨w, hw, hwmax⟩ :=
      (isCompact_sphere (0 : ℂ) (1 / 2)).exists_isMaxOn hne hcontS
    have hwball : w ∈ Metric.ball (0 : ℂ) 1 :=
      hsub (Metric.sphere_subset_closedBall hw)
    have hwd : dist w 0 = (1 / 2 : ℝ) := by simpa [Metric.mem_sphere] using hw
    have hw0 : w ≠ 0 := by
      intro h
      subst w
      norm_num at hwd
    have hwlt : ‖G w‖ < 1 := hnorm w ⟨hwball, by simpa using hw0⟩
    have hC : ∀ z ∈ frontier (Metric.closedBall (0 : ℂ) (1 / 2)), ‖G z‖ ≤ ‖G w‖ := by
      intro z hz
      apply hwmax
      have hzclosure : z ∈ closure (Metric.closedBall (0 : ℂ) (1 / 2)) := hz.1
      rw [Metric.isClosed_closedBall.closure_eq] at hzclosure
      have hzle : dist z 0 ≤ (1 / 2 : ℝ) := by
        simpa only [Metric.mem_closedBall] using hzclosure
      have hzge : (1 / 2 : ℝ) ≤ dist z 0 := by
        by_contra h
        have hzlt : dist z 0 < (1 / 2 : ℝ) := lt_of_not_ge h
        have hzball : z ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.mem_ball.mpr hzlt
        have hzint : z ∈ interior (Metric.closedBall (0 : ℂ) (1 / 2)) :=
          interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hzball
        exact hz.2 hzint
      exact Metric.mem_sphere.mpr (le_antisymm hzle hzge)
    have hle : ‖G (0 : ℂ)‖ ≤ ‖G w‖ :=
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall hdiffcont
        hC (by
          rw [Metric.isClosed_closedBall.closure_eq]
          simp)
    have hcenter : G 0 ∈ Metric.ball (0 : ℂ) 1 := by
      have hc : ‖G 0‖ < 1 := hle.trans_lt hwlt
      simpa [Metric.mem_ball, dist_zero_right] using hc
    refine ⟨G, hGd, ?_, hGg⟩
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      exact hcenter
    · have hzmem : z ∈ Metric.ball (0 : ℂ) 1 \ {0} := ⟨hz, by simpa using hz0⟩
      rw [hGg z hzmem]
      exact hmap z hzmem
  · intro hExt
    obtain ⟨G, hGd, _, hGg⟩ := hExt (fun z => z⁻¹) (by
      intro z hz
      exact ((hasDerivAt_id z).inv (by simpa using hz.2)).differentiableAt.differentiableWithinAt)
      (fun _ _ => Set.mem_univ _)
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
    have hcont : ContinuousAt G 0 :=
      ((hGd 0 h0).differentiableAt (Metric.isOpen_ball.mem_nhds h0)).continuousAt
    obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
    let A : ℝ := ‖G 0‖ + 2
    let r : ℝ := min δ A⁻¹ / 2
    have hA : 0 < A := by
      dsimp [A]
      positivity
    have hAgt : 1 < A := by
      dsimp [A]
      nlinarith [norm_nonneg (G 0)]
    have hr : 0 < r := by
      dsimp [r]
      have hi : 0 < A⁻¹ := inv_pos.mpr hA
      positivity
    have hrδle : r ≤ δ / 2 := by
      dsimp [r]
      have hm : min δ A⁻¹ ≤ δ := min_le_left _ _
      have hm0 : 0 ≤ min δ A⁻¹ := le_min hδ.le (inv_pos.mpr hA).le
      linarith
    have hrδ : r < δ := lt_of_le_of_lt hrδle (by linarith)
    have hrAle : r ≤ A⁻¹ / 2 := by
      dsimp [r]
      have hm : min δ A⁻¹ ≤ A⁻¹ := min_le_right _ _
      have hm0 : 0 ≤ min δ A⁻¹ := le_min hδ.le (inv_pos.mpr hA).le
      linarith
    have hrA : r < A⁻¹ := lt_of_le_of_lt hrAle (by
      have hi : 0 < A⁻¹ := inv_pos.mpr hA
      linarith)
    have hAinv : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hAgt
    have hr1 : r < 1 := hrA.trans hAinv
    have hznorm : ‖(r : ℂ)‖ = r := by
      simp [Complex.norm_real, abs_of_pos hr]
    have hzball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hznorm]
      exact hr1
    have hz0 : (r : ℂ) ≠ 0 := by simpa using hr.ne'
    have hzmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
      ⟨hzball, by simpa using hz0⟩
    have hGval : G (r : ℂ) = (r : ℂ)⁻¹ := hGg _ hzmem
    have hzdist : dist (r : ℂ) 0 < δ := by
      rw [dist_zero_right, hznorm]
      exact hrδ
    have hdist : dist ((r : ℂ)⁻¹) (G 0) < 1 := by
      rw [← hGval]
      exact hbound hzdist
    have hinvnorm : ‖(r : ℂ)⁻¹‖ = r⁻¹ := by
      rw [norm_inv, hznorm]
    have hmul : r * A < 1 := by
      calc
        r * A < A⁻¹ * A := mul_lt_mul_of_pos_right hrA hA
        _ = 1 := inv_mul_cancel₀ hA.ne'
    have hA_lt : A < r⁻¹ := by
      by_contra h
      have hle : r⁻¹ ≤ A := le_of_not_gt h
      have hmul' : r * r⁻¹ ≤ r * A := mul_le_mul_of_nonneg_left hle hr.le
      rw [mul_inv_cancel₀ hr.ne'] at hmul'
      linarith
    have hlarge : ‖G 0‖ + 2 < ‖(r : ℂ)⁻¹‖ := by
      rw [hinvnorm]
      exact hA_lt
    have hsmall : ‖(r : ℂ)⁻¹‖ < ‖G 0‖ + 1 := by
      calc
        ‖(r : ℂ)⁻¹‖ = ‖((r : ℂ)⁻¹ - G 0) + G 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖(r : ℂ)⁻¹ - G 0‖ + ‖G 0‖ := norm_add_le _ _
        _ = dist ((r : ℂ)⁻¹) (G 0) + ‖G 0‖ := by rw [dist_eq_norm]
        _ < 1 + ‖G 0‖ := by linarith
        _ = ‖G 0‖ + 1 := by ring
    linarith
