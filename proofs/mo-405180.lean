import OMAStatements.S_mo_405180

namespace OMA.P_mo_405180

open scoped Manifold ContDiff Topology Real Classical
open Set Filter Topology Metric Bundle MeasureTheory

/-! ### 1. Complex analysis helpers -/

/-- If `g : ℂ × ℂ → ℂ` is holomorphic on an open neighborhood `W` of `(z₀, 0)`, then
`z ↦ iteratedDeriv n (fun v => g (z, v)) 0` is complex differentiable at `z₀`. -/
lemma differentiableAt_iteratedDeriv_snd_zero {g : ℂ × ℂ → ℂ} {z₀ : ℂ} {W : Set (ℂ × ℂ)}
    (hW : IsOpen W) (hz₀ : (z₀, 0) ∈ W) (hg : DifferentiableOn ℂ g W) (n : ℕ) :
    DifferentiableAt ℂ (fun z => iteratedDeriv n (fun v => g (z, v)) 0) z₀ := by
  have hmem : W ∈ 𝓝 (z₀, (0 : ℂ)) := hW.mem_nhds hz₀
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hmem
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU₂
  let ρ : ℝ := δ / 2
  have hρ_eq : ρ = δ / 2 := rfl
  have hρ : 0 < ρ := half_pos hδ
  have hρ_lt : ρ < δ := by linarith
  let r' : ℝ := r / 4
  have hr'_eq : r' = r / 4 := rfl
  have hr' : 0 < r' := by positivity
  have hr'_lt : r' < r := by linarith
  have h3r'_lt : 3 * r' < r := by linarith
  have hsubW : ∀ z ∈ ball z₀ r, ∀ v ∈ ball (0 : ℂ) δ, (z, v) ∈ W := fun z hz v hv =>
    hUsub ⟨hrU hz, hδU hv⟩
  have hcl_sub : closedBall z₀ (3 * r') ×ˢ sphere (0 : ℂ) ρ ⊆ W := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    refine hsubW z ?_ v ?_
    · rw [mem_ball]
      rw [mem_closedBall] at hz
      linarith
    · rw [mem_ball]
      rw [mem_sphere] at hv
      linarith
  have hcomp : IsCompact (closedBall z₀ (3 * r') ×ˢ sphere (0 : ℂ) ρ) :=
    (isCompact_closedBall z₀ (3 * r')).prod (isCompact_sphere 0 ρ)
  have hcont_g : ContinuousOn g (closedBall z₀ (3 * r') ×ˢ sphere (0 : ℂ) ρ) :=
    hg.continuousOn.mono hcl_sub
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_g
  set M' : ℝ := max M 0
  have hbound_g : ∀ z ∈ closedBall z₀ (3 * r'), ∀ v ∈ sphere (0 : ℂ) ρ, ‖g (z, v)‖ ≤ M' :=
    fun z hz v hv => (hM (z, v) ⟨hz, hv⟩).trans (le_max_left M 0)
  have hdiff_v : ∀ z ∈ ball z₀ r, DiffContOnCl ℂ (fun v => g (z, v)) (ball (0 : ℂ) ρ) := by
    intro z hz
    have hsub_ball : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) δ := closedBall_subset_ball hρ_lt
    have hd : DifferentiableOn ℂ (fun v => g (z, v)) (ball (0 : ℂ) δ) := by
      intro v hv
      have h1 : DifferentiableAt ℂ g (z, v) := hg.differentiableAt (hW.mem_nhds (hsubW z hz v hv))
      exact (h1.comp v (differentiableAt_const z |>.prodMk differentiableAt_id)).differentiableWithinAt
    exact ⟨hd.mono (ball_subset_ball hρ_lt.le),
      hd.continuousOn.mono (by rw [closure_ball (0 : ℂ) hρ.ne']; exact hsub_ball)⟩
  have hcauchy_eq : ∀ z ∈ ball z₀ r',
      iteratedDeriv n (fun v => g (z, v)) 0 =
        (n.factorial : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
          ∮ v in C(0, ρ), (v - 0)⁻¹ ^ (n + 1) • g (z, v) := by
    intro z hz
    have hzr : z ∈ ball z₀ r := ball_subset_ball hr'_lt.le hz
    have hcif := (hdiff_v z hzr).circleIntegral_one_div_sub_center_pow_smul hρ n
    have heq := congrArg (fun x => (n.factorial : ℂ) * (2 * Real.pi * Complex.I)⁻¹ * x) hcif
    simp only [smul_eq_mul, one_div] at heq ⊢
    calc iteratedDeriv n (fun v => g (z, v)) 0
        = (n.factorial : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
            (2 * Real.pi * Complex.I / n.factorial * iteratedDeriv n (fun v => g (z, v)) 0) := by
          field_simp [Nat.factorial_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero]
      _ = (n.factorial : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
            ∮ v in C(0, ρ), (v - 0)⁻¹ ^ (n + 1) * g (z, v) := by
          rw [← heq]
          congr 1
          simp_rw [inv_pow]
  let F : ℂ → ℝ → ℂ := fun z θ =>
    deriv (circleMap 0 ρ) θ * ((circleMap 0 ρ θ - 0)⁻¹ ^ (n + 1) * g (z, circleMap 0 ρ θ))
  let F' : ℂ → ℝ → ℂ := fun z θ =>
    deriv (circleMap 0 ρ) θ * ((circleMap 0 ρ θ - 0)⁻¹ ^ (n + 1) *
      deriv (fun w => g (w, circleMap 0 ρ θ)) z)
  have hF_deriv : ∀ θ : ℝ, ∀ z ∈ ball z₀ r', HasDerivAt (fun w => F w θ) (F' z θ) z := by
    intro θ z hz
    have hv_ball : circleMap 0 ρ θ ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ]
      exact hρ_lt
    have hzr : z ∈ ball z₀ r := ball_subset_ball hr'_lt.le hz
    have hga : DifferentiableAt ℂ g (z, circleMap 0 ρ θ) :=
      hg.differentiableAt (hW.mem_nhds (hsubW z hzr _ hv_ball))
    have hgz : DifferentiableAt ℂ (fun w => g (w, circleMap 0 ρ θ)) z :=
      hga.comp z (differentiableAt_id.prodMk (differentiableAt_const _))
    exact (hgz.hasDerivAt.const_mul _).const_mul _
  have hF'_bound : ∀ θ : ℝ, ∀ z ∈ ball z₀ r',
      ‖F' z θ‖ ≤ ρ * (ρ⁻¹ ^ (n + 1) * (M' / r')) := by
    intro θ z hz
    have hv_sph : circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le θ
    have hv_ball : circleMap 0 ρ θ ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ]; exact hρ_lt
    have hd_w : DiffContOnCl ℂ (fun w => g (w, circleMap 0 ρ θ)) (ball z r') := by
      have hsub_r : closedBall z r' ⊆ ball z₀ r := by
        intro w hw
        rw [mem_ball]
        rw [mem_closedBall] at hw
        rw [mem_ball] at hz
        calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
          _ < r' + r' := by linarith
          _ < r := by linarith
      have hd : DifferentiableOn ℂ (fun w => g (w, circleMap 0 ρ θ)) (ball z₀ r) := by
        intro w hw
        exact ((hg.differentiableAt (hW.mem_nhds (hsubW w hw _ hv_ball))).comp w
          (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
      exact ⟨hd.mono (ball_subset_closedBall.trans hsub_r),
        hd.continuousOn.mono (by rw [closure_ball z hr'.ne']; exact hsub_r)⟩
    have hcauchy_est : ‖deriv (fun w => g (w, circleMap 0 ρ θ)) z‖ ≤ M' / r' := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr' hd_w fun w hw => ?_
      refine hbound_g w ?_ _ hv_sph
      rw [mem_closedBall]
      rw [mem_sphere] at hw
      rw [mem_ball] at hz
      calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
        _ ≤ r' + r' := by linarith
        _ ≤ 3 * r' := by linarith
    have hnorm_cm : ‖circleMap 0 ρ θ - 0‖ = ρ := by
      simp [norm_circleMap_zero, abs_of_pos hρ]
    have hnorm_dcm : ‖deriv (circleMap 0 ρ) θ‖ = ρ := by
      rw [deriv_circleMap]
      simp [norm_circleMap_zero, abs_of_pos hρ]
    simp only [F', norm_mul, norm_pow, norm_inv, hnorm_dcm, hnorm_cm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcauchy_est (by positivity)) hρ.le
  have hcont_F : ∀ z ∈ ball z₀ r', Continuous (F z) := by
    intro z hz
    have hzr : z ∈ ball z₀ r := ball_subset_ball hr'_lt.le hz
    have h1 : Continuous (fun θ => deriv (circleMap 0 ρ) θ) := by
      simp_rw [deriv_circleMap]
      fun_prop
    have h2 : Continuous (fun θ => (circleMap 0 ρ θ - 0)⁻¹ ^ (n + 1)) := by
      refine Continuous.pow (Continuous.inv₀ ?_ ?_) (n + 1)
      · exact (continuous_circleMap 0 ρ).sub continuous_const
      · intro θ
        simp [circleMap_ne_center hρ.ne']
    have h3 : Continuous (fun θ => g (z, circleMap 0 ρ θ)) := by
      refine hg.continuousOn.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 ρ)) ?_
      intro θ
      exact hsubW z hzr _ (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ]; exact hρ_lt)
    exact h1.mul (h2.mul h3)
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    let step : ℕ → ℂ := fun k => (((1 / ((k : ℝ) + 1)) * (r' / 2) : ℝ) : ℂ)
    have hstep_pos : ∀ k : ℕ, 0 < (1 / ((k : ℝ) + 1)) * (r' / 2) := fun k => by positivity
    have hstep_ne : ∀ k : ℕ, step k ≠ 0 := fun k => Complex.ofReal_ne_zero.mpr (hstep_pos k).ne'
    have hlim : ∀ θ : ℝ, Tendsto (fun k : ℕ => (step k)⁻¹ *
        (F (z₀ + step k) θ - F z₀ θ)) atTop (𝓝 (F' z₀ θ)) := by
      intro θ
      have hd := (hF_deriv θ z₀ (mem_ball_self hr')).tendsto_slope_zero
      have hseq : Tendsto step atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hstep_ne⟩
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hreal : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) * (r' / 2)) atTop (𝓝 0) := by
          simpa using hinv.mul_const (r' / 2)
        simpa [step, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      have hcomp := hd.comp hseq
      refine hcomp.congr fun k => ?_
      simp only [Function.comp_apply, smul_eq_mul]
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => ?_) (Filter.Eventually.of_forall hlim)
    have hzk : z₀ + step k ∈ ball z₀ r' := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      dsimp only [step]
      rw [Complex.norm_real, Real.norm_of_nonneg (hstep_pos k).le]
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    have hc : Continuous (fun θ => (step k)⁻¹ * (F (z₀ + step k) θ - F z₀ θ)) :=
      continuous_const.mul ((hcont_F _ hzk).sub (hcont_F z₀ (mem_ball_self hr')))
    exact hc.aestronglyMeasurable
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := F) (F' := F') (x₀ := z₀) (s := ball z₀ r')
    (bound := fun _ => ρ * (ρ⁻¹ ^ (n + 1) * (M' / r')))
    (isOpen_ball.mem_nhds (mem_ball_self hr'))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr'))
      fun z hz => (hcont_F z hz).aestronglyMeasurable)
    ((hcont_F z₀ (mem_ball_self hr')).intervalIntegrable 0 (2 * Real.pi))
    hmeas_F'
    (Filter.Eventually.of_forall fun θ _ z hz => hF'_bound θ z hz)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ z hz => hF_deriv θ z hz)
  have hdiff_int : DifferentiableAt ℂ (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ) z₀ :=
    hint.2.differentiableAt
  have hdiff_scaled : DifferentiableAt ℂ
      (fun z => (n.factorial : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ) z₀ :=
    hdiff_int.const_mul _
  refine hdiff_scaled.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr')] with z hz
  rw [hcauchy_eq z hz]
  rfl

/-- Liouville's theorem for an entire function `f : ℂ → ℂ` that agrees with `g ∘ inv` on `ℂ*`,
where `g` is continuous at `0`. -/
lemma liouville_of_inv_continuousAt {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : ContinuousAt g 0) (heq : ∀ z : ℂ, z ≠ 0 → f z = g z⁻¹) :
    ∀ z : ℂ, f z = f 0 := by
  have hbd_near : ∃ δ > 0, ∃ C₁ : ℝ, ∀ w ∈ ball (0 : ℂ) δ, ‖g w‖ ≤ C₁ := by
    have hmem : g ⁻¹' ball (g 0) 1 ∈ 𝓝 (0 : ℂ) := hg (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ, hδ, ‖g 0‖ + 1, fun w hw => ?_⟩
    have h1 : dist (g w) (g 0) < 1 := hsub hw
    rw [dist_eq_norm] at h1
    have htri := norm_sub_norm_le (g w) (g 0)
    linarith
  obtain ⟨δ, hδ, C₁, hC₁⟩ := hbd_near
  set R : ℝ := δ⁻¹ + 1
  have hR : 0 < R := by positivity
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hbd : Bornology.IsBounded (Set.range f) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max C₁ C₂, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hz : ‖z‖ ≤ R
    · exact (hC₂ z (by simpa [mem_closedBall_zero_iff] using hz)).trans (le_max_right C₁ C₂)
    · push Not at hz
      have hzne : z ≠ 0 := by
        intro h0; subst h0; simp at hz; linarith
      rw [heq z hzne]
      have hinv : z⁻¹ ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, norm_inv]
        have hgt : δ⁻¹ < ‖z‖ := by linarith
        exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr
          (by rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ hδ).mp hgt)
      exact (hC₁ z⁻¹ hinv).trans (le_max_left C₁ C₂)
  intro z
  exact hf.apply_eq_apply_of_bounded hbd z 0

/-- First and second derivatives at `0` of `u ↦ (h u)⁻¹` for a holomorphic function `h` near `0`. -/
lemma deriv_inv_comp_zero {h : ℂ → ℂ} (hh : DifferentiableAt ℂ h 0) (h0 : h 0 ≠ 0) :
    deriv (fun u => (h u)⁻¹) 0 = -(deriv h 0) / (h 0) ^ 2 := by
  have hd : HasDerivAt (fun u => (h u)⁻¹) (-(deriv h 0) / (h 0) ^ 2) 0 :=
    hh.hasDerivAt.inv h0
  exact hd.deriv

lemma iteratedDeriv_two_inv_comp_zero {h : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (h0W : (0 : ℂ) ∈ W)
    (hh : DifferentiableOn ℂ h W) (h0 : h 0 ≠ 0) :
    iteratedDeriv 2 (fun u => (h u)⁻¹) 0 =
      (2 * (deriv h 0) ^ 2 - h 0 * iteratedDeriv 2 h 0) / (h 0) ^ 3 := by
  have hcont : ContinuousAt h 0 := (hh.differentiableAt (hW.mem_nhds h0W)).continuousAt
  have hne : ∀ᶠ u in 𝓝 (0 : ℂ), h u ≠ 0 := hcont.eventually_ne h0
  have hderiv_eq : (fun u => deriv (fun v => (h v)⁻¹) u) =ᶠ[𝓝 (0 : ℂ)]
      (fun u => -(deriv h u) / (h u) ^ 2) := by
    filter_upwards [hW.mem_nhds h0W, hne] with u huW hune
    exact (hh.differentiableAt (hW.mem_nhds huW)).hasDerivAt.inv hune |>.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
  have hd1 : HasDerivAt h (deriv h 0) 0 := (hh.differentiableAt (hW.mem_nhds h0W)).hasDerivAt
  have hd2_diff : DifferentiableAt ℂ (deriv h) 0 := (hh.deriv hW).differentiableAt (hW.mem_nhds h0W)
  have hd2 : HasDerivAt (deriv h) (iteratedDeriv 2 h 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd2_diff.hasDerivAt
  have hsq : HasDerivAt (fun u => (h u) ^ 2) (2 * h 0 * deriv h 0) 0 := by
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using hd1.fun_pow 2
  have hdiv : HasDerivAt (fun u => -(deriv h u) / (h u) ^ 2)
      ((-(iteratedDeriv 2 h 0) * (h 0) ^ 2 - (-(deriv h 0)) * (2 * h 0 * deriv h 0)) /
        ((h 0) ^ 2) ^ 2) 0 :=
    hd2.fun_neg.fun_div hsq (pow_ne_zero 2 h0)
  rw [hdiv.deriv]
  field_simp [h0]
  ring

lemma iteratedDeriv_two_mul_zero {g : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (h0W : (0 : ℂ) ∈ W)
    (hg : DifferentiableOn ℂ g W) (μ : ℂ) :
    iteratedDeriv 2 (fun u => g (μ * u)) 0 = μ ^ 2 * iteratedDeriv 2 g 0 := by
  have hVu_open : IsOpen {u : ℂ | μ * u ∈ W} := hW.preimage (continuous_const.mul continuous_id)
  have h0Vu : (0 : ℂ) ∈ {u : ℂ | μ * u ∈ W} := by simpa using h0W
  have hev_d1 : (fun u => deriv (fun v => g (μ * v)) u) =ᶠ[𝓝 (0 : ℂ)]
      (fun u => μ * deriv g (μ * u)) := by
    filter_upwards [hVu_open.mem_nhds h0Vu] with u hu
    have hd := (hg.differentiableAt (hW.mem_nhds hu)).hasDerivAt.comp u
      ((hasDerivAt_id u).const_mul μ)
    simpa [Function.comp_def, mul_comm] using hd.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d1.deriv_eq]
  have hd_dg : DifferentiableAt ℂ (deriv g) (μ * 0) := by
    simpa using (hg.deriv hW).differentiableAt (hW.mem_nhds h0W)
  have hd2 := (hd_dg.hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul μ)).const_mul μ
  have hd2' : deriv (fun u => μ * deriv g (μ * u)) 0 = μ * (deriv (deriv g) 0 * (μ * 1)) := by
    simpa [Function.comp_def, mul_zero] using hd2.deriv
  rw [hd2', iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-! ### 2. Complex projective line `CP1 = OnePoint ℂ` and `M = CP1 × CP1` -/

abbrev E1 : Type := EuclideanSpace ℂ (Fin 1)
abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)
abbrev CP1 : Type := OnePoint ℂ

/-- Continuous linear equivalence `ℂ ≃L[ℂ] EuclideanSpace ℂ (Fin 1)`. -/
noncomputable def e1 : ℂ ≃L[ℂ] E1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans
    (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).symm.toContinuousLinearEquiv

lemma e1_apply (z : ℂ) : (e1 z : E1) 0 = z := rfl
lemma e1_symm_apply (v : E1) : e1.symm v = v 0 := rfl

/-- Continuous linear equivalence `ℂ × ℂ ≃L[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def e2C : (ℂ × ℂ) ≃L[ℂ] E2 :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> rfl
      left_inv := fun p => by ext <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl })

/-- Continuous linear equivalence `E1 × E1 ≃L[ℂ] E2`. -/
noncomputable def e2 : (E1 × E1) ≃L[ℂ] E2 :=
  (e1.symm.prodCongr e1.symm).trans e2C

lemma e2_apply_fst (u v : E1) : (e2 (u, v) : E2) 0 = u 0 := rfl
lemma e2_apply_snd (u v : E1) : (e2 (u, v) : E2) 1 = v 0 := rfl

/-- The standard affine chart `U₀ = {x ≠ ∞} → E1` on `CP1`. -/
noncomputable def chart0 : OpenPartialHomeomorph CP1 E1 where
  toFun
    | OnePoint.infty => 0
    | OnePoint.some z => e1 z
  invFun v := OnePoint.some (e1.symm v)
  source := {x : CP1 | x ≠ OnePoint.infty}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := OnePoint.coe_ne_infty _
  left_inv' x hx := by
    cases x with
    | none => exact absurd rfl hx
    | some z =>
      change OnePoint.some (e1.symm (e1 z)) = OnePoint.some z
      rw [e1.symm_apply_apply]
  right_inv' v _ := by simp
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : ({x : CP1 | x ≠ OnePoint.infty}.domRestrict fun x : CP1 =>
        match x with | none => (0 : E1) | some z => e1 z) =
        e1 ∘ (fun y : {x : CP1 | x ≠ OnePoint.infty} =>
          match y.1 with | none => 0 | some z => z) := by
      ext ⟨x, hx⟩
      cases x with
      | none => exact absurd rfl hx
      | some z => rfl
    rw [hcomp]
    refine e1.continuous.comp ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨x, hx⟩
    cases x with
    | none => exact absurd rfl hx
    | some z =>
      have hemb : Topology.IsOpenEmbedding (OnePoint.some : ℂ → CP1) := OnePoint.isOpenEmbedding_coe
      rw [ContinuousAt, nhds_induced]
      have hsub : Filter.map (fun y : {x : CP1 | x ≠ OnePoint.infty} =>
          match y.1 with | none => (0 : ℂ) | some w => w)
          (Filter.comap Subtype.val (𝓝 (OnePoint.some z))) ≤ 𝓝 z := by
        intro s hs
        rw [Filter.mem_map, Filter.mem_comap]
        refine ⟨OnePoint.some '' s, hemb.isOpenMap.image_mem_nhds hs, ?_⟩
        rintro ⟨y, hy⟩ ⟨w, hw, rfl⟩
        exact hw
      exact hsub
  continuousOn_invFun := (OnePoint.continuous_coe.comp e1.symm.continuous).continuousOn

/-- The chart at infinity `U_∞ = {x ≠ some 0} → E1` on `CP1`. -/
noncomputable def chartInf : OpenPartialHomeomorph CP1 E1 where
  toFun
    | OnePoint.infty => 0
    | OnePoint.some z => e1 z⁻¹
  invFun v := if e1.symm v = 0 then OnePoint.infty else OnePoint.some (e1.symm v)⁻¹
  source := {x : CP1 | x ≠ OnePoint.some 0}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' v _ := by
    split_ifs with h
    · exact OnePoint.infty_ne_coe _
    · intro heq
      have h0 : (e1.symm v)⁻¹ = 0 := OnePoint.coe_injective heq
      exact h (inv_eq_zero.mp h0)
  left_inv' x hx := by
    cases x with
    | none =>
      change (if e1.symm 0 = 0 then OnePoint.infty else _) = OnePoint.infty
      simp
    | some z =>
      have hz : z ≠ 0 := fun h => hx (congrArg OnePoint.some h)
      change (if e1.symm (e1 z⁻¹) = 0 then OnePoint.infty else OnePoint.some (e1.symm (e1 z⁻¹))⁻¹) =
        OnePoint.some z
      rw [e1.symm_apply_apply, if_neg (inv_ne_zero hz), inv_inv]
  right_inv' v _ := by
    by_cases h : e1.symm v = 0
    · simp only [if_pos h]
      have : v = 0 := e1.symm.injective (by simpa using h)
      simp [this]
    · simp [h]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    cases x with
    | none =>
      refine ContinuousAt.continuousWithinAt ?_
      change Tendsto (fun x : CP1 => match x with | none => (0 : E1) | some z => e1 z⁻¹)
        (𝓝 OnePoint.infty) (𝓝 0)
      intro s hs
      have h0 : (0 : E1) = e1 0 := (map_zero e1).symm
      rw [h0] at hs
      have hs' : e1 ⁻¹' s ∈ 𝓝 (0 : ℂ) := e1.continuous.continuousAt hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs'
      have hmem : (OnePoint.some '' closedBall (0 : ℂ) (ε⁻¹ + 1))ᶜ ∈ 𝓝 (OnePoint.infty : CP1) :=
        OnePoint.hasBasis_nhds_infty.mem_iff.mpr
          ⟨closedBall (0 : ℂ) (ε⁻¹ + 1), ⟨isClosed_closedBall, isCompact_closedBall 0 _⟩, by
            rintro _ (⟨z, hz, rfl⟩ | rfl)
            · rintro ⟨w, hw, heq⟩
              exact hz (OnePoint.coe_injective heq ▸ hw)
            · rintro ⟨w, _, heq⟩
              exact OnePoint.coe_ne_infty w heq⟩
      rw [Filter.mem_map]
      refine Filter.mem_of_superset hmem ?_
      intro y hy
      cases y with
      | none =>
        exact hball (mem_ball_self hε)
      | some z =>
        have hnot : z ∉ closedBall (0 : ℂ) (ε⁻¹ + 1) := fun h => hy ⟨z, h, rfl⟩
        rw [mem_closedBall_zero_iff, not_le] at hnot
        have hzpos : 0 < ‖z‖ := lt_trans (by positivity) hnot
        have hinv : z⁻¹ ∈ ball (0 : ℂ) ε := by
          rw [mem_ball_zero_iff, norm_inv]
          have hgt : ε⁻¹ < ‖z‖ := by linarith
          exact (inv_lt_iff_one_lt_mul₀ hzpos).mpr
            (by rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ hε).mp hgt)
        exact hball hinv
    | some z =>
      have hz : z ≠ 0 := fun h => hx (congrArg OnePoint.some h)
      refine ContinuousAt.continuousWithinAt ?_
      have hemb : Topology.IsOpenEmbedding (OnePoint.some : ℂ → CP1) := OnePoint.isOpenEmbedding_coe
      have hcont_at : ContinuousAt (fun w : ℂ => e1 w⁻¹) z :=
        e1.continuous.continuousAt.comp (continuousAt_inv₀ hz)
      change Tendsto (fun x : CP1 => match x with | none => (0 : E1) | some w => e1 w⁻¹)
        (𝓝 (OnePoint.some z)) (𝓝 (e1 z⁻¹))
      intro s hs
      have hs' : (fun w : ℂ => e1 w⁻¹) ⁻¹' s ∈ 𝓝 z := hcont_at hs
      rw [Filter.mem_map]
      refine Filter.mem_of_superset (hemb.isOpenMap.image_mem_nhds hs') ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hw
  continuousOn_invFun := by
    intro v _
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : e1.symm v = 0
    · have hv0 : v = 0 := e1.symm.injective (by simpa using h)
      subst hv0
      have hf0 : (if e1.symm (0 : E1) = 0 then OnePoint.infty else OnePoint.some (e1.symm (0 : E1))⁻¹) =
          OnePoint.infty := by simp
      rw [ContinuousAt, hf0]
      intro s hs
      obtain ⟨K, ⟨_, hK⟩, hKsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hs
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      set R' : ℝ := max R 0 + 1
      have hR' : 0 < R' := by positivity
      have hopen : IsOpen {u : E1 | ‖e1.symm u‖ < R'⁻¹} :=
        isOpen_lt (continuous_norm.comp e1.symm.continuous) continuous_const
      rw [Filter.mem_map]
      refine Filter.mem_of_superset (hopen.mem_nhds (by simp [hR'])) ?_
      intro u hu
      by_cases hu0 : e1.symm u = 0
      · simp only [Set.mem_preimage, if_pos hu0]
        exact hKsub (by simp)
      · simp only [Set.mem_preimage, if_neg hu0]
        apply hKsub
        refine Or.inl ⟨(e1.symm u)⁻¹, ?_, rfl⟩
        intro hwK
        have hle : ‖(e1.symm u)⁻¹‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hwK
        have hpos : 0 < ‖e1.symm u‖ := norm_pos_iff.mpr hu0
        have hlt : R' < ‖(e1.symm u)⁻¹‖ := by
          rw [norm_inv, ← one_div, lt_div_iff₀ hpos]
          have h1 : ‖e1.symm u‖ * R' < 1 := by
            have := mul_lt_mul_of_pos_right hu hR'
            rwa [inv_mul_cancel₀ hR'.ne'] at this
          linarith
        have hle' : R < R' := by dsimp [R']; linarith [le_max_left R 0]
        linarith
    · have hcont : ContinuousAt (fun u : E1 => OnePoint.some (e1.symm u)⁻¹) v :=
        OnePoint.continuous_coe.continuousAt.comp ((continuousAt_inv₀ h).comp e1.symm.continuous.continuousAt)
      refine hcont.congr ?_
      have hopen : IsOpen {u : E1 | e1.symm u ≠ 0} := isOpen_ne.preimage e1.symm.continuous
      filter_upwards [hopen.mem_nhds h] with u hu
      simp [hu]

/-- Second-countability of `CP1 = OnePoint ℂ` (covered by 2 open sets homeomorphic to `E1`). -/
instance instSecondCountableCP1 : SecondCountableTopology CP1 := by
  have h1 : SecondCountableTopology (chart0.source : Set CP1) :=
    chart0.toHomeomorphSourceTarget.secondCountableTopology
  have h2 : SecondCountableTopology (chartInf.source : Set CP1) :=
    chartInf.toHomeomorphSourceTarget.secondCountableTopology
  have hcov : (chart0.source : Set CP1) ∪ chartInf.source = Set.univ := by
    ext x
    cases x with
    | none =>
      refine ⟨fun _ => trivial, fun _ => Or.inr (OnePoint.infty_ne_coe 0)⟩
    | some z =>
      refine ⟨fun _ => trivial, fun _ => Or.inl (OnePoint.coe_ne_infty z)⟩
  obtain ⟨B₁, hB₁c, _, hB₁⟩ := TopologicalSpace.exists_countable_basis (chart0.source : Set CP1)
  obtain ⟨B₂, hB₂c, _, hB₂⟩ := TopologicalSpace.exists_countable_basis (chartInf.source : Set CP1)
  let B : Set (Set CP1) := (Subtype.val '' ·) '' B₁ ∪ (Subtype.val '' ·) '' B₂
  have hBc : B.Countable := (hB₁c.image _).union (hB₂c.image _)
  have hBasis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact chart0.open_source.isOpenMap_subtype_val t (hB₁.isOpen ht)
      · exact chartInf.open_source.isOpenMap_subtype_val t (hB₂.isOpen ht)
    · intro x U hxU hU
      by_cases hx0 : x ∈ chart0.source
      · have hU1 : IsOpen ((Subtype.val : chart0.source → CP1) ⁻¹' U) :=
          hU.preimage continuous_subtype_val
        obtain ⟨t, htB, hxt, htU⟩ := hB₁.exists_subset_of_mem_open
          (show (⟨x, hx0⟩ : chart0.source) ∈ _ from hxU) hU1
        refine ⟨Subtype.val '' t, Or.inl ⟨t, htB, rfl⟩, ⟨⟨x, hx0⟩, hxt, rfl⟩, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact htU hy
      · have hxI : x ∈ chartInf.source := by
          have : x ∈ chart0.source ∪ chartInf.source := by rw [hcov]; trivial
          exact this.resolve_left hx0
        have hU2 : IsOpen ((Subtype.val : chartInf.source → CP1) ⁻¹' U) :=
          hU.preimage continuous_subtype_val
        obtain ⟨t, htB, hxt, htU⟩ := hB₂.exists_subset_of_mem_open
          (show (⟨x, hxI⟩ : chartInf.source) ∈ _ from hxU) hU2
        refine ⟨Subtype.val '' t, Or.inr ⟨t, htB, rfl⟩, ⟨⟨x, hxI⟩, hxt, rfl⟩, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact htU hy
  exact ⟨⟨B, hBc, hBasis.eq_generateFrom⟩⟩

/-- `ChartedSpace E1 CP1` with the two standard charts `chart0` and `chartInf`. -/
noncomputable instance instChartedSpaceCP1 : ChartedSpace E1 CP1 where
  atlas := {chart0, chartInf}
  chartAt x := if x = OnePoint.infty then chartInf else chart0
  mem_chart_source x := by
    split_ifs with h
    · subst h; simp [chartInf]
    · simp [chart0, h]
  chart_mem_atlas x := by
    split_ifs <;> simp

lemma contDiffOn_chart_transition (c₁ c₂ : OpenPartialHomeomorph CP1 E1)
    (h₁ : c₁ = chart0 ∨ c₁ = chartInf) (h₂ : c₂ = chart0 ∨ c₂ = chartInf) :
    ContDiffOn ℂ ω (c₁.symm ≫ₕ c₂) (c₁.symm ≫ₕ c₂).source := by
  have hinv_cd : ContDiffOn ℂ ω (fun v : E1 => e1 (e1.symm v)⁻¹) {v : E1 | e1.symm v ≠ 0} := by
    refine e1.contDiff.contDiffOn.comp ?_ (mapsTo_univ _ _)
    refine (contDiffOn_inv (𝕜 := ℂ) (n := ω)).comp e1.symm.contDiff.contDiffOn ?_
    intro v hv; exact hv
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · refine contDiffOn_id.congr fun v _ => ?_
    change chart0 (chart0.symm v) = v
    exact chart0.right_inv trivial
  · refine hinv_cd.congr_mono (fun v _ => ?_) (fun v hv => ?_)
    · change chartInf (chart0.symm v) = e1 (e1.symm v)⁻¹
      rfl
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        chart0, chartInf, mem_inter_iff, mem_univ, true_and, mem_preimage, mem_ofPred_eq] at hv ⊢
      intro h0
      exact hv (congrArg OnePoint.some h0)
  · refine hinv_cd.congr_mono (fun v hv => ?_) (fun v hv => ?_)
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        chart0, chartInf, mem_inter_iff, mem_univ, true_and, mem_preimage, mem_ofPred_eq] at hv
      have hne : e1.symm v ≠ 0 := by
        intro h0
        have : (if e1.symm v = 0 then OnePoint.infty else OnePoint.some (e1.symm v)⁻¹) = OnePoint.infty :=
          if_pos h0
        exact hv this
      change chart0 (if e1.symm v = 0 then OnePoint.infty else OnePoint.some (e1.symm v)⁻¹) =
        e1 (e1.symm v)⁻¹
      rw [if_neg hne]
      rfl
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        chart0, chartInf, mem_inter_iff, mem_univ, true_and, mem_preimage, mem_ofPred_eq] at hv ⊢
      intro h0
      have : (if e1.symm v = 0 then OnePoint.infty else OnePoint.some (e1.symm v)⁻¹) = OnePoint.infty :=
        if_pos h0
      exact hv this
  · refine contDiffOn_id.congr fun v _ => ?_
    change chartInf (chartInf.symm v) = v
    exact chartInf.right_inv trivial

instance instIsManifoldCP1 : IsManifold 𝓘(ℂ, E1) ω CP1 := by
  refine isManifold_of_contDiffOn (I := 𝓘(ℂ, E1)) (n := ω) (M := CP1) fun c₁ c₂ h₁ h₂ => ?_
  change c₁ ∈ ({chart0, chartInf} : Set _) at h₁
  change c₂ ∈ ({chart0, chartInf} : Set _) at h₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  have := contDiffOn_chart_transition c₁ c₂ h₁ h₂
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_source,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.comp_id, Function.id_comp] using this

/-- Product charts on `CP1 × CP1` valued in `E2`. -/
noncomputable def prodChart (c₁ c₂ : OpenPartialHomeomorph CP1 E1) :
    OpenPartialHomeomorph (CP1 × CP1) E2 :=
  (c₁.prod c₂).transHomeomorph e2.toHomeomorph

noncomputable instance instChartedSpaceCP1Prod : ChartedSpace E2 (CP1 × CP1) where
  atlas := {prodChart chart0 chart0, prodChart chart0 chartInf,
    prodChart chartInf chart0, prodChart chartInf chartInf}
  chartAt p := prodChart (chartAt E1 p.1) (chartAt E1 p.2)
  mem_chart_source p := by
    simp only [prodChart, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.prod_source, mem_prod]
    exact ⟨mem_chart_source E1 p.1, mem_chart_source E1 p.2⟩
  chart_mem_atlas p := by
    have h1 : chartAt E1 p.1 = chart0 ∨ chartAt E1 p.1 = chartInf := by
      change (if p.1 = OnePoint.infty then chartInf else chart0) = _ ∨ _
      by_cases h : p.1 = OnePoint.infty
      · exact Or.inr (if_pos h)
      · exact Or.inl (if_neg h)
    have h2 : chartAt E1 p.2 = chart0 ∨ chartAt E1 p.2 = chartInf := by
      change (if p.2 = OnePoint.infty then chartInf else chart0) = _ ∨ _
      by_cases h : p.2 = OnePoint.infty
      · exact Or.inr (if_pos h)
      · exact Or.inl (if_neg h)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

instance instIsManifoldCP1Prod : IsManifold 𝓘(ℂ, E2) ω (CP1 × CP1) := by
  refine isManifold_of_contDiffOn (I := 𝓘(ℂ, E2)) (n := ω) (M := CP1 × CP1) fun C₁ C₂ h₁ h₂ => ?_
  have hmem : ∀ C ∈ atlas E2 (CP1 × CP1),
      ∃ c₁ c₂, (c₁ = chart0 ∨ c₁ = chartInf) ∧ (c₂ = chart0 ∨ c₂ = chartInf) ∧
        C = prodChart c₁ c₂ := by
    intro C hC
    change C ∈ ({prodChart chart0 chart0, prodChart chart0 chartInf,
      prodChart chartInf chart0, prodChart chartInf chartInf} : Set _) at hC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨chart0, chart0, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨chart0, chartInf, Or.inl rfl, Or.inr rfl, rfl⟩
    · exact ⟨chartInf, chart0, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact ⟨chartInf, chartInf, Or.inr rfl, Or.inr rfl, rfl⟩
  obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := hmem C₁ h₁
  obtain ⟨a₂, b₂, ha₂, hb₂, rfl⟩ := hmem C₂ h₂
  have ht1 := contDiffOn_chart_transition a₁ a₂ ha₁ ha₂
  have ht2 := contDiffOn_chart_transition b₁ b₂ hb₁ hb₂
  have hprod : ContDiffOn ℂ ω
      (fun q : E1 × E1 => ((a₁.symm ≫ₕ a₂) q.1, (b₁.symm ≫ₕ b₂) q.2))
      ((a₁.symm ≫ₕ a₂).source ×ˢ (b₁.symm ≫ₕ b₂).source) :=
    (ht1.comp contDiffOn_fst (fun _ h => h.1)).prodMk (ht2.comp contDiffOn_snd (fun _ h => h.2))
  have hcomp : ContDiffOn ℂ ω
      (fun w : E2 => e2 ((a₁.symm ≫ₕ a₂) (e2.symm w).1, (b₁.symm ≫ₕ b₂) (e2.symm w).2))
      (e2.symm ⁻¹' ((a₁.symm ≫ₕ a₂).source ×ˢ (b₁.symm ≫ₕ b₂).source)) :=
    e2.contDiff.contDiffOn.comp (hprod.comp e2.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
      (mapsTo_univ _ _)
  refine hcomp.congr_mono (fun w _ => ?_) (fun w hw => ?_)
  · simp [prodChart, OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.transHomeomorph_apply,
      OpenPartialHomeomorph.transHomeomorph_symm_apply]
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      prodChart, OpenPartialHomeomorph.transHomeomorph_target,
      OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.transHomeomorph_symm_apply,
      OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.prod_target,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, Set.range_id,
      mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true] at hw ⊢
    exact ⟨⟨hw.1.1, hw.2.1⟩, ⟨hw.1.2, hw.2.2⟩⟩

/-- The diagonal embedding `ι : CP1 → CP1 × CP1`. -/
def diagCP1 (x : CP1) : CP1 × CP1 := (x, x)

/-- The first projection retraction `r : CP1 × CP1 → CP1`. -/
def projCP1 (p : CP1 × CP1) : CP1 := p.1

lemma diagCP1_writtenInExtChart (x : CP1) :
    ∀ v : E1, writtenInExtChartAt 𝓘(ℂ, E1) 𝓘(ℂ, E2) x diagCP1 v = e2 (v, v) := by
  intro v
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq, diagCP1]
  change prodChart (chartAt E1 x) (chartAt E1 x)
    ((chartAt E1 x).symm v, (chartAt E1 x).symm v) = e2 (v, v)
  simp [prodChart, OpenPartialHomeomorph.transHomeomorph_apply,
    (chartAt E1 x).right_inv (by
      change v ∈ (if x = OnePoint.infty then chartInf else chart0).target
      split_ifs <;> trivial)]

lemma mdifferentiable_diagCP1 :
    MDifferentiable 𝓘(ℂ, E1) 𝓘(ℂ, E2) diagCP1 := by
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_id.prodMk continuous_id).continuousAt, ?_⟩
  let hlin : E1 →L[ℂ] E2 := e2.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ E1).prod (ContinuousLinearMap.id ℂ E1))
  refine (hlin.differentiableAt.differentiableWithinAt).congr
    (fun v _ => diagCP1_writtenInExtChart x v) (diagCP1_writtenInExtChart x _)

lemma mfderiv_diagCP1_injective (x : CP1) :
    Function.Injective (mfderiv 𝓘(ℂ, E1) 𝓘(ℂ, E2) diagCP1 x) := by
  let hlin : E1 →L[ℂ] E2 := e2.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ E1).prod (ContinuousLinearMap.id ℂ E1))
  have hhas : HasMFDerivAt 𝓘(ℂ, E1) 𝓘(ℂ, E2) diagCP1 x hlin :=
    ⟨(continuous_id.prodMk continuous_id).continuousAt, by
      have heq : writtenInExtChartAt 𝓘(ℂ, E1) 𝓘(ℂ, E2) x diagCP1 = fun v => hlin v :=
        funext (diagCP1_writtenInExtChart x)
      rw [heq]
      exact hlin.hasFDerivAt.hasFDerivWithinAt⟩
  have hmf : mfderiv 𝓘(ℂ, E1) 𝓘(ℂ, E2) diagCP1 x = hlin := hhas.mfderiv
  intro u v huv
  have h1 : hlin u = hlin v := by
    have h1' := congrArg (fun (f : E1 →L[ℂ] E2) => f u) hmf
    have h2' := congrArg (fun (f : E1 →L[ℂ] E2) => f v) hmf
    exact h1'.symm.trans (huv.trans h2')
  have h2 := congrArg (fun w => (e2.symm w).1) h1
  change (e2.symm (e2 (u, u))).1 = (e2.symm (e2 (v, v))).1 at h2
  rw [e2.symm_apply_apply, e2.symm_apply_apply] at h2
  exact h2

lemma mdifferentiable_projCP1 :
    MDifferentiable 𝓘(ℂ, E2) 𝓘(ℂ, E1) projCP1 := by
  intro p
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  let hlin : E2 →L[ℂ] E1 := (ContinuousLinearMap.fst ℂ E1 E1).comp e2.symm.toContinuousLinearMap
  have hwr : ∀ w : E2, writtenInExtChartAt 𝓘(ℂ, E2) 𝓘(ℂ, E1) p projCP1 w = hlin w := by
    intro w
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq, projCP1, hlin,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe]
    change chartAt E1 p.1 ((prodChart (chartAt E1 p.1) (chartAt E1 p.2)).symm w).1 =
      (e2.symm w).1
    simp only [prodChart, OpenPartialHomeomorph.transHomeomorph_symm_apply]
    exact (chartAt E1 p.1).right_inv (by
      change (e2.symm w).1 ∈ (if p.1 = OnePoint.infty then chartInf else chart0).target
      split_ifs <;> trivial)
  exact hlin.differentiableAt.differentiableWithinAt.congr (fun w _ => hwr w) (hwr _)

/-! ### 3. Refutation of a holomorphic tubular neighborhood of `diagCP1(CP1) ⊂ CP1 × CP1` -/

section Refutation

variable {k : ℕ} {N : CP1 → Type}
  [∀ x, AddCommGroup (N x)] [∀ x, Module ℂ (N x)]
  [∀ x, TopologicalSpace (N x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin k)) N)]
  [FiberBundle (EuclideanSpace ℂ (Fin k)) N]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin k)) N]
  [ContMDiffVectorBundle ω (EuclideanSpace ℂ (Fin k)) N 𝓘(ℂ, E1)]
  {U : Set (TotalSpace (EuclideanSpace ℂ (Fin k)) N)}
  {Φ : TotalSpace (EuclideanSpace ℂ (Fin k)) N → CP1 × CP1}
  {Ψ : CP1 × CP1 → TotalSpace (EuclideanSpace ℂ (Fin k)) N}

omit [∀ x, Module ℂ (N x)] [VectorBundle ℂ (EuclideanSpace ℂ (Fin k)) N]
  [ContMDiffVectorBundle ω (EuclideanSpace ℂ (Fin k)) N 𝓘(ℂ, E1)] in
/-- First, any biholomorphism `Φ : U → Φ '' U` forces the bundle rank `k` to equal `1`. -/
lemma rank_eq_one (hU : IsOpen U)
    (h0 : ∀ x : CP1, (⟨x, 0⟩ : TotalSpace (EuclideanSpace ℂ (Fin k)) N) ∈ U)
    (hΦ : MDifferentiableOn (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) 𝓘(ℂ, E2) Φ U)
    (hΦU : IsOpen (Φ '' U))
    (hΨ : MDifferentiableOn 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) Ψ (Φ '' U))
    (hL : Set.LeftInvOn Ψ Φ U)
    (hR : Set.RightInvOn Ψ Φ (Φ '' U)) :
    k = 1 := by
  let p₀ : TotalSpace (EuclideanSpace ℂ (Fin k)) N := ⟨OnePoint.some 0, 0⟩
  have hp₀ : p₀ ∈ U := h0 (OnePoint.some 0)
  have hΦp₀ : Φ p₀ ∈ Φ '' U := mem_image_of_mem Φ hp₀
  have hΦ_at : MDifferentiableAt (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) 𝓘(ℂ, E2) Φ p₀ :=
    hΦ.mdifferentiableAt (hU.mem_nhds hp₀)
  have hΨ_at : MDifferentiableAt 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) Ψ (Φ p₀) :=
    hΨ.mdifferentiableAt (hΦU.mem_nhds hΦp₀)
  have hcompL : (mfderiv 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) Ψ (Φ p₀)).comp
      (mfderiv (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) 𝓘(ℂ, E2) Φ p₀) =
      ContinuousLinearMap.id ℂ _ := by
    rw [← mfderiv_comp p₀ hΨ_at hΦ_at]
    have hev : (Ψ ∘ Φ) =ᶠ[𝓝 p₀] id :=
      Filter.eventually_of_mem (hU.mem_nhds hp₀) fun p hp => hL hp
    rw [hev.mfderiv_eq, mfderiv_id]
  have hcompR : (mfderiv (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) 𝓘(ℂ, E2) Φ p₀).comp
      (mfderiv 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) Ψ (Φ p₀)) =
      ContinuousLinearMap.id ℂ _ := by
    have hΦ_at' : MDifferentiableAt (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) 𝓘(ℂ, E2) Φ (Ψ (Φ p₀)) := by
      rwa [hL hp₀]
    have hcomp := mfderiv_comp (Φ p₀) hΦ_at' hΨ_at
    rw [hL hp₀] at hcomp
    rw [← hcomp]
    have hev : (Φ ∘ Ψ) =ᶠ[𝓝 (Φ p₀)] id :=
      Filter.eventually_of_mem (hΦU.mem_nhds hΦp₀) fun q hq => hR hq
    rw [hev.mfderiv_eq, mfderiv_id]
  let dΦ : (E1 × EuclideanSpace ℂ (Fin k)) →L[ℂ] E2 :=
    mfderiv (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) 𝓘(ℂ, E2) Φ p₀
  let dΨ : E2 →L[ℂ] (E1 × EuclideanSpace ℂ (Fin k)) :=
    mfderiv 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k))) Ψ (Φ p₀)
  let eEquiv : (E1 × EuclideanSpace ℂ (Fin k)) ≃ₗ[ℂ] E2 :=
    LinearEquiv.ofLinearMap dΦ.toLinearMap dΨ.toLinearMap
      (LinearMap.ext fun x => congrArg (fun f => f x) hcompR)
      (LinearMap.ext fun x => congrArg (fun f => f x) hcompL)
  have hrank : Module.finrank ℂ (E1 × EuclideanSpace ℂ (Fin k)) = Module.finrank ℂ E2 :=
    eEquiv.finrank_eq
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at hrank
  omega

end Refutation

section RankOneRefutation

variable {N : CP1 → Type}
  [∀ x, AddCommGroup (N x)] [∀ x, Module ℂ (N x)]
  [∀ x, TopologicalSpace (N x)]
  [TopologicalSpace (TotalSpace E1 N)]
  [FiberBundle E1 N]
  [VectorBundle ℂ E1 N]
  [ContMDiffVectorBundle ω E1 N 𝓘(ℂ, E1)]
  {U : Set (TotalSpace E1 N)}
  {Φ : TotalSpace E1 N → CP1 × CP1}
  {Ψ : CP1 × CP1 → TotalSpace E1 N}

/-- Local holomorphic chart representation of `Φ` around a base point `x₀` in a chart `c` of `CP1`
(either `chart0` or `chartInf`), using `e := trivializationAt E1 N x₀`. -/
noncomputable def localPhi (c : OpenPartialHomeomorph CP1 E1) (x₀ : CP1) (Φ : TotalSpace E1 N → CP1 × CP1) :
    ℂ × ℂ → ℂ × ℂ :=
  fun p =>
    let q := Φ ((trivializationAt E1 N x₀).toOpenPartialHomeomorph.symm (c.symm (e1 p.1), e1 p.2))
    (e1.symm (c q.1), e1.symm (c q.2))

/-- For either chart `c ∈ {chart0, chartInf}` and any `z₀ : ℂ`, `localPhi c (c.symm (e1 z₀)) Φ`
is holomorphic on an open neighborhood of `(z₀, 0)`, fixes `(z, 0) ↦ (z, z)`, and has
`∂_v g₂(z, 0) - ∂_v g₁(z, 0) ≠ 0` near `z₀`. -/
lemma localPhi_props (c : OpenPartialHomeomorph CP1 E1)
    (hc : c = chart0 ∨ c = chartInf)
    (hU : IsOpen U)
    (h0 : ∀ x : CP1, (⟨x, 0⟩ : TotalSpace E1 N) ∈ U)
    (hΦ0 : ∀ x : CP1, Φ ⟨x, 0⟩ = diagCP1 x)
    (hΦ : MDifferentiableOn (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) 𝓘(ℂ, E2) Φ U)
    (hΦU : IsOpen (Φ '' U))
    (hΨ : MDifferentiableOn 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) Ψ (Φ '' U))
    (hL : Set.LeftInvOn Ψ Φ U)
    (hR : Set.RightInvOn Ψ Φ (Φ '' U))
    (z₀ : ℂ) :
    let x₀ := c.symm (e1 z₀)
    ∃ W : Set (ℂ × ℂ), IsOpen W ∧ (z₀, 0) ∈ W ∧
      (∀ p ∈ W, c.symm (e1 p.1) ∈ (trivializationAt E1 N x₀).baseSet ∧
        (trivializationAt E1 N x₀).toOpenPartialHomeomorph.symm (c.symm (e1 p.1), e1 p.2) ∈ U ∧
        (Φ ((trivializationAt E1 N x₀).toOpenPartialHomeomorph.symm (c.symm (e1 p.1), e1 p.2))).1 ∈ c.source ∧
        (Φ ((trivializationAt E1 N x₀).toOpenPartialHomeomorph.symm (c.symm (e1 p.1), e1 p.2))).2 ∈ c.source) ∧
      DifferentiableOn ℂ (localPhi c x₀ Φ) W ∧
      (∀ z : ℂ, (z, 0) ∈ W → localPhi c x₀ Φ (z, 0) = (z, z)) ∧
      (∀ z : ℂ, (z, 0) ∈ W →
        deriv (fun v => (localPhi c x₀ Φ (z, v)).2) 0 -
          deriv (fun v => (localPhi c x₀ Φ (z, v)).1) 0 ≠ 0) := by
  intro x₀
  have : IsManifold (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) ω (TotalSpace E1 N) :=
    Bundle.TotalSpace.isManifold (IB := 𝓘(ℂ, E1)) (F := E1) (E := N)
  have hc_target : ∀ v : E1, v ∈ c.target := by
    intro v; rcases hc with rfl | rfl <;> trivial
  have hc_atlas : c ∈ atlas E1 CP1 := by
    change c ∈ ({chart0, chartInf} : Set _)
    rcases hc with rfl | rfl <;> simp
  have hx₀_src : x₀ ∈ c.source := c.map_target (hc_target (e1 z₀))
  have hc_right : ∀ z : ℂ, c (c.symm (e1 z)) = e1 z := fun z => c.right_inv (hc_target (e1 z))
  let e := trivializationAt E1 N x₀
  let γ : ℂ × ℂ → TotalSpace E1 N := fun p =>
    e.toOpenPartialHomeomorph.symm (c.symm (e1 p.1), e1 p.2)
  have hγ_zero : ∀ z : ℂ, c.symm (e1 z) ∈ e.baseSet → γ (z, 0) = ⟨c.symm (e1 z), 0⟩ := by
    intro z hz
    simp only [γ, map_zero]
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℂ) _ hz, map_zero]
  have hγ0 : γ (z₀, 0) = ⟨x₀, 0⟩ := hγ_zero z₀ (mem_baseSet_trivializationAt E1 N x₀)
  let V₀ : Set (ℂ × ℂ) := {p | c.symm (e1 p.1) ∈ e.baseSet}
  have hV₀_open : IsOpen V₀ := by
    have hcont : Continuous (fun p : ℂ × ℂ => c.symm (e1 p.1)) :=
      c.continuousOn_invFun.comp_continuous (e1.continuous.comp continuous_fst)
        (fun p => hc_target _)
    exact e.open_baseSet.preimage hcont
  have hV₀_mem : (z₀, 0) ∈ V₀ := mem_baseSet_trivializationAt E1 N x₀
  have hγ_cont : ContinuousOn γ V₀ := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ => (c.symm (e1 p.1), e1 p.2)) V₀ :=
      ((c.continuousOn_invFun.comp_continuous (e1.continuous.comp continuous_fst)
        (fun _ => hc_target _)).prodMk (e1.continuous.comp continuous_snd)).continuousOn
    refine e.toOpenPartialHomeomorph.continuousOn_invFun.comp h1 ?_
    intro p hp
    rw [e.target_eq]
    exact ⟨hp, trivial⟩
  have hΦγ_cont : ContinuousOn (Φ ∘ γ) (V₀ ∩ γ ⁻¹' U) :=
    hΦ.continuousOn.comp (hγ_cont.mono inter_subset_left) (fun _ h => h.2)
  let V₁ : Set (ℂ × ℂ) := V₀ ∩ γ ⁻¹' U
  have hV₁_open : IsOpen V₁ := hγ_cont.isOpen_inter_preimage hV₀_open hU
  have hV₁_mem : (z₀, 0) ∈ V₁ := ⟨hV₀_mem, by rw [Set.mem_preimage, hγ0]; exact h0 x₀⟩
  let W : Set (ℂ × ℂ) := V₁ ∩ (Φ ∘ γ) ⁻¹' (c.source ×ˢ c.source)
  have hW_open : IsOpen W :=
    hΦγ_cont.isOpen_inter_preimage hV₁_open (c.open_source.prod c.open_source)
  have hW_mem : (z₀, 0) ∈ W := by
    refine ⟨hV₁_mem, ?_⟩
    simp only [Set.mem_preimage, Function.comp_apply, hγ0, hΦ0 x₀, diagCP1, mem_prod]
    exact ⟨hx₀_src, hx₀_src⟩
  -- Now prove `localPhi c x₀ Φ` is `DifferentiableOn ℂ` on `W`!
  -- Key: `(e.toOpenPartialHomeomorph ≫ₕ c.prod (refl E1))` is a chart of `TotalSpace E1 N` in its
  -- smooth atlas, and `prodChart c c` is a chart of `CP1 × CP1` in its smooth atlas!
  have hγ_mdiff : MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) γ V₀ := by
    intro p hp
    -- At `p ∈ V₀`, the chart `e_chart := e.toOpenPartialHomeomorph ≫ₕ c.prod (refl E1)` is in the
    -- `C^ω` atlas of `TotalSpace E1 N` and maps `γ q ↦ (e1 q.1, e1 q.2)`.
    have hch1 : e.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl E1) ∈
        atlas (ModelProd E1 E1) (TotalSpace E1 N) := by
      have h1 : e.toOpenPartialHomeomorph ∈ atlas (CP1 × E1) (TotalSpace E1 N) :=
        ⟨e, trivialization_mem_atlas E1 N x₀, rfl⟩
      have h2 : c.prod (OpenPartialHomeomorph.refl E1) ∈ atlas (ModelProd E1 E1) (CP1 × E1) := by
        exact Set.mem_image2_of_mem hc_atlas (Set.mem_singleton _)
      exact Set.mem_image2_of_mem h1 h2
    have hmem_src : γ p ∈ (e.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl E1)).source := by
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
        OpenPartialHomeomorph.refl_source, mem_inter_iff, mem_preimage, mem_prod, mem_univ,
        and_true]
      have htar : (c.symm (e1 p.1), e1 p.2) ∈ e.toOpenPartialHomeomorph.target := by
        rw [e.target_eq]; exact ⟨hp, trivial⟩
      refine ⟨e.toOpenPartialHomeomorph.map_target htar, ?_⟩
      rw [e.toOpenPartialHomeomorph.right_inv htar]
      exact c.map_target (hc_target (e1 p.1))
    -- Use `mdifferentiableWithinAt_iff_of_mem_maximalAtlas` with this chart!
    have hmax := (contDiffGroupoid 1 (𝓘(ℂ, E1).prod 𝓘(ℂ, E1))).subset_maximalAtlas hch1
    rw [mdifferentiableWithinAt_iff_of_mem_maximalAtlas
      ((contDiffGroupoid 1 𝓘(ℂ, ℂ × ℂ)).chart_mem_maximalAtlas p) hmax
      (mem_chart_source _ p) hmem_src]
    refine ⟨hγ_cont p hp, ?_⟩
    let hlin : (ℂ × ℂ) →L[ℂ] (E1 × E1) :=
      (e1.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ ℂ ℂ)).prod
        (e1.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ ℂ ℂ))
    refine hlin.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hV₀_open.mem_nhds hp)] with q hq
      have htar : (c.symm (e1 q.1), e1 q.2) ∈ e.toOpenPartialHomeomorph.target := by
        rw [e.target_eq]; exact ⟨hq, trivial⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.trans_apply,
        OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq,
        ModelWithCorners.prod_apply, chartAt_self_eq, γ]
      rw [e.toOpenPartialHomeomorph.right_inv htar]
      change (c (c.symm (e1 q.1)), e1 q.2) = (e1 q.1, e1 q.2)
      rw [hc_right]
    · have htar : (c.symm (e1 p.1), e1 p.2) ∈ e.toOpenPartialHomeomorph.target := by
        rw [e.target_eq]; exact ⟨hp, trivial⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.trans_apply,
        OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq,
        ModelWithCorners.prod_apply, chartAt_self_eq, γ]
      rw [e.toOpenPartialHomeomorph.right_inv htar]
      change (c (c.symm (e1 p.1)), e1 p.2) = (e1 p.1, e1 p.2)
      rw [hc_right]
  have hprodC_atlas : prodChart c c ∈ atlas E2 (CP1 × CP1) := by
    change prodChart c c ∈ ({prodChart chart0 chart0, prodChart chart0 chartInf,
      prodChart chartInf chart0, prodChart chartInf chartInf} : Set _)
    rcases hc with rfl | rfl <;> simp
  have hdiff_W : DifferentiableOn ℂ (localPhi c x₀ Φ) W := by
    intro p hp
    have hpV₀ : p ∈ V₀ := hp.1.1
    have hpU : γ p ∈ U := hp.1.2
    have hΦγ_mdiff : MDifferentiableWithinAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E2) (Φ ∘ γ) Set.univ p :=
      ((hΦ.mdifferentiableAt (hU.mem_nhds hpU)).comp p
        (hγ_mdiff.mdifferentiableAt (hV₀_open.mem_nhds hpV₀))).mdifferentiableWithinAt
    have hmem_src : (Φ ∘ γ) p ∈ (prodChart c c).source := by
      simp only [prodChart, OpenPartialHomeomorph.transHomeomorph_source,
        OpenPartialHomeomorph.prod_source, mem_prod]
      exact hp.2
    have hmax := (contDiffGroupoid 1 𝓘(ℂ, E2)).subset_maximalAtlas hprodC_atlas
    have h1 := (mdifferentiableWithinAt_iff_of_mem_maximalAtlas
      ((contDiffGroupoid 1 𝓘(ℂ, ℂ × ℂ)).chart_mem_maximalAtlas p) hmax
      (mem_chart_source _ p) hmem_src).mp hΦγ_mdiff
    have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => prodChart c c (Φ (γ q))) p := by
      have h2' := h1.2
      simp only [Function.comp_def, OpenPartialHomeomorph.extend_coe, chartAt_self_eq,
        OpenPartialHomeomorph.refl_apply, modelWithCornersSelf_coe, id_eq, Set.range_id] at h2'
      exact h2'.differentiableAt (by simp)
    have h3 : DifferentiableAt ℂ (fun q : ℂ × ℂ => e2C.symm (prodChart c c (Φ (γ q)))) p :=
      e2C.symm.differentiableAt.comp p h2
    have heq : (fun q : ℂ × ℂ => e2C.symm (prodChart c c (Φ (γ q)))) = localPhi c x₀ Φ := by
      ext q <;> rfl
    rw [heq] at h3
    exact h3.differentiableWithinAt
  have hfix : ∀ z : ℂ, (z, 0) ∈ W → localPhi c x₀ Φ (z, 0) = (z, z) := by
    intro z hz
    simp only [localPhi]
    have hγz : e.toOpenPartialHomeomorph.symm (c.symm (e1 z), e1 0) = ⟨c.symm (e1 z), 0⟩ :=
      hγ_zero z hz.1.1
    rw [hγz, hΦ0, diagCP1, hc_right z]
    simp
  -- Nonvanishing of `∂_v g₂(z, 0) - ∂_v g₁(z, 0)` from injectivity of `fderiv ℂ (localPhi c x₀ Φ) (z, 0)`!
  have hnonvan : ∀ z : ℂ, (z, 0) ∈ W →
      deriv (fun v => (localPhi c x₀ Φ (z, v)).2) 0 -
        deriv (fun v => (localPhi c x₀ Φ (z, v)).1) 0 ≠ 0 := by
    intro z hz hzero
    -- First show `fderiv ℂ (localPhi c x₀ Φ) (z, 0)` is injective using `Ψ`!
    set p : ℂ × ℂ := (z, 0)
    have hdiff_p : DifferentiableAt ℂ (localPhi c x₀ Φ) p :=
      hdiff_W.differentiableAt (hW_open.mem_nhds hz)
    -- Construct local left inverse `ψLoc : ℂ × ℂ → ℂ × ℂ` around `(z, z)`!
    let ψLoc : ℂ × ℂ → ℂ × ℂ := fun q =>
      let r := e (Ψ (c.symm (e1 q.1), c.symm (e1 q.2)))
      (e1.symm (c r.1), e1.symm r.2)
    have hψ_at : DifferentiableAt ℂ ψLoc (z, z) := by
      have hq_mem : (c.symm (e1 z), c.symm (e1 z)) ∈ Φ '' U := by
        have : Φ (γ p) = (c.symm (e1 z), c.symm (e1 z)) := by
          rw [hγ_zero z hz.1.1, hΦ0, diagCP1]
        rw [← this]
        exact mem_image_of_mem Φ hz.1.2
      have hΨ_mdiff : MDifferentiableAt 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) Ψ
          (c.symm (e1 z), c.symm (e1 z)) :=
        hΨ.mdifferentiableAt (hΦU.mem_nhds hq_mem)
      have hch1 : e.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl E1) ∈
          atlas (ModelProd E1 E1) (TotalSpace E1 N) :=
        Set.mem_image2_of_mem ⟨e, trivialization_mem_atlas E1 N x₀, rfl⟩
          (Set.mem_image2_of_mem hc_atlas (Set.mem_singleton _))
      have hsrc1 : (c.symm (e1 z), c.symm (e1 z)) ∈ (prodChart c c).source := by
        simp [prodChart, c.map_target (hc_target _)]
      have hsrc2 : Ψ (c.symm (e1 z), c.symm (e1 z)) ∈
          (e.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl E1)).source := by
        have hΨeq : Ψ (c.symm (e1 z), c.symm (e1 z)) = γ p := by
          have : Φ (γ p) = (c.symm (e1 z), c.symm (e1 z)) := by
            rw [hγ_zero z hz.1.1, hΦ0, diagCP1]
          rw [← this]
          exact hL hz.1.2
        rw [hΨeq]
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
          OpenPartialHomeomorph.refl_source, mem_inter_iff, mem_preimage, mem_prod, mem_univ,
          and_true]
        have htar : (c.symm (e1 z), e1 0) ∈ e.toOpenPartialHomeomorph.target := by
          rw [e.target_eq]; exact ⟨hz.1.1, trivial⟩
        refine ⟨e.toOpenPartialHomeomorph.map_target htar, ?_⟩
        rw [e.toOpenPartialHomeomorph.right_inv htar]
        exact c.map_target (hc_target _)
      have hmax1 := (contDiffGroupoid 1 𝓘(ℂ, E2)).subset_maximalAtlas hprodC_atlas
      have hmax2 := (contDiffGroupoid 1 (𝓘(ℂ, E1).prod 𝓘(ℂ, E1))).subset_maximalAtlas hch1
      have hm := (mdifferentiableWithinAt_iff_of_mem_maximalAtlas (s := Set.univ) hmax1 hmax2 hsrc1 hsrc2).mp
        hΨ_mdiff.mdifferentiableWithinAt
      have hpt : (prodChart c c) (c.symm (e1 z), c.symm (e1 z)) = e2C (z, z) := by
        simp [prodChart, OpenPartialHomeomorph.transHomeomorph_apply, hc_right, e2, e2C]
      have hd_e2 : DifferentiableAt ℂ
          ((e.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl E1)) ∘ Ψ ∘
            (prodChart c c).symm) (e2C (z, z)) := by
        have hm2 := hm.2
        simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
          Set.preimage_univ, Set.univ_inter, differentiableWithinAt_univ, Function.comp_id,
          Function.id_comp, hpt] at hm2
        exact hm2
      have hcomp := ((e1.symm.toContinuousLinearMap.prodMap e1.symm.toContinuousLinearMap).differentiableAt.comp
        _ (hd_e2.comp (z, z) e2C.differentiableAt))
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      have hsymm : e2.toHomeomorph.symm (e2C q) = (e1 q.1, e1 q.2) := by
        change e2.symm (e2C q) = (e1 q.1, e1 q.2)
        simp [e2]
      simp only [Function.comp_apply, prodChart, OpenPartialHomeomorph.transHomeomorph_symm_apply,
        OpenPartialHomeomorph.prod_symm_apply, OpenPartialHomeomorph.trans_apply,
        OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, ψLoc, hsymm]
      rfl
    have hleft_ev : (ψLoc ∘ localPhi c x₀ Φ) =ᶠ[𝓝 p] id := by
      filter_upwards [hW_open.mem_nhds hz] with q hq
      simp only [Function.comp_apply, ψLoc, localPhi, id_eq]
      have hq1 : (Φ (γ q)).1 ∈ c.source := hq.2.1
      have hq2 : (Φ (γ q)).2 ∈ c.source := hq.2.2
      have hc1 : c.symm (e1 (e1.symm (c (Φ (γ q)).1))) = (Φ (γ q)).1 := by
        rw [e1.apply_symm_apply, c.left_inv hq1]
      have hc2 : c.symm (e1 (e1.symm (c (Φ (γ q)).2))) = (Φ (γ q)).2 := by
        rw [e1.apply_symm_apply, c.left_inv hq2]
      have hqU : γ q ∈ U := hq.1.2
      have hpair : ((Φ (γ q)).1, (Φ (γ q)).2) = Φ (γ q) := Prod.mk.eta
      change (e1.symm (c (e (Ψ (c.symm (e1 (e1.symm (c (Φ (γ q)).1))),
        c.symm (e1 (e1.symm (c (Φ (γ q)).2)))))).1),
        e1.symm (e (Ψ (c.symm (e1 (e1.symm (c (Φ (γ q)).1))),
        c.symm (e1 (e1.symm (c (Φ (γ q)).2)))))).2) = q
      rw [hc1, hc2, hpair, hL hqU]
      have htar : (c.symm (e1 q.1), e1 q.2) ∈ e.toOpenPartialHomeomorph.target := by
        rw [e.target_eq]; exact ⟨hq.1.1, trivial⟩
      change (e1.symm (c (e.toOpenPartialHomeomorph (e.toOpenPartialHomeomorph.symm (c.symm (e1 q.1), e1 q.2))).1),
        e1.symm (e.toOpenPartialHomeomorph (e.toOpenPartialHomeomorph.symm (c.symm (e1 q.1), e1 q.2))).2) = q
      rw [e.toOpenPartialHomeomorph.right_inv htar, hc_right]
      simp
    have hcomp_fd : (fderiv ℂ ψLoc (z, z)).comp (fderiv ℂ (localPhi c x₀ Φ) p) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have hfixp : localPhi c x₀ Φ p = (z, z) := hfix z hz
      rw [← hfixp] at hψ_at ⊢
      rw [← fderiv_comp p hψ_at hdiff_p, hleft_ev.fderiv_eq, fderiv_id]
    set a : ℂ := deriv (fun v => (localPhi c x₀ Φ (z, v)).1) 0
    have ha2 : deriv (fun v => (localPhi c x₀ Φ (z, v)).2) 0 = a := sub_eq_zero.mp hzero
    have hdx : fderiv ℂ (localPhi c x₀ Φ) p (1, 0) = (1, 1) := by
      have hcurve : HasDerivAt (fun w : ℂ => localPhi c x₀ Φ (w, 0)) (1, 1) z := by
        have hev : (fun w : ℂ => localPhi c x₀ Φ (w, 0)) =ᶠ[𝓝 z] (fun w : ℂ => (w, w)) := by
          have hcont : Continuous (fun w : ℂ => (w, (0 : ℂ))) := continuous_id.prodMk continuous_const
          filter_upwards [hcont.continuousAt (hW_open.mem_nhds hz)] with w hw
          exact hfix w hw
        exact (hasDerivAt_id z |>.prodMk (hasDerivAt_id z)).congr_of_eventuallyEq hev
      have hchain : HasDerivAt (fun w : ℂ => localPhi c x₀ Φ (w, 0))
          ((fderiv ℂ (localPhi c x₀ Φ) p) (1, 0)) z := by
        simpa [Function.comp_def] using
          hdiff_p.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
      exact hchain.unique hcurve
    have hdv : fderiv ℂ (localPhi c x₀ Φ) p (0, 1) = (a, a) := by
      have hd1 : HasDerivAt (fun v : ℂ => (localPhi c x₀ Φ (z, v)).1) a 0 :=
        ((differentiableAt_fst.comp _ hdiff_p).comp 0
          ((differentiableAt_const z).prodMk differentiableAt_id)).hasDerivAt
      have hd2 : HasDerivAt (fun v : ℂ => (localPhi c x₀ Φ (z, v)).2) a 0 := by
        rw [← ha2]
        exact ((differentiableAt_snd.comp _ hdiff_p).comp 0
          ((differentiableAt_const z).prodMk differentiableAt_id)).hasDerivAt
      have hchain : HasDerivAt (fun v : ℂ => localPhi c x₀ Φ (z, v))
          ((fderiv ℂ (localPhi c x₀ Φ) p) (0, 1)) 0 :=
        hdiff_p.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 z).prodMk (hasDerivAt_id 0))
      exact hchain.unique (hd1.prodMk hd2)
    have hker : fderiv ℂ (localPhi c x₀ Φ) p (a, -1) = 0 := by
      have hvec : (a, (-1 : ℂ)) = a • ((1 : ℂ), (0 : ℂ)) + (-1 : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, hdx, hdv]
      ext <;> simp
    have hzero_vec : ((a, (-1 : ℂ)) : ℂ × ℂ) = 0 := by
      have := congrArg (fun f => f (a, (-1 : ℂ))) hcomp_fd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hker, map_zero] at this
      exact this.symm
    have : (-1 : ℂ) = 0 := congrArg Prod.snd hzero_vec
    norm_num at this
  exact ⟨W, hW_open, hW_mem, fun p hp => ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩, hdiff_W, hfix, hnonvan⟩

/-- Canonical normalized fiber vector in `N (c.symm (e1 z))` for chart `c`. -/
noncomputable def normVec (c : OpenPartialHomeomorph CP1 E1) (Φ : TotalSpace E1 N → CP1 × CP1)
    (z : ℂ) : N (c.symm (e1 z)) :=
  let x := c.symm (e1 z)
  let e := trivializationAt E1 N x
  let d := deriv (fun v => (localPhi c x Φ (z, v)).2) 0 -
    deriv (fun v => (localPhi c x Φ (z, v)).1) 0
  d⁻¹ • (e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm (e1 1)

/-- Normalized chart map `f(z, w) = (c × c)(Φ ⟨c.symm (e1 z), w • normVec c Φ z⟩)` in `ℂ × ℂ`. -/
noncomputable def normPhi (c : OpenPartialHomeomorph CP1 E1) (Φ : TotalSpace E1 N → CP1 × CP1)
    (p : ℂ × ℂ) : ℂ × ℂ :=
  let q := Φ ⟨c.symm (e1 p.1), p.2 • normVec c Φ p.1⟩
  (e1.symm (c q.1), e1.symm (c q.2))

/-- `normPhi c Φ` is holomorphic on an open neighborhood of `(z₀, 0)` for every `z₀ : ℂ`,
fixes `(z, 0) ↦ (z, z)`, and satisfies `∂_w f₂(z, 0) - ∂_w f₁(z, 0) = 1`. -/
lemma normPhi_holomorphic (c : OpenPartialHomeomorph CP1 E1)
    (hc : c = chart0 ∨ c = chartInf)
    (hU : IsOpen U)
    (h0 : ∀ x : CP1, (⟨x, 0⟩ : TotalSpace E1 N) ∈ U)
    (hΦ0 : ∀ x : CP1, Φ ⟨x, 0⟩ = diagCP1 x)
    (hΦ : MDifferentiableOn (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) 𝓘(ℂ, E2) Φ U)
    (hΦU : IsOpen (Φ '' U))
    (hΨ : MDifferentiableOn 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) Ψ (Φ '' U))
    (hL : Set.LeftInvOn Ψ Φ U)
    (hR : Set.RightInvOn Ψ Φ (Φ '' U))
    (z₀ : ℂ) :
    ∃ W' : Set (ℂ × ℂ), IsOpen W' ∧ (z₀, 0) ∈ W' ∧
      DifferentiableOn ℂ (normPhi c Φ) W' ∧
      (∀ z : ℂ, (z, 0) ∈ W' → normPhi c Φ (z, 0) = (z, z)) ∧
      (∀ z : ℂ, (z, 0) ∈ W' →
        deriv (fun w => (normPhi c Φ (z, w)).2) 0 -
          deriv (fun w => (normPhi c Φ (z, w)).1) 0 = 1) := by
  set x₀ := c.symm (e1 z₀)
  obtain ⟨W, hW_open, hW_mem, hW_in, hdiff_W, hfix, hnonvan⟩ :=
    localPhi_props c hc hU h0 hΦ0 hΦ hΦU hΨ hL hR z₀
  let e₀ := trivializationAt E1 N x₀
  -- Define `a_diff z := ∂_v (localPhi c x₀ Φ).2 (z, 0) - ∂_v (localPhi c x₀ Φ).1 (z, 0)`
  let a₁ : ℂ → ℂ := fun z => deriv (fun v => (localPhi c x₀ Φ (z, v)).1) 0
  let a₂ : ℂ → ℂ := fun z => deriv (fun v => (localPhi c x₀ Φ (z, v)).2) 0
  let aDiff : ℂ → ℂ := fun z => a₂ z - a₁ z
  -- For every `z` with `(z, 0) ∈ W`, show `normVec c Φ z = (aDiff z)⁻¹ • e₀.symmL (c.symm (e1 z)) (e1 1)`!
  have hvec_eq : ∀ z : ℂ, (hz : (z, 0) ∈ W) →
      normVec c Φ z = (aDiff z)⁻¹ •
        (e₀.continuousLinearEquivAt ℂ (c.symm (e1 z)) (hW_in (z, 0) hz).1).symm (e1 1) := by
    intro z hz
    set x := c.symm (e1 z)
    have hx_base : x ∈ e₀.baseSet := (hW_in (z, 0) hz).1
    let e := trivializationAt E1 N x
    let u : ℂ := e1.symm ((e₀.continuousLinearEquivAt ℂ x hx_base)
      ((e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm (e1 1)))
    have hbasis : (e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm (e1 1) =
        u • (e₀.continuousLinearEquivAt ℂ x hx_base).symm (e1 1) := by
      have h1 : e1 u = (e₀.continuousLinearEquivAt ℂ x hx_base)
          ((e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm (e1 1)) :=
        e1.apply_symm_apply _
      have h2 : u • e1 1 = e1 u := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [← map_smul, h2, h1, ContinuousLinearEquiv.symm_apply_apply]
    have hrel : ∀ v : ℂ, localPhi c x Φ (z, v) = localPhi c x₀ Φ (z, u * v) := by
      intro v
      simp only [localPhi]
      have hmk1 : e.toOpenPartialHomeomorph.symm (x, e1 v) =
          ⟨x, (e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm (e1 v)⟩ :=
        e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℂ) x
          (mem_baseSet_trivializationAt E1 N x) (e1 v)
      have hmk2 : e₀.toOpenPartialHomeomorph.symm (x, e1 (u * v)) =
          ⟨x, (e₀.continuousLinearEquivAt ℂ x hx_base).symm (e1 (u * v))⟩ :=
        e₀.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℂ) x hx_base (e1 (u * v))
      have hfv : (e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm (e1 v) =
          (e₀.continuousLinearEquivAt ℂ x hx_base).symm (e1 (u * v)) := by
        have hv1 : e1 v = v • e1 1 := by rw [← map_smul, smul_eq_mul, mul_one]
        have huv1 : e1 (u * v) = (v * u) • e1 1 := by rw [← map_smul, smul_eq_mul, mul_one, mul_comm]
        rw [hv1, map_smul, hbasis, smul_smul, huv1, map_smul]
      rw [hmk1, hmk2, hfv]
    have hdiff_z : DifferentiableAt ℂ (fun w => localPhi c x₀ Φ (z, w)) 0 :=
      (hdiff_W.differentiableAt (hW_open.mem_nhds hz)).comp 0
        ((differentiableAt_const z).prodMk differentiableAt_id)
    have hd1 : deriv (fun v => (localPhi c x Φ (z, v)).1) 0 = u * a₁ z := by
      have h1 : (fun v => (localPhi c x Φ (z, v)).1) =
          fun v => (localPhi c x₀ Φ (z, u * v)).1 := funext fun v => congrArg Prod.fst (hrel v)
      rw [h1]
      have hfst : HasDerivAt (fun w => (localPhi c x₀ Φ (z, w)).1) (a₁ z) (u * 0) := by
        rw [mul_zero]
        exact hdiff_z.fst.hasDerivAt
      have hchain := hfst.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul u)
      have hcd := hchain.deriv
      dsimp only [Function.comp_def] at hcd
      rw [hcd, mul_one, mul_comm]
    have hd2 : deriv (fun v => (localPhi c x Φ (z, v)).2) 0 = u * a₂ z := by
      have h2 : (fun v => (localPhi c x Φ (z, v)).2) =
          fun v => (localPhi c x₀ Φ (z, u * v)).2 := funext fun v => congrArg Prod.snd (hrel v)
      rw [h2]
      have hsnd : HasDerivAt (fun w => (localPhi c x₀ Φ (z, w)).2) (a₂ z) (u * 0) := by
        rw [mul_zero]
        exact hdiff_z.snd.hasDerivAt
      have hchain := hsnd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul u)
      have hcd := hchain.deriv
      dsimp only [Function.comp_def] at hcd
      rw [hcd, mul_one, mul_comm]
    have hd_eq : deriv (fun v => (localPhi c x Φ (z, v)).2) 0 -
        deriv (fun v => (localPhi c x Φ (z, v)).1) 0 = u * aDiff z := by
      rw [hd2, hd1]; simp only [aDiff]; ring
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h0' : (e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm (e1 1) = 0 := by
        rw [hbasis, hu0, zero_smul]
      have h1' : e1 1 = 0 :=
        (e.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt E1 N x)).symm.injective
          (h0'.trans (map_zero _).symm)
      have h2' : (1 : ℂ) = 0 := e1.injective (h1'.trans (map_zero e1).symm)
      norm_num at h2'
    dsimp only [normVec]
    rw [hd_eq, hbasis, smul_smul, mul_inv, mul_assoc, mul_comm (aDiff z)⁻¹ u, ← mul_assoc,
      inv_mul_cancel₀ hu_ne, one_mul]
  -- Show `aDiff` is holomorphic on `V := {z | (z, 0) ∈ W}`!
  let V : Set ℂ := {z : ℂ | (z, 0) ∈ W}
  have hV_open : IsOpen V := hW_open.preimage (continuous_id.prodMk continuous_const)
  have hV_mem : z₀ ∈ V := hW_mem
  have haDiff_diff : DifferentiableOn ℂ aDiff V := by
    intro z hz
    have hd1 : DifferentiableAt ℂ a₁ z := by
      have h := differentiableAt_iteratedDeriv_snd_zero hW_open hz
        (differentiable_fst.comp_differentiableOn hdiff_W) 1
      simpa [a₁, iteratedDeriv_one] using h
    have hd2 : DifferentiableAt ℂ a₂ z := by
      have h := differentiableAt_iteratedDeriv_snd_zero hW_open hz
        (differentiable_snd.comp_differentiableOn hdiff_W) 1
      simpa [a₂, iteratedDeriv_one] using h
    exact (hd2.sub hd1).differentiableWithinAt
  -- Define `ψ (z, w) := (z, w * (aDiff z)⁻¹)` on `V ×ˢ univ` and pull back `W`!
  let ψ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, p.2 * (aDiff p.1)⁻¹)
  have hψ_diff : DifferentiableOn ℂ ψ (V ×ˢ Set.univ) := by
    intro p hp
    have hd_a : DifferentiableAt ℂ aDiff p.1 := haDiff_diff.differentiableAt (hV_open.mem_nhds hp.1)
    have hne : aDiff p.1 ≠ 0 := hnonvan p.1 hp.1
    have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1) p := differentiableAt_fst
    have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2 * (aDiff q.1)⁻¹) p :=
      differentiableAt_snd.mul ((hd_a.inv hne).comp p differentiableAt_fst)
    exact (h1.prodMk h2).differentiableWithinAt
  let W' : Set (ℂ × ℂ) := (V ×ˢ Set.univ) ∩ ψ ⁻¹' W
  have hW'_open : IsOpen W' :=
    hψ_diff.continuousOn.isOpen_inter_preimage (hV_open.prod isOpen_univ) hW_open
  have hW'_mem : (z₀, 0) ∈ W' := by
    refine ⟨⟨hV_mem, trivial⟩, ?_⟩
    simpa [ψ] using hW_mem
  have hagree : ∀ p ∈ W', normPhi c Φ p = localPhi c x₀ Φ (ψ p) := by
    intro p hp
    simp only [normPhi, localPhi, ψ]
    have hx_base : c.symm (e1 p.1) ∈ e₀.baseSet := (hW_in (p.1, 0) hp.1.1).1
    have hmk : e₀.toOpenPartialHomeomorph.symm (c.symm (e1 p.1), e1 (p.2 * (aDiff p.1)⁻¹)) =
        ⟨c.symm (e1 p.1), (e₀.continuousLinearEquivAt ℂ _ hx_base).symm (e1 (p.2 * (aDiff p.1)⁻¹))⟩ :=
      e₀.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℂ) _ hx_base _
    rw [hmk, hvec_eq p.1 hp.1.1, smul_smul]
    have he1s : e1 (p.2 * (aDiff p.1)⁻¹) = (p.2 * (aDiff p.1)⁻¹) • e1 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [he1s, map_smul]
  refine ⟨W', hW'_open, hW'_mem, ?_, ?_, ?_⟩
  · exact (hdiff_W.comp (hψ_diff.mono inter_subset_left) (fun _ hp => hp.2)).congr
      (fun p hp => hagree p hp)
  · intro z hz
    rw [hagree (z, 0) hz]
    simpa [ψ] using hfix z hz.1.1
  · intro z hz
    have hev : (fun w => normPhi c Φ (z, w)) =ᶠ[𝓝 (0 : ℂ)]
        (fun w => localPhi c x₀ Φ (z, w * (aDiff z)⁻¹)) := by
      have hcont : Continuous (fun w : ℂ => (z, w)) := continuous_const.prodMk continuous_id
      filter_upwards [hcont.continuousAt (hW'_open.mem_nhds hz)] with w hw
      exact hagree (z, w) hw
    have hdiff_z : DifferentiableAt ℂ (fun v => localPhi c x₀ Φ (z, v)) 0 :=
      (hdiff_W.differentiableAt (hW_open.mem_nhds hz.1.1)).comp 0
        ((differentiableAt_const z).prodMk differentiableAt_id)
    have hd1 : deriv (fun w => (normPhi c Φ (z, w)).1) 0 = a₁ z * (aDiff z)⁻¹ := by
      have hev1 : (fun w => (normPhi c Φ (z, w)).1) =ᶠ[𝓝 (0 : ℂ)]
          (fun w => (localPhi c x₀ Φ (z, w * (aDiff z)⁻¹)).1) :=
        hev.mono fun _ h => congrArg Prod.fst h
      rw [hev1.deriv_eq]
      have hfst : HasDerivAt (fun v => (localPhi c x₀ Φ (z, v)).1) (a₁ z) (0 * (aDiff z)⁻¹) := by
        rw [zero_mul]
        exact hdiff_z.fst.hasDerivAt
      have hchain := hfst.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).mul_const (aDiff z)⁻¹)
      have hcd := hchain.deriv
      dsimp only [Function.comp_def, id_eq] at hcd
      rw [hcd, one_mul]
    have hd2 : deriv (fun w => (normPhi c Φ (z, w)).2) 0 = a₂ z * (aDiff z)⁻¹ := by
      have hev2 : (fun w => (normPhi c Φ (z, w)).2) =ᶠ[𝓝 (0 : ℂ)]
          (fun w => (localPhi c x₀ Φ (z, w * (aDiff z)⁻¹)).2) :=
        hev.mono fun _ h => congrArg Prod.snd h
      rw [hev2.deriv_eq]
      have hsnd : HasDerivAt (fun v => (localPhi c x₀ Φ (z, v)).2) (a₂ z) (0 * (aDiff z)⁻¹) := by
        rw [zero_mul]
        exact hdiff_z.snd.hasDerivAt
      have hchain := hsnd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).mul_const (aDiff z)⁻¹)
      have hcd := hchain.deriv
      dsimp only [Function.comp_def, id_eq] at hcd
      rw [hcd, one_mul]
    rw [hd2, hd1, ← sub_mul]
    exact mul_inv_cancel₀ (hnonvan z hz.1.1)

omit [∀ x, TopologicalSpace (N x)] [TopologicalSpace (TotalSpace E1 N)] [FiberBundle E1 N]
  [VectorBundle ℂ E1 N] [ContMDiffVectorBundle ω E1 N 𝓘(ℂ, E1)] in
lemma totalSpace_mk_smul_cast {x y : CP1} (h : x = y) (w : ℂ) (v : N x) :
    (⟨x, w • v⟩ : TotalSpace E1 N) = ⟨y, w • cast (congrArg N h) v⟩ := by
  subst h; rfl

/-- Main refutation in rank `k = 1`: two applications of Liouville's theorem give `0 = 1`. -/
lemma refutation_rank_one
    (hU : IsOpen U)
    (h0 : ∀ x : CP1, (⟨x, 0⟩ : TotalSpace E1 N) ∈ U)
    (hΦ0 : ∀ x : CP1, Φ ⟨x, 0⟩ = diagCP1 x)
    (hΦ : MDifferentiableOn (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) 𝓘(ℂ, E2) Φ U)
    (hΦU : IsOpen (Φ '' U))
    (hΨ : MDifferentiableOn 𝓘(ℂ, E2) (𝓘(ℂ, E1).prod 𝓘(ℂ, E1)) Ψ (Φ '' U))
    (hL : Set.LeftInvOn Ψ Φ U)
    (hR : Set.RightInvOn Ψ Φ (Φ '' U)) :
    False := by
  let f₀ := normPhi chart0 Φ
  let FInf := normPhi chartInf Φ
  let lam₁ : ℂ → ℂ := fun z => deriv (fun w => (f₀ (z, w)).1) 0
  let lam₂ : ℂ → ℂ := fun z => deriv (fun w => (f₀ (z, w)).2) 0
  let c₁ : ℂ → ℂ := fun z => (2 : ℂ)⁻¹ * iteratedDeriv 2 (fun w => (f₀ (z, w)).1) 0
  let c₂ : ℂ → ℂ := fun z => (2 : ℂ)⁻¹ * iteratedDeriv 2 (fun w => (f₀ (z, w)).2) 0
  let Lam₁ : ℂ → ℂ := fun w => deriv (fun u => (FInf (w, u)).1) 0
  let Lam₂ : ℂ → ℂ := fun w => deriv (fun u => (FInf (w, u)).2) 0
  let C₁ : ℂ → ℂ := fun w => (2 : ℂ)⁻¹ * iteratedDeriv 2 (fun u => (FInf (w, u)).1) 0
  let C₂ : ℂ → ℂ := fun w => (2 : ℂ)⁻¹ * iteratedDeriv 2 (fun u => (FInf (w, u)).2) 0
  -- Extract holomorphicity of `lam_j, c_j` on all of `ℂ` and `Lam_j, C_j` on all of `ℂ`.
  have hf₀_props : ∀ z : ℂ, ∃ W', IsOpen W' ∧ (z, 0) ∈ W' ∧
      DifferentiableOn ℂ f₀ W' ∧
      (∀ z', (z', 0) ∈ W' → f₀ (z', 0) = (z', z')) ∧
      (∀ z', (z', 0) ∈ W' → lam₂ z' - lam₁ z' = 1) :=
    fun z => normPhi_holomorphic chart0 (Or.inl rfl) hU h0 hΦ0 hΦ hΦU hΨ hL hR z
  have hFInf_props : ∀ w : ℂ, ∃ W', IsOpen W' ∧ (w, 0) ∈ W' ∧
      DifferentiableOn ℂ FInf W' ∧
      (∀ w', (w', 0) ∈ W' → FInf (w', 0) = (w', w')) ∧
      (∀ w', (w', 0) ∈ W' → Lam₂ w' - Lam₁ w' = 1) :=
    fun w => normPhi_holomorphic chartInf (Or.inr rfl) hU h0 hΦ0 hΦ hΦU hΨ hL hR w
  have hlam₁_diff : Differentiable ℂ lam₁ := fun z => by
    obtain ⟨W', hWo, hzW, hdiff, _, _⟩ := hf₀_props z
    simpa [lam₁, iteratedDeriv_one] using
      differentiableAt_iteratedDeriv_snd_zero hWo hzW
        (differentiable_fst.comp_differentiableOn hdiff) 1
  have hlam₂_diff : Differentiable ℂ lam₂ := fun z => by
    obtain ⟨W', hWo, hzW, hdiff, _, _⟩ := hf₀_props z
    simpa [lam₂, iteratedDeriv_one] using
      differentiableAt_iteratedDeriv_snd_zero hWo hzW
        (differentiable_snd.comp_differentiableOn hdiff) 1
  have hc₁_diff : Differentiable ℂ c₁ := fun z => by
    obtain ⟨W', hWo, hzW, hdiff, _, _⟩ := hf₀_props z
    exact (differentiableAt_iteratedDeriv_snd_zero hWo hzW
      (differentiable_fst.comp_differentiableOn hdiff) 2).const_mul _
  have hc₂_diff : Differentiable ℂ c₂ := fun z => by
    obtain ⟨W', hWo, hzW, hdiff, _, _⟩ := hf₀_props z
    exact (differentiableAt_iteratedDeriv_snd_zero hWo hzW
      (differentiable_snd.comp_differentiableOn hdiff) 2).const_mul _
  have hLam₁_diff : Differentiable ℂ Lam₁ := fun w => by
    obtain ⟨W', hWo, hwW, hdiff, _, _⟩ := hFInf_props w
    simpa [Lam₁, iteratedDeriv_one] using
      differentiableAt_iteratedDeriv_snd_zero hWo hwW
        (differentiable_fst.comp_differentiableOn hdiff) 1
  have hLam₂_diff : Differentiable ℂ Lam₂ := fun w => by
    obtain ⟨W', hWo, hwW, hdiff, _, _⟩ := hFInf_props w
    simpa [Lam₂, iteratedDeriv_one] using
      differentiableAt_iteratedDeriv_snd_zero hWo hwW
        (differentiable_snd.comp_differentiableOn hdiff) 1
  have hC₁_diff : Differentiable ℂ C₁ := fun w => by
    obtain ⟨W', hWo, hwW, hdiff, _, _⟩ := hFInf_props w
    exact (differentiableAt_iteratedDeriv_snd_zero hWo hwW
      (differentiable_fst.comp_differentiableOn hdiff) 2).const_mul _
  have hC₂_diff : Differentiable ℂ C₂ := fun w => by
    obtain ⟨W', hWo, hwW, hdiff, _, _⟩ := hFInf_props w
    exact (differentiableAt_iteratedDeriv_snd_zero hWo hwW
      (differentiable_snd.comp_differentiableOn hdiff) 2).const_mul _
  have hlam_diff_one : ∀ z : ℂ, lam₂ z - lam₁ z = 1 := fun z => by
    obtain ⟨_, _, hzW, _, _, h1⟩ := hf₀_props z
    exact h1 z hzW
  have hLam_diff_one : ∀ w : ℂ, Lam₂ w - Lam₁ w = 1 := fun w => by
    obtain ⟨_, _, hwW, _, _, h1⟩ := hFInf_props w
    exact h1 w hwW
  -- Now compare `f₀` and `FInf` at every `z ≠ 0`!
  have htransition : ∀ z : ℂ, z ≠ 0 →
      lam₁ z = Lam₁ z⁻¹ ∧ lam₂ z = Lam₂ z⁻¹ ∧
      z * (lam₁ z) ^ 2 - z ^ 2 * c₁ z = C₁ z⁻¹ ∧
      z * (lam₂ z) ^ 2 - z ^ 2 * c₂ z = C₂ z⁻¹ := by
    intro z hz
    have hinv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz
    -- Base points `chart0.symm (e1 z)` and `chartInf.symm (e1 z⁻¹)` are both `OnePoint.some z`!
    have hx0 : chart0.symm (e1 z) = OnePoint.some z := by
      change OnePoint.some (e1.symm (e1 z)) = OnePoint.some z
      rw [e1.symm_apply_apply]
    have hxI : chartInf.symm (e1 z⁻¹) = OnePoint.some z := by
      change (if e1.symm (e1 z⁻¹) = 0 then OnePoint.infty else OnePoint.some (e1.symm (e1 z⁻¹))⁻¹) =
        OnePoint.some z
      rw [e1.symm_apply_apply, if_neg hinv_ne, inv_inv]
    let e := trivializationAt E1 N (OnePoint.some z)
    let cle := e.continuousLinearEquivAt ℂ (OnePoint.some z) (mem_baseSet_trivializationAt E1 N _)
    let v0 : N (OnePoint.some z) := cast (congrArg N hx0) (normVec chart0 Φ z)
    let vI : N (OnePoint.some z) := cast (congrArg N hxI) (normVec chartInf Φ z⁻¹)
    have hv0_ne : v0 ≠ 0 := by
      intro hv0
      have hconst : ∀ w : ℂ, f₀ (z, w) = f₀ (z, 0) := by
        intro w
        have hmk : (⟨chart0.symm (e1 z), w • normVec chart0 Φ z⟩ : TotalSpace E1 N) =
            ⟨OnePoint.some z, w • v0⟩ := totalSpace_mk_smul_cast hx0 w _
        have hmk0 : (⟨chart0.symm (e1 z), (0 : ℂ) • normVec chart0 Φ z⟩ : TotalSpace E1 N) =
            ⟨OnePoint.some z, (0 : ℂ) • v0⟩ := totalSpace_mk_smul_cast hx0 0 _
        simp only [f₀, normPhi]
        rw [hmk, hmk0, hv0, smul_zero, smul_zero]
      have h1 : lam₁ z = 0 := by
        have : (fun w => (f₀ (z, w)).1) = fun _ => (f₀ (z, 0)).1 :=
          funext fun w => congrArg Prod.fst (hconst w)
        simp [lam₁, this]
      have h2 : lam₂ z = 0 := by
        have : (fun w => (f₀ (z, w)).2) = fun _ => (f₀ (z, 0)).2 :=
          funext fun w => congrArg Prod.snd (hconst w)
        simp [lam₂, this]
      have := hlam_diff_one z
      rw [h1, h2] at this
      norm_num at this
    set α₀ : ℂ := e1.symm (cle v0)
    set αI : ℂ := e1.symm (cle vI)
    have hα₀_ne : α₀ ≠ 0 := by
      intro h0
      have : cle v0 = 0 := e1.symm.injective (by simpa [α₀] using h0)
      exact hv0_ne (cle.injective (by simpa using this))
    set μ : ℂ := αI * α₀⁻¹
    have hv_rel : vI = μ • v0 := by
      apply cle.injective
      apply e1.symm.injective
      rw [map_smul, map_smul, smul_eq_mul]
      change αI = αI * α₀⁻¹ * α₀
      rw [mul_assoc, inv_mul_cancel₀ hα₀_ne, mul_one]
    obtain ⟨W₀, hW₀o, hzW₀, hdiff₀, hfix₀, _⟩ := hf₀_props z
    have hf₀_at0 : f₀ (z, 0) = (z, z) := hfix₀ z hzW₀
    have hΦ_cont_u : ContinuousAt (fun u : ℂ => Φ ⟨OnePoint.some z, u • v0⟩) 0 := by
      have hbase := mem_baseSet_trivializationAt E1 N (OnePoint.some z)
      let mkU : ℂ → TotalSpace E1 N := fun u => ⟨OnePoint.some z, u • v0⟩
      have hmk_u : ∀ u : ℂ, mkU u =
          e.toOpenPartialHomeomorph.symm (OnePoint.some z, u • cle v0) := by
        intro u
        dsimp only [mkU]
        rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℂ) _ hbase, map_smul,
          ContinuousLinearEquiv.symm_apply_apply]
      have hcont_mk : Continuous mkU := by
        have hfun : mkU = fun u => e.toOpenPartialHomeomorph.symm (OnePoint.some z, u • cle v0) :=
          funext hmk_u
        rw [hfun]
        exact e.toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
          (continuous_const.prodMk (continuous_id.smul continuous_const))
          (fun u => by rw [e.target_eq]; exact ⟨hbase, trivial⟩)
      have h0U : mkU 0 ∈ U := by
        dsimp only [mkU]; rw [zero_smul]; exact h0 (OnePoint.some z)
      exact (hΦ.continuousOn.continuousAt (hU.mem_nhds h0U)).comp (hcont_mk.continuousAt (x := (0 : ℂ)))
    have hΦ_at0 : Φ ⟨OnePoint.some z, (0 : ℂ) • v0⟩ = (OnePoint.some z, OnePoint.some z) := by
      rw [zero_smul, hΦ0, diagCP1]
    have hopen_cstar : IsOpen {x : CP1 | x ≠ OnePoint.infty ∧ x ≠ OnePoint.some 0} :=
      isOpen_compl_singleton.inter isOpen_compl_singleton
    have hz_cstar : OnePoint.some z ∈ {x : CP1 | x ≠ OnePoint.infty ∧ x ≠ OnePoint.some 0} :=
      ⟨OnePoint.coe_ne_infty z, fun h => hz (OnePoint.coe_injective h)⟩
    have hev_rel : ∀ᶠ u in 𝓝 (0 : ℂ),
        FInf (z⁻¹, u) = ((f₀ (z, μ * u)).1⁻¹, (f₀ (z, μ * u)).2⁻¹) := by
      have hmul_cont : ContinuousAt (fun u : ℂ => μ * u) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      have hΦ_at_mu0 : ContinuousAt (fun u : ℂ => Φ ⟨OnePoint.some z, u • v0⟩) (μ * 0) := by
        simpa [mul_zero] using hΦ_cont_u
      have hcont_mu : ContinuousAt (fun u : ℂ => Φ ⟨OnePoint.some z, (μ * u) • v0⟩) 0 :=
        hΦ_at_mu0.comp hmul_cont
      have hmem : (fun u : ℂ => Φ ⟨OnePoint.some z, (μ * u) • v0⟩) ⁻¹'
          ({x : CP1 | x ≠ OnePoint.infty ∧ x ≠ OnePoint.some 0} ×ˢ
            {x : CP1 | x ≠ OnePoint.infty ∧ x ≠ OnePoint.some 0}) ∈ 𝓝 (0 : ℂ) :=
        hcont_mu ((hopen_cstar.prod hopen_cstar).mem_nhds
          (show (Φ ⟨OnePoint.some z, (μ * 0) • v0⟩) ∈ _ by
            rw [mul_zero, hΦ_at0]; exact ⟨hz_cstar, hz_cstar⟩))
      filter_upwards [hmem] with u hu
      have hmk_I : (⟨chartInf.symm (e1 z⁻¹), u • normVec chartInf Φ z⁻¹⟩ : TotalSpace E1 N) =
          ⟨OnePoint.some z, (μ * u) • v0⟩ := by
        rw [totalSpace_mk_smul_cast hxI u _]
        change (⟨OnePoint.some z, u • vI⟩ : TotalSpace E1 N) = ⟨OnePoint.some z, (μ * u) • v0⟩
        rw [hv_rel, smul_smul, mul_comm u μ]
      have hmk_0 : (⟨chart0.symm (e1 z), (μ * u) • normVec chart0 Φ z⟩ : TotalSpace E1 N) =
          ⟨OnePoint.some z, (μ * u) • v0⟩ :=
        totalSpace_mk_smul_cast hx0 (μ * u) _
      set q := Φ ⟨OnePoint.some z, (μ * u) • v0⟩
      change (e1.symm (chartInf (Φ ⟨chartInf.symm (e1 z⁻¹), u • normVec chartInf Φ z⁻¹⟩).1),
          e1.symm (chartInf (Φ ⟨chartInf.symm (e1 z⁻¹), u • normVec chartInf Φ z⁻¹⟩).2)) =
        ((e1.symm (chart0 (Φ ⟨chart0.symm (e1 z), (μ * u) • normVec chart0 Φ z⟩).1))⁻¹,
          (e1.symm (chart0 (Φ ⟨chart0.symm (e1 z), (μ * u) • normVec chart0 Φ z⟩).2))⁻¹)
      rw [hmk_I, hmk_0]
      have hq1 : ∃ w₁ : ℂ, q.1 = OnePoint.some w₁ := by
        cases h : q.1 with
        | none => exact absurd h hu.1.1
        | some w₁ => exact ⟨w₁, rfl⟩
      have hq2 : ∃ w₂ : ℂ, q.2 = OnePoint.some w₂ := by
        cases h : q.2 with
        | none => exact absurd h hu.2.1
        | some w₂ => exact ⟨w₂, rfl⟩
      obtain ⟨w₁, hw₁⟩ := hq1
      obtain ⟨w₂, hw₂⟩ := hq2
      change (e1.symm (chartInf q.1), e1.symm (chartInf q.2)) =
        ((e1.symm (chart0 q.1))⁻¹, (e1.symm (chart0 q.2))⁻¹)
      rw [hw₁, hw₂]
      change (e1.symm (e1 w₁⁻¹), e1.symm (e1 w₂⁻¹)) = ((e1.symm (e1 w₁))⁻¹, (e1.symm (e1 w₂))⁻¹)
      simp
    let h₁ : ℂ → ℂ := fun u => (f₀ (z, μ * u)).1
    let h₂ : ℂ → ℂ := fun u => (f₀ (z, μ * u)).2
    let V_u : Set ℂ := {u : ℂ | (z, μ * u) ∈ W₀}
    have hVu_open : IsOpen V_u :=
      hW₀o.preimage (continuous_const.prodMk (continuous_const.mul continuous_id))
    have h0Vu : (0 : ℂ) ∈ V_u := by simpa [V_u] using hzW₀
    have hmu_diff : ∀ u : ℂ, DifferentiableAt ℂ (fun v : ℂ => (z, μ * v)) u := fun u =>
      (differentiableAt_const z).prodMk (differentiableAt_id.const_mul μ)
    have hh₁_diff : DifferentiableOn ℂ h₁ V_u := fun u hu => by
      have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => (f₀ p).1) (z, μ * u) :=
        differentiableAt_fst.comp (z, μ * u) (hdiff₀.differentiableAt (hW₀o.mem_nhds hu))
      exact (hd.comp u (hmu_diff u)).differentiableWithinAt
    have hh₂_diff : DifferentiableOn ℂ h₂ V_u := fun u hu => by
      have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => (f₀ p).2) (z, μ * u) :=
        differentiableAt_snd.comp (z, μ * u) (hdiff₀.differentiableAt (hW₀o.mem_nhds hu))
      exact (hd.comp u (hmu_diff u)).differentiableWithinAt
    have hh₁_0 : h₁ 0 = z := by simp [h₁, hf₀_at0]
    have hh₂_0 : h₂ 0 = z := by simp [h₂, hf₀_at0]
    have hd_f₀ : DifferentiableAt ℂ (fun w => f₀ (z, w)) 0 :=
      (hdiff₀.differentiableAt (hW₀o.mem_nhds hzW₀)).comp 0
        ((differentiableAt_const z).prodMk differentiableAt_id)
    have hh₁_d1 : deriv h₁ 0 = μ * lam₁ z := by
      have hfst : HasDerivAt (fun w => (f₀ (z, w)).1) (lam₁ z) (μ * 0) := by
        rw [mul_zero]
        exact hd_f₀.fst.hasDerivAt
      have hc := hfst.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul μ)
      have hcd := hc.deriv
      dsimp only [Function.comp_def] at hcd
      rw [show h₁ = fun u => (f₀ (z, μ * u)).1 from rfl, hcd, mul_one, mul_comm]
    have hh₂_d1 : deriv h₂ 0 = μ * lam₂ z := by
      have hsnd : HasDerivAt (fun w => (f₀ (z, w)).2) (lam₂ z) (μ * 0) := by
        rw [mul_zero]
        exact hd_f₀.snd.hasDerivAt
      have hc := hsnd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul μ)
      have hcd := hc.deriv
      dsimp only [Function.comp_def] at hcd
      rw [show h₂ = fun u => (f₀ (z, μ * u)).2 from rfl, hcd, mul_one, mul_comm]
    have hLam₁_eq : Lam₁ z⁻¹ = -(μ * lam₁ z) / z ^ 2 := by
      have hev1 : (fun u => (FInf (z⁻¹, u)).1) =ᶠ[𝓝 (0 : ℂ)] (fun u => (h₁ u)⁻¹) :=
        hev_rel.mono fun _ h => congrArg Prod.fst h
      rw [show Lam₁ z⁻¹ = deriv (fun u => (FInf (z⁻¹, u)).1) 0 from rfl, hev1.deriv_eq,
        deriv_inv_comp_zero (hh₁_diff.differentiableAt (hVu_open.mem_nhds h0Vu))
          (by rw [hh₁_0]; exact hz),
        hh₁_0, hh₁_d1]
    have hLam₂_eq : Lam₂ z⁻¹ = -(μ * lam₂ z) / z ^ 2 := by
      have hev2 : (fun u => (FInf (z⁻¹, u)).2) =ᶠ[𝓝 (0 : ℂ)] (fun u => (h₂ u)⁻¹) :=
        hev_rel.mono fun _ h => congrArg Prod.snd h
      rw [show Lam₂ z⁻¹ = deriv (fun u => (FInf (z⁻¹, u)).2) 0 from rfl, hev2.deriv_eq,
        deriv_inv_comp_zero (hh₂_diff.differentiableAt (hVu_open.mem_nhds h0Vu))
          (by rw [hh₂_0]; exact hz),
        hh₂_0, hh₂_d1]
    have hμ : μ = -z ^ 2 := by
      have hsub := hLam_diff_one z⁻¹
      rw [hLam₂_eq, hLam₁_eq] at hsub
      have h1 : -(μ * lam₂ z) / z ^ 2 - -(μ * lam₁ z) / z ^ 2 = -(μ * (lam₂ z - lam₁ z)) / z ^ 2 := by
        ring
      rw [h1, hlam_diff_one z, mul_one] at hsub
      have h2 := congrArg (fun x => x * z ^ 2) hsub
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hz), one_mul] at h2
      linear_combination -h2
    have hL1 : lam₁ z = Lam₁ z⁻¹ := by
      rw [hLam₁_eq, hμ]
      field_simp [hz]
    have hL2 : lam₂ z = Lam₂ z⁻¹ := by
      rw [hLam₂_eq, hμ]
      field_simp [hz]
    have hopen_g : IsOpen {w : ℂ | (z, w) ∈ W₀} :=
      hW₀o.preimage (continuous_const.prodMk continuous_id)
    have hg1_diff : DifferentiableOn ℂ (fun w => (f₀ (z, w)).1) {w | (z, w) ∈ W₀} := fun w hw =>
      ((differentiableAt_fst.comp _ (hdiff₀.differentiableAt (hW₀o.mem_nhds hw))).comp w
        ((differentiableAt_const z).prodMk differentiableAt_id)).differentiableWithinAt
    have hg2_diff : DifferentiableOn ℂ (fun w => (f₀ (z, w)).2) {w | (z, w) ∈ W₀} := fun w hw =>
      ((differentiableAt_snd.comp _ (hdiff₀.differentiableAt (hW₀o.mem_nhds hw))).comp w
        ((differentiableAt_const z).prodMk differentiableAt_id)).differentiableWithinAt
    have hh₁_d2 : iteratedDeriv 2 h₁ 0 = 2 * μ ^ 2 * c₁ z := by
      rw [show h₁ = fun u => (f₀ (z, μ * u)).1 from rfl,
        iteratedDeriv_two_mul_zero hopen_g hzW₀ hg1_diff μ]
      dsimp only [c₁]; ring
    have hh₂_d2 : iteratedDeriv 2 h₂ 0 = 2 * μ ^ 2 * c₂ z := by
      rw [show h₂ = fun u => (f₀ (z, μ * u)).2 from rfl,
        iteratedDeriv_two_mul_zero hopen_g hzW₀ hg2_diff μ]
      dsimp only [c₂]; ring
    have hC1_eq : z * (lam₁ z) ^ 2 - z ^ 2 * c₁ z = C₁ z⁻¹ := by
      have hev1 : (fun u => (FInf (z⁻¹, u)).1) =ᶠ[𝓝 (0 : ℂ)] (fun u => (h₁ u)⁻¹) :=
        hev_rel.mono fun _ h => congrArg Prod.fst h
      have h2eq : iteratedDeriv 2 (fun u => (FInf (z⁻¹, u)).1) 0 =
          iteratedDeriv 2 (fun u => (h₁ u)⁻¹) 0 :=
        Filter.EventuallyEq.iteratedDeriv_eq 2 hev1
      dsimp only [C₁]
      rw [h2eq, iteratedDeriv_two_inv_comp_zero hVu_open h0Vu hh₁_diff (by rw [hh₁_0]; exact hz),
        hh₁_0, hh₁_d1, hh₁_d2, hμ]
      field_simp [hz]
    have hC2_eq : z * (lam₂ z) ^ 2 - z ^ 2 * c₂ z = C₂ z⁻¹ := by
      have hev2 : (fun u => (FInf (z⁻¹, u)).2) =ᶠ[𝓝 (0 : ℂ)] (fun u => (h₂ u)⁻¹) :=
        hev_rel.mono fun _ h => congrArg Prod.snd h
      have h2eq : iteratedDeriv 2 (fun u => (FInf (z⁻¹, u)).2) 0 =
          iteratedDeriv 2 (fun u => (h₂ u)⁻¹) 0 :=
        Filter.EventuallyEq.iteratedDeriv_eq 2 hev2
      dsimp only [C₂]
      rw [h2eq, iteratedDeriv_two_inv_comp_zero hVu_open h0Vu hh₂_diff (by rw [hh₂_0]; exact hz),
        hh₂_0, hh₂_d1, hh₂_d2, hμ]
      field_simp [hz]
    exact ⟨hL1, hL2, hC1_eq, hC2_eq⟩
  -- Application 1 of Liouville: `lam₁` and `lam₂` are constant!
  have hlam₁_const : ∀ z : ℂ, lam₁ z = lam₁ 0 :=
    liouville_of_inv_continuousAt hlam₁_diff hLam₁_diff.continuous.continuousAt
      fun z hz => (htransition z hz).1
  have hlam₂_const : ∀ z : ℂ, lam₂ z = lam₂ 0 :=
    liouville_of_inv_continuousAt hlam₂_diff hLam₂_diff.continuous.continuousAt
      fun z hz => (htransition z hz).2.1
  -- Application 2 of Liouville: `H_j z := z * (lam_j 0)^2 - z^2 * c_j z` is constant!
  let H₁ : ℂ → ℂ := fun z => z * (lam₁ 0) ^ 2 - z ^ 2 * c₁ z
  let H₂ : ℂ → ℂ := fun z => z * (lam₂ 0) ^ 2 - z ^ 2 * c₂ z
  have hH₁_diff : Differentiable ℂ H₁ :=
    (differentiable_id.mul_const _).sub ((differentiable_id.pow 2).mul hc₁_diff)
  have hH₂_diff : Differentiable ℂ H₂ :=
    (differentiable_id.mul_const _).sub ((differentiable_id.pow 2).mul hc₂_diff)
  have hH₁_const : ∀ z : ℂ, H₁ z = H₁ 0 :=
    liouville_of_inv_continuousAt hH₁_diff hC₁_diff.continuous.continuousAt fun z hz => by
      simp only [H₁, ← hlam₁_const z]
      exact (htransition z hz).2.2.1
  have hH₂_const : ∀ z : ℂ, H₂ z = H₂ 0 :=
    liouville_of_inv_continuousAt hH₂_diff hC₂_diff.continuous.continuousAt fun z hz => by
      simp only [H₂, ← hlam₂_const z]
      exact (htransition z hz).2.2.2
  -- Compute `deriv H₁ 0 = (lam₁ 0)^2` and `deriv H₂ 0 = (lam₂ 0)^2`!
  have hH₁_d0 : deriv H₁ 0 = (lam₁ 0) ^ 2 := by
    have h1 : HasDerivAt (fun z : ℂ => z * (lam₁ 0) ^ 2) ((lam₁ 0) ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((lam₁ 0) ^ 2)
    have h2 : HasDerivAt (fun z : ℂ => z ^ 2 * c₁ z) 0 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_pow 2
      simpa using hsq.fun_mul (hc₁_diff 0).hasDerivAt
    simpa [H₁] using (h1.fun_sub h2).deriv
  have hH₂_d0 : deriv H₂ 0 = (lam₂ 0) ^ 2 := by
    have h1 : HasDerivAt (fun z : ℂ => z * (lam₂ 0) ^ 2) ((lam₂ 0) ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((lam₂ 0) ^ 2)
    have h2 : HasDerivAt (fun z : ℂ => z ^ 2 * c₂ z) 0 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_pow 2
      simpa using hsq.fun_mul (hc₂_diff 0).hasDerivAt
    simpa [H₂] using (h1.fun_sub h2).deriv
  have hlam₁_sq : (lam₁ 0) ^ 2 = 0 := by
    rw [← hH₁_d0, show H₁ = fun _ => H₁ 0 from funext hH₁_const, deriv_const]
  have hlam₂_sq : (lam₂ 0) ^ 2 = 0 := by
    rw [← hH₂_d0, show H₂ = fun _ => H₂ 0 from funext hH₂_const, deriv_const]
  have hlam₁_zero : lam₁ 0 = 0 := sq_eq_zero_iff.mp hlam₁_sq
  have hlam₂_zero : lam₂ 0 = 0 := sq_eq_zero_iff.mp hlam₂_sq
  have hdiff := hlam_diff_one 0
  rw [hlam₁_zero, hlam₂_zero] at hdiff
  norm_num at hdiff

end RankOneRefutation

lemma disproof_aux (h : type_of% @OMA.S_mo_405180.main) : False := by
  obtain ⟨k, N, _, _, _, _, _, _, _, U, Φ, Ψ, hU, h0, hΦ0, hΦ, hΦU, hΨ, hL, hR⟩ :=
    h 2 1 (CP1 × CP1) CP1 diagCP1 projCP1
      mdifferentiable_diagCP1
      (fun _ _ heq => congrArg Prod.fst heq)
      mfderiv_diagCP1_injective
      mdifferentiable_projCP1
      (fun _ => rfl)
  have hk : k = 1 := rank_eq_one hU h0 hΦ hΦU hΨ hL hR
  subst hk
  exact refutation_rank_one hU h0 hΦ0 hΦ hΦU hΨ hL hR

end OMA.P_mo_405180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405180.main) := fun h =>
  OMA.P_mo_405180.disproof_aux h
