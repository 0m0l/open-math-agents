import OMAStatements.S_mo_501997

open OMA.S_mo_501997

namespace OMA.P_mo_501997

open Real Set Function Filter Topology
open scoped ContDiff

/-- Second derivative of `sin t + a * φ t` at `t`. -/
lemma deriv_deriv_sin_add_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a t : ℝ) :
    deriv (deriv (fun s => sin s + a * φ s)) t = -sin t + a * deriv (deriv φ) t := by
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hddφ : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have hd1 : deriv (fun s => sin s + a * φ s) = fun s => cos s + a * deriv φ s := by
    ext s
    have h1 : HasDerivAt (fun s => sin s + a * φ s) (cos s + a * deriv φ s) s :=
      (hasDerivAt_sin s).add ((hdφ s).hasDerivAt.const_mul a)
    exact h1.deriv
  rw [hd1]
  have h2 : HasDerivAt (fun s => cos s + a * deriv φ s) (-sin t + a * deriv (deriv φ) t) t :=
    (hasDerivAt_cos t).add ((hddφ t).hasDerivAt.const_mul a)
  exact h2.deriv

/-- Second derivative of a function that vanishes on a neighborhood is zero. -/
lemma deriv_deriv_eq_zero_of_eventuallyEq_zero {φ : ℝ → ℝ} {t : ℝ} (h : φ =ᶠ[𝓝 t] 0) :
    deriv (deriv φ) t = 0 := by
  have h1 : deriv φ =ᶠ[𝓝 t] 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h] with s hs
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hs).deriv
  exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h1).deriv

/-- Helper: Part 1 of `main`. -/
lemma part1 :
    ∀ r ε : ℝ, r ∈ Ioo (0:ℝ) 1 → ε ∈ Ioo (0:ℝ) 1 →
      ∃ d : ℝ, 0 < d ∧ ∀ f : Curve, ContDiff ℝ ∞ f →
        Periodic f (2*π) → (∀ θ, |f θ| ≤ 1) →
        ∃ J : Polar, Pinched J ε ∧ ∀ θ, J r θ = sin r + d * f θ := by
  intro r ε hr hε
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hpi : 3 < π := Real.pi_gt_three
  let φ : ContDiffBump r := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hφ_cd : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
  have hφ_d2_cont : Continuous (deriv (deriv (φ : ℝ → ℝ))) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ_cd).2).2).continuous
  let S : Set ℝ := Metric.closedBall r φ.rOut
  have hS_comp : IsCompact S := isCompact_closedBall r φ.rOut
  have hS_ne : S.Nonempty := ⟨r, Metric.mem_closedBall_self φ.rOut_pos.le⟩
  obtain ⟨t0, _, ht0_max⟩ := hS_comp.exists_isMaxOn hS_ne (hφ_d2_cont.abs.continuousOn)
  let M : ℝ := |deriv (deriv (φ : ℝ → ℝ)) t0|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hM_bound : ∀ t ∈ S, |deriv (deriv (φ : ℝ → ℝ)) t| ≤ M := fun t ht => ht0_max ht
  have hs_pos : 0 < sin (r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let d : ℝ := min (sin (r / 2) / 2) (ε * sin (r / 2) / (2 * (M + 1)))
  have hd_pos : 0 < d := by
    refine lt_min (by linarith) ?_
    exact div_pos (mul_pos hε.1 hs_pos) (by linarith)
  refine ⟨d, hd_pos, fun f hf hper hfb => ?_⟩
  let J : Polar := fun t θ => sin t + d * φ t * f θ
  refine ⟨J, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · -- ContDiff ℝ ∞ (uncurry J)
      change ContDiff ℝ ∞ (fun p : ℝ × ℝ => sin p.1 + d * φ p.1 * f p.2)
      exact (Real.contDiff_sin.comp contDiff_fst).add
        ((contDiff_const.mul (hφ_cd.comp contDiff_fst)).mul (hf.comp contDiff_snd))
    · -- Periodic (J t) (2*π)
      intro t θ
      show sin t + d * φ t * f (θ + 2 * π) = sin t + d * φ t * f θ
      rw [hper θ]
    · -- Collar where J t θ = sin t
      refine ⟨r / 4, by linarith, fun t θ ht => ?_⟩
      have hdist : φ.rOut ≤ dist t r := by
        rw [Real.dist_eq]
        show r / 2 ≤ |t - r|
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      show sin t + d * φ t * f θ = sin t
      rw [φ.zero_of_le_dist hdist]; ring
    · -- Positivity and curvature pinching on (0, π)
      intro t ht θ
      have hsin_t : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      have hdd : deriv (deriv (fun s => J s θ)) t = -sin t + d * f θ * deriv (deriv (φ : ℝ → ℝ)) t := by
        have heq : (fun s => J s θ) = fun s => sin s + (d * f θ) * φ s := by
          ext s; dsimp [J]; ring
        rw [heq]
        exact deriv_deriv_sin_add_mul hφ_cd (d * f θ) t
      by_cases htS : t ∈ S
      · have ht_bounds : r / 2 ≤ t ∧ t ≤ 3 * r / 2 := by
          have := Metric.mem_closedBall.mp htS
          rw [Real.dist_eq] at this
          have : -(r / 2) ≤ t - r ∧ t - r ≤ r / 2 := abs_le.mp this
          constructor <;> linarith
        have hsin_ge : sin (r / 2) ≤ sin t :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht_bounds.1
        have hφ_abs : |φ t| ≤ 1 := by
          rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
        have hd1 : d ≤ sin (r / 2) / 2 := min_le_left _ _
        have hd2 : d ≤ ε * sin (r / 2) / (2 * (M + 1)) := min_le_right _ _
        have hterm : |d * φ t * f θ| ≤ sin (r / 2) / 2 := by
          calc |d * φ t * f θ|
              = d * |φ t| * |f θ| := by rw [abs_mul, abs_mul, abs_of_pos hd_pos]
            _ ≤ d * 1 * 1 := by gcongr; exact hfb θ
            _ = d := by ring
            _ ≤ sin (r / 2) / 2 := hd1
        have hJ_ge : sin (r / 2) / 2 ≤ J t θ := by
          have h1 : -(sin (r / 2) / 2) ≤ d * φ t * f θ := (abs_le.mp hterm).1
          dsimp [J]; linarith
        have hJ_pos : 0 < J t θ := by linarith
        refine ⟨hJ_pos, ?_⟩
        have hKeq : K J t θ - 1 = -(d * f θ * (deriv (deriv (φ : ℝ → ℝ)) t + φ t)) / J t θ := by
          unfold K
          rw [hdd]
          have hne : J t θ ≠ 0 := hJ_pos.ne'
          field_simp [hne]
          dsimp [J]; ring
        rw [hKeq, abs_div, abs_neg, abs_of_pos hJ_pos, abs_mul, abs_mul, abs_of_pos hd_pos]
        have hsum : |deriv (deriv (φ : ℝ → ℝ)) t + φ t| ≤ M + 1 := by
          calc |deriv (deriv (φ : ℝ → ℝ)) t + φ t|
              ≤ |deriv (deriv (φ : ℝ → ℝ)) t| + |φ t| := abs_add_le _ _
            _ ≤ M + 1 := add_le_add (hM_bound t htS) hφ_abs
        rw [div_le_iff₀ hJ_pos]
        calc d * |f θ| * |deriv (deriv (φ : ℝ → ℝ)) t + φ t|
            ≤ d * 1 * (M + 1) := by gcongr; exact hfb θ
          _ = d * (M + 1) := by ring
          _ ≤ (ε * sin (r / 2) / (2 * (M + 1))) * (M + 1) := by gcongr
          _ = ε * (sin (r / 2) / 2) := by field_simp
          _ ≤ ε * J t θ := mul_le_mul_of_nonneg_left hJ_ge hε.1.le
      · have hnot : t ∉ tsupport (φ : ℝ → ℝ) := by rwa [φ.tsupport_eq]
        have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hφ0 : φ t = 0 := hev.eq_of_nhds
        have hddφ0 : deriv (deriv (φ : ℝ → ℝ)) t = 0 :=
          deriv_deriv_eq_zero_of_eventuallyEq_zero hev
        have hJt : J t θ = sin t := by dsimp [J]; rw [hφ0]; ring
        refine ⟨by rw [hJt]; exact hsin_t, ?_⟩
        unfold K
        rw [hdd, hddφ0, hJt]
        have hne : sin t ≠ 0 := hsin_t.ne'
        simp [hne, hε.1.le]
  · intro θ
    have hr_in : r ∈ Metric.closedBall r φ.rIn := Metric.mem_closedBall_self φ.rIn_pos.le
    show sin r + d * φ r * f θ = sin r + d * f θ
    rw [φ.one_of_mem_closedBall hr_in]; ring

/-- Energy uniqueness for `y'' = -y` on an interval. -/
lemma eq_sin_of_second_deriv_neg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {δ t : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (ht : t < π)
    (heq_δ : ∀ s, 0 < s → s ≤ δ → g s = sin s)
    (hode : ∀ s ∈ Ioo (0:ℝ) π, deriv (deriv g) s = -g s) :
    g t = sin t := by
  let y : ℝ → ℝ := fun s => g s - sin s
  have hy_cd : ContDiff ℝ ∞ y := hg.sub Real.contDiff_sin
  have hy_d1 : Differentiable ℝ y := hy_cd.differentiable (by simp)
  have hy_d2 : Differentiable ℝ (deriv y) :=
    (contDiff_infty_iff_deriv.mp hy_cd).2.differentiable (by simp)
  have hdy : ∀ s, deriv y s = deriv g s - cos s := fun s =>
    ((hg.differentiable (by simp) s).hasDerivAt.sub (hasDerivAt_sin s)).deriv
  have hddy : ∀ s ∈ Ioo (0:ℝ) π, deriv (deriv y) s = -y s := by
    intro s hs
    have hfun : deriv y = fun u => deriv g u - cos u := funext hdy
    rw [hfun]
    have hg_d2 : Differentiable ℝ (deriv g) :=
      (contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp)
    have h : HasDerivAt (fun u => deriv g u - cos u) (deriv (deriv g) s + sin s) s :=
      ((hg_d2 s).hasDerivAt.sub (hasDerivAt_cos s)).congr_deriv (by ring)
    rw [h.deriv, hode s hs]; dsimp [y]; ring
  let E : ℝ → ℝ := fun s => (y s)^2 + (deriv y s)^2
  have hE_d : ∀ s ∈ Ioo (0:ℝ) π, HasDerivAt E 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun u => y u ^ 2 + deriv y u ^ 2)
        (2 * y s ^ 1 * deriv y s + 2 * deriv y s ^ 1 * deriv (deriv y) s) s :=
      ((hy_d1 s).hasDerivAt.pow 2).add ((hy_d2 s).hasDerivAt.pow 2)
    exact h1.congr_deriv (by rw [hddy s hs]; ring)
  have hE_cont : ContinuousOn E (Icc δ t) :=
    ((hy_d1.continuous.pow 2).add (hy_d2.continuous.pow 2)).continuousOn
  have hE_const : E t = E δ := by
    have hmono : MonotoneOn E (Icc δ t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc δ t) hE_cont
      · intro s hs
        rw [interior_Icc] at hs
        exact (hE_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hE_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv]
    have hanti : AntitoneOn E (Icc δ t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc δ t) hE_cont
      · intro s hs
        rw [interior_Icc] at hs
        exact (hE_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hE_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv]
    exact le_antisymm (hanti ⟨le_rfl, hδt⟩ ⟨hδt, le_rfl⟩ hδt)
      (hmono ⟨le_rfl, hδt⟩ ⟨hδt, le_rfl⟩ hδt)
  have hy_δ : y δ = 0 := by dsimp [y]; rw [heq_δ δ hδ le_rfl]; ring
  have hdy_δ : deriv y δ = 0 := by
    have hev : y =ᶠ[𝓝[Iic δ] δ] 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hδ)] with s hs1 hs2
      dsimp [y]; rw [heq_δ s hs2 hs1]; ring
    have hd_within : HasDerivWithinAt y 0 (Iic δ) δ :=
      (hasDerivWithinAt_const δ (Iic δ) (0 : ℝ)).congr_of_eventuallyEq hev (by simpa [y] using hy_δ)
    exact ((hy_d1 δ).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic δ)).symm.trans
      (hd_within.derivWithin (uniqueDiffWithinAt_Iic δ))
  have hE_t : E t = 0 := by rw [hE_const]; dsimp [E]; rw [hy_δ, hdy_δ]; ring
  have hy_t : y t = 0 := by nlinarith [hE_t, sq_nonneg (y t), sq_nonneg (deriv y t)]
  dsimp [y] at hy_t; linarith

/-- Helper: Part 2 of `main`. -/
lemma part2 :
    ∀ r ε M : ℝ, r ∈ Ioo (0:ℝ) 1 → ε ∈ Ioo (0:ℝ) 1 →
      ∃ J : Polar, Pinched J ε ∧ (∃ t ∈ Ioo (0:ℝ) π, ∃ θ, K J t θ ≠ 1) ∧
        M < deriv (coefficient J r) 0 := by
  intro r ε M hr hε
  obtain ⟨d, hd_pos, hgen⟩ := part1 r ε hr hε
  have hpi : 3 < π := Real.pi_gt_three
  have hsin_r : 0 < sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  have hr_pos : 0 < r := hr.1
  have hslope_pos : 0 < 2 * d * sin r / r ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (M / (2 * d * sin r / r ^ 2)))
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hn.le)
  have hn_gt_M : M < 2 * d * sin r / r ^ 2 * n := by
    have h1 : M / (2 * d * sin r / r ^ 2) < n := lt_of_le_of_lt (le_max_right _ _) hn
    exact (div_lt_iff₀ hslope_pos).mp h1 |> fun h => by linarith
  let f : Curve := fun θ => sin ((n : ℝ) * θ)
  have hf_cd : ContDiff ℝ ∞ f := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf_per : Periodic f (2 * π) := by
    intro θ
    dsimp [f]
    have : (n : ℝ) * (θ + 2 * π) = (n : ℝ) * θ + (n : ℕ) * (2 * π) := by ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  have hf_bdd : ∀ θ, |f θ| ≤ 1 := fun θ => Real.abs_sin_le_one _
  obtain ⟨J, hpin, hJr⟩ := hgen f hf_cd hf_per hf_bdd
  refine ⟨J, hpin, ?_, ?_⟩
  · -- Show K J t θ ≠ 1 somewhere
    by_contra hnot
    push_neg at hnot
    obtain ⟨δ, hδ_pos, hδ_eq⟩ := hpin.2.2.1
    let θ0 : ℝ := π / (2 * (n : ℝ))
    have hJ_cd : ContDiff ℝ ∞ (fun s => J s θ0) :=
      hpin.1.comp (contDiff_id.prodMk contDiff_const)
    let δ' : ℝ := min δ (r / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith [hr.1])
    have heq_r : J r θ0 = sin r := eq_sin_of_second_deriv_neg hJ_cd hδ'_pos
      (by linarith [min_le_right δ (r / 2), hr.1]) (by linarith [hr.2])
      (fun s _ hs => hδ_eq s θ0 (Or.inl (le_trans hs (min_le_left _ _))))
      (fun s hs => by
        have hK1 : K J s θ0 = 1 := hnot s hs θ0
        have hJp : 0 < J s θ0 := (hpin.2.2.2 s hs θ0).1
        unfold K at hK1
        have := (div_eq_iff hJp.ne').mp hK1
        linarith)
    have hf_val : f θ0 = 1 := by
      dsimp [f, θ0]
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have : (n : ℝ) * (π / (2 * (n : ℝ))) = π / 2 := by field_simp [hne]
      rw [this, Real.sin_pi_div_two]
    have hcontra := hJr θ0
    rw [heq_r, hf_val] at hcontra
    linarith
  · -- Compute deriv (coefficient J r) 0
    have hcoef_eq : coefficient J r = fun θ => ((sin r + d * sin ((n : ℝ) * θ)) / r) ^ 2 := by
      ext θ; unfold coefficient; rw [hJr θ]
    rw [hcoef_eq]
    have h_inner : HasDerivAt (fun θ => (sin r + d * sin ((n : ℝ) * θ)) / r)
        (d * (n : ℝ) / r) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ => (n : ℝ) * θ) (n : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)
      have h2 : HasDerivAt (fun θ => sin ((n : ℝ) * θ)) (n : ℝ) 0 := by
        simpa [Real.cos_zero] using h1.sin
      have h3 := ((hasDerivAt_const (0 : ℝ) (sin r)).add (h2.const_mul d)).div_const r
      simpa using h3
    have h_pow : HasDerivAt (fun θ => ((sin r + d * sin ((n : ℝ) * θ)) / r) ^ 2)
        (2 * (sin r / r) * (d * (n : ℝ) / r)) 0 := by
      have h : HasDerivAt (fun θ => ((sin r + d * sin ((n : ℝ) * θ)) / r) ^ 2)
          (2 * ((sin r + d * sin ((n : ℝ) * 0)) / r) ^ 1 * (d * (n : ℝ) / r)) 0 :=
        h_inner.pow 2
      exact h.congr_deriv (by simp [Real.sin_zero])
    rw [h_pow.deriv]
    have : 2 * (sin r / r) * (d * (n : ℝ) / r) = 2 * d * sin r / r ^ 2 * n := by ring
    linarith

/-- First part of `part3`: `j t ≤ gain c r * t` for `t ∈ Ioc 0 r`. -/
lemma ray_le_gain_mul {j k : Curve} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hcr : c * r ^ 2 < 6)
    (hray : Ray j k c r) : ∀ t ∈ Ioc (0:ℝ) r, j t ≤ gain c r * t := by
  obtain ⟨hj_cd, hj0, hdj0, hprop⟩ := hray
  have hj_d1 : Differentiable ℝ j := hj_cd.differentiable (by simp)
  have hj_d2 : Differentiable ℝ (deriv j) :=
    (contDiff_infty_iff_deriv.mp hj_cd).2.differentiable (by simp)
  let g : ℝ → ℝ := fun t => if t = 0 then 1 else j t / t
  have hg_cont : ContinuousOn g (Icc 0 r) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hlim : Tendsto (fun x : ℝ => j x / x) (𝓝[≠] 0) (𝓝 1) := by
        have hj_at0 : HasDerivAt j 1 0 := by simpa [hdj0] using (hj_d1 0).hasDerivAt
        exact (hasDerivAt_iff_tendsto_slope.mp hj_at0).congr fun x => by simp [slope_def_field, hj0]
      have hlim' : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := by
        simpa [g] using hlim.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          simp [g, show x ≠ 0 from hx])
      exact (continuousAt_iff_punctured_nhds.mpr hlim').continuousWithinAt
    · have hcont : ContinuousAt (fun x => j x / x) t :=
        hj_d1.continuous.continuousAt.div continuousAt_id ht0
      have hev : g =ᶠ[𝓝 t] fun x => j x / x := by
        filter_upwards [eventually_ne_nhds ht0] with x hx
        simp [g, hx]
      exact (hcont.congr hev.symm).continuousWithinAt
  obtain ⟨t0, ht0_mem, ht0_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hr.le⟩ hg_cont
  let A : ℝ := g t0
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (by simpa [g] using ht0_max (left_mem_Icc.mpr hr.le))
  have hA_nn : 0 ≤ A := hA_pos.le
  have hj_le_A : ∀ t ∈ Icc (0:ℝ) r, j t ≤ A * t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [hj0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hle : j t / t ≤ A := by simpa [g, ht0] using ht0_max ht
      exact (div_le_iff₀ ht_pos).mp hle
  -- Bound deriv j x ≤ 1 + c * A * x^2 / 2 on Icc 0 r
  let f1 : ℝ → ℝ := fun x => deriv j x - 1 - c * A * x ^ 2 / 2
  have hf1_le : ∀ x ∈ Icc (0:ℝ) r, f1 x ≤ 0 := by
    have hanti : AntitoneOn f1 (Icc 0 r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      · exact ((hj_d2.continuous.sub continuous_const).sub
          ((continuous_const.mul (continuous_pow 2)).div_const 2)).continuousOn
      · intro x _
        have h : HasDerivAt f1 (deriv (deriv j) x - c * A * x) x := by
          have hp : HasDerivAt (fun x : ℝ => c * A * x ^ 2 / 2) (c * A * x) x :=
            (((hasDerivAt_pow 2 x).const_mul (c * A)).div_const 2).congr_deriv (by push_cast; ring)
          exact (((hj_d2 x).hasDerivAt.sub (hasDerivAt_const x 1)).sub hp).congr_deriv (by ring)
        exact h.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h : HasDerivAt f1 (deriv (deriv j) x - c * A * x) x := by
          have hp : HasDerivAt (fun x : ℝ => c * A * x ^ 2 / 2) (c * A * x) x :=
            (((hasDerivAt_pow 2 x).const_mul (c * A)).div_const 2).congr_deriv (by push_cast; ring)
          exact (((hj_d2 x).hasDerivAt.sub (hasDerivAt_const x 1)).sub hp).congr_deriv (by ring)
        rw [h.deriv]
        have ⟨hjp, hkc, hode⟩ := hprop x ⟨hx.1, hx.2.le⟩
        have h1 : deriv (deriv j) x ≤ c * j x := by rw [hode]; nlinarith
        have h2 : c * j x ≤ c * (A * x) := mul_le_mul_of_nonneg_left (hj_le_A x ⟨hx.1.le, hx.2.le⟩) hc
        linarith
    intro x hx
    calc f1 x ≤ f1 0 := hanti (left_mem_Icc.mpr hr.le) hx hx.1
      _ = 0 := by dsimp [f1]; rw [hdj0]; ring
  -- Bound j t ≤ t + c * A * t^3 / 6 on Icc 0 r
  let f2 : ℝ → ℝ := fun t => j t - t - c * A * t ^ 3 / 6
  have hf2_le : ∀ t ∈ Icc (0:ℝ) r, f2 t ≤ 0 := by
    have hanti : AntitoneOn f2 (Icc 0 r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      · exact ((hj_d1.continuous.sub continuous_id).sub
          ((continuous_const.mul (continuous_pow 3)).div_const 6)).continuousOn
      · intro x _
        have h : HasDerivAt f2 (deriv j x - 1 - c * A * x ^ 2 / 2) x := by
          have hp : HasDerivAt (fun x : ℝ => c * A * x ^ 3 / 6) (c * A * x ^ 2 / 2) x :=
            (((hasDerivAt_pow 3 x).const_mul (c * A)).div_const 6).congr_deriv (by push_cast; ring)
          exact ((hj_d1 x).hasDerivAt.sub (hasDerivAt_id x)).sub hp
        exact h.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h : HasDerivAt f2 (deriv j x - 1 - c * A * x ^ 2 / 2) x := by
          have hp : HasDerivAt (fun x : ℝ => c * A * x ^ 3 / 6) (c * A * x ^ 2 / 2) x :=
            (((hasDerivAt_pow 3 x).const_mul (c * A)).div_const 6).congr_deriv (by push_cast; ring)
          exact ((hj_d1 x).hasDerivAt.sub (hasDerivAt_id x)).sub hp
        rw [h.deriv]
        exact hf1_le x ⟨hx.1.le, hx.2.le⟩
    intro t ht
    calc f2 t ≤ f2 0 := hanti (left_mem_Icc.mpr hr.le) ht ht.1
      _ = 0 := by dsimp [f2]; rw [hj0]; ring
  have hden_pos : 0 < 1 - c * r ^ 2 / 6 := by linarith
  have hA_le : A ≤ gain c r := by
    unfold gain
    have hA_mul : A * (1 - c * r ^ 2 / 6) ≤ 1 := by
      by_cases ht0 : t0 = 0
      · have : A = 1 := by simp [A, g, ht0]
        rw [this]; nlinarith [sq_nonneg r]
      · have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_mem.1 (Ne.symm ht0)
        have hbound : j t0 ≤ t0 * (1 + c * A * t0 ^ 2 / 6) := by
          have := hf2_le t0 ht0_mem; dsimp [f2] at this; linarith
        have hA_eq : A = j t0 / t0 := by simp [A, g, ht0]
        have hA_ineq : A ≤ 1 + c * A * t0 ^ 2 / 6 := by
          calc A = j t0 / t0 := hA_eq
            _ ≤ 1 + c * A * t0 ^ 2 / 6 := (div_le_iff₀ ht0_pos).mpr (by linarith [hbound])
        have hsq : t0 ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) ht0_mem.2
        have hmono : c * A * t0 ^ 2 / 6 ≤ c * A * r ^ 2 / 6 := by
          have : 0 ≤ c * A := mul_nonneg hc hA_nn
          nlinarith
        linarith
    exact ((le_div_iff₀ hden_pos).mpr hA_mul).trans_eq (one_div _)
  intro t ht
  calc j t ≤ A * t := hj_le_A t ⟨ht.1.le, ht.2⟩
    _ ≤ gain c r * t := mul_le_mul_of_nonneg_right hA_le ht.1.le

/-- One-sided Sturm comparison bound: `j r - u r ≤ L * gain c r * r^4 / (12 - c * r^2)`. -/
lemma ray_sub_le {j k u v : Curve} {c r L : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) (hcr : c * r ^ 2 < 6) (hL : 0 ≤ L)
    (hj : Ray j k c r) (hu : Ray u v c r)
    (hkv : ∀ t ∈ Ioc (0:ℝ) r, |k t - v t| ≤ L * t) :
    j r - u r ≤ L * gain c r * r ^ 4 / (12 - c * r ^ 2) := by
  have hu_le : ∀ t ∈ Ioc (0:ℝ) r, u t ≤ gain c r * t := ray_le_gain_mul hc hr hcr hu
  obtain ⟨hj_cd, hj0, hdj0, hjp⟩ := hj
  obtain ⟨hu_cd, hu0, hdu0, hup⟩ := hu
  have hj_d1 : Differentiable ℝ j := hj_cd.differentiable (by simp)
  have hj_d2 : Differentiable ℝ (deriv j) :=
    (contDiff_infty_iff_deriv.mp hj_cd).2.differentiable (by simp)
  have hu_d1 : Differentiable ℝ u := hu_cd.differentiable (by simp)
  have hu_d2 : Differentiable ℝ (deriv u) :=
    (contDiff_infty_iff_deriv.mp hu_cd).2.differentiable (by simp)
  let G : ℝ := gain c r
  have hG_pos : 0 < G := by unfold G gain; exact inv_pos.mpr (by linarith)
  have hden_pos : 0 < 12 - c * r ^ 2 := by linarith
  let α : ℝ := L * G / (12 - c * r ^ 2)
  have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg hL hG_pos.le) hden_pos.le
  let p : ℝ → ℝ := fun t => α * t ^ 4
  let d : ℝ → ℝ := fun t => p t - (j t - u t)
  have hd_cd : ContDiff ℝ ∞ d :=
    (contDiff_const.mul (contDiff_id.pow 4)).sub (hj_cd.sub hu_cd)
  have hd_d1 : Differentiable ℝ d := hd_cd.differentiable (by simp)
  have hd_d2 : Differentiable ℝ (deriv d) :=
    (contDiff_infty_iff_deriv.mp hd_cd).2.differentiable (by simp)
  have hd0 : d 0 = 0 := by dsimp [d, p]; rw [hj0, hu0]; ring
  have hdp_eq : ∀ t, deriv d t = 4 * α * t ^ 3 - (deriv j t - deriv u t) := fun t => by
    have hp1 : HasDerivAt p (4 * α * t ^ 3) t :=
      ((hasDerivAt_pow 4 t).const_mul α).congr_deriv (by push_cast; ring)
    exact (hp1.sub ((hj_d1 t).hasDerivAt.sub (hu_d1 t).hasDerivAt)).deriv
  have hdd0 : deriv d 0 = 0 := by rw [hdp_eq 0, hdj0, hdu0]; ring
  have hddp_eq : ∀ t, deriv (deriv d) t = 12 * α * t ^ 2 - (deriv (deriv j) t - deriv (deriv u) t) := by
    intro t
    have hfun : deriv d = fun s => 4 * α * s ^ 3 - (deriv j s - deriv u s) := funext hdp_eq
    rw [hfun]
    have hp2 : HasDerivAt (fun s => 4 * α * s ^ 3) (12 * α * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (4 * α)).congr_deriv (by push_cast; ring)
    exact (hp2.sub ((hj_d2 t).hasDerivAt.sub (hu_d2 t).hasDerivAt)).deriv
  -- Differential inequality d'' + k d ≥ 0 on (0, r]
  have hd_ineq : ∀ t ∈ Ioc (0:ℝ) r, 0 ≤ deriv (deriv d) t + k t * d t := by
    intro t ht
    have ⟨_, hkc, hj_ode⟩ := hjp t ht
    have ⟨hu_pos, _, hu_ode⟩ := hup t ht
    rw [hddp_eq t, hj_ode, hu_ode]
    have hrew : 12 * α * t ^ 2 - (-k t * j t - -v t * u t) + k t * (p t - (j t - u t)) =
        (12 * α * t ^ 2 + k t * (α * t ^ 4)) - (v t - k t) * u t := by dsimp [p]; ring
    rw [hrew]
    have hp_ineq : L * G * t ^ 2 ≤ 12 * α * t ^ 2 + k t * (α * t ^ 4) := by
      have h1 : -c * (α * t ^ 4) ≤ k t * (α * t ^ 4) :=
        mul_le_mul_of_nonneg_right hkc (by positivity)
      have hsq : t ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
      have h2 : (12 - c * r ^ 2) ≤ 12 - c * t ^ 2 := by nlinarith
      have h3 : α * (12 - c * r ^ 2) = L * G := div_mul_cancel₀ _ hden_pos.ne'
      have h4 : L * G * t ^ 2 ≤ α * (12 - c * t ^ 2) * t ^ 2 := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hα_nn) (sq_nonneg t)
      linarith
    have hkv_ineq : (v t - k t) * u t ≤ L * G * t ^ 2 := by
      have h1 : v t - k t ≤ L * t := by
        have := (abs_le.mp (hkv t ht)).1; linarith
      calc (v t - k t) * u t
          ≤ (L * t) * u t := mul_le_mul_of_nonneg_right h1 hu_pos.le
        _ ≤ (L * t) * (G * t) := mul_le_mul_of_nonneg_left (hu_le t ht) (mul_nonneg hL ht.1.le)
        _ = L * G * t ^ 2 := by ring
    linarith
  -- Wronskian Q = j * d' - j' * d ≥ 0 on [0, r]
  let Q : ℝ → ℝ := fun t => j t * deriv d t - deriv j t * d t
  have hQ_nn : ∀ t ∈ Icc (0:ℝ) r, 0 ≤ Q t := by
    have hmono : MonotoneOn Q (Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      · exact ((hj_d1.continuous.mul hd_d2.continuous).sub (hj_d2.continuous.mul hd_d1.continuous)).continuousOn
      · intro t _
        have h : HasDerivAt Q (j t * deriv (deriv d) t - deriv (deriv j) t * d t) t :=
          (((hj_d1 t).hasDerivAt.mul (hd_d2 t).hasDerivAt).sub
            ((hj_d2 t).hasDerivAt.mul (hd_d1 t).hasDerivAt)).congr_deriv (by ring)
        exact h.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h : HasDerivAt Q (j t * deriv (deriv d) t - deriv (deriv j) t * d t) t :=
          (((hj_d1 t).hasDerivAt.mul (hd_d2 t).hasDerivAt).sub
            ((hj_d2 t).hasDerivAt.mul (hd_d1 t).hasDerivAt)).congr_deriv (by ring)
        rw [h.deriv]
        have ⟨hjt_pos, _, hj_ode⟩ := hjp t ⟨ht.1, ht.2.le⟩
        rw [hj_ode]
        have : j t * deriv (deriv d) t - -k t * j t * d t = j t * (deriv (deriv d) t + k t * d t) := by ring
        rw [this]
        exact mul_nonneg hjt_pos.le (hd_ineq t ⟨ht.1, ht.2.le⟩)
    intro t ht
    calc 0 = Q 0 := by dsimp [Q]; rw [hj0, hdd0, hdj0, hd0]; ring
      _ ≤ Q t := hmono (left_mem_Icc.mpr hr.le) ht ht.1
  -- Quotient q = d / j (0 at 0) is monotone on [0, r]
  let q : ℝ → ℝ := fun t => if t = 0 then 0 else d t / j t
  have hq_cont : ContinuousOn q (Icc 0 r) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hnum : Tendsto (fun x : ℝ => d x / x) (𝓝[≠] 0) (𝓝 0) := by
        have hd_at0 : HasDerivAt d 0 0 := by simpa [hdd0] using (hd_d1 0).hasDerivAt
        exact (hasDerivAt_iff_tendsto_slope.mp hd_at0).congr fun x => by simp [slope_def_field, hd0]
      have hden : Tendsto (fun x : ℝ => j x / x) (𝓝[≠] 0) (𝓝 1) := by
        have hj_at0 : HasDerivAt j 1 0 := by simpa [hdj0] using (hj_d1 0).hasDerivAt
        exact (hasDerivAt_iff_tendsto_slope.mp hj_at0).congr fun x => by simp [slope_def_field, hj0]
      have hlim : Tendsto (fun x : ℝ => d x / j x) (𝓝[≠] 0) (𝓝 0) := by
        have := hnum.div hden one_ne_zero
        simp only [zero_div] at this
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact div_div_div_cancel_right₀ hx (d x) (j x)
      have hlim' : Tendsto q (𝓝[≠] 0) (𝓝 (q 0)) := by
        simpa [q] using hlim.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          simp [q, show x ≠ 0 from hx])
      exact (continuousAt_iff_punctured_nhds.mpr hlim').continuousWithinAt
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hjt_ne : j t ≠ 0 := (hjp t ⟨ht_pos, ht.2⟩).1.ne'
      have hcont : ContinuousAt (fun x => d x / j x) t :=
        hd_d1.continuous.continuousAt.div hj_d1.continuous.continuousAt hjt_ne
      have hev : q =ᶠ[𝓝 t] fun x => d x / j x := by
        filter_upwards [eventually_ne_nhds ht0] with x hx
        simp [q, hx]
      exact (hcont.congr hev.symm).continuousWithinAt
  have hq_mono : MonotoneOn q (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hq_cont
    · intro t ht
      rw [interior_Icc] at ht
      have hjt_ne : j t ≠ 0 := (hjp t ⟨ht.1, ht.2.le⟩).1.ne'
      have hdq : HasDerivAt (fun x => d x / j x) (Q t / j t ^ 2) t :=
        ((hd_d1 t).hasDerivAt.div (hj_d1 t).hasDerivAt hjt_ne).congr_deriv (by dsimp [Q]; ring)
      have hev : q =ᶠ[𝓝 t] fun x => d x / j x := by
        filter_upwards [eventually_ne_nhds ht.1.ne'] with x hx
        simp [q, hx]
      exact (hdq.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hjt_pos : 0 < j t := (hjp t ⟨ht.1, ht.2.le⟩).1
      have hdq : HasDerivAt (fun x => d x / j x) (Q t / j t ^ 2) t :=
        ((hd_d1 t).hasDerivAt.div (hj_d1 t).hasDerivAt hjt_pos.ne').congr_deriv (by dsimp [Q]; ring)
      have hev : q =ᶠ[𝓝 t] fun x => d x / j x := by
        filter_upwards [eventually_ne_nhds ht.1.ne'] with x hx
        simp [q, hx]
      rw [(hdq.congr_of_eventuallyEq hev).deriv]
      exact div_nonneg (hQ_nn t ⟨ht.1.le, ht.2.le⟩) (sq_nonneg _)
  have hqr_nn : 0 ≤ d r / j r := by
    have := hq_mono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
    simpa [q, hr.ne'] using this
  have hjr_pos : 0 < j r := (hjp r ⟨hr, le_rfl⟩).1
  have hdr_nn : 0 ≤ d r := by
    have := mul_nonneg hqr_nn hjr_pos.le
    rwa [div_mul_cancel₀ _ hjr_pos.ne'] at this
  dsimp [d, p, α, G] at hdr_nn
  linarith [show L * gain c r / (12 - c * r ^ 2) * r ^ 4 = L * gain c r * r ^ 4 / (12 - c * r ^ 2) by ring]

/-- Helper: Part 3 of `main`. -/
lemma part3 :
    ∀ j k u v : Curve, ∀ c r L : ℝ, 0 ≤ c → 0 < r → c * r ^ 2 < 6 → 0 ≤ L →
      Ray j k c r → Ray u v c r → (∀ t ∈ Ioc (0:ℝ) r, |k t - v t| ≤ L * t) →
      (∀ t ∈ Ioc (0:ℝ) r, j t ≤ gain c r * t) ∧
      |(j r / r) ^ 2 - (u r / r) ^ 2| ≤
        2 * L * (gain c r) ^ 2 * r ^ 3 / (12 - c * r ^ 2) := by
  intro j k u v c r L hc hr hcr hL hj hu hkv
  have hj_le := ray_le_gain_mul hc hr hcr hj
  have hu_le := ray_le_gain_mul hc hr hcr hu
  refine ⟨hj_le, ?_⟩
  have hsub1 : j r - u r ≤ L * gain c r * r ^ 4 / (12 - c * r ^ 2) :=
    ray_sub_le hc hr hcr hL hj hu hkv
  have hsub2 : u r - j r ≤ L * gain c r * r ^ 4 / (12 - c * r ^ 2) :=
    ray_sub_le hc hr hcr hL hu hj (fun t ht => by rw [abs_sub_comm]; exact hkv t ht)
  have habs_sub : |j r - u r| ≤ L * gain c r * r ^ 4 / (12 - c * r ^ 2) :=
    abs_le.mpr ⟨by linarith, hsub1⟩
  have hjr_pos : 0 < j r := (hj.2.2.2 r ⟨hr, le_rfl⟩).1
  have hur_pos : 0 < u r := (hu.2.2.2 r ⟨hr, le_rfl⟩).1
  have hG_pos : 0 < gain c r := inv_pos.mpr (by linarith)
  have hsum : j r / r + u r / r ≤ 2 * gain c r := by
    have h1 : j r / r ≤ gain c r := (div_le_iff₀ hr).mpr (hj_le r ⟨hr, le_rfl⟩)
    have h2 : u r / r ≤ gain c r := (div_le_iff₀ hr).mpr (hu_le r ⟨hr, le_rfl⟩)
    linarith
  have hfac : |(j r / r) ^ 2 - (u r / r) ^ 2| = (j r / r + u r / r) * (|j r - u r| / r) := by
    have : (j r / r) ^ 2 - (u r / r) ^ 2 = (j r / r + u r / r) * ((j r - u r) / r) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity), abs_div, abs_of_pos hr]
  rw [hfac]
  calc (j r / r + u r / r) * (|j r - u r| / r)
      ≤ (2 * gain c r) * ((L * gain c r * r ^ 4 / (12 - c * r ^ 2)) / r) := by
        gcongr
    _ = 2 * L * (gain c r) ^ 2 * r ^ 3 / (12 - c * r ^ 2) := by
        field_simp [hr.ne']

/-- Helper: Part 4 of `main`. -/
lemma part4 :
    ∀ J : Polar, ∀ c r B : ℝ, 0 ≤ c → 0 < r → c * r ^ 2 < 6 → 0 ≤ B →
      (∀ θ, Ray (fun t => J t θ) (fun t => K J t θ) c r) →
      (∀ t ∈ Ioc (0:ℝ) r, Differentiable ℝ (K J t) ∧
        ∀ θ, |deriv (K J t) θ| ≤ B * J t θ) →
      ∀ θ, |deriv (coefficient J r) θ| ≤ 2 * B * (gain c r) ^ 3 * r ^ 3 / (12 - c * r ^ 2) := by
  intro J c r B hc hr hcr hB hrays hK θ
  have hG_pos : 0 < gain c r := inv_pos.mpr (by linarith)
  have hden_pos : 0 < 12 - c * r ^ 2 := by linarith
  let C : ℝ := 2 * B * (gain c r) ^ 3 * r ^ 3 / (12 - c * r ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  by_cases hdiff : DifferentiableAt ℝ (coefficient J r) θ
  · have hlip : ∀ θ', |coefficient J r θ' - coefficient J r θ| ≤ C * |θ' - θ| := by
      intro θ'
      have hKv : ∀ t ∈ Ioc (0:ℝ) r, |K J t θ' - K J t θ| ≤ (B * gain c r * |θ' - θ|) * t := by
        intro t ht
        have ⟨hKdiff, hKbd⟩ := hK t ht
        have hmvt : ‖K J t θ' - K J t θ‖ ≤ (B * gain c r * t) * ‖θ' - θ‖ := by
          apply Convex.norm_image_sub_le_of_norm_deriv_le
            (fun s _ => hKdiff s)
            (fun s _ => by
              rw [Real.norm_eq_abs]
              calc |deriv (K J t) s|
                  ≤ B * J t s := hKbd s
                _ ≤ B * (gain c r * t) :=
                  mul_le_mul_of_nonneg_left (ray_le_gain_mul hc hr hcr (hrays s) t ht) hB
                _ = B * gain c r * t := by ring)
            convex_univ trivial trivial
        simpa [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using hmvt
      have hp := (part3 (fun t => J t θ') (fun t => K J t θ') (fun t => J t θ) (fun t => K J t θ)
        c r (B * gain c r * |θ' - θ|) hc hr hcr (by positivity) (hrays θ') (hrays θ) hKv).2
      calc |coefficient J r θ' - coefficient J r θ|
          = |(J r θ' / r) ^ 2 - (J r θ / r) ^ 2| := rfl
        _ ≤ 2 * (B * gain c r * |θ' - θ|) * (gain c r) ^ 2 * r ^ 3 / (12 - c * r ^ 2) := hp
        _ = C * |θ' - θ| := by dsimp [C]; ring
    have hlim : Tendsto (fun θ' => |slope (coefficient J r) θ θ'|) (𝓝[≠] θ)
        (𝓝 |deriv (coefficient J r) θ|) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with θ' hne
    have hpos : 0 < |θ' - θ| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [slope_def_field, abs_div, div_le_iff₀ hpos]
    exact hlip θ'
  · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]
    exact hC_nn

end OMA.P_mo_501997

theorem OMA.solution : type_of% @OMA.S_mo_501997.main :=
  ⟨OMA.P_mo_501997.part1, OMA.P_mo_501997.part2, OMA.P_mo_501997.part3, OMA.P_mo_501997.part4⟩
