import OMAStatements.S_mo_263938

open OMA.S_mo_263938
open scoped BigOperators Topology
open Set Filter

namespace OMA.P_mo_263938

noncomputable section

/-! ### Basic 1D calculus helpers -/

lemma deriv_nonneg_of_isMaxOn_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmax : ∀ s ∈ Icc a b, g s ≤ g b) (hd : DifferentiableAt ℝ g b) :
    0 ≤ deriv g b := by
  by_contra hlt
  push_neg at hlt
  have htend := hd.hasDerivAt.tendsto_slope_zero
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h⁻¹ • (g (b + h) - g b) < 0 :=
    htend.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hmem⟩
  let r : ℝ := min (δ / 2) ((b - a) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hr_lt_ba : r < b - a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hab))
  have hslope : (-r)⁻¹ • (g (b + (-r)) - g b) < 0 := by
    apply hmem
    · simp [Real.dist_eq, abs_of_pos hr_pos, hr_lt_δ]
    · simp [hr_pos.ne']
  simp only [smul_eq_mul] at hslope
  have hneg : (-r)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr hr_pos)
  have hgt : 0 < g (b + (-r)) - g b := pos_of_mul_neg_right hslope hneg.le
  have hmemIcc : b + (-r) ∈ Icc a b := ⟨by linarith, by linarith⟩
  linarith [hmax _ hmemIcc]

lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} (hmax : IsLocalMax f 0)
    (hf : Differentiable ℝ f) (hd : DifferentiableAt ℝ (deriv f) 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra hgt
  push_neg at hgt
  have h0 : deriv f 0 = 0 := hmax.deriv_eq_zero
  have htend := hd.hasDerivAt.tendsto_slope_zero
  have hev1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < s⁻¹ • (deriv f (0 + s) - deriv f 0) :=
    htend.eventually (Ioi_mem_nhds hgt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  rcases hev1 with ⟨δ₁, hδ₁, hmem1⟩
  have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), f s ≤ f 0 := hmax
  rw [Metric.eventually_nhds_iff] at hev2
  rcases hev2 with ⟨δ₂, hδ₂, hmem2⟩
  let c : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hc_pos : 0 < c := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hc_lt_δ₁ : c < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hc_lt_δ₂ : c < δ₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hc_pos
    hf.continuous.continuousOn (fun x _ => (hf x).differentiableWithinAt)
  have hξ_pos : 0 < ξ := hξ.1
  have hξ_lt_δ₁ : ξ < δ₁ := lt_trans hξ.2 hc_lt_δ₁
  have hpos_slope : 0 < ξ⁻¹ • (deriv f (0 + ξ) - deriv f 0) := by
    apply hmem1
    · simp [Real.dist_eq, abs_of_pos hξ_pos, hξ_lt_δ₁]
    · simp [hξ_pos.ne']
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hpos_slope
  have hderiv_pos : 0 < deriv f ξ := pos_of_mul_pos_right hpos_slope (inv_pos.mpr hξ_pos).le
  have hfc_gt : f 0 < f c := by
    rw [hslope, sub_zero] at hderiv_pos
    have := (div_pos_iff_of_pos_right hc_pos).mp hderiv_pos
    linarith
  have hfc_le : f c ≤ f 0 := hmem2 (by simp [Real.dist_eq, abs_of_pos hc_pos, hc_lt_δ₂])
  linarith

/-! ### Coordinate line and norm squared derivatives -/

lemma coordinateLine_apply {n : ℕ} (x : Point n) (i j : Fin n) (s : ℝ) :
    coordinateLine x i s j = if j = i then x i + s else x j := by
  simp only [coordinateLine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

lemma norm_sq_coordinateLine_sub {n : ℕ} (x₀ x : Point n) (i : Fin n) (s : ℝ) :
    ‖coordinateLine x i s - x₀‖ ^ 2 =
      ‖x - x₀‖ ^ 2 + 2 * (x i - x₀ i) * s + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have hsplit : ∀ f : Fin n → ℝ, ∑ j : Fin n, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
  rw [hsplit, hsplit]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, (coordinateLine x i s j - x₀ j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (x j - x₀ j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [coordinateLine_apply, hne]
  rw [hrest]
  simp only [coordinateLine_apply, ↓reduceIte]
  ring

/-! ### Part 1: arctan transformation and barrier maximum principle -/

lemma arctan_solves_heat {n : ℕ} {u : ℝ → Point n → ℝ} {T : ℝ} (hsol : Solves u T) :
    let v : ℝ → Point n → ℝ := fun t x => Real.arctan (u t x)
    ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ univ) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : Point n,
        RegularAt v t x ∧ deriv (fun s => v s x) t = laplacian v t x := by
  intro v
  refine ⟨Real.continuous_arctan.comp_continuousOn hsol.1, fun t ht x => ?_⟩
  obtain ⟨hreg, hpde⟩ := hsol.2 t ht x
  have h1 : 0 < 1 + u t x ^ 2 := by positivity
  have htime : HasDerivAt (fun s => v s x)
      ((1 / (1 + u t x ^ 2)) * deriv (fun s => u s x) t) t := by
    exact (Real.hasDerivAt_arctan (u t x)).comp t hreg.1.hasDerivAt
  have hslice_deriv : ∀ i : Fin n, ∀ s : ℝ,
      HasDerivAt (slice v t x i)
        (deriv (slice u t x i) s / (1 + slice u t x i s ^ 2)) s := by
    intro i s
    have hd := (Real.hasDerivAt_arctan (slice u t x i s)).comp s ((hreg.2 i).1 s).hasDerivAt
    exact hd.congr_deriv (by ring)
  have hslice_eq : ∀ i : Fin n, deriv (slice v t x i) =
      fun s => deriv (slice u t x i) s / (1 + slice u t x i s ^ 2) := by
    intro i
    funext s
    exact (hslice_deriv i s).deriv
  have hslice_d2 : ∀ i : Fin n,
      HasDerivAt (deriv (slice v t x i))
        ((deriv (deriv (slice u t x i)) 0 -
          (2 * u t x / (1 + u t x ^ 2)) * spatialD u t x i ^ 2) / (1 + u t x ^ 2)) 0 := by
    intro i
    rw [hslice_eq i]
    have hu0 : slice u t x i 0 = u t x := by
      simp [slice, coordinateLine]
    have hdu : HasDerivAt (slice u t x i) (spatialD u t x i) 0 :=
      ((hreg.2 i).1 0).hasDerivAt
    have hddu : HasDerivAt (deriv (slice u t x i)) (deriv (deriv (slice u t x i)) 0) 0 :=
      (hreg.2 i).2.hasDerivAt
    have hden : HasDerivAt (fun s => 1 + slice u t x i s ^ 2)
        (2 * u t x * spatialD u t x i) 0 := by
      have hsq : HasDerivAt (fun s => slice u t x i s ^ 2)
          (2 * slice u t x i 0 ^ (2 - 1) * spatialD u t x i) 0 := hdu.pow 2
      have hadd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hsq
      exact hadd.congr_deriv (by simp [hu0])
    have hdiv := hddu.div hden (by rw [hu0]; exact h1.ne')
    refine hdiv.congr_deriv ?_
    rw [hu0]
    simp only [spatialD]
    field_simp [h1.ne']
  refine ⟨⟨htime.differentiableAt, fun i =>
    ⟨fun s => (hslice_deriv i s).differentiableAt, (hslice_d2 i).differentiableAt⟩⟩, ?_⟩
  rw [htime.deriv, hpde]
  have hsum : laplacian v t x =
      ∑ i : Fin n, (deriv (deriv (slice u t x i)) 0 -
        (2 * u t x / (1 + u t x ^ 2)) * spatialD u t x i ^ 2) / (1 + u t x ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => (hslice_d2 i).deriv
  rw [hsum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [laplacian, gradientNormSq]
  ring

lemma heat_barrier_upper {n : ℕ} {v : ℝ → Point n → ℝ} {T : ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ univ))
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x : Point n,
      RegularAt v t x ∧ deriv (fun s => v s x) t = laplacian v t x)
    {x₀ : Point n} {R A M t : ℝ} (hR : 0 < R) (hAM : A ≤ M) (ht : t ∈ Ioo 0 T)
    (hbdd : ∀ s ∈ Icc 0 t, ∀ y ∈ Metric.closedBall x₀ R, v s y ≤ M)
    (hinit : ∀ y ∈ Metric.ball x₀ R, v 0 y ≤ A) :
    ∀ y ∈ Metric.closedBall x₀ R,
      v t y ≤ A + (M - A) * ((‖y - x₀‖ ^ 2 + 2 * (n : ℝ) * t) / R ^ 2) := by
  intro y hy
  have hstep : ∀ ε > 0,
      v t y ≤ A + (M - A) * ((‖y - x₀‖ ^ 2 + 2 * (n : ℝ) * t) / R ^ 2) + ε * t := by
    intro ε hε
    let w : ℝ → Point n → ℝ := fun s z =>
      A + (M - A) * ((‖z - x₀‖ ^ 2 + 2 * (n : ℝ) * s) / R ^ 2) + ε * s
    let Φ : ℝ × Point n → ℝ := fun p => v p.1 p.2 - w p.1 p.2
    let S : Set (ℝ × Point n) := Icc 0 t ×ˢ Metric.closedBall x₀ R
    have hS_compact : IsCompact S := isCompact_Icc.prod (isCompact_closedBall x₀ R)
    have hS_nonempty : S.Nonempty := ⟨(0, x₀), ⟨le_rfl, ht.1.le⟩, Metric.mem_closedBall_self hR.le⟩
    have hS_sub : S ⊆ Ico 0 T ×ˢ univ := by
      rintro ⟨s, z⟩ ⟨hs, _⟩
      exact ⟨⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩, trivial⟩
    have hw_cont : Continuous (fun p : ℝ × Point n => w p.1 p.2) := by
      unfold w
      fun_prop
    have hΦ_cont : ContinuousOn Φ S :=
      (hcont.mono hS_sub).sub hw_cont.continuousOn
    obtain ⟨⟨s₀, y₀⟩, hp₀_mem, hp₀_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hΦ_cont
    have hmax_le : Φ (s₀, y₀) ≤ 0 := by
      by_cases hs₀ : s₀ = 0
      · subst hs₀
        by_cases hy₀ : y₀ ∈ Metric.ball x₀ R
        · have hv0 : v 0 y₀ ≤ A := hinit y₀ hy₀
          have hw0 : A ≤ w 0 y₀ := by
            dsimp [w]
            have hnonneg : 0 ≤ (M - A) * ((‖y₀ - x₀‖ ^ 2 + 2 * (n : ℝ) * 0) / R ^ 2) := by
              have hMA : 0 ≤ M - A := sub_nonneg.mpr hAM
              positivity
            linarith
          dsimp [Φ]
          linarith
        · have hdist : ‖y₀ - x₀‖ = R := by
            have hle : dist y₀ x₀ ≤ R := Metric.mem_closedBall.mp hp₀_mem.2
            have hge : R ≤ dist y₀ x₀ := le_of_not_gt (by simpa [Metric.mem_ball] using hy₀)
            rw [← dist_eq_norm]
            exact le_antisymm hle hge
          have hw0 : w 0 y₀ = M := by
            dsimp [w]
            rw [hdist]
            field_simp [hR.ne']
            ring
          have hv0 : v 0 y₀ ≤ M := hbdd 0 hp₀_mem.1 y₀ hp₀_mem.2
          dsimp [Φ]
          linarith
      · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hp₀_mem.1.1 (Ne.symm hs₀)
        by_cases hy₀ : y₀ ∈ Metric.ball x₀ R
        · exfalso
          have hs₀_mem : s₀ ∈ Ioo 0 T := ⟨hs₀_pos, lt_of_le_of_lt hp₀_mem.1.2 ht.2⟩
          obtain ⟨hreg, hpde⟩ := hheat s₀ hs₀_mem y₀
          -- Time derivative at s₀ is ≥ 0
          have hw_time : HasDerivAt (fun s => w s y₀)
              ((M - A) * (2 * (n : ℝ) / R ^ 2) + ε) s₀ := by
            have h1 : HasDerivAt (fun s => (‖y₀ - x₀‖ ^ 2 + 2 * (n : ℝ) * s) / R ^ 2)
                (2 * (n : ℝ) / R ^ 2) s₀ := by
              have ha := (hasDerivAt_const s₀ (‖y₀ - x₀‖ ^ 2)).add
                ((hasDerivAt_id s₀).const_mul (2 * (n : ℝ)))
              exact (ha.div_const (R ^ 2)).congr_deriv (by ring)
            have h2 := (hasDerivAt_const s₀ A).add (h1.const_mul (M - A))
            have h3 := h2.add ((hasDerivAt_id s₀).const_mul ε)
            exact h3.congr_deriv (by ring)
          have htime_diff : HasDerivAt (fun s => v s y₀ - w s y₀)
              (deriv (fun s => v s y₀) s₀ - ((M - A) * (2 * (n : ℝ) / R ^ 2) + ε)) s₀ :=
            hreg.1.hasDerivAt.sub hw_time
          have htime_ge : 0 ≤ deriv (fun s => v s y₀ - w s y₀) s₀ := by
            apply deriv_nonneg_of_isMaxOn_Icc hs₀_pos _ htime_diff.differentiableAt
            intro s hs
            have hmemS : (s, y₀) ∈ S := ⟨⟨hs.1, le_trans hs.2 hp₀_mem.1.2⟩, hp₀_mem.2⟩
            exact hp₀_max hmemS
          rw [htime_diff.deriv] at htime_ge
          -- Spatial second derivatives at y₀ are ≤ 0
          have hlap_le : laplacian v s₀ y₀ ≤ (M - A) * (2 * (n : ℝ) / R ^ 2) := by
            have hterm : ∀ i : Fin n,
                deriv (deriv (slice v s₀ y₀ i)) 0 ≤ (M - A) * (2 / R ^ 2) := by
              intro i
              have hw_slice : ∀ s : ℝ, slice w s₀ y₀ i s =
                  A + (M - A) * ((‖y₀ - x₀‖ ^ 2 + 2 * (y₀ i - x₀ i) * s + s ^ 2 +
                    2 * (n : ℝ) * s₀) / R ^ 2) + ε * s₀ := by
                intro s
                dsimp [slice, w]
                rw [norm_sq_coordinateLine_sub]
              have hw_d1 : ∀ s : ℝ, HasDerivAt (slice w s₀ y₀ i)
                  ((M - A) * ((2 * (y₀ i - x₀ i) + 2 * s) / R ^ 2)) s := by
                intro s
                have heq : slice w s₀ y₀ i = fun s =>
                    A + (M - A) * ((‖y₀ - x₀‖ ^ 2 + 2 * (y₀ i - x₀ i) * s + s ^ 2 +
                      2 * (n : ℝ) * s₀) / R ^ 2) + ε * s₀ := funext hw_slice
                rw [heq]
                have hpoly : HasDerivAt
                    (fun s => ‖y₀ - x₀‖ ^ 2 + 2 * (y₀ i - x₀ i) * s + s ^ 2 + 2 * (n : ℝ) * s₀)
                    (2 * (y₀ i - x₀ i) + 2 * s) s := by
                  have hlin := (hasDerivAt_const s (‖y₀ - x₀‖ ^ 2)).add
                    ((hasDerivAt_id s).const_mul (2 * (y₀ i - x₀ i)))
                  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s ^ (2 - 1)) s :=
                    hasDerivAt_pow 2 s
                  have htot := (hlin.add hsq).add (hasDerivAt_const s (2 * (n : ℝ) * s₀))
                  exact htot.congr_deriv (by ring)
                have hdiv := ((hasDerivAt_const s A).add
                  ((hpoly.div_const (R ^ 2)).const_mul (M - A))).add
                  (hasDerivAt_const s (ε * s₀))
                exact hdiv.congr_deriv (by ring)
              have hw_d1_eq : deriv (slice w s₀ y₀ i) =
                  fun s => (M - A) * ((2 * (y₀ i - x₀ i) + 2 * s) / R ^ 2) :=
                funext fun s => (hw_d1 s).deriv
              have hw_d2 : HasDerivAt (deriv (slice w s₀ y₀ i)) ((M - A) * (2 / R ^ 2)) 0 := by
                rw [hw_d1_eq]
                have hlin := (hasDerivAt_const (0 : ℝ) (2 * (y₀ i - x₀ i))).add
                  ((hasDerivAt_id (0 : ℝ)).const_mul 2)
                exact ((hlin.div_const (R ^ 2)).const_mul (M - A)).congr_deriv (by ring)
              have hdiff_d1 : ∀ s : ℝ,
                  HasDerivAt (fun r => slice v s₀ y₀ i r - slice w s₀ y₀ i r)
                    (deriv (slice v s₀ y₀ i) s - deriv (slice w s₀ y₀ i) s) s := fun s =>
                ((hreg.2 i).1 s).hasDerivAt.sub (hw_d1 s) |>.congr_deriv (by rw [(hw_d1 s).deriv])
              have hdiff_d1_eq : deriv (fun r => slice v s₀ y₀ i r - slice w s₀ y₀ i r) =
                  fun s => deriv (slice v s₀ y₀ i) s - deriv (slice w s₀ y₀ i) s :=
                funext fun s => (hdiff_d1 s).deriv
              have hdiff_d2 : HasDerivAt
                  (deriv (fun r => slice v s₀ y₀ i r - slice w s₀ y₀ i r))
                  (deriv (deriv (slice v s₀ y₀ i)) 0 - (M - A) * (2 / R ^ 2)) 0 := by
                rw [hdiff_d1_eq]
                exact (hreg.2 i).2.hasDerivAt.sub hw_d2
              have hlocmax : IsLocalMax (fun r => slice v s₀ y₀ i r - slice w s₀ y₀ i r) 0 := by
                have hcont_line : Continuous (fun r => coordinateLine y₀ i r) := by
                  unfold coordinateLine
                  fun_prop
                have hmem_nhds : {r : ℝ | coordinateLine y₀ i r ∈ Metric.ball x₀ R} ∈ 𝓝 (0 : ℝ) := by
                  apply hcont_line.continuousAt.preimage_mem_nhds
                  have h0eq : coordinateLine y₀ i 0 = y₀ := by simp [coordinateLine]
                  rw [h0eq]
                  exact Metric.isOpen_ball.mem_nhds hy₀
                filter_upwards [hmem_nhds] with r hr
                have h0eq : coordinateLine y₀ i 0 = y₀ := by simp [coordinateLine]
                have hmemS : (s₀, coordinateLine y₀ i r) ∈ S :=
                  ⟨hp₀_mem.1, Metric.ball_subset_closedBall hr⟩
                simpa [slice, Φ, h0eq] using hp₀_max hmemS
              have hle0 := second_deriv_nonpos_of_isLocalMax hlocmax
                (fun s => (hdiff_d1 s).differentiableAt) hdiff_d2.differentiableAt
              rw [hdiff_d2.deriv] at hle0
              linarith
            calc laplacian v s₀ y₀
                = ∑ i : Fin n, deriv (deriv (slice v s₀ y₀ i)) 0 := rfl
              _ ≤ ∑ _i : Fin n, (M - A) * (2 / R ^ 2) := Finset.sum_le_sum fun i _ => hterm i
              _ = (M - A) * (2 * (n : ℝ) / R ^ 2) := by
                  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                  ring
          linarith [hpde, htime_ge, hlap_le, hε]
        · have hdist : ‖y₀ - x₀‖ = R := by
            have hle : dist y₀ x₀ ≤ R := Metric.mem_closedBall.mp hp₀_mem.2
            have hge : R ≤ dist y₀ x₀ := le_of_not_gt (by simpa [Metric.mem_ball] using hy₀)
            rw [← dist_eq_norm]
            exact le_antisymm hle hge
          have hw_ge : M ≤ w s₀ y₀ := by
            dsimp [w]
            rw [hdist]
            have hMA : 0 ≤ M - A := sub_nonneg.mpr hAM
            have h1 : 1 ≤ (R ^ 2 + 2 * (n : ℝ) * s₀) / R ^ 2 := by
              rw [one_le_div (sq_pos_of_pos hR)]
              have : 0 ≤ 2 * (n : ℝ) * s₀ := by positivity
              linarith
            have h2 : M - A ≤ (M - A) * ((R ^ 2 + 2 * (n : ℝ) * s₀) / R ^ 2) := by
              nlinarith
            have h3 : 0 ≤ ε * s₀ := by positivity
            linarith
          have hv_le : v s₀ y₀ ≤ M := hbdd s₀ hp₀_mem.1 y₀ hp₀_mem.2
          dsimp [Φ]
          linarith
    have hty_mem : (t, y) ∈ S := ⟨⟨ht.1.le, le_rfl⟩, hy⟩
    have hle : Φ (t, y) ≤ 0 := le_trans (hp₀_max hty_mem) hmax_le
    dsimp [Φ, w] at hle
    linarith
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h := hstep (δ / t) (div_pos hδ ht.1)
  rwa [div_mul_cancel₀ _ ht.1.ne'] at h

lemma part1 :
    ∀ (n : ℕ) (u : ℝ → Point n → ℝ) (T : ℝ), Solves u T →
      ∀ (x₀ x : Point n) (R K t : ℝ), 0 < R → 0 ≤ K → t ∈ Ioo 0 T →
        x ∈ Metric.ball x₀ (R / 2) → 16 * (n : ℝ) * t ≤ R ^ 2 →
        (∀ y ∈ Metric.ball x₀ R, |u 0 y| ≤ K) →
        |u t x| ≤ Real.tan ((Real.arctan K + Real.pi / 2) / 2) := by
  intro n u T hsol x₀ x R K t hR hK ht hx htime hinit
  let v : ℝ → Point n → ℝ := fun s y => Real.arctan (u s y)
  obtain ⟨hv_cont, hv_heat⟩ := arctan_solves_heat hsol
  have hAM : Real.arctan K ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two K).le
  have hx_cb : x ∈ Metric.closedBall x₀ R := by
    have : dist x x₀ < R / 2 := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by linarith)
  have hfrac : (‖x - x₀‖ ^ 2 + 2 * (n : ℝ) * t) / R ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hR) (by norm_num : (0 : ℝ) < 2)]
    have hnorm : ‖x - x₀‖ < R / 2 := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hx
    have hsq : ‖x - x₀‖ ^ 2 ≤ (R / 2) ^ 2 := by
      nlinarith [norm_nonneg (x - x₀)]
    nlinarith
  have hupper : v t x ≤ (Real.arctan K + Real.pi / 2) / 2 := by
    have h1 := heat_barrier_upper hv_cont hv_heat hR hAM ht
      (fun s _ y _ => (Real.arctan_lt_pi_div_two (u s y)).le)
      (fun y hy => Real.arctan_mono (le_trans (le_abs_self _) (hinit y hy)))
      x hx_cb
    have hMA : 0 ≤ Real.pi / 2 - Real.arctan K := sub_nonneg.mpr hAM
    have h2 : (Real.pi / 2 - Real.arctan K) * ((‖x - x₀‖ ^ 2 + 2 * (n : ℝ) * t) / R ^ 2) ≤
        (Real.pi / 2 - Real.arctan K) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hfrac hMA
    linarith
  have hneg_cont : ContinuousOn (Function.uncurry (fun s y => -v s y)) (Ico 0 T ×ˢ univ) :=
    hv_cont.neg
  have hneg_heat : ∀ s ∈ Ioo 0 T, ∀ y : Point n,
      RegularAt (fun r z => -v r z) s y ∧
        deriv (fun r => -v r y) s = laplacian (fun r z => -v r z) s y := by
    intro s hs y
    obtain ⟨hreg, hpde⟩ := hv_heat s hs y
    have hslice_neg : ∀ i : Fin n, slice (fun r z => -v r z) s y i = fun r => -(slice v s y i r) :=
      fun _ => rfl
    have hderiv_neg : ∀ i : Fin n, deriv (slice (fun r z => -v r z) s y i) =
        fun r => -(deriv (slice v s y i) r) := by
      intro i
      funext r
      rw [hslice_neg i]
      exact ((hreg.2 i).1 r).hasDerivAt.neg.deriv
    refine ⟨⟨hreg.1.neg, fun i => ⟨fun r => ((hreg.2 i).1 r).neg, ?_⟩⟩, ?_⟩
    · rw [hderiv_neg i]
      exact (hreg.2 i).2.neg
    · have ht_neg : deriv (fun r => -v r y) s = -deriv (fun r => v r y) s :=
        hreg.1.hasDerivAt.neg.deriv
      rw [ht_neg, hpde, laplacian, laplacian, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hderiv_neg i]
      exact (hreg.2 i).2.hasDerivAt.neg.deriv.symm
  have hlower : -v t x ≤ (Real.arctan K + Real.pi / 2) / 2 := by
    have h1 := heat_barrier_upper hneg_cont hneg_heat hR hAM ht
      (fun s _ y _ => by linarith [Real.neg_pi_div_two_lt_arctan (u s y)])
      (fun y hy => by
        have hle : -K ≤ u 0 y := neg_le_of_abs_le (hinit y hy)
        have := Real.arctan_mono hle
        rw [Real.arctan_neg] at this
        linarith)
      x hx_cb
    have hMA : 0 ≤ Real.pi / 2 - Real.arctan K := sub_nonneg.mpr hAM
    have h2 : (Real.pi / 2 - Real.arctan K) * ((‖x - x₀‖ ^ 2 + 2 * (n : ℝ) * t) / R ^ 2) ≤
        (Real.pi / 2 - Real.arctan K) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hfrac hMA
    linarith
  have habs_v : |v t x| ≤ (Real.arctan K + Real.pi / 2) / 2 := abs_le.mpr ⟨by linarith, hupper⟩
  have hbound_lt : (Real.arctan K + Real.pi / 2) / 2 < Real.pi / 2 := by
    linarith [Real.arctan_lt_pi_div_two K]
  have hbound_nonneg : 0 ≤ (Real.arctan K + Real.pi / 2) / 2 := by
    have : 0 ≤ Real.arctan K := by
      rw [← Real.arctan_zero]
      exact Real.arctan_mono hK
    linarith [Real.pi_pos]
  have hu_eq : |u t x| = Real.tan |v t x| := by
    have htan : Real.tan (v t x) = u t x := Real.tan_arctan (u t x)
    rw [← htan]
    rcases le_total 0 (v t x) with hv0 | hv0
    · rw [abs_of_nonneg hv0, abs_of_nonneg]
      rcases eq_or_lt_of_le hv0 with h0 | hpos
      · simp [← h0]
      · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hpos (Real.arctan_lt_pi_div_two _)).le
    · rw [abs_of_nonpos hv0, Real.tan_neg, abs_of_nonpos]
      rcases eq_or_lt_of_le hv0 with h0 | hneg
      · simp [h0]
      · have hpos : 0 < -v t x := neg_pos.mpr hneg
        have hlt : -v t x < Real.pi / 2 := by linarith [Real.neg_pi_div_two_lt_arctan (u t x)]
        have := Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt
        rw [Real.tan_neg] at this
        linarith
  rw [hu_eq]
  have hv_mem : |v t x| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg (v t x), Real.pi_pos], lt_of_le_of_lt habs_v hbound_lt⟩
  have hb_mem : (Real.arctan K + Real.pi / 2) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hbound_lt⟩
  exact Real.strictMonoOn_tan.monotoneOn hv_mem hb_mem habs_v

/-! ### Part 2: Explicit 1D heat solution and tan transformation -/

def erfHalf (w : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * ∫ s in (0 : ℝ)..w, Real.exp (-(s ^ 2))

lemma hasDerivAt_erfHalf (w : ℝ) :
    HasDerivAt erfHalf ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(w ^ 2))) w := by
  have hcont : Continuous (fun s : ℝ => Real.exp (-(s ^ 2))) := by fun_prop
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 w)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt
  exact hint.const_mul (Real.sqrt Real.pi)⁻¹

lemma erfHalf_neg (w : ℝ) : erfHalf (-w) = -erfHalf w := by
  unfold erfHalf
  have h := intervalIntegral.integral_comp_neg (f := fun s : ℝ => Real.exp (-(s ^ 2))) (a := 0) (b := w)
  simp only [neg_zero, neg_sq] at h
  rw [intervalIntegral.integral_symm (-w) 0, ← h]
  ring

lemma integrableOn_Ioi_exp_neg_sq (w : ℝ) :
    MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2))) (Ioi w) := by
  have h := integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have heq : (fun s : ℝ => Real.exp (-(s ^ 2))) = fun s : ℝ => Real.exp (-1 * s ^ 2) := by
    funext s; ring_nf
  rw [heq]
  exact h.integrableOn

lemma integral_Ioi_zero_exp_neg_sq :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi 1
  simp only [div_one, neg_mul, one_mul] at h
  exact h

lemma half_sub_erfHalf_eq {w : ℝ} (hw : 0 ≤ w) :
    1 / 2 - erfHalf w = (Real.sqrt Real.pi)⁻¹ * ∫ s in Ioi w, Real.exp (-(s ^ 2)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 w ∪ Ioi w := (Ioc_union_Ioi_eq_Ioi hw).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) w) (Ioi w) := Ioc_disjoint_Ioi_same
  have hint1 : MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2))) (Ioc 0 w) :=
    (integrableOn_Ioi_exp_neg_sq 0).mono_set Ioc_subset_Ioi_self
  have hint2 : MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2))) (Ioi w) :=
    integrableOn_Ioi_exp_neg_sq w
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2
  rw [← hsplit, integral_Ioi_zero_exp_neg_sq,
    ← intervalIntegral.integral_of_le hw] at hadd
  unfold erfHalf
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have : ∫ s in Ioi w, Real.exp (-(s ^ 2)) =
      Real.sqrt Real.pi / 2 - ∫ s in (0 : ℝ)..w, Real.exp (-(s ^ 2)) := by linarith
  rw [this]
  field_simp [hsqrt]

lemma integral_Ioi_exp_neg_sq_pos (w : ℝ) :
    0 < ∫ s in Ioi w, Real.exp (-(s ^ 2)) := by
  have hsub : Ioc w (w + 1) ⊆ Ioi w := Ioc_subset_Ioi_self
  have hint : MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2))) (Ioi w) :=
    integrableOn_Ioi_exp_neg_sq w
  have hle : ∫ s in Ioc w (w + 1), Real.exp (-(s ^ 2)) ≤ ∫ s in Ioi w, Real.exp (-(s ^ 2)) := by
    apply MeasureTheory.setIntegral_mono_set hint
    · exact Filter.Eventually.of_forall fun s => (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall hsub
  have hpos : 0 < ∫ s in Ioc w (w + 1), Real.exp (-(s ^ 2)) := by
    rw [← intervalIntegral.integral_of_le (by linarith : w ≤ w + 1)]
    exact intervalIntegral.integral_pos (by linarith)
      (by fun_prop : Continuous (fun s : ℝ => Real.exp (-(s ^ 2)))).continuousOn
      (fun s _ => (Real.exp_pos _).le)
      ⟨w, left_mem_Icc.mpr (by linarith), Real.exp_pos _⟩
  exact lt_of_lt_of_le hpos hle

lemma erfHalf_lt_half (w : ℝ) : erfHalf w < 1 / 2 := by
  rcases le_total 0 w with hw | hw
  · have h := half_sub_erfHalf_eq hw
    have hpos : 0 < (Real.sqrt Real.pi)⁻¹ * ∫ s in Ioi w, Real.exp (-(s ^ 2)) :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (integral_Ioi_exp_neg_sq_pos w)
    linarith
  · have hneg : erfHalf w ≤ 0 := by
      unfold erfHalf
      rw [intervalIntegral.integral_symm w 0]
      have hnn : 0 ≤ ∫ s in w..(0 : ℝ), Real.exp (-(s ^ 2)) :=
        intervalIntegral.integral_nonneg hw fun s _ => (Real.exp_pos _).le
      have : 0 ≤ (Real.sqrt Real.pi)⁻¹ := (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).le
      nlinarith
    linarith

lemma neg_half_lt_erfHalf (w : ℝ) : -(1 / 2) < erfHalf w := by
  have := erfHalf_lt_half (-w)
  rw [erfHalf_neg] at this
  linarith

def psi (t z : ℝ) : ℝ :=
  z * (1 / 2 + erfHalf (z / (2 * Real.sqrt t))) +
    Real.sqrt (t / Real.pi) * Real.exp (-(z ^ 2 / (4 * t)))

lemma psi_neg (t z : ℝ) : psi t (-z) = psi t z - z := by
  unfold psi
  rw [neg_div, erfHalf_neg, neg_sq]
  ring

lemma hasDerivAt_psi_z {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (psi t) (1 / 2 + erfHalf (z / (2 * Real.sqrt t))) z := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : HasDerivAt (fun y => erfHalf (y / (2 * Real.sqrt t)))
      (((Real.sqrt Real.pi)⁻¹ * Real.exp (-((z / (2 * Real.sqrt t)) ^ 2))) *
        (2 * Real.sqrt t)⁻¹) z := by
    have hlin : HasDerivAt (fun y => y / (2 * Real.sqrt t)) (2 * Real.sqrt t)⁻¹ z := by
      simpa using (hasDerivAt_id z).div_const (2 * Real.sqrt t)
    exact (hasDerivAt_erfHalf (z / (2 * Real.sqrt t))).comp
      (h := fun y => y / (2 * Real.sqrt t)) z hlin
  have hterm1 : HasDerivAt (fun y => y * (1 / 2 + erfHalf (y / (2 * Real.sqrt t))))
      (1 * (1 / 2 + erfHalf (z / (2 * Real.sqrt t))) +
        z * (((Real.sqrt Real.pi)⁻¹ * Real.exp (-((z / (2 * Real.sqrt t)) ^ 2))) *
          (2 * Real.sqrt t)⁻¹)) z :=
    (hasDerivAt_id z).mul (h1.const_add (1 / 2 : ℝ))
  have hexp_arg : HasDerivAt (fun y => -(y ^ 2 / (4 * t))) (-(2 * z / (4 * t))) z := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
    exact ((hsq.div_const (4 * t)).neg).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun y => Real.sqrt (t / Real.pi) * Real.exp (-(y ^ 2 / (4 * t))))
      (Real.sqrt (t / Real.pi) * (Real.exp (-(z ^ 2 / (4 * t))) * (-(2 * z / (4 * t))))) z :=
    (hexp_arg.exp).const_mul (Real.sqrt (t / Real.pi))
  refine (hterm1.add hterm2).congr_deriv ?_
  have harg : (z / (2 * Real.sqrt t)) ^ 2 = z ^ 2 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    ring
  rw [harg, Real.sqrt_div ht.le]
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp [ht.ne', hst.ne', hsp.ne']
  rw [hst2]
  ring

lemma deriv_psi_z {t : ℝ} (ht : 0 < t) :
    deriv (psi t) = fun z => 1 / 2 + erfHalf (z / (2 * Real.sqrt t)) :=
  funext fun z => (hasDerivAt_psi_z ht z).deriv

lemma hasDerivAt_psi_zz {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (deriv (psi t))
      (Real.exp (-(z ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t))) z := by
  rw [deriv_psi_z ht]
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlin : HasDerivAt (fun y => y / (2 * Real.sqrt t)) (2 * Real.sqrt t)⁻¹ z := by
    simpa using (hasDerivAt_id z).div_const (2 * Real.sqrt t)
  have h1 := ((hasDerivAt_erfHalf (z / (2 * Real.sqrt t))).comp z hlin).const_add (1 / 2 : ℝ)
  refine h1.congr_deriv ?_
  have harg : (z / (2 * Real.sqrt t)) ^ 2 = z ^ 2 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    ring
  rw [harg, Real.sqrt_mul Real.pi_pos.le]
  field_simp [hst.ne', hsp.ne']

lemma hasDerivAt_psi_t {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => psi s z)
      (Real.exp (-(z ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t))) t := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_t : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have harg_t : HasDerivAt (fun s => z / (2 * Real.sqrt s))
      (-(z / (4 * t * Real.sqrt t))) t := by
    have hden : HasDerivAt (fun s => 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
      hsqrt_t.const_mul 2
    have hq := (hasDerivAt_const t z).div hden (by positivity)
    refine hq.congr_deriv ?_
    have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [ht.ne', hst.ne']
    rw [hst2]
    ring
  have hterm1 : HasDerivAt (fun s => z * (1 / 2 + erfHalf (z / (2 * Real.sqrt s))))
      (z * (((Real.sqrt Real.pi)⁻¹ * Real.exp (-((z / (2 * Real.sqrt t)) ^ 2))) *
        (-(z / (4 * t * Real.sqrt t))))) t := by
    have hcomp := (hasDerivAt_erfHalf (z / (2 * Real.sqrt t))).comp t harg_t
    exact ((hcomp.const_add (1 / 2 : ℝ)).const_mul z)
  have hsqrt_div : HasDerivAt (fun s => Real.sqrt (s / Real.pi))
      (1 / (2 * Real.sqrt (Real.pi * t))) t := by
    have hlin : HasDerivAt (fun s => s / Real.pi) (1 / Real.pi) t := by
      simpa using (hasDerivAt_id t).div_const Real.pi
    have hcomp := (Real.hasDerivAt_sqrt (div_pos ht Real.pi_pos).ne').comp t hlin
    refine hcomp.congr_deriv ?_
    rw [Real.sqrt_div ht.le, Real.sqrt_mul Real.pi_pos.le]
    have hsp2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [ht.ne', hst.ne', hsp.ne', Real.pi_pos.ne']
    nlinarith [hsp2]
  have hexp_t : HasDerivAt (fun s => Real.exp (-(z ^ 2 / (4 * s))))
      (Real.exp (-(z ^ 2 / (4 * t))) * (z ^ 2 / (4 * t ^ 2))) t := by
    have hden : HasDerivAt (fun s => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have hq := ((hasDerivAt_const t (z ^ 2)).div hden (by positivity)).neg
    have hq' : HasDerivAt (fun s => -(z ^ 2 / (4 * s))) (z ^ 2 / (4 * t ^ 2)) t := by
      refine hq.congr_deriv ?_
      field_simp [ht.ne']
      ring
    exact hq'.exp
  have hterm2 := hsqrt_div.mul hexp_t
  refine (hterm1.add hterm2).congr_deriv ?_
  have harg : (z / (2 * Real.sqrt t)) ^ 2 = z ^ 2 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    ring
  rw [harg, Real.sqrt_div ht.le, Real.sqrt_mul Real.pi_pos.le]
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp [ht.ne', hst.ne', hsp.ne']
  rw [hst2]
  ring

lemma integral_Ioi_two_mul_exp_neg_sq_nonneg {w : ℝ} (hw : 0 ≤ w) :
    ∫ s in Ioi w, (2 * s * Real.exp (-(s ^ 2))) = Real.exp (-(w ^ 2)) := by
  have hF : ∀ s ∈ Ioi w, HasDerivAt (fun r => -Real.exp (-(r ^ 2)))
      (2 * s * Real.exp (-(s ^ 2))) s := by
    intro s _
    have hsq : HasDerivAt (fun r : ℝ => -(r ^ 2)) (-(2 * s)) s :=
      ((hasDerivAt_pow 2 s).neg).congr_deriv (by ring)
    exact (hsq.exp.neg).congr_deriv (by ring)
  have htend : Tendsto (fun r => -Real.exp (-(r ^ 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hneg : Tendsto (fun r : ℝ => -(r ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsq
    have hexp : Tendsto (fun r : ℝ => Real.exp (-(r ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.neg
  have hcont : ContinuousWithinAt (fun r => -Real.exp (-(r ^ 2))) (Ici w) w :=
    (by fun_prop : Continuous (fun r => -Real.exp (-(r ^ 2)))).continuousWithinAt
  have hnn : ∀ s ∈ Ioi w, 0 ≤ 2 * s * Real.exp (-(s ^ 2)) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans hw (le_of_lt hs)
    positivity
  have hint : MeasureTheory.IntegrableOn (fun s : ℝ => 2 * s * Real.exp (-(s ^ 2))) (Ioi w) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hF hnn htend
  have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hF hint htend
  simpa using heval

lemma psi_sub_max_bounds {t : ℝ} (ht : 0 < t) (z : ℝ) :
    0 ≤ psi t z - max z 0 ∧ psi t z - max z 0 ≤ Real.sqrt (t / Real.pi) := by
  have hnonneg_case : ∀ y : ℝ, 0 ≤ y →
      0 ≤ psi t y - y ∧ psi t y - y ≤ Real.sqrt (t / Real.pi) := by
    intro y hy
    constructor
    · let w : ℝ := y / (2 * Real.sqrt t)
      have hw : 0 ≤ w := div_nonneg hy (by positivity)
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have harg : w ^ 2 = y ^ 2 / (4 * t) := by
        dsimp [w]
        rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
        ring
      have htail : 2 * w * ∫ s in Ioi w, Real.exp (-(s ^ 2)) ≤ Real.exp (-(w ^ 2)) := by
        rw [← integral_Ioi_two_mul_exp_neg_sq_nonneg hw, ← MeasureTheory.integral_const_mul]
        apply MeasureTheory.setIntegral_mono_on
        · exact (integrableOn_Ioi_exp_neg_sq w).const_mul (2 * w)
        · have hF : ∀ s ∈ Ioi w, HasDerivAt (fun r => -Real.exp (-(r ^ 2)))
              (2 * s * Real.exp (-(s ^ 2))) s := by
            intro s _
            have hsq : HasDerivAt (fun r : ℝ => -(r ^ 2)) (-(2 * s)) s :=
              ((hasDerivAt_pow 2 s).neg).congr_deriv (by ring)
            exact (hsq.exp.neg).congr_deriv (by ring)
          have htend : Tendsto (fun r => -Real.exp (-(r ^ 2))) atTop (𝓝 0) := by
            have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
              tendsto_pow_atTop (by norm_num : 2 ≠ 0)
            have hexp : Tendsto (fun r : ℝ => Real.exp (-(r ^ 2))) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
            simpa using hexp.neg
          exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
            (by fun_prop : Continuous (fun r => -Real.exp (-(r ^ 2)))).continuousWithinAt hF
            (fun s hs => by have : 0 ≤ s := le_trans hw (le_of_lt hs); positivity) htend
        · exact measurableSet_Ioi
        · intro s hs
          have hle : w ≤ s := le_of_lt hs
          have hexp : 0 ≤ Real.exp (-(s ^ 2)) := (Real.exp_pos _).le
          nlinarith
      have hrew : psi t y - y =
          Real.sqrt (t / Real.pi) *
            (Real.exp (-(w ^ 2)) - 2 * w * ∫ s in Ioi w, Real.exp (-(s ^ 2))) := by
        unfold psi
        have hhalf := half_sub_erfHalf_eq hw
        have hy_eq : y = 2 * Real.sqrt t * w := by
          dsimp [w]
          field_simp [hst.ne']
        rw [← harg, Real.sqrt_div ht.le]
        have heq : y * (1 / 2 + erfHalf (y / (2 * Real.sqrt t))) +
            Real.sqrt t / Real.sqrt Real.pi * Real.exp (-(w ^ 2)) - y =
            Real.sqrt t / Real.sqrt Real.pi * Real.exp (-(w ^ 2)) - y * (1 / 2 - erfHalf w) := by
          dsimp [w]; ring
        rw [heq, hhalf, hy_eq]
        field_simp [hsp.ne']
      rw [hrew]
      exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr htail)
    · have hanti : Antitone (fun r => psi t r - r) := by
        apply antitone_of_deriv_nonpos
        · exact fun r => (hasDerivAt_psi_z ht r).differentiableAt.sub differentiableAt_id
        · intro r
          have hd : HasDerivAt (fun r => psi t r - r)
              (1 / 2 + erfHalf (r / (2 * Real.sqrt t)) - 1) r :=
            (hasDerivAt_psi_z ht r).sub (hasDerivAt_id r)
          rw [hd.deriv]
          linarith [erfHalf_lt_half (r / (2 * Real.sqrt t))]
      have hle := hanti hy
      have h0 : psi t 0 - 0 = Real.sqrt (t / Real.pi) := by
        simp [psi]
      linarith
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz]
    exact hnonneg_case z hz
  · rw [max_eq_right hz, sub_zero]
    have hneg : 0 ≤ -z := neg_nonneg.mpr hz
    have h := hnonneg_case (-z) hneg
    have hsym : psi t (-z) - (-z) = psi t z := by
      rw [psi_neg]
      ring
    rwa [hsym] at h

def heat1D (t r : ℝ) : ℝ :=
  if 0 < t then psi t (r - 1) - psi t (r - 2) else max (r - 1) 0 - max (r - 2) 0

lemma heat1D_mem_Ioo {t : ℝ} (ht : 0 < t) (r : ℝ) :
    heat1D t r ∈ Ioo (0 : ℝ) 1 := by
  simp only [heat1D, ht, ↓reduceIte]
  have hlt : r - 2 < r - 1 := by linarith
  obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope (psi t) hlt
    (fun z _ => (hasDerivAt_psi_z ht z).continuousAt.continuousWithinAt)
    (fun z _ => (hasDerivAt_psi_z ht z).differentiableAt.differentiableWithinAt)
  have hsub : (r - 1) - (r - 2) = 1 := by ring
  rw [hsub, div_one, deriv_psi_z ht] at hslope
  have h1 := neg_half_lt_erfHalf (ξ / (2 * Real.sqrt t))
  have h2 := erfHalf_lt_half (ξ / (2 * Real.sqrt t))
  exact ⟨by linarith, by linarith⟩

lemma heat1D_zero_mem_Icc (r : ℝ) : heat1D 0 r ∈ Icc (0 : ℝ) 1 := by
  simp only [heat1D, lt_irrefl, ↓reduceIte]
  constructor
  · have : max (r - 2) 0 ≤ max (r - 1) 0 := max_le_max (by linarith) le_rfl
    linarith
  · rcases le_total (r - 1) 0 with h1 | h1
    · have h2 : r - 2 ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2]; norm_num
    · rw [max_eq_left h1]
      rcases le_total (r - 2) 0 with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith

lemma heat1D_mem_Ioo_pi_div_two {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    heat1D t r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · obtain ⟨h0, h1⟩ := heat1D_zero_mem_Icc r
    exact ⟨by linarith, lt_of_le_of_lt h1 hpi⟩
  · obtain ⟨h0, h1⟩ := heat1D_mem_Ioo hpos r
    exact ⟨by linarith, lt_trans h1 hpi⟩

lemma continuousOn_heat1D :
    ContinuousOn (Function.uncurry heat1D) (Ici (0 : ℝ) ×ˢ univ) := by
  intro ⟨t₀, r₀⟩ ⟨ht₀, _⟩
  have ht₀' : 0 ≤ t₀ := ht₀
  rcases eq_or_lt_of_le ht₀' with rfl | ht₀_pos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hpi : 0 < Real.pi := Real.pi_pos
    let δ : ℝ := min (ε / 4) (Real.pi * (ε / 4) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ_pos, ?_⟩
    rintro ⟨t, r⟩ ⟨ht, _⟩ hdist
    have hdt : |t| < δ := by
      have := lt_of_le_of_lt (le_max_left (dist t 0) (dist r r₀)) hdist
      simpa [Real.dist_eq] using this
    have hdr : |r - r₀| < δ := by
      have := lt_of_le_of_lt (le_max_right (dist t 0) (dist r r₀)) hdist
      simpa [Real.dist_eq] using this
    have ht_nonneg : 0 ≤ t := ht
    have hdiff1 : |heat1D t r - heat1D 0 r| ≤ 2 * Real.sqrt (t / Real.pi) := by
      rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
      · simp
      · simp only [heat1D, ht_pos, ↓reduceIte, lt_irrefl]
        have hb1 := psi_sub_max_bounds ht_pos (r - 1)
        have hb2 := psi_sub_max_bounds ht_pos (r - 2)
        have hrew : (psi t (r - 1) - psi t (r - 2)) - (max (r - 1) 0 - max (r - 2) 0) =
            (psi t (r - 1) - max (r - 1) 0) - (psi t (r - 2) - max (r - 2) 0) := by ring
        rw [hrew]
        rw [abs_le]
        constructor <;> linarith
    have hdiff2 : |heat1D 0 r - heat1D 0 r₀| ≤ 2 * |r - r₀| := by
      simp only [heat1D, lt_irrefl, ↓reduceIte]
      have hlip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := by
        intro a b
        simpa [Real.dist_eq] using
          (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).dist_le_mul a b
      calc |(max (r - 1) 0 - max (r - 2) 0) - (max (r₀ - 1) 0 - max (r₀ - 2) 0)|
          = |(max (r - 1) 0 - max (r₀ - 1) 0) - (max (r - 2) 0 - max (r₀ - 2) 0)| := by ring_nf
        _ ≤ |max (r - 1) 0 - max (r₀ - 1) 0| + |max (r - 2) 0 - max (r₀ - 2) 0| :=
            abs_sub _ _
        _ ≤ |(r - 1) - (r₀ - 1)| + |(r - 2) - (r₀ - 2)| := add_le_add (hlip _ _) (hlip _ _)
        _ = 2 * |r - r₀| := by ring_nf
    have hsqrt_lt : Real.sqrt (t / Real.pi) < ε / 4 := by
      have ht_lt : t < Real.pi * (ε / 4) ^ 2 :=
        lt_of_le_of_lt (le_abs_self t) (lt_of_lt_of_le hdt (min_le_right _ _))
      have hdiv : t / Real.pi < (ε / 4) ^ 2 := (div_lt_iff₀ hpi).mpr (by linarith)
      calc Real.sqrt (t / Real.pi)
          < Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_lt_sqrt (div_nonneg ht_nonneg hpi.le) hdiv
        _ = ε / 4 := Real.sqrt_sq (by positivity)
    have hdr_lt : |r - r₀| < ε / 4 := lt_of_lt_of_le hdr (min_le_left _ _)
    rw [Real.dist_eq]
    calc |Function.uncurry heat1D (t, r) - Function.uncurry heat1D (0, r₀)|
        = |heat1D t r - heat1D 0 r₀| := rfl
      _ ≤ |heat1D t r - heat1D 0 r| + |heat1D 0 r - heat1D 0 r₀| := abs_sub_le _ _ _
      _ ≤ 2 * Real.sqrt (t / Real.pi) + 2 * |r - r₀| := add_le_add hdiff1 hdiff2
      _ < ε := by linarith
  · have herf_cont : Continuous erfHalf :=
      Differentiable.continuous fun w => (hasDerivAt_erfHalf w).differentiableAt
    have hpsi_cont : ContinuousOn (fun p : ℝ × ℝ => psi p.1 p.2) (Ioi 0 ×ˢ univ) := by
      intro ⟨t, z⟩ ⟨ht, _⟩
      have ht' : 0 < t := ht
      unfold psi
      have hst_ne : 2 * Real.sqrt t ≠ 0 := by positivity
      have h4t_ne : 4 * t ≠ 0 := by positivity
      have hc1 : ContinuousAt (fun p : ℝ × ℝ => p.2 * (1 / 2 + erfHalf (p.2 / (2 * Real.sqrt p.1)))) (t, z) := by
        apply ContinuousAt.mul continuousAt_snd
        apply ContinuousAt.add continuousAt_const
        apply herf_cont.continuousAt.comp
        exact continuousAt_snd.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp continuousAt_fst)) hst_ne
      have hc2 : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (p.1 / Real.pi) * Real.exp (-(p.2 ^ 2 / (4 * p.1)))) (t, z) := by
        apply ContinuousAt.mul
        · exact Real.continuous_sqrt.continuousAt.comp (continuousAt_fst.div_const Real.pi)
        · apply Real.continuous_exp.continuousAt.comp
          exact ((continuousAt_snd.pow 2).div (continuousAt_const.mul continuousAt_fst) h4t_ne).neg
      exact (hc1.add hc2).continuousWithinAt
    have hdiff_cont : ContinuousAt (fun p : ℝ × ℝ => psi p.1 (p.2 - 1) - psi p.1 (p.2 - 2)) (t₀, r₀) := by
      have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
      have h1 : ContinuousAt (fun p : ℝ × ℝ => psi p.1 (p.2 - 1)) (t₀, r₀) := by
        have hmap : ContinuousAt (fun p : ℝ × ℝ => (p.1, p.2 - 1)) (t₀, r₀) :=
          continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)
        have hmem : (t₀, r₀ - 1) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨ht₀_pos, trivial⟩
        exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - 1))
          (g := fun p : ℝ × ℝ => psi p.1 p.2)
          (hpsi_cont.continuousAt (hopen.mem_nhds hmem)) hmap
      have h2 : ContinuousAt (fun p : ℝ × ℝ => psi p.1 (p.2 - 2)) (t₀, r₀) := by
        have hmap : ContinuousAt (fun p : ℝ × ℝ => (p.1, p.2 - 2)) (t₀, r₀) :=
          continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)
        have hmem : (t₀, r₀ - 2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨ht₀_pos, trivial⟩
        exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - 2))
          (g := fun p : ℝ × ℝ => psi p.1 p.2)
          (hpsi_cont.continuousAt (hopen.mem_nhds hmem)) hmap
      exact h1.sub h2
    have heq : Function.uncurry heat1D =ᶠ[𝓝 (t₀, r₀)]
        fun p : ℝ × ℝ => psi p.1 (p.2 - 1) - psi p.1 (p.2 - 2) := by
      have hnhds : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t₀, r₀) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀_pos, trivial⟩
      filter_upwards [hnhds] with ⟨t, r⟩ ⟨ht, _⟩
      have ht' : 0 < t := ht
      simp [Function.uncurry, heat1D, ht']
    exact (hdiff_cont.congr heq.symm).continuousWithinAt

lemma hasDerivAt_heat1D_t {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun s => heat1D s r)
      (Real.exp (-((r - 1) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t)) -
        Real.exp (-((r - 2) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t))) t := by
  have heq : (fun s => heat1D s r) =ᶠ[𝓝 t] fun s => psi s (r - 1) - psi s (r - 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    simp [heat1D, hs']
  exact ((hasDerivAt_psi_t ht (r - 1)).sub (hasDerivAt_psi_t ht (r - 2))).congr_of_eventuallyEq heq

lemma hasDerivAt_heat1D_r {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (heat1D t)
      (1 / 2 + erfHalf ((r - 1) / (2 * Real.sqrt t)) -
        (1 / 2 + erfHalf ((r - 2) / (2 * Real.sqrt t)))) r := by
  have heq : heat1D t = fun y => psi t (y - 1) - psi t (y - 2) := by
    funext y; simp [heat1D, ht]
  rw [heq]
  have h1 := (hasDerivAt_psi_z ht (r - 1)).comp r ((hasDerivAt_id r).sub_const 1)
  have h2 := (hasDerivAt_psi_z ht (r - 2)).comp r ((hasDerivAt_id r).sub_const 2)
  exact (h1.sub h2).congr_deriv (by ring)

lemma hasDerivAt_heat1D_rr {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (deriv (heat1D t))
      (Real.exp (-((r - 1) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t)) -
        Real.exp (-((r - 2) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t))) r := by
  have heq : deriv (heat1D t) = fun y => deriv (psi t) (y - 1) - deriv (psi t) (y - 2) := by
    funext y
    rw [(hasDerivAt_heat1D_r ht y).deriv, deriv_psi_z ht]
  rw [heq]
  have h1 := (hasDerivAt_psi_zz ht (r - 1)).comp r ((hasDerivAt_id r).sub_const 1)
  have h2 := (hasDerivAt_psi_zz ht (r - 2)).comp r ((hasDerivAt_id r).sub_const 2)
  exact (h1.sub h2).congr_deriv (by ring)

lemma hasDerivAt_tan_sq {θ : ℝ} (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt Real.tan (1 + Real.tan θ ^ 2) θ := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  convert Real.hasDerivAt_tan hcos using 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  linarith [Real.sin_sq_add_cos_sq θ]

lemma tan_solves_of_heat {n : ℕ} {v : ℝ → Point n → ℝ} {T : ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ univ))
    (hrange : ∀ t ∈ Ico 0 T, ∀ x : Point n, v t x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x : Point n,
      RegularAt v t x ∧ deriv (fun s => v s x) t = laplacian v t x) :
    Solves (fun t x => Real.tan (v t x)) T := by
  let u : ℝ → Point n → ℝ := fun t x => Real.tan (v t x)
  refine ⟨?_, fun t ht x => ?_⟩
  · intro ⟨t, x⟩ ⟨ht, _⟩
    have htan_cont : ContinuousAt Real.tan (Function.uncurry v (t, x)) :=
      (hasDerivAt_tan_sq (hrange t ht x)).continuousAt
    exact ContinuousAt.comp_continuousWithinAt htan_cont (hcont (t, x) ⟨ht, trivial⟩)
  · obtain ⟨hreg, hpde⟩ := hheat t ht x
    have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    have htime : HasDerivAt (fun s => u s x)
        ((1 + u t x ^ 2) * deriv (fun s => v s x) t) t := by
      dsimp [u]
      exact (hasDerivAt_tan_sq (hrange t ht_ico x)).comp t hreg.1.hasDerivAt
    have hslice_d1 : ∀ i : Fin n, ∀ s : ℝ,
        HasDerivAt (slice u t x i)
          ((1 + slice u t x i s ^ 2) * deriv (slice v t x i) s) s := by
      intro i s
      exact (hasDerivAt_tan_sq (hrange t ht_ico (coordinateLine x i s))).comp s
        ((hreg.2 i).1 s).hasDerivAt
    have hslice_eq : ∀ i : Fin n, deriv (slice u t x i) =
        fun s => (1 + slice u t x i s ^ 2) * deriv (slice v t x i) s :=
      fun i => funext fun s => (hslice_d1 i s).deriv
    have hslice_d2 : ∀ i : Fin n,
        HasDerivAt (deriv (slice u t x i))
          ((2 * u t x / (1 + u t x ^ 2)) * spatialD u t x i ^ 2 +
            (1 + u t x ^ 2) * deriv (deriv (slice v t x i)) 0) 0 := by
      intro i
      rw [hslice_eq i]
      have hu0 : slice u t x i 0 = u t x := by simp [slice, coordinateLine]
      have hdu0 : spatialD u t x i = (1 + u t x ^ 2) * deriv (slice v t x i) 0 := by
        simpa [spatialD, hu0] using (hslice_d1 i 0).deriv
      have h1u : HasDerivAt (fun s => 1 + slice u t x i s ^ 2)
          (2 * u t x * spatialD u t x i) 0 := by
        have hsq : HasDerivAt (fun s => slice u t x i s ^ 2)
            (2 * slice u t x i 0 ^ (2 - 1) * spatialD u t x i) 0 :=
          ((hslice_d1 i 0).congr_deriv (by rw [← (hslice_d1 i 0).deriv]; rfl)).pow 2
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hsq).congr_deriv (by simp [hu0])
      have hprod := h1u.mul (hreg.2 i).2.hasDerivAt
      refine hprod.congr_deriv ?_
      have hpos : 0 < 1 + u t x ^ 2 := by positivity
      rw [hu0, hdu0]
      field_simp [hpos.ne']
    refine ⟨⟨htime.differentiableAt, fun i =>
      ⟨fun s => (hslice_d1 i s).differentiableAt, (hslice_d2 i).differentiableAt⟩⟩, ?_⟩
    rw [htime.deriv, hpde, laplacian, laplacian]
    have hsum : ∑ i : Fin n, deriv (deriv (slice u t x i)) 0 =
        ∑ i : Fin n, ((2 * u t x / (1 + u t x ^ 2)) * spatialD u t x i ^ 2 +
          (1 + u t x ^ 2) * deriv (deriv (slice v t x i)) 0) :=
      Finset.sum_congr rfl fun i _ => (hslice_d2 i).deriv
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [gradientNormSq]
    ring

lemma part2 :
    ∀ n : ℕ, 0 < n → ∃ u : ℝ → Point n → ℝ,
      (∀ T : ℝ, 0 < T → Solves u T) ∧
      (∀ x ∈ Metric.ball (0 : Point n) 1, u 0 x = 0) ∧
      (∃ y, 0 < u 0 y) ∧
      (∀ t : ℝ, 0 < t → ∀ x, 0 < u t x) := by
  intro n hn
  let i0 : Fin n := ⟨0, hn⟩
  let v : ℝ → Point n → ℝ := fun t x => heat1D t (x i0)
  let u : ℝ → Point n → ℝ := fun t x => Real.tan (v t x)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro T _
    apply tan_solves_of_heat
    · have hmap : Continuous (fun p : ℝ × Point n => (p.1, p.2 i0)) :=
        continuous_fst.prodMk ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i0).comp continuous_snd)
      have hsub : MapsTo (fun p : ℝ × Point n => (p.1, p.2 i0))
          (Ico 0 T ×ˢ univ) (Ici 0 ×ˢ univ) := by
        rintro ⟨t, x⟩ ⟨ht, _⟩
        exact ⟨ht.1, trivial⟩
      exact continuousOn_heat1D.comp hmap.continuousOn hsub
    · intro t ht x
      exact heat1D_mem_Ioo_pi_div_two ht.1 (x i0)
    · intro t ht x
      have htime : HasDerivAt (fun s => v s x)
          (Real.exp (-((x i0 - 1) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t)) -
            Real.exp (-((x i0 - 2) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t))) t :=
        hasDerivAt_heat1D_t ht.1 (x i0)
      have hslice_i0 : slice v t x i0 = fun s => heat1D t (x i0 + s) := by
        funext s
        simp [v, slice, coordinateLine_apply]
      have hslice_ne : ∀ i : Fin n, i ≠ i0 → slice v t x i = fun _ => heat1D t (x i0) := by
        intro i hi
        funext s
        simp [v, slice, coordinateLine_apply, hi.symm]
      have hreg_i0 : Differentiable ℝ (slice v t x i0) ∧
          DifferentiableAt ℝ (deriv (slice v t x i0)) 0 ∧
          deriv (deriv (slice v t x i0)) 0 =
            Real.exp (-((x i0 - 1) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t)) -
              Real.exp (-((x i0 - 2) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t)) := by
        rw [hslice_i0]
        have hd1 : ∀ s : ℝ, HasDerivAt (fun r => heat1D t (x i0 + r))
            (deriv (heat1D t) (x i0 + s)) s := by
          intro s
          have h := (hasDerivAt_heat1D_r ht.1 (x i0 + s)).comp s
            ((hasDerivAt_id s).const_add (x i0))
          refine h.congr_deriv ?_
          rw [(hasDerivAt_heat1D_r ht.1 (x i0 + s)).deriv]
          ring
        have hd1_eq : deriv (fun r => heat1D t (x i0 + r)) = fun s => deriv (heat1D t) (x i0 + s) :=
          funext fun s => (hd1 s).deriv
        have hd2 : HasDerivAt (deriv (fun r => heat1D t (x i0 + r)))
            (Real.exp (-((x i0 - 1) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t)) -
              Real.exp (-((x i0 - 2) ^ 2 / (4 * t))) / (2 * Real.sqrt (Real.pi * t))) 0 := by
          rw [hd1_eq]
          have h := (hasDerivAt_heat1D_rr ht.1 (x i0 + 0)).comp 0
            ((hasDerivAt_id (0 : ℝ)).const_add (x i0))
          exact h.congr_deriv (by simp)
        exact ⟨fun s => (hd1 s).differentiableAt, hd2.differentiableAt, hd2.deriv⟩
      have hreg_ne : ∀ i : Fin n, i ≠ i0 →
          Differentiable ℝ (slice v t x i) ∧
            DifferentiableAt ℝ (deriv (slice v t x i)) 0 ∧
            deriv (deriv (slice v t x i)) 0 = 0 := by
        intro i hi
        rw [hslice_ne i hi]
        have hd1 : deriv (fun _ : ℝ => heat1D t (x i0)) = fun _ => 0 := by
          funext s; exact deriv_const s _
        refine ⟨differentiable_const _, ?_, ?_⟩
        · rw [hd1]; exact differentiableAt_const _
        · rw [hd1]; exact deriv_const 0 _
      refine ⟨⟨htime.differentiableAt, fun i => ?_⟩, ?_⟩
      · by_cases hi : i = i0
        · subst hi; exact ⟨hreg_i0.1, hreg_i0.2.1⟩
        · exact ⟨(hreg_ne i hi).1, (hreg_ne i hi).2.1⟩
      · rw [htime.deriv, laplacian]
        rw [Finset.sum_eq_single i0]
        · exact hreg_i0.2.2.symm
        · intro i _ hi
          exact (hreg_ne i hi).2.2
        · intro h; exact absurd (Finset.mem_univ i0) h
  · intro x hx
    have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    have hcoord : |x i0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i0
    have hle1 : x i0 ≤ 1 := by linarith [(abs_le.mp hcoord).2]
    have hle2 : x i0 - 2 ≤ 0 := by linarith
    have hle1' : x i0 - 1 ≤ 0 := by linarith
    simp [u, v, heat1D, max_eq_right hle1', max_eq_right hle2]
  · refine ⟨(2 : ℝ) • EuclideanSpace.single i0 (1 : ℝ), ?_⟩
    have hcoord : ((2 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) i0 = 2 := by
      simp [EuclideanSpace.single_apply]
    have hv : v 0 ((2 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) = 1 := by
      simp [v, hcoord, heat1D]
      norm_num
    dsimp [u]
    rw [hv]
    exact Real.tan_pos_of_pos_of_lt_pi_div_two zero_lt_one (by linarith [Real.pi_gt_three])
  · intro t ht x
    obtain ⟨h0, h1⟩ := heat1D_mem_Ioo ht (x i0)
    exact Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith [Real.pi_gt_three])

end

end OMA.P_mo_263938

theorem OMA.solution : type_of% @OMA.S_mo_263938.main :=
  ⟨OMA.P_mo_263938.part1, OMA.P_mo_263938.part2⟩
