import OMAStatements.S_mo_382305

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_382305.main := by
  classical
  intro h hh
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (hh.eventually_analyticAt.mono fun _ hz => hz.continuousAt)
  have hc0 : ContinuousOn h (Icc (-(ρ / 2)) (ρ / 2)) := fun z hz =>
    (hball (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hz.1, hz.2])).continuousWithinAt
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0
  set M : ℝ := |M0| + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg M0]
  set δ : ℝ := min (ρ / 2) (1 / (4 * M))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ ρ / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / (4 * M) := min_le_right _ _
  have hδM : δ * M ≤ 1 / 4 := by
    calc δ * M ≤ (1 / (4 * M)) * M := mul_le_mul_of_nonneg_right hδ2 (by linarith)
      _ = 1 / 4 := by field_simp
  have hδ4 : δ ≤ 1 / 4 := by nlinarith
  have hc : ContinuousOn h (Icc (-δ) δ) := hc0.mono (Icc_subset_Icc (by linarith) hδ1)
  have hb : ∀ x ∈ Icc (-δ) δ, |h x| ≤ M := fun x hx => by
    have := hM0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.norm_eq_abs] at this; linarith [le_abs_self M0]
  refine ⟨δ, hδ, fun α hα hαδ => ?_⟩
  intro sol
  let cl (s : ℝ) : ℝ := max (-δ) (min δ s)
  have cc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have clm (s : ℝ) : cl s ∈ Icc (-δ) δ :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have cle {s : ℝ} (hs : s ∈ Icc (-δ) δ) : cl s = s := by
    simp [cl, min_eq_right hs.2, max_eq_right hs.1]
  let kk (s : ℝ) : ℝ := h (cl s)
  have kc : Continuous kk := hc.comp_continuous cc clm
  have kb (s : ℝ) : |kk s| ≤ M := hb _ (clm s)
  let DD (s : ℝ) : ℝ := 1 - cl s - (cl s) ^ 2 * kk s
  have Dpos (s : ℝ) : 1 / 2 ≤ DD s := by
    have h1 := clm s; have h2 := abs_le.1 (kb s)
    have h3 : (cl s) ^ 2 ≤ δ ^ 2 := by nlinarith [h1.1, h1.2]
    have h4 : (cl s) ^ 2 * kk s ≤ δ ^ 2 * M :=
      (mul_le_mul_of_nonneg_left h2.2 (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
    dsimp [DD]; nlinarith [h1.2]
  let rr (s : ℝ) : ℝ := (1 + kk s + cl s * kk s) / DD s
  have rc : Continuous rr := ((continuous_const.add kc).add (cc.mul kc)).div
    ((continuous_const.sub cc).sub ((cc.pow 2).mul kc)) (fun s => by linarith [Dpos s])
  set K : ℝ := 2 * (1 + 2 * M)
  have hK0 : 0 ≤ K := by dsimp [K]; linarith
  have rb (s : ℝ) : |rr s| ≤ K := by
    have h1 := clm s; have h2 := abs_le.1 (kb s)
    have hck : |cl s * kk s| ≤ M := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (kb s)
        (abs_nonneg _) (by norm_num)).trans_eq (one_mul M)
    have a1 := abs_le.1 hck
    have hnum : |1 + kk s + cl s * kk s| ≤ 1 + 2 * M :=
      abs_le.2 ⟨by linarith, by linarith⟩
    dsimp [rr]
    have hDp : 0 < DD s := by linarith [Dpos s]
    rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
    nlinarith [Dpos s, hnum]
  have Ib : ∀ x ∈ Ioo 0 δ, |∫ s in x..α, rr s| ≤ K := fun x hx => by
    have h1 : ‖∫ s in x..α, rr s‖ ≤ K * |α - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => rb s
    rw [Real.norm_eq_abs] at h1
    have h2 : |α - x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    nlinarith
  let GG (x : ℝ) : ℝ := 1 / x - 1 / α + Real.log α - Real.log x + ∫ s in x..α, rr s
  let GP (x : ℝ) : ℝ := -(1 / x ^ 2) - 1 / x - rr x
  have Gderiv : ∀ x ∈ Ioo 0 δ, HasDerivAt GG (GP x) x := fun x hx => by
    have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
      simpa [one_div] using hasDerivAt_inv hx.1.ne'
    have h3 : HasDerivAt (fun u => ∫ s in u..α, rr s) (-rr x) x :=
      intervalIntegral.integral_hasDerivAt_left (rc.intervalIntegrable _ _)
        (rc.stronglyMeasurableAtFilter _ _) rc.continuousAt
    refine ((((h1.sub_const (1 / α)).add_const (Real.log α)).sub
      (by simpa using Real.hasDerivAt_log hx.1.ne')).add h3).congr_deriv ?_
    dsimp [GP]; ring
  have Dx : ∀ x ∈ Ioo 0 δ, DD x = 1 - x - x ^ 2 * h x := fun x hx => by
    dsimp [DD, kk]; rw [cle ⟨by linarith [hx.1], hx.2.le⟩]
  have Gf : ∀ x ∈ Ioo 0 δ, GP x * (-(x ^ 2) + x ^ 3 + x ^ 4 * h x) = 1 := fun x hx => by
    have hcl : cl x = x := cle ⟨by linarith [hx.1], hx.2.le⟩
    have hd2 : 1 - x - x ^ 2 * h x ≠ 0 := by linarith [Dpos x, Dx x hx]
    have hx0 : x ≠ 0 := hx.1.ne'
    dsimp [GP, rr]; rw [Dx x hx]; dsimp [kk]; rw [hcl]; field_simp; ring
  have GPneg : ∀ x ∈ Ioo 0 δ, GP x < 0 := fun x hx => by
    have hf : -(x ^ 2) + x ^ 3 + x ^ 4 * h x < 0 := by
      have : 0 < x ^ 2 * (1 - x - x ^ 2 * h x) := mul_pos (pow_pos hx.1 2) (by linarith [Dpos x, Dx x hx])
      linarith
    nlinarith [Gf x hx]
  have Ganti : StrictAntiOn GG (Ioo 0 δ) := strictAntiOn_of_deriv_neg (convex_Ioo 0 δ)
    (fun x hx => (Gderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => by rw [interior_Ioo] at hx; rw [(Gderiv x hx).deriv]; exact GPneg x hx)
  have Gα : GG α = 0 := by simp [GG]
  have hex : ∀ t, 0 ≤ t → ∃ x ∈ Ioc 0 α, GG x = t := fun t ht => by
    set P : ℝ := t + 1 / α + K + 1
    have hPpos : 0 < P := by dsimp [P]; positivity
    have hx0 : 0 < 1 / P := by positivity
    have hx0α : 1 / P ≤ α := by
      simpa using one_div_le_one_div_of_le (by positivity : 0 < 1 / α) (by dsimp [P]; linarith)
    have hG : t ≤ GG (1 / P) := by
      have h1 := abs_le.1 (Ib (1 / P) ⟨hx0, by linarith⟩)
      have h2 := Real.log_le_log hx0 hx0α
      dsimp [GG]; rw [one_div_one_div]; dsimp [P] at *; linarith [h1.1]
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' hx0α
      (fun y hy => (Gderiv y ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt)
      ⟨by rw [Gα]; exact ht, hG⟩
    exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, hxt⟩
  let g (t : ℝ) : ℝ := if hh : ∃ x, x ∈ Ioo 0 δ ∧ GG x = t then Classical.choose hh else 0
  have guniq : ∀ t x, x ∈ Ioo 0 δ → GG x = t → g t = x := fun t x hx hxt => by
    have hspec : g t ∈ Ioo 0 δ ∧ GG (g t) = t := by
      have hh : ∃ y, y ∈ Ioo 0 δ ∧ GG y = t := ⟨x, hx, hxt⟩
      dsimp [g]; rw [dif_pos hh]; exact Classical.choose_spec hh
    exact Ganti.injOn hspec.1 hx (hspec.2.trans hxt.symm)
  have gmem : ∀ t, 0 ≤ t → g t ∈ Ioc 0 α ∧ GG (g t) = t := fun t ht => by
    obtain ⟨x, hx, hxt⟩ := hex t ht
    rw [guniq t x ⟨hx.1, by linarith [hx.2]⟩ hxt]; exact ⟨hx, hxt⟩
  have gmemo (t : ℝ) (ht : 0 ≤ t) : g t ∈ Ioo 0 δ := ⟨(gmem t ht).1.1, by linarith [(gmem t ht).1.2]⟩
  have g0 : g 0 = α := guniq 0 α ⟨hα, hαδ⟩ Gα
  have gderiv : ∀ t, 0 ≤ t → HasDerivAt g (GP (g t))⁻¹ t := fun t ht => by
    set x := g t
    have hxδ := gmemo t ht
    have hne : GP x ≠ 0 := (GPneg x hxδ).ne
    have hGPc : ContinuousAt GP x :=
      ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hxδ.1.ne')).neg.sub
        (continuousAt_const.div continuousAt_id hxδ.1.ne')).sub rc.continuousAt
    have hs : HasStrictDerivAt GG (GP x) x := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (by filter_upwards [isOpen_Ioo.mem_nhds hxδ] with y hy using Gderiv y hy) hGPc
    have h1 := hs.to_localInverse hne
    have h4 : ∀ᶠ y in 𝓝 (GG x), hs.localInverse GG (GP x) x hne y ∈ Ioo 0 δ :=
      h1.hasDerivAt.continuousAt.preimage_mem_nhds
        (by rw [(hs.eventually_left_inverse hne).self_of_nhds]; exact isOpen_Ioo.mem_nhds hxδ)
    have h5 : g =ᶠ[𝓝 (GG x)] hs.localInverse GG (GP x) x hne := by
      filter_upwards [hs.eventually_right_inverse hne, h4] with y hy1 hy2 using guniq y _ hy2 hy1
    have h6 := h1.hasDerivAt.congr_of_eventuallyEq h5
    have hxt : GG x = t := (gmem t ht).2
    rwa [hxt] at h6
  have gD : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (-(g t ^ 2) + g t ^ 3 + g t ^ 4 * h (g t)) (Ici 0) t :=
    fun t ht => (eq_inv_of_mul_eq_one_right (Gf _ (gmemo t ht))).symm ▸ (gderiv t ht).hasDerivWithinAt
  let y (t : ℝ) : ℝ := (1 + α * t - α * Real.log (1 + α * t) - α / g t) / α
  have hαy (t : ℝ) : α * y t = 1 + α * t - α * Real.log (1 + α * t) - α / g t :=
    mul_div_cancel₀ _ hα.ne'
  refine ⟨g, y, ⟨g0, gD⟩, ?_, by simp [y, g0, hα.ne'], ?_, fun t ht => ⟨(gmemo t ht).1.ne', by linarith [hαy t]⟩⟩
  · rintro u ⟨hu0, hud⟩ t ht
    have key : Icc 0 t ⊆ {s | u s = g s} := by
      apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      · have hc1 : ContinuousOn (fun s => u s - g s) (Icc 0 t) := fun s hs =>
          ((hud s hs.1).continuousWithinAt.mono Icc_subset_Ici_self).sub
            (gderiv s hs.1).continuousAt.continuousWithinAt
        convert hc1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ))) using 1
        ext s; simp [sub_eq_zero, and_comm]
      · show u 0 = g 0; rw [hu0, g0]
      · rintro x ⟨hx1, hx2⟩
        have hev : u ⁻¹' Ioo 0 δ ∈ 𝓝[Ici 0] x :=
          (hud x hx2.1).continuousWithinAt (isOpen_Ioo.mem_nhds (hx1.symm ▸ gmemo x hx2.1))
        obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
        refine Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : x < x + η)) fun s hs => ?_
        have hin : ∀ w ∈ Icc x s, u w ∈ Ioo 0 δ := fun w hw => hsub
          ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2, hs.1, hs.2],
            hx2.1.trans hw.1⟩
        have hF : ∀ w ∈ Icc x s, HasDerivWithinAt (fun w => GG (u w) - w) 0 (Ici x) w := fun w hw => by
          have h2 := ((Gderiv (u w) (hin w hw)).comp_hasDerivWithinAt w
            ((hud w (hx2.1.trans hw.1)).mono (Ici_subset_Ici.2 hx2.1))).sub (hasDerivWithinAt_id w (Ici x))
          rwa [Gf (u w) (hin w hw), sub_self] at h2
        have hconst : GG (u s) - s = GG (u x) - x := constant_of_has_deriv_right_zero
          (fun w hw => (hF w hw).continuousWithinAt.mono Icc_subset_Ici_self)
          (fun w hw => (hF w ⟨hw.1, hw.2.le⟩).mono (Ici_subset_Ici.2 hw.1)) s ⟨hs.1.le, le_rfl⟩
        have hGs : GG (u s) = s := by
          rw [show u x = g x from hx1, (gmem x hx2.1).2, sub_self] at hconst; linarith
        exact (guniq s (u s) (hin s ⟨hs.1.le, le_rfl⟩) hGs).symm
    exact key ⟨ht, le_rfl⟩
  · refine ⟨Real.log (1 + α + α * K) + Real.log (1 + α * K) + K, fun t ht => ?_⟩
    obtain ⟨hxm, hxt⟩ := gmem t ht
    set x := g t; set I := ∫ s in x..α, rr s; set u := α / x
    have hI := abs_le.1 (Ib x (gmemo t ht))
    have hu1 : 1 ≤ u := (one_le_div hxm.1).2 hxm.2
    have hL : Real.log u = Real.log α - Real.log x := Real.log_div hα.ne' hxm.1.ne'
    have hL0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hLu : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
    have e2 : 1 + α * t = u + α * Real.log u + α * I := by
      rw [← hxt, hL]; dsimp [GG, u, I]; have hx0 := hxm.1.ne'; have hα0 := hα.ne'; field_simp; ring
    have e4 : y t = Real.log u + I - Real.log (1 + α * t) := by
      have e3 : α * (y t - (Real.log u + I - Real.log (1 + α * t))) = 0 := by
        linear_combination hαy t + e2
      linarith [(mul_eq_zero.1 e3).resolve_left hα.ne']
    have ht0 : 0 ≤ t := ht
    have hv1 : 1 ≤ 1 + α * t := by nlinarith
    have hαK : 0 ≤ α * K := mul_nonneg hα.le hK0
    have b1 : 1 + α * t ≤ u * (1 + α + α * K) := by
      nlinarith [mul_le_mul_of_nonneg_left hLu hα.le, mul_le_mul_of_nonneg_left hI.2 hα.le,
        le_mul_of_one_le_left hαK hu1]
    have b2 : u ≤ (1 + α * t) * (1 + α * K) := by
      nlinarith [mul_le_mul_of_nonneg_left hL0 hα.le, mul_le_mul_of_nonneg_left hI.1 hα.le,
        le_mul_of_one_le_left hαK hv1]
    have c1 : Real.log (1 + α * t) ≤ Real.log u + Real.log (1 + α + α * K) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; exact Real.log_le_log (by linarith) b1
    have c2 : Real.log u ≤ Real.log (1 + α * t) + Real.log (1 + α * K) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; exact Real.log_le_log (by linarith) b2
    have d1 : 0 ≤ Real.log (1 + α + α * K) := Real.log_nonneg (by linarith)
    have d2 : 0 ≤ Real.log (1 + α * K) := Real.log_nonneg (by linarith)
    rw [e4, abs_le]; constructor <;> linarith [hI.1, hI.2]
