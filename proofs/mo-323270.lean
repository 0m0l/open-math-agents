import OMAStatements.S_mo_323270

open OMA.S_mo_323270 Metric Set Filter BoundedContinuousFunction
open scoped Topology

private lemma liftChart_self {n : ℕ} (i : Fin (n + 1)) (x : Fin n → ℂ) :
    liftChart n i x i = 1 := by
  simp [liftChart]

private lemma liftChart_succAbove {n : ℕ} (i : Fin (n + 1)) (x : Fin n → ℂ) (m : Fin n) :
    liftChart n i x (i.succAbove m) = x m := by
  simp [liftChart]

private lemma continuous_liftChart {n : ℕ} (j i : Fin (n + 1)) :
    Continuous (fun u : Fin n → ℂ => liftChart n j u i) := by
  refine Fin.succAboveCases j ?_ ?_ i
  · simpa [liftChart_self] using continuous_const
  · intro m; simpa [liftChart_succAbove] using continuous_apply m

private lemma chartTransition_choose {n : ℕ} (i : Fin (n + 1)) (w : Fin n → ℂ) {R : ℝ}
    (hR : 1 ≤ R) (hw : w ∈ closedBall 0 R) :
    ∃ j : Fin (n + 1), ∃ u ∈ closedBall (0 : Fin n → ℂ) 1,
      (1 / R ≤ ‖liftChart n j u i‖) ∧ chartTransition n j i u = w := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖liftChart n i w k‖)
    ⟨i, Finset.mem_univ i⟩
  have h1 : 1 ≤ ‖liftChart n i w j‖ := by simpa [liftChart_self] using hj i (Finset.mem_univ i)
  have hzj : liftChart n i w j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1)
  have hu_mem : chartTransition n i j w ∈ closedBall (0 : Fin n → ℂ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro m; rw [chartTransition, norm_div, div_le_one (lt_of_lt_of_le zero_lt_one h1)]
    exact hj _ (Finset.mem_univ _)
  have h_lift : ∀ k, liftChart n j (chartTransition n i j w) k =
      liftChart n i w k / liftChart n i w j := fun k => by
    refine Fin.succAboveCases j ?_ ?_ k
    · rw [liftChart_self, div_self hzj]
    · intro m; rw [liftChart_succAbove]; rfl
  have h_leR : ∀ k, ‖liftChart n i w k‖ ≤ R := fun k => by
    refine Fin.succAboveCases i ?_ ?_ k
    · simpa [liftChart_self] using hR
    · intro m; rw [liftChart_succAbove]
      exact (norm_le_pi_norm w m).trans (mem_closedBall_zero_iff.mp hw)
  refine ⟨j, chartTransition n i j w, hu_mem, ?_, ?_⟩
  · rw [h_lift i, liftChart_self, norm_div, norm_one]
    exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one h1) (h_leR j)
  · ext m
    rw [chartTransition, h_lift (i.succAbove m), h_lift i, liftChart_self, liftChart_succAbove,
      div_div_div_cancel_right₀ hzj, div_one]

private lemma schwarz_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {n : ℕ} {f : (Fin n → ℂ) → E} (hf : Differentiable ℂ f) {z : Fin n → ℂ} {R B : ℝ}
    (hR : 0 < R) (hb : ∀ w ∈ ball z R, ‖f w‖ ≤ B) {h : Fin n → ℂ} (hh : ‖h‖ < R) :
    ‖f (z + h) - f z‖ ≤ (2 * B / R) * ‖h‖ ∧
      ‖fderiv ℂ f z h‖ ≤ (2 * B / R) * ‖h‖ ∧
      ‖f (z + h) - f z - fderiv ℂ f z h‖ ≤ (4 * B / R ^ 2) * ‖h‖ ^ 2 := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hb z (mem_ball_self hR))
  by_cases hh0 : h = 0
  · subst hh0; simp
  have h_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let R₀ := R / ‖h‖
  have hR₀ : 1 < R₀ := (one_lt_div h_pos).mpr hh
  let φ : ℂ → E := fun t => f (z + t • h) - f z
  have hφ : Differentiable ℂ φ :=
    (hf.comp ((differentiable_id.smul_const h).const_add z)).sub_const (f z)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_bound : ∀ t ∈ ball (0 : ℂ) R₀, ‖φ t‖ ≤ 2 * B := fun t ht => by
    have ht' : z + t • h ∈ ball z R := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      exact (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp ht) h_pos).trans_eq (div_mul_cancel₀ R h_pos.ne')
    calc ‖φ t‖ ≤ ‖f (z + t • h)‖ + ‖f z‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hb _ ht') (hb z (mem_ball_self hR))
      _ = 2 * B := (two_mul B).symm
  have h_dslope : ∀ t ∈ ball (0 : ℂ) R₀, ‖dslope φ 0 t‖ ≤ 2 * B / R₀ := fun t ht => by
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hφ.differentiableOn
      (fun w hw => by simpa [hφ0, mem_closedBall_zero_iff] using hφ_bound w hw) ht
  have h1_ball : (1 : ℂ) ∈ ball (0 : ℂ) R₀ := by simpa using hR₀
  have h_lip : ‖f (z + h) - f z‖ ≤ (2 * B / R) * ‖h‖ := by
    have := h_dslope 1 h1_ball
    rw [dslope_of_ne _ one_ne_zero, slope_def_module, sub_zero, inv_one, one_smul, hφ0, sub_zero] at this
    simpa [φ, R₀, div_div_eq_mul_div, mul_div_right_comm] using this
  have hderiv_φ : deriv φ 0 = fderiv ℂ f z h := by
    have hL : HasFDerivAt (fun t : ℂ => z + t • h) ((ContinuousLinearMap.id ℂ ℂ).smulRight h) 0 := by
      simpa using ((ContinuousLinearMap.id ℂ ℂ).smulRight h).hasFDerivAt.const_add z
    simpa [φ, Function.comp_def] using ((hf (z + (0 : ℂ) • h)).hasFDerivAt.comp (0 : ℂ) hL).hasDerivAt.deriv
  have hderiv_bound : ‖fderiv ℂ f z h‖ ≤ (2 * B / R) * ‖h‖ := by
    have := h_dslope 0 (mem_ball_self (zero_lt_one.trans hR₀))
    rw [dslope_same, hderiv_φ] at this
    simpa [R₀, div_div_eq_mul_div, mul_div_right_comm] using this
  let ψ : ℂ → E := fun t => φ t - t • fderiv ℂ f z h
  have hψ : Differentiable ℂ ψ := hφ.sub (differentiable_id.smul_const _)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hψ_deriv : deriv ψ 0 = 0 := by
    have hd1 : HasDerivAt φ (deriv φ 0) 0 := (hφ 0).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℂ => t • fderiv ℂ f z h) (fderiv ℂ f z h) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fderiv ℂ f z h)
    simpa [ψ, Pi.sub_def, hderiv_φ] using (hd1.sub hd2).deriv
  have hψ_bound : ∀ t ∈ ball (0 : ℂ) R₀, ‖ψ t‖ ≤ 4 * B := fun t ht => by
    calc ‖ψ t‖ ≤ ‖φ t‖ + ‖t‖ * ‖fderiv ℂ f z h‖ := (norm_sub_le _ _).trans_eq (by rw [norm_smul])
      _ ≤ 2 * B + R₀ * ((2 * B / R) * ‖h‖) := add_le_add (hφ_bound t ht)
        (mul_le_mul (mem_ball_zero_iff.mp ht).le hderiv_bound (norm_nonneg _) (zero_lt_one.trans hR₀).le)
      _ = 4 * B := by simp only [R₀]; field_simp; ring
  have hψ₁_diff : DifferentiableOn ℂ (dslope ψ 0) (ball (0 : ℂ) R₀) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (zero_lt_one.trans hR₀)))).mpr
      hψ.differentiableOn
  have hψ₁_0 : dslope ψ 0 0 = 0 := by rw [dslope_same, hψ_deriv]
  have hψ₁_bound : MapsTo (dslope ψ 0) (ball (0 : ℂ) R₀) (closedBall (dslope ψ 0 0) (4 * B / R₀)) :=
    fun t ht => by
      rw [hψ₁_0, mem_closedBall_zero_iff]
      simpa [hψ0] using Complex.norm_dslope_le_div_of_mapsTo_ball hψ.differentiableOn
        (fun w hw => by simpa [hψ0, mem_closedBall_zero_iff] using hψ_bound w hw) ht
  have hψ₂ := Complex.norm_dslope_le_div_of_mapsTo_ball hψ₁_diff hψ₁_bound h1_ball
  rw [dslope_of_ne _ one_ne_zero, slope_def_module, sub_zero, inv_one, one_smul, hψ₁_0, sub_zero,
    dslope_of_ne _ one_ne_zero, slope_def_module, sub_zero, inv_one, one_smul, hψ0, sub_zero] at hψ₂
  refine ⟨h_lip, hderiv_bound, ?_⟩
  convert hψ₂ using 1
  · simp [ψ, φ]
  · simp only [R₀]; field_simp

theorem OMA.solution : type_of% @OMA.S_mo_323270.main := by
  intro n r g hg_diff _ _
  let α := Fin (n + 1) × closedBall (0 : Fin n → ℂ) 1
  have h_bound_K : ∀ (R : ℝ), 1 ≤ R → ∃ M : ℝ, 1 ≤ M ∧ ∀ j i u,
      u ∈ closedBall (0 : Fin n → ℂ) 1 → 1 / R ≤ ‖liftChart n j u i‖ → ‖g j i u‖ ≤ M := by
    intro R hR
    have h_each : ∀ j i, ∃ C : ℝ, ∀ u ∈ {u ∈ closedBall (0 : Fin n → ℂ) 1 |
        1 / R ≤ ‖liftChart n j u i‖}, ‖g j i u‖ ≤ C := fun j i => by
      let K := {u ∈ closedBall (0 : Fin n → ℂ) 1 | 1 / R ≤ ‖liftChart n j u i‖}
      have hK_cpt : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset
        (isClosed_closedBall.inter (isClosed_le continuous_const (continuous_liftChart j i).norm))
        (fun _ h => h.1)
      have hK_sub : K ⊆ {x | liftChart n j x i ≠ 0} := fun u hu =>
        norm_pos_iff.mp (lt_of_lt_of_le (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hR)) hu.2)
      obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn ((hg_diff j i).continuousOn.mono hK_sub).norm
      exact ⟨C, fun u hu => (norm_norm (g j i u)) ▸ hC u hu⟩
    choose C hC using h_each
    refine ⟨1 + ∑ j, ∑ i, max (C j i) 0, ?_, fun j i u hu1 hu2 => ?_⟩
    · linarith [Finset.sum_nonneg (s := Finset.univ)
        (fun j _ => Finset.sum_nonneg (s := Finset.univ) fun i _ => le_max_right (C j i) 0)]
    · have h1 := (hC j i u ⟨hu1, hu2⟩).trans (le_max_left _ 0)
      have h2 := Finset.single_le_sum (f := fun i => max (C j i) 0)
        (fun _ _ => le_max_right _ 0) (Finset.mem_univ i)
      have h3 := Finset.single_le_sum (f := fun j => ∑ i, max (C j i) 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ 0) (Finset.mem_univ j)
      linarith
  let Γ := globalSections n r g
  have hα_cpt : CompactSpace α := instCompactSpaceProd
  let res : Γ →ₗ[ℂ] (α →ᵇ (Fin r → ℂ)) :=
    { toFun := fun s => mkOfCompact
        ⟨fun p => s.1 p.1 p.2.1, continuous_prod_of_discrete_left.mpr fun i =>
          (s.2.1 i).continuous.comp continuous_subtype_val⟩
      map_add' := fun a b => by ext p; rfl
      map_smul' := fun c a => by ext p; rfl }
  have h_sec_bound : ∀ R : ℝ, 1 ≤ R → ∃ M_R : ℝ, 1 ≤ M_R ∧ ∀ s : Γ, ‖res s‖ ≤ 1 →
      ∀ i, ∀ w ∈ closedBall 0 R, ‖s.1 i w‖ ≤ M_R := fun R hR => by
    obtain ⟨M_R, hMR1, hMR⟩ := h_bound_K R hR
    refine ⟨M_R, hMR1, fun s hs i w hw => ?_⟩
    obtain ⟨j, u, hu, hju, hjw⟩ := chartTransition_choose i w hR hw
    have hj0 : liftChart n j u i ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hR)) hju)
    have hsu : ‖s.1 j u‖ ≤ 1 := (norm_coe_le_norm (res s) (j, ⟨u, hu⟩)).trans hs
    rw [← hjw, s.2.2 j i u hj0]
    exact ((g j i u).le_opNorm _).trans
      ((mul_le_mul (hMR j i u hu hju) hsu (norm_nonneg _) (by linarith)).trans_eq (mul_one M_R))
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs; ext i w
    obtain ⟨j, u, hu, hju, hjw⟩ := chartTransition_choose i w (le_max_left 1 ‖w‖)
      (mem_closedBall_zero_iff.mpr (le_max_right 1 ‖w‖))
    have hj0 : liftChart n j u i ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖))) hju)
    have hsu : s.1 j u = 0 := congr_arg (fun f => f (j, ⟨u, hu⟩)) hs
    rw [← hjw, s.2.2 j i u hj0, hsu, map_zero]; rfl
  let V := LinearMap.range res
  suffices FiniteDimensional ℂ ↥V from
    Module.Finite.equiv (LinearEquiv.ofInjective res hres_inj).symm
  refine FiniteDimensional.of_isCompact_closedBall₀ (V := ↥V) ℂ zero_lt_one ?_
  let A : Set (α →ᵇ (Fin r → ℂ)) := (↑) '' closedBall (0 : V) 1
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have hA_mem : ∀ f ∈ A, (∃ s : Γ, res s = f) ∧ ‖f‖ ≤ 1 := by
    rintro f ⟨⟨f, ⟨s, rfl⟩⟩, hf, rfl⟩
    exact ⟨⟨s, rfl⟩, mem_closedBall_zero_iff.mp hf⟩
  have hA_closed : IsClosed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro fm f hfm h_lim
    have hf_norm : ‖f‖ ≤ 1 := isClosed_closedBall.mem_of_tendsto h_lim
      (Eventually.of_forall fun m => (hA_mem _ (hfm m)).2)
    choose sm hsm using fun m => (hA_mem _ (hfm m)).1
    let s_lim : Fin (n + 1) → (Fin n → ℂ) → (Fin r → ℂ) := fun i w =>
      let hch := chartTransition_choose i w (le_max_left 1 ‖w‖)
        (mem_closedBall_zero_iff.mpr (le_max_right 1 ‖w‖))
      g hch.choose i hch.choose_spec.choose (f (hch.choose, ⟨hch.choose_spec.choose,
        hch.choose_spec.choose_spec.1⟩))
    have h_pt : ∀ i w, Tendsto (fun m => (sm m).1 i w) atTop (𝓝 (s_lim i w)) := fun i w => by
      dsimp only [s_lim]
      have h_ev : ∀ m, (sm m).1 i w =
          let hch := chartTransition_choose i w (le_max_left 1 ‖w‖)
            (mem_closedBall_zero_iff.mpr (le_max_right 1 ‖w‖))
          g hch.choose i hch.choose_spec.choose (fm m (hch.choose, ⟨hch.choose_spec.choose,
            hch.choose_spec.choose_spec.1⟩)) := fun m => by
        dsimp only
        generalize_proofs hch
        have hj0 : liftChart n hch.choose hch.choose_spec.choose i ≠ 0 := norm_pos_iff.mp
          (lt_of_lt_of_le (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)))
            hch.choose_spec.choose_spec.2.1)
        nth_rw 1 [← hch.choose_spec.choose_spec.2.2]
        rw [(sm m).2.2 _ i _ hj0, ← hsm m]; rfl
      simp_rw [h_ev]
      exact (g _ i _).continuous.continuousAt.tendsto.comp
        ((continuous_eval_const _).continuousAt.tendsto.comp h_lim)
    have h_diff : ∀ i, Differentiable ℂ (s_lim i) := fun i w => by
      let R := max 1 (‖w‖ + 1)
      obtain ⟨B, hB1, hB⟩ := h_sec_bound R (le_max_left 1 _)
      have h_ball : ∀ m, ∀ x ∈ ball w 1, ‖(sm m).1 i x‖ ≤ B := fun m x hx => by
        refine hB (sm m) (by rw [hsm m]; exact (hA_mem _ (hfm m)).2) i x ?_
        rw [mem_closedBall_zero_iff]
        calc ‖x‖ = ‖(x - w) + w‖ := by congr 1; abel
          _ ≤ ‖x - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 1 + ‖w‖ := add_le_add (mem_ball_iff_norm.mp hx).le le_rfl
          _ ≤ R := by linarith [le_max_right (1 : ℝ) (‖w‖ + 1)]
      have h_deriv_bd : ∀ m, ‖fderiv ℂ ((sm m).1 i) w‖ ≤ 2 * B := fun m => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        by_cases hv : v = 0
        · subst hv; simp
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let h : Fin n → ℂ := ((1 / (2 * ‖v‖) : ℝ) : ℂ) • v
        have hnorm : ‖h‖ = 1 / 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
        have hh : ‖h‖ < 1 := by rw [hnorm]; norm_num
        have h_est := (schwarz_one ((sm m).2.1 i) zero_lt_one (h_ball m) hh).2.1
        have hv_eq : v = ((2 * ‖v‖ : ℝ) : ℂ) • h := by
          rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (by positivity),
            Complex.ofReal_one, one_smul]
        nth_rw 1 [hv_eq]
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc (2 * ‖v‖) * ‖fderiv ℂ ((sm m).1 i) w h‖ ≤ (2 * ‖v‖) * ((2 * B / 1) * ‖h‖) :=
              mul_le_mul_of_nonneg_left h_est (by positivity)
          _ = 2 * B * ‖v‖ := by rw [hnorm]; ring
      obtain ⟨L, _, φ, hφ, hL⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ)) (2 * B)).tendsto_subseq
        (fun m => mem_closedBall_zero_iff.mpr (h_deriv_bd m))
      have h_taylor : ∀ h : Fin n → ℂ, ‖h‖ < 1 → ‖s_lim i (w + h) - s_lim i w - L h‖ ≤ 4 * B * ‖h‖ ^ 2 := by
        intro h hh
        have h_lim_m : Tendsto (fun m => ‖(sm (φ m)).1 i (w + h) - (sm (φ m)).1 i w -
            fderiv ℂ ((sm (φ m)).1 i) w h‖) atTop (𝓝 ‖s_lim i (w + h) - s_lim i w - L h‖) :=
          (((h_pt i (w + h)).comp hφ.tendsto_atTop).sub ((h_pt i w).comp hφ.tendsto_atTop) |>.sub
            ((ContinuousLinearMap.apply ℂ (Fin r → ℂ) h).continuous.continuousAt.tendsto.comp hL)).norm
        refine le_of_tendsto h_lim_m (Eventually.of_forall fun m => ?_)
        simpa using (schwarz_one ((sm (φ m)).2.1 i) zero_lt_one (h_ball (φ m)) hh).2.2
      refine ⟨L, (hasFDerivAt_iff_isLittleO_nhds_zero).mpr (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)⟩
      filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ)
        (lt_min zero_lt_one (div_pos hε (by positivity : 0 < 4 * B + 1)))] with h hh
      rw [mem_ball_zero_iff, lt_min_iff] at hh
      have h_coeff : 4 * B * ‖h‖ ≤ ε := by
        calc 4 * B * ‖h‖ ≤ (4 * B + 1) * (ε / (4 * B + 1)) :=
              mul_le_mul (by linarith) hh.2.le (norm_nonneg _) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      calc ‖s_lim i (w + h) - s_lim i w - L h‖ ≤ 4 * B * ‖h‖ ^ 2 := h_taylor h hh.1
        _ = (4 * B * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right h_coeff (norm_nonneg _)
    have h_compat : ∀ i j x, liftChart n i x j ≠ 0 → s_lim j (chartTransition n i j x) = g i j x (s_lim i x) :=
      fun i j x hx => tendsto_nhds_unique ((h_pt j _).congr fun m => (sm m).2.2 i j x hx)
        ((g i j x).continuous.continuousAt.tendsto.comp (h_pt i x))
    have h_res_lim : res ⟨s_lim, h_diff, h_compat⟩ = f := by
      apply BoundedContinuousFunction.ext
      rintro ⟨i, ⟨u, hu⟩⟩
      have h_eq : (fun m => (sm m).1 i u) = fun m => fm m (i, ⟨u, hu⟩) :=
        funext fun m => by rw [← hsm m]; rfl
      exact tendsto_nhds_unique ((h_pt i u).congr' (Eventually.of_forall (congrFun h_eq)))
        ((continuous_eval_const ((i, ⟨u, hu⟩) : α)).continuousAt.tendsto.comp h_lim)
    refine ⟨⟨res ⟨s_lim, h_diff, h_compat⟩, ⟨⟨s_lim, h_diff, h_compat⟩, rfl⟩⟩, ?_, h_res_lim⟩
    simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_zero_right, h_res_lim] using hf_norm
  obtain ⟨M, _, hM⟩ := h_sec_bound 2 (by norm_num)
  refine arzela_ascoli₂ (closedBall 0 1) (isCompact_closedBall 0 1) A
    hA_closed (fun f p hf => mem_closedBall_zero_iff.mpr
      ((norm_coe_le_norm f p).trans (hA_mem f hf).2)) ?_
  intro ⟨i, ⟨x, hx⟩⟩
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let δ := min 1 (ε / (2 * M + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [prod_mem_nhds ((isOpen_discrete ({i} : Set (Fin (n + 1)))).mem_nhds rfl)
    (Metric.ball_mem_nhds (⟨x, hx⟩ : closedBall (0 : Fin n → ℂ) 1) hδ)] with
    ⟨i', ⟨y, hy⟩⟩ ⟨hi, hyx⟩ ⟨f, hf⟩
  dsimp only at hi hyx
  rw [mem_singleton_iff] at hi
  rcases hi with rfl
  obtain ⟨⟨s, rfl⟩, hs_norm⟩ := hA_mem f hf
  have h_ball : ∀ w ∈ ball x 1, ‖s.1 i' w‖ ≤ M := fun w hw => by
    refine hM s hs_norm i' w ?_
    rw [mem_closedBall_zero_iff]
    calc ‖w‖ = ‖(w - x) + x‖ := by congr 1; abel
      _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (mem_ball_iff_norm.mp hw).le (mem_closedBall_zero_iff.mp hx)
      _ = 2 := by norm_num
  have hyx' : ‖y - x‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hyx
  have h_est := (schwarz_one (s.2.1 i') zero_lt_one h_ball (hyx'.trans_le (min_le_left _ _))).1
  rw [dist_eq_norm, norm_sub_rev]
  change ‖s.1 i' y - s.1 i' x‖ < ε
  rw [show x + (y - x) = y by abel] at h_est
  calc ‖s.1 i' y - s.1 i' x‖ ≤ (2 * M / 1) * ‖y - x‖ := h_est
    _ < (2 * M + 1) * (ε / (2 * M + 1)) := by
      gcongr
      · linarith
      · exact hyx'.trans_le (min_le_right _ _)
    _ = ε := mul_div_cancel₀ ε (by positivity)
