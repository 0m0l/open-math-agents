import OMAStatements.S_mo_261883

namespace OMA.P
open Filter Set Metric Bundle
open scoped Topology Manifold ContDiff ENNReal

theorem param_deriv (F F' : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (h : ∀ s θ, HasDerivAt (fun s => F s θ) (F' s θ) s) (a b s₀ : ℝ) :
    HasDerivAt (fun s => ∫ θ in a..b, F s θ) (∫ θ in a..b, F' s₀ θ) s₀ := by
  obtain ⟨K, hK⟩ := ((isCompact_closedBall s₀ 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ => K) (s := ball s₀ 1) (ball_mem_nhds _ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s =>
      (hF.comp (Continuous.prodMk_right s)).aestronglyMeasurable
  · exact (hF.comp (Continuous.prodMk_right s₀)).intervalIntegrable _ _
  · exact (hF'.comp (Continuous.prodMk_right s₀)).aestronglyMeasurable
  · refine Eventually.of_forall fun θ hθ s hs => ?_
    exact hK (s, θ) ⟨ball_subset_closedBall hs, uIoc_subset_uIcc hθ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ s _ => h s θ

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- log-polar coordinates -/
noncomputable def pol (s θ : ℝ) : ℂ := Complex.exp (s + θ * Complex.I)

theorem pol_cont : Continuous (Function.uncurry pol) := by
  unfold pol Function.uncurry
  fun_prop

theorem norm_pol (s θ : ℝ) : ‖pol s θ‖ = Real.exp s := by
  simp [pol, Complex.norm_exp]

theorem pol_ds (s θ : ℝ) : HasDerivAt (fun s => pol s θ) (pol s θ) s := by
  unfold pol
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) + θ * Complex.I)) 1 s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const (θ * Complex.I)
  simpa using h1.cexp

theorem pol_dt (s θ : ℝ) : HasDerivAt (fun θ => pol s θ) (Complex.I * pol s θ) θ := by
  unfold pol
  have h1 : HasDerivAt (fun θ : ℝ => ((s : ℂ) + θ * Complex.I)) (Complex.I) θ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add (s : ℂ)
  simpa [mul_comm] using h1.cexp

theorem pol_per (s : ℝ) : pol s (2 * Real.pi) = pol s 0 := by
  unfold pol
  push_cast
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I]
  simp

theorem comp_ds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℂ → F}
    (hu : ContDiff ℝ ∞ u) (s θ : ℝ) :
    HasDerivAt (fun s => u (pol s θ)) (fderiv ℝ u (pol s θ) (pol s θ)) s :=
  ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (pol_ds s θ)

theorem comp_dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℂ → F}
    (hu : ContDiff ℝ ∞ u) (s θ : ℝ) :
    HasDerivAt (fun θ => u (pol s θ)) (fderiv ℝ u (pol s θ) (Complex.I * pol s θ)) θ :=
  ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt θ (pol_dt s θ)

/-- radial derivative -/
noncomputable def rad (v : ℂ → E) (ζ : ℂ) : E := fderiv ℝ v ζ ζ
/-- angular derivative -/
noncomputable def ang (v : ℂ → E) (ζ : ℂ) : E := fderiv ℝ v ζ (Complex.I * ζ)

theorem rad_smooth {v : ℂ → E} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (rad v) := by
  unfold rad
  exact (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id

theorem ang_smooth {v : ℂ → E} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (ang v) := by
  unfold ang
  exact (hv.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.mul contDiff_id)

theorem rad_ang {v : ℂ → E} (hv : ContDiff ℝ ∞ v) (ζ : ℂ) :
    fderiv ℝ (ang v) ζ ζ = fderiv ℝ (rad v) ζ (Complex.I * ζ) := by
  have h2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) ζ) ζ :=
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) ζ).hasFDerivAt
  have hr : HasFDerivAt (rad v) _ ζ := h2.clm_apply (hasFDerivAt_id ζ)
  have ha : HasFDerivAt (ang v) _ ζ :=
    h2.clm_apply ((hasFDerivAt_id (𝕜 := ℝ) ζ).const_mul Complex.I)
  have hs : IsSymmSndFDerivAt ℝ v ζ :=
    hv.contDiffAt.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤) : ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)))
  rw [hr.fderiv, ha.fderiv]
  simp [hs.eq ζ (Complex.I * ζ)]

variable (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] E)

theorem frequency [FiniteDimensional ℝ E]
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y, B (J x) y = - B x (J y)) (hJ : ∀ x, J (J x) = -x)
    {v : ℂ → E} (hv : ContDiff ℝ ∞ v) {r₀ C : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C)
    (hne : ∀ ζ, 0 < ‖ζ‖ → ‖ζ‖ < r₀ → v ζ ≠ 0)
    (hCR : ∀ ζ, ‖ζ‖ < r₀ → B (rad v ζ + J (ang v ζ)) (rad v ζ + J (ang v ζ))
      ≤ (C * ‖ζ‖) ^ 2 * B (v ζ) (v ζ)) :
    ∃ c > 0, ∃ K s₀ : ℝ, ∀ s ≤ s₀,
      c * Real.exp (K * s) ≤ ∫ θ in (0:ℝ)..(2 * Real.pi), B (v (pol s θ)) (v (pol s θ)) := by
  have hBnn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have cv := hv.continuous
  have cr := (rad_smooth hv).continuous
  have ca := (ang_smooth hv).continuous
  have cra : Continuous (fun ζ => fderiv ℝ (rad v) ζ (Complex.I * ζ)) :=
    (ang_smooth (rad_smooth hv)).continuous
  set T := 2 * Real.pi with hT
  have hTpos : 0 < T := by positivity
  have pcc : Continuous fun q : ℝ × ℝ => pol q.1 q.2 := pol_cont
  have pc : ∀ s, Continuous (pol s) := fun s => pol_cont.comp (Continuous.prodMk_right s)
  have ii : ∀ (s : ℝ) (F : ℂ → ℝ), Continuous F →
      IntervalIntegrable (fun θ => F (pol s θ)) MeasureTheory.volume 0 T :=
    fun s F hF => (hF.comp (pc s)).intervalIntegrable _ _
  let H : ℝ → ℝ := fun s => ∫ θ in (0:ℝ)..T, B (v (pol s θ)) (v (pol s θ))
  let D : ℝ → ℝ := fun s => ∫ θ in (0:ℝ)..T, - B (J (ang v (pol s θ))) (v (pol s θ))
  have hHd : ∀ s, HasDerivAt H (∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ))) s := by
    intro s
    refine param_deriv (fun s θ => B (v (pol s θ)) (v (pol s θ)))
      (fun s θ => 2 * B (rad v (pol s θ)) (v (pol s θ))) ?_ ?_ ?_ 0 T s
    · simp only [Function.uncurry_def]
      fun_prop
    · simp only [Function.uncurry_def]
      fun_prop
    · intro s θ
      have h1 := comp_ds hv s θ
      have h2 := (B.hasFDerivAt.comp_hasDerivAt s h1).clm_apply h1
      refine (show HasDerivAt (fun s => B (v (pol s θ)) (v (pol s θ))) _ s from h2).congr_deriv ?_
      simp only [Function.comp_def, rad]
      rw [hsymm (v (pol s θ))]
      ring
  have hDd : ∀ s, HasDerivAt D (∫ θ in (0:ℝ)..T,
      -2 * B (J (ang v (pol s θ))) (rad v (pol s θ))) s := by
    intro s
    have h0 := param_deriv (fun s θ => - B (J (ang v (pol s θ))) (v (pol s θ)))
      (fun s θ => - (B (J (fderiv ℝ (rad v) (pol s θ) (Complex.I * pol s θ))) (v (pol s θ))
        + B (J (ang v (pol s θ))) (rad v (pol s θ)))) ?_ ?_ ?_ 0 T s
    · convert h0 using 1
      have parts : ∫ θ in (0:ℝ)..T,
          (B (fderiv ℝ (rad v) (pol s θ) (Complex.I * pol s θ)) (J (v (pol s θ)))
            + B (rad v (pol s θ)) (J (ang v (pol s θ)))) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun θ => B (rad v (pol s θ)) (J (v (pol s θ))))]
        · simp [hT, pol_per]
        · intro θ _
          have h1 := comp_dt (rad_smooth hv) s θ
          have h2 := J.hasFDerivAt.comp_hasDerivAt θ (comp_dt hv s θ)
          have h3 := (B.hasFDerivAt.comp_hasDerivAt θ h1).clm_apply h2
          exact h3
        · exact ii s (fun ζ => B (fderiv ℝ (rad v) ζ (Complex.I * ζ)) (J (v ζ))
            + B (rad v ζ) (J (ang v ζ))) (by fun_prop)
      rw [← sub_eq_zero, ← intervalIntegral.integral_sub]
      · rw [← neg_eq_zero, ← intervalIntegral.integral_neg, ← parts]
        congr 1
        ext θ
        rw [hskew (fderiv ℝ (rad v) (pol s θ) (Complex.I * pol s θ)),
          hsymm (rad v (pol s θ))]
        ring
      · exact ii s (fun ζ => -2 * B (J (ang v ζ)) (rad v ζ)) (by fun_prop)
      · exact ii s (fun ζ => - (B (J (fderiv ℝ (rad v) ζ (Complex.I * ζ))) (v ζ)
        + B (J (ang v ζ)) (rad v ζ))) (by fun_prop)
    · simp only [Function.uncurry_def]
      fun_prop
    · have h4 := cra.comp pcc
      simp only [Function.uncurry_def, Function.comp_def] at h4 ⊢
      fun_prop
    · intro s θ
      have h1 := comp_ds hv s θ
      have h2 := J.hasFDerivAt.comp_hasDerivAt s (comp_ds (ang_smooth hv) s θ)
      have h3 := ((B.hasFDerivAt.comp_hasDerivAt s h2).clm_apply h1).neg
      rw [rad_ang hv] at h3
      exact h3
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, Real.exp s₁ < r₀ := by
    refine ⟨Real.log (r₀ / 2), ?_⟩
    rw [Real.exp_log (by positivity)]
    linarith
  have hsr : ∀ s ≤ s₁, ∀ θ, ‖pol s θ‖ < r₀ := fun s hs θ => by
    rw [norm_pol]
    exact (Real.exp_le_exp.2 hs).trans_lt hs₁
  have hHpos : ∀ s ≤ s₁, 0 < H s := by
    intro s hs
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (ii s (fun ζ => B (v ζ) (v ζ)) (by fun_prop))
    · intro θ _
      exact hpos _ (hne _ (by rw [norm_pol]; positivity) (hsr s hs θ))
    · exact hTpos
  -- the defect
  let G : ℝ → ℝ := fun s => ∫ θ in (0:ℝ)..T,
    B (rad v (pol s θ) + J (ang v (pol s θ))) (rad v (pol s θ) + J (ang v (pol s θ)))
  have hG : ∀ s ≤ s₁, G s ≤ (C * Real.exp s) ^ 2 * H s := by
    intro s hs
    show _ ≤ _ * ∫ θ in (0:ℝ)..T, _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hTpos.le
    · exact ii s (fun ζ => B (rad v ζ + J (ang v ζ)) (rad v ζ + J (ang v ζ))) (by fun_prop)
    · exact ii s (fun ζ => (C * Real.exp s) ^ 2 * B (v ζ) (v ζ)) (by fun_prop)
    · intro θ _
      have := hCR _ (hsr s hs θ)
      rwa [norm_pol] at this
  -- positivity of squares
  have sq1 : ∀ s c : ℝ, 0 ≤ (∫ θ in (0:ℝ)..T, -2 * B (J (ang v (pol s θ))) (rad v (pol s θ))) / 2
      + c ^ 2 * H s + G s / 4 - 2 * c * D s
      - c * ((∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ))) / 2 - D s) := by
    intro s c
    have h0 : 0 ≤ ∫ θ in (0:ℝ)..T, B
        (- J (ang v (pol s θ)) - c • v (pol s θ)
          + (1/2 : ℝ) • (rad v (pol s θ) + J (ang v (pol s θ))))
        (- J (ang v (pol s θ)) - c • v (pol s θ)
          + (1/2 : ℝ) • (rad v (pol s θ) + J (ang v (pol s θ)))) :=
      intervalIntegral.integral_nonneg hTpos.le fun θ _ => hBnn _
    refine h0.trans_eq ?_
    simp only [H, D, G]
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add, ← intervalIntegral.integral_add,
      ← intervalIntegral.integral_sub, ← intervalIntegral.integral_sub]
    · congr 1
      ext θ
      simp only [map_add, map_sub, map_neg, map_smul, add_apply,
        sub_apply, neg_apply,
        smul_apply, smul_eq_mul]
      rw [hsymm (v (pol s θ)) (J _), hsymm (v (pol s θ)) (rad _ _), hsymm (rad _ _) (J _)]
      ring
    all_goals exact Continuous.intervalIntegrable (by have := pc s; fun_prop) _ _
  -- near-monotonicity of the frequency
  have hNd : ∀ s ≤ s₁, HasDerivAt (fun s => D s / H s) (((∫ θ in (0:ℝ)..T,
      -2 * B (J (ang v (pol s θ))) (rad v (pol s θ))) * H s - D s *
        (∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ)))) / (H s) ^ 2) s :=
    fun s hs => (hDd s).div (hHd s) (hHpos s hs).ne'
  have hNlow : ∀ s ≤ s₁, - (C ^ 2 / 2 * Real.exp (2 * s)) ≤ ((∫ θ in (0:ℝ)..T,
      -2 * B (J (ang v (pol s θ))) (rad v (pol s θ))) * H s - D s *
        (∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ)))) / (H s) ^ 2 := by
    intro s hs
    have hH := hHpos s hs
    have h1 := sq1 s (D s / H s)
    have h2 := hG s hs
    rw [le_div_iff₀ (by positivity)]
    set X := ∫ θ in (0:ℝ)..T, -2 * B (J (ang v (pol s θ))) (rad v (pol s θ))
    set Y := ∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ))
    have h3 : 0 ≤ X / 2 * H s + G s / 4 * H s - D s * Y / 2 := by
      have := mul_nonneg h1 hH.le
      have e : (X / 2 + (D s / H s) ^ 2 * H s + G s / 4 - 2 * (D s / H s) * D s
        - (D s / H s) * (Y / 2 - D s)) * H s = X / 2 * H s + G s / 4 * H s - D s * Y / 2 := by
        field_simp
        ring
      linarith
    have h4 : G s * H s ≤ (C * Real.exp s) ^ 2 * H s * H s := by gcongr
    have h5 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    nlinarith
  have hmono : MonotoneOn (fun s => D s / H s + C ^ 2 / 4 * Real.exp (2 * s)) (Iic s₁) := by
    have hd : ∀ s ≤ s₁, HasDerivAt (fun s => D s / H s + C ^ 2 / 4 * Real.exp (2 * s)) _ s :=
      fun s hs => (hNd s hs).add
        ((((hasDerivAt_id s).const_mul 2).exp).const_mul (C ^ 2 / 4))
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs : s ∈ Iic s₁)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ≤ s₁ := (interior_subset hs : s ∈ Iic s₁)
      rw [(hd s hs').deriv]
      have := hNlow s hs'
      simp only [id]
      linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = D s₁ / H s₁ + C ^ 2 / 4 * Real.exp (2 * s₁) := ⟨_, rfl⟩
  have hNle : ∀ s ≤ s₁, D s ≤ K₀ * H s := by
    intro s hs
    have h1 := hmono (show s ∈ Iic s₁ from hs) (mem_Iic.2 le_rfl) hs
    have h2 : D s / H s ≤ K₀ := by
      have : 0 ≤ C ^ 2 / 4 * Real.exp (2 * s) := by positivity
      simp only at h1
      linarith
    rwa [div_le_iff₀ (hHpos s hs)] at h2
  -- derivative of `H`
  set K := 2 * K₀ + (1 + (C * Real.exp s₁) ^ 2) with hK
  have hHle : ∀ s ≤ s₁, (∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ))) ≤ K * H s := by
    intro s hs
    have h0 : 0 ≤ ∫ θ in (0:ℝ)..T,
        B (v (pol s θ) - (rad v (pol s θ) + J (ang v (pol s θ))))
          (v (pol s θ) - (rad v (pol s θ) + J (ang v (pol s θ)))) :=
      intervalIntegral.integral_nonneg hTpos.le fun θ _ => hBnn _
    have h1 : (∫ θ in (0:ℝ)..T,
        B (v (pol s θ) - (rad v (pol s θ) + J (ang v (pol s θ))))
          (v (pol s θ) - (rad v (pol s θ) + J (ang v (pol s θ))))) =
        H s + G s + 2 * D s - ∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ)) := by
      simp only [H, D, G]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add, ← intervalIntegral.integral_add,
        ← intervalIntegral.integral_sub]
      · congr 1
        ext θ
        simp only [map_add, map_sub, add_apply,
          sub_apply]
        rw [hsymm (v (pol s θ)) (J _), hsymm (v (pol s θ)) (rad _ _)]
        ring
      all_goals exact Continuous.intervalIntegrable (by have := pc s; fun_prop) _ _
    have h2 := hG s hs
    have h3 := hNle s hs
    have h4 : (C * Real.exp s) ^ 2 ≤ (C * Real.exp s₁) ^ 2 := by gcongr
    have h5 : (C * Real.exp s) ^ 2 * H s ≤ (C * Real.exp s₁) ^ 2 * H s := by
      have := (hHpos s hs).le
      gcongr
    rw [hK]
    linarith
  have hanti : AntitoneOn (fun s => H s * Real.exp (-(K * s))) (Iic s₁) := by
    have hd : ∀ s, HasDerivAt (fun s => H s * Real.exp (-(K * s))) _ s :=
      fun s => (hHd s).mul (((hasDerivAt_id s).const_mul K).neg.exp)
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact fun s hs => (hd s).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ≤ s₁ := (interior_subset hs : s ∈ Iic s₁)
      rw [(hd s).deriv]
      have := hHle s hs'
      have h6 := Real.exp_pos (-(K * s))
      refine le_of_eq_of_le (b := ((∫ θ in (0:ℝ)..T, 2 * B (rad v (pol s θ)) (v (pol s θ)))
        - K * H s) * Real.exp (-(K * s))) ?_
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) h6.le)
      simp only [id, Pi.neg_apply]
      ring
  refine ⟨H s₁ * Real.exp (-(K * s₁)), mul_pos (hHpos s₁ le_rfl) (Real.exp_pos _), K, s₁, ?_⟩
  intro s hs
  have := hanti (show s ∈ Iic s₁ from hs) (mem_Iic.2 le_rfl) hs
  simp only at this
  calc _ ≤ H s * Real.exp (-(K * s)) * Real.exp (K * s) := by gcongr
    _ = H s := by rw [mul_assoc, ← Real.exp_add]; simp

end

theorem flat_bound (m : ℕ) : ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : ℂ → F)
    (_ : ContDiff ℝ ∞ w) (_ : ∀ j < m, iteratedFDeriv ℝ j w 0 = 0),
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖w ζ‖ ≤ C * ‖ζ‖ ^ m := by
  induction m with
  | zero =>
    intro F _ _ w hw _
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
      hw.continuous.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun ζ hζ => ?_⟩
    simpa using Or.inl (hK ζ (by simpa using hζ))
  | succ m ih =>
    intro F _ _ w hw h
    obtain ⟨C, hC, hb⟩ := ih (fderiv ℝ w) (hw.fderiv_right (m := ∞) (by simp)) (by
      intro j hj
      have := h (j + 1) (by omega)
      rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, this, norm_zero])
    refine ⟨C, hC, fun ζ hζ => ?_⟩
    have h0 : w 0 = 0 := by
      have := h 0 (by omega)
      have h1 := congrArg (fun q => q (fun _ => 0)) this
      simpa using h1
    have := (convex_closedBall (0:ℂ) ‖ζ‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := w) (C := C * ‖ζ‖ ^ m) (x := 0) (y := ζ)
      (fun x _ => hw.differentiable (by simp) x)
      (fun x hx => by
        have hx' : ‖x‖ ≤ ‖ζ‖ := by simpa using hx
        refine (hb x (hx'.trans hζ)).trans ?_
        gcongr) (by simp) (by simp)
    rw [h0, sub_zero, sub_zero] at this
    rw [pow_succ, ← mul_assoc]
    exact this

theorem symm_iter (n : ℕ) : ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F)
    (_ : ContDiff ℝ ∞ f) (x : ℂ) (v : Fin n → ℂ) (σ : Equiv.Perm (Fin n)),
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction n with
  | zero => intro F _ _ f hf x v σ; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    rcases n with _ | m
    · intro F _ _ f hf x v σ
      congr 1
      ext i
      have : σ i = i := Fin.ext (by omega)
      simp [this]
    intro F _ _ f hf x v σ
    have hA : ∀ i j : Fin (m + 2), i ≠ 0 → j ≠ 0 → ∀ w : Fin (m + 2) → ℂ,
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap i j) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro i j hi hj w
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
        (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top (m + 1))) x
      have e0 : (w ∘ Equiv.swap i'.succ j'.succ) 0 = w 0 := by
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      have e1 : Fin.tail (w ∘ Equiv.swap i'.succ j'.succ) = Fin.tail w ∘ Equiv.swap i' j' := by
        ext l
        simp only [Fin.tail, Function.comp_apply]
        congr 1
        exact (Fin.succ_injective _).swap_apply i' j' l
      rw [e0, e1]
      rw [← fderiv_continuousMultilinear_apply_const_apply hd,
        ← fderiv_continuousMultilinear_apply_const_apply hd]
      congr 2
      ext y
      exact ih f hf y _ _
    have hB : ∀ i j : Fin (m + 2), i ≠ Fin.last _ → j ≠ Fin.last _ → ∀ w : Fin (m + 2) → ℂ,
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap i j) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro i j hi hj w
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have k1 : ∀ u : Fin (m + 2) → ℂ, iteratedFDeriv ℝ (m + 2) f x u =
          iteratedFDeriv ℝ (m + 1) (fun y => fderiv ℝ f y) x (Fin.init u) (u (Fin.last _)) :=
        fun u => iteratedFDeriv_succ_apply_right u
      rw [k1, k1 w]
      have e0 : (w ∘ Equiv.swap i'.castSucc j'.castSucc) (Fin.last _) = w (Fin.last _) := by
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
      have e1 : Fin.init (w ∘ Equiv.swap i'.castSucc j'.castSucc)
          = Fin.init w ∘ Equiv.swap i' j' := by
        ext l
        simp only [Fin.init, Function.comp_apply]
        congr 1
        exact (Fin.castSucc_injective _).swap_apply i' j' l
      rw [e0, e1, ih (fun y => fderiv ℝ f y) (hf.fderiv_right (m := ∞) (by simp))]
    have hC : ∀ w : Fin (m + 2) → ℂ, iteratedFDeriv ℝ (m + 2) f x
        (w ∘ Equiv.swap 0 (Fin.last _)) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro w
      rcases m with _ | m
      · have hs : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by
          simpa using (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤) :
            ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)))
        rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
        have e0 : (w ∘ Equiv.swap 0 (Fin.last 1)) 0 = w 1 := by simp
        have e1 : (w ∘ Equiv.swap 0 (Fin.last 1)) 1 = w 0 := by
          simp only [Function.comp_apply]
          congr 1
        rw [e0, e1]
        exact hs.eq _ _
      · have h01 : (0 : Fin (m + 3)) ≠ 1 := by simp [Fin.ext_iff]
        have h1l : (1 : Fin (m + 3)) ≠ Fin.last _ := by simp [Fin.ext_iff]
        have h0l : (0 : Fin (m + 3)) ≠ Fin.last _ := by simp [Fin.ext_iff]
        have e : (Equiv.swap 0 (Fin.last (m + 2)) : Equiv.Perm (Fin (m + 3)))
            = Equiv.swap 0 1 * Equiv.swap 1 (Fin.last _) * Equiv.swap 0 1 := by
          rw [Equiv.swap_comm 0 1, Equiv.swap_comm 1 (Fin.last _),
            Equiv.swap_mul_swap_mul_swap h1l.symm h0l.symm]
        have e' : w ∘ Equiv.swap 0 (Fin.last (m + 2)) =
            ((w ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 (Fin.last _)) ∘ Equiv.swap 0 1 := by
          rw [e]; rfl
        rw [e', hB _ _ h0l h1l, hA _ _ h01.symm h0l.symm, hB _ _ h0l h1l]
    have hsw : ∀ i j : Fin (m + 2), ∀ w : Fin (m + 2) → ℂ,
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap i j) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro i j w
      have h0l : (0 : Fin (m + 2)) ≠ Fin.last _ := by simp [Fin.ext_iff]
      by_cases hi0 : i = 0
      · by_cases hjl : j = Fin.last _
        · rw [hi0, hjl, hC]
        · exact hB i j (hi0 ▸ h0l) hjl w
      · by_cases hj0 : j = 0
        · by_cases hil : i = Fin.last _
          · rw [Equiv.swap_comm, hj0, hil, hC]
          · exact hB i j hil (hj0 ▸ h0l) w
        · exact hA i j hi0 hj0 w
    revert v
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · intro v; rfl
    · intro τ i j _ hτ v
      have : v ∘ (Equiv.swap i j * τ : Equiv.Perm _) = (v ∘ Equiv.swap i j) ∘ τ := rfl
      rw [this, hτ, hsw]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the leading homogeneous part -/
noncomputable def lead (v : ℂ → E) (k : ℕ) (ζ : ℂ) : E :=
  ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k v 0 (fun _ => ζ)

theorem lead_smooth (v : ℂ → E) (k : ℕ) : ContDiff ℝ ∞ (lead v k) := by
  unfold lead
  refine ContDiff.const_smul _ ?_
  exact (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => contDiff_id)

theorem lead_hom (v : ℂ → E) (k : ℕ) (r : ℝ) (ζ : ℂ) : lead v k (r • ζ) = r ^ k • lead v k ζ := by
  unfold lead
  have := (iteratedFDeriv ℝ k v 0).map_smul_univ (fun _ => r) (fun _ => ζ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this, smul_comm]

theorem lead_deriv_lt (v : ℂ → E) (k j : ℕ) (hj : j < k) :
    iteratedFDeriv ℝ j (lead v k) 0 = 0 := by
  have h1 := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := j) (2 : ℝ)
    ((lead_smooth v k).of_le (by exact_mod_cast le_top))
  have h2 : (fun x => lead v k ((2:ℝ) • x)) = fun x => ((2:ℝ) ^ k) • lead v k x := by
    ext x; exact lead_hom v k 2 x
  rw [h2] at h1
  have h3 := congrFun h1 0
  rw [iteratedFDeriv_const_smul_apply' ((lead_smooth v k).contDiffAt.of_le
    (by exact_mod_cast le_top))] at h3
  simp only [smul_zero] at h3
  have h4 : ((2:ℝ) ^ k - 2 ^ j) • iteratedFDeriv ℝ j (lead v k) 0 = 0 := by
    rw [sub_smul, h3, sub_self]
  refine (smul_eq_zero.1 h4).resolve_left ?_
  have : (2:ℝ) ^ j < 2 ^ k := pow_lt_pow_right₀ (by norm_num) hj
  linarith

theorem lead_deriv_eq {v : ℂ → E} (hv : ContDiff ℝ ∞ v) (k : ℕ) :
    iteratedFDeriv ℝ k (lead v k) 0 = iteratedFDeriv ℝ k v 0 := by
  have hs : ContDiff ℝ k (fun ζ : ℂ => iteratedFDeriv ℝ k v 0 (fun _ => ζ)) :=
    (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => contDiff_id)
  have h1 : iteratedFDeriv ℝ k (lead v k) 0 = ((k.factorial : ℝ)⁻¹) •
      iteratedFDeriv ℝ k (fun ζ : ℂ => iteratedFDeriv ℝ k v 0 (fun _ => ζ)) 0 :=
    iteratedFDeriv_const_smul_apply' hs.contDiffAt
  rw [h1]
  ext x
  simp only [smul_apply]
  rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  have h2 : ∀ σ : Equiv.Perm (Fin k), iteratedFDeriv ℝ k v 0 (fun i => x (σ i))
      = iteratedFDeriv ℝ k v 0 x := fun σ =>
    symm_iter k v hv 0 x σ
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Taylor expansion with leading term `lead v k`. -/
theorem taylor_lead {v : ℂ → E} (hv : ContDiff ℝ ∞ v) (k : ℕ)
    (h : ∀ j < k, iteratedFDeriv ℝ j v 0 = 0) :
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖v ζ - lead v k ζ‖ ≤ C * ‖ζ‖ ^ (k + 1) ∧
      ‖fderiv ℝ v ζ - fderiv ℝ (lead v k) ζ‖ ≤ C * ‖ζ‖ ^ k := by
  have hw : ContDiff ℝ ∞ (fun ζ => v ζ - lead v k ζ) := hv.sub (lead_smooth v k)
  have hz : ∀ j < k + 1, iteratedFDeriv ℝ j (fun ζ => v ζ - lead v k ζ) 0 = 0 := by
    intro j hj
    have e : iteratedFDeriv ℝ j (fun ζ => v ζ - lead v k ζ) 0
        = iteratedFDeriv ℝ j v 0 - iteratedFDeriv ℝ j (lead v k) 0 :=
      iteratedFDeriv_sub_apply (hv.contDiffAt.of_le (by exact_mod_cast le_top))
        ((lead_smooth v k).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
    · rw [h j h', lead_deriv_lt v k j h', sub_zero]
    · rw [lead_deriv_eq hv, sub_self]
  obtain ⟨C₁, hC₁, h₁⟩ := flat_bound (k + 1) _ hw hz
  obtain ⟨C₂, hC₂, h₂⟩ := flat_bound k (fderiv ℝ (fun ζ => v ζ - lead v k ζ))
    (hw.fderiv_right (m := ∞) (by simp)) (by
      intro j hj
      rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, hz (j + 1) (by omega), norm_zero])
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun ζ hζ => ⟨?_, ?_⟩⟩
  · refine (h₁ ζ hζ).trans ?_
    gcongr
    exact le_max_left _ _
  · have := h₂ ζ hζ
    rw [fderiv_fun_sub (hv.differentiable (by simp) _)
      ((lead_smooth v k).differentiable (by simp) _)] at this
    refine this.trans ?_
    gcongr
    exact le_max_right _ _

theorem lead_euler (v : ℂ → E) (k : ℕ) (ζ : ℂ) :
    fderiv ℝ (lead v k) ζ ζ = (k : ℝ) • lead v k ζ := by
  have h1 : HasDerivAt (fun r : ℝ => lead v k (r • ζ)) (fderiv ℝ (lead v k) ζ ζ) 1 := by
    have h0 : HasDerivAt (fun r : ℝ => r • ζ) ζ 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const ζ
    have hf : HasFDerivAt (lead v k) (fderiv ℝ (lead v k) ζ) ((1:ℝ) • ζ) := by
      rw [one_smul]
      exact ((lead_smooth v k).differentiable (by simp) ζ).hasFDerivAt
    exact hf.comp_hasDerivAt 1 h0
  have h2 : HasDerivAt (fun r : ℝ => lead v k (r • ζ)) ((k : ℝ) • lead v k ζ) 1 := by
    have : (fun r : ℝ => lead v k (r • ζ)) = fun r => r ^ k • lead v k ζ := by
      ext r; exact lead_hom v k r ζ
    rw [this]
    simpa using (hasDerivAt_pow k (1:ℝ)).smul_const (lead v k ζ)
  exact h1.unique h2

theorem lead_fderiv_hom (v : ℂ → E) (k : ℕ) (r : ℝ) (hr : 0 < r) (ζ η : ℂ) :
    fderiv ℝ (lead v (k + 1)) (r • ζ) η = r ^ k • fderiv ℝ (lead v (k + 1)) ζ η := by
  have h1 : HasFDerivAt (fun ζ => lead v (k + 1) (r • ζ))
      ((fderiv ℝ (lead v (k + 1)) (r • ζ)).comp (r • ContinuousLinearMap.id ℝ ℂ)) ζ :=
    (((lead_smooth v (k + 1)).differentiable (by simp) (r • ζ)).hasFDerivAt).comp ζ
      ((hasFDerivAt_id ζ).const_smul r)
  have h2 : HasFDerivAt (fun ζ => lead v (k + 1) (r • ζ))
      (r ^ (k + 1) • fderiv ℝ (lead v (k + 1)) ζ) ζ := by
    have : (fun ζ => lead v (k + 1) (r • ζ)) = fun ζ => r ^ (k + 1) • lead v (k + 1) ζ := by
      ext x; exact lead_hom v (k + 1) r x
    rw [this]
    exact (((lead_smooth v (k + 1)).differentiable (by simp) ζ).hasFDerivAt).const_smul _
  have h3 := congrArg (fun L => L η) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul] at h3
  have h4 : r • fderiv ℝ (lead v (k + 1)) (r • ζ) η
      = r • (r ^ k • fderiv ℝ (lead v (k + 1)) ζ η) := by
    rw [h3, smul_smul, pow_succ, mul_comm]
  exact smul_right_injective E hr.ne' h4

variable (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] E)

theorem leading [FiniteDimensional ℝ E]
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y, B (J x) y = - B x (J y))
    {v : ℂ → E} (hv : ContDiff ℝ ∞ v) (hv0 : v 0 = 0) {r₀ C : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C)
    (hCR : ∀ ζ, ‖ζ‖ < r₀ → ∀ η, ‖fderiv ℝ v ζ (Complex.I * η) - J (fderiv ℝ v ζ η)‖
      ≤ C * ‖v ζ‖ * ‖η‖)
    (hfin : ∃ m, iteratedFDeriv ℝ m v 0 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c > 0, ∃ C₁, 0 ≤ C₁ ∧ ∃ C₂ > 0, ∃ r > 0, ∀ ζ : ℂ, ‖ζ‖ < r →
      c * ‖ζ‖ ^ k ≤ ‖v ζ‖ ∧ ‖fderiv ℝ v ζ ζ - (k : ℝ) • v ζ‖ ≤ C₁ * ‖ζ‖ * ‖v ζ‖ ∧
      ‖v ζ‖ ≤ C₂ * ‖ζ‖ ^ k := by
  classical
  set k := Nat.find hfin with hkdef
  have hk : iteratedFDeriv ℝ k v 0 ≠ 0 := Nat.find_spec hfin
  have hlt : ∀ j < k, iteratedFDeriv ℝ j v 0 = 0 := fun j hj => by
    by_contra h; exact Nat.find_min hfin hj h
  have hk1 : 1 ≤ k := by
    by_contra h
    have h0 : k = 0 := by omega
    apply hk
    rw [h0]
    ext x
    simp [hv0]
  obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C₂, hC₂, hT⟩ := taylor_lead hv k hlt
  -- bound of `v` and of the leading part
  obtain ⟨C₃, hC₃, hvb⟩ := flat_bound k v hv hlt
  -- the leading part is holomorphic
  have hPhol : ∀ ζ η, fderiv ℝ (lead v k) ζ (Complex.I * η) = J (fderiv ℝ (lead v k) ζ η) := by
    intro ζ η
    rw [← sub_eq_zero]
    set R := fderiv ℝ (lead v k) ζ (Complex.I * η) - J (fderiv ℝ (lead v k) ζ η) with hR
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (C * C₃ * ‖η‖ + C₂ * ‖η‖ + ‖J‖ * C₂ * ‖η‖) * ‖ζ‖ ^ k := ⟨_, rfl⟩
    have key : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖R‖ ≤ r * Q := by
      have e1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r * ‖ζ‖ < min r₀ 1 := by
        have : Tendsto (fun r : ℝ => r * ‖ζ‖) (𝓝[>] 0) (𝓝 (0 * ‖ζ‖)) :=
          ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul] at this
        exact this.eventually_lt_const (lt_min hr₀ one_pos)
      filter_upwards [e1, self_mem_nhdsWithin] with r hr hr0
      have hr0 : 0 < r := hr0
      have hn1 : ‖r • ζ‖ = r * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hr0.le]
      have hle1 : ‖r • ζ‖ ≤ 1 := by rw [hn1]; exact (hr.trans_le (min_le_right _ _)).le
      have hltr : ‖r • ζ‖ < r₀ := by rw [hn1]; exact hr.trans_le (min_le_left _ _)
      have e2 : r ^ n • R = fderiv ℝ (lead v k) (r • ζ) (Complex.I * η)
          - J (fderiv ℝ (lead v k) (r • ζ) η) := by
        rw [hR, hn, lead_fderiv_hom _ _ _ hr0, lead_fderiv_hom _ _ _ hr0, smul_sub, map_smul]
      have a1 := hCR _ hltr η
      have a2 := (hT _ hle1).2
      have a3 : ‖(fderiv ℝ v (r • ζ) - fderiv ℝ (lead v k) (r • ζ)) (Complex.I * η)‖
          ≤ C₂ * ‖r • ζ‖ ^ k * ‖η‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        gcongr
      have a4 : ‖J ((fderiv ℝ v (r • ζ) - fderiv ℝ (lead v k) (r • ζ)) η)‖
          ≤ ‖J‖ * (C₂ * ‖r • ζ‖ ^ k * ‖η‖) := by
        refine (J.le_opNorm _).trans ?_
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
      have a5 := hvb _ hle1
      have e3 : r ^ n • R = (fderiv ℝ v (r • ζ) (Complex.I * η) - J (fderiv ℝ v (r • ζ) η))
          - (fderiv ℝ v (r • ζ) - fderiv ℝ (lead v k) (r • ζ)) (Complex.I * η)
          + J ((fderiv ℝ v (r • ζ) - fderiv ℝ (lead v k) (r • ζ)) η) := by
        rw [e2]
        simp only [sub_apply, map_sub]
        abel
      have e4 : r ^ n * ‖R‖ ≤ r ^ n * (r * Q) := by
        calc r ^ n * ‖R‖ = ‖r ^ n • R‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ C * ‖v (r • ζ)‖ * ‖η‖ + C₂ * ‖r • ζ‖ ^ k * ‖η‖ + ‖J‖ * (C₂ * ‖r • ζ‖ ^ k * ‖η‖) := by
              rw [e3]
              refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
                (add_le_add a1 a3)) a4)
          _ ≤ C * (C₃ * ‖r • ζ‖ ^ k) * ‖η‖ + C₂ * ‖r • ζ‖ ^ k * ‖η‖
                + ‖J‖ * (C₂ * ‖r • ζ‖ ^ k * ‖η‖) := by gcongr
          _ = r ^ n * (r * Q) := by
              rw [hn1, hQ, mul_pow, show r ^ k = r ^ n * r by rw [hn, pow_succ]]
              ring
      exact le_of_mul_le_mul_left e4 (by positivity)
    have hlim : Tendsto (fun r : ℝ => r * Q) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => r * Q) (𝓝[>] 0) (𝓝 (0 * Q)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto hlim key)
  -- the leading part has no zero except the origin
  have hPne : ∀ ζ, ζ ≠ 0 → lead v k ζ ≠ 0 := by
    intro ζ hζ h0
    apply hk
    rw [← lead_deriv_eq hv]
    have hall : ∀ ξ, lead v k ξ = 0 := by
      intro ξ
      have hY : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => lead v k (Complex.exp (θ * Complex.I) * ζ))
          ((k : ℝ) • J (lead v k (Complex.exp (θ * Complex.I) * ζ))) θ := by
        intro θ
        have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I) * ζ)
            (Complex.I * (Complex.exp (θ * Complex.I) * ζ)) θ := by
          have := (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp).mul_const ζ
          exact HasDerivAt.congr_deriv this (by simp; ring)
        have h2 := (((lead_smooth v k).differentiable (by simp)
          (Complex.exp (θ * Complex.I) * ζ)).hasFDerivAt).comp_hasDerivAt θ h1
        rw [hPhol, lead_euler, map_smul] at h2
        exact h2
      have hconst : ∀ θ : ℝ, B (lead v k (Complex.exp (θ * Complex.I) * ζ))
          (lead v k (Complex.exp (θ * Complex.I) * ζ)) = 0 := by
        have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => B (lead v k (Complex.exp (θ * Complex.I) * ζ))
            (lead v k (Complex.exp (θ * Complex.I) * ζ))) 0 θ := by
          intro θ
          refine (show HasDerivAt (fun θ : ℝ => B (lead v k (Complex.exp (θ * Complex.I) * ζ))
            (lead v k (Complex.exp (θ * Complex.I) * ζ))) _ θ from
            (B.hasFDerivAt.comp_hasDerivAt θ (hY θ)).clm_apply (hY θ)).congr_deriv ?_
          simp only [Function.comp_def, map_smul, smul_apply, smul_eq_mul]
          rw [hskew]
          ring
        intro θ
        have := is_const_of_deriv_eq_zero (fun θ => (hd θ).differentiableAt)
          (fun θ => (hd θ).deriv) θ 0
        rw [this]
        simp [h0]
      have hz : ∀ θ : ℝ, lead v k (Complex.exp (θ * Complex.I) * ζ) = 0 := fun θ => by
        by_contra h
        exact (hpos _ h).ne' (hconst θ)
      have e : ξ = (‖ξ / ζ‖ : ℝ) • (Complex.exp ((ξ / ζ).arg * Complex.I) * ζ) := by
        rw [Complex.real_smul, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hζ]
      rw [e, lead_hom, hz, smul_zero]
    have : lead v k = fun _ => 0 := funext hall
    rw [this]
    simp
  obtain ⟨c₀, hc₀, hPlow⟩ : ∃ c₀ > 0, ∀ ζ, c₀ * ‖ζ‖ ^ k ≤ ‖lead v k ζ‖ := by
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one)
      ((lead_smooth v k).continuous.norm.continuousOn)
    have hu1 : ‖u‖ = 1 := by simpa using hu
    refine ⟨‖lead v k u‖, norm_pos_iff.2 (hPne u (by rintro rfl; simp at hu1)), fun ζ => ?_⟩
    by_cases hζ : ζ = 0
    · simp [hζ, show k ≠ 0 by omega]
    · have hζ' : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
      have h1 : lead v k ζ = ‖ζ‖ ^ k • lead v k (‖ζ‖⁻¹ • ζ) := by
        rw [← lead_hom, smul_smul, mul_inv_cancel₀ hζ'.ne', one_smul]
      have h2 : ‖lead v k u‖ ≤ ‖lead v k (‖ζ‖⁻¹ • ζ)‖ := by
        apply hmin
        simp [norm_smul, hζ'.ne']
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      gcongr
  have hCk : 0 ≤ C₂ + k * C₂ := by positivity
  refine ⟨k, hk1, c₀ / 2, by positivity, (C₂ + k * C₂) * (2 / c₀), by positivity,
    C₃ + 1, by positivity, min 1 (c₀ / (2 * (C₂ + 1))), by positivity, fun ζ hζ => ?_⟩
  have h1 : ‖ζ‖ ≤ 1 := (hζ.trans_le (min_le_left _ _)).le
  have h2 : ‖ζ‖ * (2 * (C₂ + 1)) < c₀ := by
    have := hζ.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  obtain ⟨t1, t2⟩ := hT ζ h1
  have low : c₀ / 2 * ‖ζ‖ ^ k ≤ ‖v ζ‖ := by
    have h3 := hPlow ζ
    have h4 : ‖lead v k ζ‖ ≤ ‖v ζ‖ + ‖v ζ - lead v k ζ‖ := by
      have := norm_sub_le (v ζ) (v ζ - lead v k ζ)
      simpa using this
    have h5 : C₂ * ‖ζ‖ ^ (k + 1) ≤ c₀ / 2 * ‖ζ‖ ^ k := by
      rw [pow_succ]
      have : 0 ≤ ‖ζ‖ ^ k := by positivity
      have h6 : C₂ * ‖ζ‖ ≤ c₀ / 2 := by nlinarith [norm_nonneg ζ]
      nlinarith
    linarith
  refine ⟨low, ?_, (hvb ζ h1).trans (by gcongr; linarith)⟩
  have e : fderiv ℝ v ζ ζ - (k : ℝ) • v ζ = (fderiv ℝ v ζ - fderiv ℝ (lead v k) ζ) ζ
      - (k : ℝ) • (v ζ - lead v k ζ) := by
    rw [sub_apply, lead_euler, smul_sub]
    abel
  have a1 : ‖(fderiv ℝ v ζ - fderiv ℝ (lead v k) ζ) ζ‖ ≤ C₂ * ‖ζ‖ ^ k * ‖ζ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have a2 : ‖(k : ℝ) • (v ζ - lead v k ζ)‖ ≤ k * (C₂ * ‖ζ‖ ^ (k + 1)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
  rw [e]
  calc _ ≤ C₂ * ‖ζ‖ ^ k * ‖ζ‖ + k * (C₂ * ‖ζ‖ ^ (k + 1)) :=
        (norm_sub_le _ _).trans (add_le_add a1 a2)
    _ = (C₂ + k * C₂) * (2 / c₀) * ‖ζ‖ * (c₀ / 2 * ‖ζ‖ ^ k) := by field_simp; ring
    _ ≤ _ := by gcongr

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem form_lower [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) : ∃ β > 0, ∀ x, β * ‖x‖ ^ 2 ≤ B x x := by
  by_cases hE : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hE
      (f := fun x => B x x) (B.continuous.clm_apply continuous_id).continuousOn
    have hu1 : ‖u‖ = 1 := by simpa using hu
    refine ⟨B u u, hpos u (by rintro rfl; simp at hu1), fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 : B u u ≤ B (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) := hmin (by simp [norm_smul, hx'.ne'])
      simp only [map_smul, smul_apply, smul_eq_mul] at h1
      calc B u u * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * B x x) * ‖x‖ ^ 2 := by gcongr
        _ = B x x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      exact hE ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx'.ne']⟩
    simp [hx]

theorem asymp [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] E)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y, B (J x) y = - B x (J y)) (hJ : ∀ x, J (J x) = -x)
    {v : ℂ → E} (hv : ContDiff ℝ ∞ v) (hv0 : v 0 = 0) {r₀ C : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C)
    (hne : ∀ ζ, 0 < ‖ζ‖ → ‖ζ‖ < r₀ → v ζ ≠ 0)
    (hCR : ∀ ζ, ‖ζ‖ < r₀ → ∀ η, ‖fderiv ℝ v ζ (Complex.I * η) - J (fderiv ℝ v ζ η)‖
      ≤ C * ‖v ζ‖ * ‖η‖) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c > 0, ∃ C₁, 0 ≤ C₁ ∧ ∃ C₂ > 0, ∃ r > 0, ∀ ζ : ℂ, ‖ζ‖ < r →
      c * ‖ζ‖ ^ k ≤ ‖v ζ‖ ∧ ‖fderiv ℝ v ζ ζ - (k : ℝ) • v ζ‖ ≤ C₁ * ‖ζ‖ * ‖v ζ‖ ∧
      ‖v ζ‖ ≤ C₂ * ‖ζ‖ ^ k := by
  refine leading B J hsymm hpos hskew hv hv0 hr₀ hC hCR ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨β, hβ, hB⟩ := form_lower B hpos
  -- the quadratic form of the equation
  have hq : ∀ ζ, ‖ζ‖ < r₀ → B (rad v ζ + J (ang v ζ)) (rad v ζ + J (ang v ζ))
      ≤ (Real.sqrt (‖B‖ / β) * (‖J‖ * C) * ‖ζ‖) ^ 2 * B (v ζ) (v ζ) := by
    intro ζ hζ
    have e : rad v ζ + J (ang v ζ) = J (fderiv ℝ v ζ (Complex.I * ζ) - J (fderiv ℝ v ζ ζ)) := by
      rw [map_sub, hJ, sub_neg_eq_add, add_comm]
      rfl
    have h1 : ‖rad v ζ + J (ang v ζ)‖ ≤ ‖J‖ * (C * ‖v ζ‖ * ‖ζ‖) := by
      rw [e]
      exact (J.le_opNorm _).trans (by gcongr; exact hCR ζ hζ ζ)
    have h2 := hB (v ζ)
    calc B (rad v ζ + J (ang v ζ)) (rad v ζ + J (ang v ζ))
        ≤ ‖B‖ * ‖rad v ζ + J (ang v ζ)‖ * ‖rad v ζ + J (ang v ζ)‖ :=
          (le_abs_self _).trans (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * (‖J‖ * (C * ‖v ζ‖ * ‖ζ‖)) * (‖J‖ * (C * ‖v ζ‖ * ‖ζ‖)) := by gcongr
      _ = (‖B‖ / β) * (‖J‖ * C * ‖ζ‖) ^ 2 * (β * ‖v ζ‖ ^ 2) := by field_simp
      _ ≤ (‖B‖ / β) * (‖J‖ * C * ‖ζ‖) ^ 2 * B (v ζ) (v ζ) := by gcongr
      _ = _ := by
          rw [mul_assoc (Real.sqrt _), mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  obtain ⟨c, hc, K, s₀, hlow⟩ := frequency B J hsymm hpos hskew hJ hv hr₀ (by positivity) hne hq
  -- compare with vanishing to high order
  obtain ⟨m, hm⟩ := exists_nat_gt (K + 1)
  obtain ⟨A, hA, hflat⟩ := flat_bound m v hv (fun j _ => hcon j)
  have hup : ∀ s ≤ 0, ∫ θ in (0:ℝ)..(2 * Real.pi), B (v (pol s θ)) (v (pol s θ))
      ≤ (‖B‖ * A * A * (2 * Real.pi)) * Real.exp (2 * m * s) := by
    intro s hs
    have h1 : ∀ θ ∈ uIoc (0:ℝ) (2 * Real.pi), ‖B (v (pol s θ)) (v (pol s θ))‖
        ≤ ‖B‖ * (A * Real.exp s ^ m) * (A * Real.exp s ^ m) := by
      intro θ _
      have hle : ‖pol s θ‖ ≤ 1 := by rw [norm_pol]; exact Real.exp_le_one_iff.2 hs
      have h2 := hflat _ hle
      rw [norm_pol] at h2
      exact (B.le_opNorm₂ _ _).trans (by gcongr)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    refine ((le_abs_self _).trans h2).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos (by positivity), ← Real.exp_nat_mul]
    rw [show 2 * (m:ℝ) * s = m * s + m * s by ring, Real.exp_add]
    ring
  set A' := ‖B‖ * A * A * (2 * Real.pi) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  have hlim : Tendsto (fun s : ℝ => A' * Real.exp s) atBot (𝓝 (A' * 0)) :=
    Real.tendsto_exp_atBot.const_mul _
  rw [mul_zero] at hlim
  obtain ⟨s, h1, h2, h3⟩ := ((hlim.eventually_lt_const hc).and
    ((eventually_le_atBot s₀).and (eventually_le_atBot 0))).exists
  have h4 := (hlow s h2).trans (hup s h3)
  have h5 : Real.exp (2 * m * s) ≤ Real.exp s * Real.exp (K * s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have h6 : c * Real.exp (K * s) ≤ A' * Real.exp s * Real.exp (K * s) :=
    h4.trans ((mul_le_mul_of_nonneg_left h5 hA'0).trans_eq (by ring))
  have h7 := le_of_mul_le_mul_right h6 (Real.exp_pos _)
  linarith

theorem unif {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {P : ℕ → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ q : ℕ × X in atTop ×ˢ 𝓝 x, P q.1 q.2) :
    ∀ᶠ ν in atTop, ∀ x ∈ K, P ν x := by
  refine hK.induction_on (p := fun s => ∀ᶠ ν in atTop, ∀ x ∈ s, P ν x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ x hx => absurd hx (notMem_empty x)
  · intro s t hst ht
    filter_upwards [ht] with ν hν x hx using hν x (hst hx)
  · intro s t hs ht
    filter_upwards [hs, ht] with ν h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  · intro x hx
    obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h x hx)
    refine ⟨{y | pb y}, mem_nhdsWithin_of_mem_nhds hb, ?_⟩
    filter_upwards [ha] with ν hν y hy using hab hν hy

/-- Radial monotonicity passes to a sequence converging with first derivatives. -/
theorem seq_mono {D : E → ℝ≥0∞} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hD : ∀ x y : E, ‖y‖ < r → ∀ t ∈ Icc (0:ℝ) 1, ‖x - t • y‖ ≤ η * (1 - t) * ‖y‖ → D x ≤ D y)
    {v₀ : ℂ → E} {k : ℕ} (hk : 1 ≤ k) {c C₁ C₂ r₁ : ℝ} (hc : 0 < c) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (hr₁ : 0 < r₁)
    (h : ∀ ζ : ℂ, ‖ζ‖ < r₁ → c * ‖ζ‖ ^ k ≤ ‖v₀ ζ‖ ∧
      ‖fderiv ℝ v₀ ζ ζ - (k : ℝ) • v₀ ζ‖ ≤ C₁ * ‖ζ‖ * ‖v₀ ζ‖ ∧ ‖v₀ ζ‖ ≤ C₂ * ‖ζ‖ ^ k) :
    ∃ R₁ > 0, ∀ R ≤ R₁, ∀ v : ℕ → ℂ → E,
      (∀ ζ : ℂ, 0 < ‖ζ‖ → ‖ζ‖ ≤ R →
        Tendsto (fun q : ℕ × ℂ => v q.1 q.2) (atTop ×ˢ 𝓝 ζ) (𝓝 (v₀ ζ)) ∧
        Tendsto (fun q : ℕ × ℂ => fderiv ℝ (v q.1) q.2) (atTop ×ˢ 𝓝 ζ) (𝓝 (fderiv ℝ v₀ ζ))) →
      ∀ δ > 0, ∀ᶠ ν in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∀ s ∈ Ioc (0:ℝ) 1, δ ≤ s * ‖ζ‖ →
        D (v ν (s • ζ)) ≤ D (v ν ζ) := by
  -- constants
  set A := 4 * C₂ / c with hA
  have hA0 : 0 < A := by positivity
  set η' := min 1 (η / A) with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'A : η' * A ≤ η := by
    have : η' ≤ η / A := min_le_right _ _
    rwa [le_div_iff₀ hA0] at this
  refine ⟨min (min (r₁ / 2) 1) (min (η' / (2 * (C₁ + 1))) (r / (2 * C₂))), by positivity, ?_⟩
  intro R hR v hv δ hδ
  have R1 : R ≤ r₁ / 2 := hR.trans ((min_le_left _ _).trans (min_le_left _ _))
  have R2 : R ≤ 1 := hR.trans ((min_le_left _ _).trans (min_le_right _ _))
  have R3 : R ≤ η' / (2 * (C₁ + 1)) := hR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have R4 : R ≤ r / (2 * C₂) := hR.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at R3 R4
  have hK : IsCompact {ζ : ℂ | δ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
    refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset ?_ fun ζ hζ => by simpa using hζ.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hgood : ∀ᶠ ν in atTop, ∀ ζ ∈ {ζ : ℂ | δ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R},
      ‖fderiv ℝ (v ν) ζ ζ - (k : ℝ) • v ν ζ‖ < η' * ‖v ν ζ‖ ∧
      ‖v ν ζ‖ < 2 * C₂ * ‖ζ‖ ^ k ∧ c / 2 * ‖ζ‖ ^ k < ‖v ν ζ‖ ∧ ‖v ν ζ‖ < r := by
    refine unif hK fun ζ hζ => ?_
    have hζ0 : 0 < ‖ζ‖ := hδ.trans_le hζ.1
    have hζR : ‖ζ‖ ≤ R := hζ.2
    obtain ⟨a1, a2, a3⟩ := h ζ (by linarith)
    obtain ⟨t1, t2⟩ := hv ζ hζ0 hζR
    have t3 : Tendsto (fun q : ℕ × ℂ => q.2) (atTop ×ˢ 𝓝 ζ) (𝓝 ζ) := tendsto_snd
    have hpk : 0 < ‖ζ‖ ^ k := by positivity
    have hv0 : 0 < ‖v₀ ζ‖ := lt_of_lt_of_le (by positivity) a1
    have t4 : Tendsto (fun q : ℕ × ℂ => fderiv ℝ (v q.1) q.2 q.2) (atTop ×ˢ 𝓝 ζ)
        (𝓝 (fderiv ℝ v₀ ζ ζ)) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto (fderiv ℝ v₀ ζ, ζ)).comp
        (t2.prodMk_nhds t3)
    have e1 := (t4.sub (t1.const_smul (k:ℝ))).norm
    have e2 := (t1.norm.const_mul η')
    have e3 := (t3.norm.pow k).const_mul (2 * C₂)
    have e4 := (t3.norm.pow k).const_mul (c / 2)
    have l1 : ‖fderiv ℝ v₀ ζ ζ - (k : ℝ) • v₀ ζ‖ < η' * ‖v₀ ζ‖ := by
      refine a2.trans_lt ?_
      gcongr
      nlinarith
    have l2 : ‖v₀ ζ‖ < 2 * C₂ * ‖ζ‖ ^ k := by nlinarith [mul_pos hC₂ hpk]
    have l3 : c / 2 * ‖ζ‖ ^ k < ‖v₀ ζ‖ := by nlinarith [mul_pos hc hpk]
    have l4 : ‖v₀ ζ‖ < r := by
      have : ‖ζ‖ ^ k ≤ ‖ζ‖ := by
        calc ‖ζ‖ ^ k ≤ ‖ζ‖ ^ 1 := pow_le_pow_of_le_one hζ0.le (by linarith) hk
          _ = ‖ζ‖ := pow_one _
      nlinarith
    exact (e1.eventually_lt e2 l1).and ((t1.norm.eventually_lt e3 l2).and
      ((e4.eventually_lt t1.norm l3).and (t1.norm.eventually_lt_const l4)))
  filter_upwards [hgood] with ν hν ζ hζR s hs hsδ
  have hs0 : 0 < s := hs.1
  have hnn : ∀ ρ : ℝ, 0 ≤ ρ → ‖ρ • ζ‖ = ρ * ‖ζ‖ := fun ρ hρ => by
    rw [norm_smul, Real.norm_of_nonneg hρ]
  have hin : ∀ ρ ∈ Icc s 1, ρ • ζ ∈ {ζ : ℂ | δ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := hs0.le.trans hρ.1
    show δ ≤ ‖ρ • ζ‖ ∧ ‖ρ • ζ‖ ≤ R
    rw [hnn ρ hρ0]
    constructor
    · exact hsδ.trans (by gcongr; exact hρ.1)
    · calc ρ * ‖ζ‖ ≤ 1 * ‖ζ‖ := by gcongr; exact hρ.2
        _ ≤ R := by rwa [one_mul]
  have h1 := hν ζ (by simpa using hin 1 ⟨hs.2, le_rfl⟩)
  have hvζ : 0 < ‖v ν ζ‖ := lt_of_le_of_lt (by positivity) h1.2.2.1
  -- the rescaled path
  have hder : ∀ ρ ∈ Icc s 1, HasDerivWithinAt (fun ρ : ℝ => (ρ ^ k)⁻¹ • v ν (ρ • ζ))
      ((ρ ^ (k + 1))⁻¹ • (fderiv ℝ (v ν) (ρ • ζ) (ρ • ζ) - (k:ℝ) • v ν (ρ • ζ))) (Icc s 1) ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hs0.trans_le hρ.1
    have g := hν _ (hin ρ hρ)
    have hvρ : 0 < ‖v ν (ρ • ζ)‖ := lt_of_le_of_lt (by positivity) g.2.2.1
    have hdiff : DifferentiableAt ℝ (v ν) (ρ • ζ) := by
      by_contra hnd
      have g1 := g.1
      rw [fderiv_zero_of_not_differentiableAt hnd] at g1
      simp only [zero_apply, zero_sub, norm_neg, norm_smul,
        Real.norm_natCast] at g1
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h1' : η' ≤ 1 := min_le_left _ _
      nlinarith
    have d1 : HasDerivAt (fun ρ : ℝ => ρ • ζ) ζ ρ := by
      simpa using (hasDerivAt_id ρ).smul_const ζ
    have d2 := hdiff.hasFDerivAt.comp_hasDerivAt ρ d1
    have d3 : HasDerivAt (fun ρ : ℝ => (ρ ^ k)⁻¹) (-(k * ρ ^ (k - 1)) / (ρ ^ k) ^ 2) ρ :=
      (hasDerivAt_pow k ρ).inv (by positivity)
    have d4 := (d3.smul d2).hasDerivWithinAt (s := Icc s 1)
    refine d4.congr_deriv ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Function.comp_apply, map_smul, smul_sub, smul_smul, Nat.add_sub_cancel]
    rw [add_comm, ← sub_eq_zero]
    have e5 : ((ρ ^ (j + 1 + 1))⁻¹ * ρ : ℝ) = (ρ ^ (j + 1))⁻¹ := by field_simp; ring
    have e6 : (-(((j + 1 : ℕ) : ℝ) * ρ ^ j) / (ρ ^ (j + 1)) ^ 2 : ℝ)
        = - ((ρ ^ (j + 1 + 1))⁻¹ * ((j + 1 : ℕ) : ℝ)) := by field_simp; ring
    rw [e5, e6]
    module
  have hbound : ∀ ρ ∈ Icc s 1,
      ‖(ρ ^ (k + 1))⁻¹ • (fderiv ℝ (v ν) (ρ • ζ) (ρ • ζ) - (k:ℝ) • v ν (ρ • ζ))‖
        ≤ η' * A * s⁻¹ * ‖v ν ζ‖ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hs0.trans_le hρ.1
    have g := hν _ (hin ρ hρ)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have b1 : ‖v ν (ρ • ζ)‖ ≤ A * ρ ^ k * ‖v ν ζ‖ := by
      calc ‖v ν (ρ • ζ)‖ ≤ 2 * C₂ * ‖ρ • ζ‖ ^ k := g.2.1.le
        _ = A * ρ ^ k * (c / 2 * ‖ζ‖ ^ k) := by
            rw [hnn ρ hρ0.le, hA, mul_pow]; field_simp; ring
        _ ≤ _ := by gcongr; exact h1.2.2.1.le
    calc _ ≤ (ρ ^ (k + 1))⁻¹ * (η' * (A * ρ ^ k * ‖v ν ζ‖)) := by
          gcongr
          exact g.1.le.trans (by gcongr)
      _ = η' * A * ρ⁻¹ * ‖v ν ζ‖ := by field_simp; ring
      _ ≤ _ := by gcongr; exact hρ.1
  have hmv := (convex_Icc s 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (right_mem_Icc.2 hs.2) (left_mem_Icc.2 hs.2)
  simp only [one_pow, inv_one, one_smul] at hmv
  have hsk1 : s ^ k ≤ s := by
    calc s ^ k ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs.2 hk
      _ = s := pow_one _
  have hsk0 : 0 < s ^ k := by positivity
  refine hD _ _ h1.2.2.2 (s ^ k) ⟨hsk0.le, hsk1.trans hs.2⟩ ?_
  have e : v ν (s • ζ) - s ^ k • v ν ζ = s ^ k • ((s ^ k)⁻¹ • v ν (s • ζ) - v ν ζ) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hsk0.ne', one_smul]
  have h1s : 0 ≤ 1 - s := by linarith [hs.2]
  rw [e, norm_smul, Real.norm_of_nonneg hsk0.le]
  calc _ ≤ s * (η' * A * s⁻¹ * ‖v ν ζ‖ * ‖s - 1‖) := by gcongr
    _ = η' * A * (1 - s) * ‖v ν ζ‖ := by
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h1s]; field_simp
    _ ≤ η * (1 - s ^ k) * ‖v ν ζ‖ := by gcongr

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- frame of the tangent bundle given by the chart at `p` -/
noncomputable def Tc (p x : M) : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x

/-- coordinates of tangent vectors given by the chart at `p` -/
noncomputable def Sc (p x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ x

theorem Tc_eq (p x : M) (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    (Tc p x : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p x) := by
  unfold Tc
  rw [TangentBundle.symmL_trivializationAt (by simpa using hx)]
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rfl

theorem Sc_eq (p x : M) (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    (Sc p x : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x := by
  unfold Sc
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hx)]

theorem Sc_Tc (p x : M) (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) (v : E) :
    Sc p x (Tc p x v) = v := by
  unfold Sc Tc
  exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt_symmL
    (by simpa using hx) v

theorem Tc_Sc (p x : M) (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) (v : TangentSpace 𝓘(ℝ, E) x) :
    Tc p x (Sc p x v) = v := by
  unfold Sc Tc
  exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL_continuousLinearMapAt
    (by simpa using hx) v

theorem Tc_self (p : M) (v : E) : Tc p p v = v := by
  unfold Tc
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source E p)]
  exact (tangentBundleCore 𝓘(ℝ, E) M).coordChange_self (achart E p) p (mem_chart_source E p) v

theorem Sc_self (p : M) (v : E) : Sc p p v = v := by
  have h := Sc_Tc p p (mem_extChartAt_source (I := 𝓘(ℝ, E)) p) v
  rwa [Tc_self] at h

theorem chart_nhds (p : M) : (extChartAt 𝓘(ℝ, E) p).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) p p) :=
  extChartAt_target_mem_nhds p

theorem symm_cont (p : M) :
    ContinuousAt (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p) :=
  continuousAt_extChartAt_symm p

theorem Tc_section_smooth (p : M) (v₀ : E) :
    ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : E × E => (⟨(extChartAt 𝓘(ℝ, E) p).symm q.1,
        Tc p ((extChartAt 𝓘(ℝ, E) p).symm q.1) q.2⟩ : TangentBundle 𝓘(ℝ, E) M))
      (extChartAt 𝓘(ℝ, E) p p, v₀) := by
  rw [contMDiffAt_totalSpace]
  have h1 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
      (fun q : E × E => (extChartAt 𝓘(ℝ, E) p).symm q.1) (extChartAt 𝓘(ℝ, E) p p, v₀) := by
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p).symm
        (extChartAt 𝓘(ℝ, E) p p) :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt (chart_nhds p)
    exact h2.comp (x := (extChartAt 𝓘(ℝ, E) p p, v₀)) (f := (Prod.fst : E × E → E))
      contDiff_fst.contMDiff.contMDiffAt
  refine ⟨h1, ?_⟩
  have h3 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun q : E × E => q.2)
    (extChartAt 𝓘(ℝ, E) p p, v₀) := contDiff_snd.contMDiff.contMDiffAt
  refine h3.congr_of_eventuallyEq ?_
  have h4 : ∀ᶠ q : E × E in 𝓝 (extChartAt 𝓘(ℝ, E) p p, v₀),
      q.1 ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    continuousAt_fst.eventually (chart_nhds p)
  filter_upwards [h4] with q hq
  simp only [extChartAt_to_inv]
  have h5 := (extChartAt 𝓘(ℝ, E) p).map_target hq
  have h6 := Sc_Tc p _ h5 q.2
  unfold Sc at h6
  rwa [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    if_pos (by simpa using h5)] at h6

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem metric_lip (p : M) : ∃ r > 0, ∃ L, 0 ≤ L ∧
    ball (extChartAt 𝓘(ℝ, E) p p) r ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
    ∀ x ∈ ball (extChartAt 𝓘(ℝ, E) p p) r, ∀ y ∈ ball (extChartAt 𝓘(ℝ, E) p p) r, ∀ v : E,
      ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v‖ ^ 2
        ≤ ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm y) v‖ ^ 2 + L * ‖x - y‖ * ‖v‖ ^ 2 := by
  set y₀ := extChartAt 𝓘(ℝ, E) p p
  let F : E × E → ℝ := fun q => ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm q.1) q.2‖ ^ 2
  have hF : ∀ v₀ : E, ContDiffAt ℝ ∞ F (y₀, v₀) := by
    intro v₀
    have h := Tc_section_smooth p v₀
    have h2 := ContMDiffAt.inner_bundle (E := fun x : M => TangentSpace 𝓘(ℝ, E) x) h h
    rw [contMDiffAt_iff_contDiffAt] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    exact (real_inner_self_eq_norm_sq _).symm
  -- uniform Lipschitz bound on the unit sphere
  have hloc : ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ ball y₀ r, ∀ y ∈ ball y₀ r,
      ∀ v ∈ sphere (0 : E) 1, F (x, v) ≤ F (y, v) + L * ‖x - y‖ := by
    refine (isCompact_sphere (0 : E) 1).induction_on
      (p := fun s => ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ ball y₀ r, ∀ y ∈ ball y₀ r,
        ∀ v ∈ s, F (x, v) ≤ F (y, v) + L * ‖x - y‖) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 0, le_rfl, fun _ _ _ _ v hv => absurd hv (notMem_empty v)⟩
    · rintro s t hst ⟨r, hr, L, hL, h⟩
      exact ⟨r, hr, L, hL, fun x hx y hy v hv => h x hx y hy v (hst hv)⟩
    · rintro s t ⟨r, hr, L, hL, h⟩ ⟨r', hr', L', hL', h'⟩
      refine ⟨min r r', lt_min hr hr', max L L', le_max_of_le_left hL, fun x hx y hy v hv => ?_⟩
      have hx1 := ball_subset_ball (min_le_left r r') hx
      have hx2 := ball_subset_ball (min_le_right r r') hx
      have hy1 := ball_subset_ball (min_le_left r r') hy
      have hy2 := ball_subset_ball (min_le_right r r') hy
      rcases hv with hv | hv
      · refine (h x hx1 y hy1 v hv).trans ?_
        gcongr
        exact le_max_left _ _
      · refine (h' x hx2 y hy2 v hv).trans ?_
        gcongr
        exact le_max_right _ _
    · intro v₀ _
      obtain ⟨K, t, ht, hK⟩ := ((hF v₀).of_le (m := 1) (by simp)).exists_lipschitzOnWith
      rw [nhds_prod_eq, mem_prod_iff] at ht
      obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := ht
      obtain ⟨r, hr, hr1⟩ := Metric.mem_nhds_iff.1 ht₁
      refine ⟨t₂, mem_nhdsWithin_of_mem_nhds ht₂, r, hr, K, K.2, fun x hx y hy v hv => ?_⟩
      have h1 := hK.dist_le_mul (x, v) (hsub ⟨hr1 hx, hv⟩) (y, v) (hsub ⟨hr1 hy, hv⟩)
      rw [Real.dist_eq, dist_prod_same_right, dist_eq_norm] at h1
      have := (abs_le.1 h1).2
      linarith
  obtain ⟨r, hr, L, hL, h⟩ := hloc
  obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.1 (chart_nhds (E := E) p)
  refine ⟨min r r', lt_min hr hr', L, hL, (ball_subset_ball (min_le_right _ _)).trans hsub, ?_⟩
  intro x hx y hy v
  have hx1 := ball_subset_ball (min_le_left r r') hx
  have hy1 := ball_subset_ball (min_le_left r r') hy
  by_cases hv : v = 0
  · have e0 : ∀ z : M, ‖Tc (E := E) p z 0‖ = 0 := fun z => by rw [map_zero, norm_zero]
    rw [hv, e0, e0]
    simp
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := h x hx1 y hy1 (‖v‖⁻¹ • v) (by simp [norm_smul, hv'.ne'])
    simp only [F, map_smul, norm_smul, mul_pow, norm_inv, norm_norm] at h1
    have h2 : 0 < ‖v‖ ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2.le
    have e1 : ∀ a : ℝ, ‖v‖ ^ 2 * ((‖v‖⁻¹) ^ 2 * a) = a := fun a => by field_simp
    rw [mul_add, e1, e1] at h3
    linarith

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- uniform comparison of the metric with the norm of the chart, together with the
Lipschitz dependence -/
theorem metric_control (p : M) : ∃ r > 0, ∃ C, 1 ≤ C ∧
    ball (extChartAt 𝓘(ℝ, E) p p) r ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
    (∀ x ∈ ball (extChartAt 𝓘(ℝ, E) p p) r, ∀ v : E,
      ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v‖ ≤ C * ‖v‖ ∧
      ‖v‖ ≤ C * ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v‖) ∧
    ∀ x ∈ ball (extChartAt 𝓘(ℝ, E) p p) r, ∀ y ∈ ball (extChartAt 𝓘(ℝ, E) p p) r, ∀ v : E,
      ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v‖
        ≤ (1 + C * ‖x - y‖) * ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm y) v‖ := by
  obtain ⟨r₁, hr₁, L, hL, hsub, hlip⟩ := metric_lip (E := E) p
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_norm_symmL_trivializationAt_lt E
    (fun x : M => TangentSpace 𝓘(ℝ, E) x) p
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_norm_trivializationAt_lt E
    (fun x : M => TangentSpace 𝓘(ℝ, E) x) p
  have hc : Tendsto (extChartAt 𝓘(ℝ, E) p).symm (𝓝 (extChartAt 𝓘(ℝ, E) p p)) (𝓝 p) := by
    have := (symm_cont (E := E) p).tendsto
    rwa [extChartAt_to_inv] at this
  obtain ⟨r₂, hr₂, h₃⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (h₁.and h₂))
  set C := max 1 (max (max C₁ C₂) (L * C₂ ^ 2)) with hC
  have c1 : C₁ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have c2 : C₂ ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have c3 : L * C₂ ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  have key : ∀ x ∈ ball (extChartAt 𝓘(ℝ, E) p p) (min r₁ r₂), ∀ v : E,
      ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v‖ ≤ C₁ * ‖v‖ ∧
      ‖v‖ ≤ C₂ * ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v‖ := by
    intro x hx v
    obtain ⟨a1, a2⟩ := h₃ x (ball_subset_ball (min_le_right _ _) hx)
    constructor
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      exact a1.le
    · have hxs := (extChartAt 𝓘(ℝ, E) p).map_target
        (hsub (ball_subset_ball (min_le_left _ _) hx))
      calc ‖v‖ = ‖Sc p _ (Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v)‖ := by rw [Sc_Tc p _ hxs]
        _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact a2.le)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, C, hC1, (ball_subset_ball (min_le_left _ _)).trans hsub,
    fun x hx v => ⟨(key x hx v).1.trans (by gcongr), (key x hx v).2.trans (by gcongr)⟩, ?_⟩
  intro x hx y hy v
  have h1 := hlip x (ball_subset_ball (min_le_left _ _) hx) y
    (ball_subset_ball (min_le_left _ _) hy) v
  have h2 := (key y hy v).2
  set A := ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm x) v‖
  set A' := ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm y) v‖
  have hA' : 0 ≤ A' := norm_nonneg _
  have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
  have h3 : ‖v‖ ^ 2 ≤ (C₂ * A') ^ 2 := by gcongr
  have h4 : A ^ 2 ≤ ((1 + C * ‖x - y‖) * A') ^ 2 := by
    calc A ^ 2 ≤ A' ^ 2 + L * ‖x - y‖ * (C₂ * A') ^ 2 := h1.trans (by gcongr)
      _ = A' ^ 2 + (L * C₂ ^ 2) * ‖x - y‖ * A' ^ 2 := by ring
      _ ≤ A' ^ 2 + C * ‖x - y‖ * A' ^ 2 := by gcongr
      _ ≤ ((1 + C * ‖x - y‖) * A') ^ 2 := by
        have : 0 ≤ C * ‖x - y‖ := by positivity
        nlinarith [mul_nonneg this (sq_nonneg A'), mul_nonneg (mul_nonneg this this) (sq_nonneg A')]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

end

section
open Manifold MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem path_len (p : M) (c : ℝ → E) (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 c t)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    riemannianEDist 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm (c 0))
      ((extChartAt 𝓘(ℝ, E) p).symm (c 1))
      ≤ ∫⁻ t in Icc (0:ℝ) 1, ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c t)) (deriv c t)‖ₑ := by
  have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) p).symm
      (extChartAt 𝓘(ℝ, E) p).target := (contMDiffOn_extChartAt_symm (n := ∞) p).of_le (by simp)
  have hop : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hat : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
      ((extChartAt 𝓘(ℝ, E) p).symm ∘ c) t := fun t h =>
    (hsm.contMDiffAt (hop.mem_nhds (ht t h))).comp t (hc t h).contMDiffAt
  have h1 := riemannianEDist_le_pathELength (I := 𝓘(ℝ, E))
    (γ := (extChartAt 𝓘(ℝ, E) p).symm ∘ c) (a := 0) (b := 1)
    (fun t h => (hat t h).contMDiffWithinAt) rfl rfl zero_le_one
  refine h1.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  refine setLIntegral_mono' measurableSet_Icc fun t h => ?_
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm ∘ c) t (1 : ℝ) =
      Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c t)) (deriv c t) := by
    rw [mfderiv_comp t ((hsm.contMDiffAt (hop.mem_nhds (ht t h))).mdifferentiableAt (by simp))
      ((hc t h).contMDiffAt.mdifferentiableAt (by simp))]
    rw [Tc_eq p _ ((extChartAt 𝓘(ℝ, E) p).map_target (ht t h)),
      (extChartAt 𝓘(ℝ, E) p).right_inv (ht t h), mfderiv_eq_fderiv]
    rfl
  exact (congrArg (fun v => ‖v‖ₑ) hd).le

theorem path_chart (p : M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) (t : ℝ)
    (ht : γ t ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    ContDiffAt ℝ 1 (fun t => extChartAt 𝓘(ℝ, E) p (γ t)) t ∧
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)‖ₑ =
      ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p (γ t)))
        (deriv (fun t => extChartAt 𝓘(ℝ, E) p (γ t)) t)‖ₑ := by
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) p) (γ t) :=
    (contMDiffAt_extChartAt' (n := ∞) (by simpa using ht)).of_le (by simp)
  refine ⟨(hs.comp t (hγ t)).contDiffAt, ?_⟩
  rw [(extChartAt 𝓘(ℝ, E) p).left_inv ht]
  have hd : deriv (fun t => extChartAt 𝓘(ℝ, E) p (γ t)) t
      = Sc p (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) := by
    have h1 := mfderiv_comp t (hs.mdifferentiableAt (by simp)) ((hγ t).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    rw [Sc_eq p _ ht]
    exact congrArg (fun L => L (1:ℝ)) h1
  rw [hd, Tc_Sc p _ ht]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem dist_radial (p : M) : ∃ r > 0, ∃ η > 0,
    ball (extChartAt 𝓘(ℝ, E) p p) r ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
    ∀ x y : E, ‖y - extChartAt 𝓘(ℝ, E) p p‖ < r → ∀ s ∈ Icc (0:ℝ) 1,
      ‖x - (extChartAt 𝓘(ℝ, E) p p + s • (y - extChartAt 𝓘(ℝ, E) p p))‖
        ≤ η * (1 - s) * ‖y - extChartAt 𝓘(ℝ, E) p p‖ →
      riemannianEDist 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm x)
        ≤ riemannianEDist 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm y) := by
  obtain ⟨r, hr, C, hC, hsub, hcmp, hlip⟩ := metric_control (E := E) p
  set y₀ := extChartAt 𝓘(ℝ, E) p p with hy₀
  have hC0 : 0 < C := by linarith
  -- a small Riemannian ball stays in the chart
  have hN : (extChartAt 𝓘(ℝ, E) p).source ∩ (extChartAt 𝓘(ℝ, E) p) ⁻¹' ball y₀ r ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ hr))
  obtain ⟨ρ₀, hρ₀, hball⟩ := setOfPred_riemannianEDist_lt_subset_nhds' 𝓘(ℝ, E) hN
  obtain ⟨ρ₁, hρ₁0, hρ₁, hρ₁'⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρ₀
  have hρ₁pos : 0 < ρ₁ := by simpa using hρ₁
  -- segments
  have P2 : ∀ a ∈ ball y₀ r, ∀ b ∈ ball y₀ r,
      riemannianEDist 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm a) ((extChartAt 𝓘(ℝ, E) p).symm b)
        ≤ ENNReal.ofReal (C * ‖b - a‖) := by
    intro a ha b hb
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + t • (b - a)) (b - a) t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, a + t • (b - a) ∈ ball y₀ r := fun t ht =>
      (convex_ball y₀ r).add_smul_sub_mem ha hb ht
    have h1 := path_len p (fun t : ℝ => a + t • (b - a))
      (fun t _ => by fun_prop) (fun t ht => hsub (hmem t ht))
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h1
    refine h1.trans ?_
    calc _ ≤ ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (C * ‖b - a‖) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [(hd t).deriv, ← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (hcmp _ (hmem t ht) _).1
      _ = _ := by simp
  -- scaling
  have P1 : ∀ y ∈ ball y₀ r, ∀ l : ℝ, 0 < l → l < ρ₁ →
      riemannianEDist 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm y) < ENNReal.ofReal l →
      ‖y - y₀‖ ≤ C * l ∧ ∀ s ∈ Icc (0:ℝ) 1,
        riemannianEDist 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y₀ + s • (y - y₀)))
          ≤ ENNReal.ofReal (s * (1 + C * ((1 - s) * (C * l))) * l) := by
    intro y hy l hl hlρ hlt
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hin : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ (extChartAt 𝓘(ℝ, E) p).source ∧
        extChartAt 𝓘(ℝ, E) p (γ t) ∈ ball y₀ r := by
      intro t ht
      have h1 : riemannianEDist 𝓘(ℝ, E) p (γ t) ≤ pathELength 𝓘(ℝ, E) γ 0 t :=
        riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht.1
      have h2 : pathELength 𝓘(ℝ, E) γ 0 t ≤ pathELength 𝓘(ℝ, E) γ 0 1 :=
        pathELength_mono le_rfl ht.2
      exact hball (((h1.trans h2).trans_lt hlen).trans
        ((ENNReal.ofReal_lt_ofReal_iff hρ₁pos).2 hlρ |>.trans hρ₁'))
    set c : ℝ → E := fun t => extChartAt 𝓘(ℝ, E) p (γ t) with hcdef
    have hcd : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 c t := fun t ht =>
      (path_chart p γ hγ t (hin t ht).1).1
    have hcn : ∀ t ∈ Icc (0:ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)‖ₑ =
        ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c t)) (deriv c t)‖ₑ := fun t ht =>
      (path_chart p γ hγ t (hin t ht).1).2
    have hc0 : c 0 = y₀ := by simp only [hcdef, hγ0, hy₀]
    have hc1 : c 1 = y := by
      simp only [hcdef, hγ1]
      exact (extChartAt 𝓘(ℝ, E) p).right_inv (hsub hy)
    have hlen' : ∫⁻ t in Icc (0:ℝ) 1, ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c t)) (deriv c t)‖ₑ
        ≤ ENNReal.ofReal l := by
      refine le_trans (le_of_eq ?_) hlen.le
      rw [pathELength_eq_lintegral_mfderiv_Icc]
      exact setLIntegral_congr_fun measurableSet_Icc fun t ht => (hcn t ht).symm
    have hbd : ∀ t ∈ Icc (0:ℝ) 1, ‖c t - y₀‖ ≤ C * l := by
      intro t ht
      have h1 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (f := c) (a := 0) (b := t)
        (fun u hu => (hcd u ⟨hu.1, hu.2.trans ht.2⟩).contDiffWithinAt) ht.1
      have h2 : ∫⁻ u in Icc (0:ℝ) t, ‖deriv c u‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal l := by
        calc _ ≤ ∫⁻ u in Icc (0:ℝ) 1, ‖deriv c u‖ₑ :=
              lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
          _ ≤ ∫⁻ u in Icc (0:ℝ) 1, ENNReal.ofReal C *
                ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c u)) (deriv c u)‖ₑ := by
              refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
              rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hC0.le]
              exact ENNReal.ofReal_le_ofReal (hcmp _ (hin u hu).2 _).2
          _ = ENNReal.ofReal C * ∫⁻ u in Icc (0:ℝ) 1,
                ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c u)) (deriv c u)‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := by gcongr
      have h3 := h1.trans h2
      rw [hc0, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hC0.le] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    refine ⟨?_, fun s hs => ?_⟩
    · have := hbd 1 (right_mem_Icc.2 zero_le_one)
      rwa [hc1] at this
    · have hs0 : 0 ≤ s := hs.1
      have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
      have hmem : ∀ t ∈ Icc (0:ℝ) 1, y₀ + s • (c t - y₀) ∈ ball y₀ r := fun t ht =>
        (convex_ball y₀ r).add_smul_sub_mem (mem_ball_self hr) (hin t ht).2 hs
      have h1 := path_len p (fun t : ℝ => y₀ + s • (c t - y₀))
        (fun t ht => contDiffAt_const.add (((hcd t ht).sub contDiffAt_const).const_smul s))
        (fun t ht => hsub (hmem t ht))
      simp only [hc0, hc1, sub_self, smul_zero, add_zero] at h1
      have e0 : (extChartAt 𝓘(ℝ, E) p).symm y₀ = p := extChartAt_to_inv p
      rw [e0] at h1
      refine h1.trans ?_
      set K := s * (1 + C * ((1 - s) * (C * l))) with hK
      have hK0 : 0 ≤ K := by positivity
      calc _ ≤ ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal K *
            ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c t)) (deriv c t)‖ₑ := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
            have hd : deriv (fun t : ℝ => y₀ + s • (c t - y₀)) t = s • deriv c t :=
              ((((hcd t ht).differentiableAt (by simp)).hasDerivAt.sub_const y₀).const_smul s
                |>.const_add y₀).deriv
            rw [hd, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hK0]
            apply ENNReal.ofReal_le_ofReal
            have a1 := hlip _ (hmem t ht) _ (hin t ht).2 (deriv c t)
            have a2 : ‖y₀ + s • (c t - y₀) - c t‖ ≤ (1 - s) * (C * l) := by
              have : y₀ + s • (c t - y₀) - c t = -((1 - s) • (c t - y₀)) := by module
              rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hs1]
              gcongr
              exact hbd t ht
            rw [map_smul, norm_smul, Real.norm_of_nonneg hs0, hK, mul_assoc]
            gcongr
            refine a1.trans ?_
            gcongr
        _ = ENNReal.ofReal K * ∫⁻ t in Icc (0:ℝ) 1,
              ‖Tc p ((extChartAt 𝓘(ℝ, E) p).symm (c t)) (deriv c t)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal l := by gcongr
        _ = _ := (ENNReal.ofReal_mul hK0).symm
  -- conclusion
  set ρ := min ρ₁ (1 / (2 * C ^ 2)) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρC : C ^ 2 * ρ ≤ 1 / 2 := by
    calc C ^ 2 * ρ ≤ C ^ 2 * (1 / (2 * C ^ 2)) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  refine ⟨min r (ρ / C), by positivity, 1 / (2 * C ^ 2), by positivity,
    (ball_subset_ball (min_le_left _ _)).trans hsub, ?_⟩
  intro x y hy s hs hx
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have hη : C ^ 2 * (1 / (2 * C ^ 2)) = 1 / 2 := by field_simp
  have hη1 : 1 / (2 * C ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hyr : y ∈ ball y₀ r := by
    rw [mem_ball_iff_norm]; exact hy.trans_le (min_le_left _ _)
  have hyρ : C * ‖y - y₀‖ < ρ := by
    have := hy.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hC0, mul_comm] at this
  have hy₀r : y₀ ∈ ball y₀ r := mem_ball_self hr
  have hzr : y₀ + s • (y - y₀) ∈ ball y₀ r := (convex_ball y₀ r).add_smul_sub_mem hy₀r hyr hs
  have hxr : x ∈ ball y₀ r := by
    rw [mem_ball_iff_norm]
    refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hyr)
    calc ‖x - y₀‖ = ‖(x - (y₀ + s • (y - y₀))) + s • (y - y₀)‖ := by congr 1; abel
      _ ≤ 1 / (2 * C ^ 2) * (1 - s) * ‖y - y₀‖ + s * ‖y - y₀‖ := by
          refine (norm_add_le _ _).trans (add_le_add hx ?_)
          rw [norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ 1 * (1 - s) * ‖y - y₀‖ + s * ‖y - y₀‖ := by gcongr
      _ = ‖y - y₀‖ := by ring
  have e0 : (extChartAt 𝓘(ℝ, E) p).symm y₀ = p := extChartAt_to_inv p
  have hD : riemannianEDist 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm y) < ENNReal.ofReal ρ := by
    have := P2 y₀ hy₀r y hyr
    rw [e0] at this
    exact this.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρpos).2 hyρ)
  refine le_of_forall_gt_imp_ge_of_dense fun Λ hΛ => ?_
  obtain ⟨l, hl0, hl1, hl2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hΛ hD)
  have hlpos : 0 < l := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hl1
    exact not_lt_bot hl1
  have hlρ : l < ρ := (ENNReal.ofReal_lt_ofReal_iff hρpos).1 (hl2.trans_le (min_le_right _ _))
  obtain ⟨b1, b2⟩ := P1 y hyr l hlpos (hlρ.trans_le (min_le_left _ _)) hl1
  refine le_trans ?_ (hl2.trans_le (min_le_left _ _)).le
  calc _ ≤ riemannianEDist 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y₀ + s • (y - y₀)))
        + riemannianEDist 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm (y₀ + s • (y - y₀)))
          ((extChartAt 𝓘(ℝ, E) p).symm x) := riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (s * (1 + C * ((1 - s) * (C * l))) * l)
        + ENNReal.ofReal (C * ‖x - (y₀ + s • (y - y₀))‖) :=
        add_le_add (b2 s hs) (P2 _ hzr _ hxr)
    _ = ENNReal.ofReal (s * (1 + C * ((1 - s) * (C * l))) * l
        + C * ‖x - (y₀ + s • (y - y₀))‖) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal l := by
        apply ENNReal.ofReal_le_ofReal
        have c1 : C * ‖x - (y₀ + s • (y - y₀))‖ ≤ (1 - s) * l * (1 / 2) := by
          calc _ ≤ C * (1 / (2 * C ^ 2) * (1 - s) * (C * l)) := by
                gcongr
                exact hx.trans (by gcongr)
            _ = (1 - s) * l * (C ^ 2 * (1 / (2 * C ^ 2))) := by ring
            _ = _ := by rw [hη]
        have c2 : C ^ 2 * l ≤ 1 / 2 := le_trans (by gcongr) hρC
        have c3 : s * (1 + C * ((1 - s) * (C * l))) * l
            = s * l + s * ((1 - s) * l) * (C ^ 2 * l) := by ring
        have c4 : s * ((1 - s) * l) * (C ^ 2 * l) ≤ 1 * ((1 - s) * l) * (1 / 2) := by
          gcongr
          exact hs.2
        rw [c3]
        linarith

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- the almost complex structure at `p`, as an endomorphism of the model space -/
noncomputable def Jat (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (p : M) :
    E →L[ℝ] E := J p

theorem Jc_lip (p : M) (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 p, ∀ v : E,
      ‖Sc p x (J x (Tc p x v)) - (Jat J p) v‖
        ≤ L * ‖extChartAt 𝓘(ℝ, E) p x - extChartAt 𝓘(ℝ, E) p p‖ * ‖v‖ := by
  let Jc : M → E →L[ℝ] E := fun x => (Sc p x) ∘L (J x) ∘L (Tc p x)
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ Jc p :=
    ((contMDiffAt_hom_bundle _).1 (hJ p)).2
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p).symm
      (extChartAt 𝓘(ℝ, E) p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (chart_nhds p)
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (Jc ∘ (extChartAt 𝓘(ℝ, E) p).symm)
      (extChartAt 𝓘(ℝ, E) p p) :=
    ContMDiffAt.comp_of_eq h1 h2 (extChartAt_to_inv p)
  obtain ⟨K, t, ht, hK⟩ := (h3.contDiffAt.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  refine ⟨K, K.2, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, E)) p).preimage_mem_nhds ht,
    extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p] with x hx hxs v
  have h4 := hK.dist_le_mul _ hx _ (mem_of_mem_nhds ht)
  simp only [Function.comp_apply] at h4
  rw [(extChartAt 𝓘(ℝ, E) p).left_inv hxs, extChartAt_to_inv, dist_eq_norm, dist_eq_norm] at h4
  have h5 : Jc x v - Jc p v = Sc p x (J x (Tc p x v)) - (Jat J p) v := by
    show Sc p x (J x (Tc p x v)) - Sc p p (J p (Tc p p v)) = _
    rw [Tc_self]
    congr 1
    exact Sc_self p _
  rw [← h5, ← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

theorem disc_asymp (p : M) (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x)))
    (hJ2 : ∀ x v, J x (J x v) = -v)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y : E, B ((Jat J p) x) y = - B x ((Jat J p) y))
    (u : ℂ → M) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u (ball 0 R₀))
    (hCR : ∀ ζ ∈ ball (0:ℂ) R₀, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ζ (Complex.I * v : ℂ) =
      J (u ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ζ v))
    (hu0 : u 0 = p) (hne : ∀ ζ ∈ ball (0:ℂ) R₀, ζ ≠ 0 → u ζ ≠ p) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c > 0, ∃ C₁, 0 ≤ C₁ ∧ ∃ C₂ > 0, ∃ r > 0, r ≤ R₀ ∧ ∀ ζ : ℂ, ‖ζ‖ < r →
      u ζ ∈ (extChartAt 𝓘(ℝ, E) p).source ∧
      c * ‖ζ‖ ^ k ≤ ‖extChartAt 𝓘(ℝ, E) p (u ζ) - extChartAt 𝓘(ℝ, E) p p‖ ∧
      ‖fderiv ℝ (fun ζ => extChartAt 𝓘(ℝ, E) p (u ζ) - extChartAt 𝓘(ℝ, E) p p) ζ ζ
        - (k : ℝ) • (extChartAt 𝓘(ℝ, E) p (u ζ) - extChartAt 𝓘(ℝ, E) p p)‖
          ≤ C₁ * ‖ζ‖ * ‖extChartAt 𝓘(ℝ, E) p (u ζ) - extChartAt 𝓘(ℝ, E) p p‖ ∧
      ‖extChartAt 𝓘(ℝ, E) p (u ζ) - extChartAt 𝓘(ℝ, E) p p‖ ≤ C₂ * ‖ζ‖ ^ k := by
  set y₀ := extChartAt 𝓘(ℝ, E) p p with hy₀
  obtain ⟨L, hL, hlip⟩ := Jc_lip p J hJ
  have hcont : ContinuousAt u 0 := (hu.contMDiffAt (ball_mem_nhds _ hR₀)).continuousAt
  have hev : ∀ᶠ ζ in 𝓝 (0:ℂ), u ζ ∈ (extChartAt 𝓘(ℝ, E) p).source ∧ ∀ v : E,
      ‖Sc p (u ζ) (J (u ζ) (Tc p (u ζ) v)) - (Jat J p) v‖
        ≤ L * ‖extChartAt 𝓘(ℝ, E) p (u ζ) - y₀‖ * ‖v‖ := by
    have : Tendsto u (𝓝 0) (𝓝 p) := by rw [← hu0]; exact hcont
    have hsrc : ∀ᶠ x in 𝓝 p, x ∈ (extChartAt 𝓘(ℝ, E) p).source := extChartAt_source_mem_nhds p
    exact this.eventually (hsrc.and hlip)
  obtain ⟨r', hr', hgood'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r₁ := min r' R₀ with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr' hR₀
  have hgood : ∀ ζ ∈ ball (0:ℂ) r₁, _ := fun ζ hζ =>
    hgood' ζ (ball_subset_ball (min_le_left _ _) hζ)
  have hinR : ∀ ζ ∈ ball (0:ℂ) r₁, ζ ∈ ball (0:ℂ) R₀ := fun ζ hζ =>
    ball_subset_ball (min_le_right _ _) hζ
  -- the map in the chart
  set w : ℂ → E := fun ζ => extChartAt 𝓘(ℝ, E) p (u ζ) - y₀ with hw
  have hum : ∀ ζ ∈ ball (0:ℂ) r₁, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u ζ := fun ζ hζ =>
    hu.contMDiffAt (isOpen_ball.mem_nhds (hinR ζ hζ))
  have hφ : ∀ ζ ∈ ball (0:ℂ) r₁, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p) (u ζ) :=
    fun ζ hζ => contMDiffAt_extChartAt' (by simpa using (hgood ζ hζ).1)
  have hws : ∀ ζ ∈ ball (0:ℂ) r₁, ContDiffAt ℝ ∞ w ζ := fun ζ hζ =>
    (((hφ ζ hζ).comp ζ (hum ζ hζ)).contDiffAt).sub contDiffAt_const
  have hwd : ∀ ζ ∈ ball (0:ℂ) r₁, ∀ η : ℂ,
      fderiv ℝ w ζ η = Sc p (u ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ζ η) := by
    intro ζ hζ η
    have e1 : fderiv ℝ w ζ = fderiv ℝ (fun ζ => extChartAt 𝓘(ℝ, E) p (u ζ)) ζ :=
      fderiv_sub_const _
    have e2 := mfderiv_comp ζ ((hφ ζ hζ).mdifferentiableAt (by simp))
      ((hum ζ hζ).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e2
    rw [e1, Sc_eq p _ (hgood ζ hζ).1]
    exact congrArg (fun L => L η) e2
  have hwCR : ∀ ζ ∈ ball (0:ℂ) r₁, ∀ η : ℂ,
      ‖fderiv ℝ w ζ (Complex.I * η) - (Jat J p) (fderiv ℝ w ζ η)‖
        ≤ L * ‖w ζ‖ * ‖fderiv ℝ w ζ η‖ := by
    intro ζ hζ η
    have h1 := (hgood ζ hζ).2 (fderiv ℝ w ζ η)
    have h2 : fderiv ℝ w ζ (Complex.I * η)
        = Sc p (u ζ) (J (u ζ) (Tc p (u ζ) (fderiv ℝ w ζ η))) := by
      rw [hwd ζ hζ, hwd ζ hζ, hCR ζ (hinR ζ hζ), Tc_Sc p _ (hgood ζ hζ).1]
    rw [h2]
    exact h1
  -- cut-off
  let χ : ContDiffBump (0:ℂ) := ⟨r₁ / 4, r₁ / 2, by positivity, by linarith⟩
  set v : ℂ → E := fun ζ => χ ζ • w ζ with hv
  have hvs : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ ball (0:ℂ) r₁
    · exact χ.contDiff.contDiffAt.smul (hws ζ hζ)
    · have : v =ᶠ[𝓝 ζ] fun _ => 0 := by
        have ho : (closedBall (0:ℂ) (r₁ / 2))ᶜ ∈ 𝓝 ζ := by
          apply isClosed_closedBall.isOpen_compl.mem_nhds
          intro h
          apply hζ
          rw [mem_closedBall] at h
          rw [mem_ball]
          linarith
        filter_upwards [ho] with ξ hξ
        have : χ ξ = 0 := χ.zero_of_le_dist (by
          rw [mem_compl_iff, mem_closedBall, not_le] at hξ
          exact hξ.le)
        simp [hv, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hvw : ∀ ζ ∈ ball (0:ℂ) (r₁ / 4), v =ᶠ[𝓝 ζ] w := by
    intro ζ hζ
    filter_upwards [isOpen_ball.mem_nhds hζ] with ξ hξ
    have : χ ξ = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hξ)
    simp [hv, this]
  have hsmall : ∀ ζ : ℂ, ‖ζ‖ < r₁ / 4 → ζ ∈ ball (0:ℂ) (r₁ / 4) ∧ ζ ∈ ball (0:ℂ) r₁ := by
    intro ζ hζ
    simp only [mem_ball_zero_iff]
    exact ⟨hζ, by linarith⟩
  have hv0 : v 0 = 0 := by simp [hv, hw, hu0, hy₀]
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0:ℂ) r₁).exists_bound_of_continuousOn
    (f := fderiv ℝ v) (hvs.continuous_fderiv (by simp)).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp [hr₁0.le]))
  obtain ⟨k, hk, c, hc, C₁, hC₁, C₂, hC₂, r, hr, h⟩ := asymp B (Jat J p) hsymm hpos hskew
    (hJ2 p) hvs hv0 (r₀ := r₁ / 4) (C := L * K) (by positivity) (by positivity)
    (by
      intro ζ hζ0 hζ h0
      obtain ⟨m1, m2⟩ := hsmall ζ hζ
      rw [(hvw ζ m1).eq_of_nhds, hw] at h0
      have h1 : extChartAt 𝓘(ℝ, E) p (u ζ) = extChartAt 𝓘(ℝ, E) p p := sub_eq_zero.1 h0
      exact hne ζ (hinR ζ m2) (norm_pos_iff.1 hζ0)
        ((extChartAt 𝓘(ℝ, E) p).injOn (hgood ζ m2).1 (mem_extChartAt_source p) h1))
    (by
      intro ζ hζ η
      obtain ⟨m1, m2⟩ := hsmall ζ hζ
      have h1 := hwCR ζ m2 η
      rw [← (hvw ζ m1).fderiv_eq, ← (hvw ζ m1).eq_of_nhds] at h1
      refine h1.trans ?_
      have h2 : ‖fderiv ℝ v ζ η‖ ≤ K * ‖η‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by gcongr; exact hK ζ (ball_subset_closedBall m2))
      calc _ ≤ L * ‖v ζ‖ * (K * ‖η‖) := by gcongr
        _ = _ := by ring)
  refine ⟨k, hk, c, hc, C₁, hC₁, C₂, hC₂, min r (r₁ / 4), by positivity, ?_, fun ζ hζ => ?_⟩
  · have : r₁ ≤ R₀ := min_le_right _ _
    exact (min_le_right _ _).trans (by linarith)
  · obtain ⟨m1, m2⟩ := hsmall ζ (hζ.trans_le (min_le_right _ _))
    have h1 := h ζ (hζ.trans_le (min_le_left _ _))
    rw [(hvw ζ m1).fderiv_eq, (hvw ζ m1).eq_of_nhds] at h1
    exact ⟨(hgood ζ m2).1, h1⟩

end

section
open Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem disc_mono (p : M) (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x)))
    (hJ2 : ∀ x v, J x (J x v) = -v)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y : E, B ((Jat J p) x) y = - B x ((Jat J p) y))
    (u : ℂ → M) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u (ball 0 R₀))
    (hCR : ∀ ζ ∈ ball (0:ℂ) R₀, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ζ (Complex.I * v : ℂ) =
      J (u ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ζ v))
    (hu0 : u 0 = p) (hne : ∀ ζ ∈ ball (0:ℂ) R₀, ζ ≠ 0 → u ζ ≠ p)
    (F : ℕ → ℂ → M)
    (hF : ∀ ζ : ℂ, 0 < ‖ζ‖ → ‖ζ‖ < R₀ →
      Tendsto (fun q : ℕ × ℂ => F q.1 q.2) (atTop ×ˢ 𝓝 ζ) (𝓝 (u ζ)) ∧
      (u ζ ∈ (extChartAt 𝓘(ℝ, E) p).source →
        Tendsto (fun q : ℕ × ℂ => fderiv ℝ (fun ξ => extChartAt 𝓘(ℝ, E) p (F q.1 ξ)) q.2)
          (atTop ×ˢ 𝓝 ζ) (𝓝 (fderiv ℝ (fun ξ => extChartAt 𝓘(ℝ, E) p (u ξ)) ζ)))) :
    ∃ R₁ > 0, R₁ < R₀ ∧ ∀ R ≤ R₁, ∀ δ > 0, ∀ᶠ ν in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      ∀ s ∈ Ioc (0:ℝ) 1, δ ≤ s * ‖ζ‖ →
        riemannianEDist 𝓘(ℝ, E) p (F ν (s • ζ)) ≤ riemannianEDist 𝓘(ℝ, E) p (F ν ζ) := by
  obtain ⟨r, hr, η, hη, -, hrad⟩ := dist_radial (E := E) p
  obtain ⟨k, hk, c, hc, C₁, hC₁, C₂, hC₂, r₁, hr₁, hr₁R, h⟩ :=
    disc_asymp p J hJ hJ2 B hsymm hpos hskew u hR₀ hu hCR hu0 hne
  set y₀ := extChartAt 𝓘(ℝ, E) p p with hy₀
  obtain ⟨R₂, hR₂, hmono⟩ := seq_mono
    (D := fun x : E => riemannianEDist 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y₀ + x)))
    hr hη (by
      intro x y hy t ht hxy
      refine hrad (y₀ + x) (y₀ + y) (by simpa using hy) t ht ?_
      simpa using hxy)
    (v₀ := fun ζ => extChartAt 𝓘(ℝ, E) p (u ζ) - y₀) hk hc hC₁ hC₂ hr₁
    (fun ζ hζ => (h ζ hζ).2)
  refine ⟨min R₂ (r₁ / 2), by positivity,
    (min_le_right _ _).trans_lt (by linarith), fun R hR δ hδ => ?_⟩
  have hR2 : R ≤ R₂ := hR.trans (min_le_left _ _)
  have hRr : R < r₁ := (hR.trans (min_le_right _ _)).trans_lt (by linarith)
  have hsrc : ∀ᶠ ν in atTop, ∀ ζ ∈ {ζ : ℂ | δ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R},
      F ν ζ ∈ (extChartAt 𝓘(ℝ, E) p).source := by
    refine unif ?_ fun ζ hζ => ?_
    · refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset ?_ fun ζ hζ => by simpa using hζ.2
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · have hζ1 : 0 < ‖ζ‖ := hδ.trans_le hζ.1
      have hζ2 : ‖ζ‖ < r₁ := hζ.2.trans_lt hRr
      exact (hF ζ hζ1 (hζ2.trans_le hr₁R)).1.eventually
        ((isOpen_extChartAt_source p).mem_nhds (h ζ hζ2).1)
  have hm := hmono R hR2 (fun ν ζ => extChartAt 𝓘(ℝ, E) p (F ν ζ) - y₀) (by
    intro ζ hζ hζR
    have hζ2 : ‖ζ‖ < r₁ := hζR.trans_lt hRr
    obtain ⟨t1, t2⟩ := hF ζ hζ (hζ2.trans_le hr₁R)
    have hs := (h ζ hζ2).1
    constructor
    · exact ((continuousAt_extChartAt' (I := 𝓘(ℝ, E)) hs).tendsto.comp t1).sub_const y₀
    · simp only [fderiv_sub_const]
      exact t2 hs) δ hδ
  filter_upwards [hsrc, hm] with ν h1 h2 ζ hζ s hs hsδ
  have h3 := h2 ζ hζ s hs hsδ
  have hn : ‖s • ζ‖ = s * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1.le]
  have hle : s * ‖ζ‖ ≤ ‖ζ‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
  have m1 : F ν (s • ζ) ∈ (extChartAt 𝓘(ℝ, E) p).source :=
    h1 _ ⟨by rw [hn]; exact hsδ, by rw [hn]; exact hle.trans hζ⟩
  have m2 : F ν ζ ∈ (extChartAt 𝓘(ℝ, E) p).source := h1 _ ⟨hsδ.trans hle, hζ⟩
  simp only [add_sub_cancel] at h3
  rwa [(extChartAt 𝓘(ℝ, E) p).left_inv m1, (extChartAt 𝓘(ℝ, E) p).left_inv m2] at h3

end

section
/-- a continuous injective map on a compact set is a homeomorphism from any subset to its image -/
theorem homeo_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K A : Set X} (hK : IsCompact K) (hAK : A ⊆ K) {G : X → Y} (hG : ContinuousOn G K)
    (hi : InjOn G K) {T : Set Y} (hT : G '' A = T) : Nonempty (A ≃ₜ T) := by
  subst hT
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : Topology.IsClosedEmbedding (K.restrict G) :=
    (continuousOn_iff_continuous_restrict.1 hG).isClosedEmbedding hi.injective
  have h2 : Topology.IsEmbedding (inclusion hAK) := Topology.IsEmbedding.inclusion hAK
  have h3 : Topology.IsEmbedding (A.restrict G) := h1.isEmbedding.comp h2
  have h4 : range (A.restrict G) = G '' A := range_restrict G A
  exact ⟨h3.toHomeomorph.trans (Homeomorph.setCongr h4)⟩

theorem star_contractible {A : Set ℂ} (h0 : (0:ℂ) ∈ A)
    (h : ∀ ζ ∈ A, ∀ s ∈ Ioc (0:ℝ) 1, s • ζ ∈ A) : ContractibleSpace A := by
  have : StarConvex ℝ (0:ℂ) A := by
    rw [starConvex_zero_iff]
    intro ζ hζ s hs0 hs1
    rcases hs0.eq_or_lt with rfl | hs
    · simpa using h0
    · exact h ζ hζ s ⟨hs, hs1⟩
  exact this.contractibleSpace ⟨0, h0⟩

theorem annulus_circle {A : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : (0:ℂ) ∉ A)
    (hc : ∀ ζ : ℂ, ‖ζ‖ = ρ → ζ ∈ A)
    (h : ∀ ζ ∈ A, ∀ s : ℝ, 0 < s → ‖s • ζ‖ ∈ uIcc ρ ‖ζ‖ → s • ζ ∈ A) :
    Nonempty (ContinuousMap.HomotopyEquiv A Circle) := by
  have hne : ∀ ζ : A, (ζ:ℂ) ≠ 0 := fun ζ hζ => h0 (hζ ▸ ζ.2)
  have hnp : ∀ ζ : A, 0 < ‖(ζ:ℂ)‖ := fun ζ => norm_pos_iff.2 (hne ζ)
  let toC : C(A, Circle) :=
    { toFun := fun ζ => ⟨(ζ:ℂ) / ‖(ζ:ℂ)‖, by
        have h1 : ‖(ζ:ℂ) / ‖(ζ:ℂ)‖‖ = 1 := by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (hnp ζ).ne']
        exact mem_sphere_zero_iff_norm.2 h1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_subtype_val.div (by fun_prop) fun ζ => ?_
        exact_mod_cast (hnp ζ).ne' }
  let fromC : C(Circle, A) :=
    { toFun := fun c => ⟨ρ • (c:ℂ), hc _ (by
        rw [norm_smul, Real.norm_of_nonneg hρ.le, Circle.norm_coe, mul_one])⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop }
  let H : C(unitInterval × A, A) :=
    { toFun := fun q => ⟨((1 - (q.1:ℝ)) * (ρ / ‖(q.2:ℂ)‖) + q.1) • (q.2:ℂ), by
        have hs0 : 0 ≤ (q.1:ℝ) := q.1.2.1
        have hs1 : 0 ≤ 1 - (q.1:ℝ) := by linarith [q.1.2.2]
        have hq := hnp q.2
        have hq' : 0 < ρ / ‖(q.2:ℂ)‖ := by positivity
        have hpos : 0 < (1 - (q.1:ℝ)) * (ρ / ‖(q.2:ℂ)‖) + q.1 := by
          rcases hs0.eq_or_lt with h' | h'
          · rw [← h']; simpa using hq'
          · positivity
        refine h _ q.2.2 _ hpos ?_
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        have e : ((1 - (q.1:ℝ)) * (ρ / ‖(q.2:ℂ)‖) + q.1) * ‖(q.2:ℂ)‖
            = (1 - (q.1:ℝ)) • ρ + (q.1:ℝ) • ‖(q.2:ℂ)‖ := by
          simp only [smul_eq_mul]; field_simp
        rw [e]
        exact (convex_uIcc ρ ‖(q.2:ℂ)‖) left_mem_uIcc right_mem_uIcc hs1 hs0 (by ring)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun q : unitInterval × A => ‖(q.2:ℂ)‖ := by fun_prop
        have h2 : Continuous fun q : unitInterval × A => ρ / ‖(q.2:ℂ)‖ :=
          continuous_const.div h1 fun q => (hnp q.2).ne'
        fun_prop }
  refine ⟨⟨toC, fromC, ⟨⟨H, ?_, ?_⟩⟩, ?_⟩⟩
  · intro ζ
    apply Subtype.ext
    show ((1 - (0:ℝ)) * (ρ / ‖(ζ:ℂ)‖) + 0) • (ζ:ℂ) = ρ • ((ζ:ℂ) / ((‖(ζ:ℂ)‖ : ℝ) : ℂ))
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  · intro ζ
    apply Subtype.ext
    simp [H]
  · have : toC.comp fromC = ContinuousMap.id Circle := by
      ext c
      have hn : ‖ρ • (c:ℂ)‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le, Circle.norm_coe, mul_one]
      show (ρ • (c:ℂ)) / ((‖ρ • (c:ℂ)‖ : ℝ) : ℂ) = c
      rw [hn, Complex.real_smul, mul_comm, mul_div_assoc, div_self (by exact_mod_cast hρ.ne'),
        mul_one]
    rw [this]

/-- the first derivative is a continuous function of the first iterated derivative -/
theorem fderiv_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {l : Filter ι} {g : ι → ℂ → E} {x : ι → ℂ} {g₀ : ℂ → E} {x₀ : ℂ}
    (h : Tendsto (fun i => iteratedFDeriv ℝ 1 (g i) (x i)) l (𝓝 (iteratedFDeriv ℝ 1 g₀ x₀))) :
    Tendsto (fun i => fderiv ℝ (g i) (x i)) l (𝓝 (fderiv ℝ g₀ x₀)) := by
  have e : ∀ (g : ℂ → E) (x : ℂ),
      continuousMultilinearCurryFin1 ℝ ℂ E (iteratedFDeriv ℝ 1 g x) = fderiv ℝ g x := by
    intro g x
    ext v
    simp [iteratedFDeriv_one_apply]
  have := ((continuousMultilinearCurryFin1 ℝ ℂ E).continuous.tendsto _).comp h
  simpa only [Function.comp_def, e] using this
end

section
open OMA.S_mo_261883

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}
  {a b : ι → S} {z w : ι → OpenPartialHomeomorph S ℂ}

theorem coords_swap (h : IsNodeCoordinates a b z w) : IsNodeCoordinates b a w z :=
  ⟨h.w_mem, h.z_mem, h.w_center, h.z_center, h.w_target, h.z_target, h.disjoint_ww,
    h.disjoint_zz, fun m n => (h.disjoint_zw n m).symm⟩

theorem region_swap (t : ι → ℂ) : plumbingRegion w z t = plumbingRegion z w t := by
  ext x
  exact ⟨fun h n => (h n).symm, fun h n => (h n).symm⟩

theorem plumbing_swap {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X}
    (h : IsPlumbing z w t ψ) : IsPlumbing w z t ψ := by
  refine ⟨h.param, by rw [region_swap]; exact h.localDiffeo, by rw [region_swap]; exact h.surj, ?_⟩
  rw [region_swap]
  intro x hx y hy
  rw [h.glue x hx y hy]
  exact or_congr Iff.rfl (exists_congr fun n => or_comm)

theorem disc_mk {e : OpenPartialHomeomorph S ℂ} (h : closedBall 0 1 ⊆ e.target) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) : e.symm ζ ∈ unitDisc e ∧ e (e.symm ζ) = ζ := by
  have h1 : ζ ∈ e.target := h (by simpa using hζ.le)
  have h2 := e.right_inv h1
  exact ⟨⟨e.map_target h1, by simpa [h2] using hζ⟩, h2⟩

theorem mem_region (h : IsNodeCoordinates a b z w) {t : ι → ℂ} {n : ι} {ζ : ℂ}
    (h1 : ‖t n‖ < ‖ζ‖) (h2 : ‖ζ‖ < 1) : (z n).symm ζ ∈ plumbingRegion z w t := by
  obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) h2
  intro m
  constructor
  · intro hm
    by_cases hmn : m = n
    · subst hmn; rwa [m2]
    · exact absurd m1 (disjoint_left.1 (h.disjoint_zz m n hmn) hm)
  · intro hm
    exact absurd hm (disjoint_left.1 (h.disjoint_zw n m) m1)

theorem mem_region' (h : IsNodeCoordinates a b z w) {t : ι → ℂ} {n : ι} {ζ : ℂ}
    (h1 : ‖t n‖ < ‖ζ‖) (h2 : ‖ζ‖ < 1) : (w n).symm ζ ∈ plumbingRegion z w t := by
  rw [← region_swap]
  exact mem_region (coords_swap h) h1 h2

theorem inv_norm {t ζ : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ‖t‖ < ‖t / ζ‖ ∧ ‖t / ζ‖ < 1 := by
  have hζ : 0 < ‖ζ‖ := (norm_nonneg _).trans_lt h1
  have ht : 0 < ‖t‖ := norm_pos_iff.2 h0
  rw [norm_div]
  constructor
  · rw [lt_div_iff₀ hζ]; nlinarith
  · rwa [div_lt_one hζ]

theorem glue_eq (h : IsNodeCoordinates a b z w) {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X} (hp : IsPlumbing z w t ψ) {n : ι} {ζ : ℂ}
    (h1 : ‖t n‖ < ‖ζ‖) (h2 : ‖ζ‖ < 1) : ψ ((z n).symm ζ) = ψ ((w n).symm (t n / ζ)) := by
  have h0 := (hp.param n).1
  obtain ⟨i1, i2⟩ := inv_norm h0 h1 h2
  obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) h2
  obtain ⟨k1, k2⟩ := disc_mk (h.w_target n) i2
  rw [hp.glue _ (mem_region h h1 h2) _ (mem_region' h i1 i2)]
  refine Or.inr ⟨n, Or.inl ⟨m1, k1, ?_⟩⟩
  rw [m2, k2, mul_div_cancel₀]
  exact norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)

/-- the complement of the open coordinate discs of radius `δ` -/
def core (z w : ι → OpenPartialHomeomorph S ℂ) (δ : ℝ) : Set S :=
  {x | ∀ n, (x ∈ unitDisc (z n) → δ ≤ ‖z n x‖) ∧ (x ∈ unitDisc (w n) → δ ≤ ‖w n x‖)}

theorem core_swap (δ : ℝ) : core w z δ = core z w δ := by
  ext x
  exact ⟨fun h n => (h n).symm, fun h n => (h n).symm⟩

theorem mem_core (h : IsNodeCoordinates a b z w) {δ : ℝ} {n : ι} {ζ : ℂ}
    (h1 : δ ≤ ‖ζ‖) (h2 : ‖ζ‖ < 1) : (z n).symm ζ ∈ core z w δ := by
  obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) h2
  intro m
  constructor
  · intro hm
    by_cases hmn : m = n
    · subst hmn; rwa [m2]
    · exact absurd m1 (disjoint_left.1 (h.disjoint_zz m n hmn) hm)
  · intro hm
    exact absurd hm (disjoint_left.1 (h.disjoint_zw n m) m1)

theorem mem_core' (h : IsNodeCoordinates a b z w) {δ : ℝ} {n : ι} {ζ : ℂ}
    (h1 : δ ≤ ‖ζ‖) (h2 : ‖ζ‖ < 1) : (w n).symm ζ ∈ core z w δ := by
  rw [← core_swap]
  exact mem_core (coords_swap h) h1 h2

theorem core_closed {δ : ℝ} (hδ : δ ≤ 1) : IsClosed (core z w δ) := by
  have ho : ∀ e : OpenPartialHomeomorph S ℂ, IsOpen (e.source ∩ e ⁻¹' ball 0 δ) := fun e =>
    e.isOpen_inter_preimage isOpen_ball
  have e : core z w δ = ⋂ n, ((((z n).source ∩ (z n) ⁻¹' ball 0 δ))ᶜ
      ∩ ((w n).source ∩ (w n) ⁻¹' ball 0 δ)ᶜ) := by
    have key : ∀ (e : OpenPartialHomeomorph S ℂ) (x : S),
        (x ∈ unitDisc e → δ ≤ ‖e x‖) ↔ x ∈ (e.source ∩ e ⁻¹' ball 0 δ)ᶜ := by
      intro e x
      simp only [unitDisc, mem_inter_iff, mem_preimage, mem_ball_zero_iff, mem_compl_iff, not_and,
        not_lt]
      constructor
      · intro h hx
        by_contra hc
        push Not at hc
        exact absurd (h ⟨hx, hc.trans_le hδ⟩) (not_le.2 hc)
      · exact fun h hx => h hx.1
    ext x
    simp only [core, mem_ofPred_eq, mem_iInter, mem_inter_iff, key]
  rw [e]
  exact isClosed_iInter fun n => (ho _).isClosed_compl.inter (ho _).isClosed_compl

theorem core_not_nodal (h : IsNodeCoordinates a b z w) {δ : ℝ} (hδ : 0 < δ) {x : S}
    (hx : x ∈ core z w δ) : ¬ IsNodal a b x := by
  rintro ⟨n, rfl | rfl⟩
  · have := (hx n).1 ⟨(h.z_center n).1, by simp [(h.z_center n).2]⟩
    rw [(h.z_center n).2, norm_zero] at this
    linarith
  · have := (hx n).2 ⟨(h.w_center n).1, by simp [(h.w_center n).2]⟩
    rw [(h.w_center n).2, norm_zero] at this
    linarith

theorem cover (h : IsNodeCoordinates a b z w) {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X} (hp : IsPlumbing z w t ψ) {δ : ℝ}
    (hδ1 : δ ≤ 1) (c : X) :
    (∃ y ∈ core z w δ, y ∈ plumbingRegion z w t ∧ ψ y = c) ∨
    ∃ n, ∃ x ∈ plumbingRegion z w t, x ∈ unitDisc (z n) ∧ ‖z n x‖ < δ ∧
      ‖t n‖ / ‖z n x‖ < δ ∧ ψ x = c := by
  obtain ⟨x, hx, rfl⟩ : c ∈ ψ '' plumbingRegion z w t := by rw [hp.surj]; trivial
  by_cases hc : x ∈ core z w δ
  · exact Or.inl ⟨x, hc, hx, rfl⟩
  simp only [core, mem_ofPred_eq, not_forall, not_and_or, not_le] at hc
  obtain ⟨n, ⟨hd, hlt⟩ | ⟨hd, hlt⟩⟩ := hc
  · by_cases h2 : ‖t n‖ / ‖z n x‖ < δ
    · exact Or.inr ⟨n, x, hx, hd, hlt, h2, rfl⟩
    · left
      have l1 := (hx n).1 hd
      have l2 : ‖z n x‖ < 1 := hlt.trans_le hδ1
      obtain ⟨i1, i2⟩ := inv_norm (hp.param n).1 l1 l2
      have e : (z n).symm (z n x) = x := (z n).left_inv hd.1
      have g := glue_eq h hp l1 l2
      rw [e] at g
      exact ⟨_, mem_core' h (by rw [norm_div]; exact not_lt.1 h2) i2, mem_region' h i1 i2, g.symm⟩
  · have l1 := (hx n).2 hd
    have l2 : ‖w n x‖ < 1 := hlt.trans_le hδ1
    obtain ⟨i1, i2⟩ := inv_norm (hp.param n).1 l1 l2
    have e : (w n).symm (w n x) = x := (w n).left_inv hd.1
    have g := glue_eq (coords_swap h) (plumbing_swap hp) l1 l2
    rw [e] at g
    obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) i2
    by_cases h2 : ‖t n / w n x‖ < δ
    · refine Or.inr ⟨n, _, mem_region h i1 i2, m1, by rwa [m2], ?_, g.symm⟩
      rw [m2, norm_div]
      have ht : 0 < ‖t n‖ := norm_pos_iff.2 (hp.param n).1
      have hw : 0 < ‖w n x‖ := ht.trans l1
      rwa [div_div_cancel₀ ht.ne']
    · exact Or.inl ⟨_, mem_core h (not_lt.1 h2) i2, mem_region h i1 i2, g.symm⟩

theorem finmin [Finite ι] (d : ι → ℝ) (hd : ∀ n, 0 < d n) : ∃ δ > 0, ∀ n, δ ≤ d n := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun n => isEmptyElim n⟩
  · obtain ⟨m, hm⟩ := Finite.exists_min d
    exact ⟨d m, hd m, hm⟩

theorem finmin' [Finite ι] (d : ι → ℝ≥0∞) (hd : ∀ n, 0 < d n) : ∃ δ > 0, ∀ n, δ ≤ d n := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun n => isEmptyElim n⟩
  · obtain ⟨m, hm⟩ := Finite.exists_min d
    exact ⟨d m, hd m, hm⟩

theorem chart_away {e : OpenPartialHomeomorph S ℂ} {x₀ : S} (h0 : x₀ ∈ e.source) (h1 : e x₀ = 0)
    {K : Set S} (hK : IsClosed K) (hx : x₀ ∉ K) :
    ∃ δ > 0, ∀ x ∈ K, x ∈ unitDisc e → δ ≤ ‖e x‖ := by
  have h2 : Tendsto e.symm (𝓝 0) (𝓝 x₀) := by
    have h3 := e.continuousAt_symm (e.map_source h0)
    rw [h1] at h3
    have h4 : e.symm 0 = x₀ := by rw [← h1]; exact e.left_inv h0
    have h5 := h3.tendsto
    rwa [h4] at h5
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
    (h2.eventually (hK.isOpen_compl.mem_nhds hx))
  refine ⟨δ, hδ, fun x hxK hxd => ?_⟩
  by_contra hc
  have := h (e x) (by simpa using not_le.1 hc)
  rw [e.left_inv hxd.1] at this
  exact this hxK

theorem away [Finite ι] (h : IsNodeCoordinates a b z w) {K : Set S} (hK : IsClosed K)
    (hn : ∀ x ∈ K, ¬ IsNodal a b x) : ∃ δ > 0, K ⊆ core z w δ := by
  choose d₁ hd₁ h₁ using fun n => chart_away (h.z_center n).1 (h.z_center n).2 hK
    (fun hx => hn _ hx ⟨n, Or.inl rfl⟩)
  choose d₂ hd₂ h₂ using fun n => chart_away (h.w_center n).1 (h.w_center n).2 hK
    (fun hx => hn _ hx ⟨n, Or.inr rfl⟩)
  obtain ⟨δ, hδ, hm⟩ := finmin (fun n => min (d₁ n) (d₂ n)) fun n => lt_min (hd₁ n) (hd₂ n)
  exact ⟨δ, hδ, fun x hx n => ⟨fun hxd => ((hm n).trans (min_le_left _ _)).trans (h₁ n x hx hxd),
    fun hxd => ((hm n).trans (min_le_right _ _)).trans (h₂ n x hx hxd)⟩⟩

theorem core_region {t : ι → ℂ} {δ : ℝ} (ht : ∀ n, ‖t n‖ < δ) :
    core z w δ ⊆ plumbingRegion z w t := fun _ hx n =>
  ⟨fun hd => (ht n).trans_le ((hx n).1 hd), fun hd => (ht n).trans_le ((hx n).2 hd)⟩

theorem core_inj {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X}
    (hp : IsPlumbing z w t ψ) {δ : ℝ} (hδ : 0 < δ) (ht : ∀ n, ‖t n‖ < δ)
    (ht2 : ∀ n, ‖t n‖ < δ * δ) : InjOn ψ (core z w δ) := by
  intro x hx y hy hxy
  rcases (hp.glue x (core_region ht hx) y (core_region ht hy)).1 hxy with h | ⟨n, h | h⟩
  · exact h
  · exfalso
    have h1 := (hx n).1 h.1
    have h2 := (hy n).2 h.2.1
    have h3 := congrArg norm h.2.2
    rw [norm_mul] at h3
    have := mul_le_mul h1 h2 hδ.le (norm_nonneg _)
    linarith [ht2 n]
  · exfalso
    have h1 := (hx n).2 h.1
    have h2 := (hy n).1 h.2.1
    have h3 := congrArg norm h.2.2
    rw [norm_mul] at h3
    have := mul_le_mul h1 h2 hδ.le (norm_nonneg _)
    linarith [ht2 n]

theorem t_small [Finite ι] {t : ℕ → ι → ℂ} (ht : ∀ n, Tendsto (fun ν => t ν n) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ν in atTop, ∀ n, ‖t ν n‖ < δ := by
  rw [eventually_all]
  intro n
  have := (ht n).norm
  rw [norm_zero] at this
  exact this.eventually_lt_const hδ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem jhol_cont [IsManifold 𝓘(ℂ) ω S]
    {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : S → M}
    (hf : IsJHolomorphic J f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  set e := chartAt ℂ x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h1 : ContinuousAt (fun ζ => f (e.symm ζ)) (e x) :=
    ((hf e he).1.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).continuousAt
  have h2 : ContinuousAt (fun y => f (e.symm (e y))) x :=
    ContinuousAt.comp (g := fun ζ => f (e.symm ζ)) h1 (e.continuousAt hx)
  refine h2.congr ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  rw [e.left_inv hy]

/-- convergence on the surface from convergence in charts -/
theorem conv_surface [IsManifold 𝓘(ℂ) ω S] {f : S → M} {Φ : ℕ → S → M}
    (h : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      Tendsto (fun q : ℕ × ℂ ↦ Φ q.1 (e.symm q.2)) (atTop ×ˢ 𝓝 ζ) (𝓝 (f (e.symm ζ))))
    {x : S} (hx : ¬ IsNodal a b x) :
    Tendsto (fun q : ℕ × S => Φ q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  set e := chartAt ℂ x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have h1 := h e he (e x) (e.map_source hxs) (by rwa [e.left_inv hxs])
  rw [e.left_inv hxs] at h1
  have h2 : Tendsto (fun q : ℕ × S => (q.1, e q.2)) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (e x)) :=
    tendsto_id.prodMap (e.continuousAt hxs)
  refine (h1.comp h2).congr' ?_
  have h3 : ∀ᶠ q : ℕ × S in atTop ×ˢ 𝓝 x, q.2 ∈ e.source :=
    tendsto_snd.eventually (e.open_source.mem_nhds hxs)
  filter_upwards [h3] with q hq
  simp only [Function.comp_apply]
  rw [e.left_inv hq]

end

section
open OMA.S_mo_261883 Manifold

theorem small_real {c : ℝ≥0∞} (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ c := by
  obtain ⟨r, _, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  exact ⟨r, by simpa using h1, h2.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}

theorem far {K : Set S} (hK : IsCompact K) {f : S → M} (hfc : Continuous f) {p : M}
    (hp : ∀ x ∈ K, f x ≠ p) {Φ : ℕ → S → M}
    (hΦ : ∀ x ∈ K, Tendsto (fun q : ℕ × S => Φ q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    ∃ ε₁ : ℝ≥0∞, 0 < ε₁ ∧ ∀ᶠ ν in atTop, ∀ x ∈ K, ε₁ ≤ riemannianEDist 𝓘(ℝ, E) p (Φ ν x) := by
  have h1 : (f '' K)ᶜ ∈ 𝓝 p := (hK.image hfc).isClosed.isOpen_compl.mem_nhds (by
    rintro ⟨x, hx, h⟩
    exact hp x hx h)
  obtain ⟨V, hV, hVc, hVs⟩ := exists_mem_nhds_isClosed_subset h1
  obtain ⟨ε₁, h0, hε⟩ := setOfPred_riemannianEDist_lt_subset_nhds' 𝓘(ℝ, E) hV
  refine ⟨ε₁, h0, ?_⟩
  have h2 := unif hK (P := fun ν x => Φ ν x ∈ Vᶜ) fun x hx =>
    (hΦ x hx).eventually (hVc.isOpen_compl.mem_nhds fun h => hVs h ⟨x, hx, rfl⟩)
  filter_upwards [h2] with ν hν x hx
  by_contra hc
  exact hν x hx (hε (not_le.1 hc))

theorem neck_sep [Finite ι] (p : M) (q : ι → M) : ∃ η : ℝ≥0∞, 0 < η ∧ ∀ n, q n ≠ p → ∀ y,
    riemannianEDist 𝓘(ℝ, E) (q n) y < η → η ≤ riemannianEDist 𝓘(ℝ, E) p y := by
  have h : ∀ n, ∃ c : ℝ≥0∞, 0 < c ∧ (q n ≠ p → c ≤ riemannianEDist 𝓘(ℝ, E) p (q n)) := by
    intro n
    by_cases hn : q n = p
    · exact ⟨1, one_pos, fun h => absurd hn h⟩
    · have h1 : {q n}ᶜ ∈ 𝓝 p := isOpen_compl_singleton.mem_nhds (Ne.symm hn)
      obtain ⟨c, h0, hc⟩ := setOfPred_riemannianEDist_lt_subset_nhds' 𝓘(ℝ, E) h1
      refine ⟨c, h0, fun _ => ?_⟩
      by_contra hcon
      exact hc (not_le.1 hcon) rfl
  choose c hc0 hc using h
  obtain ⟨d, hd, hdc⟩ := finmin' c hc0
  refine ⟨d / 2, ENNReal.half_pos hd.ne', fun n hn y hy => ?_⟩
  by_contra hcon
  have h1 : riemannianEDist 𝓘(ℝ, E) p (q n) < d / 2 + d / 2 :=
    (riemannianEDist_triangle (y := y)).trans_lt (ENNReal.add_lt_add (not_le.1 hcon)
      (by rw [riemannianEDist_comm]; exact hy))
  rw [ENNReal.add_halves] at h1
  exact absurd ((hdc n).trans (hc n hn)) (not_le.2 h1)

variable [IsManifold 𝓘(ℂ) ω S] [CompactSpace S] [T2Space S] [Finite ι]
  {a b : ι → S} {z w : ι → OpenPartialHomeomorph S ℂ}
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [CompactSpace S] [T2Space S] [Finite ι] in
theorem loc_disc (p : M)
    (hJ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x)))
    (hJ2 : ∀ x v, J x (J x v) = -v)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y : E, B ((Jat J p) x) y = - B x ((Jat J p) y))
    {f : S → M} (hf : IsJHolomorphic J f) {Φ : ℕ → S → M}
    (hconv : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      Tendsto (fun q : ℕ × ℂ ↦ Φ q.1 (e.symm q.2)) (atTop ×ˢ 𝓝 ζ) (𝓝 (f (e.symm ζ))) ∧
      ∀ y₀ : M, f (e.symm ζ) ∈ (extChartAt 𝓘(ℝ, E) y₀).source →
        SmoothConvAt (fun ν ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (Φ ν (e.symm ξ)))
          (fun ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (f (e.symm ξ))) ζ)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (ζ₀ : ℂ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hball : ∀ ζ : ℂ, ‖ζ‖ < R₀ → ζ₀ + ζ ∈ e.target)
    (h0 : f (e.symm ζ₀) = p)
    (hnn : ∀ ζ : ℂ, 0 < ‖ζ‖ → ‖ζ‖ < R₀ → ¬ IsNodal a b (e.symm (ζ₀ + ζ)) ∧
      f (e.symm (ζ₀ + ζ)) ≠ p) :
    ∃ R₁ > 0, R₁ < R₀ ∧ ∀ R ≤ R₁, ∀ δ > 0, ∀ᶠ ν in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      ∀ s ∈ Ioc (0:ℝ) 1, δ ≤ s * ‖ζ‖ →
        riemannianEDist 𝓘(ℝ, E) p (Φ ν (e.symm (ζ₀ + s • ζ)))
          ≤ riemannianEDist 𝓘(ℝ, E) p (Φ ν (e.symm (ζ₀ + ζ))) := by
  obtain ⟨hs, hCR⟩ := hf e he
  have htr : ∀ ζ : ℂ, HasFDerivAt (fun ζ : ℂ => ζ₀ + ζ) (ContinuousLinearMap.id ℝ ℂ) ζ :=
    fun ζ => (hasFDerivAt_id ζ).const_add ζ₀
  have htc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun ζ : ℂ => ζ₀ + ζ) :=
    (contDiff_const.add contDiff_id).contMDiff
  refine disc_mono p J hJ hJ2 B hsymm hpos hskew (fun ζ => f (e.symm (ζ₀ + ζ))) hR₀ ?_ ?_
    (by simpa using h0) ?_ (fun ν ζ => Φ ν (e.symm (ζ₀ + ζ))) ?_
  · exact hs.comp htc.contMDiffOn fun ζ hζ => hball ζ (by simpa using hζ)
  · intro ζ hζ v
    have hζ' := hball ζ (by simpa using hζ)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (e.symm ζ)) (ζ₀ + ζ) :=
      (hs.contMDiffAt (e.open_target.mem_nhds hζ')).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun ζ : ℂ => ζ₀ + ζ) ζ
      (ContinuousLinearMap.id ℝ ℂ) := (htr ζ).hasMFDerivAt
    have h3 : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (e.symm (ζ₀ + ζ))) ζ v
        = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (e.symm ζ)) (ζ₀ + ζ) v := by
      intro v
      have h4 := (HasMFDerivAt.comp ζ h1.hasMFDerivAt h2).mfderiv
      exact congrArg (fun L => L v) h4
    rw [h3, h3]
    exact hCR _ hζ' v
  · intro ζ hζ hζ0
    exact (hnn ζ (norm_pos_iff.2 hζ0) (by simpa using hζ)).2
  · intro ζ hζ hζR
    have hζ' := hball ζ hζR
    obtain ⟨c1, c2⟩ := hconv e he _ hζ' (hnn ζ hζ hζR).1
    have ht : Tendsto (fun q : ℕ × ℂ => (q.1, ζ₀ + q.2)) (atTop ×ˢ 𝓝 ζ)
        (atTop ×ˢ 𝓝 (ζ₀ + ζ)) :=
      tendsto_id.prodMap ((continuous_const.add continuous_id).tendsto ζ)
    refine ⟨c1.comp ht, fun hsrc => ?_⟩
    have c3 := (c2 p hsrc 1).comp ht
    have c4 := fderiv_tendsto (l := atTop ×ˢ 𝓝 ζ)
      (g := fun q : ℕ × ℂ => fun ξ => extChartAt 𝓘(ℝ, E) p (Φ q.1 (e.symm ξ)))
      (x := fun q => ζ₀ + q.2) (g₀ := fun ξ => extChartAt 𝓘(ℝ, E) p (f (e.symm ξ)))
      (x₀ := ζ₀ + ζ) c3
    have e1 : ∀ (h : ℂ → E) (x : ℂ), fderiv ℝ (fun ξ => h (ζ₀ + ξ)) x = fderiv ℝ h (ζ₀ + x) :=
      fun h x => fderiv_comp_add_left ζ₀
    rw [e1 (fun ξ => extChartAt 𝓘(ℝ, E) p (f (e.symm ξ))) ζ]
    refine c4.congr fun q => ?_
    exact (e1 (fun ξ => extChartAt 𝓘(ℝ, E) p (Φ q.1 (e.symm ξ))) q.2).symm

variable {C : ℕ → Type*} [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]

theorem smooth_case (p : M)
    (hJ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x)))
    (hJ2 : ∀ x v, J x (J x v) = -v)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y : E, B ((Jat J p) x) y = - B x ((Jat J p) y))
    {f : S → M} (hf : IsJHolomorphic J f) {fν : ∀ ν, C ν → M} (hfc : ∀ ν, Continuous (fν ν))
    (hfi : ∀ ν, Function.Injective (fν ν))
    (hinj : ∀ x y, f x = f y → x = y ∨ (IsNodal a b x ∧ IsNodal a b y))
    {t : ℕ → ι → ℂ} {ψ : ∀ ν, S → C ν} (hc : IsNodeCoordinates a b z w)
    (ht : ∀ n, Tendsto (fun ν ↦ t ν n) atTop (𝓝 0))
    (hpl : ∀ᶠ ν in atTop, IsPlumbing z w (t ν) (ψ ν))
    (hconv : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      Tendsto (fun q : ℕ × ℂ ↦ fν q.1 (ψ q.1 (e.symm q.2))) (atTop ×ˢ 𝓝 ζ) (𝓝 (f (e.symm ζ))) ∧
      ∀ y₀ : M, f (e.symm ζ) ∈ (extChartAt 𝓘(ℝ, E) y₀).source →
        SmoothConvAt (fun ν ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (fν ν (ψ ν (e.symm ξ))))
          (fun ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (f (e.symm ξ))) ζ)
    (hneck : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n,
      ∀ x ∈ plumbingRegion z w (t ν), x ∈ unitDisc (z n) → ‖z n x‖ < δ → ‖t ν n‖ / ‖z n x‖ < δ →
        riemannianEDist 𝓘(ℝ, E) (f (a n)) (fν ν (ψ ν x)) < η)
    (x₀ : S) (hx₀ : ¬ IsNodal a b x₀) (hx₀p : f x₀ = p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ᶠ ν in atTop, ContractibleSpace
      ↥({x | riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal ε} ∩ range (fν ν)) := by
  have hfcont := jhol_cont hf
  have hsurf : ∀ x, ¬ IsNodal a b x →
      Tendsto (fun q : ℕ × S => fν q.1 (ψ q.1 q.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := fun x hx =>
    conv_surface (Φ := fun ν x => fν ν (ψ ν x)) (fun e he ζ hζ hn => (hconv e he ζ hζ hn).1) hx
  -- the coordinate disc at `x₀`
  set e := chartAt ℂ x₀
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas x₀
  have hxs : x₀ ∈ e.source := mem_chart_source ℂ x₀
  set ζ₀ := e x₀
  have hex : e.symm ζ₀ = x₀ := e.left_inv hxs
  have hnodal : IsClosed {x | IsNodal a b x} := by
    have : {x | IsNodal a b x} = range a ∪ range b := by
      ext x
      constructor
      · rintro ⟨n, rfl | rfl⟩
        · exact Or.inl ⟨n, rfl⟩
        · exact Or.inr ⟨n, rfl⟩
      · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
        · exact ⟨n, Or.inl rfl⟩
        · exact ⟨n, Or.inr rfl⟩
    rw [this]
    exact ((finite_range a).union (finite_range b)).isClosed
  obtain ⟨R₀, hR₀, hR₀'⟩ : ∃ R₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < R₀ → ζ₀ + ζ ∈ e.target ∧
      ¬ IsNodal a b (e.symm (ζ₀ + ζ)) := by
    have h1 : ∀ᶠ ξ in 𝓝 ζ₀, ξ ∈ e.target ∧ ¬ IsNodal a b (e.symm ξ) := by
      have h2 : Tendsto e.symm (𝓝 ζ₀) (𝓝 x₀) := by
        have := (e.continuousAt_symm (e.map_source hxs)).tendsto
        rwa [hex] at this
      have h3 : ∀ᶠ ξ in 𝓝 ζ₀, ξ ∈ e.target := e.open_target.mem_nhds (e.map_source hxs)
      exact h3.and (h2.eventually (hnodal.isOpen_compl.mem_nhds hx₀))
    obtain ⟨R₀, h0, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨R₀, h0, fun ζ hζ => h _ (by simpa using hζ)⟩
  have hinvg : ∀ ζ : ℂ, ‖ζ‖ < R₀ → e (e.symm (ζ₀ + ζ)) = ζ₀ + ζ := fun ζ hζ =>
    e.right_inv (hR₀' ζ hζ).1
  obtain ⟨R, hR, hRR₀, hmono⟩ := loc_disc p hJ hJ2 B hsymm hpos hskew hf
    (Φ := fun ν x => fν ν (ψ ν x)) hconv he ζ₀ hR₀ (fun ζ hζ => (hR₀' ζ hζ).1)
    (by rw [hex]; exact hx₀p) (by
      intro ζ hζ hζR
      refine ⟨(hR₀' ζ hζR).2, fun hcon => ?_⟩
      rcases hinj _ _ (hcon.trans hx₀p.symm) with h | h
      · have h1 := hinvg ζ hζR
        rw [h] at h1
        have h2 : ζ = 0 := by simpa [ζ₀] using h1.symm
        rw [h2, norm_zero] at hζ
        exact lt_irrefl _ hζ
      · exact hx₀ h.2)
  set g : ℂ → S := fun ζ => e.symm (ζ₀ + ζ) with hg
  have hgc : ContinuousOn g (closedBall 0 R) := by
    refine e.continuousOn_symm.comp (by fun_prop) fun ζ hζ => ?_
    exact (hR₀' ζ ((mem_closedBall_zero_iff.1 hζ).trans_lt hRR₀)).1
  have hgn : ∀ ζ ∈ closedBall (0:ℂ) R, ¬ IsNodal a b (g ζ) := fun ζ hζ =>
    (hR₀' ζ ((mem_closedBall_zero_iff.1 hζ).trans_lt hRR₀)).2
  have hgi : InjOn g (closedBall 0 R) := by
    intro ζ hζ ξ hξ h
    have h1 := congrArg e h
    simp only [hg] at h1
    rw [hinvg ζ ((mem_closedBall_zero_iff.1 hζ).trans_lt hRR₀),
      hinvg ξ ((mem_closedBall_zero_iff.1 hξ).trans_lt hRR₀)] at h1
    exact add_left_cancel h1
  have hg0 : g 0 = x₀ := by simp [hg, hex]
  set U : Set S := e.source ∩ e ⁻¹' ball ζ₀ R
  have hUo : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  -- separation from the necks
  obtain ⟨η, hη, hsep⟩ := neck_sep (E := E) p (fun n => f (a n))
  have hfa : ∀ n, f (a n) ≠ p := by
    intro n hn
    rcases hinj _ _ (hn.trans hx₀p.symm) with h | h
    · exact hx₀ ⟨n, Or.inl h.symm⟩
    · exact hx₀ h.2
  obtain ⟨δ₀, hδ₀, hN⟩ := hneck η hη
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hK' : IsCompact (core z w δ ∩ Uᶜ) :=
    ((core_closed hδ1).inter hUo.isClosed_compl).isCompact
  obtain ⟨ε₁, hε₁, hfar⟩ := far (E := E) hK' hfcont (p := p) (by
      rintro x ⟨hx1, hx2⟩ hcon
      rcases hinj _ _ (hcon.trans hx₀p.symm) with h | h
      · exact hx2 (h ▸ ⟨hxs, mem_ball_self hR⟩)
      · exact hx₀ h.2) (Φ := fun ν x => fν ν (ψ ν x))
    (fun x hx => hsurf x (core_not_nodal hc hδ hx.1))
  obtain ⟨ε₀, hε₀, hε₀'⟩ := small_real (lt_min hη hε₁)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hεlt : ENNReal.ofReal ε < min η ε₁ :=
    ((ENNReal.ofReal_lt_ofReal_iff hε₀).2 hε.2).trans_le hε₀'
  -- a small disc is mapped into the ball
  obtain ⟨O, hOs, hOo, hpO⟩ := mem_nhds_iff.1
    (eventually_riemannianEDist_lt 𝓘(ℝ, E) p (ENNReal.ofReal_pos.2 hε.1))
  obtain ⟨δ', hδ', hδO⟩ : ∃ δ' > 0, ∀ ζ : ℂ, ‖ζ‖ < δ' → f (g ζ) ∈ O := by
    have h1 : ContinuousAt (fun ζ => f (g ζ)) 0 :=
      hfcont.continuousAt.comp (hgc.continuousAt (closedBall_mem_nhds _ hR))
    have h2 : O ∈ 𝓝 (f (g 0)) := by rw [hg0, hx₀p]; exact hOo.mem_nhds hpO
    obtain ⟨δ', h3, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually h2)
    exact ⟨δ', h3, fun ζ hζ => h4 ζ (by simpa using hζ)⟩
  set δ₂ := min (δ' / 2) R
  have hδ₂ : 0 < δ₂ := lt_min (by positivity) hR
  have hδ₂R : closedBall (0:ℂ) δ₂ ⊆ closedBall 0 R := closedBall_subset_closedBall (min_le_right _ _)
  have E1 := unif ((isCompact_closedBall (0:ℂ) δ₂).image_of_continuousOn (hgc.mono hδ₂R))
    (P := fun ν x => fν ν (ψ ν x) ∈ O) (by
      rintro _ ⟨ζ, hζ, rfl⟩
      refine (hsurf _ (hgn ζ (hδ₂R hζ))).eventually (hOo.mem_nhds (hδO ζ ?_))
      have h1 := mem_closedBall_zero_iff.1 hζ
      have h2 : δ₂ ≤ δ' / 2 := min_le_left _ _
      linarith)
  have hD := (isCompact_closedBall (0:ℂ) R).image_of_continuousOn hgc
  obtain ⟨δD, hδD, hDcore⟩ := away hc hD.isClosed (by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hgn ζ hζ)
  filter_upwards [E1, hmono R le_rfl δ₂ hδ₂, hN, hfar, hpl, t_small ht hδD,
    t_small ht (mul_pos hδD hδD)] with ν h1 h2 h3 h4 h5 h6 h7
  set G : ℂ → M := fun ζ => fν ν (ψ ν (g ζ))
  have hreg : ∀ ζ ∈ closedBall (0:ℂ) R, g ζ ∈ plumbingRegion z w (t ν) := fun ζ hζ =>
    core_region h6 (hDcore ⟨ζ, hζ, rfl⟩)
  have hGc : ContinuousOn G (closedBall 0 R) :=
    (hfc ν).comp_continuousOn ((h5.localDiffeo.contMDiffOn.continuousOn).comp hgc hreg)
  have hGi : InjOn G (closedBall 0 R) := fun ζ hζ ξ hξ h =>
    hgi hζ hξ (core_inj h5 hδD h6 h7 (hDcore ⟨ζ, hζ, rfl⟩) (hDcore ⟨ξ, hξ, rfl⟩) (hfi ν h))
  set A : Set ℂ := {ζ | ζ ∈ closedBall (0:ℂ) R ∧
    riemannianEDist 𝓘(ℝ, E) p (G ζ) < ENNReal.ofReal ε} with hA
  have hsm : ∀ ζ : ℂ, ‖ζ‖ ≤ δ₂ → riemannianEDist 𝓘(ℝ, E) p (G ζ) < ENNReal.ofReal ε :=
    fun ζ hζ => hOs (h1 _ ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩)
  haveI : ContractibleSpace A := by
    refine star_contractible ⟨mem_closedBall_self hR.le, hsm 0 (by simp [hδ₂.le])⟩ ?_
    rintro ζ ⟨hζ1, hζ2⟩ s hs
    have hn : ‖s • ζ‖ = s * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1.le]
    have hζR := mem_closedBall_zero_iff.1 hζ1
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hn]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hζR
    · rcases le_total (s * ‖ζ‖) δ₂ with h | h
      · exact hsm _ (by rwa [hn])
      · exact (h2 ζ hζR s hs h).trans_lt hζ2
  obtain ⟨φ⟩ := homeo_image (isCompact_closedBall (0:ℂ) R) (A := A) (fun ζ hζ => hζ.1) hGc hGi
    (T := {x | riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal ε} ∩ range (fν ν)) (by
      apply Subset.antisymm
      · rintro _ ⟨ζ, hζ, rfl⟩
        exact ⟨hζ.2, ⟨_, rfl⟩⟩
      · rintro _ ⟨hy, ⟨c, rfl⟩⟩
        have hy : riemannianEDist 𝓘(ℝ, E) p (fν ν c) < ENNReal.ofReal ε := hy
        rcases cover hc h5 hδ1 c with ⟨x, hx, -, rfl⟩ | ⟨n, x, hx, hxd, l1, l2, rfl⟩
        · by_cases hxU : x ∈ U
          · have e1 : g (e x - ζ₀) = x := by
              simp only [hg, add_sub_cancel]
              exact e.left_inv hxU.1
            refine ⟨e x - ζ₀, ⟨?_, ?_⟩, ?_⟩
            · have := mem_ball_iff_norm.1 hxU.2
              exact mem_closedBall_zero_iff.2 this.le
            · show riemannianEDist 𝓘(ℝ, E) p (fν ν (ψ ν (g (e x - ζ₀)))) < _
              rw [e1]; exact hy
            · show fν ν (ψ ν (g (e x - ζ₀))) = _
              rw [e1]
          · exact absurd (h4 x ⟨hx, hxU⟩) (not_le.2 (hy.trans (hεlt.trans_le (min_le_right _ _))))
        · have := hsep n (hfa n) _ (h3 n x hx hxd (l1.trans_le (min_le_left _ _))
            (l2.trans_le (min_le_left _ _)))
          exact absurd this (not_le.2 (hy.trans (hεlt.trans_le (min_le_left _ _)))))
  exact φ.symm.contractibleSpace

theorem node_case (p : M)
    (hJ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x)))
    (hJ2 : ∀ x v, J x (J x v) = -v)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hskew : ∀ x y : E, B ((Jat J p) x) y = - B x ((Jat J p) y))
    {f : S → M} (hf : IsJHolomorphic J f) {fν : ∀ ν, C ν → M} (hfc : ∀ ν, Continuous (fν ν))
    (hfi : ∀ ν, Function.Injective (fν ν))
    (hinj : ∀ x y, f x = f y → x = y ∨ (IsNodal a b x ∧ IsNodal a b y))
    {t : ℕ → ι → ℂ} {ψ : ∀ ν, S → C ν} (hc : IsNodeCoordinates a b z w)
    (ht : ∀ n, Tendsto (fun ν ↦ t ν n) atTop (𝓝 0))
    (hpl : ∀ᶠ ν in atTop, IsPlumbing z w (t ν) (ψ ν))
    (hconv : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      Tendsto (fun q : ℕ × ℂ ↦ fν q.1 (ψ q.1 (e.symm q.2))) (atTop ×ˢ 𝓝 ζ) (𝓝 (f (e.symm ζ))) ∧
      ∀ y₀ : M, f (e.symm ζ) ∈ (extChartAt 𝓘(ℝ, E) y₀).source →
        SmoothConvAt (fun ν ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (fν ν (ψ ν (e.symm ξ))))
          (fun ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (f (e.symm ξ))) ζ)
    (hneck : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n,
      ∀ x ∈ plumbingRegion z w (t ν), x ∈ unitDisc (z n) → ‖z n x‖ < δ → ‖t ν n‖ / ‖z n x‖ < δ →
        riemannianEDist 𝓘(ℝ, E) (f (a n)) (fν ν (ψ ν x)) < η)
    (m : ι) (hma : f (a m) = p) (hmb : f (b m) = p) (hmu : ∀ n, f (a n) = p → n = m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ᶠ ν in atTop, Nonempty (ContinuousMap.HomotopyEquiv
      ↥({x | riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal ε} ∩ range (fν ν)) Circle) := by
  have hfcont := jhol_cont hf
  have hsurf : ∀ x, ¬ IsNodal a b x →
      Tendsto (fun q : ℕ × S => fν q.1 (ψ q.1 q.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := fun x hx =>
    conv_surface (Φ := fun ν x => fν ν (ψ ν x)) (fun e he ζ hζ hn => (hconv e he ζ hζ hn).1) hx
  have hfp : ∀ x, ¬ IsNodal a b x → f x ≠ p := by
    intro x hx hcon
    rcases hinj _ _ (hcon.trans hma.symm) with h | h
    · exact hx ⟨m, Or.inl h⟩
    · exact hx h.1
  -- radial monotonicity on both branches
  have hz0 : (z m).symm 0 = a m := by
    rw [← (hc.z_center m).2]; exact (z m).left_inv (hc.z_center m).1
  have hw0 : (w m).symm 0 = b m := by
    rw [← (hc.w_center m).2]; exact (w m).left_inv (hc.w_center m).1
  obtain ⟨Rz, hRz, hRz1, hmz⟩ := loc_disc p hJ hJ2 B hsymm hpos hskew hf
    (Φ := fun ν x => fν ν (ψ ν x)) hconv (hc.z_mem m) 0 one_pos
    (fun ζ hζ => hc.z_target m (by simpa using hζ.le)) (by rw [hz0, hma]) (by
      intro ζ hζ hζ1
      rw [zero_add]
      have := core_not_nodal hc hζ (mem_core hc (n := m) le_rfl hζ1)
      exact ⟨this, hfp _ this⟩)
  obtain ⟨Rw, hRw, hRw1, hmw⟩ := loc_disc p hJ hJ2 B hsymm hpos hskew hf
    (Φ := fun ν x => fν ν (ψ ν x)) hconv (hc.w_mem m) 0 one_pos
    (fun ζ hζ => hc.w_target m (by simpa using hζ.le)) (by rw [hw0, hmb]) (by
      intro ζ hζ hζ1
      rw [zero_add]
      have := core_not_nodal hc hζ (mem_core' hc (n := m) le_rfl hζ1)
      exact ⟨this, hfp _ this⟩)
  simp only [zero_add] at hmz hmw
  set R := min Rz Rw
  have hR : 0 < R := lt_min hRz hRw
  have hR1 : R < 1 := (min_le_left _ _).trans_lt hRz1
  set Uz : Set S := (z m).source ∩ (z m) ⁻¹' ball 0 R
  set Uw : Set S := (w m).source ∩ (w m) ⁻¹' ball 0 R
  have hUo : IsOpen (Uz ∪ Uw) :=
    ((z m).isOpen_inter_preimage isOpen_ball).union ((w m).isOpen_inter_preimage isOpen_ball)
  -- separation from the other necks
  obtain ⟨η, hη, hsep⟩ := neck_sep (E := E) p (fun n => f (a n))
  obtain ⟨δ₀, hδ₀, hN⟩ := hneck η hη
  set δ := min δ₀ R
  have hδ : 0 < δ := lt_min hδ₀ hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδ1 : δ ≤ 1 := hδR.trans hR1.le
  have hK' : IsCompact (core z w δ ∩ (Uz ∪ Uw)ᶜ) :=
    ((core_closed hδ1).inter hUo.isClosed_compl).isCompact
  obtain ⟨ε₁, hε₁, hfar⟩ := far (E := E) hK' hfcont (p := p)
    (fun x hx => hfp x (core_not_nodal hc hδ hx.1)) (Φ := fun ν x => fν ν (ψ ν x))
    (fun x hx => hsurf x (core_not_nodal hc hδ hx.1))
  obtain ⟨ε₀, hε₀, hε₀'⟩ := small_real (lt_min hη hε₁)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hεlt : ENNReal.ofReal ε < min η ε₁ :=
    ((ENNReal.ofReal_lt_ofReal_iff hε₀).2 hε.2).trans_le hε₀'
  obtain ⟨δ₂, hδ₂, hN₂⟩ := hneck (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε.1)
  set δ₃ := min δ₂ R
  have hδ₃ : 0 < δ₃ := lt_min hδ₂ hR
  have hδ₃₂ : δ₃ ≤ δ₂ := min_le_left _ _
  have hδ₃R : δ₃ ≤ R := min_le_right _ _
  filter_upwards [hmz R (min_le_left _ _) δ₃ hδ₃, hmw R (min_le_right _ _) δ₃ hδ₃, hN, hN₂, hfar,
    hpl, t_small ht (mul_pos hδ₃ hδ₃), t_small ht (mul_pos hδ hR)]
    with ν h1 h2 h3 h4 h5 h6 h7 h8
  set T := t ν m
  set τ := ‖T‖ with hτdef
  have hT0 : T ≠ 0 := (h6.param m).1
  have hτ : 0 < τ := norm_pos_iff.2 hT0
  have hτ3 : τ < δ₃ * δ₃ := h7 m
  have hτδ : τ < δ * R := h8 m
  set ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.2 hτ
  have hρ2 : ρ * ρ = τ := Real.mul_self_sqrt hτ.le
  have hρ3 : ρ < δ₃ := by nlinarith
  have hρR : ρ < R := hρ3.trans_le hδ₃R
  have hτρ : τ < ρ := by nlinarith
  have hτdivρ : τ / ρ = ρ := by rw [← hρ2]; field_simp
  have hτR : τ / R ≤ ρ := by rw [div_le_iff₀ hR, ← hρ2]; gcongr
  have hτltR : τ < τ / R := by rw [lt_div_iff₀ hR]; nlinarith
  set Fz : ℂ → M := fun ζ => fν ν (ψ ν ((z m).symm ζ))
  set Fw : ℂ → M := fun ζ => fν ν (ψ ν ((w m).symm ζ))
  have hglue : ∀ ζ : ℂ, τ < ‖ζ‖ → ‖ζ‖ < 1 → Fz ζ = Fw (T / ζ) := fun ζ k1 k2 =>
    congrArg (fν ν) (glue_eq hc h6 k1 k2)
  have hneckB : ∀ ζ : ℂ, τ < ‖ζ‖ → ‖ζ‖ < 1 → ‖ζ‖ < δ₂ → τ / ‖ζ‖ < δ₂ →
      riemannianEDist 𝓘(ℝ, E) p (Fz ζ) < ENNReal.ofReal ε := by
    intro ζ k1 k2 k3 k4
    obtain ⟨m1, m2⟩ := disc_mk (hc.z_target m) k2
    have := h4 m _ (mem_region hc k1 k2) m1 (by rwa [m2]) (by rwa [m2])
    rwa [hma] at this
  set KA : Set ℂ := {ζ | τ / R ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R}
  have hKA : IsCompact KA := by
    refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset ?_ fun ζ hζ => by simpa using hζ.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKA1 : ∀ ζ ∈ KA, τ < ‖ζ‖ ∧ ‖ζ‖ < 1 := fun ζ hζ =>
    ⟨hτltR.trans_le hζ.1, hζ.2.trans_lt hR1⟩
  have hFc : ContinuousOn Fz KA := by
    refine (hfc ν).comp_continuousOn ((h6.localDiffeo.contMDiffOn.continuousOn).comp
      ((z m).continuousOn_symm.mono fun ζ hζ => ?_) fun ζ hζ => ?_)
    · exact hc.z_target m (by simpa using (hKA1 ζ hζ).2.le)
    · exact mem_region hc (hKA1 ζ hζ).1 (hKA1 ζ hζ).2
  have hFi : InjOn Fz KA := by
    intro ζ hζ ξ hξ h
    obtain ⟨m1, m2⟩ := disc_mk (hc.z_target m) (hKA1 ζ hζ).2
    obtain ⟨k1, k2⟩ := disc_mk (hc.z_target m) (hKA1 ξ hξ).2
    rcases (h6.glue _ (mem_region hc (hKA1 ζ hζ).1 (hKA1 ζ hζ).2) _
      (mem_region hc (hKA1 ξ hξ).1 (hKA1 ξ hξ).2)).1 (hfi ν h) with h' | ⟨n, h' | h'⟩
    · rw [← m2, h', k2]
    · exact absurd h'.2.1 (disjoint_left.1 (hc.disjoint_zw m n) k1)
    · exact absurd h'.1 (disjoint_left.1 (hc.disjoint_zw m n) m1)
  set A : Set ℂ := {ζ | ζ ∈ KA ∧ riemannianEDist 𝓘(ℝ, E) p (Fz ζ) < ENNReal.ofReal ε}
  have hcirc : Nonempty (ContinuousMap.HomotopyEquiv A Circle) := by
    refine annulus_circle hρ ?_ ?_ ?_
    · rintro ⟨⟨h0, -⟩, -⟩
      rw [norm_zero] at h0
      have : 0 < τ / R := by positivity
      linarith
    · intro ζ hζ
      refine ⟨⟨by rw [hζ]; exact hτR, by rw [hζ]; exact hρR.le⟩, hneckB ζ (by rw [hζ]; exact hτρ)
        (by rw [hζ]; exact hρR.trans hR1) (by rw [hζ]; exact hρ3.trans_le hδ₃₂) ?_⟩
      rw [hζ, hτdivρ]
      exact hρ3.trans_le hδ₃₂
    · rintro ζ ⟨hζ1, hζ2⟩ s hs hsm
      have hn : ‖s • ζ‖ = s * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
      have hζ0 : 0 < ‖ζ‖ := hτ.trans (hKA1 ζ hζ1).1
      rcases le_total ρ ‖ζ‖ with hle | hle
      · rw [uIcc_of_le hle] at hsm
        have hs1 : s ≤ 1 := by
          have := hsm.2
          rw [hn] at this
          by_contra hcon
          nlinarith [not_le.1 hcon]
        have hmem : s • ζ ∈ KA := ⟨hτR.trans hsm.1, hsm.2.trans hζ1.2⟩
        refine ⟨hmem, ?_⟩
        rcases le_or_gt δ₃ (s * ‖ζ‖) with h | h
        · exact (h1 ζ hζ1.2 s ⟨hs, hs1⟩ h).trans_lt hζ2
        · refine hneckB _ (hKA1 _ hmem).1 (hKA1 _ hmem).2 (by rw [hn]; exact h.trans_le hδ₃₂) ?_
          calc τ / ‖s • ζ‖ ≤ τ / ρ := by gcongr; exact hsm.1
            _ = ρ := hτdivρ
            _ < δ₂ := hρ3.trans_le hδ₃₂
      · rw [uIcc_of_ge hle] at hsm
        have hs1 : 1 ≤ s := by
          have := hsm.1
          rw [hn] at this
          by_contra hcon
          nlinarith [not_le.1 hcon]
        have hmem : s • ζ ∈ KA := ⟨hζ1.1.trans hsm.1, hsm.2.trans hρR.le⟩
        refine ⟨hmem, ?_⟩
        have hξ : T / (s • ζ) = s⁻¹ • (T / ζ) := by
          rw [Complex.real_smul, Complex.real_smul]
          have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
          have : ζ ≠ 0 := norm_pos_iff.1 hζ0
          push_cast
          field_simp
        have hξn : ‖T / ζ‖ = τ / ‖ζ‖ := norm_div _ _
        have e1 := hglue ζ (hKA1 _ hζ1).1 (hKA1 _ hζ1).2
        have e2 := hglue _ (hKA1 _ hmem).1 (hKA1 _ hmem).2
        rcases le_or_gt δ₃ (s⁻¹ * ‖T / ζ‖) with h | h
        · have h9 := h2 (T / ζ) (by
            rw [hξn, div_le_iff₀ hζ0]
            have := hζ1.1
            rw [div_le_iff₀ hR] at this
            linarith) s⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ hs1⟩ h
          rw [e2, hξ]
          rw [e1] at hζ2
          exact h9.trans_lt hζ2
        · refine hneckB _ (hKA1 _ hmem).1 (hKA1 _ hmem).2
            (hsm.2.trans_lt (hρ3.trans_le hδ₃₂)) ?_
          have : τ / ‖s • ζ‖ = s⁻¹ * ‖T / ζ‖ := by rw [hn, hξn]; field_simp
          rw [this]
          exact h.trans_le hδ₃₂
  obtain ⟨φ⟩ := homeo_image hKA (A := A) (fun ζ hζ => hζ.1) hFc hFi
    (T := {x | riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal ε} ∩ range (fν ν)) (by
      apply Subset.antisymm
      · rintro _ ⟨ζ, hζ, rfl⟩
        exact ⟨hζ.2, ⟨_, rfl⟩⟩
      · rintro _ ⟨hy, ⟨c, rfl⟩⟩
        have hy : riemannianEDist 𝓘(ℝ, E) p (fν ν c) < ENNReal.ofReal ε := hy
        rcases cover hc h6 hδ1 c with ⟨x, hx, -, rfl⟩ | ⟨n, x, hx, hxd, l1, l2, rfl⟩
        · by_cases hxU : x ∈ Uz ∪ Uw
          · rcases hxU with hxU | hxU
            · have k1 : ‖z m x‖ < R := by simpa using hxU.2
              have k2 : δ ≤ ‖z m x‖ := (hx m).1 ⟨hxU.1, by simpa using k1.trans hR1⟩
              have e1 : Fz (z m x) = fν ν (ψ ν x) := by
                show fν ν (ψ ν ((z m).symm (z m x))) = _
                rw [(z m).left_inv hxU.1]
              refine ⟨z m x, ⟨⟨?_, k1.le⟩, by rw [e1]; exact hy⟩, e1⟩
              rw [div_le_iff₀ hR]
              exact hτδ.le.trans (by gcongr)
            · have k1 : ‖w m x‖ < R := by simpa using hxU.2
              have k2 : δ ≤ ‖w m x‖ := (hx m).2 ⟨hxU.1, by simpa using k1.trans hR1⟩
              have k0 : 0 < ‖w m x‖ := hδ.trans_le k2
              have k3 : τ < ‖w m x‖ := by nlinarith
              have g1 := glue_eq (coords_swap hc) (plumbing_swap h6) k3 (k1.trans hR1)
              rw [(w m).left_inv hxU.1] at g1
              have e1 : Fz (T / w m x) = fν ν (ψ ν x) := congrArg (fν ν) g1.symm
              refine ⟨T / w m x, ⟨⟨?_, ?_⟩, by rw [e1]; exact hy⟩, e1⟩
              · rw [norm_div]; gcongr
              · rw [norm_div, div_le_iff₀ k0]
                calc τ ≤ δ * R := hτδ.le
                  _ ≤ ‖w m x‖ * R := by gcongr
                  _ = _ := mul_comm _ _
          · exact absurd (h5 x ⟨hx, hxU⟩) (not_le.2 (hy.trans (hεlt.trans_le (min_le_right _ _))))
        · by_cases hnp : f (a n) = p
          · obtain rfl := hmu n hnp
            have k0 : 0 < ‖z n x‖ := (norm_nonneg _).trans_lt ((hx n).1 hxd)
            have e1 : Fz (z n x) = fν ν (ψ ν x) := by
              show fν ν (ψ ν ((z n).symm (z n x))) = _
              rw [(z n).left_inv hxd.1]
            refine ⟨z n x, ⟨⟨?_, l1.le.trans hδR⟩, by rw [e1]; exact hy⟩, e1⟩
            have l3 : τ / ‖z n x‖ < R := l2.trans_le hδR
            rw [div_lt_iff₀ k0] at l3
            rw [div_le_iff₀ hR]
            linarith
          · have := hsep n hnp _ (h3 n x hx hxd (l1.trans_le (min_le_left _ _))
              (l2.trans_le (min_le_left _ _)))
            exact absurd this (not_le.2 (hy.trans (hεlt.trans_le (min_le_left _ _)))))
  obtain ⟨H⟩ := hcirc
  exact ⟨φ.symm.toHomotopyEquiv.trans H⟩

end

section
open OMA.S_mo_261883

/-- points identified in the nodal curve -/
theorem glued {S ι : Type*} {a b : ι → S} (hab : Function.Injective (Sum.elim a b)) {x y : S}
    (h : Relation.EqvGen (NodeRel a b) x y) :
    x = y ∨ (∃ n, x = a n ∧ y = b n) ∨ (∃ n, x = b n ∧ y = a n) := by
  have hne : ∀ m n, a m ≠ b n := fun m n h => by
    have := @hab (Sum.inl m) (Sum.inr n) h
    simp at this
  have ha : ∀ m n, a m = a n → m = n := fun m n h => by
    simpa using @hab (Sum.inl m) (Sum.inl n) h
  have hb : ∀ m n, b m = b n → m = n := fun m n h => by
    simpa using @hab (Sum.inr m) (Sum.inr n) h
  induction h with
  | rel x y h => exact Or.inr (Or.inl h)
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with h | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨n, h2, h1⟩)
    · exact Or.inr (Or.inl ⟨n, h2, h1⟩)
  | trans x y u _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨k, h3, h4⟩ | ⟨k, h3, h4⟩
      · exact Or.inr (Or.inl ⟨n, h1, h2⟩)
      · exact absurd (h3.symm.trans h2) (hne k n)
      · have := hb _ _ (h2.symm.trans h3)
        subst this
        exact Or.inl (h1.trans h4.symm)
    · rcases ih2 with rfl | ⟨k, h3, h4⟩ | ⟨k, h3, h4⟩
      · exact Or.inr (Or.inr ⟨n, h1, h2⟩)
      · have := ha _ _ (h2.symm.trans h3)
        subst this
        exact Or.inl (h1.trans h4.symm)
      · exact absurd (h2.symm.trans h3) (hne n k)

end

section
open OMA.S_mo_261883 Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}
  {a b : ι → S} {z w : ι → OpenPartialHomeomorph S ℂ}

/-- The larger half of the plumbing region: the points with `|z| ≥ |w|`, where `z w = t n`, in the
discs `z n`, and symmetrically in the discs `w n`. Every point of the plumbed surface is represented
by a point of `half`, uniquely away from the middle circles `|z| = |w|` of the necks. -/
def half (z w : ι → OpenPartialHomeomorph S ℂ) (t : ι → ℂ) : Set S :=
  {x | ∀ n, (x ∈ unitDisc (z n) → ‖t n‖ ≤ ‖z n x‖ * ‖z n x‖) ∧
    (x ∈ unitDisc (w n) → ‖t n‖ ≤ ‖w n x‖ * ‖w n x‖)}

theorem half_swap (t : ι → ℂ) : half w z t = half z w t := by
  ext x
  exact ⟨fun h n => (h n).symm, fun h n => (h n).symm⟩

theorem mem_half (h : IsNodeCoordinates a b z w) {t : ι → ℂ} {n : ι} {ζ : ℂ}
    (h1 : ‖t n‖ ≤ ‖ζ‖ * ‖ζ‖) (h2 : ‖ζ‖ < 1) : (z n).symm ζ ∈ half z w t := by
  obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) h2
  intro m
  constructor
  · intro hm
    by_cases hmn : m = n
    · subst hmn; rwa [m2]
    · exact absurd m1 (disjoint_left.1 (h.disjoint_zz m n hmn) hm)
  · intro hm
    exact absurd hm (disjoint_left.1 (h.disjoint_zw n m) m1)

theorem mem_half' (h : IsNodeCoordinates a b z w) {t : ι → ℂ} {n : ι} {ζ : ℂ}
    (h1 : ‖t n‖ ≤ ‖ζ‖ * ‖ζ‖) (h2 : ‖ζ‖ < 1) : (w n).symm ζ ∈ half z w t := by
  rw [← half_swap]
  exact mem_half (coords_swap h) h1 h2

theorem half_region {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X}
    (hp : IsPlumbing z w t ψ) : half z w t ⊆ plumbingRegion z w t := by
  have key : ∀ (n : ι) (r : ℝ), 0 ≤ r → r < 1 → ‖t n‖ ≤ r * r → ‖t n‖ < r := by
    intro n r h0 h1 h2
    have h3 : 0 < ‖t n‖ := norm_pos_iff.2 (hp.param n).1
    nlinarith
  intro x hx n
  exact ⟨fun hd => key n _ (norm_nonneg _) (by simpa using hd.2) ((hx n).1 hd),
    fun hd => key n _ (norm_nonneg _) (by simpa using hd.2) ((hx n).2 hd)⟩

/-- the partner of a point in the smaller half of a neck lies in the larger half -/
theorem partner {t ζ : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ < ‖ζ‖) (h : ‖ζ‖ * ‖ζ‖ ≤ ‖t‖) :
    ‖t‖ ≤ ‖t / ζ‖ * ‖t / ζ‖ := by
  have hζ : 0 < ‖ζ‖ := (norm_nonneg _).trans_lt h1
  have ht : 0 < ‖t‖ := norm_pos_iff.2 h0
  rw [norm_div, div_mul_div_comm, le_div_iff₀ (by positivity)]
  gcongr

/-- every point of the plumbed surface is represented by a point of the larger half -/
theorem half_surj (h : IsNodeCoordinates a b z w) {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X} (hp : IsPlumbing z w t ψ) :
    ψ '' half z w t = univ := by
  refine eq_univ_of_forall fun c => ?_
  obtain ⟨x, hx, rfl⟩ : c ∈ ψ '' plumbingRegion z w t := by rw [hp.surj]; trivial
  by_cases hc : x ∈ half z w t
  · exact ⟨x, hc, rfl⟩
  simp only [half, mem_ofPred_eq, not_forall, not_and_or, not_le] at hc
  obtain ⟨n, ⟨hd, hlt⟩ | ⟨hd, hlt⟩⟩ := hc
  · have l1 := (hx n).1 hd
    have l2 : ‖z n x‖ < 1 := by simpa using hd.2
    have g := glue_eq h hp l1 l2
    rw [(z n).left_inv hd.1] at g
    exact ⟨_, mem_half' h (partner (hp.param n).1 l1 hlt.le) (inv_norm (hp.param n).1 l1 l2).2, g.symm⟩
  · have l1 := (hx n).2 hd
    have l2 : ‖w n x‖ < 1 := by simpa using hd.2
    have g := glue_eq (coords_swap h) (plumbing_swap hp) l1 l2
    rw [(w n).left_inv hd.1] at g
    exact ⟨_, mem_half h (partner (hp.param n).1 l1 hlt.le) (inv_norm (hp.param n).1 l1 l2).2, g.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem near_center {e : OpenPartialHomeomorph S ℂ} {x₀ : S} (h0 : x₀ ∈ e.source) (h1 : e x₀ = 0)
    {f : S → M} (hf : Continuous f) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ δ > 0, ∀ x ∈ e.source, ‖e x‖ < δ → riemannianEDist 𝓘(ℝ, E) (f x₀) (f x) < c := by
  have h4 : e.symm 0 = x₀ := by rw [← h1]; exact e.left_inv h0
  have h2 : ContinuousAt e.symm 0 := by
    have h3 := e.continuousAt_symm (e.map_source h0)
    rwa [h1] at h3
  have h5 : Tendsto (fun ζ => f (e.symm ζ)) (𝓝 0) (𝓝 (f x₀)) := by
    have := (hf.continuousAt (x := e.symm 0)).comp h2
    have h6 := this.tendsto
    simp only [Function.comp_apply, h4] at h6
    exact h6
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
    (h5.eventually (eventually_riemannianEDist_lt 𝓘(ℝ, E) (f x₀) hc))
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  have := h (e x) (by simpa using hxd)
  rwa [e.left_inv hx] at this

/-- If the diameters of the images of the necks tend to `0`, the necks shrink to the images of the
nodes. -/
theorem neck_to_node [Finite ι] {f : S → M} (hfc : Continuous f) {Φ : ℕ → S → M} {t : ℕ → ι → ℂ}
    (hc : IsNodeCoordinates a b z w) (ht : ∀ n, Tendsto (fun ν ↦ t ν n) atTop (𝓝 0))
    (hconv : ∀ x, ¬ IsNodal a b x → Tendsto (fun ν => Φ ν x) atTop (𝓝 (f x)))
    (h : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n,
      ∀ x ∈ neck z w (t ν) δ n, ∀ y ∈ neck z w (t ν) δ n,
        riemannianEDist 𝓘(ℝ, E) (Φ ν x) (Φ ν y) < η) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n, ∀ x ∈ neck z w (t ν) δ n,
      riemannianEDist 𝓘(ℝ, E) (f (a n)) (Φ ν x) < η := by
  intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨δ, hδ, hN⟩ := h (η / 3) hη3
  have h1 : ∀ n, ∃ y : S, y ∈ unitDisc (z n) ∧ 0 < ‖z n y‖ ∧ ‖z n y‖ < δ ∧
      (z n).symm (z n y) = y ∧ riemannianEDist 𝓘(ℝ, E) (f (a n)) (f y) < η / 3 := by
    intro n
    obtain ⟨r, hr, hr'⟩ := near_center (E := E) (hc.z_center n).1 (hc.z_center n).2 hfc hη3
    set s : ℝ := min (min r δ) 1 / 2
    have hs : 0 < s := by positivity
    have hs2 : s < min (min r δ) 1 := half_lt_self (by positivity)
    have hs3 : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
    obtain ⟨m1, m2⟩ := disc_mk (hc.z_target n) (ζ := (s : ℂ))
      (by rw [hs3]; exact hs2.trans_le (min_le_right _ _))
    refine ⟨_, m1, by rwa [m2, hs3], ?_, by rw [m2], hr' _ m1.1 ?_⟩
    · rw [m2, hs3]; exact hs2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    · rw [m2, hs3]; exact hs2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  choose y hy1 hy2 hy3 hy4 hy5 using h1
  have h2 : ∀ᶠ ν in atTop, ∀ n, ‖t ν n‖ < ‖z n (y n)‖ ∧ ‖t ν n‖ < δ * ‖z n (y n)‖ ∧
      riemannianEDist 𝓘(ℝ, E) (f (y n)) (Φ ν (y n)) < η / 3 := by
    rw [eventually_all]
    intro n
    have k1 := (ht n).norm
    rw [norm_zero] at k1
    have k2 : ¬ IsNodal a b (y n) := core_not_nodal hc (hy2 n) (by
      have := mem_core hc (n := n) le_rfl (show ‖z n (y n)‖ < 1 by simpa using (hy1 n).2)
      rwa [hy4] at this)
    exact (k1.eventually_lt_const (hy2 n)).and ((k1.eventually_lt_const (mul_pos hδ (hy2 n))).and
      ((hconv _ k2).eventually (eventually_riemannianEDist_lt 𝓘(ℝ, E) (f (y n)) hη3)))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hN, h2] with ν k1 k2 n x hx
  obtain ⟨l1, l2, l3⟩ := k2 n
  have k3 : y n ∈ neck z w (t ν) δ n := by
    refine ⟨?_, hy1 n, hy3 n, by rwa [div_lt_iff₀ (hy2 n)]⟩
    have := mem_region hc (t := t ν) l1 (show ‖z n (y n)‖ < 1 by simpa using (hy1 n).2)
    rwa [hy4] at this
  calc riemannianEDist 𝓘(ℝ, E) (f (a n)) (Φ ν x)
      ≤ riemannianEDist 𝓘(ℝ, E) (f (a n)) (Φ ν (y n)) + riemannianEDist 𝓘(ℝ, E) (Φ ν (y n)) (Φ ν x) :=
        riemannianEDist_triangle
    _ ≤ (riemannianEDist 𝓘(ℝ, E) (f (a n)) (f (y n)) + riemannianEDist 𝓘(ℝ, E) (f (y n)) (Φ ν (y n)))
        + riemannianEDist 𝓘(ℝ, E) (Φ ν (y n)) (Φ ν x) := by gcongr; exact riemannianEDist_triangle
    _ < (η / 3 + η / 3) + η / 3 := ENNReal.add_lt_add (ENNReal.add_lt_add (hy5 n) l3)
        (k1 n _ k3 _ hx)
    _ = η := ENNReal.add_thirds η

/-- If the necks shrink to the images of the nodes, the maps converge uniformly on the whole
surface. -/
theorem uniform_of_node [Finite ι] [CompactSpace S] {f : S → M} (hfc : Continuous f)
    {C : ℕ → Type*} [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    {F : ∀ ν, C ν → M} {t : ℕ → ι → ℂ} {ψ : ∀ ν, S → C ν}
    (hc : IsNodeCoordinates a b z w) (hab : ∀ n, f (a n) = f (b n))
    (hpl : ∀ᶠ ν in atTop, IsPlumbing z w (t ν) (ψ ν))
    (hconv : ∀ x, ¬ IsNodal a b x →
      Tendsto (fun q : ℕ × S => F q.1 (ψ q.1 q.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f x)))
    (h : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n, ∀ x ∈ neck z w (t ν) δ n,
      riemannianEDist 𝓘(ℝ, E) (f (a n)) (F ν (ψ ν x)) < η) :
    ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ ν in atTop, ∀ x ∈ half z w (t ν),
      riemannianEDist 𝓘(ℝ, E) (f x) (F ν (ψ ν x)) < η := by
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ₁, hδ₁, hN⟩ := h (η / 2) hη2
  choose d₁ hd₁ hd₁' using fun n =>
    near_center (E := E) (hc.z_center n).1 (hc.z_center n).2 hfc hη2
  choose d₂ hd₂ hd₂' using fun n =>
    near_center (E := E) (hc.w_center n).1 (hc.w_center n).2 hfc hη2
  obtain ⟨δ₂, hδ₂, hm⟩ := finmin (fun n => min (d₁ n) (d₂ n)) fun n => lt_min (hd₁ n) (hd₂ n)
  set δ := min (min δ₁ δ₂) 1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hK : IsCompact (core z w δ) := (core_closed (min_le_right _ _)).isCompact
  have h1 := unif hK (P := fun ν x => riemannianEDist 𝓘(ℝ, E) (f x) (F ν (ψ ν x)) < η) (by
    intro x hx
    have k1 := (hconv x (core_not_nodal hc hδ hx)).eventually
      (eventually_riemannianEDist_lt 𝓘(ℝ, E) (f x) hη2)
    have k2 : ∀ᶠ q : ℕ × S in atTop ×ˢ 𝓝 x, riemannianEDist 𝓘(ℝ, E) (f x) (f q.2) < η / 2 :=
      tendsto_snd.eventually ((hfc.tendsto x).eventually
        (eventually_riemannianEDist_lt 𝓘(ℝ, E) (f x) hη2))
    filter_upwards [k1, k2] with q l1 l2
    refine (riemannianEDist_triangle (y := f x)).trans_lt ?_
    rw [← ENNReal.add_halves η, riemannianEDist_comm]
    exact ENNReal.add_lt_add l2 l1)
  filter_upwards [h1, hN, hpl] with ν k1 k2 k3 x hx
  by_cases hxc : x ∈ core z w δ
  · exact k1 x hxc
  have hxr := half_region k3 hx
  simp only [core, mem_ofPred_eq, not_forall, not_and_or, not_le] at hxc
  obtain ⟨n, ⟨hd, hlt⟩ | ⟨hd, hlt⟩⟩ := hxc
  · have l0 : 0 < ‖z n x‖ := (norm_nonneg _).trans_lt ((hxr n).1 hd)
    have l1 : x ∈ neck z w (t ν) δ₁ n := by
      refine ⟨hxr, hd, hlt.trans_le hδδ₁, ?_⟩
      rw [div_lt_iff₀ l0]
      have := (hx n).1 hd
      nlinarith
    refine (riemannianEDist_triangle (y := f (a n))).trans_lt ?_
    rw [← ENNReal.add_halves η, riemannianEDist_comm]
    exact ENNReal.add_lt_add
      (hd₁' n x hd.1 (hlt.trans_le (hδδ₂.trans ((hm n).trans (min_le_left _ _))))) (k2 n x l1)
  · have l0 : 0 < ‖w n x‖ := (norm_nonneg _).trans_lt ((hxr n).2 hd)
    have l2 : ‖w n x‖ < 1 := by simpa using hd.2
    have l3 := (hxr n).2 hd
    have ht0 := (k3.param n).1
    have hτ : 0 < ‖t ν n‖ := norm_pos_iff.2 ht0
    obtain ⟨i1, i2⟩ := inv_norm ht0 l3 l2
    obtain ⟨m1, m2⟩ := disc_mk (hc.z_target n) i2
    have g := glue_eq (coords_swap hc) (plumbing_swap k3) l3 l2
    rw [(w n).left_inv hd.1] at g
    have l1 : (z n).symm (t ν n / w n x) ∈ neck z w (t ν) δ₁ n := by
      refine ⟨mem_region hc i1 i2, m1, ?_, ?_⟩
      · rw [m2, norm_div, div_lt_iff₀ l0]
        have := (hx n).2 hd
        nlinarith
      · rw [m2, norm_div, div_div_cancel₀ hτ.ne']
        exact hlt.trans_le hδδ₁
    rw [g]
    refine (riemannianEDist_triangle (y := f (a n))).trans_lt ?_
    rw [← ENNReal.add_halves η, riemannianEDist_comm, hab n]
    refine ENNReal.add_lt_add
      (hd₂' n x hd.1 (hlt.trans_le (hδδ₂.trans ((hm n).trans (min_le_right _ _))))) ?_
    rw [← hab n]
    exact k2 n _ l1

/-- If the maps converge uniformly on the whole surface, the diameters of the images of the necks
tend to `0`. -/
theorem diam_of_uniform [Finite ι] {f : S → M} (hfc : Continuous f)
    {C : ℕ → Type*} [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    {F : ∀ ν, C ν → M} {t : ℕ → ι → ℂ} {ψ : ∀ ν, S → C ν}
    (hc : IsNodeCoordinates a b z w) (hab : ∀ n, f (a n) = f (b n))
    (hpl : ∀ᶠ ν in atTop, IsPlumbing z w (t ν) (ψ ν))
    (h : ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ ν in atTop, ∀ x ∈ half z w (t ν),
      riemannianEDist 𝓘(ℝ, E) (f x) (F ν (ψ ν x)) < η) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n,
      ∀ x ∈ neck z w (t ν) δ n, ∀ y ∈ neck z w (t ν) δ n,
        riemannianEDist 𝓘(ℝ, E) (F ν (ψ ν x)) (F ν (ψ ν y)) < η := by
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  choose d₁ hd₁ hd₁' using fun n =>
    near_center (E := E) (hc.z_center n).1 (hc.z_center n).2 hfc hη4
  choose d₂ hd₂ hd₂' using fun n =>
    near_center (E := E) (hc.w_center n).1 (hc.w_center n).2 hfc hη4
  obtain ⟨δ, hδ, hm⟩ := finmin (fun n => min (d₁ n) (d₂ n)) fun n => lt_min (hd₁ n) (hd₂ n)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h _ hη4, hpl] with ν k1 k2 n
  have key : ∀ x ∈ neck z w (t ν) δ n,
      riemannianEDist 𝓘(ℝ, E) (f (a n)) (F ν (ψ ν x)) < η / 2 := by
    rintro x ⟨hxr, hd, l1, l2⟩
    have l3 := (hxr n).1 hd
    have l4 : ‖z n x‖ < 1 := by simpa using hd.2
    have e := (z n).left_inv hd.1
    rcases le_total ‖t ν n‖ (‖z n x‖ * ‖z n x‖) with hle | hle
    · have hh := mem_half hc hle l4
      rw [e] at hh
      refine (riemannianEDist_triangle (y := f x)).trans_lt ?_
      rw [← ENNReal.add_halves (η / 2)]
      exact ENNReal.add_lt_add (hd₁' n x hd.1 (l1.trans_le ((hm n).trans (min_le_left _ _))))
        (k1 x hh)
    · have ht0 := (k2.param n).1
      obtain ⟨i1, i2⟩ := inv_norm ht0 l3 l4
      obtain ⟨m1, m2⟩ := disc_mk (hc.w_target n) i2
      have hh := mem_half' hc (partner ht0 l3 hle) i2
      have g := glue_eq hc k2 l3 l4
      rw [e] at g
      rw [g, hab n]
      refine (riemannianEDist_triangle (y := f ((w n).symm (t ν n / z n x)))).trans_lt ?_
      rw [← ENNReal.add_halves (η / 2)]
      refine ENNReal.add_lt_add (hd₂' n _ m1.1 ?_) (k1 _ hh)
      rw [m2, norm_div]
      exact l2.trans_le ((hm n).trans (min_le_right _ _))
  intro x hx y hy
  refine (riemannianEDist_triangle (y := f (a n))).trans_lt ?_
  rw [← ENNReal.add_halves η, riemannianEDist_comm]
  exact ENNReal.add_lt_add (key x hx) (key y hy)

end

section
open OMA.S_mo_261883

/-- The `C⁰` form of stable convergence: as in `GromovConverges`, but instead of the condition on the
diameters of the necks, the maps `fν ν` converge to `f` uniformly on all of `C ν`. Here a point of
`C ν` in a neck `z w = t` is compared with the point of the nodal curve having the same coordinate
`z` (if `|z| ≥ |w|`) or `w` (if `|w| ≥ |z|`), see `half` and `half_surj`. -/
def UniformConverges {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (C : ℕ → Type*) [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    (fν : ∀ ν, C ν → M) (a b : ι → S) (f : S → M) : Prop :=
  ∃ (z w : ι → OpenPartialHomeomorph S ℂ) (t : ℕ → ι → ℂ) (ψ : ∀ ν, S → C ν),
    IsNodeCoordinates a b z w ∧
    (∀ n, Tendsto (fun ν ↦ t ν n) atTop (𝓝 0)) ∧
    (∀ᶠ ν in atTop, IsPlumbing z w (t ν) (ψ ν)) ∧
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      SmoothConvAt (fun ν ↦ pullbackComplexStructure (fun ξ ↦ ψ ν (e.symm ξ)))
        (fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ ℂ) ζ) ∧
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      Tendsto (fun q : ℕ × ℂ ↦ fν q.1 (ψ q.1 (e.symm q.2))) (atTop ×ˢ 𝓝 ζ) (𝓝 (f (e.symm ζ))) ∧
      ∀ y₀ : M, f (e.symm ζ) ∈ (extChartAt 𝓘(ℝ, E) y₀).source →
        SmoothConvAt (fun ν ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (fν ν (ψ ν (e.symm ξ))))
          (fun ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (f (e.symm ξ))) ζ) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∀ᶠ ν in atTop, ∀ x ∈ half z w (t ν),
      gDist g (f x) (fν ν (ψ ν x)) < η)

/-- The neck-diameter form and the `C⁰` form of stable convergence agree. -/
theorem gromovConverges_iff_uniform {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] [CompactSpace S] {ι : Type*} [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (C : ℕ → Type*) [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    (fν : ∀ ν, C ν → M) (a b : ι → S) (f : S → M) (hf : Continuous f)
    (hf_node : ∀ x y, NodeRel a b x y → f x = f y) :
    GromovConverges g C fν a b f ↔ UniformConverges g C fν a b f := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hab : ∀ n, f (a n) = f (b n) := fun n => hf_node _ _ ⟨n, rfl, rfl⟩
  constructor
  · rintro ⟨z, w, t, ψ, hc, ht, hpl, hcs, hcv, h⟩
    have hs : ∀ x, ¬ IsNodal a b x →
        Tendsto (fun q : ℕ × S => fν q.1 (ψ q.1 q.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := fun x hx =>
      conv_surface (Φ := fun ν x => fν ν (ψ ν x)) (fun e he ζ hζ hn => (hcv e he ζ hζ hn).1) hx
    exact ⟨z, w, t, ψ, hc, ht, hpl, hcs, hcv, uniform_of_node (E := E) hf hc hab hpl hs
      (neck_to_node (E := E) (Φ := fun ν x => fν ν (ψ ν x)) hf hc ht (fun x hx =>
        (hs x hx).comp (tendsto_id.prodMk tendsto_const_nhds)) h)⟩
  · rintro ⟨z, w, t, ψ, hc, ht, hpl, hcs, hcv, h⟩
    exact ⟨z, w, t, ψ, hc, ht, hpl, hcs, hcv, diam_of_uniform (E := E) hf hc hab hpl h⟩

end

section
open OMA.S_mo_261883

/-- the radial map of `{|ζ| ≥ s}` collapsing the circle `|ζ| = s` to `0` and fixing `|ζ| ≥ 2 s` -/
noncomputable def squeeze (s : ℝ) (ζ : ℂ) : ℂ := (min 1 (2 - 2 * s / ‖ζ‖)) • ζ

theorem squeeze_norm {s : ℝ} (hs : 0 < s) {ζ : ℂ} (h : s ≤ ‖ζ‖) :
    ‖squeeze s ζ‖ = min ‖ζ‖ (2 * ‖ζ‖ - 2 * s) := by
  have h0 : 0 < ‖ζ‖ := hs.trans_le h
  have h1 : 0 ≤ 2 - 2 * s / ‖ζ‖ := by
    rw [sub_nonneg, div_le_iff₀ h0]; linarith
  rw [squeeze, norm_smul, Real.norm_of_nonneg (le_min zero_le_one h1), min_mul_of_nonneg _ _ h0.le,
    one_mul, sub_mul, div_mul_cancel₀ _ h0.ne']

theorem squeeze_id {s : ℝ} (hs : 0 < s) {ζ : ℂ} (h : 2 * s ≤ ‖ζ‖) : squeeze s ζ = ζ := by
  have h0 : 0 < ‖ζ‖ := by linarith
  have h1 : 2 * s / ‖ζ‖ ≤ 1 := by rwa [div_le_one h0]
  rw [squeeze, min_eq_left (by linarith), one_smul]

theorem squeeze_zero {s : ℝ} (hs : 0 < s) {ζ : ℂ} (h : s ≤ ‖ζ‖) : squeeze s ζ = 0 ↔ ‖ζ‖ = s := by
  rw [← norm_eq_zero, squeeze_norm hs h]
  constructor
  · intro h1
    rcases min_choice ‖ζ‖ (2 * ‖ζ‖ - 2 * s) with h2 | h2 <;> rw [h2] at h1 <;> linarith
  · intro h1
    rw [h1, min_eq_right (by linarith)]; ring

theorem squeeze_le {s : ℝ} (hs : 0 < s) {ζ : ℂ} (h : s ≤ ‖ζ‖) : ‖squeeze s ζ‖ ≤ ‖ζ‖ := by
  rw [squeeze_norm hs h]; exact min_le_left _ _

theorem squeeze_cont (s : ℝ) {ζ : ℂ} (h : ζ ≠ 0) : ContinuousAt (squeeze s) ζ := by
  have h0 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 h
  unfold squeeze
  exact (continuousAt_const.min (continuousAt_const.sub
    (continuousAt_const.div continuous_norm.continuousAt h0))).smul continuousAt_id

theorem squeeze_inj {s : ℝ} (hs : 0 < s) {ζ ξ : ℂ} (h : s ≤ ‖ζ‖) (h' : s ≤ ‖ξ‖)
    (h0 : squeeze s ζ ≠ 0) (he : squeeze s ζ = squeeze s ξ) : ζ = ξ := by
  have h1 : s < ‖ζ‖ := lt_of_le_of_ne h fun e => h0 ((squeeze_zero hs h).2 e.symm)
  have h1' : s < ‖ξ‖ := lt_of_le_of_ne h' fun e => h0 (he.trans ((squeeze_zero hs h').2 e.symm))
  have h2 : ‖ζ‖ = ‖ξ‖ := by
    have h3 := congrArg norm he
    rw [squeeze_norm hs h, squeeze_norm hs h'] at h3
    rcases min_cases ‖ζ‖ (2 * ‖ζ‖ - 2 * s) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases min_cases ‖ξ‖ (2 * ‖ξ‖ - 2 * s) with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1, e3] at h3 <;> linarith
  have h4 : 0 < min 1 (2 - 2 * s / ‖ζ‖) := by
    refine lt_min one_pos ?_
    rw [sub_pos, div_lt_iff₀ (hs.trans h1)]; linarith
  rw [squeeze, squeeze, ← h2] at he
  exact smul_right_injective ℂ h4.ne' he

theorem squeeze_surj {s : ℝ} (hs : 0 < s) (hs1 : 2 * s < 1) {η : ℂ} (h : η ≠ 0) (h1 : ‖η‖ < 1) :
    ∃ ζ : ℂ, s ≤ ‖ζ‖ ∧ ‖ζ‖ < 1 ∧ squeeze s ζ = η := by
  have h0 : 0 < ‖η‖ := norm_pos_iff.2 h
  rcases le_or_gt (2 * s) ‖η‖ with h2 | h2
  · exact ⟨η, by linarith, h1, squeeze_id hs h2⟩
  · have hc : 0 < (‖η‖ + 2 * s) / (2 * ‖η‖) := by positivity
    have hn : ‖((‖η‖ + 2 * s) / (2 * ‖η‖)) • η‖ = (‖η‖ + 2 * s) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]; field_simp
    refine ⟨((‖η‖ + 2 * s) / (2 * ‖η‖)) • η, by rw [hn]; linarith, by rw [hn]; linarith, ?_⟩
    have h3 : 0 < ‖η‖ + 2 * s := by linarith
    have h4 : 2 - 2 * s / ((‖η‖ + 2 * s) / 2) = 2 * ‖η‖ / (‖η‖ + 2 * s) := by field_simp; ring
    rw [squeeze, hn, h4, min_eq_right (by rw [div_le_one h3]; linarith), smul_smul]
    have h5 : 2 * ‖η‖ / (‖η‖ + 2 * s) * ((‖η‖ + 2 * s) / (2 * ‖η‖)) = 1 := by field_simp
    rw [h5, one_smul]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}
  {a b : ι → S} {z w : ι → OpenPartialHomeomorph S ℂ}

open Classical in
/-- `squeeze` applied in each of the coordinate discs `z n` and `w n` -/
noncomputable def Sq (z w : ι → OpenPartialHomeomorph S ℂ) (s : ι → ℝ) (x : S) : S :=
  if h : ∃ n, x ∈ unitDisc (z n) then (z h.choose).symm (squeeze (s h.choose) (z h.choose x))
  else if h : ∃ n, x ∈ unitDisc (w n) then (w h.choose).symm (squeeze (s h.choose) (w h.choose x))
  else x

theorem Sq_z (h : IsNodeCoordinates a b z w) (s : ι → ℝ) {x : S} {n : ι} (hx : x ∈ unitDisc (z n)) :
    Sq z w s x = (z n).symm (squeeze (s n) (z n x)) := by
  have h1 : ∃ n, x ∈ unitDisc (z n) := ⟨n, hx⟩
  have h2 : h1.choose = n := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint_zz _ _ hne) h1.choose_spec hx
  rw [Sq, dif_pos h1, h2]

theorem Sq_w (h : IsNodeCoordinates a b z w) (s : ι → ℝ) {x : S} {n : ι} (hx : x ∈ unitDisc (w n)) :
    Sq z w s x = (w n).symm (squeeze (s n) (w n x)) := by
  have h0 : ¬ ∃ n, x ∈ unitDisc (z n) := fun ⟨m, hm⟩ => disjoint_left.1 (h.disjoint_zw m n) hm hx
  have h1 : ∃ n, x ∈ unitDisc (w n) := ⟨n, hx⟩
  have h2 : h1.choose = n := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint_ww _ _ hne) h1.choose_spec hx
  rw [Sq, dif_neg h0, dif_pos h1, h2]

theorem Sq_out (s : ι → ℝ) {x : S} (h1 : ∀ n, x ∉ unitDisc (z n)) (h2 : ∀ n, x ∉ unitDisc (w n)) :
    Sq z w s x = x := by
  rw [Sq, dif_neg (not_exists.2 h1), dif_neg (not_exists.2 h2)]

theorem Sq_swap (h : IsNodeCoordinates a b z w) (s : ι → ℝ) (x : S) : Sq w z s x = Sq z w s x := by
  by_cases h1 : ∃ n, x ∈ unitDisc (z n)
  · obtain ⟨n, hn⟩ := h1
    rw [Sq_z h s hn, Sq_w (coords_swap h) s hn]
  · by_cases h2 : ∃ n, x ∈ unitDisc (w n)
    · obtain ⟨n, hn⟩ := h2
      rw [Sq_w h s hn, Sq_z (coords_swap h) s hn]
    · rw [Sq_out s (not_exists.1 h1) (not_exists.1 h2), Sq_out s (not_exists.1 h2) (not_exists.1 h1)]

/-- the radius of the middle circle of the neck -/
theorem half_norm {t : ι → ℂ} {x : S} {n : ι} (hx : x ∈ half z w t) (hd : x ∈ unitDisc (z n)) :
    Real.sqrt ‖t n‖ ≤ ‖z n x‖ :=
  Real.sqrt_le_iff.2 ⟨norm_nonneg _, by rw [sq]; exact (hx n).1 hd⟩

theorem Sq_mem_z (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0) {x : S} {n : ι}
    (hx : x ∈ half z w t) (hd : x ∈ unitDisc (z n)) :
    Sq z w (fun n => Real.sqrt ‖t n‖) x ∈ unitDisc (z n) ∧
      z n (Sq z w (fun n => Real.sqrt ‖t n‖) x) = squeeze (Real.sqrt ‖t n‖) (z n x) := by
  have hs : 0 < Real.sqrt ‖t n‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (ht n))
  rw [Sq_z h _ hd]
  exact disc_mk (h.z_target n)
    ((squeeze_le hs (half_norm hx hd)).trans_lt (by simpa using hd.2))

theorem Sq_mem_w (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0) {x : S} {n : ι}
    (hx : x ∈ half z w t) (hd : x ∈ unitDisc (w n)) :
    Sq z w (fun n => Real.sqrt ‖t n‖) x ∈ unitDisc (w n) ∧
      w n (Sq z w (fun n => Real.sqrt ‖t n‖) x) = squeeze (Real.sqrt ‖t n‖) (w n x) := by
  rw [← Sq_swap h]
  exact Sq_mem_z (coords_swap h) ht (by rwa [half_swap]) hd

theorem Sq_mem_iff (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0) {x : S} (n : ι)
    (hx : x ∈ half z w t) :
    Sq z w (fun n => Real.sqrt ‖t n‖) x ∈ unitDisc (z n) ↔ x ∈ unitDisc (z n) := by
  refine ⟨fun hS => ?_, fun hd => (Sq_mem_z h ht hx hd).1⟩
  by_cases h1 : ∃ m, x ∈ unitDisc (z m)
  · obtain ⟨m, hm⟩ := h1
    by_cases hmn : m = n
    · exact hmn ▸ hm
    · exact absurd hS (disjoint_left.1 (h.disjoint_zz m n hmn) (Sq_mem_z h ht hx hm).1)
  · by_cases h2 : ∃ m, x ∈ unitDisc (w m)
    · obtain ⟨m, hm⟩ := h2
      exact absurd (Sq_mem_w h ht hx hm).1 (disjoint_left.1 (h.disjoint_zw n m) hS)
    · rwa [Sq_out _ (not_exists.1 h1) (not_exists.1 h2)] at hS

theorem Sq_mem_iff' (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0) {x : S} (n : ι)
    (hx : x ∈ half z w t) :
    Sq z w (fun n => Real.sqrt ‖t n‖) x ∈ unitDisc (w n) ↔ x ∈ unitDisc (w n) := by
  rw [← Sq_swap h]
  exact Sq_mem_iff (coords_swap h) ht n (by rwa [half_swap])

theorem node_of_zero (h : IsNodeCoordinates a b z w) {x : S} {n : ι} (hd : x ∈ unitDisc (z n))
    (h0 : z n x = 0) : x = a n :=
  (z n).injOn hd.1 (h.z_center n).1 (h0.trans (h.z_center n).2.symm)

theorem Sq_inj (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0) {x y : S}
    (hx : x ∈ half z w t) (hy : y ∈ half z w t)
    (hn : ¬ IsNodal a b (Sq z w (fun n => Real.sqrt ‖t n‖) x))
    (he : Sq z w (fun n => Real.sqrt ‖t n‖) x = Sq z w (fun n => Real.sqrt ‖t n‖) y) : x = y := by
  have hs : ∀ n, 0 < Real.sqrt ‖t n‖ := fun n => Real.sqrt_pos.2 (norm_pos_iff.2 (ht n))
  by_cases h1 : ∃ n, x ∈ unitDisc (z n)
  · obtain ⟨n, hd⟩ := h1
    have hd' : y ∈ unitDisc (z n) := by
      rw [← Sq_mem_iff h ht n hy, ← he, Sq_mem_iff h ht n hx]; exact hd
    obtain ⟨k1, k2⟩ := Sq_mem_z h ht hx hd
    obtain ⟨k3, k4⟩ := Sq_mem_z h ht hy hd'
    refine (z n).injOn hd.1 hd'.1 (squeeze_inj (hs n) (half_norm hx hd) (half_norm hy hd') ?_ ?_)
    · intro h0
      exact hn ⟨n, Or.inl (node_of_zero h k1 (k2.trans h0))⟩
    · rw [← k2, ← k4, he]
  by_cases h2 : ∃ n, x ∈ unitDisc (w n)
  · obtain ⟨n, hd⟩ := h2
    have hd' : y ∈ unitDisc (w n) := by
      rw [← Sq_mem_iff' h ht n hy, ← he, Sq_mem_iff' h ht n hx]; exact hd
    obtain ⟨k1, k2⟩ := Sq_mem_w h ht hx hd
    obtain ⟨k3, k4⟩ := Sq_mem_w h ht hy hd'
    have hx' : x ∈ half w z t := by rwa [half_swap]
    have hy' : y ∈ half w z t := by rwa [half_swap]
    refine (w n).injOn hd.1 hd'.1 (squeeze_inj (hs n) (half_norm hx' hd) (half_norm hy' hd') ?_ ?_)
    · intro h0
      exact hn ⟨n, Or.inr (node_of_zero (coords_swap h) k1 (k2.trans h0))⟩
    · rw [← k2, ← k4, he]
  · have h1' : ∀ n, y ∉ unitDisc (z n) := fun n hd => h1 ⟨n, by
      rw [← Sq_mem_iff h ht n hx, he, Sq_mem_iff h ht n hy]; exact hd⟩
    have h2' : ∀ n, y ∉ unitDisc (w n) := fun n hd => h2 ⟨n, by
      rw [← Sq_mem_iff' h ht n hx, he, Sq_mem_iff' h ht n hy]; exact hd⟩
    rwa [Sq_out _ (not_exists.1 h1) (not_exists.1 h2), Sq_out _ h1' h2'] at he

theorem Sq_core (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0) {δ : ℝ}
    (hδ : ∀ n, 2 * Real.sqrt ‖t n‖ ≤ δ) {x : S} (hx : x ∈ core z w δ) :
    Sq z w (fun n => Real.sqrt ‖t n‖) x = x := by
  have hs : ∀ n, 0 < Real.sqrt ‖t n‖ := fun n => Real.sqrt_pos.2 (norm_pos_iff.2 (ht n))
  by_cases h1 : ∃ n, x ∈ unitDisc (z n)
  · obtain ⟨n, hd⟩ := h1
    rw [Sq_z h _ hd, squeeze_id (hs n) ((hδ n).trans ((hx n).1 hd)), (z n).left_inv hd.1]
  by_cases h2 : ∃ n, x ∈ unitDisc (w n)
  · obtain ⟨n, hd⟩ := h2
    rw [Sq_w h _ hd, squeeze_id (hs n) ((hδ n).trans ((hx n).2 hd)), (w n).left_inv hd.1]
  · exact Sq_out _ (not_exists.1 h1) (not_exists.1 h2)

theorem core_half {t : ι → ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ n, ‖t n‖ ≤ δ * δ) :
    core z w δ ⊆ half z w t := fun _ hx n =>
  ⟨fun hd => (hδ n).trans (mul_self_le_mul_self hδ0 ((hx n).1 hd)),
    fun hd => (hδ n).trans (mul_self_le_mul_self hδ0 ((hx n).2 hd))⟩

theorem Sq_cont_z (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0) {x : S} {n : ι}
    (hx : x ∈ half z w t) (hd : x ∈ unitDisc (z n)) :
    ContinuousAt (Sq z w (fun n => Real.sqrt ‖t n‖)) x := by
  have hs : 0 < Real.sqrt ‖t n‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (ht n))
  have hn := half_norm hx hd
  have h1 : (fun y => (z n).symm (squeeze (Real.sqrt ‖t n‖) (z n y))) =ᶠ[𝓝 x]
      Sq z w (fun n => Real.sqrt ‖t n‖) := by
    filter_upwards [((z n).isOpen_inter_preimage isOpen_ball).mem_nhds hd] with y hy
    exact (Sq_z h (fun n => Real.sqrt ‖t n‖) hy).symm
  refine ContinuousAt.congr ?_ h1
  have h2 : squeeze (Real.sqrt ‖t n‖) (z n x) ∈ (z n).target := by
    apply h.z_target n
    have := (squeeze_le hs hn).trans_lt (show ‖z n x‖ < 1 by simpa using hd.2)
    simpa using this.le
  have h3 : ContinuousAt (fun y => squeeze (Real.sqrt ‖t n‖) (z n y)) x :=
    ContinuousAt.comp (g := squeeze (Real.sqrt ‖t n‖))
      (squeeze_cont _ (norm_pos_iff.1 (hs.trans_le hn))) ((z n).continuousAt hd.1)
  exact ContinuousAt.comp (g := (z n).symm) ((z n).continuousAt_symm h2) h3

theorem Sq_cont [Finite ι] [T2Space S] (h : IsNodeCoordinates a b z w) {t : ι → ℂ}
    (ht : ∀ n, t n ≠ 0) (ht1 : ∀ n, 2 * Real.sqrt ‖t n‖ < 1) {x : S} (hx : x ∈ half z w t) :
    ContinuousAt (Sq z w (fun n => Real.sqrt ‖t n‖)) x := by
  by_cases h1 : ∃ n, x ∈ unitDisc (z n)
  · obtain ⟨n, hd⟩ := h1
    exact Sq_cont_z h ht hx hd
  by_cases h2 : ∃ n, x ∈ unitDisc (w n)
  · obtain ⟨n, hd⟩ := h2
    have := Sq_cont_z (coords_swap h) ht (by rwa [half_swap]) hd
    exact this.congr (Eventually.of_forall fun y => Sq_swap h _ y)
  have hcl : ∀ (e : OpenPartialHomeomorph S ℂ) (n : ι), closedBall 0 1 ⊆ e.target →
      IsClosed (e.symm '' closedBall 0 (2 * Real.sqrt ‖t n‖)) := fun e n he =>
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono
      ((closedBall_subset_closedBall (ht1 n).le).trans he))).isClosed
  have h3 : IsClosed (⋃ n, ((z n).symm '' closedBall 0 (2 * Real.sqrt ‖t n‖) ∪
      (w n).symm '' closedBall 0 (2 * Real.sqrt ‖t n‖))) :=
    isClosed_iUnion_of_finite fun n => (hcl _ n (h.z_target n)).union (hcl _ n (h.w_target n))
  have h4 : x ∈ (⋃ n, ((z n).symm '' closedBall 0 (2 * Real.sqrt ‖t n‖) ∪
      (w n).symm '' closedBall 0 (2 * Real.sqrt ‖t n‖)))ᶜ := by
    intro hcon
    obtain ⟨n, ⟨ζ, hζ, e⟩ | ⟨ζ, hζ, e⟩⟩ := mem_iUnion.1 hcon
    · exact h1 ⟨n, e ▸ (disc_mk (h.z_target n) ((mem_closedBall_zero_iff.1 hζ).trans_lt (ht1 n))).1⟩
    · exact h2 ⟨n, e ▸ (disc_mk (h.w_target n) ((mem_closedBall_zero_iff.1 hζ).trans_lt (ht1 n))).1⟩
  have hs : ∀ n, 0 < Real.sqrt ‖t n‖ := fun n => Real.sqrt_pos.2 (norm_pos_iff.2 (ht n))
  refine continuousAt_id.congr ?_
  filter_upwards [h3.isOpen_compl.mem_nhds h4] with y hy
  have hy' : ∀ n, y ∉ (z n).symm '' closedBall 0 (2 * Real.sqrt ‖t n‖) ∧
      y ∉ (w n).symm '' closedBall 0 (2 * Real.sqrt ‖t n‖) := fun n =>
    ⟨fun hc => hy (mem_iUnion.2 ⟨n, Or.inl hc⟩), fun hc => hy (mem_iUnion.2 ⟨n, Or.inr hc⟩)⟩
  by_cases k1 : ∃ n, y ∈ unitDisc (z n)
  · obtain ⟨n, hd⟩ := k1
    rw [Sq_z h _ hd, squeeze_id (hs n), (z n).left_inv hd.1]
    · rfl
    · by_contra hcon
      exact (hy' n).1 ⟨z n y, by simpa using (not_le.1 hcon).le, (z n).left_inv hd.1⟩
  by_cases k2 : ∃ n, y ∈ unitDisc (w n)
  · obtain ⟨n, hd⟩ := k2
    rw [Sq_w h _ hd, squeeze_id (hs n), (w n).left_inv hd.1]
    · rfl
    · by_contra hcon
      exact (hy' n).2 ⟨w n y, by simpa using (not_le.1 hcon).le, (w n).left_inv hd.1⟩
  · exact (Sq_out _ (not_exists.1 k1) (not_exists.1 k2)).symm

theorem half_closed {t : ι → ℂ} (ht1 : ∀ n, 2 * Real.sqrt ‖t n‖ < 1) : IsClosed (half z w t) := by
  have ho : ∀ (e : OpenPartialHomeomorph S ℂ) (r : ℝ), IsOpen (e.source ∩ e ⁻¹' ball 0 r) :=
    fun e r => e.isOpen_inter_preimage isOpen_ball
  have key : ∀ (e : OpenPartialHomeomorph S ℂ) (n : ι) (x : S),
      (x ∈ unitDisc e → ‖t n‖ ≤ ‖e x‖ * ‖e x‖) ↔
        x ∈ (e.source ∩ e ⁻¹' ball 0 (Real.sqrt ‖t n‖))ᶜ := by
    intro e n x
    have h0 := Real.sqrt_nonneg ‖t n‖
    have h1 : ‖t n‖ ≤ ‖e x‖ * ‖e x‖ ↔ Real.sqrt ‖t n‖ ≤ ‖e x‖ := by
      rw [Real.sqrt_le_iff, sq]
      exact ⟨fun h => ⟨norm_nonneg _, h⟩, fun h => h.2⟩
    rw [h1]
    simp only [unitDisc, mem_inter_iff, mem_preimage, mem_ball_zero_iff, mem_compl_iff, not_and,
      not_lt]
    constructor
    · intro h hx
      by_contra hc
      push Not at hc
      exact absurd (h ⟨hx, by linarith [ht1 n]⟩) (not_le.2 hc)
    · exact fun h hx => h hx.1
  have e : half z w t = ⋂ n, (((z n).source ∩ (z n) ⁻¹' ball 0 (Real.sqrt ‖t n‖))ᶜ
      ∩ ((w n).source ∩ (w n) ⁻¹' ball 0 (Real.sqrt ‖t n‖))ᶜ) := by
    ext x
    simp only [half, mem_ofPred_eq, mem_iInter, mem_inter_iff, key]
  rw [e]
  exact isClosed_iInter fun n => (ho _ _).isClosed_compl.inter (ho _ _).isClosed_compl

/-- `κ : X → C` is a collapse map onto the nodal curve `C`: a continuous surjection, injective away
from the nodes, such that the preimage of every node is a circle. -/
structure IsCollapse {X : Type*} [TopologicalSpace X] (a b : ι → S) (κ : X → NodalCurve a b) :
    Prop where
  continuous : Continuous κ
  surjective : Function.Surjective κ
  injective : ∀ c c', κ c = κ c' → c = c' ∨ ∃ n, κ c = Quot.mk _ (a n)
  circle : ∀ n, Nonempty (↥(κ ⁻¹' {Quot.mk _ (a n)}) ≃ₜ Circle)

theorem Sq_hit (h : IsNodeCoordinates a b z w) {t : ι → ℂ} (ht : ∀ n, t n ≠ 0)
    (ht1 : ∀ n, 2 * Real.sqrt ‖t n‖ < 1) {y : S} {n : ι} (hd : y ∈ unitDisc (z n)) (h0 : z n y ≠ 0) :
    ∃ x ∈ half z w t, Sq z w (fun n => Real.sqrt ‖t n‖) x = y := by
  have hs : 0 < Real.sqrt ‖t n‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (ht n))
  obtain ⟨ζ, k1, k2, k3⟩ := squeeze_surj hs (ht1 n) h0 (by simpa using hd.2)
  obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) k2
  refine ⟨(z n).symm ζ, mem_half h ?_ k2, ?_⟩
  · have := (Real.sqrt_le_iff.1 k1).2
    rwa [sq] at this
  · rw [Sq_z h _ m1, m2, k3, (z n).left_inv hd.1]

/-- A plumbing with small parameters has a collapse map onto the nodal curve, which inverts `ψ` away
from the necks. -/
theorem exists_collapse [Finite ι] [CompactSpace S] [T2Space S] (h : IsNodeCoordinates a b z w)
    (hab : Function.Injective (Sum.elim a b)) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] {t : ι → ℂ} {ψ : S → X} (hp : IsPlumbing z w t ψ)
    (ht1 : ∀ n, 2 * Real.sqrt ‖t n‖ < 1) :
    ∃ κ : X → NodalCurve a b, IsCollapse a b κ ∧
      ∀ x ∈ half z w t, κ (ψ x) = Quot.mk _ (Sq z w (fun n => Real.sqrt ‖t n‖) x) := by
  have ht : ∀ n, t n ≠ 0 := fun n => (hp.param n).1
  have hs : ∀ n, 0 < Real.sqrt ‖t n‖ := fun n => Real.sqrt_pos.2 (norm_pos_iff.2 (ht n))
  have hss : ∀ n, Real.sqrt ‖t n‖ * Real.sqrt ‖t n‖ = ‖t n‖ := fun n =>
    Real.mul_self_sqrt (norm_nonneg _)
  set q : S → NodalCurve a b := Quot.mk _ with hq
  set σ : S → S := Sq z w (fun n => Real.sqrt ‖t n‖) with hσ
  have hqab : ∀ n, q (b n) = q (a n) := fun n => (Quot.sound ⟨n, rfl, rfl⟩).symm
  have hsurj : ∀ c, ∃ x ∈ half z w t, ψ x = c := fun c => by
    have : c ∈ ψ '' half z w t := by rw [half_surj h hp]; trivial
    exact this
  -- the points of the middle circles go to the nodes
  have hmid : ∀ x ∈ half z w t, ∀ n, x ∈ unitDisc (z n) → ‖z n x‖ = Real.sqrt ‖t n‖ → σ x = a n := by
    intro x hx n hd e
    obtain ⟨k1, k2⟩ := Sq_mem_z h ht hx hd
    exact node_of_zero h k1 (k2.trans ((squeeze_zero (hs n) (half_norm hx hd)).2 e))
  have hmid' : ∀ x ∈ half z w t, ∀ n, x ∈ unitDisc (w n) → ‖w n x‖ = Real.sqrt ‖t n‖ → σ x = b n := by
    intro x hx n hd e
    obtain ⟨k1, k2⟩ := Sq_mem_w h ht hx hd
    exact node_of_zero (coords_swap h) k1
      (k2.trans ((squeeze_zero (hs n) (half_norm (by rwa [half_swap]) hd)).2 e))
  have hboth : ∀ n (p r : ℝ), 0 ≤ p → 0 ≤ r → ‖t n‖ ≤ p * p → ‖t n‖ ≤ r * r → p * r = ‖t n‖ →
      p = Real.sqrt ‖t n‖ ∧ r = Real.sqrt ‖t n‖ := by
    intro n p r hp0 hr0 h1 h2 h3
    have k0 : 0 < ‖t n‖ := norm_pos_iff.2 (ht n)
    have hp' : 0 < p := by
      rcases hp0.eq_or_lt with e | e
      · rw [← e] at h3; linarith
      · exact e
    have hr' : 0 < r := by
      rcases hr0.eq_or_lt with e | e
      · rw [← e] at h3; linarith
      · exact e
    have e1 : p = r := le_antisymm (by by_contra hc; nlinarith [not_le.1 hc])
      (by by_contra hc; nlinarith [not_le.1 hc])
    subst e1
    exact ⟨by rw [← h3, Real.sqrt_mul_self hp0], by rw [← h3, Real.sqrt_mul_self hp0]⟩
  have hwd : ∀ x ∈ half z w t, ∀ y ∈ half z w t, ψ x = ψ y → q (σ x) = q (σ y) := by
    intro x hx y hy hxy
    rcases (hp.glue x (half_region hp hx) y (half_region hp hy)).1 hxy with e | ⟨n, e | e⟩
    · rw [e]
    · have e3 := congrArg norm e.2.2
      rw [norm_mul] at e3
      obtain ⟨k1, k2⟩ := hboth n _ _ (norm_nonneg _) (norm_nonneg _) ((hx n).1 e.1)
        ((hy n).2 e.2.1) e3
      rw [hmid x hx n e.1 k1, hmid' y hy n e.2.1 k2, hqab]
    · have e3 := congrArg norm e.2.2
      rw [norm_mul] at e3
      obtain ⟨k1, k2⟩ := hboth n _ _ (norm_nonneg _) (norm_nonneg _) ((hx n).2 e.1)
        ((hy n).1 e.2.1) e3
      rw [hmid' x hx n e.1 k1, hmid y hy n e.2.1 k2, hqab]
  choose r hr1 hr2 using hsurj
  have hκ : ∀ x ∈ half z w t, q (σ (r (ψ x))) = q (σ x) := fun x hx =>
    hwd _ (hr1 _) _ hx (hr2 _)
  -- the points going to a node
  have hfib : ∀ x ∈ half z w t, ∀ n, q (σ x) = q (a n) →
      ∃ ζ : ℂ, ‖ζ‖ = Real.sqrt ‖t n‖ ∧ ψ ((z n).symm ζ) = ψ x := by
    intro x hx n hxn
    have hc : σ x = a n ∨ σ x = b n := by
      rcases glued hab (Quot.eqvGen_exact hxn) with e | ⟨k, _, e⟩ | ⟨k, e1, e⟩
      · exact Or.inl e
      · have := @hab (Sum.inl n) (Sum.inr k) e
        simp at this
      · have : n = k := by simpa using @hab (Sum.inl n) (Sum.inl k) e
        exact Or.inr (this ▸ e1)
    rcases hc with e | e
    · have hd : x ∈ unitDisc (z n) := by
        rw [← Sq_mem_iff h ht n hx]
        show σ x ∈ _
        rw [e]
        exact ⟨(h.z_center n).1, by simp [(h.z_center n).2]⟩
      refine ⟨z n x, ?_, by rw [(z n).left_inv hd.1]⟩
      rw [← squeeze_zero (hs n) (half_norm hx hd), ← (Sq_mem_z h ht hx hd).2]
      show z n (σ x) = 0
      rw [e, (h.z_center n).2]
    · have hd : x ∈ unitDisc (w n) := by
        rw [← Sq_mem_iff' h ht n hx]
        show σ x ∈ _
        rw [e]
        exact ⟨(h.w_center n).1, by simp [(h.w_center n).2]⟩
      have hn : ‖w n x‖ = Real.sqrt ‖t n‖ := by
        rw [← squeeze_zero (hs n) (half_norm (by rwa [half_swap]) hd), ← (Sq_mem_w h ht hx hd).2]
        show w n (σ x) = 0
        rw [e, (h.w_center n).2]
      have g := glue_eq (coords_swap h) (plumbing_swap hp) ((half_region hp hx n).2 hd)
        (show ‖w n x‖ < 1 by simpa using hd.2)
      rw [(w n).left_inv hd.1] at g
      exact ⟨t n / w n x, by rw [norm_div, hn, div_eq_iff (hs n).ne', hss], g.symm⟩
  have hcirc : ∀ n (ζ : ℂ), ‖ζ‖ = Real.sqrt ‖t n‖ →
      (z n).symm ζ ∈ unitDisc (z n) ∧ z n ((z n).symm ζ) = ζ ∧ (z n).symm ζ ∈ half z w t := by
    intro n ζ hζ
    have h1 : ‖ζ‖ < 1 := by rw [hζ]; linarith [ht1 n, hs n]
    obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) h1
    exact ⟨m1, m2, mem_half h (by rw [hζ, hss]) h1⟩
  refine ⟨fun c => q (σ (r c)), ⟨?_, ?_, ?_, ?_⟩, hκ⟩
  · -- continuity
    haveI : CompactSpace (half z w t) := isCompact_iff_compactSpace.1 (half_closed ht1).isCompact
    have hψ : Continuous fun x : half z w t => ψ x :=
      continuousOn_iff_continuous_domRestrict.1
        (hp.localDiffeo.contMDiffOn.continuousOn.mono (half_region hp))
    have hquot : Topology.IsQuotientMap fun x : half z w t => ψ x :=
      hψ.isClosedMap.isQuotientMap hψ fun c => ⟨⟨r c, hr1 c⟩, hr2 c⟩
    rw [hquot.continuous_iff]
    have hσc : Continuous fun x : half z w t => σ x := by
      rw [continuous_iff_continuousAt]
      intro x
      exact ContinuousAt.comp (g := σ) (Sq_cont h ht ht1 x.2) continuousAt_subtype_val
    refine (continuous_quot_mk.comp hσc).congr fun x => (hκ x x.2).symm
  · -- surjectivity
    intro y
    obtain ⟨y, rfl⟩ := Quot.exists_rep y
    suffices hx : ∃ x ∈ half z w t, q (σ x) = q y by
      obtain ⟨x, hx, e⟩ := hx
      exact ⟨ψ x, (hκ x hx).trans e⟩
    have hnode : ∀ n, ∃ x ∈ half z w t, q (σ x) = q (a n) := fun n => by
      have e : ‖((Real.sqrt ‖t n‖ : ℝ) : ℂ)‖ = Real.sqrt ‖t n‖ := by simp
      obtain ⟨m1, m2, m3⟩ := hcirc n _ e
      exact ⟨_, m3, by rw [hmid _ m3 n m1 (by rw [m2, e])]⟩
    by_cases hy : IsNodal a b y
    · obtain ⟨n, rfl | rfl⟩ := hy
      · exact hnode n
      · rw [hqab]; exact hnode n
    by_cases h1 : ∃ n, y ∈ unitDisc (z n)
    · obtain ⟨n, hd⟩ := h1
      obtain ⟨x, hx, e⟩ := Sq_hit h ht ht1 hd fun h0 => hy ⟨n, Or.inl (node_of_zero h hd h0)⟩
      exact ⟨x, hx, congrArg q e⟩
    by_cases h2 : ∃ n, y ∈ unitDisc (w n)
    · obtain ⟨n, hd⟩ := h2
      obtain ⟨x, hx, e⟩ := Sq_hit (coords_swap h) ht ht1 hd fun h0 =>
        hy ⟨n, Or.inr (node_of_zero (coords_swap h) hd h0)⟩
      rw [half_swap] at hx
      rw [Sq_swap h] at e
      exact ⟨x, hx, congrArg q e⟩
    · exact ⟨y, fun n => ⟨fun hd => absurd ⟨n, hd⟩ h1, fun hd => absurd ⟨n, hd⟩ h2⟩,
        congrArg q (Sq_out _ (not_exists.1 h1) (not_exists.1 h2))⟩
  · -- injectivity away from the nodes
    intro c c' hcc
    by_cases hn : IsNodal a b (σ (r c))
    · right
      obtain ⟨n, e | e⟩ := hn
      · exact ⟨n, congrArg q e⟩
      · exact ⟨n, (congrArg q e).trans (hqab n)⟩
    · left
      have : σ (r c) = σ (r c') := by
        rcases glued hab (Quot.eqvGen_exact hcc) with e | ⟨k, e, _⟩ | ⟨k, e, _⟩
        · exact e
        · exact absurd ⟨k, Or.inl e⟩ hn
        · exact absurd ⟨k, Or.inr e⟩ hn
      rw [← hr2 c, ← hr2 c', Sq_inj h ht (hr1 c) (hr1 c') hn this]
  · -- the fibres over the nodes
    intro n
    set F : Circle → X := fun u => ψ ((z n).symm ((Real.sqrt ‖t n‖ : ℝ) * (u : ℂ))) with hF
    have hnorm : ∀ u : Circle, ‖((Real.sqrt ‖t n‖ : ℝ) * (u : ℂ) : ℂ)‖ = Real.sqrt ‖t n‖ := by
      intro u
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hs n).le]
    have hFc : Continuous F := by
      have h1 : Continuous fun u : Circle => (z n).symm ((Real.sqrt ‖t n‖ : ℝ) * (u : ℂ)) := by
        refine (z n).continuousOn_symm.comp_continuous (by fun_prop) fun u => h.z_target n ?_
        rw [mem_closedBall_zero_iff, hnorm]; linarith [ht1 n, hs n]
      exact hp.localDiffeo.contMDiffOn.continuousOn.comp_continuous h1 fun u =>
        half_region hp (hcirc n _ (hnorm u)).2.2
    have hFi : Function.Injective F := by
      intro u v huv
      obtain ⟨m1, m2, m3⟩ := hcirc n _ (hnorm u)
      obtain ⟨k1, k2, k3⟩ := hcirc n _ (hnorm v)
      have hs0 : ((Real.sqrt ‖t n‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hs n).ne'
      rcases (hp.glue _ (half_region hp m3) _ (half_region hp k3)).1 huv with e | ⟨m, e | e⟩
      · have := congrArg (z n) e
        rw [m2, k2] at this
        exact Circle.ext (mul_left_cancel₀ hs0 this)
      · exact absurd e.2.1 (disjoint_left.1 (h.disjoint_zw n m) k1)
      · exact absurd e.1 (disjoint_left.1 (h.disjoint_zw n m) m1)
    have hrange : range F = (fun c => q (σ (r c))) ⁻¹' {q (a n)} := by
      apply Subset.antisymm
      · rintro _ ⟨u, rfl⟩
        obtain ⟨m1, m2, m3⟩ := hcirc n _ (hnorm u)
        show q (σ (r (ψ _))) = q (a n)
        rw [hκ _ m3, hmid _ m3 n m1 (by rw [m2, hnorm])]
      · intro c hc
        obtain ⟨ζ, k1, k2⟩ := hfib (r c) (hr1 c) n hc
        have hs0 : ((Real.sqrt ‖t n‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hs n).ne'
        refine ⟨⟨ζ / (Real.sqrt ‖t n‖ : ℝ), ?_⟩, ?_⟩
        · refine mem_sphere_zero_iff_norm.2 ?_
          rw [norm_div, k1, Complex.norm_real, Real.norm_of_nonneg (hs n).le, div_self (hs n).ne']
        · show ψ ((z n).symm ((Real.sqrt ‖t n‖ : ℝ) * (ζ / (Real.sqrt ‖t n‖ : ℝ)))) = c
          rw [mul_div_cancel₀ _ hs0, k2, hr2]
    exact ⟨((hFc.isClosedEmbedding hFi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)).symm⟩

end

section
open OMA.S_mo_261883 Manifold

theorem annulus_preconnected {l u : ℝ} (hl : 0 ≤ l) :
    IsPreconnected {ζ : ℂ | l < ‖ζ‖ ∧ ‖ζ‖ < u} := by
  have h : {ζ : ℂ | l < ‖ζ‖ ∧ ‖ζ‖ < u} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo l u ×ˢ univ) := by
    ext ζ
    constructor
    · exact fun hζ => ⟨(‖ζ‖, ζ.arg), ⟨hζ, trivial⟩, Complex.norm_mul_exp_arg_mul_I ζ⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have h1 : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hl.trans hr.1.le)]
      show l < _ ∧ _ < u
      rw [h1]
      exact hr
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}
  {a b : ι → S} {z w : ι → OpenPartialHomeomorph S ℂ}

/-- the neighbourhood of size `δ` of the node `n` in the nodal curve, seen in the normalization -/
def nodeNhd (z w : ι → OpenPartialHomeomorph S ℂ) (δ : ℝ) (n : ι) : Set S :=
  (z n).source ∩ z n ⁻¹' ball 0 δ ∪ (w n).source ∩ w n ⁻¹' ball 0 δ

theorem nodeNhd_disjoint (h : IsNodeCoordinates a b z w) {δ : ℝ} (hδ : δ ≤ 1) {m n : ι}
    (hmn : m ≠ n) {x : S} (h1 : x ∈ nodeNhd z w δ m) (h2 : x ∈ nodeNhd z w δ n) : False := by
  have e : ∀ e : OpenPartialHomeomorph S ℂ, x ∈ e.source ∩ e ⁻¹' ball 0 δ → x ∈ unitDisc e :=
    fun e hx => ⟨hx.1, ball_subset_ball hδ hx.2⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact disjoint_left.1 (h.disjoint_zz m n hmn) (e _ h1) (e _ h2)
  · exact disjoint_left.1 (h.disjoint_zw m n) (e _ h1) (e _ h2)
  · exact disjoint_left.1 (h.disjoint_zw n m) (e _ h2) (e _ h1)
  · exact disjoint_left.1 (h.disjoint_ww m n hmn) (e _ h1) (e _ h2)

theorem nodeNhd_node (h : IsNodeCoordinates a b z w) {δ : ℝ} (hδ : 0 < δ) (n : ι) :
    a n ∈ nodeNhd z w δ n ∧ b n ∈ nodeNhd z w δ n :=
  ⟨Or.inl ⟨(h.z_center n).1, by simp [(h.z_center n).2, hδ]⟩,
    Or.inr ⟨(h.w_center n).1, by simp [(h.w_center n).2, hδ]⟩⟩

theorem nodeNhd_sat (h : IsNodeCoordinates a b z w) (hab : Function.Injective (Sum.elim a b))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1) {n : ι} {x y : S} (hy : y ∈ nodeNhd z w δ n)
    (hxy : (Quot.mk _ x : NodalCurve a b) = Quot.mk _ y) : x ∈ nodeNhd z w δ n := by
  rcases glued hab (Quot.eqvGen_exact hxy) with e | ⟨k, e1, e2⟩ | ⟨k, e1, e2⟩
  · exact e ▸ hy
  · by_cases hk : k = n
    · subst hk; rw [e1]; exact (nodeNhd_node h hδ0 k).1
    · exact (nodeNhd_disjoint h hδ hk (nodeNhd_node h hδ0 k).2 (e2 ▸ hy)).elim
  · by_cases hk : k = n
    · subst hk; rw [e1]; exact (nodeNhd_node h hδ0 k).2
    · exact (nodeNhd_disjoint h hδ hk (nodeNhd_node h hδ0 k).1 (e2 ▸ hy)).elim

theorem nodeNhd_open (h : IsNodeCoordinates a b z w) (hab : Function.Injective (Sum.elim a b))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1) (n : ι) :
    IsOpen ((Quot.mk _ : S → NodalCurve a b) '' nodeNhd z w δ n) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have e : (Quot.mk _ : S → NodalCurve a b) ⁻¹' ((Quot.mk _ : S → NodalCurve a b) ''
      nodeNhd z w δ n) = nodeNhd z w δ n := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, hxy⟩
      exact nodeNhd_sat h hab hδ0 hδ hy hxy.symm
    · exact subset_preimage_image _ _
  rw [e]
  exact ((z n).isOpen_inter_preimage isOpen_ball).union ((w n).isOpen_inter_preimage isOpen_ball)

/-- A collapse map which inverts `ψ` away from the nodes maps each neck to a neighbourhood of the
corresponding node. -/
theorem collapse_neck (h : IsNodeCoordinates a b z w) (hab : Function.Injective (Sum.elim a b))
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X}
    (hp : IsPlumbing z w t ψ) {κ : X → NodalCurve a b} (hκ : IsCollapse a b κ) {δ δ₁ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < δ₁) (hδ₁1 : δ₁ ≤ 1) (ht : ∀ n, ‖t n‖ < δ * δ)
    (hK : ∀ x ∈ core z w δ, κ (ψ x) = Quot.mk _ x) (n : ι) {ζ : ℂ} (hζ : ‖t n‖ / δ₁ < ‖ζ‖)
    (hζ1 : ‖ζ‖ < δ₁) : ∃ y ∈ nodeNhd z w δ₁ n, Quot.mk _ y = κ (ψ ((z n).symm ζ)) := by
  have hδ₁0 : 0 < δ₁ := hδ.trans hδ₁
  set A : Set ℂ := {ζ | ‖t n‖ / δ₁ < ‖ζ‖ ∧ ‖ζ‖ < δ₁}
  set φ : ℂ → NodalCurve a b := fun ζ => κ (ψ ((z n).symm ζ)) with hφ
  have hA : ∀ ζ ∈ A, ‖t n‖ < ‖ζ‖ ∧ ‖ζ‖ < 1 := fun ζ hζ =>
    ⟨(le_div_self (norm_nonneg _) hδ₁0 hδ₁1).trans_lt hζ.1, hζ.2.trans_le hδ₁1⟩
  have hφc : ContinuousOn φ A := by
    refine hκ.continuous.comp_continuousOn ((hp.localDiffeo.contMDiffOn.continuousOn).comp
      ((z n).continuousOn_symm.mono fun ζ hζ => ?_) fun ζ hζ => ?_)
    · exact h.z_target n (by simpa using (hA ζ hζ).2.le)
    · exact mem_region h (hA ζ hζ).1 (hA ζ hζ).2
  -- the neck is mapped to the union of the neighbourhoods of the nodes
  have h1 : ∀ ζ ∈ A, ∃ m, ∃ y ∈ nodeNhd z w δ₁ m, Quot.mk _ y = φ ζ := by
    intro ζ hζ
    obtain ⟨y, hy⟩ := Quot.exists_rep (φ ζ)
    by_cases hyc : y ∈ core z w δ₁
    · exfalso
      have hyc' : y ∈ core z w δ := fun m =>
        ⟨fun hd => hδ₁.le.trans ((hyc m).1 hd), fun hd => hδ₁.le.trans ((hyc m).2 hd)⟩
      have ht' : ∀ m, ‖t m‖ < δ := fun m => (ht m).trans_le (by nlinarith)
      obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) (hA ζ hζ).2
      rcases hκ.injective _ _ ((hK y hyc').trans hy) with e | ⟨m, e⟩
      · rcases (hp.glue _ (core_region ht' hyc') _ (mem_region h (hA ζ hζ).1 (hA ζ hζ).2)).1 e with
          e | ⟨m, e | e⟩
        · have := (hyc n).1 (e ▸ m1)
          rw [e, m2] at this
          exact absurd hζ.2 (not_lt.2 this)
        · exact disjoint_left.1 (h.disjoint_zw n m) m1 e.2.1
        · have hmn : m = n := by
            by_contra hne
            exact disjoint_left.1 (h.disjoint_zz m n hne) e.2.1 m1
          subst hmn
          have k1 := (hyc m).2 e.1
          have k2 := congrArg norm e.2.2
          rw [m2, norm_mul] at k2
          have k3 := hζ.1
          rw [div_lt_iff₀ hδ₁0, ← k2] at k3
          nlinarith [norm_nonneg ζ]
      · rw [hK y hyc'] at e
        refine core_not_nodal h hδ hyc' ?_
        rcases glued hab (Quot.eqvGen_exact e) with e | ⟨k, e, _⟩ | ⟨k, e, _⟩
        · exact ⟨m, Or.inl e⟩
        · exact ⟨k, Or.inl e⟩
        · exact ⟨k, Or.inr e⟩
    · simp only [core, mem_ofPred_eq, not_forall, not_and_or, not_le] at hyc
      obtain ⟨m, ⟨hd, hlt⟩ | ⟨hd, hlt⟩⟩ := hyc
      · exact ⟨m, y, Or.inl ⟨hd.1, by simpa using hlt⟩, hy⟩
      · exact ⟨m, y, Or.inr ⟨hd.1, by simpa using hlt⟩, hy⟩
  -- a point of the neck mapped close to the node `n`
  have h2 : ∃ ζ ∈ A, φ ζ ∈ (Quot.mk _ : S → NodalCurve a b) '' nodeNhd z w δ₁ n := by
    have e : ‖((δ : ℝ) : ℂ)‖ = δ := by simp [hδ.le]
    have h3 : ((δ : ℝ) : ℂ) ∈ A := by
      refine ⟨?_, by rw [e]; exact hδ₁⟩
      rw [e, div_lt_iff₀ hδ₁0]
      exact (ht n).trans (by nlinarith)
    obtain ⟨m1, m2⟩ := disc_mk (h.z_target n) (hA _ h3).2
    refine ⟨_, h3, _, Or.inl ⟨m1.1, ?_⟩, (hK _ (mem_core h e.ge (hA _ h3).2)).symm⟩
    simp only [mem_preimage, m2, mem_ball_zero_iff, e]
    exact hδ₁
  have h4 : φ '' A ⊆ (Quot.mk _ : S → NodalCurve a b) '' nodeNhd z w δ₁ n := by
    refine IsPreconnected.subset_left_of_subset_union (nodeNhd_open h hab hδ₁0 hδ₁1 n)
      (v := ⋃ m : {m // m ≠ n}, (Quot.mk _ : S → NodalCurve a b) '' nodeNhd z w δ₁ m)
      (isOpen_iUnion fun m => nodeNhd_open h hab hδ₁0 hδ₁1 m) ?_ ?_ ?_
      ((annulus_preconnected (by positivity)).image φ hφc)
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hc
      obtain ⟨m, y, hy, hxy⟩ := mem_iUnion.1 hc
      exact nodeNhd_disjoint h hδ₁1 m.2 (nodeNhd_sat h hab hδ₁0 hδ₁1 hy hxy.symm) hx
    · rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨m, y, hy, e⟩ := h1 ζ hζ
      by_cases hm : m = n
      · exact Or.inl ⟨y, hm ▸ hy, e⟩
      · exact Or.inr (mem_iUnion.2 ⟨⟨m, hm⟩, y, hy, e⟩)
    · obtain ⟨ζ, k1, k2⟩ := h2
      exact ⟨φ ζ, ⟨ζ, k1, rfl⟩, k2⟩
  obtain ⟨y, hy, e⟩ := h4 ⟨ζ, ⟨hζ, hζ1⟩, rfl⟩
  exact ⟨y, hy, e⟩

/-- The same statement for all points of the larger half of the neck. -/
theorem collapse_half (h : IsNodeCoordinates a b z w) (hab : Function.Injective (Sum.elim a b))
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {t : ι → ℂ} {ψ : S → X}
    (hp : IsPlumbing z w t ψ) {κ : X → NodalCurve a b} (hκ : IsCollapse a b κ) {δ δ₁ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < δ₁) (hδ₁1 : δ₁ ≤ 1) (ht : ∀ n, ‖t n‖ < δ * δ)
    (hK : ∀ x ∈ core z w δ, κ (ψ x) = Quot.mk _ x) {x : S} (hx : x ∈ half z w t)
    (hxc : x ∉ core z w δ₁) :
    ∃ n, x ∈ nodeNhd z w δ₁ n ∧ ∃ y ∈ nodeNhd z w δ₁ n, Quot.mk _ y = κ (ψ x) := by
  have hδ₁0 : 0 < δ₁ := hδ.trans hδ₁
  have hxr := half_region hp hx
  simp only [core, mem_ofPred_eq, not_forall, not_and_or, not_le] at hxc
  obtain ⟨n, ⟨hd, hlt⟩ | ⟨hd, hlt⟩⟩ := hxc
  · refine ⟨n, Or.inl ⟨hd.1, by simpa using hlt⟩, ?_⟩
    have l0 : 0 < ‖z n x‖ := (norm_nonneg _).trans_lt ((hxr n).1 hd)
    have := collapse_neck h hab hp hκ hδ hδ₁ hδ₁1 ht hK n (ζ := z n x) (by
      rw [div_lt_iff₀ hδ₁0]
      have := (hx n).1 hd
      nlinarith) hlt
    rwa [(z n).left_inv hd.1] at this
  · refine ⟨n, Or.inr ⟨hd.1, by simpa using hlt⟩, ?_⟩
    have l0 : 0 < ‖w n x‖ := (norm_nonneg _).trans_lt ((hxr n).2 hd)
    have hτ : 0 < ‖t n‖ := norm_pos_iff.2 (hp.param n).1
    have g := glue_eq (coords_swap h) (plumbing_swap hp) ((hxr n).2 hd)
      (show ‖w n x‖ < 1 by simpa using hd.2)
    rw [(w n).left_inv hd.1] at g
    rw [g]
    refine collapse_neck h hab hp hκ hδ hδ₁ hδ₁1 ht hK n ?_ ?_
    · rw [norm_div]; gcongr
    · rw [norm_div, div_lt_iff₀ l0]
      have := (hx n).2 hd
      nlinarith

/-- The collapse form of stable convergence. The domains `C ν` are plumbings of the nodal curve with
parameters tending to `0`, the complex structures and the maps converge in `C^∞_loc` away from the
nodes, and there are collapse maps `κ ν` from `C ν` to the nodal curve (continuous surjections,
injective except that the preimage of every node is a circle), which invert `ψ ν` on every compact
set without nodes for large `ν`, such that `fν ν` is uniformly close to the composition of `κ ν`
with the limit map on the nodal curve. -/
def CollapseConverges
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (C : ℕ → Type*) [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    (fν : ∀ ν, C ν → M) (a b : ι → S) (f : S → M)
    (hf_node : ∀ x y, NodeRel a b x y → f x = f y) : Prop :=
  ∃ (z w : ι → OpenPartialHomeomorph S ℂ) (t : ℕ → ι → ℂ) (ψ : ∀ ν, S → C ν)
    (κ : ∀ ν, C ν → NodalCurve a b),
    IsNodeCoordinates a b z w ∧
    (∀ n, Tendsto (fun ν ↦ t ν n) atTop (𝓝 0)) ∧
    (∀ᶠ ν in atTop, IsPlumbing z w (t ν) (ψ ν)) ∧
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      SmoothConvAt (fun ν ↦ pullbackComplexStructure (fun ξ ↦ ψ ν (e.symm ξ)))
        (fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ ℂ) ζ) ∧
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      Tendsto (fun q : ℕ × ℂ ↦ fν q.1 (ψ q.1 (e.symm q.2))) (atTop ×ˢ 𝓝 ζ) (𝓝 (f (e.symm ζ))) ∧
      ∀ y₀ : M, f (e.symm ζ) ∈ (extChartAt 𝓘(ℝ, E) y₀).source →
        SmoothConvAt (fun ν ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (fν ν (ψ ν (e.symm ξ))))
          (fun ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (f (e.symm ξ))) ζ) ∧
    (∀ᶠ ν in atTop, IsCollapse a b (κ ν)) ∧
    (∀ K : Set S, IsCompact K → (∀ x ∈ K, ¬ IsNodal a b x) →
      ∀ᶠ ν in atTop, ∀ x ∈ K, κ ν (ψ ν x) = Quot.mk _ x) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∀ᶠ ν in atTop, ∀ c : C ν,
      gDist g (Quot.lift f hf_node (κ ν c)) (fν ν c) < η)

/-- The convergence used in the statement agrees with the collapse form of stable convergence. -/
theorem gromovConverges_iff_collapse [IsManifold 𝓘(ℂ) ω S] [CompactSpace S] [T2Space S] [Nonempty S]
    [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (C : ℕ → Type*) [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)] [∀ ν, T2Space (C ν)]
    (fν : ∀ ν, C ν → M) (a b : ι → S) (hab : Function.Injective (Sum.elim a b))
    (f : S → M) (hf : Continuous f) (hf_node : ∀ x y, NodeRel a b x y → f x = f y) :
    GromovConverges g C fν a b f ↔ CollapseConverges g C fν a b f hf_node := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hfab : ∀ n, f (a n) = f (b n) := fun n => hf_node _ _ ⟨n, rfl, rfl⟩
  -- points close to a node have images close to the image of the node
  have hnear : ∀ {z w : ι → OpenPartialHomeomorph S ℂ}, IsNodeCoordinates a b z w →
      ∀ c : ℝ≥0∞, 0 < c → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ n, ∀ x ∈ nodeNhd z w δ n,
        riemannianEDist 𝓘(ℝ, E) (f (a n)) (f x) < c := by
    intro z w hc c hcpos
    choose d₁ hd₁ hd₁' using fun n =>
      near_center (E := E) (hc.z_center n).1 (hc.z_center n).2 hf hcpos
    choose d₂ hd₂ hd₂' using fun n =>
      near_center (E := E) (hc.w_center n).1 (hc.w_center n).2 hf hcpos
    obtain ⟨δ, hδ, hm⟩ := finmin (fun n => min (d₁ n) (d₂ n)) fun n => lt_min (hd₁ n) (hd₂ n)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun n x hx => ?_⟩
    rcases hx with hx | hx
    · exact hd₁' n x hx.1 (((mem_ball_zero_iff.1 hx.2).trans_le (min_le_left _ _)).trans_le
        ((hm n).trans (min_le_left _ _)))
    · rw [hfab n]
      exact hd₂' n x hx.1 (((mem_ball_zero_iff.1 hx.2).trans_le (min_le_left _ _)).trans_le
        ((hm n).trans (min_le_right _ _)))
  have hthird : ∀ η : ℝ≥0∞, η / 3 ≤ η := fun η => by
    conv_rhs => rw [← ENNReal.add_thirds η]
    exact le_add_self
  constructor
  · intro hG
    obtain ⟨z, w, t, ψ, hc, ht, hpl, hcs, hcv, hu⟩ :=
      (gromovConverges_iff_uniform g C fν a b f hf hf_node).1 hG
    have hu : ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ ν in atTop, ∀ x ∈ half z w (t ν),
        riemannianEDist 𝓘(ℝ, E) (f x) (fν ν (ψ ν x)) < η := hu
    have hsm : ∀ δ : ℝ, 0 < δ → ∀ᶠ ν in atTop, ∀ n, 2 * Real.sqrt ‖t ν n‖ < δ := by
      intro δ hδ
      filter_upwards [t_small ht (show 0 < δ / 2 * (δ / 2) by positivity)] with ν hν n
      have := Real.sqrt_lt_sqrt (norm_nonneg _) (hν n)
      rw [Real.sqrt_mul_self (by positivity)] at this
      linarith
    have hex : ∀ ν, ∃ κ : C ν → NodalCurve a b, IsPlumbing z w (t ν) (ψ ν) →
        (∀ n, 2 * Real.sqrt ‖t ν n‖ < 1) → IsCollapse a b κ ∧ ∀ x ∈ half z w (t ν),
          κ (ψ ν x) = Quot.mk _ (Sq z w (fun n => Real.sqrt ‖t ν n‖) x) := by
      intro ν
      by_cases hgood : IsPlumbing z w (t ν) (ψ ν) ∧ ∀ n, 2 * Real.sqrt ‖t ν n‖ < 1
      · obtain ⟨κ, hκ⟩ := exists_collapse hc hab hgood.1 hgood.2
        exact ⟨κ, fun _ _ => hκ⟩
      · exact ⟨fun _ => Quot.mk _ (Classical.arbitrary S), fun h1 h2 => absurd ⟨h1, h2⟩ hgood⟩
    choose κ hκ using hex
    refine ⟨z, w, t, ψ, κ, hc, ht, hpl, hcs, hcv, ?_, ?_, ?_⟩
    · filter_upwards [hpl, hsm 1 one_pos] with ν h1 h2 using (hκ ν h1 h2).1
    · intro K hK hKn
      obtain ⟨δ, hδ, hKδ⟩ := away hc hK.isClosed hKn
      filter_upwards [hpl, hsm 1 one_pos, hsm δ hδ, t_small ht (mul_pos hδ hδ)] with ν h1 h2 h3 h4
        x hx
      rw [(hκ ν h1 h2).2 x (core_half hδ.le (fun n => (h4 n).le) (hKδ hx)),
        Sq_core hc (fun n => (h1.param n).1) (fun n => (h3 n).le) (hKδ hx)]
    · intro η hη
      have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by simp)
      obtain ⟨δ, hδ, hδ1, hδn⟩ := hnear hc (η / 3) hη3
      filter_upwards [hpl, hsm 1 one_pos, hsm δ hδ, hu _ hη3] with ν h1 h2 h3 h4 c
      obtain ⟨x, hx, rfl⟩ : c ∈ ψ ν '' half z w (t ν) := by rw [half_surj hc h1]; trivial
      have ht0 : ∀ n, t ν n ≠ 0 := fun n => (h1.param n).1
      have hs : ∀ n, 0 < Real.sqrt ‖t ν n‖ := fun n => Real.sqrt_pos.2 (norm_pos_iff.2 (ht0 n))
      rw [(hκ ν h1 h2).2 x hx]
      show riemannianEDist 𝓘(ℝ, E) (f (Sq z w (fun n => Real.sqrt ‖t ν n‖) x)) (fν ν (ψ ν x)) < η
      by_cases hxc : x ∈ core z w δ
      · rw [Sq_core hc ht0 (fun n => (h3 n).le) hxc]
        exact (h4 x hx).trans_le (hthird η)
      have key : ∃ n, x ∈ nodeNhd z w δ n ∧
          Sq z w (fun n => Real.sqrt ‖t ν n‖) x ∈ nodeNhd z w δ n := by
        simp only [core, mem_ofPred_eq, not_forall, not_and_or, not_le] at hxc
        obtain ⟨n, ⟨hd, hlt⟩ | ⟨hd, hlt⟩⟩ := hxc
        · obtain ⟨k1, k2⟩ := Sq_mem_z hc ht0 hx hd
          refine ⟨n, Or.inl ⟨hd.1, by simpa using hlt⟩, Or.inl ⟨k1.1, ?_⟩⟩
          rw [mem_preimage, k2, mem_ball_zero_iff]
          exact (squeeze_le (hs n) (half_norm hx hd)).trans_lt hlt
        · obtain ⟨k1, k2⟩ := Sq_mem_w hc ht0 hx hd
          refine ⟨n, Or.inr ⟨hd.1, by simpa using hlt⟩, Or.inr ⟨k1.1, ?_⟩⟩
          rw [mem_preimage, k2, mem_ball_zero_iff]
          exact (squeeze_le (hs n) (half_norm (by rwa [half_swap]) hd)).trans_lt hlt
      obtain ⟨n, k1, k2⟩ := key
      refine (riemannianEDist_triangle (y := f x)).trans_lt ?_
      rw [← ENNReal.add_thirds η]
      refine ENNReal.add_lt_add ((riemannianEDist_triangle (y := f (a n))).trans_lt ?_) (h4 x hx)
      rw [riemannianEDist_comm (y := f (a n))]
      exact ENNReal.add_lt_add (hδn n _ k2) (hδn n _ k1)
  · rintro ⟨z, w, t, ψ, κ, hc, ht, hpl, hcs, hcv, hκ, hKκ, hu⟩
    have hu : ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ ν in atTop, ∀ c : C ν,
        riemannianEDist 𝓘(ℝ, E) (Quot.lift f hf_node (κ ν c)) (fν ν c) < η := hu
    refine (gromovConverges_iff_uniform g C fν a b f hf hf_node).2
      ⟨z, w, t, ψ, hc, ht, hpl, hcs, hcv, fun η hη => ?_⟩
    have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by simp)
    obtain ⟨δ₁, hδ₁, hδ₁1, hδn⟩ := hnear hc (η / 3) hη3
    have hδ : 0 < δ₁ / 2 := half_pos hδ₁
    have hδlt : δ₁ / 2 < δ₁ := half_lt_self hδ₁
    filter_upwards [hpl, hκ, t_small ht (mul_pos hδ hδ), hu _ hη3,
      hKκ (core z w (δ₁ / 2)) (core_closed (hδlt.le.trans hδ₁1)).isCompact
        (fun x hx => core_not_nodal hc hδ hx)] with ν h1 h2 h3 h4 h5 x hx
    show riemannianEDist 𝓘(ℝ, E) (f x) (fν ν (ψ ν x)) < η
    have h6 := h4 (ψ ν x)
    by_cases hxc : x ∈ core z w δ₁
    · rw [h5 x fun m => ⟨fun hd => hδlt.le.trans ((hxc m).1 hd),
        fun hd => hδlt.le.trans ((hxc m).2 hd)⟩] at h6
      exact h6.trans_le (hthird η)
    · obtain ⟨n, k1, y, k2, k3⟩ := collapse_half hc hab h1 h2 hδ hδlt hδ₁1 h3 h5 hx hxc
      rw [← k3] at h6
      refine (riemannianEDist_triangle (y := f y)).trans_lt ?_
      rw [← ENNReal.add_thirds η]
      refine ENNReal.add_lt_add ((riemannianEDist_triangle (y := f (a n))).trans_lt ?_) h6
      rw [riemannianEDist_comm (y := f (a n))]
      exact ENNReal.add_lt_add (hδn n _ k1) (hδn n _ k2)

end

section
open OMA.S_mo_261883

/-- The stronger version of the result, without connectedness: neither the closed Riemann surfaces
`C ν` nor the nodal curve `NodalCurve a b` are assumed to be connected. -/
theorem main_general : ∀
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    -- the compact symplectic manifold, the almost complex structure and the metric
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    (Ω : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (hΩ : IsSymplectic Ω)
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : IsAlmostComplex J) (hΩJ : IsCompatible Ω J)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x v w, g.inner x v w = Ω x v (J x w))
    -- the injective `J`-holomorphic curves, defined on closed Riemann surfaces
    (C : ℕ → Type*) [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    [∀ ν, IsManifold 𝓘(ℂ) ω (C ν)] [∀ ν, CompactSpace (C ν)] [∀ ν, T2Space (C ν)]
    (fν : ∀ ν, C ν → M) (hfν : ∀ ν, IsJHolomorphic J (fν ν))
    (hfν_inj : ∀ ν, Function.Injective (fν ν))
    -- the limit: an injective stable map from a nodal curve with normalization `S`
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [CompactSpace S] [T2Space S]
    {ι : Type*} [Finite ι] (a b : ι → S) (hab : Function.Injective (Sum.elim a b))
    (f : S → M) (hf : IsJHolomorphic J f) (hf_node : ∀ x y, NodeRel a b x y → f x = f y)
    (hf_stable : IsStable a b f)
    (hf_inj : Function.Injective (Quot.lift f hf_node : NodalCurve a b → M))
    (hconv : GromovConverges g C fν a b f)
    -- the point
    (p : M) (hp : p ∈ range (Quot.lift f hf_node : NodalCurve a b → M)),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ ν₀ : ℕ, ∀ ν > ν₀,
      ((∃ x : S, ¬ IsNodal a b x ∧ f x = p) →
        ContractibleSpace ↥(gBall g p ε ∩ range (fν ν))) ∧
      ((∃ n, f (a n) = p) →
        Nonempty (ContinuousMap.HomotopyEquiv ↥(gBall g p ε ∩ range (fν ν)) Circle)) := by
  intro E _ _ _ M _ _ _ _ _ Ω hΩ J hJ hΩJ g hg C _ _ _ _ _ fν hfν hfi S _ _ _ _ _ ι _ a b hab
    f hf hnode _ hinj hconv p _
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  haveI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  obtain ⟨z, w, t, ψ, hc, ht, hpl, -, hcv, hdiam⟩ := hconv
  have hgl : ∀ x y, f x = f y →
      x = y ∨ (∃ n, x = a n ∧ y = b n) ∨ (∃ n, x = b n ∧ y = a n) := fun x y h =>
    glued hab (Quot.eqvGen_exact (hinj (a₁ := Quot.mk _ x) (a₂ := Quot.mk _ y) h))
  have hgl' : ∀ x y, f x = f y → x = y ∨ (IsNodal a b x ∧ IsNodal a b y) := by
    intro x y h
    rcases hgl x y h with h | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨n, Or.inl h1⟩, ⟨n, Or.inr h2⟩⟩
    · exact Or.inr ⟨⟨n, Or.inr h1⟩, ⟨n, Or.inl h2⟩⟩
  have hskew' : ∀ x y : TangentSpace 𝓘(ℝ, E) p, g.inner p (J p x) y = - g.inner p x (J p y) := by
    intro x y
    rw [hg, hg, hΩJ.invariant, hJ.sq, map_neg, neg_neg]
  have hskew : ∀ x y : E, g.inner p (Jat J p x) y = - g.inner p x (Jat J p y) :=
    hskew'
  have hfc : ∀ ν, Continuous (fν ν) := fun ν => jhol_cont (hfν ν)
  have hneck : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n,
      ∀ x ∈ plumbingRegion z w (t ν), x ∈ unitDisc (z n) → ‖z n x‖ < δ → ‖t ν n‖ / ‖z n x‖ < δ →
        Manifold.riemannianEDist 𝓘(ℝ, E) (f (a n)) (fν ν (ψ ν x)) < η := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := neck_to_node (E := E) (Φ := fun ν x => fν ν (ψ ν x)) (jhol_cont hf) hc ht
      (fun x hx => (conv_surface (Φ := fun ν x => fν ν (ψ ν x))
        (fun e he ζ hζ hn => (hcv e he ζ hζ hn).1) hx).comp
          (tendsto_id.prodMk tendsto_const_nhds)) hdiam η hη
    exact ⟨δ, hδ, h.mono fun ν k n x h1 h2 h3 h4 => k n x ⟨h1, h2, h3, h4⟩⟩
  by_cases h1 : ∃ x : S, ¬ IsNodal a b x ∧ f x = p
  · obtain ⟨x₀, hx₀, hx₀p⟩ := h1
    obtain ⟨ε₀, hε₀, h⟩ := smooth_case (E := E) p hJ.smooth hJ.sq (g.inner p) (g.symm p)
      (g.pos p) hskew hf hfc hfi hgl' hc ht hpl hcv hneck x₀ hx₀ hx₀p
    refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
    refine ⟨N, fun ν hν => ⟨fun _ => hN ν hν.le, ?_⟩⟩
    rintro ⟨n, hn⟩
    exfalso
    rcases hgl' _ _ (hx₀p.trans hn.symm) with h | h
    · exact hx₀ ⟨n, Or.inl h⟩
    · exact hx₀ h.1
  · by_cases h2 : ∃ n, f (a n) = p
    · obtain ⟨m, hm⟩ := h2
      have hmu : ∀ n, f (a n) = p → n = m := by
        intro n hn
        rcases hgl _ _ (hn.trans hm.symm) with h | ⟨k, _, h⟩ | ⟨k, h, _⟩
        · simpa using @hab (Sum.inl n) (Sum.inl m) h
        · simpa using @hab (Sum.inl m) (Sum.inr k) h
        · simpa using @hab (Sum.inl n) (Sum.inr k) h
      obtain ⟨ε₀, hε₀, h⟩ := node_case (E := E) p hJ.smooth hJ.sq (g.inner p) (g.symm p)
        (g.pos p) hskew hf hfc hfi hgl' hc ht hpl hcv hneck m hm
        ((hnode _ _ ⟨m, rfl, rfl⟩).symm.trans hm) hmu
      refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
      exact ⟨N, fun ν hν => ⟨fun h => absurd h h1, fun _ => hN ν hν.le⟩⟩
    · exact ⟨1, one_pos, fun ε _ => ⟨0, fun ν _ => ⟨fun h => absurd h h1, fun h => absurd h h2⟩⟩⟩

end

end OMA.P

open OMA.S_mo_261883

open Filter Set Metric Bundle in
open scoped Topology Manifold ContDiff ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_261883.main := by
  intro E _ _ _ M _ _ _ _ _ Ω hΩ J hJ hΩJ g hg C _ _ _ _ _ _ fν hfν hfi S _ _ _ _ _ ι _ a b hab _
    f hf hnode hst hinj hconv p hp
  exact OMA.P.main_general Ω hΩ J hJ hΩJ g hg C fν hfν hfi a b hab f hf hnode hst hinj hconv p hp
