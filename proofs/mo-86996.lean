import OMAStatements.S_mo_86996

private noncomputable def gAux (x : ℝ) : ℝ :=
  if x ≤ (1 / 2 : ℝ) then 0 else (x - 1 / 2) ^ 2

private noncomputable def dgAux (x : ℝ) : ℝ :=
  if x ≤ (1 / 2 : ℝ) then 0 else 2 * (x - 1 / 2)

private lemma hasDerivAt_gAux (x : ℝ) : HasDerivAt gAux (dgAux x) x := by
  rcases lt_trichotomy x (1 / 2 : ℝ) with hx | rfl | hx
  · have h_eq : gAux =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hy' : y ≤ (1 / 2 : ℝ) := le_of_lt (Set.mem_Iio.mp hy)
      simp only [gAux, hy', ↓reduceIte]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x (0 : ℝ)
    have hd : HasDerivAt gAux 0 x := h0.congr_of_eventuallyEq h_eq
    have hx' : x ≤ (1 / 2 : ℝ) := le_of_lt hx
    simpa only [dgAux, hx', ↓reduceIte] using hd
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h_ev : (fun t : ℝ => t⁻¹ • (gAux (1 / 2 + t) - gAux (1 / 2))) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        fun t => max (0 : ℝ) t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [gAux, le_refl, ↓reduceIte, sub_zero, smul_eq_mul]
      by_cases hle : t ≤ 0
      · have h1 : (1 / 2 : ℝ) + t ≤ 1 / 2 := by linarith
        rw [if_pos h1, mul_zero, max_eq_left hle]
      · have h1 : ¬ ((1 / 2 : ℝ) + t ≤ 1 / 2) := by linarith
        rw [if_neg h1, max_eq_right (le_of_lt (not_le.mp hle))]
        field_simp [ht0]
        ring
    have h_lim : Filter.Tendsto (fun t : ℝ => max (0 : ℝ) t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have h_cont : Continuous (fun t : ℝ => max (0 : ℝ) t) := continuous_const.max continuous_id
      simpa using (h_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa [dgAux] using h_lim.congr' h_ev.symm
  · have h_eq : gAux =ᶠ[nhds x] fun y => (y - 1 / 2) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy' : ¬ (y ≤ (1 / 2 : ℝ)) := not_le.mpr (Set.mem_Ioi.mp hy)
      simp only [gAux, hy', ↓reduceIte]
    have h1 : HasDerivAt (fun y : ℝ => (y - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - (1 / 2 : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
      have hpow := (hasDerivAt_pow 2 (x - (1 / 2 : ℝ))).comp x hsub
      simpa [Function.comp_def, mul_one, pow_one] using hpow
    have hd : HasDerivAt gAux (2 * (x - 1 / 2)) x := h1.congr_of_eventuallyEq h_eq
    have hx' : ¬ (x ≤ (1 / 2 : ℝ)) := not_le.mpr hx
    simpa only [dgAux, hx', ↓reduceIte] using hd

private lemma continuous_dgAux : Continuous dgAux := by
  have h_eq : dgAux = fun x : ℝ => 2 * max (0 : ℝ) (x - 1 / 2) := by
    ext x
    by_cases h : x ≤ (1 / 2 : ℝ)
    · have h0 : x - (1 / 2 : ℝ) ≤ 0 := by linarith
      rw [dgAux, if_pos h, max_eq_left h0, mul_zero]
    · have h0 : 0 ≤ x - (1 / 2 : ℝ) := by linarith
      rw [dgAux, if_neg h, max_eq_right h0]
  rw [h_eq]
  exact continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))

theorem OMA.solution : type_of% @OMA.S_mo_86996.main := by
  refine ⟨fun f g x hfg => hfg.deriv_eq, ?_⟩
  refine ⟨fun _ => 0, gAux, differentiable_const 0, fun x => (hasDerivAt_gAux x).differentiableAt, ?_, ?_⟩
  · filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx' : x ≤ (1 / 2 : ℝ) := le_of_lt (Set.mem_Iio.mp hx)
    simp only [gAux, hx', ↓reduceIte]
  · have h_lhs : (∫ t in (-1 : ℝ)..(1 : ℝ), deriv (fun _ : ℝ => (0 : ℝ)) t) = 0 := by
      simp
    have h_deriv : ∀ t : ℝ, deriv gAux t = dgAux t := fun t => (hasDerivAt_gAux t).deriv
    have h_rhs : (∫ t in (-1 : ℝ)..(1 : ℝ), deriv gAux t) = gAux 1 - gAux (-1) := by
      have h_int : IntervalIntegrable (deriv gAux) MeasureTheory.volume (-1 : ℝ) 1 := by
        have h_cont : Continuous (deriv gAux) := by
          simpa [funext h_deriv] using continuous_dgAux
        exact h_cont.intervalIntegrable _ _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => by rw [h_deriv t]; exact hasDerivAt_gAux t) h_int
    rw [h_lhs, h_rhs]
    norm_num [gAux]
