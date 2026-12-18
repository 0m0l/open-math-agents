import OMAStatements.S_arxiv_2501_01976

open MeasureTheory Filter Topology
open OMA.S_arxiv_2501_01976

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα _hα1 hγ
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (cumulative α γ) (density α γ t) t := by
    intro t ht
    have hpos : 0 < 1 + t / γ := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + x / γ) (1 / γ) t := by
      simpa using ((hasDerivAt_id t).div_const γ).const_add (1 : ℝ)
    have h2 := h1.rpow_const (p := α) (Or.inl hpos.ne')
    have h3 := (h2.inv (Real.rpow_pos_of_pos hpos α).ne').const_sub (1 : ℝ)
    have h3' : HasDerivAt (cumulative α γ) (density α γ t) t := by
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · have hpow : (1 + t / γ) ^ (α - 1) / ((1 + t / γ) ^ α) ^ 2 =
            1 / (1 + t / γ) ^ (1 + α) := by
          rw [← Real.rpow_natCast ((1 + t / γ) ^ α) 2, ← Real.rpow_mul hpos.le,
            ← Real.rpow_sub hpos, one_div, ← Real.rpow_neg hpos.le]
          congr 1
          norm_num
          ring
        calc
          -(-(1 / γ * α * (1 + t / γ) ^ (α - 1)) / ((1 + t / γ) ^ α) ^ 2)
            = (α / γ) * ((1 + t / γ) ^ (α - 1) / ((1 + t / γ) ^ α) ^ 2) := by ring
          _ = (α / γ) * (1 / (1 + t / γ) ^ (1 + α)) := by rw [hpow]
          _ = density α γ t := by simp [density, div_eq_mul_inv]
      · simp [cumulative, one_div]
    exact h3'
  have hcont : ContinuousWithinAt (cumulative α γ) (Set.Ici 0) 0 :=
    (hderiv 0 le_rfl).continuousAt.continuousWithinAt
  have htend : Tendsto (cumulative α γ) atTop (𝓝 1) := by
    have h_lin : Tendsto (fun t : ℝ => 1 + t / γ) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const hγ)
    have h_pow : Tendsto (fun t : ℝ => (1 + t / γ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp h_lin
    have h_inv : Tendsto (fun t : ℝ => 1 / (1 + t / γ) ^ α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_pow
    change Tendsto (fun t : ℝ => 1 - 1 / (1 + t / γ) ^ α) atTop (𝓝 1)
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub h_inv
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ density α γ t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hpos : 0 < 1 + t / γ := by positivity
    unfold density
    positivity
  have hint : IntegrableOn (density α γ) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont (fun t ht => hderiv t ht.le) hnonneg htend
  have hval : (∫ t in Set.Ioi (0 : ℝ), density α γ t) = 1 := by
    have h0 : cumulative α γ 0 = 0 := by simp [cumulative]
    simpa [h0] using integral_Ioi_of_hasDerivAt_of_tendsto hcont
      (fun t ht => hderiv t ht.le) hint htend
  exact ⟨by simp [cumulative], fun t ht => hderiv t ht.le, hint, hval⟩
