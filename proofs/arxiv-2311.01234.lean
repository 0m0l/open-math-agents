import OMAStatements.S_arxiv_2311_01234

open OMA.S_arxiv_2311_01234
open Filter MeasureTheory Set
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_01234.main := by
  intro d m μ hμ ν hν drift weight hDrift hAC hND hWeight
  let X := (Coordinates (d + 1) × Frequency d) × Coordinates m
  let a : X → ℝ := fun x => transportSymbol (drift (x.1.1, x.2)) x.1.2
  let b : X → ℝ := fun x => spatialSquare x.1.2
  let F : ℝ → X → ℂ := fun δ x => multiplier δ (drift (x.1.1, x.2)) x.1.2 • weight x
  have hCoord (j : Fin (d + 1)) : Measurable (fun x : X => x.1.2.val j) := by
    have hc : Measurable (fun y : Coordinates (d + 1) => y j) :=
      (PiLp.continuous_apply 2 _ j).measurable
    have hv : Measurable (fun x : X => x.1.2.val) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
    exact hc.comp hv
  have hD (j : Fin d) : Measurable (fun x : X => drift (x.1.1, x.2) j) :=
    (PiLp.continuous_apply 2 _ j).measurable.comp
      (hDrift.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have ha : Measurable a := by
    change Measurable (fun x : X => x.1.2.val 0 +
      ∑ j : Fin d, drift (x.1.1, x.2) j * x.1.2.val j.succ)
    exact (hCoord 0).add (Finset.measurable_sum _ fun j _ => (hD j).mul (hCoord j.succ))
  have hb : Measurable b := by
    change Measurable (fun x : X => ∑ j : Fin d, (x.1.2.val j.succ)^2)
    exact Finset.measurable_sum _ fun j _ => (hCoord j.succ).pow_const 2
  have hb₀ (x : X) : 0 ≤ b x := by
    exact Finset.sum_nonneg fun j _ => sq_nonneg (x.1.2.val j.succ)
  have hMeas (δ : ℝ) : AEStronglyMeasurable (F δ) (ν.prod μ) := by
    have hn : Measurable (fun x => δ * b x) := measurable_const.mul hb
    have hd : Measurable (fun x => (a x)^2 + δ * b x) := (ha.pow_const 2).add hn
    exact (hn.div hd).aestronglyMeasurable.smul hWeight.aestronglyMeasurable
  have hBound (δ : ℝ) (hδ : 0 < δ) (x : X) : ‖F δ x‖ ≤ ‖weight x‖ := by
    have hn : 0 ≤ δ * b x := mul_nonneg hδ.le (hb₀ x)
    have hd : 0 ≤ (a x)^2 + δ * b x := add_nonneg (sq_nonneg _) hn
    have hle : δ * b x / ((a x)^2 + δ * b x) ≤ 1 := by
      rcases hd.eq_or_lt with hz | hp
      · rw [← hz, div_zero]
        exact zero_le_one
      · exact (div_le_one hp).2 (le_add_of_nonneg_left (sq_nonneg _))
    change ‖(δ * b x / ((a x)^2 + δ * b x)) • weight x‖ ≤ ‖weight x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn hd)]
    simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg (weight x))
  have hNonzero : ∀ᵐ x ∂ν.prod μ, a x ≠ 0 := by
    have hgood : ∀ᵐ z ∂ν.map Prod.fst, ∀ ξ : Frequency d,
        ∀ᵐ v ∂μ, transportSymbol (drift (z, v)) ξ ≠ 0 :=
      hAC.ae_le hND
    have hLift := ae_of_ae_map measurable_fst.aemeasurable hgood
    apply (Measure.ae_prod_iff_ae_ae ((ha (measurableSet_singleton (0 : ℝ))).compl)).2
    filter_upwards [hLift] with z hz
    exact hz z.2
  have hLim : ∀ᵐ x ∂ν.prod μ, Tendsto (fun δ => F δ x) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    filter_upwards [hNonzero] with x hx
    have hn : ContinuousAt (fun δ : ℝ => δ * b x) 0 := by fun_prop
    have hd : ContinuousAt (fun δ : ℝ => (a x)^2 + δ * b x) 0 := by fun_prop
    have hden : (a x)^2 + (0 : ℝ) * b x ≠ 0 := by simpa using pow_ne_zero 2 hx
    have hm : ContinuousAt (fun δ : ℝ => δ * b x / ((a x)^2 + δ * b x)) 0 :=
      hn.div hd hden
    have hsmul : ContinuousAt (fun δ : ℝ => F δ x) 0 :=
      hm.smul (continuousAt_const (y := weight x))
    have hz : F 0 x = 0 := by simp [F, multiplier]
    rw [← hz]
    exact hsmul.tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := eventually_mem_nhdsWithin
  have hInt : Tendsto (fun δ => ∫ x, F δ x ∂ν.prod μ) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℂ))
        (fun x => ‖weight x‖) (Eventually.of_forall hMeas)
        (hPos.mono fun δ hδ => Eventually.of_forall (hBound δ hδ)) hWeight.norm hLim
  refine hInt.congr' ?_
  filter_upwards [hPos] with δ hδ
  exact integral_prod (F δ) (hWeight.norm.mono' (hMeas δ)
    (Eventually.of_forall (hBound δ hδ)))
