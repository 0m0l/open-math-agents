import OMAReductions.R_arxiv_1912_03534_R1

-- Credit: @bigdegenenergy

open MeasureTheory Filter Topology UnitAddTorus
open OMA.S_arxiv_1912_03534 (sphericalFrequencies sphericalPartialSum)

private theorem sphericalFrequencies_tendsto (N : ℕ) :
    Tendsto (sphericalFrequencies N) atTop atTop := by
  rw [atTop_finset_eq_iInf]
  simp only [tendsto_iInf, tendsto_principal, Set.mem_Ici, Finset.singleton_subset_iff]
  intro n
  let q : ℝ := ∑ i, (n i : ℝ) ^ 2
  filter_upwards [eventually_ge_atTop (max 1 q)] with r hr
  have h1 : (1 : ℝ) ≤ r := (le_max_left _ _).trans hr
  have h0 : 0 ≤ r := zero_le_one.trans h1
  have hq : q ≤ r ^ 2 := (le_max_right _ _).trans hr |>.trans (by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h0])
  rw [sphericalFrequencies, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => Finset.mem_Icc.mpr ?_, hq⟩
  have hi : (n i : ℝ) ^ 2 ≤ q :=
    Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
  have ha : |(n i : ℝ)| ≤ r := (sq_le_sq₀ (abs_nonneg _) h0).mp (by
    rw [sq_abs]
    exact hi.trans hq)
  obtain ⟨hl, hu⟩ := abs_le.mp (ha.trans (Int.le_ceil r))
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem volume_eq_normalized (N : ℕ) :
    (volume : Measure (UnitAddTorus (Fin N))) =
      Measure.pi (fun _ : Fin N => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle)) = _
  simp only [h]

noncomputable section

-- Use the same normalization as the multivariate Fourier basis.
local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  instIsProbabilityMeasureUnitAddCircleVolume

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_arxiv_1912_03534_R1.H1 := by
  intro N f hf
  have hμ := volume_eq_normalized N
  change _ = (volume : Measure (UnitAddTorus (Fin N))) at hμ
  have hmem : MemLp (⇑f) 2 (volume : Measure (UnitAddTorus (Fin N))) := by
    rw [← hμ]
    exact Lp.memLp f
  let f' := hmem.toLp f
  have hff : f' =ᵐ[volume] f := hmem.coeFn_toLp
  have hc (n : Fin N → ℤ) : mFourierCoeff f' n = mFourierCoeff f n := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [hff] with x hx using congrArg (fun z : ℂ => mFourier (-n) x • z) hx
  let F : (Fin N → ℤ) → C(UnitAddTorus (Fin N), ℂ) :=
    fun n => mFourierCoeff f n • mFourier n
  have hF : Summable (fun n => ‖F n‖) := by
    simpa only [F, norm_smul, mFourier_norm, mul_one] using hf
  obtain ⟨g, hg⟩ := hF.of_norm
  let T := ContinuousMap.toLp (E := ℂ) 2
    (volume : Measure (UnitAddTorus (Fin N))) ℂ
  have hgLp : HasSum (fun n => mFourierCoeff f' n • mFourierLp 2 n) (T g) := by
    simpa only [hc, F, map_smul, T] using T.hasSum hg
  have hEq : T g = f' := hgLp.unique (hasSum_mFourier_series_L2 f')
  have hAE : T g =ᵐ[volume] g := ContinuousMap.coeFn_toLp _ g
  refine ⟨g, g.continuous, ?_, ?_⟩
  · rw [hEq] at hAE
    exact (congrArg (fun μ : Measure (UnitAddTorus (Fin N)) =>
      (g : UnitAddTorus (Fin N) → ℂ) =ᵐ[μ] (f : UnitAddTorus (Fin N) → ℂ)) hμ).mpr
      (hAE.symm.trans hff)
  · have ht : Tendsto (fun r : ℝ => ∑ n ∈ sphericalFrequencies N r, F n)
        atTop (𝓝 g) := hg.comp (sphericalFrequencies_tendsto N)
    unfold sphericalPartialSum
    simpa only [ContinuousMap.sum_apply, F, ContinuousMap.smul_apply,
      smul_eq_mul] using ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
