import OMAStatements.S_mo_491776

open OMA.S_mo_491776
open Filter MeasureTheory
open scoped Topology unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_491776.main := by
  classical
  intro Ω m P hP η hη f F G hL2 hPoint hCont
  let S (n : ℕ) (ω : Ω) (x : I) : ℝ :=
    ∑ i ∈ Finset.range n, η i ω * f i x
  have hS : ∀ n, Measurable (fun p : Ω × I => S n p.1 p.2) := by
    intro n
    exact Finset.measurable_sum _ (fun i _ =>
      ((hη i).comp measurable_fst).mul ((f i).continuous.measurable.comp measurable_snd))
  have hG : ∀ x, AEMeasurable (fun ω => G ω x) P := by
    intro x
    exact aemeasurable_of_tendsto_metrizable_ae' (f := fun n ω => S n ω x)
      (fun n => ((hS n).comp (measurable_id.prodMk measurable_const)).aemeasurable) (hPoint x)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq I
  let V (k : ℕ) := (hG (d k)).mk (fun ω => G ω (d k))
  have hV : ∀ k, Measurable (V k) := fun k => (hG (d k)).measurable_mk
  have heq : ∀ᵐ ω ∂P, ∀ k, G ω (d k) = V k ω :=
    ae_all_iff.mpr (fun k => (hG (d k)).ae_eq_mk)
  obtain ⟨A, hA, hAm, hAg⟩ := (hCont.and heq).exists_measurable_mem
  let H (ω : Ω) (x : I) := if ω ∈ A then G ω x else 0
  have hHc : ∀ ω, Continuous (H ω) := by
    intro ω
    by_cases hw : ω ∈ A
    · simpa [H, hw] using (hAg ω hw).1
    · simp [H, hw, continuous_const]
  have hHd : ∀ k, Measurable (fun ω => H ω (d k)) := by
    intro k
    have eq : (fun ω => H ω (d k)) = A.indicator (V k) := by
      funext ω
      by_cases hw : ω ∈ A
      · simp [H, hw, (hAg ω hw).2 k]
      · simp [H, hw]
    rw [eq]
    exact (hV k).indicator hAm
  have hHm : ∀ x, Measurable (fun ω => H ω x) := by
    intro x
    have hx : x ∈ closure (Set.range d) := hd x
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha using hu
    refine measurable_of_tendsto_metrizable (f := fun n ω => H ω (d (a n)))
      (fun n => hHd (a n)) ?_
    rw [tendsto_pi_nhds]
    intro ω
    simpa only [ha, Function.comp_def] using ((hHc ω).tendsto x).comp hut
  have hj : Measurable (fun p : Ω × I => H p.1 p.2) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun x ω => H ω x) hHc hHm
    exact h.comp measurable_swap
  have hpointH : ∀ x, ∀ᵐ ω ∂P, Tendsto (fun n => S n ω x) atTop (𝓝 (H ω x)) := by
    intro x
    filter_upwards [hPoint x, hA] with ω hw hwA
    simpa [H, hwA, S] using hw
  have hswap : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure I),
      Tendsto (fun n => S n ω x) atTop (𝓝 (H ω x)) := by
    exact (Measure.ae_ae_comm (measurableSet_tendsto_fun hS hj)).mpr
      (Filter.Eventually.of_forall hpointH)
  filter_upwards [hL2, hswap, hA] with ω hL hpt hw
  let g : C(I, ℝ) := ⟨G ω, (hAg ω hw).1⟩
  refine ⟨g, ?_, fun x => rfl⟩
  let T (n : ℕ) : C(I, ℝ) := ∑ i ∈ Finset.range n, η i ω • f i
  have hT : Tendsto (fun n => ContinuousMap.toLp 2 (volume : Measure I) ℝ (T n))
      atTop (𝓝 (F ω)) := hL
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂(volume : Measure I), ∀ n,
      ContinuousMap.toLp 2 (volume : Measure I) ℝ (T n) x = S n ω x := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure I) (T n)] with x hx
    simpa [T, S, smul_eq_mul] using hx
  apply Lp.ext
  filter_upwards [hlim, hpt, hcoe, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure I) g]
    with x hl hp hc hg
  rw [hg]
  have hl' : Tendsto (fun n => S (ns n) ω x) atTop (𝓝 (F ω x)) := by
    simpa only [hc] using hl
  have hp' := hp.comp hns.tendsto_atTop
  exact tendsto_nhds_unique (by simpa [H, hw, g, Function.comp_def] using hp') hl'
