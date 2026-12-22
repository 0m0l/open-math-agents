import OMAStatements.S_mo_19328

open OMA.S_mo_19328 Metric Set Topology Filter

private lemma D (n : ℕ) : IsDenseInducing (incl n) where
  eq_induced := (induced_compose (g := Subtype.val) (f := incl n)).symm
  dense z := mem_closure_iff_nhds.2 fun U hU => by
    rw [nhds_induced] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨w, hwV, hwB⟩ := mem_closure_iff_nhds.1 (by rw [closure_ball _ one_ne_zero]; exact z.2 : z.1 ∈ closure (ball 0 1)) V hV
    exact ⟨⟨w, ball_subset_closedBall hwB⟩, hVU hwV, ⟨w, hwB⟩, rfl⟩

private lemma U (n : ℕ) : IsUniformInducing (incl n) :=
  isUniformInducing_iff_uniformSpace.2 (UniformSpace.comap_comap (f := incl n) (g := Subtype.val)).symm

theorem OMA.solution : type_of% @OMA.S_mo_19328.main := by
  intro Y _ _ _ X _ _ n _ _ _ _
  let : UniformSpace Y := uniformSpaceOfCompactR1
  have : CompleteSpace Y := completeSpace_iff_isComplete_univ.2 isCompact_univ.isComplete
  constructor
  · rintro ⟨h, F, hF, he, _⟩
    exact ⟨h, (funext fun x => (he x).symm : Subtype.val ∘ h = F ∘ incl n) ▸
      (CompactSpace.uniformContinuous_of_continuous hF).comp (U n).uniformContinuous⟩
  · rintro ⟨h, hu⟩
    have hd := D n
    have hF : Continuous (hd.extend (Subtype.val ∘ h)) := hd.continuous_extend fun z => CompleteSpace.complete
      (((cauchy_nhds (a := z)).comap' (U n).comap_uniformity.le (hd.comap_nhds_neBot z)).map hu)
    have he x : hd.extend (Subtype.val ∘ h) (incl n x) = h x := hd.extend_eq hu.continuous x
    refine ⟨h, _, hF, he, fun z hz => by_contra fun hX => ?_⟩
    have := hd.comap_nhds_neBot z
    have h1 : Tendsto h (comap (incl n) (𝓝 z)) (𝓝 ⟨_, hX⟩) :=
      tendsto_subtype_rng.2 ((hF.continuousAt.tendsto.comp tendsto_comap).congr he)
    have h3 := tendsto_nhds_unique (tendsto_comap : Tendsto (incl n) _ _) (((U n).uniformContinuous.continuous.tendsto _).comp
      (((h.symm.continuous.tendsto _).comp h1).congr fun x => h.symm_apply_apply x))
    rw [h3] at hz
    exact (mem_ball.1 (h.symm ⟨_, hX⟩).2).ne (mem_sphere.1 hz)
