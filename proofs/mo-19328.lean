import OMAStatements.S_mo_19328

open OMA.S_mo_19328 Metric Set Topology Filter

namespace OMA.P_mo_19328

private lemma isDenseInducing_incl (n : ℕ) : IsDenseInducing (incl n) where
  eq_induced := (induced_compose (g := Subtype.val) (f := incl n)).symm
  dense := by
    intro z
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced] at hU
    rcases hU with ⟨V, hV, hVU⟩
    have hz_cl : z.val ∈ closure (ball (0 : Fin n → ℝ) 1) := by
      rw [closure_ball (0 : Fin n → ℝ) one_ne_zero]
      exact z.2
    rw [mem_closure_iff_nhds] at hz_cl
    rcases hz_cl V hV with ⟨w, hwV, hwB⟩
    exact ⟨⟨w, ball_subset_closedBall hwB⟩, hVU hwV, ⟨w, hwB⟩, rfl⟩

private lemma isUniformInducing_incl (n : ℕ) : IsUniformInducing (incl n) := by
  rw [isUniformInducing_iff_uniformSpace]
  exact (UniformSpace.comap_comap (f := incl n) (g := Subtype.val)).symm

theorem proof : type_of% @OMA.S_mo_19328.main := by
  intro Y _ _ _ X _ _ n _ _ _ _
  let : UniformSpace Y := uniformSpaceOfCompactR1
  have : CompleteSpace Y := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  constructor
  · rintro ⟨h, F, hF_cont, hF_eq, _⟩
    refine ⟨h, ?_⟩
    have hF_uc : UniformContinuous F :=
      CompactSpace.uniformContinuous_of_continuous hF_cont
    have hincl_uc : UniformContinuous (incl n) :=
      (isUniformInducing_incl n).uniformContinuous
    have hcomp : Subtype.val ∘ h = F ∘ incl n := by
      funext x
      exact (hF_eq x).symm
    rw [hcomp]
    exact hF_uc.comp hincl_uc
  · rintro ⟨h, huc⟩
    have hdi := isDenseInducing_incl n
    have hui := isUniformInducing_incl n
    let F : Disk n → Y := hdi.extend (Subtype.val ∘ h)
    have hF_cont : Continuous F := by
      apply hdi.continuous_extend
      intro z
      have : (comap (incl n) (nhds z)).NeBot := hdi.comap_nhds_neBot z
      have hcauchy_l : Cauchy (comap (incl n) (nhds z)) :=
        (cauchy_nhds (a := z)).comap' hui.comap_uniformity.le this
      have hcauchy_map : Cauchy (map (Subtype.val ∘ h) (comap (incl n) (nhds z))) :=
        hcauchy_l.map huc
      exact CompleteSpace.complete hcauchy_map
    have hF_eq : ∀ x : InteriorDisk n, F (incl n x) = (h x : Y) :=
      fun x => hdi.extend_eq huc.continuous x
    refine ⟨h, F, hF_cont, hF_eq, ?_⟩
    intro z hz
    by_contra hnotX
    let y : ↥(Xᶜ) := ⟨F z, hnotX⟩
    let x₀ : InteriorDisk n := h.symm y
    let l : Filter (InteriorDisk n) := Filter.comap (incl n) (nhds z)
    have hl_ne : l.NeBot := hdi.comap_nhds_neBot z
    have h_incl_z : Tendsto (incl n) l (nhds z) := tendsto_comap
    have h_val : Tendsto (Subtype.val ∘ h) l (nhds (y : Y)) := by
      have h1 : Tendsto (F ∘ incl n) l (nhds (F z)) :=
        hF_cont.continuousAt.tendsto.comp h_incl_z
      have hcomp : F ∘ incl n = Subtype.val ∘ h := funext hF_eq
      rw [hcomp] at h1
      exact h1
    have h_h : Tendsto h l (nhds y) := tendsto_subtype_rng.mpr h_val
    have h_id : Tendsto id l (nhds x₀) := by
      have h1 : Tendsto (h.symm ∘ h) l (nhds (h.symm y)) :=
        h.symm.continuous.continuousAt.tendsto.comp h_h
      have hcomp : h.symm ∘ h = id := by funext x; exact h.symm_apply_apply x
      rw [hcomp] at h1
      exact h1
    have h_incl_x₀ : Tendsto (incl n) l (nhds (incl n x₀)) :=
      (isUniformInducing_incl n).uniformContinuous.continuous.continuousAt.tendsto.comp h_id
    have hzx : z = incl n x₀ := tendsto_nhds_unique h_incl_z h_incl_x₀
    have h1 : dist z.val 0 = 1 := mem_sphere.mp hz
    have h2 : dist x₀.val 0 < 1 := mem_ball.mp x₀.2
    rw [hzx] at h1
    exact ne_of_lt h2 h1

end OMA.P_mo_19328

theorem OMA.solution : type_of% @OMA.S_mo_19328.main :=
  OMA.P_mo_19328.proof
