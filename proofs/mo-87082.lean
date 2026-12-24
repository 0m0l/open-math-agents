import OMAStatements.S_mo_87082

open Filter Topology
open OMA.S_mo_87082

theorem OMA.solution : type_of% @OMA.S_mo_87082.main := by
  intro U X _ _ _ _ π _ hπ F hF
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    exact hπ.comp (hF.1 f hf)
  · intro v hv
    choose u hu heq using hv
    obtain ⟨s, f, hs, hf, hconv⟩ := hF.2 u hu
    refine ⟨s, π ∘ f, hs, hπ.comp hf, ?_⟩
    let limit : C(U, unitDisk) := ⟨f, hf.continuous⟩
    let seq : ℕ → C(U, unitDisk) :=
      fun n => ⟨u (s n), (hF.1 _ (hu (s n))).continuous⟩
    let projection : C(unitDisk, X) := ⟨π, hπ.continuous⟩
    have hseq : Tendsto seq atTop (𝓝 limit) :=
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hconv
    have hprojected :
        Tendsto (fun n => projection.comp (seq n)) atTop (𝓝 (projection.comp limit)) :=
      projection.continuous_postcomp.continuousAt.tendsto.comp hseq
    have heq' : (fun n => (⇑(projection.comp (seq n)) : U → X)) = v ∘ s :=
      funext fun n => heq (s n)
    intro K hK
    rw [← heq']
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hprojected K hK
