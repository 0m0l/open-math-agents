import OMAStatements.S_mo_154838

open Filter Topology Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_154838.main := by
  intro G _ Θ hne hsep hinf hnorm
  let B : GroupFilterBasis G :=
    { sets := (fun V : Subgroup G => (V : Set G)) '' Θ
      nonempty := hne.image _
      inter_sets := by
        rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
        exact ⟨_, ⟨V ⊓ W, hinf V hV W hW, rfl⟩, by simp⟩
      one' := by
        rintro _ ⟨V, hV, rfl⟩
        exact V.one_mem
      mul' := by
        rintro _ ⟨V, hV, rfl⟩
        refine ⟨_, ⟨V, hV, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact V.mul_mem ha hb
      inv' := by
        rintro _ ⟨V, hV, rfl⟩
        refine ⟨_, ⟨V, hV, rfl⟩, ?_⟩
        intro a ha
        exact V.inv_mem ha
      conj' := by
        rintro x₀ _ ⟨V, hV, rfl⟩
        obtain ⟨W, hW, hWn, hWV⟩ := hnorm V hV
        refine ⟨_, ⟨W, hW, rfl⟩, ?_⟩
        intro a ha
        exact hWV (hWn.conj_mem a ha x₀) }
  letI t : TopologicalSpace G := B.topology
  haveI : IsTopologicalGroup G := inferInstance
  have h1 : (𝓝 (1 : G)).HasBasis (· ∈ Θ) (fun V : Subgroup G => (V : Set G)) := by
    rw [B.nhds_one_eq]
    refine ⟨fun s => ?_⟩
    rw [FilterBasis.mem_filter_iff]
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, h⟩
      exact ⟨V, hV, h⟩
    · rintro ⟨V, hV, h⟩
      exact ⟨_, ⟨V, hV, rfl⟩, h⟩
  refine ⟨IsTopologicalGroup.rightUniformSpace G, ?_, ?_, ?_, ?_, ?_⟩
  · exact inferInstance
  · apply IsTopologicalGroup.t2Space_of_one_sep
    intro x hx
    by_contra hcon
    push Not at hcon
    apply hx
    apply hsep
    intro V hV
    exact hcon _ (h1.mem_of_mem hV)
  · intro x
    rw [← nhds_translation_mul_inv x]
    exact h1.comap _
  · intro x
    rw [← nhds_translation_inv_mul x]
    exact h1.comap _
  · exact h1.comap (fun p : G × G => p.2 * p.1⁻¹)
