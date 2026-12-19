import OMAStatements.S_mo_154838

open Filter Topology Uniformity in
theorem OMA.solution : type_of% @OMA.S_mo_154838.main := by
  intro G _ Θ hne hsep hinf hnorm
  let B : GroupFilterBasis G :=
    { sets := (fun V : Subgroup G => (V : Set G)) '' Θ
      nonempty := hne.image _
      inter_sets := by
        rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
        exact ⟨_, ⟨V ⊓ W, hinf V hV W hW, rfl⟩, fun a ha => ha⟩
      one' := by
        rintro _ ⟨V, -, rfl⟩
        exact V.one_mem
      mul' := by
        rintro _ ⟨V, hV, rfl⟩
        refine ⟨_, ⟨V, hV, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact V.mul_mem ha hb
      inv' := by
        rintro _ ⟨V, hV, rfl⟩
        exact ⟨_, ⟨V, hV, rfl⟩, fun a ha => V.inv_mem ha⟩
      conj' := by
        rintro x₀ _ ⟨V, hV, rfl⟩
        obtain ⟨W, hW, hWn, hWV⟩ := hnorm V hV
        exact ⟨_, ⟨W, hW, rfl⟩, fun a ha => hWV (hWn.conj_mem a ha x₀)⟩ }
  let t : TopologicalSpace G := B.topology
  have : IsTopologicalGroup G := B.isTopologicalGroup
  have hB1 : (𝓝 (1 : G)).HasBasis (· ∈ Θ) (fun V => (V : Set G)) := by
    have h := B.nhds_one_hasBasis
    rw [hasBasis_iff] at h ⊢
    intro s
    rw [h]
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, hs⟩
      exact ⟨V, hV, hs⟩
    · rintro ⟨V, hV, hs⟩
      exact ⟨_, ⟨V, hV, rfl⟩, hs⟩
  have hR : ∀ x : G, (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | y * x⁻¹ ∈ V}) := by
    intro x
    rw [← nhds_translation_mul_inv]
    exact hB1.comap _
  refine ⟨IsTopologicalGroup.rightUniformSpace G, inferInstance, ?_, hR, ?_, ?_⟩
  · refine IsTopologicalGroup.t2Space_of_one_sep fun x hx => ?_
    obtain ⟨V, hV, hxV⟩ : ∃ V ∈ Θ, x ∉ V := by
      by_contra hc
      exact hx (hsep x fun V hV => by_contra fun h => hc ⟨V, hV, h⟩)
    exact ⟨_, hB1.mem_of_mem hV, hxV⟩
  · intro x
    refine (hR x).to_hasBasis (fun V hV => ?_) (fun V hV => ?_)
    · obtain ⟨W, hW, hWn, hWV⟩ := hnorm V hV
      refine ⟨W, hW, fun y hy => hWV ?_⟩
      have := hWn.conj_mem _ hy x
      simpa [mul_assoc] using this
    · obtain ⟨W, hW, hWn, hWV⟩ := hnorm V hV
      refine ⟨W, hW, fun y hy => hWV ?_⟩
      have := hWn.conj_mem _ hy x⁻¹
      simpa [mul_assoc] using this
  · exact hB1.comap (fun p : G × G => p.2 * p.1⁻¹)
