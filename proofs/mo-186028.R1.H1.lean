import OMAReductions.R_mo_186028_R1

-- Credit: @bigdegenenergy.

open Filter Topology

theorem OMA.solution : OMA.R_mo_186028_R1.H1 := by
  classical
  intro F B b hnontrivial hB hfree
  obtain ⟨z, hz⟩ := hnontrivial
  let g : B → F := fun a => if a = b then z else 1
  have hg : Tendsto g cofinite (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne b] with a ha
    simp [g, ha]
  obtain ⟨q, hq, _⟩ := hfree F g hg
  have hq_b : q b = z := by simpa [g] using hq b
  have hb : (b : F) ≠ 1 := by
    intro h
    have hq_one : q b = 1 := by rw [h, map_one]
    exact hz (hq_b.symm.trans hq_one)
  let f : B → F := fun a => if a = b then 1 else (a : F)
  have hf : Tendsto f cofinite (𝓝 1) := by
    apply hB.congr'
    filter_upwards [eventually_cofinite_ne b] with a ha
    simp [f, ha]
  obtain ⟨r, hr, _⟩ := hfree F f hf
  refine ⟨r, hb, ?_, ?_⟩
  · simpa [f] using hr b
  let K := r.toMonoidHom.eqLocus (MonoidHom.id F)
  have hK : IsClosed (K : Set F) := by
    change IsClosed {x : F | r x = x}
    exact isClosed_eq r.continuous continuous_id
  have hsub : B \ {(b : F)} ⊆ (K : Set F) := by
    intro x hx
    have hne : (⟨x, hx.1⟩ : B) ≠ b := by
      intro h
      exact hx.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))
    change r x = x
    simpa [f, hne] using hr ⟨x, hx.1⟩
  have hclosure : Subgroup.closure (B \ {(b : F)}) ≤ K :=
    (Subgroup.closure_le K).2 hsub
  exact (Subgroup.closure _).topologicalClosure_minimal hclosure hK
