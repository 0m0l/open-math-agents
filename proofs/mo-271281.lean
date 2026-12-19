import OMAStatements.S_mo_271281
import Mathlib

/-!
A Noetherian space is compact. Conversely, if the domain is compact, finitely many chart sources
cover it, and every set s is the finite union of the sets e.symm '' (e '' (s ∩ e.source)); the inner
sets are compact (all subsets of a Noetherian space are), and e.symm is continuous on e.target.
-/

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  · intro hc
    choose e he _ using hf
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => (e x).source) (fun x => (e x).open_source)
      (fun x _ => Set.mem_iUnion.2 ⟨x, he x⟩)
    rw [TopologicalSpace.noetherianSpace_iff_isCompact]
    intro s
    have hs : s = ⋃ i ∈ t, (e i).symm '' ((e i) '' (s ∩ (e i).source)) := by
      apply Set.Subset.antisymm
      · intro y hy
        obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
        exact Set.mem_iUnion₂.2 ⟨i, hi, e i y, ⟨y, ⟨hy, hyi⟩, rfl⟩, (e i).left_inv hyi⟩
      · intro y hy
        obtain ⟨i, _, z, ⟨w, ⟨hw, hwi⟩, rfl⟩, rfl⟩ := Set.mem_iUnion₂.1 hy
        rw [(e i).left_inv hwi]
        exact hw
    rw [hs]
    exact t.isCompact_biUnion fun i _ =>
      (TopologicalSpace.NoetherianSpace.isCompact _).image_of_continuousOn
        ((e i).continuousOn_symm.mono (by
          rintro _ ⟨w, ⟨_, hwi⟩, rfl⟩
          exact (e i).map_source hwi))
