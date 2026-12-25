import OMAStatements.S_mo_202567

/-!
Source: https://mathoverflow.net/questions/202567
Credit: @Kay0k1

Conditional infinitude criterion at order seven: infinitely many values of a four-entry phase invariant force infinitely many amenable subfactor classes if the invariant sets are constant on each such class. No claim that the Petrescu family satisfies amenability or this rigidity hypothesis.
-/

open OMA.S_mo_202567

theorem OMA.solution : type_of% @OMA.S_mo_202567.main := by
  intro T K H cls amenable s ha hr hinf
  refine ⟨?_, ?_⟩
  · intro hf
    apply hinf
    let f := fun k => ⋃ t ∈ {t | t ∈ s ∧ cls t = k}, phases (H t)
    have fin : ∀ k ∈ cls '' s, (f k).Finite := by
      rintro _ ⟨u,hu,rfl⟩
      apply (Set.finite_range (phase (H u))).subset
      intro z hz
      obtain ⟨t,ht,hz⟩ := Set.mem_iUnion₂.mp hz
      rw [hr t ht.1 u hu ht.2] at hz
      exact hz
    apply (hf.biUnion fin).subset
    intro z hz
    obtain ⟨t,ht,hz⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨cls t, ⟨t,ht,rfl⟩, Set.mem_iUnion₂.mpr ⟨t, ⟨ht,rfl⟩,hz⟩⟩
  · rintro _ ⟨t,ht,rfl⟩; exact ha t ht
