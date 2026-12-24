import OMAStatements.S_mo_156971

open OMA.S_mo_156971

private def triples (i : Fin 4) := Finset.univ.erase i

private theorem triples_injective : Function.Injective triples := by
  intro i j h
  by_contra hij
  have hi : i ∈ triples j := by simp [triples, hij]
  rw [← h] at hi
  simp [triples] at hi

private theorem triples_independent :
    LinearIndependent (ZMod 2) (fun i => incidence (triples i)) := by
  rw [Fintype.linearIndependent_iff]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156971.main) := by
  intro h
  obtain ⟨e, he⟩ := (h 4 4 triples triples_injective).2 triples_independent
  obtain ⟨a, _, hf⟩ := he 2
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  simp [triples] at h0 h1
  exact (by decide : (0 : Fin 4) ≠ 1) (e.injective (h0.symm.trans h1))
