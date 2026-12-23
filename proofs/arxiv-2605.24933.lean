import OMAStatements.S_arxiv_2605_24933

open OMA.S_arxiv_2605_24933
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_24933.main := by
  classical
  intro V _ _ G
  let z0 : PathCover G :=
    { count := Fintype.card V
      length := fun _ => 0
      vertices := (Equiv.sigmaUnique (Fin (Fintype.card V)) (fun _ => Fin 1)).trans
        (Fintype.equivFin V).symm
      step := fun _ j => Fin.elim0 j }
  have z2 (C : PathCover G) : (∑ i, C.length i) + C.count = Fintype.card V := by
    have h := Fintype.card_congr C.vertices
    simpa [Finset.sum_add_distrib] using h
  let P : Set ℕ := {p | ∃ C : PathCover G, p = C.count}
  let E : Set ℕ := {e | ∃ C : PathCover G, e = ∑ i, C.length i}
  have hP : P.Nonempty := ⟨z0.count, z0, rfl⟩
  obtain ⟨z1, hbest⟩ := Nat.sInf_mem hP
  have hE : E.Nonempty := ⟨∑ i, z1.length i, z1, rfl⟩
  have z3 : BddAbove E := by
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨C, rfl⟩
    have h := z2 C
    omega
  change sSup E = Fintype.card V - sInf P
  apply le_antisymm
  · apply csSup_le hE
    rintro _ ⟨C, rfl⟩
    have h := z2 C
    have z4 : sInf P ≤ C.count := Nat.sInf_le ⟨C, rfl⟩
    omega
  · apply le_csSup z3
    refine ⟨z1, ?_⟩
    have h := z2 z1
    change sInf P = z1.count at hbest
    omega
