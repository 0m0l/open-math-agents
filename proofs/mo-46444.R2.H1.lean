import OMAReductions.R_mo_46444_R2

-- Reused by lts-wiki: OMA.R_mo_46444_R2.H1 states the same proposition as OMA.R_mo_46444_R1.H1,
-- solved in proofs/mo-46444.R1.H1.lean (LTS c00e96f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c00e96ff94e7de150c51142b3bbc020c79116115/proofs/mo-46444.R1.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_mo_46444_R2.H1 := by
  intro n hn hcyc hg
  obtain ⟨G, inst, hcard, hinj, -⟩ := hg
  have h0 : 0 < n := by omega
  have key : (⟨0, h0⟩ : Fin n) = ⟨1, hn⟩ := by
    apply hinj
    haveI c0 : IsCyclic (G ⟨0, h0⟩) := @hcyc (G ⟨0, h0⟩) (inst _) (hcard _)
    haveI c1 : IsCyclic (G ⟨1, hn⟩) := @hcyc (G ⟨1, hn⟩) (inst _) (hcard _)
    exact ⟨@mulEquivOfCyclicCardEq (G ⟨0, h0⟩) (G ⟨1, hn⟩) (inst _) (inst _) c0 c1
      ((hcard _).trans (hcard _).symm)⟩
  have hv := congrArg Fin.val key
  simp at hv
