import OMAStatements.S_mo_406679

-- Credit: @loeforte (shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf61b617a8d040c62af8f7cbbda72a65a07179bd/proofs/mo-406679.lean

open Set

theorem OMA.solution : type_of% @OMA.S_mo_406679.main := by
  classical
  intro G _ I hI hf
  have hex (g : G) : ∃ z, (g, z) ∈ I := by
    obtain ⟨z, hz⟩ := (hf.preimage (f := fun z : ℕ => (g, z))
      (fun _ _ _ _ e => congrArg Prod.snd e)).exists_notMem
    exact ⟨z, by simpa using hz⟩
  let h (g : G) := Nat.find (hex g)
  have spec (g : G) : (g, h g) ∈ I := Nat.find_spec (hex g)
  have cut (g : G) (z : ℕ) : (g, z) ∈ I ↔ h g ≤ z :=
    ⟨Nat.find_min' (hex g), fun hz => hI (Prod.mk_le_mk.mpr ⟨le_rfl, hz⟩) (spec g)⟩
  refine ⟨h, ⟨?_, cut, ?_, ?_⟩, ?_⟩
  · intro a b hab
    exact (cut b (h a)).mp (hI (Prod.mk_le_mk.mpr ⟨hab, le_rfl⟩) (spec a))
  · refine (hf.image Prod.fst).subset fun g hg => ⟨(g, 0), ?_, rfl⟩
    simpa [cut] using hg
  · exact ⟨⟨fun ⟨⟨g, z⟩, hz⟩ => ⟨g, z, by simpa [cut, not_le] using hz⟩,
      fun ⟨g, z⟩ => ⟨(g, z), by simpa [cut, not_le] using z.isLt⟩,
      fun _ => rfl, fun _ => rfl⟩⟩
  · intro p hp
    funext g
    exact le_antisymm ((hp.2.1 g _).mp (spec g))
      ((cut g _).mp ((hp.2.1 g _).mpr le_rfl))
