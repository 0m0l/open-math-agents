import OMAReductions.R_arxiv_2309_16252_R1_H1_R2_H2_R1

-- Step arxiv-2309.16252.R1.H1.R2.H2.R1.H2 (per-group realizability).
-- Proof by @YevhenDiachenko0, following the remark of @El-Mallakh in
-- reductions/arxiv-2309.16252.R1.H1.R2.H2.R1.lean: a surjection from the free group on |H| generators maps
-- the derived subgroup onto commutator H = ⊤, so each generator's image is the image of a commutator word.

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1.H2 := by
  intro d _ H _ _ hH _
  classical
  let e : H ≃ Fin (Nat.card H) := Finite.equivFin H
  let f : FreeGroup (Fin (Nat.card H)) →* H := FreeGroup.lift (fun i => e.symm i)
  have hf : Function.Surjective f := by
    intro h
    exact ⟨FreeGroup.of (e h), by simp [f]⟩
  have hmap : (commutator (FreeGroup (Fin (Nat.card H)))).map f = ⊤ := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf, ← commutator_def, hH]
  have hw : ∀ i : Fin (Nat.card H), ∃ w : commutator (FreeGroup (Fin (Nat.card H))),
      f w.val = f (FreeGroup.of i) := by
    intro i
    have hm : f (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin (Nat.card H)))).map f := by
      rw [hmap]; trivial
    obtain ⟨w, hw, hfw⟩ := Subgroup.mem_map.mp hm
    exact ⟨⟨w, hw⟩, hfw⟩
  choose w hw using hw
  exact ⟨Nat.card H, w, f, hf, fun i => (hw i).symm⟩
