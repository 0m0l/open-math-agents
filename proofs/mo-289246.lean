import OMAStatements.S_mo_289246
import Mathlib

theorem OMA.aux289246 {k : ℕ} {d : Fin k → ℕ} (i : Fin k)
    (x : {s : (Σ j, Fin (d j)) // s.1 = i}) : HEq x.1.2 (Equiv.sigmaSubtype i x) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := x
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_289246.main := by
  have hB : ∀ n : ℕ, OMA.S_mo_289246.borel n = ⊥ := by
    intro n
    rw [Subgroup.eq_bot_iff_forall]
    intro w hw
    have hw' : ∀ j x, w x ≤ j ↔ x ≤ j := hw
    ext x
    exact le_antisymm ((hw' x x).2 le_rfl) ((hw' (w x) x).1 le_rfl)
  refine ⟨?_, ?_⟩
  · intro k _ d _
    refine ⟨Equiv.Perm.sigmaCongrRightHom_injective, ?_⟩
    ext w
    constructor
    · rintro ⟨F, rfl⟩
      intro j x
      simp [Equiv.Perm.sigmaCongrRightHom_apply]
    · intro hw
      have hw' : ∀ j x, (w x).1 ≤ j ↔ x.1 ≤ j := hw
      have h : ∀ x, (w x).1 = x.1 := fun x =>
        le_antisymm ((hw' x.1 x).2 le_rfl) ((hw' (w x).1 x).1 le_rfl)
      refine ⟨fun i => (Equiv.sigmaSubtype i).permCongr
        (w.subtypePerm (fun x => by simp [h])), ?_⟩
      ext x : 1
      obtain ⟨i, a⟩ := x
      rw [Equiv.Perm.sigmaCongrRightHom_apply]
      have hi : (w ⟨i, a⟩).1 = i := h _
      apply Sigma.ext
      · exact hi.symm
      · exact (OMA.aux289246 i ⟨w ⟨i, a⟩, hi⟩).symm
  · intro n _
    refine ⟨hB n, ?_, ?_⟩
    · intro w
      ext g
      simp [OMA.S_mo_289246.cell, hB n]
    · ext g
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨g, by simp [OMA.S_mo_289246.cell, hB n]⟩
