import OMAStatements.S_arxiv_1902_09642
import Mathlib

namespace OMA.P_arxiv_1902_09642

open OMA.S_arxiv_1902_09642

theorem julia_closed (R : Sphere → Sphere) : IsClosed (julia R) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  unfold julia at hz
  rw [compl_compl] at hz
  obtain ⟨U, hU, hzU, hE⟩ := hz
  refine ⟨U, ?_, hU, hzU⟩
  intro w hw
  unfold julia
  rw [compl_compl]
  exact ⟨U, hU, hw, hE⟩

theorem inv_left (g : Rotation) (z : Sphere) : g.val.2 (g.val.1 z) = z := by
  obtain ⟨M, hM⟩ := g.2
  rw [← hM]
  simp [evaluation]

theorem inv_right (g : Rotation) (z : Sphere) : g.val.1 (g.val.2 z) = z := by
  obtain ⟨M, hM⟩ := g.2
  rw [← hM]
  simp [evaluation]

theorem sym_eq (R : Sphere → Sphere) :
    symmetries R = {g : Rotation | ∀ z ∈ julia R, g.val.1 z ∈ julia R} ∩
      {g : Rotation | ∀ z ∈ julia R, g.val.2 z ∈ julia R} := by
  ext g
  simp only [symmetries, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun z hz => h ▸ Set.mem_image_of_mem _ hz, fun z hz => ?_⟩
    rw [← h] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [inv_left]
    exact hw
  · rintro ⟨h1, h2⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact h1 w hw
    · intro z hz
      exact ⟨g.val.2 z, h2 z hz, inv_right g z⟩

end OMA.P_arxiv_1902_09642

open OMA.S_arxiv_1902_09642 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  rw [OMA.P_arxiv_1902_09642.sym_eq]
  have hJ := OMA.P_arxiv_1902_09642.julia_closed R
  refine IsClosed.inter ?_ ?_
  · simp only [Set.setOf_forall]
    refine isClosed_biInter fun z _ => hJ.preimage ?_
    exact (continuous_apply z).comp (continuous_fst.comp continuous_subtype_val)
  · simp only [Set.setOf_forall]
    refine isClosed_biInter fun z _ => hJ.preimage ?_
    exact (continuous_apply z).comp (continuous_snd.comp continuous_subtype_val)
