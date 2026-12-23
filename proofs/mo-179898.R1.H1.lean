import OMAReductions.R_mo_179898_R1
open OMA.S_mo_179898
/-! Previous proof credited @moopmopper (#226063); shortened by @cgaray using Claude Code.
Stereographic charts from p and from -p cover the sphere: a point outside both sources would
satisfy x = p = -p, so 2 * x = 0, impossible on the unit sphere. -/
theorem OMA.solution : OMA.R_mo_179898_R1.H1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  obtain ⟨p, hp⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  refine ⟨stereographic' 4 ⟨p, hp⟩, stereographic' 4 ⟨-p, by simpa using hp⟩, fun x => ?_⟩
  by_contra h
  simp_all [stereographic'_source, Subtype.ext_iff]
  obtain ⟨rfl, h⟩ := h
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
  rw [h.resolve_left two_ne_zero] at hp
  simp at hp
