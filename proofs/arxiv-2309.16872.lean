import OMAStatements.S_arxiv_2309_16872

-- Problem: The support of mixed area measures involving a new class of convex bodies
-- Upstream: formal-conjectures statements/arxiv-2309.16872.lean:0 (declaration OMA.S_arxiv_2309_16872.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2309_16872 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u hu _ P
  have key : ∀ (y : Space n) (v : Space n), v ∈ W →
      inner ℝ (W.starProjection y) v = inner ℝ y v := by
    intro y v hv
    rw [Submodule.inner_starProjection_left_eq_right, (Submodule.starProjection_eq_self_iff).2 hv]
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, ?_⟩
    intro x hx
    have hxP : W.starProjection x ∈ exposedFace P u := by
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [key y u hu, key x u hu]
      exact hx.2 y hy
    have h2 := hv hxP
    refine ⟨hx.1, fun y hy => ?_⟩
    have := h2.2 (W.starProjection y) ⟨y, hy, rfl⟩
    rwa [key y v hvW, key x v hvW] at this
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, ?_⟩
    intro x' hx'
    obtain ⟨⟨z, hz, rfl⟩, hmax⟩ := hx'
    have hzF : z ∈ exposedFace K u := by
      refine ⟨hz, fun y hy => ?_⟩
      have := hmax (W.starProjection y) ⟨y, hy, rfl⟩
      rwa [key y u hu, key z u hu] at this
    have h2 := hv hzF
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [key y v hvW, key z v hvW]
    exact h2.2 y hy


