import OMAStatements.S_arxiv_2309_16872

open OMA.S_arxiv_2309_16872 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u hu _
  dsimp only
  have hinner : ∀ (x v : Space n), v ∈ W → inner ℝ (W.starProjection x) v = inner ℝ x v := by
    intro x v hv
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hv]
  -- membership in faces of the projection
  have faceP : ∀ v ∈ W, ∀ x ∈ K,
      W.starProjection x ∈ exposedFace (W.starProjection '' K) v ↔ x ∈ exposedFace K v := by
    intro v hv x hx
    constructor
    · rintro ⟨_, hmax⟩
      refine ⟨hx, fun y hy => ?_⟩
      have := hmax (W.starProjection y) ⟨y, hy, rfl⟩
      rwa [hinner y v hv, hinner x v hv] at this
    · rintro ⟨_, hmax⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      rw [hinner y v hv, hinner x v hv]
      exact hmax y hy
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, normalCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, hsub⟩
    refine ⟨hv, fun x hx => ?_⟩
    have h1 : W.starProjection x ∈ exposedFace (W.starProjection '' K) u :=
      (faceP u hu x hx.1).2 hx
    exact (faceP v hv x hx.1).1 (hsub h1)
  · rintro ⟨hv, hsub⟩
    refine ⟨hv, ?_⟩
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := hz.1
    exact (faceP v hv x hx).2 (hsub ((faceP u hu x hx).1 hz))
