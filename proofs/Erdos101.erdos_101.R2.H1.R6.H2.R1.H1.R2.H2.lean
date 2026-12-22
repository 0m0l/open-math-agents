import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2.H2 := by
  classical
  intro V T hT A B D
  refine ⟨fun x z => if h : ∃ y, (x, y, z) ∈ T then A (x, h.choose, z) else 1,
          fun y z => if h : ∃ x, (x, y, z) ∈ T then B (h.choose, y, z) else 1,
          fun x y => if h : ∃ z, (x, y, z) ∈ T then D (x, y, h.choose) else 1, ?_⟩
  intro x y z hxyz
  refine ⟨?_, ?_, ?_⟩
  · have hex : ∃ y', (x, y', z) ∈ T := ⟨y, hxyz⟩
    dsimp only
    rw [dif_pos hex, hT.inj₁ hex.choose_spec hxyz]
  · have hex : ∃ x', (x', y, z) ∈ T := ⟨x, hxyz⟩
    dsimp only
    rw [dif_pos hex, hT.inj₀ hex.choose_spec hxyz]
  · have hex : ∃ z', (x, y, z') ∈ T := ⟨z, hxyz⟩
    dsimp only
    rw [dif_pos hex, hT.inj₂ hex.choose_spec hxyz]
