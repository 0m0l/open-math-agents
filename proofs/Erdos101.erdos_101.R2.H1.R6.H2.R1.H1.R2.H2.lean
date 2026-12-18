import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2.H2 := by
  intro V T hT A B D
  let a : V → V → ℝˣ := fun x z =>
    if h : ∃ y : V, (x, y, z) ∈ T then A (x, h.choose, z) else 1
  let b : V → V → ℝˣ := fun y z =>
    if h : ∃ x : V, (x, y, z) ∈ T then B (h.choose, y, z) else 1
  let d : V → V → ℝˣ := fun x y =>
    if h : ∃ z : V, (x, y, z) ∈ T then D (x, y, h.choose) else 1
  refine ⟨a, b, d, fun x y z hxyz => ?_⟩
  have ha : a x z = A (x, y, z) := by
    have h : ∃ y' : V, (x, y', z) ∈ T := ⟨y, hxyz⟩
    dsimp [a]
    rw [dif_pos h, hT.inj₁ h.choose_spec hxyz]
  have hb : b y z = B (x, y, z) := by
    have h : ∃ x' : V, (x', y, z) ∈ T := ⟨x, hxyz⟩
    dsimp [b]
    rw [dif_pos h, hT.inj₀ h.choose_spec hxyz]
  have hd : d x y = D (x, y, z) := by
    have h : ∃ z' : V, (x, y, z') ∈ T := ⟨z, hxyz⟩
    dsimp [d]
    rw [dif_pos h, hT.inj₂ h.choose_spec hxyz]
  exact ⟨ha, hb, hd⟩
