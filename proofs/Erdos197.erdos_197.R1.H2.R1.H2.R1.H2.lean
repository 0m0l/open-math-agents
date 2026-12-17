import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1_H2_R1

-- Take the least rank attained on a numerical tail. Moving to the
-- strictly smaller tail above its minimizer strictly increases that rank.
private lemma oma_tail_min (r : ℕ → ℕ) (N : ℕ) :
    ∃ x ≥ N, ∀ y ≥ N, r x ≤ r y := by
  classical
  have h : ∃ v : ℕ, ∃ z ≥ N, r z = v := ⟨r N,N,le_rfl,rfl⟩
  obtain ⟨x,hx,hr⟩ := Nat.find_spec h
  exact ⟨x,hx,fun y hy => hr.trans_le (Nat.find_min' h ⟨y,hy,rfl⟩)⟩

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1_H2_R1_H2_R1.H2 := by
  intro r hi N
  obtain ⟨x,hx,hl⟩ := oma_tail_min r N
  obtain ⟨y,hy,hm⟩ := oma_tail_min r (x+1)
  let d := y-x
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hxy : x+d = y := by dsimp [d]; omega
  refine ⟨x,hx,d,hd,?_⟩
  constructor
  · apply lt_of_le_of_ne (hl _ (by omega))
    intro he
    have := hi he
    omega
  · rw [hxy]
    apply lt_of_le_of_ne (hm _ (by omega))
    intro he
    have := hi he
    omega
