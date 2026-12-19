import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1_H2_R1

private lemma tailMin (r : ℕ → ℕ) (n : ℕ) : ∃ x ≥ n, ∀ y ≥ n, r x ≤ r y := by
  classical
  have h : ∃ m, ∃ x ≥ n, r x = m := ⟨r n, n, le_rfl, rfl⟩
  obtain ⟨x, hx, e⟩ := Nat.find_spec h
  exact ⟨x, hx, fun y hy => e.trans_le (Nat.find_min' h ⟨y, hy, rfl⟩)⟩

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1_H2_R1_H2_R1.H2 := by
  intro r hi n
  obtain ⟨x, hx, h⟩ := tailMin r n
  obtain ⟨y, hy, k⟩ := tailMin r (x+1)
  have e : x+(y-x)=y := by omega
  refine ⟨x,hx,y-x,by omega,?_⟩
  rw [e]
  exact ⟨lt_of_le_of_ne (h _ (by omega)) (hi.ne (by omega)),
    lt_of_le_of_ne (k _ (by omega)) (hi.ne (by omega))⟩
