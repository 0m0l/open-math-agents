import OMAReductions.R_oeis_a349661_R1

-- Credit: @kingwarthur (first proof); shortened by @Bondyboy2001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a349661_R1.H1 := by
  have h : ∀ n : Fin 201, 0 < n.val → ∃ x : Fin 3, ∃ y : Fin 13, ∃ z : Fin 20, ∃ w : Fin 5,
      2 * x.val ^ 4 + 2 * y.val ^ 2 + z.val ^ 2 + 4 ^ w.val = 2 * n.val := by
    decide
  intro n hn hpos
  obtain ⟨x, y, z, w, hval⟩ := h ⟨n, Nat.lt_succ_of_le hn⟩ hpos
  exact ⟨x.val, y.val, z.val, w.val, hval⟩
