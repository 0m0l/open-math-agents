import OMAReductions.R_OeisA229232_conjecture_3_R1

-- Step OeisA229232.conjecture_3.R1.H1: hypothesis H1 of reduction OeisA229232.conjecture_3.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where `decide` fills in the
-- bijectivity and primality side conditions of the helper.

theorem p {n : ℕ} (f : Fin n → Fin n) (hf : Function.Bijective f := by decide)
    (h : ∀ i : Fin n, (2 * ((f i).val + 1) * ((f ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩).val + 1) + 1).Prime :=
      by decide) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩).val + 1) + 1).Prime :=
  ⟨Equiv.ofBijective f hf, h⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_3_R1.H1 := by
  intro n hn hne hN
  interval_cases n
  exacts [p ![0], p ![0, 1], p ![0, 1, 2], absurd rfl hne, p ![0, 1, 3, 4, 2], p ![0, 1, 3, 4, 5, 2],
    p ![0, 5, 2, 6, 1, 3, 4], p ![0, 7, 5, 2, 6, 1, 3, 4], p ![0, 7, 5, 2, 1, 3, 4, 6, 8],
    p ![0, 7, 5, 2, 9, 1, 3, 4, 6, 8], p ![0, 7, 5, 4, 3, 10, 2, 9, 1, 6, 8],
    p ![0, 7, 11, 3, 10, 8, 5, 4, 6, 1, 9, 2], p ![0, 7, 6, 1, 3, 10, 8, 9, 11, 12, 5, 4, 2],
    p ![0, 7, 5, 12, 11, 13, 3, 10, 8, 6, 1, 9, 4, 2], p ![0, 7, 11, 12, 5, 4, 3, 10, 8, 9, 13, 6, 2, 1, 14],
    p ![0, 7, 15, 10, 3, 11, 12, 1, 9, 13, 6, 4, 14, 8, 5, 2]]
