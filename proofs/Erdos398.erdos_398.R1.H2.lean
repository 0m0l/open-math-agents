import OMAReductions.R_Erdos398_erdos_398_R1

theorem OMA.solution : OMA.R_Erdos398_erdos_398_R1.H2 := fun n hn => by
  simp only [eq_comm (a := n.factorial + 1), Nat.exists_mul_self']
  exact (by decide +kernel : ∀ j : Fin 128, (j.1.factorial + 1).sqrt ^ 2 = j.1.factorial + 1 ↔
    j.1 ∈ ({4, 5, 7} : Set ℕ)) ⟨n, hn⟩
