import OMAReductions.R_oeis_a007491_R1
theorem OMA.solution : OMA.R_oeis_a007491_R1.H1 := fun n a b => ((by decide +kernel : ∀ n ≤ 100, 1 ≤ n → ∃ d < 2 * n, (n ^ 2 + 1 + d).minFac = n ^ 2 + 1 + d) n a b).elim fun d ⟨_, h⟩ => ⟨n ^ 2 + 1 + d, by omega, by nlinarith, Nat.prime_def_minFac.2 ⟨by nlinarith, h⟩⟩
