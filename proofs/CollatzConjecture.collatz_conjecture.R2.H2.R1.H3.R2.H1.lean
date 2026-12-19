-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2

/-! Proof of the finite residue-class parity bound. -/

private def evenCount (r m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => CollatzConjecture.collatzStep^[i] r % 2 = 0)).card

private lemma check_elim_30 : ∀ r ∈ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ), 27 * 19 ≤ 44 * evenCount r 19 ∧ ∀ i ∈ List.range 19, evenCount r i < 12 := by decide

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2.H1 := by
  intro n hn
  have hcheck := check_elim_30 (n % 4096) hn
  have hmod : n % 2 ^ 12 = (n % 4096) % 2 ^ 12 := by norm_num [Nat.mod_mod]
  have hlt : ∀ i < 19, evenCount (n % 4096) i < 12 := by
    intro i hi
    exact hcheck.2 i (by simp only [List.mem_range]; omega)
  have hpar := OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1.terras_invariance n (n % 4096) 19 12 hmod hlt
  have hcount : evenCount n 19 = evenCount (n % 4096) 19 := by
    unfold evenCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, he⟩
      exact ⟨hi, by rw [hpar.2 i hi] at he; exact he⟩
    · rintro ⟨hi, he⟩
      exact ⟨hi, by rw [hpar.2 i hi]; exact he⟩
  refine ⟨19, by omega, by omega, ?_⟩
  change 27 * 19 ≤ 44 * evenCount n 19
  rw [hcount]
  exact hcheck.1
