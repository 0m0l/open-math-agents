import OMAStatements.S_arxiv_1907_01249

/-!
# Elegant paths labeled by the first odd primes: base cases n = 2, 3, 4, 5 and parity split

Proves exact values `oddPrime 0 = 3`, `oddPrime 1 = 5`, `oddPrime 2 = 7`, `oddPrime 3 = 11`,
`oddPrime 4 = 13` via `Nat.nth_count`, constructs explicit `IsElegantPath` permutations for
`n = 2, 3, 4, 5`, and reduces `6 ≤ n` to `H1` (`Even n`) and `H2` (`Odd n`).
-/

namespace OMA.R_arxiv_1907_01249_R1

open OMA.S_arxiv_1907_01249

private lemma oddPrime_0 : oddPrime 0 = 3 := by
  dsimp [oddPrime]
  rw [show (1 : ℕ) = Nat.count Nat.Prime 3 from by decide]
  exact Nat.nth_count (by decide)

private lemma oddPrime_1 : oddPrime 1 = 5 := by
  dsimp [oddPrime]
  rw [show (2 : ℕ) = Nat.count Nat.Prime 5 from by decide]
  exact Nat.nth_count (by decide)

private lemma oddPrime_2 : oddPrime 2 = 7 := by
  dsimp [oddPrime]
  rw [show (3 : ℕ) = Nat.count Nat.Prime 7 from by decide]
  exact Nat.nth_count (by decide)

private lemma oddPrime_3 : oddPrime 3 = 11 := by
  dsimp [oddPrime]
  rw [show (4 : ℕ) = Nat.count Nat.Prime 11 from by decide]
  exact Nat.nth_count (by decide)

private lemma oddPrime_4 : oddPrime 4 = 13 := by
  dsimp [oddPrime]
  rw [show (5 : ℕ) = Nat.count Nat.Prime 13 from by decide]
  exact Nat.nth_count (by decide)

private lemma isElegant_of_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (val : Fin n → ℕ)
    (hval : ∀ k : Fin n, oddPrime (σ k).val = val k)
    (hset : ∀ d : ℕ, (∃ i j : Fin n, j.val = i.val + 1 ∧
        d = Int.natAbs ((val j : ℤ) - val i)) ↔ (∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ d = 2 * k)) :
    IsElegantPath n σ := by
  ext d
  simp only [Set.mem_ofPred_eq, hval]
  exact hset d

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∃ σ : Equiv.Perm (Fin n), IsElegantPath n σ

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Odd n → ∃ σ : Equiv.Perm (Fin n), IsElegantPath n σ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_01249.main := by
  intro h1 h2 n hn
  rcases lt_or_ge n 6 with hlt | hge
  · interval_cases n
    · refine ⟨1, isElegant_of_val 1 ![3, 5] (fun k => by fin_cases k <;> simp [oddPrime_0, oddPrime_1]) ?_⟩
      intro d
      constructor
      · rintro ⟨i, j, hij, rfl⟩
        fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
        exact ⟨1, by decide, by decide, by decide⟩
      · rintro ⟨k, hk1, hk2, rfl⟩
        interval_cases k
        exact ⟨0, 1, rfl, by decide⟩
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hσ : ∀ k : Fin 3, (σ k).val = match k with | 0 => 0 | 1 => 2 | 2 => 1 := by
        intro k; fin_cases k <;> decide
      refine ⟨σ, isElegant_of_val σ ![3, 7, 5] ?_ ?_⟩
      · intro k; rw [hσ k]; fin_cases k <;> simp [oddPrime_0, oddPrime_1, oddPrime_2]
      · intro d
        constructor
        · rintro ⟨i, j, hij, rfl⟩
          fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
          · exact ⟨2, by decide, by decide, by decide⟩
          · exact ⟨1, by decide, by decide, by decide⟩
        · rintro ⟨k, hk1, hk2, rfl⟩
          interval_cases k
          · exact ⟨1, 2, rfl, by decide⟩
          · exact ⟨0, 1, rfl, by decide⟩
    · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      have hσ : ∀ k : Fin 4, (σ k).val = match k with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 := by
        intro k; fin_cases k <;> decide
      refine ⟨σ, isElegant_of_val σ ![3, 5, 11, 7] ?_ ?_⟩
      · intro k; rw [hσ k]; fin_cases k <;> simp [oddPrime_0, oddPrime_1, oddPrime_2, oddPrime_3]
      · intro d
        constructor
        · rintro ⟨i, j, hij, rfl⟩
          fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
          · exact ⟨1, by decide, by decide, by decide⟩
          · exact ⟨3, by decide, by decide, by decide⟩
          · exact ⟨2, by decide, by decide, by decide⟩
        · rintro ⟨k, hk1, hk2, rfl⟩
          interval_cases k
          · exact ⟨0, 1, rfl, by decide⟩
          · exact ⟨2, 3, rfl, by decide⟩
          · exact ⟨1, 2, rfl, by decide⟩
    · let σ : Equiv.Perm (Fin 5) := (Equiv.swap 0 1) * (Equiv.swap 2 3)
      have hσ : ∀ k : Fin 5, (σ k).val = match k with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 := by
        intro k; fin_cases k <;> decide
      refine ⟨σ, isElegant_of_val σ ![5, 3, 11, 7, 13] ?_ ?_⟩
      · intro k; rw [hσ k]; fin_cases k <;> simp [oddPrime_0, oddPrime_1, oddPrime_2, oddPrime_3, oddPrime_4]
      · intro d
        constructor
        · rintro ⟨i, j, hij, rfl⟩
          fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
          · exact ⟨1, by decide, by decide, by decide⟩
          · exact ⟨4, by decide, by decide, by decide⟩
          · exact ⟨2, by decide, by decide, by decide⟩
          · exact ⟨3, by decide, by decide, by decide⟩
        · rintro ⟨k, hk1, hk2, rfl⟩
          interval_cases k
          · exact ⟨0, 1, rfl, by decide⟩
          · exact ⟨2, 3, rfl, by decide⟩
          · exact ⟨3, 4, rfl, by decide⟩
          · exact ⟨1, 2, rfl, by decide⟩
  · rcases Nat.even_or_odd n with heven | hodd
    · exact h1 n hge heven
    · exact h2 n hge hodd

end OMA.R_arxiv_1907_01249_R1
