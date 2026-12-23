-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2

/-! Proof of the residue-class coalescence statement. -/

private lemma collatzStep_even {n : ℕ} (h : n % 2 = 0) :
    CollatzConjecture.collatzStep n = n / 2 := by
  have he : Even n := ⟨n / 2, by omega⟩
  simp [CollatzConjecture.collatzStep, he]

private lemma collatzStep_odd {n : ℕ} (h : n % 2 = 1) :
    CollatzConjecture.collatzStep n = 3 * n + 1 := by
  have ho : ¬ Even n := by
    rintro ⟨k, hk⟩
    omega
  simp [CollatzConjecture.collatzStep, ho]

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2.H1 := by
  intro n hn
  by_cases h4 : n % 4 = 2
  · let k := n / 4
    have hn' : n = 4 * k + 2 := by dsimp [k]; omega
    refine ⟨2, 1, by omega, by omega, ?_⟩
    rw [hn']
    change CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (4 * k + 2)) = CollatzConjecture.collatzStep (3 * (4 * k + 2) + 2)
    rw [collatzStep_even (n := 4 * k + 2) (by omega),
      collatzStep_odd (n := (4 * k + 2) / 2) (by omega),
      collatzStep_even (n := 3 * (4 * k + 2) + 2) (by omega)]
    omega
  · by_cases h8 : n % 8 = 1
    · let k := n / 8
      have hn' : n = 8 * k + 1 := by dsimp [k]; omega
      refine ⟨4, 3, by omega, by omega, ?_⟩
      rw [hn']
      change CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (8 * k + 1)))) = CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (3 * (8 * k + 1) + 2)))
      rw [collatzStep_odd (n := 8 * k + 1) (by omega),
        collatzStep_even (n := 3 * (8 * k + 1) + 1) (by omega),
        collatzStep_even (n := (3 * (8 * k + 1) + 1) / 2) (by omega),
        collatzStep_odd (n := ((3 * (8 * k + 1) + 1) / 2) / 2) (by omega),
        collatzStep_odd (n := 3 * (8 * k + 1) + 2) (by omega),
        collatzStep_even (n := 3 * (3 * (8 * k + 1) + 2) + 1) (by omega),
        collatzStep_even (n := (3 * (3 * (8 * k + 1) + 2) + 1) / 2) (by omega)]
      omega
    · have h16 : n % 16 = 11 := by
        have hnres : n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 6 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨ n % 16 = 14 := by
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using hn
        have hmod4 : n % 4 = (n % 16) % 4 := (Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 16)).symm
        have hmod8 : n % 8 = (n % 16) % 8 := (Nat.mod_mod_of_dvd n (by norm_num : 8 ∣ 16)).symm
        omega
      let k := n / 16
      have hn' : n = 16 * k + 11 := by dsimp [k]; omega
      refine ⟨6, 5, by omega, by omega, ?_⟩
      rw [hn']
      change CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (16 * k + 11)))))) = CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (CollatzConjecture.collatzStep (3 * (16 * k + 11) + 2)))))
      rw [collatzStep_odd (n := 16 * k + 11) (by omega),
        collatzStep_even (n := 3 * (16 * k + 11) + 1) (by omega),
        collatzStep_odd (n := (3 * (16 * k + 11) + 1) / 2) (by omega),
        collatzStep_even (n := 3 * ((3 * (16 * k + 11) + 1) / 2) + 1) (by omega),
        collatzStep_even (n := (3 * ((3 * (16 * k + 11) + 1) / 2) + 1) / 2) (by omega),
        collatzStep_odd (n := ((3 * ((3 * (16 * k + 11) + 1) / 2) + 1) / 2) / 2) (by omega),
        collatzStep_odd (n := 3 * (16 * k + 11) + 2) (by omega),
        collatzStep_even (n := 3 * (3 * (16 * k + 11) + 2) + 1) (by omega),
        collatzStep_odd (n := (3 * (3 * (16 * k + 11) + 2) + 1) / 2) (by omega),
        collatzStep_even (n := 3 * ((3 * (3 * (16 * k + 11) + 2) + 1) / 2) + 1) (by omega),
        collatzStep_even (n := (3 * ((3 * (3 * (16 * k + 11) + 2) + 1) / 2) + 1) / 2) (by omega)]
      all_goals omega
