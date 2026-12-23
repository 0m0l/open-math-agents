import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1

/-! Finite prime witnesses for the remaining range 65 through 442. -/

set_option maxRecDepth 100000 in
private def witnesses : Array ℕ := #[13, 11, 0, 0, 0, 17, 0, 0, 0, 0, 0, 19, 11, 11, 0, 0, 0, 41, 0, 0, 0, 17, 17, 11, 0, 0, 0, 13, 13, 23, 19, 19, 0, 0, 0, 11, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 11, 0, 0, 0, 19, 13, 13, 13, 17, 11, 11, 11, 31, 31, 31, 0, 0, 0, 13, 0, 0, 0, 11, 19, 17, 0, 0, 0, 0, 0, 47, 11, 11, 11, 29, 29, 37, 0, 0, 0, 0, 0, 11, 11, 11, 0, 0, 0, 53, 23, 23, 0, 0, 0, 11, 0, 0, 0, 13, 13, 17, 0, 0, 0, 11, 11, 11, 0, 0, 0, 0, 0, 13, 23, 23, 11, 11, 11, 19, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 67, 29, 17, 17, 17, 23, 13, 11, 11, 0, 0, 0, 53, 43, 43, 31, 31, 31, 11, 11, 11, 0, 0, 0, 113, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 47, 17, 0, 0, 0, 0, 0, 11, 61, 41, 13, 13, 13, 31, 0, 0, 0, 11, 11, 17, 0, 0, 0, 13, 13, 13, 0, 0, 0, 11, 19, 19, 0, 0, 0, 0, 0, 13, 11, 11, 0, 0, 0, 31, 0, 0, 0, 0, 0, 11, 11, 11, 17, 17, 17, 29, 0, 0, 0, 37, 11, 11, 11, 13, 13, 43, 43, 19, 19, 17, 0, 0, 0, 11, 0, 0, 0, 0, 0, 79, 0, 0, 0, 11, 11, 23, 17, 17, 13, 13, 13, 41, 41, 11, 0, 0, 0, 37, 37, 67, 0, 0, 0, 13, 11, 11, 19, 19, 23, 23, 0, 0, 0, 0, 0, 13, 0, 0, 0, 59, 17, 17, 0, 0, 0, 19, 19, 13, 13, 13, 0, 0, 0, 23, 37, 31, 0, 0, 0, 17, 13, 13, 0, 0, 0, 19, 0, 0, 0, 193, 43, 43, 0, 0, 0, 13, 17, 131, 79, 79, 0, 0, 0, 19, 0, 0, 0, 13, 13, 29, 29, 17, 0, 0, 0, 41, 59, 23, 23, 13, 13, 13, 0, 0, 0, 0, 0, 47, 17, 17, 17, 61, 13, 13, 0, 0, 0, 0, 0, 29, 19, 19, 0, 0, 0, 13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem witness_spec : ∀ i : Fin 378,
    let n := i.val + 65
    (¬ n.Prime ∧ ¬ (n-1).Prime ∧ ¬ (n-2).Prime) →
      let p := witnesses[i.val]!
      p.Prime ∧ p ∣ n.descFactorial 3 ∧ n.descFactorial 3 < p.factorial := by
  decide

set_option maxHeartbeats 4000000 in
private theorem mid : ∀ n : ℕ, 64 < n → n ≤ 442 →
    (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n - 3) →
    (∀ p : ℕ, p.Prime → p ∣ n.descFactorial 3 → p.factorial ∣ n.descFactorial 3) →
    False := by
  intro n hn hn' hpf hd
  have h₁ : ¬ n.Prime := by intro h; have := hpf n h le_rfl; omega
  have h₂ : ¬ (n-1).Prime := by
    intro h
    have := hpf (n-1) h (by omega)
    omega
  have h₃ : ¬ (n-2).Prime := by
    intro h
    have := hpf (n-2) h (by omega)
    omega
  let i : Fin 378 := ⟨n-65, by omega⟩
  have hi : i.val + 65 = n := by dsimp [i]; omega
  have hw := witness_spec i
  rw [hi] at hw
  obtain ⟨hp,hdv,hlt⟩ := hw ⟨h₁,h₂,h₃⟩
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.descFactorial_pos.mpr (by omega)) (hd _ hp hdv))

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1.H1 :=
  mid

