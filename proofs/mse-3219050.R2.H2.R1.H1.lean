import OMAReductions.R_mse_3219050_R2_H2_R1

theorem OMA.solution : OMA.R_mse_3219050_R2_H2_R1.H1 := by
  intro n _ h9 he hp
  exfalso
  obtain ⟨k, rfl⟩ := he
  have h2dvd : 2 ∣ 2 ^ (k + k) - (k + k) := by
    have hpow : 2 ∣ 2 ^ (k + k) := dvd_pow_self 2 (by omega)
    have hlin : 2 ∣ k + k := ⟨k, by omega⟩
    exact Nat.dvd_sub hpow hlin
  have hgt : 2 < 2 ^ (k + k) - (k + k) := by
    have hlin : 2 * (k + k) ≤ 2 ^ (k + k) := by
      have aux : ∀ m : ℕ, 5 ≤ m → 2 * m ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases h5 : 5 ≤ m
          · have hih := ih h5
            rw [pow_succ]
            omega
          · have hm4 : m = 4 := by omega
            subst hm4
            decide
      exact aux (k + k) (by omega)
    omega
  rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
  · omega
  · omega
