import OMAReductions.R_Erdos251_erdos_251_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos251_erdos_251_R2_H1_R1.H1 := by
  intro A N
  obtain ⟨n, hN, hn, hA⟩ : ∃ n : ℕ, N ≤ n ∧ 6000 ≤ n ∧ 4*A < n :=
    ⟨N + 4*A + 6000, by omega, by omega, by omega⟩
  have h : n < 2^n := Nat.lt_two_pow_self
  have h4 : 4*n ≤ 2^n := by
    have hs : n-3 < 2^(n-3) := Nat.lt_two_pow_self
    calc
      4*n ≤ (2:ℕ)^(n-3) * 8 := by omega
      _ = 2^n := by rw [show 8 = 2^3 by rfl, ← pow_add, Nat.sub_add_cancel (by omega)]
  have he : (2:ℕ)^(4*n) = ((2^n)^2)^2 := by
    rw [← pow_mul, ← pow_mul, show n*(2*2) = 4*n by omega]
  refine ⟨n, hN, fun k => Nat.nth Nat.Prime (8*n+k),
    ⟨fun i j hij => Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (Nat.add_lt_add_left hij _), ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [show 8*n+8*n = 16*n by omega]
    exact_mod_cast OMA.R_Erdos251_erdos_251_R2.nth_prime_le (16*n)
  · intro k _
    exact ⟨Nat.prime_nth_prime _, by
      dsimp only
      have := Nat.add_two_le_nth_prime (8*n+k)
      omega⟩
  · calc
      17 * (16*n+2)^2 + 8*n + 2 ≤ 6000*n^2 := by nlinarith
      _ ≤ (2^n)^2 * (2^n)^2 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left h.le 2)
      _ = 2^(4*n) := by rw [he, sq ((2^n)^2)]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h4
  · have ha : 4*A < (2^n)^2 := by
      nlinarith
    calc
      _ ≤ A*(2*2^n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 4*A*(2^n)^2 := by ring
      _ < (2^n)^2 * (2^n)^2 := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 2^(4*n) := by rw [he, sq ((2^n)^2)]
