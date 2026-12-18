import OMAStatements.S_oeis_a342701

open OMA.S_oeis_a342701

/-- As in the earlier proof by @caa1982, use the prime forms nt+1 and 2nt+1.
For k = (2nt+1)n we have k+n = (nt+1)(2n), and both totients are 2nt φ(n).
Dickson supplies such a k above any prescribed bound. -/
private theorem solution_above (D : Dickson) (n : ℕ) (hn : 0 < n) (he : Even n) (B : ℕ) :
    ∃ k > B, (n + k).totient = k.totient := by
  let c : Fin 2 → ℕ := ![n, 2 * n]
  have many := D 2 (fun i => (c i : ℤ)) (fun _ => 1)
    (by intro i; fin_cases i <;> simp [c] <;> omega)
    (fun p hp => ⟨0, by simpa using (show ¬ (p : ℤ) ∣ 1 by exact_mod_cast hp.not_dvd_one)⟩)
  obtain ⟨t, ht, htB⟩ := many.exists_gt (B + 2 * n)
  have prime (i : Fin 2) : (c i * t + 1).Prime := by
    have h := (ht i).2
    change ((c i : ℤ) * t + 1).natAbs.Prime at h
    exact_mod_cast h
  have hp : (n * t + 1).Prime := prime 0
  have hq : (2 * n * t + 1).Prime := prime 1
  have ht₁ := Nat.le_mul_of_pos_left t hn
  have ht₂ := Nat.le_mul_of_pos_left t (by omega : 0 < 2 * n)
  refine ⟨(2 * n * t + 1) * n, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right (2 * n * t + 1) hn
    omega
  · rw [show n + (2 * n * t + 1) * n = (n * t + 1) * (2 * n) by ring,
      Nat.totient_mul (Nat.coprime_of_lt_prime (by omega) (by omega) hp),
      Nat.totient_mul (Nat.coprime_of_lt_prime hn.ne' (by omega) hq),
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_two_mul_of_even he]
    simp only [Nat.add_sub_cancel]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a342701.main := by
  intro D n hn he
  obtain ⟨a, ha, ea⟩ := solution_above D n hn he 0
  obtain ⟨b, hb, eb⟩ := solution_above D n hn he a
  exact ⟨a, b, ha, hb, ea, eb⟩
