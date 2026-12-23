import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

-- Step Erdos342.erdos_342.parts.iii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos342.erdos_342.parts.iii.R1.H2.R1
-- Credit: @shino49
-- H1 := (∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →     ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M * 2 ^ k ≤ a (2 ^ k)) →   (     ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →       ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M * n ≤ a n   )

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro dyadic a ha M
  obtain ⟨K, hK⟩ := dyadic a ha (2 * M)
  refine Filter.eventually_atTop.2 ⟨2 ^ K, ?_⟩
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) K) hn
  let k := Nat.log 2 n
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hhi : n ≤ 2 ^ k * 2 := by
    simpa [k, pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc
    M * n ≤ M * (2 ^ k * 2) := Nat.mul_le_mul_left M hhi
    _ = (2 * M) * 2 ^ k := by ac_rfl
    _ ≤ a (2 ^ k) := hK k hk
    _ ≤ a n := (OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha).monotone hlo
