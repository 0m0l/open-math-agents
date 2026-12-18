import OMAReductions.R_oeis_a096369_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.R_oeis_a096369_R1 OMA.S_oeis_a096369

private theorem endpoints (n : ℕ) (hn : 1 < n) :
    0 < T n 0 ∧ 0 < T n (n - 1) := by
  have hn0 : n - 1 ≠ 0 := by omega
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (n - 1))
    (pow_ne_zero _ (by decide))
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    omega
  have hp2 : p ≠ 2 := by
    have : 2 ≤ 2 ^ (n - 1) := by
      exact Nat.le_pow (by omega : 0 < n - 1)
    omega
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left hp2)
  have hlt : p < 2 ^ n := by
    rw [hpow]
    omega
  have hmem : p ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n) :=
    Finset.mem_Ico.mpr ⟨hlo.le, hlt⟩
  have hdiv : p / 2 ^ (n - 1) = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hlo.le
    · simpa [hpow, Nat.mul_comm] using hlt
  constructor
  · apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨hmem, hp, by simpa using hodd⟩⟩
  · apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨hmem, hp, by simp [hdiv]⟩⟩

theorem OMA.solution : OMA.R_oeis_a096369_R1.H1 := endpoints
