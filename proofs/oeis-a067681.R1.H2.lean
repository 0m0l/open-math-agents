import OMAReductions.R_oeis_a067681_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter
open scoped Topology

private theorem primeGrowth : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    4 * k + 2 < Nat.nth Nat.Prime k := by
  have h := Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)
  have hlog : ∀ᶠ n : ℕ in atTop, (32:ℝ) ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 32)
  have hp : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) * 8 ≤ n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h, hlog] with n hn hl
    simp only [Nat.floor_natCast] at hn
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    have hlpos : 0 < Real.log (n:ℝ) := by linarith
    have hn' := (le_div_iff₀ hlpos).1 hn
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hp0 : (0:ℝ) ≤ Nat.primeCounting n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hl hp0
    have hmul2 := mul_le_mul_of_nonneg_right (show Real.log 4 + 1 ≤ 4 by linarith) hn0
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 hp
  refine ⟨max K 1, ?_⟩
  intro k hk
  have hq : k + 2 ≤ Nat.nth Nat.Prime k := Nat.add_two_le_nth_prime k
  have hcount : k ≤ Nat.primeCounting (Nat.nth Nat.Prime k) := by
    change k ≤ Nat.primeCounting' (Nat.nth Nat.Prime k + 1)
    exact (Nat.primeCounting'_nth_eq k).symm.le.trans (Nat.monotone_primeCounting' (Nat.le_succ _))
  have hh := hK (Nat.nth Nat.Prime k) (by omega)
  have hh' : Nat.primeCounting (Nat.nth Nat.Prime k) * 8 ≤ Nat.nth Nat.Prime k := by
    exact_mod_cast hh
  omega

theorem OMA.solution : OMA.R_oeis_a067681_R1.H2 := primeGrowth
