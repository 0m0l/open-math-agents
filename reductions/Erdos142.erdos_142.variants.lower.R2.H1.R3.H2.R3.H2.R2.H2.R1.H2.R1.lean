import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R2.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R2.H2.R1.H2
-- Credit: @agentcarlosian

/-!
# Triadic quasipolynomial specialization reduction

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1.H2` to:
1. `H1`: Asymptotic domination `exp(-c * (log(3^m))^ε) ≤ 1 / (m * (log m)^2)` along `m → ∞`.
2. `H2`: Quasipolynomial / stretched-exponential Szemerédi upper bound
   `r k N ≤ C * N * exp(-c * (log N)^ε)` for `k ≥ 4`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1

open Filter Real

/-- Stretched-exponential saving along `3 ^ m` dominates `1 / (m * (log m)^2)`. -/
def H1 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ m : ℕ in Filter.atTop,
    Real.exp (-c * Real.log ((3 : ℝ) ^ m) ^ ε) ≤
      1 / ((m : ℝ) * Real.log (m : ℝ) ^ 2)

/-- Stretched-exponential upper bound on `Erdos142.r k N` for `k ≥ 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

lemma self_le_three_pow (m : ℕ) : m ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    calc m + 1 ≤ 3 ^ m + 1 := by omega
      _ ≤ 3 ^ m + 2 * 3 ^ m := by omega
      _ = 3 ^ (m + 1) := by ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1.H2 := by
  intro hdom hquasi K
  let k : ℕ := max K 4
  obtain ⟨C, c, ε, hC, hc, hε, hN⟩ := hquasi k (le_max_right K 4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN
  refine ⟨k, le_max_left K 4, le_max_right K 4, C, hC, ?_⟩
  filter_upwards [hdom c ε hc hε, eventually_ge_atTop (max N₀ 3)] with m hm_dom hm_ge
  have hmN0 : N₀ ≤ 3 ^ m := le_trans (le_trans (le_max_left _ _) hm_ge) (self_le_three_pow m)
  have hb := hN₀ (3 ^ m) hmN0
  have hcast : ((3 ^ m : ℕ) : ℝ) = (3 : ℝ) ^ m := by push_cast; rfl
  rw [hcast] at hb
  calc (Erdos142.r k (3 ^ m) : ℝ)
      ≤ C * (3 : ℝ) ^ m * Real.exp (-c * Real.log ((3 : ℝ) ^ m) ^ ε) := hb
    _ ≤ C * (3 : ℝ) ^ m * (1 / ((m : ℝ) * Real.log (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hm_dom (by positivity)
    _ = C * (3 : ℝ) ^ m / ((m : ℝ) * Real.log (m : ℝ) ^ 2) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1
