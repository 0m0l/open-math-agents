import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1

def H1 : Prop :=
  ∀ k a b : ℕ, 1 < k → Erdos142.r k (a * b) ≤ b * Erdos142.r k a

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧
    ∀ t : ℕ, 1 ≤ t → (Erdos142.r k (3 ^ (2 ^ t)) : ℝ) ≤
      C₀ * (3 : ℝ) ^ (2 ^ t : ℕ) * Real.exp (-c₀ * ((2 ^ t : ℕ) : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5.H2 := by
  intro hmul hcore k hk
  obtain ⟨C, c, ε, hC, hc, hε, hbound⟩ := hcore k hk
  refine ⟨C, c / (2 : ℝ) ^ ε, ε, hC, div_pos hc (by positivity), hε, ?_⟩
  intro m hm
  let t := Nat.log 2 m
  let n := 2 ^ t
  have ht : 1 ≤ t := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have hn : n ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlarge : m < n * 2 := by
    simpa [n, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hhalf : (m : ℝ) / 2 ≤ (n : ℝ) := by
    have h : (m : ℝ) ≤ (n : ℝ) * 2 := by exact_mod_cast hlarge.le
    linarith
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (m : ℝ) / 2) hhalf hε.le
  rw [Real.div_rpow (by positivity) (by norm_num)] at hr
  have hexp : Real.exp (-c * (n : ℝ) ^ ε) ≤
      Real.exp (-(c / (2 : ℝ) ^ ε) * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hr hc.le
    have heq : c * ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) = c / (2 : ℝ) ^ ε * (m : ℝ) ^ ε := by ring
    linarith only [h, heq]
  have he : n + (m - n) = m := by omega
  have hnat := hmul k (3 ^ n) (3 ^ (m - n)) (by omega)
  rw [← pow_add, he] at hnat
  calc
    (Erdos142.r k (3 ^ m) : ℝ) ≤ (3 : ℝ) ^ (m - n) * (Erdos142.r k (3 ^ n) : ℝ) := by
      exact_mod_cast hnat
    _ ≤ (3 : ℝ) ^ (m - n) * (C * 3 ^ n * Real.exp (-c * (n : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)
    _ = C * (3 : ℝ) ^ m * Real.exp (-c * (n : ℝ) ^ ε) := by
      rw [← he, pow_add] <;> simp only [Nat.add_sub_cancel_left] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1
