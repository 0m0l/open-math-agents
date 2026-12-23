import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1

def H1 : Prop :=
  ∀ (k p : ℕ) [Fact p.Prime], 5 ≤ k → k < p → ∀ B : Finset (ZMod p),
    (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    (8 * k) ^ 3 < p ∧ ∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C₁ c₁ ε : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], (8 * k) ^ 3 < p → ∀ B : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B) →
      (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
      B.card * (B.card - 1) ≤ p * (B.filter (fun y => y + 1 ∈ B)).card →
      (∀ y : ZMod p, ¬ ∀ i : ℕ, i < k - 1 → y + (i : ZMod p) ∈ B.filter (fun z => z + 1 ∈ B)) →
      (∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card) →
      (B.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hε1, hbound⟩ := h2 k hk
  let c₀ : ℝ := min (1 / 3) c
  let K : ℝ := 8 * (k : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hc₀ : 0 < c₀ := lt_min (by norm_num) hc
  refine ⟨max K C, c₀, ε, lt_of_lt_of_le hK (le_max_left _ _), hc₀, hε, hε1, ?_⟩
  intro p inst hp B hfree _ hpair hrun hsum
  have hp5 : 5 ≤ p := by omega
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp0 : 0 < (p : ℝ) := by linarith
  let L := Real.log (p : ℝ)
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le hp0).2
    linarith [Real.exp_one_lt_d9]
  have hpow : 0 ≤ L ^ ε := Real.rpow_nonneg (by linarith) _
  by_cases hlarge : (8 * k) ^ 3 * p ^ 2 < B.card ^ 3
  · obtain ⟨hp', hw⟩ := h1 k p hk hp B hlarge hsum
    apply (hbound p hp' B hfree hlarge hpair hrun hw).trans
    apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_right K C) hp0.le
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hpow
  · have hsmall : (B.card : ℝ) ^ 3 ≤ K ^ 3 * (p : ℝ) ^ 2 := by
      dsimp [K]
      exact_mod_cast le_of_not_gt hlarge
    have hpowL : L ^ ε ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL hε1
    have hcoeff : 3 * c₀ ≤ 1 := by linarith [show c₀ ≤ 1 / 3 from min_le_left _ _]
    have hlog : 3 * c₀ * L ^ ε ≤ L :=
      (mul_le_mul_of_nonneg_right hcoeff hpow).trans (by simpa using hpowL)
    have hprod : 1 ≤ (p : ℝ) * Real.exp (-3 * c₀ * L ^ ε) := by
      rw [← Real.exp_log hp0, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have he : Real.exp (-c₀ * L ^ ε) ^ 3 = Real.exp (-3 * c₀ * L ^ ε) := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> push_cast <;> ring
    have hcube : (B.card : ℝ) ^ 3 ≤ (K * (p : ℝ) * Real.exp (-c₀ * L ^ ε)) ^ 3 := by
      apply hsmall.trans
      calc
        K ^ 3 * (p : ℝ) ^ 2 ≤ (K ^ 3 * (p : ℝ) ^ 2) * ((p : ℝ) * Real.exp (-3 * c₀ * L ^ ε)) := by
          simpa using mul_le_mul_of_nonneg_left hprod (show 0 ≤ K ^ 3 * (p : ℝ) ^ 2 by positivity)
        _ = _ := by rw [mul_pow, mul_pow, he]; ring
    have hb : (B.card : ℝ) ≤ K * (p : ℝ) * Real.exp (-c₀ * L ^ ε) := by
      by_contra! h
      exact (not_lt_of_ge hcube) (pow_lt_pow_left₀ h (by positivity) (by decide))
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K C) hp0.le) (Real.exp_pos _).le)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1
