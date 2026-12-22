import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1

/-! A bound on the exponential factor yields a quadratic saving on double-exponential scales. -/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ A c : ℝ, 1 < A → 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, 2 ≤ j →
    Real.exp (-c * Real.log (Real.log ((2 ^ (2 ^ j) : ℕ) : ℝ)) ^ A) *
      ((2 ^ j : ℕ) : ℝ) ^ (2 : ℝ) ≤ K

def H2 : Prop :=
  ∀ k : ℕ, Nat.Prime k → 5 ≤ k → ∃ C₀ A c : ℝ, 0 < C₀ ∧ 1 < A ∧ 0 < c ∧
    ∀ N : ℕ, 3 ≤ N →
      (Erdos142.r k N : ℝ) ≤ C₀ * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1.H4 := by
  intro hdec hdensity
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro k hk hk5
  obtain ⟨C, A, c, hC, hA, hc, hN⟩ := hdensity k hk hk5
  obtain ⟨K, hK, hdecay⟩ := hdec A c hA hc
  let B := max 4 (C * K)
  have hfour : 4 ≤ B := le_max_left _ _
  refine ⟨B, by linarith, ?_⟩
  intro j
  rw [show (1 : ℝ) + 2 * (1 / 2) = 2 by norm_num]
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hj : 2 ≤ j
  · let N := 2 ^ (2 ^ j)
    have hscale : 3 ≤ N := by
      have h₁ : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      have h₂ : 2 ^ 2 ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    calc
      _ ≤ (C * (N : ℝ) * exp (-c * log (log (N : ℝ)) ^ A)) *
            ((2 ^ j : ℕ) : ℝ) ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_right (hN N hscale) (by positivity)
      _ = C * (N : ℝ) * (exp (-c * log (log (N : ℝ)) ^ A) *
            ((2 ^ j : ℕ) : ℝ) ^ (2 : ℝ)) := by ring
      _ ≤ C * (N : ℝ) * K := mul_le_mul_of_nonneg_left (hdecay j hj) (by positivity)
      _ = C * K * (N : ℝ) := by ring
      _ ≤ B * (N : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hsmall (N : ℕ) : (r k N : ℝ) ≤ N := by
      obtain ⟨S, hS, _, he⟩ :=
        OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1.exists_maximizer (by omega : 1 < k) N
      rw [he]
      exact_mod_cast (show S.card ≤ N by simpa using Finset.card_le_card hS)
    have hj' : j ≤ 1 := by omega
    interval_cases j
    · norm_num
      exact (show (r k 2 : ℝ) ≤ 2 by simpa only [Nat.cast_ofNat] using hsmall 2).trans
        (by linarith only [hfour])
    · norm_num
      have h : (r k 4 : ℝ) ≤ 4 := by simpa only [Nat.cast_ofNat] using hsmall 4
      linarith only [h, hfour]

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1
