import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1

open Finset BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ (P : ℕ) [Fact P.Prime], k ≤ P →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → ∀ f : ZMod P → ℝ, (∀ x, |f x| ≤ 1) →
      (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) →
      (∃ a : ZMod P, δ ^ (2 ^ (k - 1)) ≤ |f a|) ∧
      (∃ T : Finset (ZMod P), (P : ℝ) * δ ^ (2 ^ (k - 1)) / 2 ≤ (T.card : ℝ) ∧
        ∀ t ∈ T, (P : ℝ) ^ (k - 1) * δ ^ (2 ^ (k - 1)) / 2 ≤
          ∑ x : ZMod P, ∑ h : Fin (k - 2) → ZMod P,
            ∏ ω : Finset (Fin (k - 2)), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + t)))

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (P : ℕ) [Fact P.Prime], k ≤ P → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      2 < (P : ℝ) ^ (δ ^ C₁) →
      ∀ f : ZMod P → ℝ, (∀ x, |f x| ≤ 1) →
        (∃ T : Finset (ZMod P), (P : ℝ) * δ ^ (2 ^ (k - 1)) / 2 ≤ (T.card : ℝ) ∧
          ∀ t ∈ T, (P : ℝ) ^ (k - 1) * δ ^ (2 ^ (k - 1)) / 2 ≤
            ∑ x : ZMod P, ∑ h : Fin (k - 2) → ZMod P,
              ∏ ω : Finset (Fin (k - 2)), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + t))) →
        ∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
          1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ k - 2 ∧
          (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          δ ^ C₂ * (M : ℝ) ≤
            ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro h₁ h₂ k hk
  obtain ⟨C, D, hC, hD, hlarge⟩ := h₂ k hk
  let m : ℕ := 2 ^ (k - 1)
  refine ⟨C, max D (m : ℝ), hC, hD.trans_le (le_max_left _ _), ?_⟩
  intro P _ hkP δ hδ hhalf f hf hbox
  obtain ⟨⟨a, ha⟩, hT⟩ := h₁ k hk P hkP δ hδ hhalf f hf hbox
  have hδ₁ : δ ≤ 1 := by linarith
  by_cases hs : (P : ℝ) ^ (δ ^ C) ≤ 2
  · refine ⟨1, a, 1, 0, le_rfl, by omega, one_ne_zero, by simp, by simpa using (show (P : ℝ) ^ (δ ^ C) / 2 ≤ 1 by linarith), ?_⟩
    have hpow := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (le_max_right D (m : ℝ))
    rw [Real.rpow_natCast] at hpow
    simpa [Complex.norm_real, Real.norm_eq_abs] using hpow.trans ha
  · obtain ⟨M, a', q, φ, hM, hMP, hq, hφ, hlen, hcorr⟩ :=
      hlarge P hkP δ hδ hhalf (lt_of_not_ge hs) f hf hT
    exact ⟨M, a', q, φ, hM, hMP, hq, hφ, hlen, le_trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (le_max_left D (m : ℝ))) (by positivity)) hcorr⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1
