import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1

-- Reduction Erdos30.erdos_30.R2.H1.R1.H2.R1 of step Erdos30.erdos_30.R2.H1.R1.H2
-- Credit: @Lexovian

/-!
# Splitting the square-argument Sidon lower bound at the Baker–Harman–Pintz exponent 21/40

The target step `OMA.R_Erdos30_erdos_30_R2_H1_R1.H2` asks whether for every `δ > 0`, eventually
`m ≤ h(m^2) + m^δ`.

Inside `main`, we prove unconditionally:
1. The entire regime `1 ≤ δ` directly.
2. The Ruzsa prime-gap transfer lemma (`lower_of_prime_gap`): using Ruzsa's construction
   `OMA.R_Erdos30_erdos_30_R2.prime_lower` (`p ≤ h(p^2) + 1`) and monotonicity
   `OMA.R_Erdos30_erdos_30_R2.h_mono`, any prime `p ∈ [m - m^δ / 2, m]` yields
   `m ≤ h(m^2) + m^δ` once `2 ≤ m^δ`.

This splits the remaining exponents `0 < δ < 1` at the published Baker–Harman–Pintz (2001) prime
gap exponent `21/40 = 0.525`:
- `H1`: Baker–Harman–Pintz short-interval prime existence for `21/40 < δ < 1` (eliminating
  `Erdos30.h` completely; a known theorem of analytic number theory).
- `H2`: The sub-BHP Sidon lower bound at squares for `0 < δ ≤ 21/40`, which isolates the genuinely
  open lower-bound core of Erdős Problem 30.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1

open Filter

/-- Baker–Harman–Pintz prime-gap band (`21/40 < δ < 1`): eventually every `m` admits a prime
`p ∈ [m - m^δ / 2, m]`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ < 1 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ / 2 ≤ (p : ℝ)

/-- Sub-BHP lower bound at squares (`0 < δ ≤ 21/40`): eventually `m ≤ h(m^2) + m^δ`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (m : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) + (m : ℝ) ^ δ

lemma lower_of_ge_one {δ : ℝ} (hδ : 1 ≤ δ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → (m : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) + (m : ℝ) ^ δ := by
  refine ⟨1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) ≤ (m : ℝ) ^ δ := by
    calc
      (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hm1 hδ
  have hnn : (0 : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) := Nat.cast_nonneg _
  linarith

lemma lower_of_prime_gap {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ / 2 ≤ (p : ℝ)) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → (m : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) + (m : ℝ) ^ δ := by
  obtain ⟨K1, hK1⟩ := hgap
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (2 : ℝ))
  refine ⟨max K1 K2, fun m hm => ?_⟩
  obtain ⟨p, hp, hpm, hplo⟩ := hK1 m ((le_max_left K1 K2).trans hm)
  have hlow := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
  have hmono : (Erdos30.h (p ^ 2) : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hpm 2)
  have h2 : (2 : ℝ) ≤ (m : ℝ) ^ δ := hK2 m ((le_max_right K1 K2).trans hm)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R1.H2 := by
  intro h1 h2 δ hδ
  by_cases h1le : 1 ≤ δ
  · exact lower_of_ge_one h1le
  · push Not at h1le
    by_cases hbhp : (21 : ℝ) / 40 < δ
    · exact lower_of_prime_gap hδ (h1 δ hbhp h1le)
    · push Not at hbhp
      exact h2 δ hδ hbhp

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1
