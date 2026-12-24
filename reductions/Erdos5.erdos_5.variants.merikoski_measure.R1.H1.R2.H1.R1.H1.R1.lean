import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the Gallagher-Landau-Page primitive-character bound avoiding one prime p₀:
- H1: Gallagher's log-free bound outside the multiples of a single Landau-Page exceptional
  modulus q₁, where q₁ (if present) is fourth-power free (a conductor of a real primitive
  character divides 8 times a squarefree number) and q₁ ≥ c₁ log X (Page's bound),
- H2: an elementary lemma: a fourth-power-free q₁ ≥ c₁ log X has a prime factor
  p₀ ≥ c log log X (since q₁ divides the cube of the primorial of its largest prime factor).
Excluding multiples of p₀ removes all multiples of q₁, so the H1 sum dominates the target sum.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Gallagher-Landau-Page: log-free bound away from multiples of one exceptional modulus q₁.
def H1 : Prop :=
  ∃ c₁ c_LP C_LP ε_LP : ℝ, 0 < c₁ ∧ 0 < c_LP ∧ 0 < C_LP ∧ 0 < ε_LP ∧ ε_LP ≤ 1 / 100 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ ε_LP →
  ∀ᶠ X : ℕ in atTop, ∃ q₁ : ℕ,
    (q₁ = 1 ∨ (c₁ * log (X : ℝ) ≤ (q₁ : ℝ) ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ q₁)) ∧
    ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
      (∑ q ∈ (Ico 2 ⌊(X : ℝ) ^ (10 * ε)⌋₊).filter (fun q => q₁ ≠ 1 → ¬ q₁ ∣ q + 1),
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤
        C_LP * exp (-c_LP / ε) * y

-- A fourth-power-free modulus of size ≥ c₁ log X has a prime factor ≥ c log log X.
def H2 : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ q₁ : ℕ,
    c₁ * log (X : ℝ) ≤ (q₁ : ℝ) → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ q₁) →
      ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ∣ q₁ ∧ c * log (log (X : ℝ)) ≤ (p₀ : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨c₁, c_LP, C_LP, ε_LP, hc₁, hcLP, hCLP, hεLP, hεLP_le, hG⟩ h2
  obtain ⟨c, hc, hP⟩ := h2 c₁ hc₁
  refine ⟨c, c_LP, C_LP, ε_LP, hc, hcLP, hCLP, hεLP, hεLP_le, ?_⟩
  intro ε hε hεle
  filter_upwards [hG ε hε hεle, hP] with X hX hPX
  obtain ⟨q₁, hq₁, hbound⟩ := hX
  rcases hq₁ with h1 | ⟨hbig, hfree⟩
  · subst h1
    refine ⟨1, Or.inl rfl, ?_⟩
    intro y hy1 hy2
    refine le_trans ?_ (hbound y hy1 hy2)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, fun h _ => h rfl⟩
    · intro q _ _
      exact Finset.sum_nonneg fun χ _ => norm_nonneg _
  · obtain ⟨p₀, hp₀, hdvd, hlow⟩ := hPX q₁ hbig hfree
    refine ⟨p₀, Or.inr ⟨hp₀, hlow⟩, ?_⟩
    intro y hy1 hy2
    refine le_trans ?_ (hbound y hy1 hy2)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, fun _ hq1 => hq.2 hp₀ (dvd_trans hdvd hq1)⟩
    · intro q _ _
      exact Finset.sum_nonneg fun χ _ => norm_nonneg _

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1
