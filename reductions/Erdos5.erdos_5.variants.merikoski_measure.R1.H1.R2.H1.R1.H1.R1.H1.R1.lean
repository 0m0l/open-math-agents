import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the Gallagher-Landau-Page log-free bound by conductor size at log X:
- H1: Siegel-Walfisz range. Primitive characters of conductor below log X contribute
  o(y) uniformly for y in [X^(1/20), 3X]; no exceptional modulus can occur there.
- H2: Gallagher log-free large-sieve range. Conductors in [log X, X^(10 ε)) away from
  the multiples of one fourth-power-free Landau-Page modulus q₁ ≥ c₁ log X.
The target sum splits into the two ranges, so the bound is the sum of both bounds.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Siegel-Walfisz: small conductors give o(y) uniformly for X^(1/20) ≤ y ≤ 3X.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
    (∑ q ∈ Ico 2 ⌊log (X : ℝ)⌋₊,
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤ δ * y

-- Gallagher log-free bound for conductors in [log X, X^(10 ε)) away from multiples of q₁.
def H2 : Prop :=
  ∃ c₁ c_LP C_LP ε_LP : ℝ, 0 < c₁ ∧ 0 < c_LP ∧ 0 < C_LP ∧ 0 < ε_LP ∧ ε_LP ≤ 1 / 100 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ ε_LP →
  ∀ᶠ X : ℕ in atTop, ∃ q₁ : ℕ,
    (q₁ = 1 ∨ (c₁ * log (X : ℝ) ≤ (q₁ : ℝ) ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ q₁)) ∧
    ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
      (∑ q ∈ (Ico ⌊log (X : ℝ)⌋₊ ⌊(X : ℝ) ^ (10 * ε)⌋₊).filter
          (fun q => q₁ ≠ 1 → ¬ q₁ ∣ q + 1),
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤
        C_LP * exp (-c_LP / ε) * y

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1.H1 := by
  rintro hS ⟨c₁, c_LP, C_LP, ε_LP, hc₁, hcLP, hCLP, hεLP, hεLP_le, hG⟩
  refine ⟨c₁, c_LP, 2 * C_LP, ε_LP, hc₁, hcLP, by positivity, hεLP, hεLP_le, ?_⟩
  intro ε hε hεle
  have hδ : 0 < C_LP * exp (-c_LP / ε) := by positivity
  filter_upwards [hG ε hε hεle, hS _ hδ] with X hX hSX
  obtain ⟨q₁, hq₁, hbound⟩ := hX
  refine ⟨q₁, hq₁, ?_⟩
  intro y hy1 hy2
  set L : ℕ := ⌊log (X : ℝ)⌋₊
  set Q : ℕ := ⌊(X : ℝ) ^ (10 * ε)⌋₊
  set f : ℕ → ℝ := fun q =>
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
      ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖ with hf
  have hf0 : ∀ q, 0 ≤ f q := fun q => Finset.sum_nonneg fun χ _ => norm_nonneg _
  set T := (Ico 2 Q).filter (fun q => q₁ ≠ 1 → ¬ q₁ ∣ q + 1)
  have hA : ∑ q ∈ T.filter (fun q => q < L), f q ≤ ∑ q ∈ Ico 2 L, f q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [T, Finset.mem_filter, Finset.mem_Ico] at hq ⊢
      omega
    · intro q _ _
      exact hf0 q
  have hB : ∑ q ∈ T.filter (fun q => ¬ q < L), f q ≤
      ∑ q ∈ (Ico L Q).filter (fun q => q₁ ≠ 1 → ¬ q₁ ∣ q + 1), f q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [T, Finset.mem_filter, Finset.mem_Ico] at hq ⊢
      exact ⟨⟨by omega, hq.1.1.2⟩, hq.1.2⟩
    · intro q _ _
      exact hf0 q
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun q => q < L) f
  have h1 := hSX y hy1 hy2
  have h2 := hbound y hy1 hy2
  change ∑ q ∈ T, f q ≤ 2 * C_LP * exp (-c_LP / ε) * y
  change ∑ q ∈ Ico 2 L, f q ≤ C_LP * exp (-c_LP / ε) * y at h1
  change ∑ q ∈ (Ico L Q).filter (fun q => q₁ ≠ 1 → ¬ q₁ ∣ q + 1), f q ≤
    C_LP * exp (-c_LP / ε) * y at h2
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1
