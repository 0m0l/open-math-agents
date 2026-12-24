import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the Siegel-Walfisz small-conductor bound by the order of the character:
- H1: real primitive characters (χ ^ 2 = 1). This is the range where a Landau-Siegel
  zero can occur, so it needs Siegel's ineffective bound L(1, χ) ≫ q^(-ε).
- H2: non-real primitive characters (χ ^ 2 ≠ 1). No exceptional zero can occur, so the
  classical de la Vallée Poussin zero-free region gives an effective bound.
The target character sum is the sum of the two filtered sums.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Siegel-Walfisz for real primitive characters of conductor below log X.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
    (∑ q ∈ Ico 2 ⌊log (X : ℝ)⌋₊,
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive ∧ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤ δ * y

-- Effective Siegel-Walfisz for non-real primitive characters of conductor below log X.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
    (∑ q ∈ Ico 2 ⌊log (X : ℝ)⌋₊,
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive ∧ ¬ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤ δ * y

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 δ hδ
  filter_upwards [h1 (δ / 2) (by positivity), h2 (δ / 2) (by positivity)] with X hX1 hX2
  intro y hy1 hy2
  have hA := hX1 y hy1 hy2
  have hB := hX2 y hy1 hy2
  have hsplit : ∀ q : ℕ,
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) =
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive ∧ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) +
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive ∧ ¬ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) := by
    intro q
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hp : χ.IsPrimitive <;> by_cases hs : χ ^ 2 = 1 <;> simp [hp, hs]
  rw [Finset.sum_congr rfl (fun q _ => hsplit q), Finset.sum_add_distrib]
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
