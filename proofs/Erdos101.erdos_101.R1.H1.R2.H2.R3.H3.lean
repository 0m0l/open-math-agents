import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3
import Mathlib
-- Erdos101.erdos_101.R1.H1.R2.H2.R3.H3: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Proved Hypotheses `H1`, `H2`, `H3` for `Erdos101.erdos_101.R1.H1.R2.H2.R3`
-/

-- Credit: @DPS0340

namespace Scratch101R1H1R2H2R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma sum_deg_eq_card {W : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hone : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card = B.card := by
  have h1 : ∀ p ∈ W, (B.filter (fun L => p ∈ L)).card =
      ∑ L ∈ B, if p ∈ L then 1 else 0 := fun p _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ L ∈ B, (∑ p ∈ W, if p ∈ L then 1 else 0) = 1 := fun L hL => by
    rw [← Finset.card_filter]
    exact hone L hL
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]

private lemma single_part_cherry {η : ℝ} (hη : 0 < η) {S W : Finset ℝ²} (hWS : W ⊆ S)
    {B : Finset (AffineSubspace ℝ ℝ²)} (hB : η * (S.card : ℝ) ^ 2 ≤ B.card)
    (hone : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos S.card with hSz | hSpos
  · simp only [hSz, Nat.cast_zero]
    have : η ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hW_le : (W.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hWS
  have hsum : ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast sum_deg_eq_card hone
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℝ))
    (fun p => ((B.filter (fun L => p ∈ L)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hmul : (S.card : ℝ) * (η ^ 2 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) * ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * (η ^ 2 * (S.card : ℝ) ^ 3) = (η * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (B.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ ≤ (W.card : ℝ) * ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hW_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_left hmul hSR_pos

theorem h3_cherry_energy_pair :
    ∀ η : ℝ, 0 < η →
      ∀ (S W1 W2 : Finset ℝ²),
        W1 ⊆ S → W2 ⊆ S →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          η * (S.card : ℝ) ^ 2 ≤ B.card →
          (∀ L ∈ B, (W1.filter (fun p => p ∈ L)).card = 1 ∧
            (W2.filter (fun p => p ∈ L)).card = 1) →
          η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 ∧
          η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 := by
  intro η hη S W1 W2 hW1 hW2 B hB h12
  exact ⟨single_part_cherry hη hW1 hB (fun L hL => (h12 L hL).1),
         single_part_cherry hη hW2 hB (fun L hL => (h12 L hL).2)⟩

end Scratch101R1H1R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H3 := Scratch101R1H1R2H2R3.h3_cherry_energy_pair
