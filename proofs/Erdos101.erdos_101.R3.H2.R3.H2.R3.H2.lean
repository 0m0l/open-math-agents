import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

/-!
# Apex Extraction, Four-Anchor Distinctness, and Cauchy-Schwarz Bounds for `Erdos101.R3.H2.R3.H2`
-/

-- Credit: @DPS0340

namespace Scratch101R3H2R3H2

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma sum_deg_eq_three_mul_card {U : Finset ℝ²} {Δ : Finset (Finset ℝ²)}
    (hsub : Δ ⊆ U.powersetCard 3) :
    ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
  have h1 : ∀ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
      ∑ s ∈ Δ, if v ∈ s then 1 else 0 := fun v _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ s ∈ Δ, (∑ v ∈ U, if v ∈ s then 1 else 0) = 3 := by
    intro s hs
    have hsU := Finset.mem_powersetCard.mp (hsub hs)
    rw [← Finset.card_filter]
    have heq : U.filter (fun v => v ∈ s) = s := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv => hsU.1 hv
    rw [heq, hsU.2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem h2_triangle_cs :
    ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),
      Δ ⊆ U.powersetCard 3 →
      9 * Δ.card ^ 2 ≤ U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card ^ 2 := by
  intro U Δ hsub
  have hsum_nat := sum_deg_eq_three_mul_card hsub
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ))
    (fun v => ((Δ.filter (fun s => v ∈ s)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) = 3 * (Δ.card : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum] at hcs
  have hreal : (9 * Δ.card ^ 2 : ℝ) ≤
      (U.card : ℝ) * ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) ^ 2 := by
    linarith
  exact_mod_cast hreal

end Scratch101R3H2R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H2 := Scratch101R3H2R3H2.h2_triangle_cs
