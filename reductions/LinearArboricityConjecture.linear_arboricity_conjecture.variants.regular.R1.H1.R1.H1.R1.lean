import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1
import Mathlib

/-!
Reduction of `LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H1.R1.H1`
(`2k`-regular finite simple graphs with `2 ≤ k`) by proving unconditionally that `2k + 1 ≤ |W|`
and `|E(H)| = k * |W|` (via the handshaking identity), then splitting small even regularities
`2 ≤ k ≤ 4` (`H1`, degrees `4, 6, 8`) from `5 ≤ k` (`H2`, degree `≥ 10`).
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1

open LinearArboricityConjecture SimpleGraph
open scoped Classical

private lemma card_and_edges_of_two_mul_regular {W : Type} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ)
    (hreg : ∀ w : W, (H.neighborSet w).ncard = 2 * k) :
    2 * k + 1 ≤ Fintype.card W ∧ H.edgeFinset.card = k * Fintype.card W := by
  have hdeg : ∀ w : W, H.degree w = 2 * k := by
    intro w
    have hnc : (H.neighborSet w).ncard = H.degree w := by
      rw [Set.ncard_eq_toFinset_card', ← H.card_neighborFinset_eq_degree]
      congr 1
    have hregw := hreg w
    omega
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hW : 2 * k + 1 ≤ Fintype.card W := by
    have hsub : H.neighborFinset w₀ ⊆ Finset.univ.erase w₀ := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset w₀ x).mp hx)).symm, Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, hdeg w₀] at hle
    have her : (Finset.univ.erase w₀).card + 1 = Fintype.card W := by
      simpa [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ w₀)
    omega
  have hhand : 2 * H.edgeFinset.card = ∑ w : W, H.degree w :=
    (H.sum_degrees_eq_twice_card_edges).symm
  have hsum : ∑ w : W, H.degree w = 2 * k * Fintype.card W := by
    rw [Finset.sum_congr rfl (fun w _ => hdeg w), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hedge : H.edgeFinset.card = k * Fintype.card W := by
    have : 2 * H.edgeFinset.card = 2 * (k * Fintype.card W) := by
      rw [hhand, hsum, mul_assoc]
    omega
  exact ⟨hW, hedge⟩

/-- Small even regularities `2 ≤ k ≤ 4` (`4`-, `6`-, and `8`-regular graphs) with `2k + 1 ≤ |W|`
and `|E(H)| = k * |W|`. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ),
    2 ≤ k → k ≤ 4 → 2 * k + 1 ≤ Fintype.card W → H.edgeFinset.card = k * Fintype.card W →
    (∀ w, (H.neighborSet w).ncard = 2 * k) →
      HasLinearForestDecomposition H (k + 1)

/-- Higher even regularities `5 ≤ k` (degree `≥ 10`) with `2k + 1 ≤ |W|` and `|E(H)| = k * |W|`. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ),
    5 ≤ k → 2 * k + 1 ≤ Fintype.card W → H.edgeFinset.card = k * Fintype.card W →
    (∀ w, (H.neighborSet w).ncard = 2 * k) →
      HasLinearForestDecomposition H (k + 1)

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1.H1 := by
  intro h1 h2 W _ _ H _ k hk hreg
  obtain ⟨hW, hedge⟩ := card_and_edges_of_two_mul_regular H k hreg
  by_cases hk4 : k ≤ 4
  · exact h1 W H k hk hk4 hW hedge hreg
  · exact h2 W H k (by omega) hW hedge hreg

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1
