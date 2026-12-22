import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1

/-! Reduction to bounded anchor multiplicity, with an explicit exceptional-line estimate. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

-- Points incident with many ordered anchor pairs account for few rich lines.
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (K : ℕ),
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    K * (A.filter (fun L => ∃ p ∈ T, p ∈ L ∧
      K ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card)).card ≤
      4 * B.card ^ 2 * T.card

-- The remaining sparsity problem only involves uniformly bounded anchor multiplicity.
def H2 : Prop :=
  ∀ s C K : ℕ, 13 ≤ s → 2 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → 2 * B.card ≤ T.card →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    2 * (T \ B).card ≤ B.card * (B.card - 1) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
      12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      (∀ L ∈ A, ∀ p ∈ T, p ∈ L →
        (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card < K) →
      2 * s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro high low s C hs hC
  let K := 16 * s * C + 1
  obtain ⟨N, hN⟩ := low (2 * s) C K (by omega) hC
  refine ⟨max N 1, ?_⟩
  intro T B hT hNC hBT hB3 h2B hBC hgen hinc hG A hA h12 hAL
  let bad : AffineSubspace ℝ ℝ² → Prop := fun L => ∃ p ∈ T, p ∈ L ∧
    K ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card
  let E := A.filter bad
  let F := A.filter (fun L => ¬ bad L)
  have hpart : E.card + F.card = A.card := Finset.card_filter_add_card_filter_not (s := A) bad
  have hhigh : K * E.card ≤ 4 * C * T.card ^ 2 := by
    have hbound := high T B A K hNC (fun L hL => (hAL L hL).1)
    have hprice := Nat.mul_le_mul_right T.card (Nat.mul_le_mul_left 4 hBC)
    change K * E.card ≤ 4 * B.card ^ 2 * T.card at hbound
    calc
      K * E.card ≤ 4 * B.card ^ 2 * T.card := hbound
      _ ≤ (4 * (C * T.card)) * T.card := hprice
      _ = 4 * C * T.card ^ 2 := by ring
  have hsmallE : 4 * s * E.card < T.card ^ 2 := by
    by_contra! hge
    have hmul := Nat.mul_le_mul_left (4 * C) hge
    have hlarge : (16 * s * C + 1) * E.card ≤ 4 * C * T.card ^ 2 := hhigh
    have hEpos : 0 < E.card := by
      have hTpos : 0 < T.card := (le_max_right N 1).trans hT
      nlinarith
    nlinarith
  have hsmallF : 4 * s * F.card < T.card ^ 2 := by
    by_cases hF : F.Nonempty
    · have hG' : ∀ G ⊆ B,
          let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
            a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
          (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
            3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
            ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
          T.card ^ 2 ≤ (2 * s) * U.card ^ 2 := by
        intro G hGB U hclean
        have hold := hG G hGB hclean
        change T.card ^ 2 ≤ s * U.card ^ 2 at hold
        exact hold.trans (Nat.mul_le_mul_right (U.card ^ 2) (by omega : s ≤ 2 * s))
      have h12F : 12 * F.card ≤ (T \ B).card * ((T \ B).card - 1) :=
        (Nat.mul_le_mul_left 12 (Finset.card_le_card (Finset.filter_subset ..))).trans h12
      have hFAL : ∀ L ∈ F,
          L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L :=
        fun L hL => hAL L (Finset.mem_filter.mp hL).1
      have hdeg : ∀ L ∈ F, ∀ p ∈ T, p ∈ L →
          (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card < K := by
        intro L hL p hp hpL
        have hnot := (Finset.mem_filter.mp hL).2
        exact Nat.lt_of_not_ge (fun hge => hnot ⟨p, hp, hpL, hge⟩)
      have result := hN T B ((le_max_left N 1).trans hT) hNC hBT hB3 h2B hBC
        hgen hinc hG' F hF h12F hFAL hdeg
      nlinarith
    · have hFzero : F.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hF)
      have hTpos : 0 < T.card := (le_max_right N 1).trans hT
      nlinarith
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
