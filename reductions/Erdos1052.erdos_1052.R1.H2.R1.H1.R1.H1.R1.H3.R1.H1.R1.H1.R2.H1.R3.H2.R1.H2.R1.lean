import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H2_R1

/-!
# Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R3.H2.R1.H2`

Splits the exclusive mod-4 dichotomy into its two cases:
- `H1`: `padicValNat 2 n % 4 = 2 ∧ n.factorization 3 % 4 ≠ 2`;
- `H2`: `n.factorization 3 % 4 = 2 ∧ padicValNat 2 n % 4 ≠ 2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 4 = 2 ∧ n.factorization 3 % 4 ≠ 2) →
    (∀ p ∈ n.primeFactors, 3 < p → ¬ 5 ∣ p + 1) →
    ∀ l : List ℕ, (∀ q ∈ l, q ∈ n.primeFactors ∧ 3 < q) →
      l.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) →
      (l.zip l.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)) ≤ W

def H2 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 % 4 = 2 ∧ padicValNat 2 n % 4 ≠ 2) →
    (∀ p ∈ n.primeFactors, 3 < p → ¬ 5 ∣ p + 1) →
    ∀ l : List ℕ, (∀ q ∈ l, q ∈ n.primeFactors ∧ 3 < q) →
      l.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) →
      (l.zip l.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)) ≤ W

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H2_R1.H2 := by
  rintro ⟨W₁, h₁⟩ ⟨W₂, h₂⟩
  refine ⟨max W₁ W₂, fun n hup hp3 h5 h800 hd1 hd2 hdisj hno5 l hl hch => ?_⟩
  rcases hdisj with hA | hB
  · exact le_trans (h₁ n hup hp3 h5 h800 hd1 hd2 hA hno5 l hl hch) (le_max_left _ _)
  · exact le_trans (h₂ n hup hp3 h5 h800 hd1 hd2 hB hno5 l hl hch) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H2_R1_H2_R1
