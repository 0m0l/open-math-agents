import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R5.H2.R3.H1.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1_H2_R1


open OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ n p c : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1_H2_R1
