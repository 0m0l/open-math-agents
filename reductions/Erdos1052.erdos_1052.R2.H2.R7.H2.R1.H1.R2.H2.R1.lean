import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1

-- Uniform bound on the number of residual prime factors for fixed h.
def H1 : Prop :=
  ∀ h : ℕ, Even h → 4 ≤ h → ∃ K : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let b := 2 ^ a * (19 ^ 2 * 181 ^ h)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a % 4 = 2 → 18 ≤ a →
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b ∧ p ≠ 3 ∧ p ≠ 5 ∧ Nat.Coprime (1 + p) 15) →
      4 * u * (∏ p ∈ T, (1 + p)) = 5 * b * (∏ p ∈ T, p) → T.card ≤ K

-- Evaluate the shifted prime-power product at the three distinct base primes.
def H2 : Prop :=
  ∀ a h : ℕ, 0 < a → 0 < h →
    let b := 2 ^ a * (19 ^ 2 * 181 ^ h)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    u = (1 + 2 ^ a) * (1 + 19 ^ 2) * (1 + 181 ^ h)

-- Bounded-length products of shifted ratios cannot approach a limit from below.
def H3 : Prop :=
  ∀ A B K : ℕ, 0 < A → 0 < B →
    {a : ℕ | ∃ T : Finset ℕ, T.card ≤ K ∧ (∀ p ∈ T, 0 < p) ∧
      A * (1 + 2 ^ a) * (∏ p ∈ T, (1 + p)) =
        B * 2 ^ a * ∏ p ∈ T, p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2.H2 := by
  intro width evaluate finite h he hh
  obtain ⟨K, bound⟩ := width h he hh
  apply (finite (4 * (1 + 19 ^ 2) * (1 + 181 ^ h)) (5 * (19 ^ 2 * 181 ^ h))
    K (by positivity) (by positivity)).subset
  intro a ha
  obtain ⟨hm, hl, T, hp, eqn⟩ := ha
  refine ⟨T, bound a T hm hl hp eqn, fun p hpt => (hp p hpt).1.pos, ?_⟩
  have ev := evaluate a h (by omega) (by omega)
  dsimp only at ev eqn
  rw [ev] at eqn
  linear_combination eqn

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1
