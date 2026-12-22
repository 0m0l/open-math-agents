import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2
import Mathlib.GroupTheory.Nilpotent

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R2:
nilpotent vs non-nilpotent even non-prime-powers

The parent bounds `g n` for every even non-power-of-two (and non-prime-power) order
below `2^m`. Split the isomorphism classes at each such order into nilpotent groups
(H1) and non-nilpotent groups (H2). Each family is bounded by half the target
(`2^(m-2) * g(2^(m-2))`); their union recovers `g n` at the full budget
`2^(m-1) * g(2^(m-2))`, matching the parent R2.H2.R1 assembly.
-/

-- Credit: @AaronChapman

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R2

/-- Nilpotent groups of even non-prime-power order below `2^m`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 0 →
      (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}).ncard ≤
        2 ^ (m - 2) * g (2 ^ (m - 2))

/-- Non-nilpotent groups of even non-prime-power order below `2^m`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 0 →
      (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsNilpotent G}).ncard ≤
        2 ^ (m - 2) * g (2 ^ (m - 2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2.H3 := by
  intro hNil hNon
  filter_upwards [hNil, hNon, eventually_ge_atTop 2] with m hN hO hm
  intro n hn hnp hpp heven
  classical
  let A := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}
  let B := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsNilpotent G}
  have cover :
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n} = A ∪ B := by
    ext x
    constructor
    · rintro ⟨G, hG, rfl⟩
      by_cases h : Group.IsNilpotent G
      · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
    · rintro (⟨G, ⟨hG, _⟩, rfl⟩ | ⟨G, ⟨hG, _⟩, rfl⟩) <;> exact ⟨G, hG, rfl⟩
  have boundA : A.ncard ≤ 2 ^ (m - 2) * g (2 ^ (m - 2)) :=
    hN n hn hnp hpp heven
  have boundB : B.ncard ≤ 2 ^ (m - 2) * g (2 ^ (m - 2)) :=
    hO n hn hnp hpp heven
  change (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}).ncard ≤ _
  rw [cover]
  calc
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 2 ^ (m - 2) * g (2 ^ (m - 2)) + 2 ^ (m - 2) * g (2 ^ (m - 2)) :=
      Nat.add_le_add boundA boundB
    _ = 2 * (2 ^ (m - 2) * g (2 ^ (m - 2))) := by rw [← Nat.two_mul]
    _ = 2 ^ (m - 1) * g (2 ^ (m - 2)) := by
      rw [← Nat.mul_assoc, ← pow_succ']
      congr 2
      omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R2
