import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-!
An odd supplier of 65537 whose exponent is divisible by 65537 contributes a new
repeated prime r = 2 (mod 3), r = 1 (mod 65537). Such a destination cannot itself
supply 65537. Each additional source sharing r spends another unit of the valuation
left after the binary shift. Hence it suffices to bound the number of prime bases
outside the lifted suppliers and the available multiplicity of each destination.

Parity gives two cases. There is a pair of odd contributions to a second inert
prime, or an odd-exponent source lies in the class 262147 modulo 786444.
Subbarao and Warren's fixed-prime-count finiteness converts the two bounds below
into a uniform bound on the binary exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R2

open Finset

/-- The lifted suppliers share the destinations in W, all outside L.
Some source of odd 65537-valuation has either the progression or the pair. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) →
    2 ∈ n.primeFactors → 65537 ∈ S → padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    let C := fun q : ℕ => 1 + q ^ n.factorization q
    let L := (n.primeFactors.erase 2).filter (fun q => 65537 ∣ C q ∧ 65537 ∣ n.factorization q)
    let W := S.filter (fun r => r % 3 = 2 ∧ 65537 ∣ r - 1)
    W ⊆ n.primeFactors \ L ∧
    L.card ≤ ∑ r ∈ W, (n.factorization r - (C 2).factorization r) ∧
    ((∃ q ∈ n.primeFactors.erase 2, Odd ((C q).factorization 65537) ∧
      Even ((C q).factorization 2) ∧ Odd (n.factorization q) ∧ q % 786444 = 262147) ∨
    (∃ q ∈ n.primeFactors.erase 2, Odd ((C q).factorization 65537) ∧
      ∃ r ∈ S, r ≠ 65537 ∧ r % 3 = 2 ∧ Odd ((C q).factorization r) ∧
        (C 2).factorization r < n.factorization r ∧
        ∃ s ∈ n.primeFactors.erase q, Odd ((C s).factorization r)))

/-- In the absence of a pair, bound the remaining bases and each destination's
unpaid multiplicity in the presence of the forced progression source. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) → ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q ∧
      (∃ t < 16, ∃ k, Odd k ∧ n.factorization q = 2 ^ t * k ∧ 65537 ∣ q ^ (2 ^ t) + 1) ∧
      ∀ j, 65537 ^ j ∣ n.factorization q → j + 2 ≤ S.card) →
    let C := fun q : ℕ => 1 + q ^ n.factorization q
    let L := (n.primeFactors.erase 2).filter (fun q => 65537 ∣ C q ∧ 65537 ∣ n.factorization q)
    let W := S.filter (fun r => r % 3 = 2 ∧ 65537 ∣ r - 1)
    ¬ (∃ q ∈ n.primeFactors.erase 2, Odd ((C q).factorization 65537) ∧
      ∃ r ∈ S, r ≠ 65537 ∧ r % 3 = 2 ∧ Odd ((C q).factorization r) ∧
        (C 2).factorization r < n.factorization r ∧
        ∃ s ∈ n.primeFactors.erase q, Odd ((C s).factorization r)) →
    (∃ q ∈ n.primeFactors.erase 2, Odd ((C q).factorization 65537) ∧
      Even ((C q).factorization 2) ∧ Odd (n.factorization q) ∧ q % 786444 = 262147) →
    (n.primeFactors \ L).card ≤ B ∧
      ∀ r ∈ W, n.factorization r - (C 2).factorization r ≤ B

/-- When a genuine pair occurs, bound the same two quantities using its
second odd contributor and the strict deficit in the binary component. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) → ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q ∧
      (∃ t < 16, ∃ k, Odd k ∧ n.factorization q = 2 ^ t * k ∧ 65537 ∣ q ^ (2 ^ t) + 1) ∧
      ∀ j, 65537 ^ j ∣ n.factorization q → j + 2 ≤ S.card) →
    let C := fun q : ℕ => 1 + q ^ n.factorization q
    let L := (n.primeFactors.erase 2).filter (fun q => 65537 ∣ C q ∧ 65537 ∣ n.factorization q)
    let W := S.filter (fun r => r % 3 = 2 ∧ 65537 ∣ r - 1)
    (∃ q ∈ n.primeFactors.erase 2, Odd ((C q).factorization 65537) ∧
      ∃ r ∈ S, r ≠ 65537 ∧ r % 3 = 2 ∧ Odd ((C q).factorization r) ∧
        (C 2).factorization r < n.factorization r ∧
        ∃ s ∈ n.primeFactors.erase q, Odd ((C s).factorization r)) →
    (n.primeFactors \ L).card ≤ B ∧
      ∀ r ∈ W, n.factorization r - (C 2).factorization r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro structural ⟨B,progression⟩ ⟨D,paired⟩
  let K := max B D
  have finite := (Set.finite_Iic (K + K*K)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,hA⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn S hS card small three large simple even seed parity incoming res F one supplier
  let C := fun q : ℕ => 1 + q ^ n.factorization q
  let L := (n.primeFactors.erase 2).filter (fun q => 65537 ∣ C q ∧ 65537 ∣ n.factorization q)
  let W := S.filter (fun r => r % 3 = 2 ∧ 65537 ∣ r - 1)
  have positive : n.factorization 2 ≠ 0 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 144) large)
  have two : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr positive
  obtain ⟨outside, cost, branches⟩ := structural n hn S hS three even two F one
  change W ⊆ n.primeFactors \ L at outside
  change L.card ≤ ∑ r ∈ W, (n.factorization r - (C 2).factorization r) at cost
  have bounds : (n.primeFactors \ L).card ≤ K ∧
      ∀ r ∈ W, n.factorization r - (C 2).factorization r ≤ K := by
    by_cases pair : (∃ q ∈ n.primeFactors.erase 2, Odd ((C q).factorization 65537) ∧
      ∃ r ∈ S, r ≠ 65537 ∧ r % 3 = 2 ∧ Odd ((C q).factorization r) ∧
        (C 2).factorization r < n.factorization r ∧
        ∃ s ∈ n.primeFactors.erase q, Odd ((C s).factorization r))
    · obtain ⟨b,v⟩ := paired n hn S hS card small three large simple even seed parity incoming res F one supplier pair
      exact ⟨b.trans (le_max_right _ _), fun r hr => (v r hr).trans (le_max_right _ _)⟩
    · obtain ⟨b,v⟩ := progression n hn S hS card small three large simple even seed parity incoming res F one supplier
        pair (branches.resolve_right pair)
      exact ⟨b.trans (le_max_left _ _), fun r hr => (v r hr).trans (le_max_left _ _)⟩
  have destCount : W.card ≤ K := (Finset.card_le_card outside).trans bounds.1
  have lifted : L.card ≤ K*K := calc
    L.card ≤ ∑ r ∈ W, (n.factorization r - (C 2).factorization r) := cost
    _ ≤ ∑ _r ∈ W, K := Finset.sum_le_sum bounds.2
    _ = W.card * K := by simp
    _ ≤ K*K := Nat.mul_le_mul_right K destCount
  have sub : L ⊆ n.primeFactors := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have support : n.primeFactors.card ≤ K + K*K := by
    rw [← Finset.card_sdiff_add_card_eq_card sub]
    exact Nat.add_le_add bounds.1 lifted
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr support) ⟨hn,rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R2
