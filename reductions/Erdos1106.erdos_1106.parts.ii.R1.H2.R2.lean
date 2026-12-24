import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1

-- Reduction Erdos1106.erdos_1106.parts.ii.R1.H2.R2 of step Erdos1106.erdos_1106.parts.ii.R1.H2
-- Credit: @theopavlove

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R1_H2_R2

open Finset
open scoped Classical

/-
A divisor is private if it shares no factor with any other value in the prefix.
This test needs gcds, not factorization. In particular one can repeatedly divide
by the gcd with the product of all other entries, stopping at gcd one.
A composite remainder which is not a perfect power earns a second witness.
Primes repeated at many indices incur no pairwise collision penalties here.
-/
/-- At least three quarters of the entries have a nontrivial private divisor. -/
def H1 : Prop := ∃ N : ℕ, ∀ n ≥ N,
  3 * n ≤ 4 * ((Icc 1 n).filter (fun i => ∃ d, (1 < d ∧ d ∣ Nat.partitionNumber i ∧ Nat.partitionNumber i ≠ 0 ∧
    ∀ j ∈ Icc 1 n, i ≠ j → d.Coprime (Nat.partitionNumber j)))).card

/-- More than a quarter admit a private divisor which is not a prime power. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N,
  n < 4 * ((Icc 1 n).filter (fun i => ∃ d, (1 < d ∧ d ∣ Nat.partitionNumber i ∧ Nat.partitionNumber i ≠ 0 ∧
    ∀ j ∈ Icc 1 n, i ≠ j → d.Coprime (Nat.partitionNumber j)) ∧ ¬ IsPrimePow d)).card

theorem main : H1 → H2 → OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, fun n hn => ?_⟩
  let I := Icc 1 n
  let D := fun i d : ℕ => (1 < d ∧ d ∣ Nat.partitionNumber i ∧ Nat.partitionNumber i ≠ 0 ∧
    ∀ j ∈ Icc 1 n, i ≠ j → d.Coprime (Nat.partitionNumber j))
  let witnesses := fun i : ℕ =>
    ((Nat.partitionNumber i).primeFactors).filter fun p =>
      ∀ j : ℕ, 1 ≤ j → j ≤ n → i ≠ j → ¬ p ∣ Nat.partitionNumber j
  have private_subset {i d : ℕ} (h : D i d) : d.primeFactors ⊆ witnesses i := by
    intro p hp
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    refine mem_filter.mpr ⟨pr.mem_primeFactors (hd.trans h.2.1) h.2.2.1, ?_⟩
    exact fun j lo hi hne hjp => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, pr, hd, hjp⟩ (h.2.2.2 j (mem_Icc.mpr ⟨lo, hi⟩) hne)
  let P := fun i => ∃ d, D i d
  let Q := fun i => ∃ d, D i d ∧ ¬ IsPrimePow d
  have hp : 3 * n ≤ 4 * (I.filter P).card := ha n (le_of_max_le_left hn)
  have hq : n < 4 * (I.filter Q).card := hb n (le_of_max_le_right hn)
  have dis : Set.PairwiseDisjoint (↑I : Set ℕ) witnesses := by
    intro i _ j hj hne
    refine disjoint_left.mpr fun p hi h => ?_
    obtain ⟨lo, up⟩ := mem_Icc.mp hj
    exact (mem_filter.mp hi).2 j lo up hne (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
  refine ⟨I.biUnion witnesses, ?_, ?_⟩
  · rw [card_biUnion dis]
    have bound : (I.filter P).card + (I.filter Q).card ≤
        ∑ i ∈ I, (witnesses i).card := by
      rw [card_filter, card_filter, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases h : Q i
      · obtain ⟨d, hd, hnp⟩ := h
        have two := one_lt_card_iff_nontrivial.mpr
          ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hd.1).mp hnp)
        have hh := card_le_card (private_subset hd)
        split_ifs <;> omega
      · rw [if_neg h, add_zero]
        split
        · next hpi =>
            obtain ⟨d, hd⟩ := hpi
            have hne : d.primeFactors ≠ ∅ := by
              rw [Ne, Nat.primeFactors_eq_empty]
              have := hd.1
              omega
            exact (card_pos.mpr (nonempty_iff_ne_empty.mpr hne)).trans_le
              (card_le_card (private_subset hd))
        · exact Nat.zero_le _
    omega
  · intro p hp'
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hp'
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hm).1
    exact ⟨pr, i, (mem_Icc.mp hi).1, (mem_Icc.mp hi).2, hd⟩

end OMA.R_Erdos1106_erdos_1106_parts_ii_R1_H2_R2
