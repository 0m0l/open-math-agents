import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1

-- Reduction Erdos1106.erdos_1106.parts.ii.R1.H2.R1 of step Erdos1106.erdos_1106.parts.ii.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R1_H2_R1


open Finset

-- Count each prime above n at most once per index.
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    5 * n < 4 * ∑ i ∈ range n,
      ((Nat.partitionNumber (i+1)).primeFactors.filter (n < ·)).card

-- Count each pair of different indices just once.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    4 * (∑ i ∈ range n, ∑ j ∈ range i,
      (((Nat.partitionNumber (i+1)).primeFactors.filter (n < ·)) ∩
       ((Nat.partitionNumber (j+1)).primeFactors.filter (n < ·))).card) ≤ n

lemma incidence_bound (A : ℕ → Finset ℕ) (k : ℕ) :
    ∑ i ∈ range k, (A i).card ≤ ((range k).biUnion A).card +
      ∑ i ∈ range k, ∑ j ∈ range i, (A i ∩ A j).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have sub : A k ∩ (range k).biUnion A ⊆
        (range k).biUnion (fun j => A k ∩ A j) := by
      intro p hp
      obtain ⟨hk, hr⟩ := mem_inter.mp hp
      obtain ⟨j, hj, h⟩ := mem_biUnion.mp hr
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hk, h⟩⟩
    have loss : (A k ∩ (range k).biUnion A).card ≤
        ∑ j ∈ range k, (A k ∩ A j).card :=
      (card_le_card sub).trans card_biUnion_le
    have eq := card_union_add_card_inter (A k) ((range k).biUnion A)
    rw [sum_range_succ, sum_range_succ, range_add_one, biUnion_insert]
    omega

theorem main : H1 → H2 → OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, fun n hn => ?_⟩
  let A := fun i : ℕ => (Nat.partitionNumber (i+1)).primeFactors.filter (n < ·)
  refine ⟨(range n).biUnion A, ?_, ?_⟩
  · have h : 5 * n < 4 * ∑ i ∈ range n, (A i).card := ha n (le_max_left _ _ |>.trans hn)
    have g : 4 * (∑ i ∈ range n, ∑ j ∈ range i, (A i ∩ A j).card) ≤ n :=
      hb n (le_max_right _ _ |>.trans hn)
    have := incidence_bound A n
    omega
  · intro p hp
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hp
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp h).1
    exact ⟨pr, i+1, Nat.succ_pos _, mem_range.mp hi, dv⟩

end OMA.R_Erdos1106_erdos_1106_parts_ii_R1_H2_R1
