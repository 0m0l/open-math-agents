import OMAStatements.S_mo_242004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242004.main := by
  intro g hg d
  let ones : Nat.Partition (2 * g - 2) :=
    Nat.Partition.ofSums (2 * g - 2) (Multiset.replicate (2 * g - 2) 1) (by simp)
  have hones : ones.parts.card = 2 * g - 2 := by
    simp only [ones, Nat.Partition.ofSums]
    rw [Multiset.filter_eq_self.mpr (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)]
    simp
  have hind : (Nat.Partition.indiscrete (2 * g - 2)).parts.card = 1 := by
    simp only [Nat.Partition.indiscrete, Nat.Partition.ofSums]
    rw [Multiset.filter_singleton, if_pos (by omega)]
    rfl
  have hcard : ∀ p : Nat.Partition (2 * g - 2), p.parts.card ≤ 2 * g - 2 := by
    intro p
    have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
    rw [p.parts_sum] at this
    simpa using this
  have hne : ones ≠ Nat.Partition.indiscrete (2 * g - 2) := by
    intro h; have := congrArg (fun p => p.parts.card) h; simp only [hones, hind] at this; omega
  refine ⟨⟨⟨ones, by simp only [d, hones]; omega⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    have := hcard p
    simp only [d]; omega
  · have hsub := Finset.sum_le_sum_of_subset (f := d)
      (Finset.subset_univ {ones, Nat.Partition.indiscrete (2 * g - 2)})
    rw [Finset.sum_pair hne] at hsub
    have h1 : d ones = 4 * g - 3 := by simp only [d, hones]; omega
    have h2 : d (Nat.Partition.indiscrete (2 * g - 2)) = 2 * g := by simp only [d, hind]; omega
    omega
