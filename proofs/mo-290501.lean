import OMAStatements.S_mo_290501

-- Problem: Euler's pentagonal identity as printed in MathOverflow 290501
-- Upstream: formal-conjectures statements/mo-290501.lean (declaration OMA.S_mo_290501.main)
-- Credit: @yhay81
-- Counterexample k = 2: p(2) - p(1) + p(-3) = 2 - 1 + 0 = 1, not 0
-- (p(1) = 1 since Partition 1 is a singleton; p(2) ≥ 2 from the partitions {2} and {1, 1}).

namespace OMA.P290501

theorem card_two : 1 < Fintype.card (Nat.Partition 2) := by
  rw [Fintype.one_lt_card_iff]
  refine ⟨Nat.Partition.indiscrete 2, Nat.Partition.ofSums 2 {1, 1} rfl, ?_⟩
  intro h
  have := congrArg Nat.Partition.parts h
  simp [Nat.Partition.indiscrete, Nat.Partition.ofSums] at this
  revert this
  decide

end OMA.P290501

open OMA.S_mo_290501 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290501.main) := by
  intro h
  have h2 := h 2
  have q2 : ∀ m : ℤ, m = 2 → p m = Fintype.card (Nat.Partition 2) := by rintro m rfl; rfl
  have q1 : ∀ m : ℤ, m = 1 → p m = Fintype.card (Nat.Partition 1) := by rintro m rfl; rfl
  have q0 : ∀ m : ℤ, m < 0 → p m = 0 := fun m hm => if_pos hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, q2 _ (by norm_num [g]), q1 _ (by norm_num [g]),
    q0 _ (by norm_num [g]), Fintype.card_unique (α := Nat.Partition 1)] at h2
  have := OMA.P290501.card_two
  norm_num at h2
  omega
