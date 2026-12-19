import OMAStatements.S_oeis_a362560

-- Problem: A362560: Number of integer partitions of n whose weighted sum is not divisible by n.
-- Upstream: formal-conjectures statements/oeis-a362560.lean:0 (declaration OMA.S_oeis_a362560.main)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
--
-- Proof: reindex the weighted sum of the reverse by Fin.rev, so it is the sum of (k - i) * y_i;
-- adding the weighted sum of y gives (k + 1) * sum y, a multiple of n.

open OMA.S_oeis_a362560

theorem OMA.solution : type_of% @OMA.S_oeis_a362560.main := by
  rintro n y - ⟨-, -, rfl⟩
  have hd : y.sum ∣ weightedSum y + weightedSum y.reverse := by
    rw [show weightedSum y.reverse = ∑ i : Fin y.length, (y.length - i) * y[i] from
      Fintype.sum_equiv (.trans (finCongr (by simp)) Fin.revPerm) _ _ fun i => by simp; grind]
    exact ⟨y.length + 1, by simp [weightedSum, ← Finset.sum_add_distrib, ← add_mul, add_right_comm _ 1, ← Finset.mul_sum, mul_comm]⟩
  exact ⟨fun h => (Nat.dvd_add_right h).1 hd, fun h => (Nat.dvd_add_left h).1 hd⟩
