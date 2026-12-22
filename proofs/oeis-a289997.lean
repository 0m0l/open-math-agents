import OMAStatements.S_oeis_a289997

/-!
Unboundedness alone rules out a fixed point. If `g^[j+1] k = g^[j] k`, the trajectory is constant
from step `j` on, so every term is at most `∑_{i ≤ j} g^[i] k`. That contradicts the assumption
that the trajectory exceeds every bound. The evenness hypothesis is not needed.
-/

open OMA.S_oeis_a289997 Function Finset in
-- iterate_fixed collapses the tail of the trajectory onto g^[j] k; single_le_sum bounds every term.
theorem OMA.solution : type_of% @OMA.S_oeis_a289997.main := by
  intro k _ hub j hfix
  obtain ⟨i, hi⟩ := hub (∑ i ∈ range (j + 1), g^[i] k)
  rw [iterate_succ_apply'] at hfix
  obtain h | h := le_total i j <;> [skip; rw [← Nat.sub_add_cancel h, iterate_add_apply, iterate_fixed hfix] at hi] <;>
  exact ((single_le_sum (by simp) (mem_range.2 (by omega))).trans_lt hi).false
