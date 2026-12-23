import OMAStatements.S_mo_99012
import Mathlib.Tactic.IntervalCases

-- First positions from the order-25 witness already recorded for this problem.
private def start (k : ℕ) := [0,9,56,89,82,32,73,8,53,66,3,6,7,57,2,35,20,4,45,40,14,25,5,18,0,1].getD k 0

private def symbolAt (i : Fin 100) := (((List.range 25).map Nat.succ).find? fun k =>
  decide (start k ≤ i.val ∧ i.val ≤ start k + 3*k ∧ (i.val-start k) % k = 0)).getD 0

set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_99012.main := by
  refine ⟨25, by decide, symbolAt, by decide +kernel, ?_⟩
  intro k lo hi
  refine ⟨start k, ?_⟩
  interval_cases k <;> decide +kernel
