import OMAStatements.S_mo_403945

open OMA.S_mo_403945

local instance (M : Finset ℕ) (k n : ℕ) : Decidable (Admissible M k n) := by
  unfold Admissible
  infer_instance

private theorem advance {i M} (e : seq 2 i = M) (v : ℕ)
    (h : Admissible M 2 v := by decide) (hm : ∀ n < v, ¬ Admissible M 2 n := by decide) :
    seq 2 (i + 1) = insert v M := by
  change insert (sInf {n | Admissible (seq 2 i) 2 n}) (seq 2 i) = _
  rw [e]
  congr 1
  refine le_antisymm (Nat.sInf_le h) (le_of_not_gt fun hn => hm _ hn ?_)
  exact Nat.sInf_mem (s := {n | Admissible M 2 n}) ⟨v, h⟩

theorem OMA.solution : type_of% @OMA.S_mo_403945.main := by
  intro h
  have e0 : seq 2 0 = {1, 2} := by decide
  have e1 := advance e0 3
  have e2 := advance e1 5
  have e3 := advance e2 8
  have e4 := advance e3 13
  have e5 := advance e4 21
  have e6 := advance e5 30
  obtain ⟨j, hj⟩ := h 6 30 (by simp [e6])
  rcases (show j ≤ 8 ∨ 9 ≤ j by omega) with hj' | hj' <;>
    exact absurd (Nat.fib_mono hj') (by rw [← hj]; decide)
