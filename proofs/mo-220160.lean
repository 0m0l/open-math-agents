import OMAStatements.S_mo_220160

-- Shorter proof by @MMexicann.
open OMA.S_mo_220160 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-220160.lean#L8-L18 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-220160.lean#L20-L29 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-220160.lean#L33-L41 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_220160.main := by
  intro N n _ hn
  have L (v : ℤ) : A n v ≤ N := by
    unfold A
    refine le_trans (card_le_card_of_injOn Prod.fst (t := univ) (fun _ _ => mem_univ _) ?_) (by simp)
    intro p hp q hq h
    simp at hp hq
    rw [h] at hp
    exact Prod.ext h (hn (by omega))
  calc
    _ ≤ ∑ v ∈ diffs n, A n v * N := by
      refine sum_le_sum fun v _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (L v)
    _ ≤ N ^ 3 := by
      rw [← sum_mul, pow_succ]
      apply Nat.mul_le_mul_right
      simp_rw [A, ← filter_filter, sum_card_fiberwise_eq_card_filter]
      exact (card_le_univ _).trans (by simp [pow_two])
