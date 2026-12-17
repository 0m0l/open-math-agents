import OMAStatements.S_mo_358318

open Finset

-- Nontrivial case gives CharP A 2; Frobenius telescopes sq of the sum of x^(2^i), i < n, to x.
theorem OMA.solution : type_of% @OMA.S_mo_358318.main := by
  intro n _ p A _ _ H m t e v s q d g a P
  cases subsingleton_or_nontrivial A
  · apply Subsingleton.elim
  have := charP_of_injective_algebraMap (algebraMap (ZMod 2) A).injective 2
  refine P _ (g _) fun x h => ?_
  have r : ∀ k, 0 < k → x ^ k ∈ H k := Nat.le_induction (by simpa) fun k _ i => pow_succ x k ▸ m _ _ _ _ i h
  have u (k) : s (∑ i ∈ range k, x ^ 2 ^ i) = x + x ^ 2 ^ k := by
    induction k <;> simp [sum_range_succ, *, add_pow_char_pow, pow_succ', pow_mul, ← add_assoc, CharTwo.add_self_eq_zero, CharTwo.add_cancel_right]
  have := a (∑ i ∈ range n, x ^ 2 ^ i)
  simp [u, (Submodule.mem_bot _).1 (t _ n.lt_two_pow_self ▸ r (2 ^ n) (by simp)),
    sum_eq_zero fun k _ => v _ _ (p k).symm (r _ (by simp))] at this
  rwa [sum_eq_single_of_mem (n - 1) (by simp) fun i _ j => v _ _ (by omega) (m _ _ _ _ (g i) h)] at this
