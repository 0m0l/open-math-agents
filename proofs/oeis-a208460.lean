import OMAStatements.S_oeis_a208460

-- Same argument as the merged proof: the sorted divisors are the sorted proper divisors followed by n,
-- so for k at most the number of proper divisors the k-th divisor d is the k-th proper divisor; d divides n,
-- hence d divides n - d = T(n, k).

open OMA.S_oeis_a208460 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208460.main := by
  intro n k hn hk1 hk2
  have hl : k - 1 < ((Nat.properDivisors n).sort).length := by simp; omega
  have hs : (Nat.divisors n).sort = (Nat.properDivisors n).sort ++ [n] := by
    apply List.Perm.eq_of_pairwise' (r := fun a b : ℕ => a ≤ b) (Finset.pairwise_sort _ _)
    · simp only [List.pairwise_append, Finset.pairwise_sort, Finset.mem_sort, Nat.mem_properDivisors]
      simp +contextual [le_of_lt]
    · rw [← Nat.insert_self_properDivisors (by omega), List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (by simp +contextual [List.nodup_append, Finset.sort_nodup, ne_of_lt])]
      simp [or_comm]
  unfold T kthDivisor kthProperDivisor
  rw [hs, List.getD_append _ _ _ _ hl, List.getD_eq_getElem _ _ hl]
  exact Nat.dvd_sub (Nat.mem_properDivisors.1 ((Finset.mem_sort _).1 (List.getElem_mem hl))).1 dvd_rfl
