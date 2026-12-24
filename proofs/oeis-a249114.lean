import OMAStatements.S_oeis_a249114

-- Credit: @oh-meh
open OMA.S_oeis_a249114 Finset

private theorem a (n k : ℕ) (hk : 4 ≤ primeCount n k) : 6 ≤ k := by
  by_contra! h
  have c : (Icc 1 k).filter (fun j => (n + j*(j+1)/2).Prime) ⊆
      (if n % 2 = 0 then {1,2,5} else {1,3,4} : Finset ℕ) := by
    intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have e : j ≤ 5 := by omega
    have b := hp.eq_two_or_odd
    interval_cases j <;> norm_num at b ⊢ <;>
      split <;> simp_all <;> omega
  have d := card_le_card c
  unfold primeCount at hk
  split at d <;> norm_num at d <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a249114.main := by
  refine ⟨fun n _ k hk => a n k hk, 2, by decide, ?_⟩
  have h : 6 ∈ {k : ℕ | 0 < k ∧ 4 ≤ primeCount 2 k} := by decide
  exact le_antisymm (Nat.sInf_le h) (le_csInf ⟨6, h⟩ fun k hk => a 2 k hk.2)
