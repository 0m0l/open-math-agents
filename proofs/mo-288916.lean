import OMAStatements.S_mo_288916

/-!
Source: https://mathoverflow.net/questions/288916
Credit: @Kay0k1

Diagonal selection sufficient condition for simultaneous exponent growth and uniformly bounded shifts under a supplied realization relation. It does not establish BP realizability. Finite prefixes suffice even with triangular indexing.
-/

open OMA.S_mo_288916

theorem OMA.solution : type_of% @OMA.S_mo_288916.main := by
  intro R B h base
  classical
  choose N hN using h
  let S := fun n => (Finset.range (n+1)).filter (fun j => N j ≤ n)
  have aux : ∀ n, ∃ k d, R n k d ∧ d ≤ B ∧ ∀ j ∈ S n, ∀ i ≤ j, j ≤ k i := by
    intro n
    by_cases hs : (S n).Nonempty
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem (S n) hs)).2
      obtain ⟨k,d,a,b,c⟩ := hN _ n hm
      exact ⟨k,d,a,b,fun j hj i hi => (Finset.le_max' _ _ hj).trans (c i (hi.trans (Finset.le_max' _ _ hj)))⟩
    · obtain ⟨k,d,a,b⟩ := base n
      exact ⟨k,d,a,b,fun j hj => (hs ⟨j,hj⟩).elim⟩
  choose k d hd using aux
  refine ⟨k,d,fun n => ⟨(hd n).1,(hd n).2.1⟩,fun i m => ?_⟩
  refine ⟨max (max i m) (N (max i m)),fun n hn => ?_⟩
  exact (le_max_right i m).trans ((hd n).2.2 (max i m) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩) i (le_max_left _ _))
