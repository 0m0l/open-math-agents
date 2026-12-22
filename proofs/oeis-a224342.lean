import OMAStatements.S_oeis_a224342

open OMA.S_oeis_a224342
open scoped Classical

private def parts : Finset ℕ := {1,2,4,7,13,25}

private def tally : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Fin (n+1), if i.val+1 ∈ parts then tally (n-i.val) else 0
termination_by n => n
decreasing_by omega

private theorem count_step (s : Set ℕ) (h1 : 1 ∈ s) (n : ℕ) :
    count s n ≤ count s (n+1) := by
  rw [count]
  simpa [h1] using Finset.single_le_sum
    (f := fun i : Fin (n+1) => if i.val+1 ∈ s then count s (n-i.val) else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ 0)

private theorem count_agrees (s : Set ℕ) (hm : ∀ v ≤ 16, v ∈ s ↔ v ∈ parts)
    (n : ℕ) (hn : n ≤ 16) : count s n = tally n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n
    · simp [count,tally]
    rw [count,tally]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    simp only [hm (i+1) (by omega)]
    split
    · exact ih _ (by omega) (by omega)
    · rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224342.main) := by
  rintro ⟨a,b,ha,hb,hab,hba⟩
  have hmono : Monotone a := by
    rw [← hba]
    exact monotone_nat_of_le_succ fun i => count_step (Set.range b) ⟨0,hb 0⟩ (i+1)
  have : a 5 = 25 := ha 5
  have hparts (v : ℕ) (hv : v ≤ 16) : v ∈ Set.range a ↔ v ∈ parts := by
    refine ⟨?_, fun hh => ?_⟩
    · rintro ⟨j,rfl⟩
      have hj : j < 6 := by
        by_contra
        have := hmono (show 5 ≤ j by omega)
        omega
      rw [ha ⟨j,hj⟩]
      exact (by decide +kernel : ∀ i : Fin 6, tableA i ∈ parts) ⟨j,hj⟩
    · obtain ⟨j,hj⟩ := (by decide +kernel : ∀ v : Fin 17, v.val ∈ parts → ∃ j : Fin 6, tableA j = v.val) ⟨v,by omega⟩ hh
      exact ⟨j,(ha j).trans hj⟩
  have := (count_agrees _ hparts 16 le_rfl).symm.trans ((congrFun hab 15).trans (hb 15))
  revert this
  decide +kernel
