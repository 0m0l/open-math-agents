import OMAReductions.R_oeis_a086920_R1
import Mathlib

open OMA.S_oeis_a086920 in
theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n h1 h2
  have key : ∀ n k : ℕ, 0 < k → (followedByOne k n).Prime → 0 < a n := by
    intro n k hk hp
    have hne : {k : ℕ | 0 < k ∧ (followedByOne k n).Prime}.Nonempty := ⟨k, hk, hp⟩
    exact (Nat.sInf_mem hne).1
  interval_cases n
  · exact key 1 1 (by norm_num) (by norm_num [followedByOne, repeated])
  · exact key 2 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 3 2 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 4 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 5 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 6 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 7 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
