import OMAStatements.S_oeis_a203530

theorem v (n k : ℕ) (h : Nat.count (fun k => 1 < k ∧ ¬ Nat.Prime k) n = k := by decide)
    (hp : 1 < n ∧ ¬ Nat.Prime n := by norm_num) : OMA.S_oeis_a203530.c k = n :=
  h ▸ Nat.nth_count hp

open OMA.S_oeis_a203530 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203530.main) := fun H => by
  have h := H 4 (by norm_num)
  norm_num [a, sf, Finset.prod_range_succ, Nat.factorial, v 4 0, v 6 1, v 8 2, v 9 3] at h
