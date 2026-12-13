import OMAReductions.R_oeis_a324245_R1

-- Step oeis-a324245.R1.H1: hypothesis H1 of reduction oeis-a324245.R1
-- Credit: @bobcy2015
-- H1 := let s := fun m : ℕ => if m % 4 = 3 then (3*m+1)/2     else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4   ∀ n k : ℕ, s^[k] (2*n+1) = 2*a^[k] n+1

open OMA.S_oeis_a324245

lemma one_step (n : ℕ) :
    (let s := fun m : ℕ => if m % 4 = 3 then (3 * m + 1) / 2
      else if m % 8 = 1 then (3 * m + 1) / 4 else (m - 1) / 4
     s (2 * n + 1)) = 2 * a n + 1 := by
  dsimp only
  unfold a
  split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a324245_R1.H1 := by
  unfold OMA.R_oeis_a324245_R1.H1
  dsimp only
  intro n k
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact one_step (a^[k] n)

