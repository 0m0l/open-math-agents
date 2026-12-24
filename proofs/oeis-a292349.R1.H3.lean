import OMAReductions.R_oeis_a292349_R1

open Finset

private theorem block (r s : ℕ) (hr : r < 4) (hs : s < 6) :
    ((range 12).filter (fun i => i%4 ≠ r ∧ i%6 ≠ s)).card ≤ 8 := by
  interval_cases r <;> interval_cases s <;> decide

theorem OMA.solution : OMA.R_oeis_a292349_R1.H3 := by
  intro L r s hr hs
  let count (n : ℕ) := ((range n).filter (fun i => i%4 ≠ r ∧ i%6 ≠ s)).card
  have full (m : ℕ) : count (12*m) ≤ 8*m := by
    induction m with
    | zero => simp [count]
    | succ m ih =>
      have add : count (12*(m+1)) = count (12*m) + count 12 := by
        unfold count
        rw [Nat.mul_succ, card_filter, sum_range_add, card_filter, card_filter]
        congr 1
        apply sum_congr rfl
        intro i _
        have e4 : (12*m+i)%4 = i%4 := by omega
        have e6 : (12*m+i)%6 = i%6 := by omega
        rw [e4,e6]
      rw [add,Nat.mul_succ]
      exact Nat.add_le_add ih (block r s hr hs)
  have tail : count L ≤ count (12*(L/12)) + L%12 := by
    have split : count (12*(L/12)+L%12) ≤ count (12*(L/12)) + L%12 := by
      unfold count
      rw [card_filter, sum_range_add, card_filter]
      apply Nat.add_le_add_left
      exact (sum_le_sum (g := fun _ => (1:ℕ)) (fun _ _ => by split <;> decide)).trans
        (by simp)
    rwa [show 12*(L/12)+L%12 = L by omega] at split
  change 3 * count L ≤ 2*L + 11
  have := full (L/12)
  omega
