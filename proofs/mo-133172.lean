import OMAStatements.S_mo_133172
/- Source: https://mathoverflow.net/questions/133172
Credit: @Kay0k1
Temperley-Lieb A-infinity principal graph: the positive dimension recurrence forces graph parameter at least two, hence index at least four. No classification beyond this graph.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133172.main := by
  intro d v pos recu
  suffices 2 ≤ d by nlinarith
  by_contra! hd
  have drop (n : ℕ) : v (n+2) - v (n+1) < v (n+1) - v n := by
    nlinarith [recu n, mul_pos (sub_pos.mpr hd) (pos (n+1))]
  have mono := antitone_nat_of_succ_le (f := fun n => v (n+1) - v n) (fun n => (drop n).le)
  have inc (n : ℕ) : v n ≤ v (n+1) := by
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_gt (v n / (v n - v (n+1)))
    have bound (j : ℕ) : v (n+j) ≤ v n - j * (v n - v (n+1)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj : v (n+j+1) - v (n+j) ≤ v (n+1) - v n := mono (Nat.le_add_right n j)
        rw [Nat.add_succ]
        push_cast
        nlinarith
    nlinarith [bound k, pos (n+k), (div_lt_iff₀ (sub_pos.mpr h)).mp hk]
  have m := monotone_nat_of_le_succ inc
  obtain ⟨k,hk⟩ := exists_nat_gt ((v 1 - v 0) / ((2-d)*v 0))
  have b (j : ℕ) : v (j+1) - v j ≤ v 1 - v 0 - j * ((2-d)*v 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      nlinarith [recu j, mul_le_mul_of_nonneg_left (m (Nat.zero_le (j+1))) (sub_pos.mpr hd).le]
  linarith [b k, inc k, (div_lt_iff₀ (mul_pos (sub_pos.mpr hd) (pos 0))).mp hk]
