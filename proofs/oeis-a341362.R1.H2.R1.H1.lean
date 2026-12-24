import OMAReductions.R_oeis_a341362_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a341362

private def hits : ℕ → ℕ → Bool
  | 0, n => n == 1
  | t+1, n => n == 1 || hits t (collatz n)

private theorem sound (t n : ℕ) (h : hits t n = true) :
    ∃ j : ℕ, Nat.iterate collatz j n = 1 := by
  induction t generalizing n with
  | zero => exact ⟨0, by simpa [hits] using h⟩
  | succ t ih =>
    simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0,h⟩
    · obtain ⟨j,hj⟩ := ih _ h
      exact ⟨j+1,hj⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem checked : (List.range 301).all (fun i => hits 181 (1000+i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a341362_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 301 ∧ n = 1000+i :=
    ⟨n-1000, by omega, by omega⟩
  exact sound 181 _ (List.all_eq_true.mp checked i (List.mem_range.mpr hi'))
