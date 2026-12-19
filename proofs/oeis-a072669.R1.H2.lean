import OMAReductions.R_oeis_a072669_R1
import Mathlib

/-! Twin primes are consecutive: `n + 1` is even and larger than 2, so not prime, and
`Nat.nth_count` places `n` and `n + 2` at adjacent indices. -/

theorem OMA.solution : OMA.R_oeis_a072669_R1.H2 := by
  intro n hn hn2
  have hn1 : ¬ (n + 1).Prime := by
    intro h
    have h2 := hn.two_le
    rcases hn.eq_two_or_odd with e | e
    · subst e
      exact absurd hn2 (by norm_num)
    · rcases h.eq_two_or_odd with f | f <;> omega
  refine ⟨Nat.count Nat.Prime n, Nat.nth_count hn, ?_⟩
  have hc : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime n + 1 := by
    rw [Nat.count_succ, Nat.count_succ, if_pos hn, if_neg hn1]
  rw [← hc]
  exact Nat.nth_count hn2
