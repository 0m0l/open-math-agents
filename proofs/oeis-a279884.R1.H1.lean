import OMAReductions.R_oeis_a279884_R1

/-! For even `n ≥ 4`, `n - 1` is odd, so `f n = (n-1)^(n+1) + 1` is even and larger than 2. -/

theorem OMA.solution : OMA.R_oeis_a279884_R1.H1 := by
  intro n h4 he hp
  have ho : Odd ((n - 1) ^ (n + 1)) := (Nat.Even.sub_odd (by omega) he odd_one).pow
  have := (Nat.pow_le_pow_left (show 3 ≤ n - 1 by omega) 2).trans
    (Nat.pow_le_pow_right (show 0 < n - 1 by omega) (show 2 ≤ n + 1 by omega))
  have := hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.1 ho.add_one)
  unfold OMA.S_oeis_a279884.f at this
  omega
