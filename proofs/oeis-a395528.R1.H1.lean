import OMAReductions.R_oeis_a395528_R1

-- Step oeis-a395528.R1.H1: hypothesis H1 of reduction oeis-a395528.R1

/-! For n >= 1, ceil(sqrt n) = Nat.sqrt (n - 1) + 1 (Nat.ceil_eq_iff with s*s <= n-1 < (s+1)^2), then rewrite the bound. -/

theorem OMA.solution : OMA.R_oeis_a395528_R1.H1 := by
  intro h n hn
  have hc : ⌈Real.sqrt n⌉₊ = Nat.sqrt (n - 1) + 1 := by
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
    have h1 := Nat.sqrt_le (n - 1)
    have h2 := Nat.lt_succ_sqrt (n - 1)
    set s := Nat.sqrt (n - 1)
    have a : s * s < n := by omega
    have b : n ≤ (s + 1) * (s + 1) := by
      have : n - 1 < (s + 1) * (s + 1) := h2
      omega
    have c : (s : ℝ) * s < n := by exact_mod_cast a
    have d : (n : ℝ) ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast b
    constructor
    · rw [Real.lt_sqrt (by positivity)]
      nlinarith
    · push_cast
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
  rw [hc]
  exact h n hn

