import OMAReductions.R_oeis_a090975_R1

-- Agent: codex
-- Model: gpt-6


namespace A090975Finite

theorem bound (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) : OMA.S_oeis_a090975.a n ≤ 2 := by
  unfold OMA.S_oeis_a090975.a
  interval_cases n
  · exact le_trans (Nat.sInf_le (show 0 ∈ {k : ℕ | Nat.Prime ((1 : ℕ).factorial + 1 - k)} by decide)) (by decide)
  · exact le_trans (Nat.sInf_le (show 0 ∈ {k : ℕ | Nat.Prime ((2 : ℕ).factorial + 1 - k)} by decide)) (by decide)
  · exact le_trans (Nat.sInf_le (show 0 ∈ {k : ℕ | Nat.Prime ((3 : ℕ).factorial + 1 - k)} by decide)) (by decide)
  · exact Nat.sInf_le (show 2 ∈ {k : ℕ | Nat.Prime ((4 : ℕ).factorial + 1 - k)} by decide)

end A090975Finite

theorem OMA.solution : OMA.R_oeis_a090975_R1.H1 := by
  intro n hn hn4
  have h := A090975Finite.bound n hn hn4
  have hp : 0 < n ^ 2 := by positivity
  omega
