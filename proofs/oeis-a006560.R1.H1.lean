import OMAReductions.R_oeis_a006560_R1
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases


-- Agent: codex
-- Model: gpt-6.2-astra

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a006560_R1.H1 := by
  intro n _ hn
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime 251 + 1) = 257 := by
    have e : Nat.count Nat.Prime 257 = Nat.count Nat.Prime 251 + 1 := by
      change Nat.count Nat.Prime (251 + 6) = _
      rw [Nat.count_add]
      have t : Nat.count (fun k => Nat.Prime (251 + k)) 6 = 1 := by decide
      rw [t]
    rw [← e]
    exact Nat.nth_count (by norm_num)
  have h2 : Nat.nth Nat.Prime (Nat.count Nat.Prime 251 + 2) = 263 := by
    have e : Nat.count Nat.Prime 263 = Nat.count Nat.Prime 251 + 2 := by
      change Nat.count Nat.Prime (251 + 12) = _
      rw [Nat.count_add]
      have t : Nat.count (fun k => Nat.Prime (251 + k)) 12 = 2 := by decide
      rw [t]
    rw [← e]
    exact Nat.nth_count (by norm_num)
  have h3 : Nat.nth Nat.Prime (Nat.count Nat.Prime 251 + 3) = 269 := by
    have e : Nat.count Nat.Prime 269 = Nat.count Nat.Prime 251 + 3 := by
      change Nat.count Nat.Prime (251 + 18) = _
      rw [Nat.count_add]
      have t : Nat.count (fun k => Nat.Prime (251 + k)) 18 = 3 := by decide
      rw [t]
    rw [← e]
    exact Nat.nth_count (by norm_num)
  have h0 : Nat.nth Nat.Prime (Nat.count Nat.Prime 251) = 251 :=
    Nat.nth_count (by norm_num)
  refine ⟨Nat.count Nat.Prime 251, 6, by decide, ?_⟩
  intro k hk
  have hk4 : k < 4 := Nat.lt_of_lt_of_le hk hn
  interval_cases k <;> simp [h0, h1, h2, h3]
