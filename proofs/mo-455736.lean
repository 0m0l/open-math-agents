import OMAStatements.S_mo_455736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp h1 h2
  by_contra hc
  push_neg at hc
  have : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h
  · have h3 : 3 ∣ 2*p+1 := by omega
    have := (Nat.Prime.eq_one_or_self_of_dvd h2 3 h3); omega
  · have h3 : 3 ∣ 2*p-1 := by omega
    have := (Nat.Prime.eq_one_or_self_of_dvd h1 3 h3); omega
