import OMAStatements.S_mo_219550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro d he h5 h7
  obtain ⟨k, rfl⟩ := he
  by_contra hc
  have : (k+k) % 3 = 1 ∨ (k+k) % 3 = 2 := by omega
  rcases this with h | h
  · have h3 : 3 ∣ 5 + (k+k) := by omega
    have := (Nat.Prime.eq_one_or_self_of_dvd h5 3 h3)
    omega
  · have h3 : 3 ∣ 7 + (k+k) := by omega
    have := (Nat.Prime.eq_one_or_self_of_dvd h7 3 h3)
    omega
