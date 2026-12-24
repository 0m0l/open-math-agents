import OMAStatements.S_oeis_a350542
import Mathlib

open OMA.S_oeis_a350542

theorem twin_mod (m : ℕ) (hm : 6 < m) (h : Twin m) : m % 30 = 0 ∨ m % 30 = 12 ∨ m % 30 = 18 := by
  obtain ⟨h1, h2⟩ := h
  have e2 : m % 2 = 0 := by
    by_contra hc
    have : 2 ∣ m + 1 := by omega
    have := (Nat.Prime.eq_one_or_self_of_dvd h2 2 this); omega
  have e3 : m % 3 = 0 := by
    by_contra hc
    rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h | h
    · have : 3 ∣ m - 1 := by omega
      have := (Nat.Prime.eq_one_or_self_of_dvd h1 3 this); omega
    · have : 3 ∣ m + 1 := by omega
      have := (Nat.Prime.eq_one_or_self_of_dvd h2 3 this); omega
  have e5 : m % 5 ≠ 1 ∧ m % 5 ≠ 4 := by
    constructor
    · intro h
      have : 5 ∣ m - 1 := by omega
      have := (Nat.Prime.eq_one_or_self_of_dvd h1 5 this); omega
    · intro h
      have : 5 ∣ m + 1 := by omega
      have := (Nat.Prime.eq_one_or_self_of_dvd h2 5 this); omega
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a350542.main := by
  constructor
  · rintro x y z w hx ⟨tx, ty, tz, tw, hxy, hyz, hzw, -, -, -⟩
    have := twin_mod x hx tx
    have := twin_mod y (by omega) ty
    have := twin_mod z (by omega) tz
    have := twin_mod w (by omega) tw
    omega
  · refine ⟨12, 18, 30, 42, by norm_num, ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num,
      ?_, ?_, ?_⟩, by norm_num⟩
    all_goals first
      | (unfold Twin; norm_num; done)
      | (unfold Twin; decide)
