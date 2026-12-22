import OMAReductions.R_OeisA945_every_prime_occurs_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA945_every_prime_occurs_R1_H2_R1.H1 := by
  intro hyp p hp h7
  by_cases hs : p = 13 ∨ p = 43 ∨ p = 53
  · rcases hs with rfl | rfl | rfl
    · exact ⟨5, by norm_num, OeisA945.a_5⟩
    · exact ⟨4, by norm_num, OeisA945.a_4⟩
    · exact ⟨6, by norm_num, OeisA945.a_6⟩
  · have h2 : ¬ 2 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    have h3 : ¬ 3 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    have h11 : 11 ≤ p := by
      by_contra hlt
      interval_cases p <;> simp_all <;> omega
    obtain ⟨m, hm7, hm⟩ := hyp p hp h11 (by omega) (by omega) (by omega) (by omega)
    exact ⟨m + 1, by omega, hm⟩
