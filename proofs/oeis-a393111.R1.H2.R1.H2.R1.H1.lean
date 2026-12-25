import OMAReductions.R_oeis_a393111_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. The divisibility-minimal exponents at least five are primes and 6, 8, 9.
theorem OMA.solution : OMA.R_oeis_a393111_R1_H2_R1_H2_R1.H1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hp : Nat.Prime k
    · exact ⟨k, dvd_refl k, hk, Or.inl hp⟩
    obtain ⟨a, b, ha, hb, e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ k)).mp hp
    by_cases h : 5 ≤ a
    · obtain ⟨d, hd, h5, ht⟩ := ih a ha h
      exact ⟨d, hd.trans (e ▸ dvd_mul_right a b), h5, ht⟩
    by_cases h' : 5 ≤ b
    · obtain ⟨d, hd, h5, ht⟩ := ih b hb h'
      exact ⟨d, hd.trans (e ▸ dvd_mul_left b a), h5, ht⟩
    subst k
    have ha2 : 2 ≤ a := by by_contra! h2; interval_cases a <;> simp_all
    have hb2 : 2 ≤ b := by by_contra! h2; interval_cases b <;> simp_all
    interval_cases a <;> interval_cases b <;>
      first | contradiction | exact ⟨6, by decide⟩ | exact ⟨8, by decide⟩ | exact ⟨9, by decide⟩
