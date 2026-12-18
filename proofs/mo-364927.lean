import OMAStatements.S_mo_364927
import Mathlib

/-!
The absolute norm of a principal ideal is the absolute value of the field norm of a generator.
If the principal ideal is prime and nonzero it is itself the required prime. Conversely, if a
nonzero prime `P` contains `a` then `P` divides the principal ideal, say `(a) = P Q`; comparing
absolute norms gives that `Q` has norm one, so `Q` is the unit ideal and `(a) = P` is prime.
The zero element generates the zero ideal, which is prime in a domain.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  constructor
  · intro hprime
    by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr ⟨Ideal.span {a}, hprime, ?_, Ideal.mem_span_singleton_self a,
        (Ideal.absNorm_span_singleton a).symm⟩
      rwa [Ne, Ideal.span_singleton_eq_bot]
  · rintro (rfl | ⟨P, hP, hP0, haP, hnorm⟩)
    · rw [Ideal.span_singleton_eq_bot.2 rfl]
      exact Ideal.isPrime_bot
    · have hle : Ideal.span {a} ≤ P := Ideal.span_le.2 (Set.singleton_subset_iff.2 haP)
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 hle
      have h1 : Ideal.absNorm P * Ideal.absNorm Q = Ideal.absNorm P := by
        rw [← map_mul, ← hQ, Ideal.absNorm_span_singleton, hnorm]
      have hP0' : Ideal.absNorm P ≠ 0 := fun h => hP0 (Ideal.absNorm_eq_zero_iff.1 h)
      have hQ1 : Ideal.absNorm Q = 1 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hP0') (h1.trans (mul_one _).symm)
      rw [Ideal.absNorm_eq_one_iff] at hQ1
      rw [hQ, hQ1, Ideal.mul_top]
      exact hP
