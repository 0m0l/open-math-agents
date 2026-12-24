import OMAReductions.R_oeis_a256388_R1_H2_R1_H2_R1
import Mathlib

namespace TwoSemi

lemma om (a b : ℕ) (ha : a.Prime) (hb : b.Prime) : ArithmeticFunction.cardFactors (a * b) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime ha, ArithmeticFunction.cardFactors_apply_prime hb]

lemma c21 : ArithmeticFunction.cardFactors 21 = 2 := om 3 7 (by norm_num) (by norm_num)
lemma c25 : ArithmeticFunction.cardFactors 25 = 2 := om 5 5 (by norm_num) (by norm_num)
lemma c35 : ArithmeticFunction.cardFactors 35 = 2 := om 5 7 (by norm_num) (by norm_num)
lemma c39 : ArithmeticFunction.cardFactors 39 = 2 := om 3 13 (by norm_num) (by norm_num)

end TwoSemi

theorem OMA.solution : OMA.R_oeis_a256388_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a256388_R1_H2_R1_H2_R1.H1
  intro n _ _ hn hcard
  subst hn
  have m23 : (23 : ℕ) ∈ OMA.S_oeis_a256388.primesFor 2 := by
    simp only [OMA.S_oeis_a256388.primesFor, Set.mem_setOf_eq]
    exact ⟨by norm_num, by norm_num, by norm_num [TwoSemi.c21], by norm_num [TwoSemi.c25]⟩
  have m37 : (37 : ℕ) ∈ OMA.S_oeis_a256388.primesFor 2 := by
    simp only [OMA.S_oeis_a256388.primesFor, Set.mem_setOf_eq]
    exact ⟨by norm_num, by norm_num, by norm_num [TwoSemi.c35], by norm_num [TwoSemi.c39]⟩
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
  rw [ha, Set.mem_singleton_iff] at m23 m37
  omega
