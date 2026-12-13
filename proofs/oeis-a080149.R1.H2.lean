import OMAReductions.R_oeis_a080149_R1
import Mathlib

/-!
# oeis-a080149.R1.H2: X^2 + 1 and X^2 + 3 are admissible

Both are monic of degree 2 with no integer root, hence irreducible over the integers
(`Monic.irreducible_iff_roots_eq_zero_of_degree_le_three`). No prime divides both values at
n = 0 unless p = 3, and n = 1 handles p = 3.
-/

namespace A080149F

open Polynomial

lemma part (c : ℤ) (hc : 0 < c) : 1 ≤ (X ^ 2 + C c : ℤ[X]).degree ∧
    Irreducible (X ^ 2 + C c : ℤ[X]) ∧ 0 < (X ^ 2 + C c : ℤ[X]).leadingCoeff := by
  have hm : (X ^ 2 + C c : ℤ[X]).Monic := monic_X_pow_add_C c two_ne_zero
  have hd : (X ^ 2 + C c : ℤ[X]).natDegree = 2 := natDegree_X_pow_add_C
  refine ⟨?_, ?_, ?_⟩
  · rw [degree_X_pow_add_C (by norm_num) c]
    exact_mod_cast (by norm_num : (1 : ℕ) ≤ 2)
  · rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    rw [mem_roots hm.ne_zero, IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hx
    nlinarith [sq_nonneg x]
  · rw [hm.leadingCoeff]; norm_num

end A080149F

open Polynomial in
theorem OMA.solution : OMA.R_oeis_a080149_R1.H2 := by
  have e1 : (X ^ 2 + 1 : ℤ[X]) = X ^ 2 + C 1 := by simp
  have e3 : (X ^ 2 + 3 : ℤ[X]) = X ^ 2 + C 3 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact A080149F.part 1 (by norm_num)
  · rw [e3]; exact A080149F.part 3 (by norm_num)
  · intro p hp
    by_cases h3 : p = 3
    · subst h3
      refine ⟨1, ?_, ?_⟩ <;> norm_num
    · refine ⟨0, ?_, ?_⟩
      · intro h
        have : (p : ℤ) ∣ 1 := by simpa using h
        have h' : p ∣ 1 := by exact_mod_cast this
        exact hp.one_lt.ne' (Nat.dvd_one.mp h')
      · intro h
        have : (p : ℤ) ∣ 3 := by simpa using h
        have h' : p ∣ 3 := by exact_mod_cast this
        exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h')
