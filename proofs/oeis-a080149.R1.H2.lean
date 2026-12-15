import OMAReductions.R_oeis_a080149_R1

/-! Verify the polynomial and local divisibility hypotheses for the pair of quadratics. -/

open Polynomial

private lemma positive_quadratic (c : ℤ) (hc : 0 < c) :
    1 ≤ (X ^ 2 + C c : ℤ[X]).degree ∧ Irreducible (X ^ 2 + C c : ℤ[X]) ∧
      0 < (X ^ 2 + C c : ℤ[X]).leadingCoeff := by
  have hm : (X ^ 2 + C c : ℤ[X]).Monic := monic_X_pow_add_C c (by decide)
  have hd : (X ^ 2 + C c : ℤ[X]).natDegree = 2 := natDegree_X_pow_add_C
  refine ⟨?_, (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 ?_, ?_⟩
  · rw [degree_X_pow_add_C (by decide : 0 < 2) c]
    decide
  · apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hz := isRoot_of_mem_roots hx
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hz
    nlinarith [sq_nonneg x]
  · rw [hm.leadingCoeff]
    decide

theorem OMA.solution : OMA.R_oeis_a080149_R1.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using positive_quadratic 1 (by decide)
  · simpa using positive_quadratic 3 (by decide)
  · intro p hp
    by_cases he : p = 3
    · subst p
      refine ⟨1, ?_, ?_⟩ <;> norm_num
    · have h1 : ¬ p ∣ 1 := by simpa only [Nat.dvd_one] using hp.ne_one
      have h3 : ¬ p ∣ 3 := by
        intro h
        rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h with h | h
        · exact hp.ne_one h
        · exact he h
      have hz1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by exact_mod_cast h1
      have hz3 : ¬ (p : ℤ) ∣ (3 : ℤ) := by exact_mod_cast h3
      exact ⟨0, by simpa using hz1, by simpa using hz3⟩
