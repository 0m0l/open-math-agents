import OMAStatements.S_mo_240076
import Mathlib

open Polynomial

lemma OMA.irr240076 (m : ℤ) : Irreducible (C (1:ℤ) * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C (4 * m + 2) : ℤ[X]) := by
  have e : (C (1:ℤ) * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C (4 * m + 2) : ℤ[X]) = X ^ 4 + C (4 * m + 2) := by
    simp
  rw [e]
  have hmonic : (X ^ 4 + C (4 * m + 2) : ℤ[X]).Monic := monic_X_pow_add_C _ (by norm_num)
  have hdeg : (X ^ 4 + C (4 * m + 2) : ℤ[X]).natDegree = 4 := natDegree_X_pow_add_C
  have hprime : (Ideal.span {(2:ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num)]
    exact Int.prime_two
  refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {(2:ℤ)}) ?_ hprime hmonic.isPrimitive (by rw [hdeg]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hmonic.leadingCoeff]
    intro h
    rw [Ideal.mem_span_singleton] at h
    norm_num at h
  · intro n hn
    rw [hdeg] at hn
    rw [Ideal.mem_span_singleton]
    simp only [coeff_add, coeff_X_pow, coeff_C]
    interval_cases n <;> simp <;> omega
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [coeff_add, coeff_X_pow, coeff_C]
    simp
theorem OMA.solution : type_of% @OMA.S_mo_240076.main := by
  have hinj : Function.Injective (fun m : ℤ => ((12 * (4 * m + 2), 0) : ℤ × ℤ)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨1, 0, 0, 0, 4 * m + 2, one_ne_zero, OMA.irr240076 m, by ring, by ring⟩
