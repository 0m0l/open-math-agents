import OMAStatements.S_arxiv_2310_02413
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02413.main := by
  intro r hr s hs hdeg
  have hr0 : r ≠ 0 := by omega
  obtain ⟨x0, hx0⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.1 hdeg)
  have hx0' : s.IsRoot x0 := hx0
  set q : ℂ[X] := X - C x0 with hq
  have hqp : Prime q := prime_X_sub_C x0
  have hqs : q ∣ s := dvd_iff_isRoot.2 hx0'
  set P : Ideal ℂ[X] := Ideal.span {q} with hP
  have hPp : P.IsPrime := (Ideal.span_singleton_prime hqp.ne_zero).2 hqp
  have hmon : ((X : (ℂ[X])[X]) ^ r - C s).Monic := monic_X_pow_sub_C s hr0
  have hnd : ((X : (ℂ[X])[X]) ^ r - C s).natDegree = r := natDegree_X_pow_sub_C
  apply IsEisensteinAt.irreducible (𝓟 := P) _ hPp hmon.isPrimitive (by omega)
  apply hmon.isEisensteinAt_of_mem_of_notMem hPp.ne_top
  · intro n hn
    rw [hnd] at hn
    rw [coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [if_neg hr0.symm, zero_sub]
      exact P.neg_mem_iff.2 (Ideal.mem_span_singleton.2 hqs)
    · simp only [if_neg (by omega : n ≠ r), if_neg (by omega : n ≠ 0), sub_zero]
      exact P.zero_mem
  · rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hr0.symm, if_pos rfl, zero_sub, (P ^ 2).neg_mem_iff,
      hP, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have hsq : Squarefree s := hs.squarefree
    have := hsq q (by rw [← pow_two]; exact h)
    exact hqp.not_isUnit this
