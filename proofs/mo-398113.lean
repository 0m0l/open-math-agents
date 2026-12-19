import OMAStatements.S_mo_398113
import Mathlib

/-! The top four coefficients and the root set of an explicit degree 91 polynomial contradict the claimed coprimality. -/
open Polynomial in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398113.main) := by
  have d (r : ℚ) (n k : ℕ) (hk : k ≤ n) :
      (((X + C r) ^ n : ℚ[X]).reverse).coeff k = r ^ k * (n.choose k : ℚ) := by
    have hdeg : ((X + C r) ^ n : ℚ[X]).natDegree = n := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    rw [coeff_reverse, hdeg, revAt_le hk, coeff_X_add_C_pow, Nat.sub_sub_self hk, Nat.choose_symm hk]
  let e : ℚ[X] := (X + C (-14)) ^ 20
  let g : ℚ[X] := (X + C 13) ^ 25
  let i : ℚ[X] := (X + C (-1)) ^ 45
  let l : ℚ[X] := X * (e * (g * i))
  have m : e.Monic := (monic_X_add_C _).pow _
  have o : g.Monic := (monic_X_add_C _).pow _
  have s : i.Monic := (monic_X_add_C _).pow _
  have t : (e * (g * i)).Monic :=
    m.mul (o.mul s)
  have w : (e * (g * i)).natDegree = 90 := by
    rw [m.natDegree_mul (o.mul s),
      o.natDegree_mul s]
    unfold e g i
    rw [natDegree_pow, natDegree_pow, natDegree_pow, natDegree_X_add_C, natDegree_X_add_C,
      natDegree_X_add_C]
  have y : l.natDegree = 91 := by
    unfold l
    rw [natDegree_X_mul t.ne_zero, w]
  have z : l ≠ 0 := by
    intro h
    have := y
    rw [h] at this
    simp at this
  have A (k : ℕ) (hk : k ≤ 91) :
      l.coeff (91 - k) = (e.reverse * (g.reverse * i.reverse)).coeff k := by
    have h1 : l.reverse = e.reverse * (g.reverse * i.reverse) := by
      unfold l
      rw [reverse_X_mul, reverse_mul_of_domain, reverse_mul_of_domain]
    rw [← h1, coeff_reverse, y, revAt_le hk]
  have B : e.reverse.coeff 0 = 1 ∧ e.reverse.coeff 1 = -280 ∧
      e.reverse.coeff 2 = 37240 ∧ e.reverse.coeff 3 = -3128160 := by
    unfold e
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [d _ _ _ (by norm_num)] <;> norm_num [Nat.choose]
  have D : g.reverse.coeff 0 = 1 ∧ g.reverse.coeff 1 = 325 ∧
      g.reverse.coeff 2 = 50700 ∧ g.reverse.coeff 3 = 5053100 := by
    unfold g
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [d _ _ _ (by norm_num)] <;> norm_num [Nat.choose]
  have E : i.reverse.coeff 0 = 1 ∧ i.reverse.coeff 1 = -45 ∧
      i.reverse.coeff 2 = 990 ∧ i.reverse.coeff 3 = -14190 := by
    unfold i
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [d _ _ _ (by norm_num)] <;> norm_num [Nat.choose]
  have F : (g.reverse * i.reverse).coeff 0 = 1 ∧
      (g.reverse * i.reverse).coeff 1 = 280 ∧
      (g.reverse * i.reverse).coeff 2 = 37065 ∧
      (g.reverse * i.reverse).coeff 3 = 3079160 := by
    obtain ⟨b0, b1, b2, b3⟩ := D
    obtain ⟨c0, c1, c2, c3⟩ := E
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
        Nat.reduceSub, Nat.sub_zero, zero_add, b0, b1, b2, b3, c0, c1, c2, c3]
      norm_num
  have G : (e.reverse * (g.reverse * i.reverse)).coeff 0 = 1 ∧
      (e.reverse * (g.reverse * i.reverse)).coeff 1 = 0 ∧
      (e.reverse * (g.reverse * i.reverse)).coeff 2 = -4095 ∧
      (e.reverse * (g.reverse * i.reverse)).coeff 3 = 0 := by
    obtain ⟨b0, b1, b2, b3⟩ := B
    obtain ⟨c0, c1, c2, c3⟩ := F
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
        Nat.reduceSub, Nat.sub_zero, zero_add, b0, b1, b2, b3, c0, c1, c2, c3]
      norm_num
  have H : l.coeff 91 = 1 ∧ l.coeff 90 = 0 ∧ l.coeff 89 = -4095 ∧
      l.coeff 88 = 0 := by
    obtain ⟨c0, c1, c2, c3⟩ := G
    exact ⟨by simpa [c0] using A 0 (by norm_num),
      by simpa [c1] using A 1 (by norm_num),
      by simpa [c2] using A 2 (by norm_num),
      by simpa [c3] using A 3 (by norm_num)⟩
  have I (p q : ℚ[X]) (r : ℚ) (hp : p.eval r = 0) (hq : q.eval r = 0) :
      ¬ IsCoprime p q := by
    rintro ⟨u, v, huv⟩
    have h := congrArg (eval r) huv
    simp [hp, hq] at h
  have J : l.eval 0 = 0 := by
    unfold l
    simp
  have K : l.eval 1 = 0 := by
    unfold l i
    simp
  have L : (derivative^[90] l).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    simp [H.2.1]
  have M : (derivative^[88] l).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    simp [H.2.2.2]
  have N : Nat.descFactorial 91 89 = 4095 * Nat.descFactorial 89 89 := by
    decide +kernel
  have O : (derivative^[89] l).eval 1 = 0 := by
    have hd : (derivative^[89] l).natDegree < 3 := by
      have := natDegree_iterate_derivative l 89
      rw [y] at this
      omega
    obtain ⟨t91, t90, t89, -⟩ := H
    have key : (Nat.descFactorial 91 89 : ℚ) = 4095 * (Nat.descFactorial 89 89 : ℚ) := by
      exact_mod_cast N
    rw [eval_eq_sum_range' hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_iterate_derivative, zero_add,
      Nat.reduceAdd, t91, t90, t89, one_pow, mul_one, nsmul_eq_mul]
    linarith [key]

  intro h
  refine h ℚ l 4 (by norm_num) (by rw [y]; norm_num) ?_ ?_
  · intro j hj1 hj4
    rw [y]
    interval_cases j
    · exact I _ _ 0 J L
    · exact I _ _ 1 K O
    · exact I _ _ 0 J M
  · have hcard : ({0, 14, -13, 1} : Set (AlgebraicClosure ℚ)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
      · norm_num
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        norm_num
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        norm_num
    convert hcard using 2
    ext x
    rw [mem_rootSet_of_ne z]
    unfold l e g i
    simp [add_eq_zero_iff_eq_neg]
