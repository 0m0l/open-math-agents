import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H2_R2

/-!
# Unitary Divisor Product Supplies Missing Copies of Odd Prime `q`

For any unitary perfect number `n` and odd prime `q`, taking the `q`-adic
valuation of `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` gives
`∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q = n.factorization q`.
Since `q ∤ 1 + q ^ n.factorization q` whenever `0 < n.factorization q`, if
`(1 + 2 ^ n.factorization 2).factorization q < n.factorization q`, there must
exist some odd prime `p ≠ q` in `n.primeFactors` with `q ∣ 1 + p ^ n.factorization p`.
-/

-- Credit: @longvvy

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H2_R2.H1 := by
  intro n q hn hq hq2 hlt
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R6_H3_R3.prod_unitary_eq_two_mul hn
  have hq_not_dvd_2 : ¬ q ∣ 2 := fun hd =>
    hq2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hq.ne_one)
  have hsum_eq :
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q = n.factorization q := by
    have hfac := congrArg (fun m => m.factorization q) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_2, zero_add] at hfac
    exact hfac
  by_contra hnone
  push_neg at hnone
  have hterm_le : ∀ p ∈ n.primeFactors,
      (1 + p ^ n.factorization p).factorization q ≤
        if p = 2 then (1 + 2 ^ n.factorization 2).factorization q else 0 := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      simp
    · rw [if_neg hp2]
      by_cases hpq : p = q
      · subst hpq
        have hqpos : 0 < n.factorization p := by omega
        have hqdvd : p ∣ p ^ n.factorization p := dvd_pow_self p hqpos.ne'
        have hqnot : ¬ p ∣ 1 + p ^ n.factorization p := by
          intro hdiv
          exact hq.not_dvd_one ((Nat.dvd_add_left hqdvd).mp hdiv)
        rw [Nat.factorization_eq_zero_of_not_dvd hqnot]
      · have hnot : ¬ q ∣ 1 + p ^ n.factorization p := hnone p hp hp2 hpq
        rw [Nat.factorization_eq_zero_of_not_dvd hnot]
  have hsum_le :
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q ≤
        (1 + 2 ^ n.factorization 2).factorization q := by
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  omega
