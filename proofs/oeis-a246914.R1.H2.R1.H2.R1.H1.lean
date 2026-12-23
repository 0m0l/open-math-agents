import OMAReductions.R_oeis_a246914_R1_H2_R1_H2_R1

-- A246914, reduction #154334. The sibling reduction oeis-a246914.R1.H2.R1.H1.R2
-- (desk note #558969) also uses the geometric-series bound for the divisor sum.
-- Here k is at least seven, so only the prime three needs an exceptional factor.
open Finset ArithmeticFunction

private theorem four_factor_bound {n : ℕ} (ho : Odd n) (hc : n.primeFactors.card ≤ 4) :
    (sigma 1 n : ℚ) ≤ 3 * n := by
  let w (q : ℕ) : ℚ := if q = 3 then 6/5 else 1
  have factor (q : ℕ) (hq : q ∈ n.primeFactors) (a : ℕ) :
      (∑ j ∈ range (a+1), (q : ℚ)^j) ≤ (5/4 * w q) * (q : ℚ)^a := by
    have hp := (Nat.prime_of_mem_primeFactors hq).two_le
    obtain ⟨s, hs⟩ := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hq)
    have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    have ratio : (q : ℚ) / (q-1) ≤ 5/4 * w q := by
      by_cases h : q = 3
      · rw [h]
        norm_num [w]
      · have h5 : (5 : ℚ) ≤ q := by exact_mod_cast (show 5 ≤ q by omega)
        simp only [w, if_neg h, mul_one]
        apply (div_le_iff₀ (sub_pos.mpr hq')).2
        linarith
    calc
      _ ≤ (q : ℚ)^(a+1) / (q-1) := by
        apply (le_div_iff₀ (sub_pos.mpr hq')).2
        rw [geom_sum_mul]
        linarith
      _ = ((q : ℚ) / (q-1)) * (q : ℚ)^a := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ratio (by positivity)
  have hw : (∏ q ∈ n.primeFactors, w q) ≤ 6/5 := by
    simp only [w, prod_ite_eq']
    split <;> norm_num
  have hpow : (∏ q ∈ n.primeFactors, (q : ℚ)^n.factorization q) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ho.pos.ne').symm
  calc
    _ = ∏ q ∈ n.primeFactors, ∑ j ∈ range (n.factorization q + 1), (q : ℚ)^j := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ho.pos.ne']
      push_cast
      simp
    _ ≤ ∏ q ∈ n.primeFactors, ((5/4) * w q) * (q : ℚ)^n.factorization q :=
      prod_le_prod (fun _ _ => by positivity) (fun q h => factor q h _)
    _ = ((5/4 : ℚ)^n.primeFactors.card * ∏ q ∈ n.primeFactors, w q) * n := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, hpow]
    _ ≤ ((5/4 : ℚ)^4 * (6/5)) * n := by
      gcongr
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H2_R1.H1 := by
  intro p k hp hk hmod hc heq
  have h := four_factor_bound (n := 2*p+1) ⟨p, rfl⟩ hc
  have hb : sigma 1 (2*p+1) ≤ 3*(2*p+1) := by exact_mod_cast h
  have h7 := Nat.mul_le_mul_left p (show 7 ≤ k by omega)
  have := hp.pos
  omega
