import OMAStatements.S_mo_355411

/-!
Count on the original interval. For each nonzero multiple x of p, the
Möbius sum over divisors of gcd(P, x) detects whether x has a smaller
prime factor. After interchanging the sums we count multiples of p*d
directly, since p is coprime to every divisor d of P.

Question: https://mathoverflow.net/questions/355411
Earlier proof by @Solfanbtc: https://github.com/lefttosolve2/open-math-agents/pull/44508
-/

open Finset ArithmeticFunction OMA.S_mo_355411

theorem OMA.solution : type_of% @OMA.S_mo_355411.main := by
  intro M p hp
  let P := primeProduct p
  have hP : P ≠ 0 :=
    prod_ne_zero_iff.mpr fun q hq => (mem_filter.mp hq).2.ne_zero
  have cop : p.Coprime P :=
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      Nat.coprime_of_lt_prime (mem_filter.mp hq).2.ne_zero
        (mem_range.mp (mem_filter.mp hq).1) hp
  have avoid (x : ℕ) : (∀ q ∈ smallerPrimes p, ¬ q ∣ x) ↔ P.Coprime x := by
    simp only [P, primeProduct, Nat.coprime_prod_left_iff]
    exact forall₂_congr fun q hq => (mem_filter.mp hq).2.coprime_iff_not_dvd.symm
  have indicator (x : ℕ) : ((if P.Coprime x then 1 else 0 : ℕ) : ℤ) =
      ∑ d ∈ P.divisors, if d ∣ x then moebius d else 0 := by
    have h : P.divisors.filter (· ∣ x) = (P.gcd x).divisors := by
      ext d
      simp [Nat.mem_divisors, hP, Nat.gcd_ne_zero_left hP, Nat.dvd_gcd_iff]
    rw [← sum_filter, h, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    simp [Nat.Coprime]
  simp_rw [count, avoid, ← and_assoc]
  rw [← filter_filter, card_filter, Nat.cast_sum]
  simp_rw [indicator]
  rw [sum_comm, closedForm]
  refine sum_congr rfl fun d hd => ?_
  have h := cop.of_dvd_right (Nat.dvd_of_mem_divisors hd)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, ← Nat.card_multiples']
  congr 3
  ext x
  simp only [mem_filter, ← h.lcm_eq_mul, Nat.lcm_dvd_iff, and_assoc]
