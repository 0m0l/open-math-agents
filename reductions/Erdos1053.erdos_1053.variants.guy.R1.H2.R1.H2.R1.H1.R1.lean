import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1_H2_R1
import Mathlib

/-!
For odd `n` with `σ(n) = k*n`, Chen and Luo's two-adic formula writes
the valuation of `k` as the sum of two terms over odd prime exponents
`e = v_p(n)`: the valuations of `e+1` and the valuations of `p+1` minus
one. Even exponents contribute zero. A uniform bound for each of the
two contributions yields the requested bound on the multiplier.

Chen and Luo, Odd Multiperfect Numbers, Theorems 2.1 and 2.2,
https://doi.org/10.1017/S0004972712000858
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators ArithmeticFunction.sigma

private theorem geometric_sum_positive (p e : ℕ) :
    0 < ∑ i ∈ Finset.range (e+1), p^i := by
  have hlo := Finset.single_le_sum (f := fun i : ℕ => p^i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ e))
  have hlo' : 1 ≤ ∑ i ∈ Finset.range (e+1), p^i := by
    simpa only [pow_zero, Nat.succ_eq_add_one] using hlo
  exact Nat.zero_lt_one.trans_le hlo'

-- The parity computation is also used in Alewawa's parent reduction.
private theorem geometric_sum_mod_two {p : ℕ} (hp : Odd p) (t : ℕ) :
    (∑ i ∈ Finset.range t, p^i)%2 = t%2 := by
  have hpow (i : ℕ) : p^i%2 = 1 := by
    rw [Nat.pow_mod, Nat.odd_iff.mp hp, one_pow]
    decide
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, hpow, ih]
    omega

private theorem geometric_sum_valuation {p : ℕ} (hp : 1 < p) (hodd : Odd p) (e : ℕ) :
    (∑ i ∈ Finset.range (e+1), p^i : ℕ).factorization 2 =
      if Odd e then (e+1).factorization 2 + ((p+1).factorization 2 - 1) else 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := ∑ i ∈ Finset.range (e+1), p^i
  change G.factorization 2 = _
  have hpos : 0 < G := geometric_sum_positive p e
  have hpmod := Nat.odd_iff.mp hodd
  by_cases he : Odd e
  · have heven : Even (e+1) := by
      have hemod := Nat.odd_iff.mp he
      exact ⟨(e+1)/2, by omega⟩
    have hLTE := padicValNat.pow_two_sub_one hp hodd.not_two_dvd_nat (by omega : e+1 ≠ 0) heven
    have hmul : G*(p-1) = p^(e+1)-1 := geom_sum_mul_of_one_le hp.le (e+1)
    rw [← hmul, padicValNat.mul hpos.ne' (Nat.sub_ne_zero_of_lt hp)] at hLTE
    have hdiv : 2 ∣ p+1 := by omega
    have hval : 1 ≤ padicValNat 2 (p+1) := one_le_padicValNat_of_dvd (by omega) hdiv
    simp only [if_pos he, Nat.factorization_def _ Nat.prime_two]
    omega
  · rw [if_neg he]
    apply Nat.factorization_eq_zero_of_not_dvd
    have hs : G%2 = (e+1)%2 := geometric_sum_mod_two hodd (e+1)
    rw [Nat.odd_iff] at he
    omega

private theorem multiplier_valuation {k n : ℕ} (hk : k ≠ 0)
    (hperf : Nat.IsPerfectFor n 1 k) (hn : Odd n) :
    k.factorization 2 =
      (∑ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), (n.factorization p+1).factorization 2) +
      ∑ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), ((p+1).factorization 2 - 1) := by
  classical
  let G := fun p : ℕ => ∑ i ∈ Finset.range (n.factorization p+1), p^i
  have hSigma : σ 1 n = ∏ p ∈ n.primeFactors, G p := by
    simpa only [G, Nat.mul_one] using
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) hperf.1.ne'
  have hEq : σ 1 n = k*n := by simpa [Nat.IsPerfectFor] using hperf.2
  have hval : (σ 1 n).factorization 2 = k.factorization 2 := by
    rw [hEq, Nat.factorization_mul hk hperf.1.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn.not_two_dvd_nat, Nat.add_zero]
  have hnz (p : ℕ) (_ : p ∈ n.primeFactors) : G p ≠ 0 :=
    (geometric_sum_positive p (n.factorization p)).ne'
  have hprod := congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_prod hnz)
  change (∏ p ∈ n.primeFactors, G p).factorization 2 =
    (∑ p ∈ n.primeFactors, (G p).factorization) 2 at hprod
  rw [← hSigma, hval, Finsupp.finsetSum_apply] at hprod
  calc
    _ = ∑ p ∈ n.primeFactors, (G p).factorization 2 := hprod
    _ = ∑ p ∈ n.primeFactors, (if Odd (n.factorization p) then
        (n.factorization p+1).factorization 2 + ((p+1).factorization 2 - 1) else 0) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd p := hprime.eq_two_or_odd'.resolve_left
        (fun he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp))
      exact geometric_sum_valuation hprime.one_lt hodd (n.factorization p)
    _ = ∑ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)),
        ((n.factorization p+1).factorization 2 + ((p+1).factorization 2 - 1)) := by
      rw [Finset.sum_filter]
    _ = _ := Finset.sum_add_distrib

/-- Bound the contribution from each odd exponent increased by one. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ k n : ℕ, 3 ≤ k → Even k →
    Nat.IsPerfectFor n 1 k → Odd n → ¬ Squarefree n →
    (∑ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)),
      (n.factorization p+1).factorization 2) ≤ b

/-- Bound the contribution from each odd-exponent prime increased by one. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ k n : ℕ, 3 ≤ k → Even k →
    Nat.IsPerfectFor n 1 k → Odd n → ¬ Squarefree n →
    (∑ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)),
      ((p+1).factorization 2 - 1)) ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨a, h1⟩ ⟨b, h2⟩
  refine ⟨a+b, ?_⟩
  intro k n hk hke hperf hn hns
  rw [multiplier_valuation (by omega : k ≠ 0) hperf hn]
  exact Nat.add_le_add (h1 k n hk hke hperf hn hns) (h2 k n hk hke hperf hn hns)

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1_H2_R1_H1_R1
