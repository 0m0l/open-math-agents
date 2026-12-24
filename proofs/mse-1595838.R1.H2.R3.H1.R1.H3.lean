import OMAReductions.R_mse_1595838_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1595838_R1_H2_R3_H1_R1_H3

open Finset

def totientPrimeExponent (a p : ℕ) : ℕ :=
  a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
    ∑ q ∈ a.primeFactors, (q - 1).factorization p

def valuationCompatible (n m : ℕ) : Prop :=
  ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ),
    totientPrimeExponent (Nat.fib n) p = totientPrimeExponent (Nat.fib m) p

theorem factorization_radical (a p : ℕ) :
    (∏ q ∈ a.primeFactors, q).factorization p =
      (if p ∈ a.primeFactors then 1 else 0) := by
  rw [Nat.factorization_prod_apply (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have h (q : ℕ) (hq : q ∈ a.primeFactors) :
      q.factorization p = if q = p then 1 else 0 := by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
  rw [sum_congr rfl h, sum_ite_eq']

theorem totient_prime_factorization {a p : ℕ} (ha : 0 < a) :
    a.totient.factorization p = totientPrimeExponent a p := by
  rw [totientPrimeExponent, Nat.totient_eq_div_primeFactors_mul,
    Nat.factorization_mul, Nat.factorization_div (Nat.prod_primeFactors_dvd _),
    Finsupp.add_apply, Finsupp.tsub_apply, factorization_radical,
    Nat.factorization_prod_apply]
  · intro q hq
    exact (Nat.sub_pos_iff_lt.mpr (Nat.prime_of_mem_primeFactors hq).one_lt).ne'
  · exact (Nat.div_pos (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd _))
      (prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)).ne'
  · exact (prod_pos fun q hq =>
      Nat.sub_pos_iff_lt.mpr (Nat.prime_of_mem_primeFactors hq).one_lt).ne'

theorem valuation_compatible_of_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (heq : (Nat.fib n).totient = (Nat.fib m).totient) :
    valuationCompatible n m := by
  intro p _
  rw [← totient_prime_factorization (Nat.fib_pos.mpr hn),
    ← totient_prime_factorization (Nat.fib_pos.mpr hm), heq]

end OMA.P_mse_1595838_R1_H2_R3_H1_R1_H3

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R3_H1_R1.H3 := by
  intro n m hn hm heq
  exact OMA.P_mse_1595838_R1_H2_R3_H1_R1_H3.valuation_compatible_of_eq hn hm heq
