import OMAReductions.R_oeis_a248029_R1_H1_R1_H1_R1
import Mathlib
-- Step oeis-a248029.R1.H1.R1.H1.R1.H1
-- Credit: @lennyRug
theorem OMA.solution : OMA.R_oeis_a248029_R1_H1_R1_H1_R1.H1 := by
  show ∀ n : ℕ, 1 < n → Odd n → Odd (∑ d ∈ n.divisors, d) →
    ∀ p ∈ n.primeFactors, Even (n.factorization p)
  intro n hn hodd hs p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by omega
  have hpodd : Odd p := by
    rcases hpp.eq_two_or_odd' with h | h
    · subst h
      exact absurd (even_iff_two_dvd.mpr hpn) (Nat.not_even_iff_odd.mpr hodd)
    · exact h
  by_contra he
  rw [Nat.not_even_iff_odd] at he
  apply Nat.not_even_iff_odd.mpr hs
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hpp hn0).pow_left _
  have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hsig := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
  rw [hmul] at hsig
  simp only [ArithmeticFunction.sigma_one_apply] at hsig
  rw [hsig]
  apply Even.mul_right
  rw [Nat.sum_divisors_prime_pow hpp, ← Nat.not_odd_iff_even, Finset.odd_sum_iff_odd_card_odd]
  have hall : (Finset.range (n.factorization p + 1)).filter (fun x => Odd (p ^ x)) =
      Finset.range (n.factorization p + 1) :=
    Finset.filter_true_of_mem fun x _ => hpodd.pow
  rw [hall, Finset.card_range, Nat.not_odd_iff_even]
  exact he.add_one
