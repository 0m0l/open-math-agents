import OMAReductions.R_oeis_a087485_R1
import Mathlib

namespace A087485W
open OMA.S_oeis_a087485

lemma sigma_eq (m : ℕ) : sigma m = ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]; rfl

lemma sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at this
  rw [this]; ring

lemma sigma_mul3 (x p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hxp : x.Coprime p) (hxq : x.Coprime q) :
    sigma (x * p * q) = sigma x * (p + 1) * (q + 1) := by
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have c1 : (x * p).Coprime q := Nat.Coprime.mul hxq cpq
  simp only [sigma_eq]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hxp, sigma_prime hp, sigma_prime hq]

end A087485W

theorem OMA.solution : OMA.R_oeis_a087485_R1.H1 := by
  intro x p q hp hq hpq hxp hxq
  show 0 < 2 * (x : ℤ) - OMA.S_oeis_a087485.sigma x → _
  intro hD
  rw [A087485W.sigma_mul3 x p q hp hq hpq hxp hxq]
  set s := OMA.S_oeis_a087485.sigma x
  constructor
  · intro h
    have h' : (2 * (x * p * q) : ℤ) = s * (p + 1) * (q + 1) + 6 := by exact_mod_cast h
    linear_combination (2 * (x : ℤ) - s) * h'
  · intro e
    have h2 : (2 * (x : ℤ) - s) * ((2 * (x * p * q) : ℤ) - (s * (p + 1) * (q + 1) + 6)) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hD.ne'
    · have h3 : (2 * (x * p * q) : ℤ) = s * (p + 1) * (q + 1) + 6 := by linarith
      exact_mod_cast h3
