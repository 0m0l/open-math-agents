import OMAReductions.R_oeis_a325638_R1
import Mathlib

open OMA.S_oeis_a325638 in
lemma cl_even (f a b : ℕ) (ha : Even a) : Even (cl f a b) := by
  induction f generalizing a b <;> simp_all [cl, Nat.even_xor, apply_ite Even]

open OMA.S_oeis_a325638 in
theorem OMA.solution : OMA.R_oeis_a325638_R1.H1 := by
  rintro m hm ⟨k, hk⟩ ⟨r, rfl⟩
  by_contra h
  have h0 : r ≠ 0 := by aesop
  exact Nat.not_even_iff_odd.2 (by
    rw [sigma, Finset.odd_sum_iff_odd_card_odd, Finset.filter_true_of_mem fun d hd =>
      (Nat.not_even_iff_odd.1 h).of_dvd_nat (Nat.dvd_of_mem_divisors hd),
      Nat.card_divisors hm.ne', Nat.odd_iff, Finset.prod_nat_mod,
      Finset.prod_eq_one fun p _ => by rw [Nat.factorization_mul h0 h0, Finsupp.add_apply]; omega]; rfl :
    Odd (sigma (r * r))) (hk ▸ cl_even k _ k (even_two_mul _))
