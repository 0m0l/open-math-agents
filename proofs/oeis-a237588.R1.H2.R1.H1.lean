import OMAReductions.R_oeis_a237588_R1_H2_R1

/-! OEIS A237588, https://oeis.org/A237588. The first project proof,
PR #79791, uses the two geometric sums over the integers. Reducing the
discrepancy modulo the odd prime gives its whole residue immediately. -/
open ArithmeticFunction OMA.S_oeis_a237588

namespace A

/-- Every positive power of the odd prime contributes the same residue. -/
theorem r (k p j : ℕ) (hp : p.Prime) (h : p ≠ 2) :
    (a (2^k * p^(j+1)) : ZMod p) = 2^(k+1) := by
  have c := Nat.Coprime.pow k (j+1) ((Nat.coprime_primes Nat.prime_two hp).2 h.symm)
  have q : (sigma 1 (p^(j+1)) : ZMod p) = 1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum, Finset.sum_range_succ']
    simp [pow_succ]
  have t := congrArg (fun t : ℕ => (t : ZMod p)) (OMA.R_oeis_a237588_R1.sigma_two_pow k)
  unfold a
  rw [isMultiplicative_sigma.map_mul_of_coprime c]
  push_cast
  rw [q]
  simpa [pow_succ, mul_comm] using t

end A

theorem OMA.solution : OMA.R_oeis_a237588_R1_H2_R1.H1 := by
  intro n _ _ hex ⟨k,p,j,hp,hn⟩
  subst n
  have o : p ≠ 2 := by
    rintro rfl
    exact hex (k+j) (pow_add ..).symm
  cases j with
  | zero => exact (hex k (by simp)).elim
  | succ j =>
    intro hz
    have H := A.r k p j hp o
    rw [hz, Int.cast_zero] at H
    have hd := (ZMod.natCast_eq_zero_iff (2^(k+1)) p).mp (by simpa using H.symm)
    exact o ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
