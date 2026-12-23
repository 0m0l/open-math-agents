import OMAStatements.S_mo_141003
import Mathlib

open ArithmeticFunction

noncomputable def OMA.gq : ArithmeticFunction ℚ :=
  ⟨fun r => (moebius r : ℚ) / (r : ℚ) ^ 2, by simp⟩

theorem OMA.gq_apply (r : ℕ) : OMA.gq r = (moebius r : ℚ) / (r : ℚ) ^ 2 := rfl

theorem OMA.gq_mult : IsMultiplicative OMA.gq := by
  refine ⟨by simp [OMA.gq_apply], ?_⟩
  intro m n hmn
  simp only [OMA.gq_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hmn]
  push_cast
  rw [mul_pow, div_mul_div_comm]

theorem OMA.Fq_mult : IsMultiplicative (OMA.gq * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ)) :=
  OMA.gq_mult.mul isMultiplicative_zeta.natCast

theorem OMA.Fq_apply (n : ℕ) : (OMA.gq * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ)) n =
    ∑ r ∈ n.divisors, (moebius r : ℚ) / (r : ℚ) ^ 2 := by
  rw [coe_mul_zeta_apply]; rfl

theorem OMA.Fq_pp (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    (OMA.gq * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ)) (p ^ k) = 1 - 1 / (p : ℚ) ^ 2 := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range j, OMA.gq (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [OMA.gq_apply, moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero h0]
  rw [OMA.gq_apply, OMA.gq_apply, moebius_apply_prime_pow hp (by omega)]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_141003.main := by
  intro d hd
  rw [← OMA.Fq_apply, OMA.Fq_mult.multiplicative_factorization _ hd.ne']
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  apply OMA.Fq_pp p _ hpp
  exact (Nat.Prime.factorization_pos_of_dvd hpp hd.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'
