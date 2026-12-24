import OMAStatements.S_mo_273939
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

open ArithmeticFunction OMA.S_mo_273939

namespace PsiProof

lemma local_eq {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    sigma 1 (p ^ k) = p ^ (k - 1) * (p + 1) + ∑ j ∈ Finset.range (k - 1), p ^ j := by
  obtain _ | k := k
  · contradiction
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Nat.succ_sub_one, pow_succ]
  ring

lemma comparePsi (n : ℕ) (hn : n ≠ 0) :
    dedekindPsi n ≤ sigma 1 n ∧ (dedekindPsi n = sigma 1 n ↔ Squarefree n) := by
  rw [dedekindPsi, if_neg hn, isMultiplicative_sigma.multiplicative_factorization _ hn,
    Nat.prod_factorization_eq_prod_primeFactors, Nat.squarefree_iff_factorization_le_one hn]
  have mem (p : ℕ) : p ∈ n.primeFactors ↔ n.factorization p ≠ 0 :=
    by rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  have le : ∀ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1) ≤
      sigma 1 (p ^ n.factorization p) := by
    intro p hp
    rw [local_eq (Nat.prime_of_mem_primeFactors hp) ((mem p).mp hp)]
    exact Nat.le_add_right _ _
  refine ⟨Finset.prod_le_prod' le, ?_, ?_⟩
  · intro he p
    by_contra! h
    have hp : p ∈ n.primeFactors := (mem p).mpr (by omega)
    apply (ne_of_lt (Finset.prod_lt_prod (fun q hq =>
      Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _) (Nat.succ_pos q)) le ?_)) he
    refine ⟨p, hp, ?_⟩
    rw [local_eq (Nat.prime_of_mem_primeFactors hp) ((mem p).mp hp)]
    exact Nat.lt_add_of_pos_right (Finset.sum_pos
      (fun _ _ => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      (Finset.nonempty_range_iff.mpr (by omega)))
  · intro h
    apply Finset.prod_congr rfl
    intro p hp
    rw [local_eq (Nat.prime_of_mem_primeFactors hp) ((mem p).mp hp),
      Nat.sub_eq_zero_of_le (h p)]
    simp

end PsiProof

theorem OMA.solution : type_of% @OMA.S_mo_273939.main := by
  refine ⟨?_, ?_, fun n hn => (PsiProof.comparePsi n hn).2⟩
  · intro n hn
    have fac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn
    rw [dedekindPsi, if_neg hn, Nat.cast_prod]
    conv_rhs => lhs; rw [← fac, Nat.cast_prod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hk : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
      show (p : ℚ) ^ n.factorization p = (p : ℚ) ^ (n.factorization p - 1) * p by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)],
      mul_assoc, mul_add (p : ℚ), mul_inv_cancel₀ hq, mul_one]
  · intro n
    by_cases hn : n = 0
    · simp [hn, dedekindPsi]
    exact (PsiProof.comparePsi n hn).1
