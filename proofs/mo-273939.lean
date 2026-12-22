import OMAStatements.S_mo_273939
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

open OMA.S_mo_273939
open ArithmeticFunction

namespace OMA.P_mo_273939

theorem exponent_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

theorem local_sum (p e : ℕ) (he : 0 < e) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) =
      (∑ i ∈ Finset.range (e - 1), p ^ i) + p ^ (e - 1) * (p + 1) := by
  cases e with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, pow_succ]
    ring

theorem sum_pos {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    0 < ∑ i ∈ Finset.range m, p ^ i := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ]
    have hpow : 0 < p ^ m := pow_pos hp m
    omega

theorem rational_factor {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p : ℚ) ^ (e - 1) * ((p : ℚ) + 1) =
      (p : ℚ) ^ e * (1 + (p : ℚ)⁻¹) := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  cases e with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp <;> ring

theorem rational_formula {n : ℕ} (hn : n ≠ 0) :
    (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) := by
  have hnq := congrArg (fun m : ℕ => (m : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at hnq
  simp only [dedekindPsi, if_neg hn, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]
  calc
    _ = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p * (1 + (p : ℚ)⁻¹) := by
      exact Finset.prod_congr rfl fun p hp =>
        rational_factor (Nat.prime_of_mem_primeFactors hp) (exponent_pos hp)
    _ = _ := by rw [Finset.prod_mul_distrib, ← hnq]

theorem compare_factors {n : ℕ} (hn : n ≠ 0) :
    dedekindPsi n ≤ sigma 1 n ∧ (dedekindPsi n = sigma 1 n ↔ Squarefree n) := by
  rw [dedekindPsi, if_neg hn, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one]
  have hle (p : ℕ) (hp : p ∈ n.primeFactors) :
      p ^ (n.factorization p - 1) * (p + 1) ≤
        ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
    rw [local_sum p _ (exponent_pos hp)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hle, ?_⟩
  rw [Nat.squarefree_iff_factorization_le_one hn]
  constructor
  · intro heq p
    by_contra! h
    have hp : p ∈ n.primeFactors :=
      Finsupp.mem_support_iff.mpr (by omega : n.factorization p ≠ 0)
    have hlt : p ^ (n.factorization p - 1) * (p + 1) <
        ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
      rw [local_sum p _ (exponent_pos hp)]
      have := sum_pos (Nat.prime_of_mem_primeFactors hp).pos (show 0 < n.factorization p - 1 by omega)
      omega
    have hprod := Finset.prod_lt_prod (s := n.primeFactors)
      (fun q hq => Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _) (Nat.succ_pos q))
      hle ⟨p, hp, hlt⟩
    exact (ne_of_lt hprod) heq
  · intro h
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos := exponent_pos hp
    have he : n.factorization p = 1 := by have := h p; omega
    rw [local_sum p _ hpos, he]
    simp

end OMA.P_mo_273939

theorem OMA.solution : type_of% @OMA.S_mo_273939.main := by
  open OMA.P_mo_273939 in
  refine ⟨fun n hn => rational_formula hn, ?_, fun n hn => (compare_factors hn).2⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [dedekindPsi]
  · exact (compare_factors hn).1
