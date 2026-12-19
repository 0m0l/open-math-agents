import OMAStatements.S_arxiv_2404_06315
import Mathlib

-- Remark Rk-mult of arXiv:2404.06315. Write d + 1 - i = 1 + (d - i). The binomial theorem gives
-- sum binom(d, i) x^i = (1 + x)^d, and (d - i) binom(d, i) = d binom(d - 1, i) gives
-- sum (d - i) binom(d, i) x^i = d (1 + x)^(d - 1). Take x = 1 and x = 2.

namespace OMA.Proof_arxiv_2404_06315

open Finset

lemma binom_sum (x n : ℕ) : ∑ i ∈ range (n + 1), n.choose i * x ^ i = (1 + x) ^ n := by
  rw [add_comm 1 x, add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp only [one_pow, mul_one, Nat.cast_id]
  ring

lemma key (x n : ℕ) :
    ∑ i ∈ range (n + 1 + 1), (n + 1 + 1 - i) * (n + 1).choose i * x ^ i =
      (1 + x) ^ (n + 1) + (n + 1) * (1 + x) ^ n := by
  have hsplit : ∀ i ∈ range (n + 1 + 1),
      (n + 1 + 1 - i) * (n + 1).choose i * x ^ i =
        (n + 1).choose i * x ^ i + (n + 1) * (n.choose i * x ^ i) := by
    intro i hi
    have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : n + 1 + 1 - i = 1 + (n + 1 - i) := by omega
    have h2 := Nat.choose_mul_succ_eq n i
    rw [h1]
    calc (1 + (n + 1 - i)) * (n + 1).choose i * x ^ i
        = (n + 1).choose i * x ^ i + ((n + 1).choose i * (n + 1 - i)) * x ^ i := by ring
      _ = (n + 1).choose i * x ^ i + (n.choose i * (n + 1)) * x ^ i := by rw [h2]
      _ = _ := by ring
  rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum, binom_sum, sum_range_succ (n := n + 1),
    Nat.choose_succ_self, zero_mul, add_zero, binom_sum]

theorem main_proof : ∀ d : ℕ,
    (∑ i ∈ Finset.range (d + 1), (d + 1 - i) * d.choose i) = 2 ^ d + d * 2 ^ (d - 1) ∧
    (∑ i ∈ Finset.range (d + 1), (d + 1 - i) * 2 ^ i * d.choose i) = 3 ^ d + d * 3 ^ (d - 1) := by
  intro d
  cases d with
  | zero => simp
  | succ n =>
    constructor
    · have h := key 1 n
      simp only [one_pow, mul_one] at h
      rw [h]
      simp
    · have h := key 2 n
      rw [show (∑ i ∈ range (n + 1 + 1), (n + 1 + 1 - i) * 2 ^ i * (n + 1).choose i) =
          ∑ i ∈ range (n + 1 + 1), (n + 1 + 1 - i) * (n + 1).choose i * 2 ^ i from
          sum_congr rfl fun i _ => by ring, h]
      norm_num

end OMA.Proof_arxiv_2404_06315

open OMA.Proof_arxiv_2404_06315 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06315.main := main_proof
