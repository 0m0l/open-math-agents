import OMAStatements.S_arxiv_2012_15653
import Mathlib

open Finset

namespace OMA.P_arxiv_2012_15653

theorem part1 (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range n, (n.choose k : ℚ) * bernoulli k = 0 := by
  rw [sum_bernoulli]; simp; omega

theorem part2 (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k) = 0 := by
  have h : ∀ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k) =
      ((n + 1).choose k : ℚ) * bernoulli k / ((n : ℚ) + 1) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 : ((n : ℚ) + 1 - k) ≠ 0 := by
      have : (k : ℚ) ≤ n := by exact_mod_cast hk'
      linarith
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hc := Nat.choose_mul_succ_eq n k
    have hc' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have := congrArg (fun m : ℕ => (m : ℚ)) hc
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    rw [div_eq_div_iff h1 h2]
    calc (n.choose k : ℚ) * bernoulli k * ((n : ℚ) + 1)
        = ((n.choose k : ℚ) * ((n : ℚ) + 1)) * bernoulli k := by ring
      _ = (((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k)) * bernoulli k := by rw [hc']
      _ = ((n + 1).choose k : ℚ) * bernoulli k * ((n : ℚ) + 1 - k) := by ring
  rw [sum_congr rfl h, ← sum_div, sum_bernoulli]
  simp; omega

theorem part3 (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial) =
      - bernoulli (n + 1) / ((n + 1).factorial : ℚ) := by
  set g : ℕ → ℚ := fun j => ((n + 2).choose j : ℚ) * bernoulli j / ((n + 2).factorial : ℚ) with hg
  have h : ∀ k ∈ range (n + 1),
      bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial) = g (n + 1 - 1 - k) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have e1 : n + 1 - 1 - k = n - k := by omega
    rw [e1, hg]
    have hc := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n + 2 by omega)
    have e2 : n + 2 - (n - k) = k + 2 := by omega
    rw [e2] at hc
    have hc' : ((n + 2).choose (n - k) : ℚ) * ((n - k).factorial : ℚ) * ((k + 2).factorial : ℚ)
        = ((n + 2).factorial : ℚ) := by exact_mod_cast hc
    have p1 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    have p2 : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
    have p3 : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
    simp only
    rw [div_eq_div_iff (mul_ne_zero p1 p2) p3, ← hc']
    ring
  rw [sum_congr rfl h, sum_range_reflect g (n + 1)]
  have hs := sum_bernoulli (n + 2)
  rw [if_neg (by omega), sum_range_succ] at hs
  have hs' : ∑ j ∈ range (n + 1), g j =
      (∑ x ∈ range (n + 1), ((n + 2).choose x : ℚ) * bernoulli x) / ((n + 2).factorial : ℚ) := by
    rw [sum_div]
  rw [hs']
  have e3 : ∑ x ∈ range (n + 1), ((n + 2).choose x : ℚ) * bernoulli x =
      - (((n + 2).choose (n + 1) : ℚ) * bernoulli (n + 1)) := by linarith
  rw [e3, Nat.choose_succ_self_right, Nat.factorial_succ (n + 1)]
  have p : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  have p' : ((n : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp

theorem part4 (n : ℕ) (h : Odd n) (h1 : n ≠ 1) : bernoulli n = 0 := by
  apply bernoulli_eq_zero_of_odd h
  rcases h with ⟨m, rfl⟩
  omega

theorem alg5 (B s P F T : ℂ) (hs : s ^ 2 = 1) (hP : P ≠ 0) (hF : F ≠ 0) (hT : T ≠ 0) :
    B = s * 2 * F / (2 * T * P) * (s * T * P * B / F) := by
  field_simp
  linear_combination (-B) * hs

theorem part5 (n : ℕ) (hn : 1 ≤ n) :
    (bernoulli (2 * n) : ℂ) =
        (-1) ^ (n + 1) * 2 * ((2 * n).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ (2 * n) *
          riemannZeta (2 * n) := by
  rw [riemannZeta_two_mul_nat (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : ((2 * (m + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs : ((-1 : ℂ) ^ (m + 1 + 1)) ^ 2 = 1 := by
    rw [← pow_mul]; exact Even.neg_one_pow ⟨m + 1 + 1, by ring⟩
  have h2 : (2 : ℂ) ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ]; ring
  have hp : (Real.pi : ℂ) ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ hpi
  have h22 : (2 : ℂ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [mul_pow, h2]
  have := alg5 (bernoulli (2 * (m + 1)) : ℂ) _ _ _ _ hs hp hf h22
  convert this using 2

end OMA.P_arxiv_2012_15653

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main :=
  ⟨OMA.P_arxiv_2012_15653.part1, OMA.P_arxiv_2012_15653.part2, OMA.P_arxiv_2012_15653.part3,
    OMA.P_arxiv_2012_15653.part4, OMA.P_arxiv_2012_15653.part5⟩
