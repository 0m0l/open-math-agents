import OMAStatements.S_arxiv_2109_13383
import Mathlib

-- Problem: arXiv 2109.13383, Proposition cyex2 (weights from Sylvester's sequence)
-- Credit: @yhay81
-- s_N = ∏_{j<N} s_j + 1 and ∑_{j<N} P/s_j + 1 = P for P = ∏_{j<N} s_j (unit fractions), so
-- ∑ d/s_j = (3t-4)² (t-2) and a + b + c = (3t-4)²; s_m ≥ 2^(2^(m-1)) + 1 gives c > 2^(2^(n-1)).

namespace OMA.S_arxiv_2109_13383.Pf

open OMA.S_arxiv_2109_13383

lemma two_le (m : ℕ) : 2 ≤ syl m := by
  induction m with
  | zero => simp [syl]
  | succ m ih => simp only [syl]; nlinarith [Nat.sub_add_cancel (show 1 ≤ syl m by omega)]

lemma syl_prod (m : ℕ) : syl m = (∏ j ∈ Finset.range m, syl j) + 1 := by
  induction m with
  | zero => simp [syl]
  | succ m ih =>
    rw [Finset.prod_range_succ, syl]
    have : syl m - 1 = ∏ j ∈ Finset.range m, syl j := by omega
    rw [this]; ring

lemma unit_sum (N : ℕ) : (∑ j ∈ Finset.range N, (∏ i ∈ Finset.range N, syl i) / syl j) + 1 =
    ∏ i ∈ Finset.range N, syl i := by
  induction N with
  | zero => simp
  | succ N ih =>
    set P := ∏ i ∈ Finset.range N, syl i with hP
    set S := ∑ j ∈ Finset.range N, P / syl j with hS
    have hsN : syl N = P + 1 := syl_prod N
    rw [Finset.prod_range_succ, ← hP, Finset.sum_range_succ]
    have hpos : 0 < syl N := by have := two_le N; omega
    rw [Nat.mul_div_cancel _ hpos]
    have hterm : ∀ j ∈ Finset.range N, P * syl N / syl j = syl N * (P / syl j) := by
      intro j hj
      rw [mul_comm, Nat.mul_div_assoc _ (Finset.dvd_prod_of_mem _ hj)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hS, hsN]
    have hP' : P = S + 1 := ih.symm
    rw [hP']; ring

lemma lower (m : ℕ) : 2 ^ (2 ^ m) + 1 ≤ syl (m + 1) := by
  induction m with
  | zero => simp [syl]
  | succ m ih =>
    rw [syl]
    have h := two_le (m + 1)
    have e : 2 ^ (2 ^ (m + 1)) = (2 ^ (2 ^ m)) ^ 2 := by rw [← pow_mul, pow_succ]
    rw [e]
    have hA : 2 ≤ 2 ^ (2 ^ m) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have h1 : 2 ^ (2 ^ m) ≤ syl (m + 1) - 1 := by omega
    have := Nat.mul_le_mul ih h1
    nlinarith

end OMA.S_arxiv_2109_13383.Pf

open OMA.S_arxiv_2109_13383 OMA.S_arxiv_2109_13383.Pf in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13383.main := by
  intro n hn
  set N := n - 1 with hN
  have ht : t n = syl N := rfl
  have ht2 : 2 ≤ t n := two_le N
  have hprod : t n - 1 = ∏ i ∈ Finset.range N, syl i := by rw [ht, syl_prod N]; omega
  refine ⟨fun j hj => ?_, ?_, fun h2 => ?_⟩
  · have : syl j ∣ t n - 1 := hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
    exact Dvd.dvd.mul_right this _
  · have hterm : ∀ j ∈ Finset.range N, d n / syl j =
        (3 * t n - 4) ^ 2 * ((∏ i ∈ Finset.range N, syl i) / syl j) := by
      intro j hj
      rw [d, hprod, mul_comm, Nat.mul_div_assoc _ (Finset.dvd_prod_of_mem _ hj)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hu := unit_sum N
    set S := ∑ j ∈ Finset.range N, (∏ i ∈ Finset.range N, syl i) / syl j
    rw [← hprod] at hu
    simp only [d, a, b, c]
    set T := t n
    have h1 : 1 ≤ T := by omega
    have h4 : 4 ≤ 3 * T := by omega
    have h5 : 5 ≤ 3 * T := by omega
    have h9 : 9 * T ≤ 3 * T ^ 2 + 7 := by nlinarith
    have hS : (S : ℤ) = T - 2 := by
      have : (S : ℤ) + 1 = ((T - 1 : ℕ) : ℤ) := by exact_mod_cast hu
      push_cast [Nat.cast_sub h1] at this; linarith
    zify [h1, h4, h5, h9]
    rw [hS]
    ring
  · have hN1 : N = (N - 1) + 1 := by omega
    have hl := lower (N - 1)
    rw [← hN1] at hl
    set A := 2 ^ (2 ^ (N - 1)) with hA
    have hA2 : 2 ≤ A := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ (N - 1)) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have e : 2 ^ (2 ^ N) = A ^ 2 := by
      rw [hA, ← pow_mul]; congr 1; rw [hN1, pow_succ]; simp
    rw [e]
    simp only [c]
    rw [ht]
    have h9 : 9 * syl N ≤ 3 * syl N ^ 2 + 7 := by nlinarith
    zify [h9]
    have hl' : (A : ℤ) + 1 ≤ syl N := by exact_mod_cast hl
    have hA' : (2 : ℤ) ≤ A := by exact_mod_cast hA2
    nlinarith [mul_nonneg (sub_nonneg.mpr hl') (show (0 : ℤ) ≤ 3 * syl N + 3 * A - 6 by linarith)]
