import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1

-- Proof of ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H1.R1.H1
-- Credit: @Oceanswave

/-!
Proves `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H1.R1.H1`: lifts the
perfect-square integer-bound sparsification (`N = t^2`) to `Filter.Tendsto` via `|S(N) - S(t^2)| ≤ 2t`.
-/

open Filter Topology
open OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2
  (abs_term_le_one abs_sum_Icc_sub_le)

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1.H1 := by
  intro z19 k z26 z15 g z9 z14
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = 2 * r + 3 := by
    obtain ⟨s, hs⟩ := z15
    exact ⟨s - 1, by omega⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hε
  set M : ℕ := m + 1
  have z8 : (1 : ℝ) / (M : ℝ) < ε := by
    simpa [M] using hm_lt
  obtain ⟨T, hT⟩ := z19 r g z9 z14 (2 * M) (by omega)
  refine ⟨(max T (4 * M)) ^ 2 + 1, fun N hN => ?_⟩
  let t : ℕ := Nat.sqrt N
  have z1 : max T (4 * M) ≤ t := by
    apply Nat.le_sqrt.mpr
    have z10 : (max T (4 * M)) ^ 2 ≤ N := by omega
    simpa [sq] using z10
  have z20 : T ≤ t := le_trans (le_max_left T (4 * M)) z1
  have z16 : 4 * M ≤ t := le_trans (le_max_right T (4 * M)) z1
  have z2 : t ^ 2 ≤ N := Nat.sqrt_le' N
  have z22 : N < (t + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have z5 : N - t ^ 2 ≤ 2 * t := by
    have : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    omega
  let a : ℕ → ℝ := fun n =>
    (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin (2 * r + 3), (ArithmeticFunction.liouville (n + g i) : ℝ)
  have z11 := abs_sum_Icc_sub_le a (abs_term_le_one g) (t ^ 2) (N - t ^ 2)
  rw [Nat.add_sub_cancel' z2] at z11
  have z17 : |∑ n ∈ Finset.Icc 1 N, a n - ∑ n ∈ Finset.Icc 1 (t ^ 2), a n| ≤
      2 * (t : ℝ) := by
    have z0 : ((N - t ^ 2 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast z5
    exact le_trans z11 z0
  have z3 := hT t z20
  have z13 : (2 * M : ℝ) * |∑ n ∈ Finset.Icc 1 (t ^ 2), a n| ≤ (t ^ 2 : ℝ) := by
    have z0 : (((2 * M : ℕ) : ℤ) : ℝ) *
        |((∑ n ∈ Finset.Icc 1 (t ^ 2),
          ArithmeticFunction.liouville n *
            ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i) : ℤ) : ℝ)| ≤
        (((t ^ 2 : ℕ) : ℤ) : ℝ) := by
      have h : (((2 * M : ℕ) : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
          ArithmeticFunction.liouville n *
            ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| : ℝ) ≤
          (((t ^ 2 : ℕ) : ℤ) : ℝ) := by
        exact_mod_cast z3
      simpa only [Int.cast_mul, Int.cast_abs] using h
    have z4 : ((∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i) : ℤ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 (t ^ 2), a n := by
      simp only [a, Int.cast_sum, Int.cast_mul, Int.cast_prod]
    rw [z4] at z0
    push_cast at z0 ⊢
    exact z0
  have z24 : |∑ n ∈ Finset.Icc 1 N, a n| ≤
      |∑ n ∈ Finset.Icc 1 (t ^ 2), a n| + 2 * (t : ℝ) := by
    have h1 := abs_add_le (∑ n ∈ Finset.Icc 1 (t ^ 2), a n)
      (∑ n ∈ Finset.Icc 1 N, a n - ∑ n ∈ Finset.Icc 1 (t ^ 2), a n)
    rw [add_sub_cancel] at h1
    linarith
  have z18 : (M : ℝ) * |∑ n ∈ Finset.Icc 1 N, a n| ≤ (N : ℝ) := by
    have z23 : (4 : ℝ) * (M : ℝ) * (t : ℝ) ≤ (t : ℝ) ^ 2 := by
      have h1 : (4 * M : ℝ) ≤ (t : ℝ) := by exact_mod_cast z16
      have z27 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    have z21 : (t : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast z2
    have z25 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have z6 : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have z12 : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos z6]
  have z7 : |∑ n ∈ Finset.Icc 1 N, a n| / (N : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ z6 z12]
    linarith
  exact lt_of_le_of_lt z7 z8
