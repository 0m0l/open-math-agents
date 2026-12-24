import OMAStatements.S_oeis_a358618
import Mathlib.Tactic

-- Reduction oeis-a358618.R1 of A358618: First differences of A258036.
-- Credit: @hafidh561

/-!
# A358618: base case up to 40, plus the two parity tails of the conjecture

The first 41 indices `k <= 40` are checked exactly: for every one of them the
integer value of `primeForwardDiff k` is computed in the kernel from the
definition (the `n`-th primes are pinned with `Nat.nth_count`), and the
conclusion is decided for each `k`. What remains is the conjecture on
`k >= 41`, split into the even and the odd residue class of `k`.
-/

namespace OMA.R_oeis_a358618_R1

open OMA.S_oeis_a358618

set_option maxRecDepth 10000 in
lemma nthp_0 : Nat.nth Nat.Prime 0 = 2 := by
  rw [← show Nat.count Nat.Prime 2 = 0 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_1 : Nat.nth Nat.Prime 1 = 3 := by
  rw [← show Nat.count Nat.Prime 3 = 1 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_2 : Nat.nth Nat.Prime 2 = 5 := by
  rw [← show Nat.count Nat.Prime 5 = 2 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_3 : Nat.nth Nat.Prime 3 = 7 := by
  rw [← show Nat.count Nat.Prime 7 = 3 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_4 : Nat.nth Nat.Prime 4 = 11 := by
  rw [← show Nat.count Nat.Prime 11 = 4 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_5 : Nat.nth Nat.Prime 5 = 13 := by
  rw [← show Nat.count Nat.Prime 13 = 5 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_6 : Nat.nth Nat.Prime 6 = 17 := by
  rw [← show Nat.count Nat.Prime 17 = 6 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_7 : Nat.nth Nat.Prime 7 = 19 := by
  rw [← show Nat.count Nat.Prime 19 = 7 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_8 : Nat.nth Nat.Prime 8 = 23 := by
  rw [← show Nat.count Nat.Prime 23 = 8 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_9 : Nat.nth Nat.Prime 9 = 29 := by
  rw [← show Nat.count Nat.Prime 29 = 9 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_10 : Nat.nth Nat.Prime 10 = 31 := by
  rw [← show Nat.count Nat.Prime 31 = 10 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_11 : Nat.nth Nat.Prime 11 = 37 := by
  rw [← show Nat.count Nat.Prime 37 = 11 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_12 : Nat.nth Nat.Prime 12 = 41 := by
  rw [← show Nat.count Nat.Prime 41 = 12 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_13 : Nat.nth Nat.Prime 13 = 43 := by
  rw [← show Nat.count Nat.Prime 43 = 13 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_14 : Nat.nth Nat.Prime 14 = 47 := by
  rw [← show Nat.count Nat.Prime 47 = 14 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_15 : Nat.nth Nat.Prime 15 = 53 := by
  rw [← show Nat.count Nat.Prime 53 = 15 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_16 : Nat.nth Nat.Prime 16 = 59 := by
  rw [← show Nat.count Nat.Prime 59 = 16 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_17 : Nat.nth Nat.Prime 17 = 61 := by
  rw [← show Nat.count Nat.Prime 61 = 17 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_18 : Nat.nth Nat.Prime 18 = 67 := by
  rw [← show Nat.count Nat.Prime 67 = 18 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_19 : Nat.nth Nat.Prime 19 = 71 := by
  rw [← show Nat.count Nat.Prime 71 = 19 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_20 : Nat.nth Nat.Prime 20 = 73 := by
  rw [← show Nat.count Nat.Prime 73 = 20 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_21 : Nat.nth Nat.Prime 21 = 79 := by
  rw [← show Nat.count Nat.Prime 79 = 21 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_22 : Nat.nth Nat.Prime 22 = 83 := by
  rw [← show Nat.count Nat.Prime 83 = 22 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_23 : Nat.nth Nat.Prime 23 = 89 := by
  rw [← show Nat.count Nat.Prime 89 = 23 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_24 : Nat.nth Nat.Prime 24 = 97 := by
  rw [← show Nat.count Nat.Prime 97 = 24 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_25 : Nat.nth Nat.Prime 25 = 101 := by
  rw [← show Nat.count Nat.Prime 101 = 25 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_26 : Nat.nth Nat.Prime 26 = 103 := by
  rw [← show Nat.count Nat.Prime 103 = 26 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_27 : Nat.nth Nat.Prime 27 = 107 := by
  rw [← show Nat.count Nat.Prime 107 = 27 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_28 : Nat.nth Nat.Prime 28 = 109 := by
  rw [← show Nat.count Nat.Prime 109 = 28 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_29 : Nat.nth Nat.Prime 29 = 113 := by
  rw [← show Nat.count Nat.Prime 113 = 29 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_30 : Nat.nth Nat.Prime 30 = 127 := by
  rw [← show Nat.count Nat.Prime 127 = 30 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_31 : Nat.nth Nat.Prime 31 = 131 := by
  rw [← show Nat.count Nat.Prime 131 = 31 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_32 : Nat.nth Nat.Prime 32 = 137 := by
  rw [← show Nat.count Nat.Prime 137 = 32 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_33 : Nat.nth Nat.Prime 33 = 139 := by
  rw [← show Nat.count Nat.Prime 139 = 33 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_34 : Nat.nth Nat.Prime 34 = 149 := by
  rw [← show Nat.count Nat.Prime 149 = 34 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_35 : Nat.nth Nat.Prime 35 = 151 := by
  rw [← show Nat.count Nat.Prime 151 = 35 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_36 : Nat.nth Nat.Prime 36 = 157 := by
  rw [← show Nat.count Nat.Prime 157 = 36 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_37 : Nat.nth Nat.Prime 37 = 163 := by
  rw [← show Nat.count Nat.Prime 163 = 37 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_38 : Nat.nth Nat.Prime 38 = 167 := by
  rw [← show Nat.count Nat.Prime 167 = 38 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_39 : Nat.nth Nat.Prime 39 = 173 := by
  rw [← show Nat.count Nat.Prime 173 = 39 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_40 : Nat.nth Nat.Prime 40 = 179 := by
  rw [← show Nat.count Nat.Prime 179 = 40 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_41 : Nat.nth Nat.Prime 41 = 181 := by
  rw [← show Nat.count Nat.Prime 181 = 41 from by decide]
  exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
lemma nthp_42 : Nat.nth Nat.Prime 42 = 191 := by
  rw [← show Nat.count Nat.Prime 191 = 42 from by decide]
  exact Nat.nth_count (by norm_num)

lemma D0 : primeForwardDiff 0 = 0 := by simp [primeForwardDiff]
set_option maxRecDepth 10000 in
lemma D1 : primeForwardDiff 1 = (2 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D2 : primeForwardDiff 2 = (1 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D3 : primeForwardDiff 3 = (1 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D4 : primeForwardDiff 4 = (-1 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D5 : primeForwardDiff 5 = (3 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D6 : primeForwardDiff 6 = (-9 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D7 : primeForwardDiff 7 = (23 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D8 : primeForwardDiff 8 = (-53 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D9 : primeForwardDiff 9 = (115 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D10 : primeForwardDiff 10 = (-237 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D11 : primeForwardDiff 11 = (457 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D12 : primeForwardDiff 12 = (-801 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D13 : primeForwardDiff 13 = (1213 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D14 : primeForwardDiff 14 = (-1389 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D15 : primeForwardDiff 15 = (445 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D16 : primeForwardDiff 16 = (3667 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D17 : primeForwardDiff 17 = (-15081 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D18 : primeForwardDiff 18 = (41335 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D19 : primeForwardDiff 19 = (-95059 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D20 : primeForwardDiff 20 = (195769 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D21 : primeForwardDiff 21 = (-370803 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D22 : primeForwardDiff 22 = (652463 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D23 : primeForwardDiff 23 = (-1063359 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D24 : primeForwardDiff 24 = (1570205 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D25 : primeForwardDiff 25 = (-1961755 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D26 : primeForwardDiff 26 = (1560269 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D27 : primeForwardDiff 27 = (1401991 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D28 : primeForwardDiff 28 = (-11023119 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D29 : primeForwardDiff 29 = (36000427 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D30 : primeForwardDiff 30 = (-93408425 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D31 : primeForwardDiff 31 = (214275735 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D32 : primeForwardDiff 32 = (-450374071 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D33 : primeForwardDiff 33 = (879254493 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D34 : primeForwardDiff 34 = (-1599245737 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D35 : primeForwardDiff 35 = (2695465017 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D36 : primeForwardDiff 36 = (-4138070309 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D37 : primeForwardDiff 37 = (5539281131 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D38 : primeForwardDiff 38 = (-5638459365 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D39 : primeForwardDiff 39 = (1297912865 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D40 : primeForwardDiff 40 = (14316800203 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D41 : primeForwardDiff 41 = (-54761368631 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D42 : primeForwardDiff 42 = (144675296175 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41]
  norm_num [Nat.choose]
set_option maxRecDepth 10000 in
lemma D43 : primeForwardDiff 43 = (-324157405863 : ℤ) := by
  simp only [primeForwardDiff, Finset.sum_range_succ, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42]
  norm_num [Nat.choose]

/-- The conjecture on the finite range `k <= 40`, checked term by term. -/
lemma finite (k : ℕ) (hk : k ≤ 40) :
    ¬ InA258036 k ∨ InA258036 (k + 1) ∨ InA258036 (k + 2) ∨ InA258036 (k + 3) := by
  interval_cases k <;> norm_num [InA258036, D0, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15, D16, D17, D18, D19, D20, D21, D22, D23, D24, D25, D26, D27, D28, D29, D30, D31, D32, D33, D34, D35, D36, D37, D38, D39, D40, D41, D42, D43]

/-- The conjecture for even `k ≥ 41`. -/
def H1 : Prop :=
  ∀ k : ℕ, 41 ≤ k → Even k → InA258036 k →
    InA258036 (k + 1) ∨ InA258036 (k + 2) ∨ InA258036 (k + 3)

/-- The conjecture for odd `k ≥ 41`. -/
def H2 : Prop :=
  ∀ k : ℕ, 41 ≤ k → Odd k → InA258036 k →
    InA258036 (k + 1) ∨ InA258036 (k + 2) ∨ InA258036 (k + 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358618.main := by
  intro h1 h2 k hk
  by_cases h41 : 41 ≤ k
  · rcases Nat.even_or_odd k with he | ho
    · exact h1 k h41 he hk
    · exact h2 k h41 ho hk
  · have hk40 : k ≤ 40 := by omega
    rcases finite k hk40 with hf | hf | hf | hf
    · exact absurd hk hf
    · exact Or.inl hf
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)

end OMA.R_oeis_a358618_R1
