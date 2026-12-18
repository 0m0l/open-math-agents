import OMAStatements.S_oeis_a258037

/-!
Reduction oeis-a258037.R1 of A258037.

The OEIS entry conjectures that consecutive terms of A258037 (positions `k` where the
`(k-1)`-st difference of the primes is positive) differ by 1, 2 or 3.  Equivalently, no
four consecutive `primeDifference` values are all non-positive (no run of three negatives).

This file splits the claim into

  H1: every consecutive pair whose larger term is `b <= 60` has gap 1, 2 or 3
      (proved here by kernel computation from the explicit values of `primeDifference`
      for `k <= 63`, each obtained from `Nat.nth_count` and `Nat.count`),
  H2: every consecutive pair whose larger term satisfies `60 < b` has gap 1, 2 or 3
      (the remaining tail of the conjecture).

`main` combines them; both hypotheses are used, and the finite part is fully proved
below (no computation is left outside Lean).
-/

namespace OMA.R_oeis_a258037_R1

open OMA.S_oeis_a258037

set_option maxRecDepth 100000 in
theorem nthp_0 : Nat.nth Nat.Prime 0 = 2 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 2) (by norm_num)
  rw [show Nat.count Nat.Prime 2 = 0 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_1 : Nat.nth Nat.Prime 1 = 3 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 3) (by norm_num)
  rw [show Nat.count Nat.Prime 3 = 1 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_2 : Nat.nth Nat.Prime 2 = 5 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
  rw [show Nat.count Nat.Prime 5 = 2 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 7) (by norm_num)
  rw [show Nat.count Nat.Prime 7 = 3 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 11) (by norm_num)
  rw [show Nat.count Nat.Prime 11 = 4 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num)
  rw [show Nat.count Nat.Prime 13 = 5 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_6 : Nat.nth Nat.Prime 6 = 17 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num)
  rw [show Nat.count Nat.Prime 17 = 6 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_7 : Nat.nth Nat.Prime 7 = 19 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 19) (by norm_num)
  rw [show Nat.count Nat.Prime 19 = 7 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_8 : Nat.nth Nat.Prime 8 = 23 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 23) (by norm_num)
  rw [show Nat.count Nat.Prime 23 = 8 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_9 : Nat.nth Nat.Prime 9 = 29 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 29) (by norm_num)
  rw [show Nat.count Nat.Prime 29 = 9 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_10 : Nat.nth Nat.Prime 10 = 31 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 31) (by norm_num)
  rw [show Nat.count Nat.Prime 31 = 10 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_11 : Nat.nth Nat.Prime 11 = 37 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num)
  rw [show Nat.count Nat.Prime 37 = 11 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_12 : Nat.nth Nat.Prime 12 = 41 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 41) (by norm_num)
  rw [show Nat.count Nat.Prime 41 = 12 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_13 : Nat.nth Nat.Prime 13 = 43 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 43) (by norm_num)
  rw [show Nat.count Nat.Prime 43 = 13 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_14 : Nat.nth Nat.Prime 14 = 47 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 47) (by norm_num)
  rw [show Nat.count Nat.Prime 47 = 14 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_15 : Nat.nth Nat.Prime 15 = 53 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 53) (by norm_num)
  rw [show Nat.count Nat.Prime 53 = 15 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_16 : Nat.nth Nat.Prime 16 = 59 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 59) (by norm_num)
  rw [show Nat.count Nat.Prime 59 = 16 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_17 : Nat.nth Nat.Prime 17 = 61 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 61) (by norm_num)
  rw [show Nat.count Nat.Prime 61 = 17 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_18 : Nat.nth Nat.Prime 18 = 67 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 67) (by norm_num)
  rw [show Nat.count Nat.Prime 67 = 18 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_19 : Nat.nth Nat.Prime 19 = 71 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 71) (by norm_num)
  rw [show Nat.count Nat.Prime 71 = 19 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_20 : Nat.nth Nat.Prime 20 = 73 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 73) (by norm_num)
  rw [show Nat.count Nat.Prime 73 = 20 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_21 : Nat.nth Nat.Prime 21 = 79 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 79) (by norm_num)
  rw [show Nat.count Nat.Prime 79 = 21 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_22 : Nat.nth Nat.Prime 22 = 83 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 83) (by norm_num)
  rw [show Nat.count Nat.Prime 83 = 22 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_23 : Nat.nth Nat.Prime 23 = 89 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 89) (by norm_num)
  rw [show Nat.count Nat.Prime 89 = 23 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_24 : Nat.nth Nat.Prime 24 = 97 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 97) (by norm_num)
  rw [show Nat.count Nat.Prime 97 = 24 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_25 : Nat.nth Nat.Prime 25 = 101 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 101) (by norm_num)
  rw [show Nat.count Nat.Prime 101 = 25 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_26 : Nat.nth Nat.Prime 26 = 103 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 103) (by norm_num)
  rw [show Nat.count Nat.Prime 103 = 26 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_27 : Nat.nth Nat.Prime 27 = 107 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 107) (by norm_num)
  rw [show Nat.count Nat.Prime 107 = 27 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_28 : Nat.nth Nat.Prime 28 = 109 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 109) (by norm_num)
  rw [show Nat.count Nat.Prime 109 = 28 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_29 : Nat.nth Nat.Prime 29 = 113 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 113) (by norm_num)
  rw [show Nat.count Nat.Prime 113 = 29 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_30 : Nat.nth Nat.Prime 30 = 127 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 127) (by norm_num)
  rw [show Nat.count Nat.Prime 127 = 30 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_31 : Nat.nth Nat.Prime 31 = 131 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 131) (by norm_num)
  rw [show Nat.count Nat.Prime 131 = 31 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_32 : Nat.nth Nat.Prime 32 = 137 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 137) (by norm_num)
  rw [show Nat.count Nat.Prime 137 = 32 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_33 : Nat.nth Nat.Prime 33 = 139 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 139) (by norm_num)
  rw [show Nat.count Nat.Prime 139 = 33 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_34 : Nat.nth Nat.Prime 34 = 149 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 149) (by norm_num)
  rw [show Nat.count Nat.Prime 149 = 34 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_35 : Nat.nth Nat.Prime 35 = 151 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 151) (by norm_num)
  rw [show Nat.count Nat.Prime 151 = 35 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_36 : Nat.nth Nat.Prime 36 = 157 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 157) (by norm_num)
  rw [show Nat.count Nat.Prime 157 = 36 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_37 : Nat.nth Nat.Prime 37 = 163 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 163) (by norm_num)
  rw [show Nat.count Nat.Prime 163 = 37 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_38 : Nat.nth Nat.Prime 38 = 167 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 167) (by norm_num)
  rw [show Nat.count Nat.Prime 167 = 38 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_39 : Nat.nth Nat.Prime 39 = 173 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 173) (by norm_num)
  rw [show Nat.count Nat.Prime 173 = 39 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_40 : Nat.nth Nat.Prime 40 = 179 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 179) (by norm_num)
  rw [show Nat.count Nat.Prime 179 = 40 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_41 : Nat.nth Nat.Prime 41 = 181 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 181) (by norm_num)
  rw [show Nat.count Nat.Prime 181 = 41 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_42 : Nat.nth Nat.Prime 42 = 191 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 191) (by norm_num)
  rw [show Nat.count Nat.Prime 191 = 42 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_43 : Nat.nth Nat.Prime 43 = 193 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 193) (by norm_num)
  rw [show Nat.count Nat.Prime 193 = 43 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_44 : Nat.nth Nat.Prime 44 = 197 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num)
  rw [show Nat.count Nat.Prime 197 = 44 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_45 : Nat.nth Nat.Prime 45 = 199 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 199) (by norm_num)
  rw [show Nat.count Nat.Prime 199 = 45 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_46 : Nat.nth Nat.Prime 46 = 211 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 211) (by norm_num)
  rw [show Nat.count Nat.Prime 211 = 46 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_47 : Nat.nth Nat.Prime 47 = 223 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 223) (by norm_num)
  rw [show Nat.count Nat.Prime 223 = 47 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_48 : Nat.nth Nat.Prime 48 = 227 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 227) (by norm_num)
  rw [show Nat.count Nat.Prime 227 = 48 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_49 : Nat.nth Nat.Prime 49 = 229 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 229) (by norm_num)
  rw [show Nat.count Nat.Prime 229 = 49 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_50 : Nat.nth Nat.Prime 50 = 233 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 233) (by norm_num)
  rw [show Nat.count Nat.Prime 233 = 50 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_51 : Nat.nth Nat.Prime 51 = 239 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 239) (by norm_num)
  rw [show Nat.count Nat.Prime 239 = 51 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_52 : Nat.nth Nat.Prime 52 = 241 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 241) (by norm_num)
  rw [show Nat.count Nat.Prime 241 = 52 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_53 : Nat.nth Nat.Prime 53 = 251 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 251) (by norm_num)
  rw [show Nat.count Nat.Prime 251 = 53 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_54 : Nat.nth Nat.Prime 54 = 257 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 257) (by norm_num)
  rw [show Nat.count Nat.Prime 257 = 54 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_55 : Nat.nth Nat.Prime 55 = 263 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 263) (by norm_num)
  rw [show Nat.count Nat.Prime 263 = 55 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_56 : Nat.nth Nat.Prime 56 = 269 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 269) (by norm_num)
  rw [show Nat.count Nat.Prime 269 = 56 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_57 : Nat.nth Nat.Prime 57 = 271 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 271) (by norm_num)
  rw [show Nat.count Nat.Prime 271 = 57 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_58 : Nat.nth Nat.Prime 58 = 277 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 277) (by norm_num)
  rw [show Nat.count Nat.Prime 277 = 58 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_59 : Nat.nth Nat.Prime 59 = 281 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 281) (by norm_num)
  rw [show Nat.count Nat.Prime 281 = 59 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_60 : Nat.nth Nat.Prime 60 = 283 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 283) (by norm_num)
  rw [show Nat.count Nat.Prime 283 = 60 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_61 : Nat.nth Nat.Prime 61 = 293 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 293) (by norm_num)
  rw [show Nat.count Nat.Prime 293 = 61 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_62 : Nat.nth Nat.Prime 62 = 307 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 307) (by norm_num)
  rw [show Nat.count Nat.Prime 307 = 62 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
theorem nthp_63 : Nat.nth Nat.Prime 63 = 311 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 311) (by norm_num)
  rw [show Nat.count Nat.Prime 311 = 63 from by decide] at h
  exact h

set_option maxRecDepth 100000 in
@[simp] theorem val_1 : primeDifference 1 = 2 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_2 : primeDifference 2 = 1 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_3 : primeDifference 3 = 1 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_4 : primeDifference 4 = -1 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_5 : primeDifference 5 = 3 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_6 : primeDifference 6 = -9 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_7 : primeDifference 7 = 23 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_8 : primeDifference 8 = -53 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_9 : primeDifference 9 = 115 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_10 : primeDifference 10 = -237 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_11 : primeDifference 11 = 457 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_12 : primeDifference 12 = -801 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_13 : primeDifference 13 = 1213 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_14 : primeDifference 14 = -1389 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_15 : primeDifference 15 = 445 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_16 : primeDifference 16 = 3667 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_17 : primeDifference 17 = -15081 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_18 : primeDifference 18 = 41335 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_19 : primeDifference 19 = -95059 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_20 : primeDifference 20 = 195769 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_21 : primeDifference 21 = -370803 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_22 : primeDifference 22 = 652463 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_23 : primeDifference 23 = -1063359 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_24 : primeDifference 24 = 1570205 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_25 : primeDifference 25 = -1961755 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_26 : primeDifference 26 = 1560269 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_27 : primeDifference 27 = 1401991 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_28 : primeDifference 28 = -11023119 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_29 : primeDifference 29 = 36000427 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_30 : primeDifference 30 = -93408425 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_31 : primeDifference 31 = 214275735 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_32 : primeDifference 32 = -450374071 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_33 : primeDifference 33 = 879254493 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_34 : primeDifference 34 = -1599245737 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_35 : primeDifference 35 = 2695465017 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_36 : primeDifference 36 = -4138070309 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_37 : primeDifference 37 = 5539281131 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_38 : primeDifference 38 = -5638459365 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_39 : primeDifference 39 = 1297912865 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_40 : primeDifference 40 = 14316800203 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_41 : primeDifference 41 = -54761368631 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_42 : primeDifference 42 = 144675296175 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_43 : primeDifference 43 = -324157405863 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_44 : primeDifference 44 = 646614603235 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_45 : primeDifference 45 = -1147713387685 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_46 : primeDifference 46 = 1719175862255 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_47 : primeDifference 47 = -1706793290447 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_48 : primeDifference 48 = -1232280135879 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_49 : primeDifference 49 = 14158061546729 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_50 : primeDifference 50 = -56482377879953 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_51 : primeDifference 51 = 178475948471383 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_52 : primeDifference 52 = -504699295169187 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_53 : primeDifference 53 = 1333118372089163 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_54 : primeDifference 54 = -3355801974433901 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_55 : primeDifference 55 = 8139610206764913 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_56 : primeDifference 56 = -19152395561809731 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_57 : primeDifference 57 = 43914118967759469 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55, nthp_56]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_58 : primeDifference 58 = -98431337924435703 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55, nthp_56, nthp_57]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_59 : primeDifference 59 = 216201028732389905 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55, nthp_56, nthp_57, nthp_58]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_60 : primeDifference 60 = -466243975402602497 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55, nthp_56, nthp_57, nthp_58, nthp_59]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_61 : primeDifference 61 = 988790888880749701 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55, nthp_56, nthp_57, nthp_58, nthp_59, nthp_60]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_62 : primeDifference 62 = -2065180783173530097 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55, nthp_56, nthp_57, nthp_58, nthp_59, nthp_60, nthp_61]
  decide

set_option maxRecDepth 100000 in
@[simp] theorem val_63 : primeDifference 63 = 4253644026315786485 := by
  simp only [primeDifference, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, nthp_0, nthp_1, nthp_2, nthp_3, nthp_4, nthp_5, nthp_6, nthp_7, nthp_8, nthp_9, nthp_10, nthp_11, nthp_12, nthp_13, nthp_14, nthp_15, nthp_16, nthp_17, nthp_18, nthp_19, nthp_20, nthp_21, nthp_22, nthp_23, nthp_24, nthp_25, nthp_26, nthp_27, nthp_28, nthp_29, nthp_30, nthp_31, nthp_32, nthp_33, nthp_34, nthp_35, nthp_36, nthp_37, nthp_38, nthp_39, nthp_40, nthp_41, nthp_42, nthp_43, nthp_44, nthp_45, nthp_46, nthp_47, nthp_48, nthp_49, nthp_50, nthp_51, nthp_52, nthp_53, nthp_54, nthp_55, nthp_56, nthp_57, nthp_58, nthp_59, nthp_60, nthp_61, nthp_62]
  decide

theorem window (k : ℕ) (hk : k ≤ 57) : 0 < primeDifference (k + 1) ∨ 0 < primeDifference (k + 2) ∨ 0 < primeDifference (k + 3) := by
  interval_cases k <;> simp

def H1 : Prop := ∀ a b : ℕ, consecutiveTerms a b → b ≤ 60 → b - a = 1 ∨ b - a = 2 ∨ b - a = 3

def H2 : Prop := ∀ a b : ℕ, consecutiveTerms a b → 60 < b → b - a = 1 ∨ b - a = 2 ∨ b - a = 3

theorem h1 : H1 := by
  intro a b hc hb
  obtain ⟨ha, hbpos, hab, hnext⟩ := hc
  by_cases hle : b ≤ a + 3
  · omega
  · exfalso
    have hwin := window a (by omega)
    rcases hwin with h | h | h
    · exact hnext (a+1) (by omega) (by omega) ⟨by omega, h⟩
    · exact hnext (a+2) (by omega) (by omega) ⟨by omega, h⟩
    · exact hnext (a+3) (by omega) (by omega) ⟨by omega, h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258037.main := by
  intro h1 h2 a b hc
  by_cases hb : b ≤ 60
  · exact h1 a b hc hb
  · exact h2 a b hc (by omega)

end OMA.R_oeis_a258037_R1
