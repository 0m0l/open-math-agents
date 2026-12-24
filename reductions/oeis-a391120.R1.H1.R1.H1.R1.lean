import OMAReductions.R_oeis_a391120_R1_H1_R1
import Mathlib

/-
  Every n ≤ 1300 satisfies the claim H1 of oeis-a391120.R1.H1.R1, by explicit witnesses.
  The leftover is every n > 1300.
-/

namespace OMA.R_oeis_a391120_R1_H1_R1_H1_R1

private theorem exists_3 (hc0 : 2 < 3) (hc1 : 3 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 3 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (3 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_4 (hc0 : 2 < 4) (hc1 : 4 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 4 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (4 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_5 (hc0 : 2 < 5) (hc1 : 5 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 5 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (5 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_6 (hc0 : 2 < 6) (hc1 : 6 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 6 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (6 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_7 (hc0 : 2 < 7) (hc1 : 7 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 7 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (7 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_8 (hc0 : 2 < 8) (hc1 : 8 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 8 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (8 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_9 (hc0 : 2 < 9) (hc1 : 9 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 9 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (9 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_10 (hc0 : 2 < 10) (hc1 : 10 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 10 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (10 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_11 (hc0 : 2 < 11) (hc1 : 11 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 11 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (11 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_12 (hc0 : 2 < 12) (hc1 : 12 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 12 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (12 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_13 (hc0 : 2 < 13) (hc1 : 13 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 13 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (13 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_14 (hc0 : 2 < 14) (hc1 : 14 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 14 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (14 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_15 (hc0 : 2 < 15) (hc1 : 15 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 15 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (15 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_16 (hc0 : 2 < 16) (hc1 : 16 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 16 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (16 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_17 (hc0 : 2 < 17) (hc1 : 17 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 17 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (17 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_18 (hc0 : 2 < 18) (hc1 : 18 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 18 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (18 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_19 (hc0 : 2 < 19) (hc1 : 19 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 19 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (19 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_20 (hc0 : 2 < 20) (hc1 : 20 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 20 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (20 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_21 (hc0 : 2 < 21) (hc1 : 21 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 21 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (21 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_22 (hc0 : 2 < 22) (hc1 : 22 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 22 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (22 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_23 (hc0 : 2 < 23) (hc1 : 23 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 23 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (23 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_24 (hc0 : 2 < 24) (hc1 : 24 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 24 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (24 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_25 (hc0 : 2 < 25) (hc1 : 25 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 25 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (25 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_26 (hc0 : 2 < 26) (hc1 : 26 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 26 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (26 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_27 (hc0 : 2 < 27) (hc1 : 27 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 27 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (27 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_28 (hc0 : 2 < 28) (hc1 : 28 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 28 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (28 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_29 (hc0 : 2 < 29) (hc1 : 29 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 29 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (29 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_30 (hc0 : 2 < 30) (hc1 : 30 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 30 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (30 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_31 (hc0 : 2 < 31) (hc1 : 31 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 31 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (31 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_32 (hc0 : 2 < 32) (hc1 : 32 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 32 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (32 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_33 (hc0 : 2 < 33) (hc1 : 33 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 33 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (33 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_34 (hc0 : 2 < 34) (hc1 : 34 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 34 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (34 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_35 (hc0 : 2 < 35) (hc1 : 35 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 35 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (35 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_36 (hc0 : 2 < 36) (hc1 : 36 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 36 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (36 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_37 (hc0 : 2 < 37) (hc1 : 37 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 37 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (37 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_38 (hc0 : 2 < 38) (hc1 : 38 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 38 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (38 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_39 (hc0 : 2 < 39) (hc1 : 39 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 39 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (39 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_40 (hc0 : 2 < 40) (hc1 : 40 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 40 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (40 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_41 (hc0 : 2 < 41) (hc1 : 41 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 41 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (41 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_42 (hc0 : 2 < 42) (hc1 : 42 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 42 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (42 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_43 (hc0 : 2 < 43) (hc1 : 43 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 43 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (43 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_44 (hc0 : 2 < 44) (hc1 : 44 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 44 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (44 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_45 (hc0 : 2 < 45) (hc1 : 45 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 45 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (45 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_46 (hc0 : 2 < 46) (hc1 : 46 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 46 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (46 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_47 (hc0 : 2 < 47) (hc1 : 47 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 47 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (47 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_48 (hc0 : 2 < 48) (hc1 : 48 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 48 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (48 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_49 (hc0 : 2 < 49) (hc1 : 49 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 49 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (49 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_50 (hc0 : 2 < 50) (hc1 : 50 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 50 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (50 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_51 (hc0 : 2 < 51) (hc1 : 51 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 51 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (51 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_52 (hc0 : 2 < 52) (hc1 : 52 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 52 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (52 ^ k) :=
  by exact ⟨6, by norm_num, by decide⟩
private theorem exists_53 (hc0 : 2 < 53) (hc1 : 53 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 53 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (53 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_54 (hc0 : 2 < 54) (hc1 : 54 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 54 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (54 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_55 (hc0 : 2 < 55) (hc1 : 55 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 55 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (55 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_56 (hc0 : 2 < 56) (hc1 : 56 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 56 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (56 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_57 (hc0 : 2 < 57) (hc1 : 57 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 57 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (57 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_58 (hc0 : 2 < 58) (hc1 : 58 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 58 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (58 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_59 (hc0 : 2 < 59) (hc1 : 59 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 59 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (59 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_60 (hc0 : 2 < 60) (hc1 : 60 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 60 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (60 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_61 (hc0 : 2 < 61) (hc1 : 61 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 61 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (61 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_62 (hc0 : 2 < 62) (hc1 : 62 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 62 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (62 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_63 (hc0 : 2 < 63) (hc1 : 63 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 63 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (63 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_64 (hc0 : 2 < 64) (hc1 : 64 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 64 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (64 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_65 (hc0 : 2 < 65) (hc1 : 65 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 65 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (65 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_66 (hc0 : 2 < 66) (hc1 : 66 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 66 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (66 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_67 (hc0 : 2 < 67) (hc1 : 67 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 67 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (67 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_68 (hc0 : 2 < 68) (hc1 : 68 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 68 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (68 ^ k) :=
  by exact ⟨5, by norm_num, by decide⟩
private theorem exists_69 (hc0 : 2 < 69) (hc1 : 69 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 69 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (69 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_70 (hc0 : 2 < 70) (hc1 : 70 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 70 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (70 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_71 (hc0 : 2 < 71) (hc1 : 71 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 71 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (71 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_72 (hc0 : 2 < 72) (hc1 : 72 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 72 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (72 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_73 (hc0 : 2 < 73) (hc1 : 73 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 73 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (73 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_74 (hc0 : 2 < 74) (hc1 : 74 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 74 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (74 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_75 (hc0 : 2 < 75) (hc1 : 75 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 75 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (75 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_76 (hc0 : 2 < 76) (hc1 : 76 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 76 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (76 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_77 (hc0 : 2 < 77) (hc1 : 77 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 77 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (77 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_78 (hc0 : 2 < 78) (hc1 : 78 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 78 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (78 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_79 (hc0 : 2 < 79) (hc1 : 79 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 79 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (79 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_80 (hc0 : 2 < 80) (hc1 : 80 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 80 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (80 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_81 (hc0 : 2 < 81) (hc1 : 81 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 81 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (81 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_82 (hc0 : 2 < 82) (hc1 : 82 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 82 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (82 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_83 (hc0 : 2 < 83) (hc1 : 83 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 83 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (83 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_84 (hc0 : 2 < 84) (hc1 : 84 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 84 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (84 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_85 (hc0 : 2 < 85) (hc1 : 85 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 85 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (85 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_86 (hc0 : 2 < 86) (hc1 : 86 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 86 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (86 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_87 (hc0 : 2 < 87) (hc1 : 87 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 87 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (87 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_88 (hc0 : 2 < 88) (hc1 : 88 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 88 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (88 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_89 (hc0 : 2 < 89) (hc1 : 89 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 89 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (89 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_90 (hc0 : 2 < 90) (hc1 : 90 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 90 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (90 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_91 (hc0 : 2 < 91) (hc1 : 91 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 91 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (91 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_92 (hc0 : 2 < 92) (hc1 : 92 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 92 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (92 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_93 (hc0 : 2 < 93) (hc1 : 93 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 93 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (93 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_94 (hc0 : 2 < 94) (hc1 : 94 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 94 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (94 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_95 (hc0 : 2 < 95) (hc1 : 95 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 95 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (95 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_96 (hc0 : 2 < 96) (hc1 : 96 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 96 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (96 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_97 (hc0 : 2 < 97) (hc1 : 97 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 97 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (97 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_98 (hc0 : 2 < 98) (hc1 : 98 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 98 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (98 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_99 (hc0 : 2 < 99) (hc1 : 99 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 99 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (99 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_100 (hc0 : 2 < 100) (hc1 : 100 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 100 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (100 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_101 (hc0 : 2 < 101) (hc1 : 101 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 101 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (101 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_102 (hc0 : 2 < 102) (hc1 : 102 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 102 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (102 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_103 (hc0 : 2 < 103) (hc1 : 103 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 103 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (103 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_104 (hc0 : 2 < 104) (hc1 : 104 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 104 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (104 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_105 (hc0 : 2 < 105) (hc1 : 105 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 105 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (105 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_106 (hc0 : 2 < 106) (hc1 : 106 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 106 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (106 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_107 (hc0 : 2 < 107) (hc1 : 107 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 107 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (107 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_108 (hc0 : 2 < 108) (hc1 : 108 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 108 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (108 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_109 (hc0 : 2 < 109) (hc1 : 109 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 109 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (109 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_110 (hc0 : 2 < 110) (hc1 : 110 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 110 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (110 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_111 (hc0 : 2 < 111) (hc1 : 111 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 111 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (111 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_112 (hc0 : 2 < 112) (hc1 : 112 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 112 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (112 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_113 (hc0 : 2 < 113) (hc1 : 113 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 113 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (113 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_114 (hc0 : 2 < 114) (hc1 : 114 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 114 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (114 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_115 (hc0 : 2 < 115) (hc1 : 115 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 115 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (115 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_116 (hc0 : 2 < 116) (hc1 : 116 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 116 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (116 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_117 (hc0 : 2 < 117) (hc1 : 117 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 117 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (117 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_118 (hc0 : 2 < 118) (hc1 : 118 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 118 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (118 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_119 (hc0 : 2 < 119) (hc1 : 119 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 119 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (119 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_120 (hc0 : 2 < 120) (hc1 : 120 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 120 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (120 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_121 (hc0 : 2 < 121) (hc1 : 121 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 121 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (121 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_122 (hc0 : 2 < 122) (hc1 : 122 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 122 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (122 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_123 (hc0 : 2 < 123) (hc1 : 123 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 123 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (123 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_124 (hc0 : 2 < 124) (hc1 : 124 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 124 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (124 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_125 (hc0 : 2 < 125) (hc1 : 125 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 125 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (125 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_126 (hc0 : 2 < 126) (hc1 : 126 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 126 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (126 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_127 (hc0 : 2 < 127) (hc1 : 127 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 127 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (127 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_128 (hc0 : 2 < 128) (hc1 : 128 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 128 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (128 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_129 (hc0 : 2 < 129) (hc1 : 129 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 129 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (129 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_130 (hc0 : 2 < 130) (hc1 : 130 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 130 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (130 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_131 (hc0 : 2 < 131) (hc1 : 131 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 131 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (131 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_132 (hc0 : 2 < 132) (hc1 : 132 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 132 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (132 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_133 (hc0 : 2 < 133) (hc1 : 133 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 133 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (133 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_134 (hc0 : 2 < 134) (hc1 : 134 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 134 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (134 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_135 (hc0 : 2 < 135) (hc1 : 135 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 135 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (135 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_136 (hc0 : 2 < 136) (hc1 : 136 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 136 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (136 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_137 (hc0 : 2 < 137) (hc1 : 137 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 137 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (137 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_138 (hc0 : 2 < 138) (hc1 : 138 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 138 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (138 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_139 (hc0 : 2 < 139) (hc1 : 139 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 139 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (139 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_140 (hc0 : 2 < 140) (hc1 : 140 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 140 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (140 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_141 (hc0 : 2 < 141) (hc1 : 141 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 141 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (141 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_142 (hc0 : 2 < 142) (hc1 : 142 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 142 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (142 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_143 (hc0 : 2 < 143) (hc1 : 143 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 143 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (143 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_144 (hc0 : 2 < 144) (hc1 : 144 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 144 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (144 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_145 (hc0 : 2 < 145) (hc1 : 145 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 145 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (145 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_146 (hc0 : 2 < 146) (hc1 : 146 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 146 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (146 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_147 (hc0 : 2 < 147) (hc1 : 147 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 147 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (147 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_148 (hc0 : 2 < 148) (hc1 : 148 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 148 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (148 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_149 (hc0 : 2 < 149) (hc1 : 149 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 149 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (149 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_150 (hc0 : 2 < 150) (hc1 : 150 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 150 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (150 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_151 (hc0 : 2 < 151) (hc1 : 151 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 151 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (151 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_152 (hc0 : 2 < 152) (hc1 : 152 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 152 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (152 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_153 (hc0 : 2 < 153) (hc1 : 153 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 153 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (153 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_154 (hc0 : 2 < 154) (hc1 : 154 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 154 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (154 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_155 (hc0 : 2 < 155) (hc1 : 155 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 155 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (155 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_156 (hc0 : 2 < 156) (hc1 : 156 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 156 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (156 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_157 (hc0 : 2 < 157) (hc1 : 157 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 157 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (157 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_158 (hc0 : 2 < 158) (hc1 : 158 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 158 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (158 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_159 (hc0 : 2 < 159) (hc1 : 159 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 159 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (159 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_160 (hc0 : 2 < 160) (hc1 : 160 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 160 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (160 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_161 (hc0 : 2 < 161) (hc1 : 161 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 161 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (161 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_162 (hc0 : 2 < 162) (hc1 : 162 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 162 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (162 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_163 (hc0 : 2 < 163) (hc1 : 163 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 163 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (163 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_164 (hc0 : 2 < 164) (hc1 : 164 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 164 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (164 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_165 (hc0 : 2 < 165) (hc1 : 165 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 165 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (165 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_166 (hc0 : 2 < 166) (hc1 : 166 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 166 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (166 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_167 (hc0 : 2 < 167) (hc1 : 167 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 167 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (167 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_168 (hc0 : 2 < 168) (hc1 : 168 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 168 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (168 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_169 (hc0 : 2 < 169) (hc1 : 169 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 169 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (169 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_170 (hc0 : 2 < 170) (hc1 : 170 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 170 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (170 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_171 (hc0 : 2 < 171) (hc1 : 171 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 171 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (171 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_172 (hc0 : 2 < 172) (hc1 : 172 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 172 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (172 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_173 (hc0 : 2 < 173) (hc1 : 173 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 173 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (173 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_174 (hc0 : 2 < 174) (hc1 : 174 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 174 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (174 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_175 (hc0 : 2 < 175) (hc1 : 175 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 175 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (175 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_176 (hc0 : 2 < 176) (hc1 : 176 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 176 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (176 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_177 (hc0 : 2 < 177) (hc1 : 177 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 177 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (177 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_178 (hc0 : 2 < 178) (hc1 : 178 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 178 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (178 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_179 (hc0 : 2 < 179) (hc1 : 179 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 179 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (179 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_180 (hc0 : 2 < 180) (hc1 : 180 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 180 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (180 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_181 (hc0 : 2 < 181) (hc1 : 181 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 181 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (181 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_182 (hc0 : 2 < 182) (hc1 : 182 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 182 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (182 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_183 (hc0 : 2 < 183) (hc1 : 183 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 183 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (183 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_184 (hc0 : 2 < 184) (hc1 : 184 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 184 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (184 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_185 (hc0 : 2 < 185) (hc1 : 185 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 185 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (185 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_186 (hc0 : 2 < 186) (hc1 : 186 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 186 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (186 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_187 (hc0 : 2 < 187) (hc1 : 187 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 187 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (187 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_188 (hc0 : 2 < 188) (hc1 : 188 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 188 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (188 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_189 (hc0 : 2 < 189) (hc1 : 189 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 189 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (189 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_190 (hc0 : 2 < 190) (hc1 : 190 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 190 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (190 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_191 (hc0 : 2 < 191) (hc1 : 191 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 191 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (191 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_192 (hc0 : 2 < 192) (hc1 : 192 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 192 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (192 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_193 (hc0 : 2 < 193) (hc1 : 193 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 193 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (193 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_194 (hc0 : 2 < 194) (hc1 : 194 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 194 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (194 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_195 (hc0 : 2 < 195) (hc1 : 195 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 195 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (195 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_196 (hc0 : 2 < 196) (hc1 : 196 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 196 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (196 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_197 (hc0 : 2 < 197) (hc1 : 197 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 197 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (197 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_198 (hc0 : 2 < 198) (hc1 : 198 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 198 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (198 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_199 (hc0 : 2 < 199) (hc1 : 199 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 199 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (199 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_200 (hc0 : 2 < 200) (hc1 : 200 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 200 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (200 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_201 (hc0 : 2 < 201) (hc1 : 201 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 201 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (201 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_202 (hc0 : 2 < 202) (hc1 : 202 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 202 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (202 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_203 (hc0 : 2 < 203) (hc1 : 203 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 203 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (203 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_204 (hc0 : 2 < 204) (hc1 : 204 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 204 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (204 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_205 (hc0 : 2 < 205) (hc1 : 205 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 205 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (205 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_206 (hc0 : 2 < 206) (hc1 : 206 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 206 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (206 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_207 (hc0 : 2 < 207) (hc1 : 207 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 207 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (207 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_208 (hc0 : 2 < 208) (hc1 : 208 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 208 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (208 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_209 (hc0 : 2 < 209) (hc1 : 209 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 209 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (209 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_210 (hc0 : 2 < 210) (hc1 : 210 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 210 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (210 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_211 (hc0 : 2 < 211) (hc1 : 211 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 211 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (211 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_212 (hc0 : 2 < 212) (hc1 : 212 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 212 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (212 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_213 (hc0 : 2 < 213) (hc1 : 213 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 213 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (213 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_214 (hc0 : 2 < 214) (hc1 : 214 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 214 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (214 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_215 (hc0 : 2 < 215) (hc1 : 215 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 215 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (215 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_216 (hc0 : 2 < 216) (hc1 : 216 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 216 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (216 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_217 (hc0 : 2 < 217) (hc1 : 217 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 217 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (217 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_218 (hc0 : 2 < 218) (hc1 : 218 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 218 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (218 ^ k) :=
  by exact ⟨5, by norm_num, by decide⟩
private theorem exists_219 (hc0 : 2 < 219) (hc1 : 219 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 219 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (219 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_220 (hc0 : 2 < 220) (hc1 : 220 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 220 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (220 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_221 (hc0 : 2 < 221) (hc1 : 221 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 221 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (221 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_222 (hc0 : 2 < 222) (hc1 : 222 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 222 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (222 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_223 (hc0 : 2 < 223) (hc1 : 223 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 223 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (223 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_224 (hc0 : 2 < 224) (hc1 : 224 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 224 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (224 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_225 (hc0 : 2 < 225) (hc1 : 225 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 225 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (225 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_226 (hc0 : 2 < 226) (hc1 : 226 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 226 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (226 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_227 (hc0 : 2 < 227) (hc1 : 227 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 227 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (227 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_228 (hc0 : 2 < 228) (hc1 : 228 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 228 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (228 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_229 (hc0 : 2 < 229) (hc1 : 229 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 229 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (229 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_230 (hc0 : 2 < 230) (hc1 : 230 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 230 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (230 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_231 (hc0 : 2 < 231) (hc1 : 231 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 231 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (231 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_232 (hc0 : 2 < 232) (hc1 : 232 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 232 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (232 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_233 (hc0 : 2 < 233) (hc1 : 233 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 233 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (233 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_234 (hc0 : 2 < 234) (hc1 : 234 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 234 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (234 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_235 (hc0 : 2 < 235) (hc1 : 235 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 235 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (235 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_236 (hc0 : 2 < 236) (hc1 : 236 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 236 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (236 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_237 (hc0 : 2 < 237) (hc1 : 237 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 237 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (237 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_238 (hc0 : 2 < 238) (hc1 : 238 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 238 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (238 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_239 (hc0 : 2 < 239) (hc1 : 239 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 239 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (239 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_240 (hc0 : 2 < 240) (hc1 : 240 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 240 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (240 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_241 (hc0 : 2 < 241) (hc1 : 241 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 241 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (241 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_242 (hc0 : 2 < 242) (hc1 : 242 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 242 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (242 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_243 (hc0 : 2 < 243) (hc1 : 243 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 243 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (243 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_244 (hc0 : 2 < 244) (hc1 : 244 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 244 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (244 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_245 (hc0 : 2 < 245) (hc1 : 245 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 245 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (245 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_246 (hc0 : 2 < 246) (hc1 : 246 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 246 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (246 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_247 (hc0 : 2 < 247) (hc1 : 247 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 247 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (247 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_248 (hc0 : 2 < 248) (hc1 : 248 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 248 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (248 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_249 (hc0 : 2 < 249) (hc1 : 249 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 249 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (249 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_250 (hc0 : 2 < 250) (hc1 : 250 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 250 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (250 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_251 (hc0 : 2 < 251) (hc1 : 251 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 251 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (251 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_252 (hc0 : 2 < 252) (hc1 : 252 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 252 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (252 ^ k) :=
  by exact ⟨6, by norm_num, by decide⟩
private theorem exists_253 (hc0 : 2 < 253) (hc1 : 253 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 253 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (253 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_254 (hc0 : 2 < 254) (hc1 : 254 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 254 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (254 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_255 (hc0 : 2 < 255) (hc1 : 255 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 255 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (255 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_256 (hc0 : 2 < 256) (hc1 : 256 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 256 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (256 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_257 (hc0 : 2 < 257) (hc1 : 257 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 257 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (257 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_258 (hc0 : 2 < 258) (hc1 : 258 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 258 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (258 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_259 (hc0 : 2 < 259) (hc1 : 259 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 259 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (259 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_260 (hc0 : 2 < 260) (hc1 : 260 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 260 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (260 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_261 (hc0 : 2 < 261) (hc1 : 261 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 261 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (261 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_262 (hc0 : 2 < 262) (hc1 : 262 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 262 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (262 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_263 (hc0 : 2 < 263) (hc1 : 263 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 263 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (263 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_264 (hc0 : 2 < 264) (hc1 : 264 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 264 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (264 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_265 (hc0 : 2 < 265) (hc1 : 265 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 265 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (265 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_266 (hc0 : 2 < 266) (hc1 : 266 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 266 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (266 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_267 (hc0 : 2 < 267) (hc1 : 267 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 267 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (267 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_268 (hc0 : 2 < 268) (hc1 : 268 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 268 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (268 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_269 (hc0 : 2 < 269) (hc1 : 269 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 269 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (269 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_270 (hc0 : 2 < 270) (hc1 : 270 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 270 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (270 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_271 (hc0 : 2 < 271) (hc1 : 271 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 271 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (271 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_272 (hc0 : 2 < 272) (hc1 : 272 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 272 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (272 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_273 (hc0 : 2 < 273) (hc1 : 273 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 273 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (273 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_274 (hc0 : 2 < 274) (hc1 : 274 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 274 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (274 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_275 (hc0 : 2 < 275) (hc1 : 275 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 275 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (275 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_276 (hc0 : 2 < 276) (hc1 : 276 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 276 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (276 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_277 (hc0 : 2 < 277) (hc1 : 277 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 277 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (277 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_278 (hc0 : 2 < 278) (hc1 : 278 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 278 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (278 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_279 (hc0 : 2 < 279) (hc1 : 279 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 279 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (279 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_280 (hc0 : 2 < 280) (hc1 : 280 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 280 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (280 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_281 (hc0 : 2 < 281) (hc1 : 281 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 281 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (281 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_282 (hc0 : 2 < 282) (hc1 : 282 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 282 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (282 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_283 (hc0 : 2 < 283) (hc1 : 283 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 283 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (283 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_284 (hc0 : 2 < 284) (hc1 : 284 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 284 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (284 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_285 (hc0 : 2 < 285) (hc1 : 285 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 285 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (285 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_286 (hc0 : 2 < 286) (hc1 : 286 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 286 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (286 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_287 (hc0 : 2 < 287) (hc1 : 287 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 287 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (287 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_288 (hc0 : 2 < 288) (hc1 : 288 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 288 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (288 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_289 (hc0 : 2 < 289) (hc1 : 289 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 289 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (289 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_290 (hc0 : 2 < 290) (hc1 : 290 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 290 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (290 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_291 (hc0 : 2 < 291) (hc1 : 291 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 291 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (291 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_292 (hc0 : 2 < 292) (hc1 : 292 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 292 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (292 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_293 (hc0 : 2 < 293) (hc1 : 293 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 293 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (293 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_294 (hc0 : 2 < 294) (hc1 : 294 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 294 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (294 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_295 (hc0 : 2 < 295) (hc1 : 295 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 295 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (295 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_296 (hc0 : 2 < 296) (hc1 : 296 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 296 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (296 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_297 (hc0 : 2 < 297) (hc1 : 297 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 297 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (297 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_298 (hc0 : 2 < 298) (hc1 : 298 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 298 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (298 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_299 (hc0 : 2 < 299) (hc1 : 299 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 299 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (299 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_300 (hc0 : 2 < 300) (hc1 : 300 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 300 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (300 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_301 (hc0 : 2 < 301) (hc1 : 301 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 301 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (301 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_302 (hc0 : 2 < 302) (hc1 : 302 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 302 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (302 ^ k) :=
  by exact ⟨2, by norm_num, by decide⟩
private theorem exists_303 (hc0 : 2 < 303) (hc1 : 303 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 303 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (303 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_304 (hc0 : 2 < 304) (hc1 : 304 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 304 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (304 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_305 (hc0 : 2 < 305) (hc1 : 305 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 305 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (305 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_306 (hc0 : 2 < 306) (hc1 : 306 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 306 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (306 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_307 (hc0 : 2 < 307) (hc1 : 307 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 307 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (307 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_308 (hc0 : 2 < 308) (hc1 : 308 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 308 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (308 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_309 (hc0 : 2 < 309) (hc1 : 309 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 309 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (309 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_310 (hc0 : 2 < 310) (hc1 : 310 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 310 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (310 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_311 (hc0 : 2 < 311) (hc1 : 311 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 311 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (311 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_312 (hc0 : 2 < 312) (hc1 : 312 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 312 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (312 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_313 (hc0 : 2 < 313) (hc1 : 313 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 313 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (313 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_314 (hc0 : 2 < 314) (hc1 : 314 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 314 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (314 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_315 (hc0 : 2 < 315) (hc1 : 315 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 315 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (315 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_316 (hc0 : 2 < 316) (hc1 : 316 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 316 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (316 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_317 (hc0 : 2 < 317) (hc1 : 317 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 317 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (317 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_318 (hc0 : 2 < 318) (hc1 : 318 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 318 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (318 ^ k) :=
  by exact ⟨7, by norm_num, by decide⟩
private theorem exists_319 (hc0 : 2 < 319) (hc1 : 319 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 319 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (319 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_320 (hc0 : 2 < 320) (hc1 : 320 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 320 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (320 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_321 (hc0 : 2 < 321) (hc1 : 321 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 321 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (321 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_322 (hc0 : 2 < 322) (hc1 : 322 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 322 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (322 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_323 (hc0 : 2 < 323) (hc1 : 323 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 323 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (323 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_324 (hc0 : 2 < 324) (hc1 : 324 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 324 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (324 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_325 (hc0 : 2 < 325) (hc1 : 325 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 325 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (325 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_326 (hc0 : 2 < 326) (hc1 : 326 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 326 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (326 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_327 (hc0 : 2 < 327) (hc1 : 327 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 327 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (327 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_328 (hc0 : 2 < 328) (hc1 : 328 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 328 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (328 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_329 (hc0 : 2 < 329) (hc1 : 329 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 329 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (329 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_330 (hc0 : 2 < 330) (hc1 : 330 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 330 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (330 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_331 (hc0 : 2 < 331) (hc1 : 331 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 331 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (331 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_332 (hc0 : 2 < 332) (hc1 : 332 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 332 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (332 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_333 (hc0 : 2 < 333) (hc1 : 333 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 333 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (333 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_334 (hc0 : 2 < 334) (hc1 : 334 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 334 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (334 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_335 (hc0 : 2 < 335) (hc1 : 335 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 335 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (335 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_336 (hc0 : 2 < 336) (hc1 : 336 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 336 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (336 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_337 (hc0 : 2 < 337) (hc1 : 337 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 337 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (337 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_338 (hc0 : 2 < 338) (hc1 : 338 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 338 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (338 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_339 (hc0 : 2 < 339) (hc1 : 339 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 339 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (339 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_340 (hc0 : 2 < 340) (hc1 : 340 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 340 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (340 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_341 (hc0 : 2 < 341) (hc1 : 341 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 341 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (341 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_342 (hc0 : 2 < 342) (hc1 : 342 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 342 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (342 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_343 (hc0 : 2 < 343) (hc1 : 343 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 343 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (343 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_344 (hc0 : 2 < 344) (hc1 : 344 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 344 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (344 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_345 (hc0 : 2 < 345) (hc1 : 345 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 345 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (345 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_346 (hc0 : 2 < 346) (hc1 : 346 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 346 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (346 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_347 (hc0 : 2 < 347) (hc1 : 347 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 347 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (347 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_348 (hc0 : 2 < 348) (hc1 : 348 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 348 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (348 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_349 (hc0 : 2 < 349) (hc1 : 349 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 349 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (349 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_350 (hc0 : 2 < 350) (hc1 : 350 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 350 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (350 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_351 (hc0 : 2 < 351) (hc1 : 351 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 351 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (351 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_352 (hc0 : 2 < 352) (hc1 : 352 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 352 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (352 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_353 (hc0 : 2 < 353) (hc1 : 353 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 353 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (353 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_354 (hc0 : 2 < 354) (hc1 : 354 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 354 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (354 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_355 (hc0 : 2 < 355) (hc1 : 355 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 355 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (355 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_356 (hc0 : 2 < 356) (hc1 : 356 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 356 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (356 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_357 (hc0 : 2 < 357) (hc1 : 357 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 357 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (357 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_358 (hc0 : 2 < 358) (hc1 : 358 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 358 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (358 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_359 (hc0 : 2 < 359) (hc1 : 359 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 359 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (359 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_360 (hc0 : 2 < 360) (hc1 : 360 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 360 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (360 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_361 (hc0 : 2 < 361) (hc1 : 361 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 361 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (361 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_362 (hc0 : 2 < 362) (hc1 : 362 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 362 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (362 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_363 (hc0 : 2 < 363) (hc1 : 363 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 363 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (363 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_364 (hc0 : 2 < 364) (hc1 : 364 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 364 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (364 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_365 (hc0 : 2 < 365) (hc1 : 365 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 365 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (365 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_366 (hc0 : 2 < 366) (hc1 : 366 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 366 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (366 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_367 (hc0 : 2 < 367) (hc1 : 367 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 367 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (367 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_368 (hc0 : 2 < 368) (hc1 : 368 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 368 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (368 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_369 (hc0 : 2 < 369) (hc1 : 369 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 369 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (369 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_370 (hc0 : 2 < 370) (hc1 : 370 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 370 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (370 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_371 (hc0 : 2 < 371) (hc1 : 371 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 371 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (371 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_372 (hc0 : 2 < 372) (hc1 : 372 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 372 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (372 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_373 (hc0 : 2 < 373) (hc1 : 373 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 373 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (373 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_374 (hc0 : 2 < 374) (hc1 : 374 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 374 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (374 ^ k) :=
  by exact ⟨2, by norm_num, by decide⟩
private theorem exists_375 (hc0 : 2 < 375) (hc1 : 375 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 375 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (375 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_376 (hc0 : 2 < 376) (hc1 : 376 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 376 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (376 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_377 (hc0 : 2 < 377) (hc1 : 377 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 377 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (377 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_378 (hc0 : 2 < 378) (hc1 : 378 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 378 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (378 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_379 (hc0 : 2 < 379) (hc1 : 379 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 379 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (379 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_380 (hc0 : 2 < 380) (hc1 : 380 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 380 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (380 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_381 (hc0 : 2 < 381) (hc1 : 381 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 381 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (381 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_382 (hc0 : 2 < 382) (hc1 : 382 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 382 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (382 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_383 (hc0 : 2 < 383) (hc1 : 383 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 383 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (383 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_384 (hc0 : 2 < 384) (hc1 : 384 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 384 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (384 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_385 (hc0 : 2 < 385) (hc1 : 385 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 385 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (385 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_386 (hc0 : 2 < 386) (hc1 : 386 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 386 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (386 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_387 (hc0 : 2 < 387) (hc1 : 387 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 387 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (387 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_388 (hc0 : 2 < 388) (hc1 : 388 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 388 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (388 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_389 (hc0 : 2 < 389) (hc1 : 389 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 389 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (389 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_390 (hc0 : 2 < 390) (hc1 : 390 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 390 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (390 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_391 (hc0 : 2 < 391) (hc1 : 391 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 391 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (391 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_392 (hc0 : 2 < 392) (hc1 : 392 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 392 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (392 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_393 (hc0 : 2 < 393) (hc1 : 393 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 393 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (393 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_394 (hc0 : 2 < 394) (hc1 : 394 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 394 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (394 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_395 (hc0 : 2 < 395) (hc1 : 395 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 395 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (395 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_396 (hc0 : 2 < 396) (hc1 : 396 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 396 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (396 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_397 (hc0 : 2 < 397) (hc1 : 397 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 397 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (397 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_398 (hc0 : 2 < 398) (hc1 : 398 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 398 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (398 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_399 (hc0 : 2 < 399) (hc1 : 399 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 399 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (399 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_400 (hc0 : 2 < 400) (hc1 : 400 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 400 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (400 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_401 (hc0 : 2 < 401) (hc1 : 401 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 401 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (401 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_402 (hc0 : 2 < 402) (hc1 : 402 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 402 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (402 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_403 (hc0 : 2 < 403) (hc1 : 403 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 403 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (403 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_404 (hc0 : 2 < 404) (hc1 : 404 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 404 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (404 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_405 (hc0 : 2 < 405) (hc1 : 405 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 405 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (405 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_406 (hc0 : 2 < 406) (hc1 : 406 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 406 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (406 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_407 (hc0 : 2 < 407) (hc1 : 407 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 407 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (407 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_408 (hc0 : 2 < 408) (hc1 : 408 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 408 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (408 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_409 (hc0 : 2 < 409) (hc1 : 409 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 409 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (409 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_410 (hc0 : 2 < 410) (hc1 : 410 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 410 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (410 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_411 (hc0 : 2 < 411) (hc1 : 411 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 411 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (411 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_412 (hc0 : 2 < 412) (hc1 : 412 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 412 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (412 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_413 (hc0 : 2 < 413) (hc1 : 413 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 413 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (413 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_414 (hc0 : 2 < 414) (hc1 : 414 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 414 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (414 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_415 (hc0 : 2 < 415) (hc1 : 415 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 415 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (415 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_416 (hc0 : 2 < 416) (hc1 : 416 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 416 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (416 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_417 (hc0 : 2 < 417) (hc1 : 417 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 417 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (417 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_418 (hc0 : 2 < 418) (hc1 : 418 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 418 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (418 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_419 (hc0 : 2 < 419) (hc1 : 419 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 419 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (419 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_420 (hc0 : 2 < 420) (hc1 : 420 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 420 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (420 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_421 (hc0 : 2 < 421) (hc1 : 421 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 421 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (421 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_422 (hc0 : 2 < 422) (hc1 : 422 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 422 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (422 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_423 (hc0 : 2 < 423) (hc1 : 423 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 423 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (423 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_424 (hc0 : 2 < 424) (hc1 : 424 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 424 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (424 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_425 (hc0 : 2 < 425) (hc1 : 425 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 425 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (425 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_426 (hc0 : 2 < 426) (hc1 : 426 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 426 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (426 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_427 (hc0 : 2 < 427) (hc1 : 427 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 427 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (427 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_428 (hc0 : 2 < 428) (hc1 : 428 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 428 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (428 ^ k) :=
  by exact ⟨5, by norm_num, by decide⟩
private theorem exists_429 (hc0 : 2 < 429) (hc1 : 429 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 429 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (429 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_430 (hc0 : 2 < 430) (hc1 : 430 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 430 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (430 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_431 (hc0 : 2 < 431) (hc1 : 431 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 431 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (431 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_432 (hc0 : 2 < 432) (hc1 : 432 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 432 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (432 ^ k) :=
  by exact ⟨5, by norm_num, by decide⟩
private theorem exists_433 (hc0 : 2 < 433) (hc1 : 433 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 433 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (433 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_434 (hc0 : 2 < 434) (hc1 : 434 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 434 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (434 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_435 (hc0 : 2 < 435) (hc1 : 435 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 435 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (435 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_436 (hc0 : 2 < 436) (hc1 : 436 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 436 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (436 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_437 (hc0 : 2 < 437) (hc1 : 437 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 437 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (437 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_438 (hc0 : 2 < 438) (hc1 : 438 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 438 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (438 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_439 (hc0 : 2 < 439) (hc1 : 439 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 439 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (439 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_440 (hc0 : 2 < 440) (hc1 : 440 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 440 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (440 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_441 (hc0 : 2 < 441) (hc1 : 441 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 441 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (441 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_442 (hc0 : 2 < 442) (hc1 : 442 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 442 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (442 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_443 (hc0 : 2 < 443) (hc1 : 443 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 443 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (443 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_444 (hc0 : 2 < 444) (hc1 : 444 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 444 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (444 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_445 (hc0 : 2 < 445) (hc1 : 445 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 445 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (445 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_446 (hc0 : 2 < 446) (hc1 : 446 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 446 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (446 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_447 (hc0 : 2 < 447) (hc1 : 447 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 447 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (447 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_448 (hc0 : 2 < 448) (hc1 : 448 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 448 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (448 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_449 (hc0 : 2 < 449) (hc1 : 449 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 449 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (449 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_450 (hc0 : 2 < 450) (hc1 : 450 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 450 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (450 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_451 (hc0 : 2 < 451) (hc1 : 451 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 451 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (451 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_452 (hc0 : 2 < 452) (hc1 : 452 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 452 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (452 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_453 (hc0 : 2 < 453) (hc1 : 453 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 453 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (453 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_454 (hc0 : 2 < 454) (hc1 : 454 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 454 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (454 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_455 (hc0 : 2 < 455) (hc1 : 455 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 455 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (455 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_456 (hc0 : 2 < 456) (hc1 : 456 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 456 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (456 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_457 (hc0 : 2 < 457) (hc1 : 457 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 457 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (457 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_458 (hc0 : 2 < 458) (hc1 : 458 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 458 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (458 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_459 (hc0 : 2 < 459) (hc1 : 459 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 459 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (459 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_460 (hc0 : 2 < 460) (hc1 : 460 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 460 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (460 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_461 (hc0 : 2 < 461) (hc1 : 461 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 461 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (461 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_462 (hc0 : 2 < 462) (hc1 : 462 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 462 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (462 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_463 (hc0 : 2 < 463) (hc1 : 463 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 463 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (463 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_464 (hc0 : 2 < 464) (hc1 : 464 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 464 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (464 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_465 (hc0 : 2 < 465) (hc1 : 465 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 465 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (465 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_466 (hc0 : 2 < 466) (hc1 : 466 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 466 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (466 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_467 (hc0 : 2 < 467) (hc1 : 467 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 467 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (467 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_468 (hc0 : 2 < 468) (hc1 : 468 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 468 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (468 ^ k) :=
  by exact ⟨2, by norm_num, by decide⟩
private theorem exists_469 (hc0 : 2 < 469) (hc1 : 469 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 469 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (469 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_470 (hc0 : 2 < 470) (hc1 : 470 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 470 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (470 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_471 (hc0 : 2 < 471) (hc1 : 471 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 471 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (471 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_472 (hc0 : 2 < 472) (hc1 : 472 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 472 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (472 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_473 (hc0 : 2 < 473) (hc1 : 473 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 473 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (473 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_474 (hc0 : 2 < 474) (hc1 : 474 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 474 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (474 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_475 (hc0 : 2 < 475) (hc1 : 475 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 475 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (475 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_476 (hc0 : 2 < 476) (hc1 : 476 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 476 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (476 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_477 (hc0 : 2 < 477) (hc1 : 477 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 477 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (477 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_478 (hc0 : 2 < 478) (hc1 : 478 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 478 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (478 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_479 (hc0 : 2 < 479) (hc1 : 479 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 479 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (479 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_480 (hc0 : 2 < 480) (hc1 : 480 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 480 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (480 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_481 (hc0 : 2 < 481) (hc1 : 481 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 481 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (481 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_482 (hc0 : 2 < 482) (hc1 : 482 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 482 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (482 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_483 (hc0 : 2 < 483) (hc1 : 483 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 483 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (483 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_484 (hc0 : 2 < 484) (hc1 : 484 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 484 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (484 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_485 (hc0 : 2 < 485) (hc1 : 485 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 485 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (485 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_486 (hc0 : 2 < 486) (hc1 : 486 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 486 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (486 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_487 (hc0 : 2 < 487) (hc1 : 487 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 487 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (487 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_488 (hc0 : 2 < 488) (hc1 : 488 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 488 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (488 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_489 (hc0 : 2 < 489) (hc1 : 489 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 489 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (489 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_490 (hc0 : 2 < 490) (hc1 : 490 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 490 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (490 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_491 (hc0 : 2 < 491) (hc1 : 491 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 491 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (491 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_492 (hc0 : 2 < 492) (hc1 : 492 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 492 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (492 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_493 (hc0 : 2 < 493) (hc1 : 493 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 493 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (493 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_494 (hc0 : 2 < 494) (hc1 : 494 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 494 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (494 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_495 (hc0 : 2 < 495) (hc1 : 495 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 495 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (495 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_496 (hc0 : 2 < 496) (hc1 : 496 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 496 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (496 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_497 (hc0 : 2 < 497) (hc1 : 497 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 497 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (497 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_498 (hc0 : 2 < 498) (hc1 : 498 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 498 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (498 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_499 (hc0 : 2 < 499) (hc1 : 499 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 499 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (499 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_500 (hc0 : 2 < 500) (hc1 : 500 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 500 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (500 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_501 (hc0 : 2 < 501) (hc1 : 501 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 501 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (501 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_502 (hc0 : 2 < 502) (hc1 : 502 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 502 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (502 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_503 (hc0 : 2 < 503) (hc1 : 503 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 503 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (503 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_504 (hc0 : 2 < 504) (hc1 : 504 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 504 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (504 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_505 (hc0 : 2 < 505) (hc1 : 505 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 505 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (505 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_506 (hc0 : 2 < 506) (hc1 : 506 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 506 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (506 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_507 (hc0 : 2 < 507) (hc1 : 507 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 507 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (507 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_508 (hc0 : 2 < 508) (hc1 : 508 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 508 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (508 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_509 (hc0 : 2 < 509) (hc1 : 509 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 509 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (509 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_510 (hc0 : 2 < 510) (hc1 : 510 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 510 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (510 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_511 (hc0 : 2 < 511) (hc1 : 511 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 511 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (511 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_512 (hc0 : 2 < 512) (hc1 : 512 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 512 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (512 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_513 (hc0 : 2 < 513) (hc1 : 513 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 513 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (513 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_514 (hc0 : 2 < 514) (hc1 : 514 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 514 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (514 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_515 (hc0 : 2 < 515) (hc1 : 515 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 515 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (515 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_516 (hc0 : 2 < 516) (hc1 : 516 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 516 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (516 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_517 (hc0 : 2 < 517) (hc1 : 517 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 517 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (517 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_518 (hc0 : 2 < 518) (hc1 : 518 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 518 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (518 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_519 (hc0 : 2 < 519) (hc1 : 519 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 519 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (519 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_520 (hc0 : 2 < 520) (hc1 : 520 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 520 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (520 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_521 (hc0 : 2 < 521) (hc1 : 521 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 521 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (521 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_522 (hc0 : 2 < 522) (hc1 : 522 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 522 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (522 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_523 (hc0 : 2 < 523) (hc1 : 523 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 523 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (523 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_524 (hc0 : 2 < 524) (hc1 : 524 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 524 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (524 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_525 (hc0 : 2 < 525) (hc1 : 525 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 525 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (525 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_526 (hc0 : 2 < 526) (hc1 : 526 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 526 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (526 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_527 (hc0 : 2 < 527) (hc1 : 527 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 527 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (527 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_528 (hc0 : 2 < 528) (hc1 : 528 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 528 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (528 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_529 (hc0 : 2 < 529) (hc1 : 529 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 529 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (529 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_530 (hc0 : 2 < 530) (hc1 : 530 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 530 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (530 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_531 (hc0 : 2 < 531) (hc1 : 531 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 531 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (531 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_532 (hc0 : 2 < 532) (hc1 : 532 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 532 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (532 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_533 (hc0 : 2 < 533) (hc1 : 533 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 533 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (533 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_534 (hc0 : 2 < 534) (hc1 : 534 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 534 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (534 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_535 (hc0 : 2 < 535) (hc1 : 535 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 535 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (535 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_536 (hc0 : 2 < 536) (hc1 : 536 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 536 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (536 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_537 (hc0 : 2 < 537) (hc1 : 537 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 537 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (537 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_538 (hc0 : 2 < 538) (hc1 : 538 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 538 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (538 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_539 (hc0 : 2 < 539) (hc1 : 539 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 539 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (539 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_540 (hc0 : 2 < 540) (hc1 : 540 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 540 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (540 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_541 (hc0 : 2 < 541) (hc1 : 541 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 541 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (541 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_542 (hc0 : 2 < 542) (hc1 : 542 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 542 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (542 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_543 (hc0 : 2 < 543) (hc1 : 543 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 543 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (543 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_544 (hc0 : 2 < 544) (hc1 : 544 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 544 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (544 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_545 (hc0 : 2 < 545) (hc1 : 545 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 545 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (545 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_546 (hc0 : 2 < 546) (hc1 : 546 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 546 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (546 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_547 (hc0 : 2 < 547) (hc1 : 547 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 547 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (547 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_548 (hc0 : 2 < 548) (hc1 : 548 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 548 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (548 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_549 (hc0 : 2 < 549) (hc1 : 549 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 549 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (549 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_550 (hc0 : 2 < 550) (hc1 : 550 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 550 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (550 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_551 (hc0 : 2 < 551) (hc1 : 551 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 551 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (551 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_552 (hc0 : 2 < 552) (hc1 : 552 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 552 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (552 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_553 (hc0 : 2 < 553) (hc1 : 553 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 553 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (553 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_554 (hc0 : 2 < 554) (hc1 : 554 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 554 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (554 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_555 (hc0 : 2 < 555) (hc1 : 555 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 555 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (555 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_556 (hc0 : 2 < 556) (hc1 : 556 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 556 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (556 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_557 (hc0 : 2 < 557) (hc1 : 557 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 557 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (557 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_558 (hc0 : 2 < 558) (hc1 : 558 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 558 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (558 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_559 (hc0 : 2 < 559) (hc1 : 559 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 559 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (559 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_560 (hc0 : 2 < 560) (hc1 : 560 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 560 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (560 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_561 (hc0 : 2 < 561) (hc1 : 561 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 561 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (561 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_562 (hc0 : 2 < 562) (hc1 : 562 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 562 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (562 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_563 (hc0 : 2 < 563) (hc1 : 563 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 563 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (563 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_564 (hc0 : 2 < 564) (hc1 : 564 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 564 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (564 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_565 (hc0 : 2 < 565) (hc1 : 565 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 565 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (565 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_566 (hc0 : 2 < 566) (hc1 : 566 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 566 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (566 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_567 (hc0 : 2 < 567) (hc1 : 567 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 567 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (567 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_568 (hc0 : 2 < 568) (hc1 : 568 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 568 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (568 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_569 (hc0 : 2 < 569) (hc1 : 569 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 569 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (569 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_570 (hc0 : 2 < 570) (hc1 : 570 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 570 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (570 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_571 (hc0 : 2 < 571) (hc1 : 571 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 571 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (571 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_572 (hc0 : 2 < 572) (hc1 : 572 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 572 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (572 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_573 (hc0 : 2 < 573) (hc1 : 573 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 573 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (573 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_574 (hc0 : 2 < 574) (hc1 : 574 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 574 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (574 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_575 (hc0 : 2 < 575) (hc1 : 575 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 575 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (575 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_576 (hc0 : 2 < 576) (hc1 : 576 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 576 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (576 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_577 (hc0 : 2 < 577) (hc1 : 577 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 577 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (577 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_578 (hc0 : 2 < 578) (hc1 : 578 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 578 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (578 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_579 (hc0 : 2 < 579) (hc1 : 579 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 579 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (579 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_580 (hc0 : 2 < 580) (hc1 : 580 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 580 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (580 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_581 (hc0 : 2 < 581) (hc1 : 581 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 581 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (581 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_582 (hc0 : 2 < 582) (hc1 : 582 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 582 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (582 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_583 (hc0 : 2 < 583) (hc1 : 583 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 583 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (583 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_584 (hc0 : 2 < 584) (hc1 : 584 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 584 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (584 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_585 (hc0 : 2 < 585) (hc1 : 585 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 585 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (585 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_586 (hc0 : 2 < 586) (hc1 : 586 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 586 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (586 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_587 (hc0 : 2 < 587) (hc1 : 587 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 587 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (587 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_588 (hc0 : 2 < 588) (hc1 : 588 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 588 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (588 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_589 (hc0 : 2 < 589) (hc1 : 589 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 589 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (589 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_590 (hc0 : 2 < 590) (hc1 : 590 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 590 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (590 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_591 (hc0 : 2 < 591) (hc1 : 591 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 591 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (591 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_592 (hc0 : 2 < 592) (hc1 : 592 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 592 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (592 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_593 (hc0 : 2 < 593) (hc1 : 593 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 593 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (593 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_594 (hc0 : 2 < 594) (hc1 : 594 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 594 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (594 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_595 (hc0 : 2 < 595) (hc1 : 595 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 595 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (595 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_596 (hc0 : 2 < 596) (hc1 : 596 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 596 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (596 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_597 (hc0 : 2 < 597) (hc1 : 597 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 597 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (597 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_598 (hc0 : 2 < 598) (hc1 : 598 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 598 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (598 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_599 (hc0 : 2 < 599) (hc1 : 599 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 599 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (599 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_600 (hc0 : 2 < 600) (hc1 : 600 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 600 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (600 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_601 (hc0 : 2 < 601) (hc1 : 601 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 601 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (601 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_602 (hc0 : 2 < 602) (hc1 : 602 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 602 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (602 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_603 (hc0 : 2 < 603) (hc1 : 603 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 603 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (603 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_604 (hc0 : 2 < 604) (hc1 : 604 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 604 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (604 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_605 (hc0 : 2 < 605) (hc1 : 605 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 605 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (605 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_606 (hc0 : 2 < 606) (hc1 : 606 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 606 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (606 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_607 (hc0 : 2 < 607) (hc1 : 607 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 607 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (607 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_608 (hc0 : 2 < 608) (hc1 : 608 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 608 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (608 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_609 (hc0 : 2 < 609) (hc1 : 609 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 609 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (609 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_610 (hc0 : 2 < 610) (hc1 : 610 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 610 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (610 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_611 (hc0 : 2 < 611) (hc1 : 611 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 611 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (611 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_612 (hc0 : 2 < 612) (hc1 : 612 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 612 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (612 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_613 (hc0 : 2 < 613) (hc1 : 613 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 613 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (613 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_614 (hc0 : 2 < 614) (hc1 : 614 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 614 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (614 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_615 (hc0 : 2 < 615) (hc1 : 615 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 615 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (615 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_616 (hc0 : 2 < 616) (hc1 : 616 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 616 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (616 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_617 (hc0 : 2 < 617) (hc1 : 617 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 617 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (617 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_618 (hc0 : 2 < 618) (hc1 : 618 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 618 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (618 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_619 (hc0 : 2 < 619) (hc1 : 619 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 619 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (619 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_620 (hc0 : 2 < 620) (hc1 : 620 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 620 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (620 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_621 (hc0 : 2 < 621) (hc1 : 621 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 621 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (621 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_622 (hc0 : 2 < 622) (hc1 : 622 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 622 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (622 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_623 (hc0 : 2 < 623) (hc1 : 623 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 623 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (623 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_624 (hc0 : 2 < 624) (hc1 : 624 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 624 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (624 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_625 (hc0 : 2 < 625) (hc1 : 625 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 625 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (625 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_626 (hc0 : 2 < 626) (hc1 : 626 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 626 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (626 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_627 (hc0 : 2 < 627) (hc1 : 627 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 627 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (627 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_628 (hc0 : 2 < 628) (hc1 : 628 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 628 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (628 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_629 (hc0 : 2 < 629) (hc1 : 629 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 629 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (629 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_630 (hc0 : 2 < 630) (hc1 : 630 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 630 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (630 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_631 (hc0 : 2 < 631) (hc1 : 631 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 631 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (631 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_632 (hc0 : 2 < 632) (hc1 : 632 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 632 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (632 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_633 (hc0 : 2 < 633) (hc1 : 633 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 633 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (633 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_634 (hc0 : 2 < 634) (hc1 : 634 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 634 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (634 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_635 (hc0 : 2 < 635) (hc1 : 635 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 635 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (635 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_636 (hc0 : 2 < 636) (hc1 : 636 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 636 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (636 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_637 (hc0 : 2 < 637) (hc1 : 637 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 637 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (637 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_638 (hc0 : 2 < 638) (hc1 : 638 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 638 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (638 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_639 (hc0 : 2 < 639) (hc1 : 639 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 639 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (639 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_640 (hc0 : 2 < 640) (hc1 : 640 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 640 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (640 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_641 (hc0 : 2 < 641) (hc1 : 641 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 641 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (641 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_642 (hc0 : 2 < 642) (hc1 : 642 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 642 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (642 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_643 (hc0 : 2 < 643) (hc1 : 643 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 643 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (643 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_644 (hc0 : 2 < 644) (hc1 : 644 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 644 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (644 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_645 (hc0 : 2 < 645) (hc1 : 645 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 645 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (645 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_646 (hc0 : 2 < 646) (hc1 : 646 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 646 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (646 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_647 (hc0 : 2 < 647) (hc1 : 647 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 647 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (647 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_648 (hc0 : 2 < 648) (hc1 : 648 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 648 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (648 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_649 (hc0 : 2 < 649) (hc1 : 649 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 649 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (649 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_650 (hc0 : 2 < 650) (hc1 : 650 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 650 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (650 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_651 (hc0 : 2 < 651) (hc1 : 651 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 651 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (651 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_652 (hc0 : 2 < 652) (hc1 : 652 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 652 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (652 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_653 (hc0 : 2 < 653) (hc1 : 653 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 653 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (653 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_654 (hc0 : 2 < 654) (hc1 : 654 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 654 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (654 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_655 (hc0 : 2 < 655) (hc1 : 655 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 655 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (655 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_656 (hc0 : 2 < 656) (hc1 : 656 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 656 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (656 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_657 (hc0 : 2 < 657) (hc1 : 657 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 657 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (657 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_658 (hc0 : 2 < 658) (hc1 : 658 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 658 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (658 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_659 (hc0 : 2 < 659) (hc1 : 659 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 659 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (659 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_660 (hc0 : 2 < 660) (hc1 : 660 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 660 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (660 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_661 (hc0 : 2 < 661) (hc1 : 661 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 661 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (661 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_662 (hc0 : 2 < 662) (hc1 : 662 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 662 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (662 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_663 (hc0 : 2 < 663) (hc1 : 663 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 663 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (663 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_664 (hc0 : 2 < 664) (hc1 : 664 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 664 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (664 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_665 (hc0 : 2 < 665) (hc1 : 665 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 665 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (665 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_666 (hc0 : 2 < 666) (hc1 : 666 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 666 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (666 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_667 (hc0 : 2 < 667) (hc1 : 667 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 667 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (667 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_668 (hc0 : 2 < 668) (hc1 : 668 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 668 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (668 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_669 (hc0 : 2 < 669) (hc1 : 669 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 669 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (669 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_670 (hc0 : 2 < 670) (hc1 : 670 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 670 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (670 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_671 (hc0 : 2 < 671) (hc1 : 671 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 671 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (671 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_672 (hc0 : 2 < 672) (hc1 : 672 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 672 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (672 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_673 (hc0 : 2 < 673) (hc1 : 673 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 673 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (673 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_674 (hc0 : 2 < 674) (hc1 : 674 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 674 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (674 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_675 (hc0 : 2 < 675) (hc1 : 675 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 675 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (675 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_676 (hc0 : 2 < 676) (hc1 : 676 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 676 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (676 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_677 (hc0 : 2 < 677) (hc1 : 677 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 677 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (677 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_678 (hc0 : 2 < 678) (hc1 : 678 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 678 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (678 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_679 (hc0 : 2 < 679) (hc1 : 679 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 679 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (679 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_680 (hc0 : 2 < 680) (hc1 : 680 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 680 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (680 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_681 (hc0 : 2 < 681) (hc1 : 681 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 681 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (681 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_682 (hc0 : 2 < 682) (hc1 : 682 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 682 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (682 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_683 (hc0 : 2 < 683) (hc1 : 683 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 683 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (683 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_684 (hc0 : 2 < 684) (hc1 : 684 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 684 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (684 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_685 (hc0 : 2 < 685) (hc1 : 685 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 685 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (685 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_686 (hc0 : 2 < 686) (hc1 : 686 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 686 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (686 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_687 (hc0 : 2 < 687) (hc1 : 687 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 687 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (687 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_688 (hc0 : 2 < 688) (hc1 : 688 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 688 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (688 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_689 (hc0 : 2 < 689) (hc1 : 689 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 689 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (689 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_690 (hc0 : 2 < 690) (hc1 : 690 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 690 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (690 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_691 (hc0 : 2 < 691) (hc1 : 691 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 691 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (691 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_692 (hc0 : 2 < 692) (hc1 : 692 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 692 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (692 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_693 (hc0 : 2 < 693) (hc1 : 693 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 693 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (693 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_694 (hc0 : 2 < 694) (hc1 : 694 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 694 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (694 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_695 (hc0 : 2 < 695) (hc1 : 695 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 695 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (695 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_696 (hc0 : 2 < 696) (hc1 : 696 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 696 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (696 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_697 (hc0 : 2 < 697) (hc1 : 697 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 697 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (697 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_698 (hc0 : 2 < 698) (hc1 : 698 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 698 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (698 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_699 (hc0 : 2 < 699) (hc1 : 699 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 699 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (699 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_700 (hc0 : 2 < 700) (hc1 : 700 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 700 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (700 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_701 (hc0 : 2 < 701) (hc1 : 701 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 701 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (701 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_702 (hc0 : 2 < 702) (hc1 : 702 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 702 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (702 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_703 (hc0 : 2 < 703) (hc1 : 703 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 703 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (703 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_704 (hc0 : 2 < 704) (hc1 : 704 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 704 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (704 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_705 (hc0 : 2 < 705) (hc1 : 705 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 705 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (705 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_706 (hc0 : 2 < 706) (hc1 : 706 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 706 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (706 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_707 (hc0 : 2 < 707) (hc1 : 707 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 707 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (707 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_708 (hc0 : 2 < 708) (hc1 : 708 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 708 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (708 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_709 (hc0 : 2 < 709) (hc1 : 709 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 709 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (709 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_710 (hc0 : 2 < 710) (hc1 : 710 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 710 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (710 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_711 (hc0 : 2 < 711) (hc1 : 711 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 711 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (711 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_712 (hc0 : 2 < 712) (hc1 : 712 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 712 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (712 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_713 (hc0 : 2 < 713) (hc1 : 713 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 713 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (713 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_714 (hc0 : 2 < 714) (hc1 : 714 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 714 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (714 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_715 (hc0 : 2 < 715) (hc1 : 715 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 715 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (715 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_716 (hc0 : 2 < 716) (hc1 : 716 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 716 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (716 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_717 (hc0 : 2 < 717) (hc1 : 717 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 717 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (717 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_718 (hc0 : 2 < 718) (hc1 : 718 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 718 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (718 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_719 (hc0 : 2 < 719) (hc1 : 719 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 719 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (719 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_720 (hc0 : 2 < 720) (hc1 : 720 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 720 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (720 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_721 (hc0 : 2 < 721) (hc1 : 721 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 721 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (721 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_722 (hc0 : 2 < 722) (hc1 : 722 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 722 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (722 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_723 (hc0 : 2 < 723) (hc1 : 723 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 723 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (723 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_724 (hc0 : 2 < 724) (hc1 : 724 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 724 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (724 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_725 (hc0 : 2 < 725) (hc1 : 725 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 725 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (725 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_726 (hc0 : 2 < 726) (hc1 : 726 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 726 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (726 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_727 (hc0 : 2 < 727) (hc1 : 727 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 727 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (727 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_728 (hc0 : 2 < 728) (hc1 : 728 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 728 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (728 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_729 (hc0 : 2 < 729) (hc1 : 729 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 729 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (729 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_730 (hc0 : 2 < 730) (hc1 : 730 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 730 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (730 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_731 (hc0 : 2 < 731) (hc1 : 731 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 731 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (731 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_732 (hc0 : 2 < 732) (hc1 : 732 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 732 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (732 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_733 (hc0 : 2 < 733) (hc1 : 733 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 733 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (733 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_734 (hc0 : 2 < 734) (hc1 : 734 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 734 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (734 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_735 (hc0 : 2 < 735) (hc1 : 735 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 735 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (735 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_736 (hc0 : 2 < 736) (hc1 : 736 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 736 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (736 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_737 (hc0 : 2 < 737) (hc1 : 737 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 737 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (737 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_738 (hc0 : 2 < 738) (hc1 : 738 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 738 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (738 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_739 (hc0 : 2 < 739) (hc1 : 739 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 739 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (739 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_740 (hc0 : 2 < 740) (hc1 : 740 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 740 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (740 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_741 (hc0 : 2 < 741) (hc1 : 741 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 741 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (741 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_742 (hc0 : 2 < 742) (hc1 : 742 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 742 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (742 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_743 (hc0 : 2 < 743) (hc1 : 743 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 743 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (743 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_744 (hc0 : 2 < 744) (hc1 : 744 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 744 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (744 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_745 (hc0 : 2 < 745) (hc1 : 745 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 745 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (745 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_746 (hc0 : 2 < 746) (hc1 : 746 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 746 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (746 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_747 (hc0 : 2 < 747) (hc1 : 747 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 747 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (747 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_748 (hc0 : 2 < 748) (hc1 : 748 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 748 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (748 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_749 (hc0 : 2 < 749) (hc1 : 749 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 749 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (749 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_750 (hc0 : 2 < 750) (hc1 : 750 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 750 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (750 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_751 (hc0 : 2 < 751) (hc1 : 751 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 751 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (751 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_752 (hc0 : 2 < 752) (hc1 : 752 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 752 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (752 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_753 (hc0 : 2 < 753) (hc1 : 753 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 753 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (753 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_754 (hc0 : 2 < 754) (hc1 : 754 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 754 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (754 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_755 (hc0 : 2 < 755) (hc1 : 755 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 755 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (755 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_756 (hc0 : 2 < 756) (hc1 : 756 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 756 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (756 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_757 (hc0 : 2 < 757) (hc1 : 757 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 757 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (757 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_758 (hc0 : 2 < 758) (hc1 : 758 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 758 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (758 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_759 (hc0 : 2 < 759) (hc1 : 759 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 759 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (759 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_760 (hc0 : 2 < 760) (hc1 : 760 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 760 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (760 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_761 (hc0 : 2 < 761) (hc1 : 761 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 761 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (761 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_762 (hc0 : 2 < 762) (hc1 : 762 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 762 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (762 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_763 (hc0 : 2 < 763) (hc1 : 763 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 763 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (763 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_764 (hc0 : 2 < 764) (hc1 : 764 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 764 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (764 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_765 (hc0 : 2 < 765) (hc1 : 765 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 765 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (765 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_766 (hc0 : 2 < 766) (hc1 : 766 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 766 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (766 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_767 (hc0 : 2 < 767) (hc1 : 767 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 767 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (767 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_768 (hc0 : 2 < 768) (hc1 : 768 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 768 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (768 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_769 (hc0 : 2 < 769) (hc1 : 769 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 769 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (769 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_770 (hc0 : 2 < 770) (hc1 : 770 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 770 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (770 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_771 (hc0 : 2 < 771) (hc1 : 771 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 771 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (771 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_772 (hc0 : 2 < 772) (hc1 : 772 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 772 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (772 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_773 (hc0 : 2 < 773) (hc1 : 773 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 773 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (773 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_774 (hc0 : 2 < 774) (hc1 : 774 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 774 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (774 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_775 (hc0 : 2 < 775) (hc1 : 775 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 775 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (775 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_776 (hc0 : 2 < 776) (hc1 : 776 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 776 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (776 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_777 (hc0 : 2 < 777) (hc1 : 777 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 777 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (777 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_778 (hc0 : 2 < 778) (hc1 : 778 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 778 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (778 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_779 (hc0 : 2 < 779) (hc1 : 779 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 779 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (779 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_780 (hc0 : 2 < 780) (hc1 : 780 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 780 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (780 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_781 (hc0 : 2 < 781) (hc1 : 781 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 781 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (781 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_782 (hc0 : 2 < 782) (hc1 : 782 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 782 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (782 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_783 (hc0 : 2 < 783) (hc1 : 783 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 783 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (783 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_784 (hc0 : 2 < 784) (hc1 : 784 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 784 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (784 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_785 (hc0 : 2 < 785) (hc1 : 785 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 785 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (785 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_786 (hc0 : 2 < 786) (hc1 : 786 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 786 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (786 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_787 (hc0 : 2 < 787) (hc1 : 787 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 787 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (787 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_788 (hc0 : 2 < 788) (hc1 : 788 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 788 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (788 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_789 (hc0 : 2 < 789) (hc1 : 789 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 789 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (789 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_790 (hc0 : 2 < 790) (hc1 : 790 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 790 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (790 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_791 (hc0 : 2 < 791) (hc1 : 791 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 791 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (791 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_792 (hc0 : 2 < 792) (hc1 : 792 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 792 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (792 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_793 (hc0 : 2 < 793) (hc1 : 793 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 793 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (793 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_794 (hc0 : 2 < 794) (hc1 : 794 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 794 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (794 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_795 (hc0 : 2 < 795) (hc1 : 795 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 795 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (795 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_796 (hc0 : 2 < 796) (hc1 : 796 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 796 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (796 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_797 (hc0 : 2 < 797) (hc1 : 797 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 797 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (797 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_798 (hc0 : 2 < 798) (hc1 : 798 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 798 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (798 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_799 (hc0 : 2 < 799) (hc1 : 799 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 799 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (799 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_800 (hc0 : 2 < 800) (hc1 : 800 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 800 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (800 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_801 (hc0 : 2 < 801) (hc1 : 801 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 801 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (801 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_802 (hc0 : 2 < 802) (hc1 : 802 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 802 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (802 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_803 (hc0 : 2 < 803) (hc1 : 803 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 803 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (803 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_804 (hc0 : 2 < 804) (hc1 : 804 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 804 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (804 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_805 (hc0 : 2 < 805) (hc1 : 805 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 805 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (805 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_806 (hc0 : 2 < 806) (hc1 : 806 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 806 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (806 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_807 (hc0 : 2 < 807) (hc1 : 807 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 807 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (807 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_808 (hc0 : 2 < 808) (hc1 : 808 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 808 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (808 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_809 (hc0 : 2 < 809) (hc1 : 809 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 809 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (809 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_810 (hc0 : 2 < 810) (hc1 : 810 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 810 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (810 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_811 (hc0 : 2 < 811) (hc1 : 811 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 811 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (811 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_812 (hc0 : 2 < 812) (hc1 : 812 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 812 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (812 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_813 (hc0 : 2 < 813) (hc1 : 813 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 813 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (813 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_814 (hc0 : 2 < 814) (hc1 : 814 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 814 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (814 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_815 (hc0 : 2 < 815) (hc1 : 815 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 815 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (815 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_816 (hc0 : 2 < 816) (hc1 : 816 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 816 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (816 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_817 (hc0 : 2 < 817) (hc1 : 817 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 817 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (817 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_818 (hc0 : 2 < 818) (hc1 : 818 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 818 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (818 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_819 (hc0 : 2 < 819) (hc1 : 819 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 819 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (819 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_820 (hc0 : 2 < 820) (hc1 : 820 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 820 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (820 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_821 (hc0 : 2 < 821) (hc1 : 821 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 821 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (821 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_822 (hc0 : 2 < 822) (hc1 : 822 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 822 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (822 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_823 (hc0 : 2 < 823) (hc1 : 823 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 823 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (823 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_824 (hc0 : 2 < 824) (hc1 : 824 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 824 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (824 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_825 (hc0 : 2 < 825) (hc1 : 825 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 825 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (825 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_826 (hc0 : 2 < 826) (hc1 : 826 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 826 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (826 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_827 (hc0 : 2 < 827) (hc1 : 827 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 827 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (827 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_828 (hc0 : 2 < 828) (hc1 : 828 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 828 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (828 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_829 (hc0 : 2 < 829) (hc1 : 829 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 829 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (829 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_830 (hc0 : 2 < 830) (hc1 : 830 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 830 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (830 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_831 (hc0 : 2 < 831) (hc1 : 831 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 831 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (831 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_832 (hc0 : 2 < 832) (hc1 : 832 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 832 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (832 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_833 (hc0 : 2 < 833) (hc1 : 833 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 833 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (833 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_834 (hc0 : 2 < 834) (hc1 : 834 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 834 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (834 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_835 (hc0 : 2 < 835) (hc1 : 835 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 835 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (835 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_836 (hc0 : 2 < 836) (hc1 : 836 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 836 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (836 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_837 (hc0 : 2 < 837) (hc1 : 837 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 837 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (837 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_838 (hc0 : 2 < 838) (hc1 : 838 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 838 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (838 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_839 (hc0 : 2 < 839) (hc1 : 839 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 839 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (839 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_840 (hc0 : 2 < 840) (hc1 : 840 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 840 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (840 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_841 (hc0 : 2 < 841) (hc1 : 841 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 841 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (841 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_842 (hc0 : 2 < 842) (hc1 : 842 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 842 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (842 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_843 (hc0 : 2 < 843) (hc1 : 843 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 843 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (843 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_844 (hc0 : 2 < 844) (hc1 : 844 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 844 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (844 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_845 (hc0 : 2 < 845) (hc1 : 845 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 845 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (845 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_846 (hc0 : 2 < 846) (hc1 : 846 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 846 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (846 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_847 (hc0 : 2 < 847) (hc1 : 847 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 847 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (847 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_848 (hc0 : 2 < 848) (hc1 : 848 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 848 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (848 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_849 (hc0 : 2 < 849) (hc1 : 849 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 849 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (849 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_850 (hc0 : 2 < 850) (hc1 : 850 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 850 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (850 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_851 (hc0 : 2 < 851) (hc1 : 851 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 851 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (851 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_852 (hc0 : 2 < 852) (hc1 : 852 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 852 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (852 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_853 (hc0 : 2 < 853) (hc1 : 853 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 853 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (853 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_854 (hc0 : 2 < 854) (hc1 : 854 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 854 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (854 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_855 (hc0 : 2 < 855) (hc1 : 855 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 855 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (855 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_856 (hc0 : 2 < 856) (hc1 : 856 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 856 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (856 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_857 (hc0 : 2 < 857) (hc1 : 857 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 857 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (857 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_858 (hc0 : 2 < 858) (hc1 : 858 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 858 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (858 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_859 (hc0 : 2 < 859) (hc1 : 859 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 859 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (859 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_860 (hc0 : 2 < 860) (hc1 : 860 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 860 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (860 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_861 (hc0 : 2 < 861) (hc1 : 861 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 861 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (861 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_862 (hc0 : 2 < 862) (hc1 : 862 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 862 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (862 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_863 (hc0 : 2 < 863) (hc1 : 863 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 863 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (863 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_864 (hc0 : 2 < 864) (hc1 : 864 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 864 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (864 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_865 (hc0 : 2 < 865) (hc1 : 865 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 865 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (865 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_866 (hc0 : 2 < 866) (hc1 : 866 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 866 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (866 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_867 (hc0 : 2 < 867) (hc1 : 867 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 867 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (867 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_868 (hc0 : 2 < 868) (hc1 : 868 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 868 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (868 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_869 (hc0 : 2 < 869) (hc1 : 869 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 869 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (869 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_870 (hc0 : 2 < 870) (hc1 : 870 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 870 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (870 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_871 (hc0 : 2 < 871) (hc1 : 871 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 871 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (871 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_872 (hc0 : 2 < 872) (hc1 : 872 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 872 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (872 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_873 (hc0 : 2 < 873) (hc1 : 873 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 873 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (873 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_874 (hc0 : 2 < 874) (hc1 : 874 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 874 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (874 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_875 (hc0 : 2 < 875) (hc1 : 875 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 875 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (875 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_876 (hc0 : 2 < 876) (hc1 : 876 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 876 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (876 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_877 (hc0 : 2 < 877) (hc1 : 877 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 877 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (877 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_878 (hc0 : 2 < 878) (hc1 : 878 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 878 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (878 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_879 (hc0 : 2 < 879) (hc1 : 879 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 879 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (879 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_880 (hc0 : 2 < 880) (hc1 : 880 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 880 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (880 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_881 (hc0 : 2 < 881) (hc1 : 881 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 881 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (881 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_882 (hc0 : 2 < 882) (hc1 : 882 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 882 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (882 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_883 (hc0 : 2 < 883) (hc1 : 883 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 883 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (883 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_884 (hc0 : 2 < 884) (hc1 : 884 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 884 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (884 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_885 (hc0 : 2 < 885) (hc1 : 885 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 885 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (885 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_886 (hc0 : 2 < 886) (hc1 : 886 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 886 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (886 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_887 (hc0 : 2 < 887) (hc1 : 887 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 887 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (887 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_888 (hc0 : 2 < 888) (hc1 : 888 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 888 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (888 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_889 (hc0 : 2 < 889) (hc1 : 889 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 889 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (889 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_890 (hc0 : 2 < 890) (hc1 : 890 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 890 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (890 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_891 (hc0 : 2 < 891) (hc1 : 891 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 891 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (891 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_892 (hc0 : 2 < 892) (hc1 : 892 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 892 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (892 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_893 (hc0 : 2 < 893) (hc1 : 893 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 893 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (893 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_894 (hc0 : 2 < 894) (hc1 : 894 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 894 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (894 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_895 (hc0 : 2 < 895) (hc1 : 895 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 895 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (895 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_896 (hc0 : 2 < 896) (hc1 : 896 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 896 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (896 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_897 (hc0 : 2 < 897) (hc1 : 897 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 897 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (897 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_898 (hc0 : 2 < 898) (hc1 : 898 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 898 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (898 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_899 (hc0 : 2 < 899) (hc1 : 899 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 899 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (899 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_900 (hc0 : 2 < 900) (hc1 : 900 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 900 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (900 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_901 (hc0 : 2 < 901) (hc1 : 901 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 901 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (901 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_902 (hc0 : 2 < 902) (hc1 : 902 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 902 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (902 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_903 (hc0 : 2 < 903) (hc1 : 903 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 903 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (903 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_904 (hc0 : 2 < 904) (hc1 : 904 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 904 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (904 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_905 (hc0 : 2 < 905) (hc1 : 905 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 905 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (905 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_906 (hc0 : 2 < 906) (hc1 : 906 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 906 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (906 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_907 (hc0 : 2 < 907) (hc1 : 907 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 907 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (907 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_908 (hc0 : 2 < 908) (hc1 : 908 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 908 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (908 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_909 (hc0 : 2 < 909) (hc1 : 909 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 909 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (909 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_910 (hc0 : 2 < 910) (hc1 : 910 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 910 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (910 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_911 (hc0 : 2 < 911) (hc1 : 911 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 911 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (911 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_912 (hc0 : 2 < 912) (hc1 : 912 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 912 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (912 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_913 (hc0 : 2 < 913) (hc1 : 913 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 913 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (913 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_914 (hc0 : 2 < 914) (hc1 : 914 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 914 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (914 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_915 (hc0 : 2 < 915) (hc1 : 915 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 915 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (915 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_916 (hc0 : 2 < 916) (hc1 : 916 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 916 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (916 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_917 (hc0 : 2 < 917) (hc1 : 917 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 917 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (917 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_918 (hc0 : 2 < 918) (hc1 : 918 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 918 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (918 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_919 (hc0 : 2 < 919) (hc1 : 919 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 919 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (919 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_920 (hc0 : 2 < 920) (hc1 : 920 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 920 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (920 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_921 (hc0 : 2 < 921) (hc1 : 921 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 921 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (921 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_922 (hc0 : 2 < 922) (hc1 : 922 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 922 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (922 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_923 (hc0 : 2 < 923) (hc1 : 923 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 923 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (923 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_924 (hc0 : 2 < 924) (hc1 : 924 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 924 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (924 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_925 (hc0 : 2 < 925) (hc1 : 925 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 925 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (925 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_926 (hc0 : 2 < 926) (hc1 : 926 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 926 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (926 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_927 (hc0 : 2 < 927) (hc1 : 927 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 927 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (927 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_928 (hc0 : 2 < 928) (hc1 : 928 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 928 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (928 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_929 (hc0 : 2 < 929) (hc1 : 929 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 929 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (929 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_930 (hc0 : 2 < 930) (hc1 : 930 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 930 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (930 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_931 (hc0 : 2 < 931) (hc1 : 931 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 931 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (931 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_932 (hc0 : 2 < 932) (hc1 : 932 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 932 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (932 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_933 (hc0 : 2 < 933) (hc1 : 933 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 933 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (933 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_934 (hc0 : 2 < 934) (hc1 : 934 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 934 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (934 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_935 (hc0 : 2 < 935) (hc1 : 935 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 935 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (935 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_936 (hc0 : 2 < 936) (hc1 : 936 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 936 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (936 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_937 (hc0 : 2 < 937) (hc1 : 937 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 937 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (937 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_938 (hc0 : 2 < 938) (hc1 : 938 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 938 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (938 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_939 (hc0 : 2 < 939) (hc1 : 939 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 939 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (939 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_940 (hc0 : 2 < 940) (hc1 : 940 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 940 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (940 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_941 (hc0 : 2 < 941) (hc1 : 941 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 941 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (941 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_942 (hc0 : 2 < 942) (hc1 : 942 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 942 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (942 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_943 (hc0 : 2 < 943) (hc1 : 943 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 943 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (943 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_944 (hc0 : 2 < 944) (hc1 : 944 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 944 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (944 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_945 (hc0 : 2 < 945) (hc1 : 945 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 945 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (945 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_946 (hc0 : 2 < 946) (hc1 : 946 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 946 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (946 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_947 (hc0 : 2 < 947) (hc1 : 947 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 947 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (947 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_948 (hc0 : 2 < 948) (hc1 : 948 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 948 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (948 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_949 (hc0 : 2 < 949) (hc1 : 949 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 949 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (949 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_950 (hc0 : 2 < 950) (hc1 : 950 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 950 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (950 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_951 (hc0 : 2 < 951) (hc1 : 951 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 951 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (951 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_952 (hc0 : 2 < 952) (hc1 : 952 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 952 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (952 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_953 (hc0 : 2 < 953) (hc1 : 953 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 953 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (953 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_954 (hc0 : 2 < 954) (hc1 : 954 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 954 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (954 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_955 (hc0 : 2 < 955) (hc1 : 955 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 955 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (955 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_956 (hc0 : 2 < 956) (hc1 : 956 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 956 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (956 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_957 (hc0 : 2 < 957) (hc1 : 957 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 957 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (957 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_958 (hc0 : 2 < 958) (hc1 : 958 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 958 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (958 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_959 (hc0 : 2 < 959) (hc1 : 959 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 959 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (959 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_960 (hc0 : 2 < 960) (hc1 : 960 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 960 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (960 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_961 (hc0 : 2 < 961) (hc1 : 961 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 961 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (961 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_962 (hc0 : 2 < 962) (hc1 : 962 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 962 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (962 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_963 (hc0 : 2 < 963) (hc1 : 963 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 963 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (963 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_964 (hc0 : 2 < 964) (hc1 : 964 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 964 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (964 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_965 (hc0 : 2 < 965) (hc1 : 965 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 965 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (965 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_966 (hc0 : 2 < 966) (hc1 : 966 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 966 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (966 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_967 (hc0 : 2 < 967) (hc1 : 967 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 967 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (967 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_968 (hc0 : 2 < 968) (hc1 : 968 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 968 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (968 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_969 (hc0 : 2 < 969) (hc1 : 969 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 969 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (969 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_970 (hc0 : 2 < 970) (hc1 : 970 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 970 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (970 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_971 (hc0 : 2 < 971) (hc1 : 971 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 971 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (971 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_972 (hc0 : 2 < 972) (hc1 : 972 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 972 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (972 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_973 (hc0 : 2 < 973) (hc1 : 973 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 973 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (973 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_974 (hc0 : 2 < 974) (hc1 : 974 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 974 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (974 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_975 (hc0 : 2 < 975) (hc1 : 975 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 975 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (975 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_976 (hc0 : 2 < 976) (hc1 : 976 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 976 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (976 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_977 (hc0 : 2 < 977) (hc1 : 977 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 977 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (977 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_978 (hc0 : 2 < 978) (hc1 : 978 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 978 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (978 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_979 (hc0 : 2 < 979) (hc1 : 979 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 979 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (979 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_980 (hc0 : 2 < 980) (hc1 : 980 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 980 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (980 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_981 (hc0 : 2 < 981) (hc1 : 981 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 981 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (981 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_982 (hc0 : 2 < 982) (hc1 : 982 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 982 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (982 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_983 (hc0 : 2 < 983) (hc1 : 983 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 983 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (983 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_984 (hc0 : 2 < 984) (hc1 : 984 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 984 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (984 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_985 (hc0 : 2 < 985) (hc1 : 985 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 985 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (985 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_986 (hc0 : 2 < 986) (hc1 : 986 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 986 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (986 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_987 (hc0 : 2 < 987) (hc1 : 987 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 987 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (987 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_988 (hc0 : 2 < 988) (hc1 : 988 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 988 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (988 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_989 (hc0 : 2 < 989) (hc1 : 989 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 989 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (989 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_990 (hc0 : 2 < 990) (hc1 : 990 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 990 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (990 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_991 (hc0 : 2 < 991) (hc1 : 991 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 991 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (991 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_992 (hc0 : 2 < 992) (hc1 : 992 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 992 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (992 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_993 (hc0 : 2 < 993) (hc1 : 993 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 993 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (993 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_994 (hc0 : 2 < 994) (hc1 : 994 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 994 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (994 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_995 (hc0 : 2 < 995) (hc1 : 995 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 995 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (995 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_996 (hc0 : 2 < 996) (hc1 : 996 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 996 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (996 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_997 (hc0 : 2 < 997) (hc1 : 997 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 997 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (997 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_998 (hc0 : 2 < 998) (hc1 : 998 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 998 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (998 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_999 (hc0 : 2 < 999) (hc1 : 999 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 999 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (999 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1000 (hc0 : 2 < 1000) (hc1 : 1000 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1000 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1000 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1001 (hc0 : 2 < 1001) (hc1 : 1001 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1001 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1001 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1002 (hc0 : 2 < 1002) (hc1 : 1002 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1002 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1002 ^ k) :=
  by exact ⟨6, by norm_num, by decide⟩
private theorem exists_1003 (hc0 : 2 < 1003) (hc1 : 1003 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1003 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1003 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1004 (hc0 : 2 < 1004) (hc1 : 1004 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1004 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1004 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1005 (hc0 : 2 < 1005) (hc1 : 1005 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1005 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1005 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1006 (hc0 : 2 < 1006) (hc1 : 1006 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1006 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1006 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1007 (hc0 : 2 < 1007) (hc1 : 1007 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1007 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1007 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1008 (hc0 : 2 < 1008) (hc1 : 1008 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1008 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1008 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1009 (hc0 : 2 < 1009) (hc1 : 1009 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1009 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1009 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1010 (hc0 : 2 < 1010) (hc1 : 1010 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1010 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1010 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1011 (hc0 : 2 < 1011) (hc1 : 1011 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1011 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1011 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1012 (hc0 : 2 < 1012) (hc1 : 1012 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1012 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1012 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1013 (hc0 : 2 < 1013) (hc1 : 1013 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1013 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1013 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1014 (hc0 : 2 < 1014) (hc1 : 1014 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1014 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1014 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1015 (hc0 : 2 < 1015) (hc1 : 1015 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1015 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1015 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1016 (hc0 : 2 < 1016) (hc1 : 1016 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1016 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1016 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1017 (hc0 : 2 < 1017) (hc1 : 1017 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1017 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1017 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1018 (hc0 : 2 < 1018) (hc1 : 1018 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1018 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1018 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1019 (hc0 : 2 < 1019) (hc1 : 1019 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1019 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1019 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1020 (hc0 : 2 < 1020) (hc1 : 1020 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1020 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1020 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1021 (hc0 : 2 < 1021) (hc1 : 1021 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1021 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1021 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1022 (hc0 : 2 < 1022) (hc1 : 1022 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1022 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1022 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1023 (hc0 : 2 < 1023) (hc1 : 1023 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1023 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1023 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1024 (hc0 : 2 < 1024) (hc1 : 1024 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1024 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1024 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1025 (hc0 : 2 < 1025) (hc1 : 1025 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1025 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1025 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1026 (hc0 : 2 < 1026) (hc1 : 1026 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1026 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1026 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1027 (hc0 : 2 < 1027) (hc1 : 1027 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1027 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1027 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1028 (hc0 : 2 < 1028) (hc1 : 1028 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1028 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1028 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1029 (hc0 : 2 < 1029) (hc1 : 1029 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1029 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1029 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1030 (hc0 : 2 < 1030) (hc1 : 1030 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1030 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1030 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1031 (hc0 : 2 < 1031) (hc1 : 1031 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1031 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1031 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1032 (hc0 : 2 < 1032) (hc1 : 1032 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1032 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1032 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1033 (hc0 : 2 < 1033) (hc1 : 1033 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1033 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1033 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1034 (hc0 : 2 < 1034) (hc1 : 1034 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1034 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1034 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1035 (hc0 : 2 < 1035) (hc1 : 1035 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1035 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1035 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1036 (hc0 : 2 < 1036) (hc1 : 1036 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1036 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1036 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1037 (hc0 : 2 < 1037) (hc1 : 1037 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1037 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1037 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1038 (hc0 : 2 < 1038) (hc1 : 1038 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1038 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1038 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1039 (hc0 : 2 < 1039) (hc1 : 1039 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1039 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1039 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1040 (hc0 : 2 < 1040) (hc1 : 1040 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1040 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1040 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1041 (hc0 : 2 < 1041) (hc1 : 1041 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1041 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1041 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1042 (hc0 : 2 < 1042) (hc1 : 1042 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1042 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1042 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1043 (hc0 : 2 < 1043) (hc1 : 1043 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1043 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1043 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1044 (hc0 : 2 < 1044) (hc1 : 1044 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1044 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1044 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1045 (hc0 : 2 < 1045) (hc1 : 1045 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1045 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1045 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1046 (hc0 : 2 < 1046) (hc1 : 1046 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1046 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1046 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1047 (hc0 : 2 < 1047) (hc1 : 1047 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1047 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1047 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1048 (hc0 : 2 < 1048) (hc1 : 1048 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1048 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1048 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1049 (hc0 : 2 < 1049) (hc1 : 1049 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1049 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1049 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1050 (hc0 : 2 < 1050) (hc1 : 1050 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1050 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1050 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1051 (hc0 : 2 < 1051) (hc1 : 1051 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1051 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1051 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1052 (hc0 : 2 < 1052) (hc1 : 1052 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1052 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1052 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_1053 (hc0 : 2 < 1053) (hc1 : 1053 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1053 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1053 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1054 (hc0 : 2 < 1054) (hc1 : 1054 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1054 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1054 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1055 (hc0 : 2 < 1055) (hc1 : 1055 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1055 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1055 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1056 (hc0 : 2 < 1056) (hc1 : 1056 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1056 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1056 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1057 (hc0 : 2 < 1057) (hc1 : 1057 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1057 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1057 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1058 (hc0 : 2 < 1058) (hc1 : 1058 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1058 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1058 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1059 (hc0 : 2 < 1059) (hc1 : 1059 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1059 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1059 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1060 (hc0 : 2 < 1060) (hc1 : 1060 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1060 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1060 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1061 (hc0 : 2 < 1061) (hc1 : 1061 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1061 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1061 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1062 (hc0 : 2 < 1062) (hc1 : 1062 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1062 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1062 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1063 (hc0 : 2 < 1063) (hc1 : 1063 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1063 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1063 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1064 (hc0 : 2 < 1064) (hc1 : 1064 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1064 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1064 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1065 (hc0 : 2 < 1065) (hc1 : 1065 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1065 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1065 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1066 (hc0 : 2 < 1066) (hc1 : 1066 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1066 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1066 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1067 (hc0 : 2 < 1067) (hc1 : 1067 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1067 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1067 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1068 (hc0 : 2 < 1068) (hc1 : 1068 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1068 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1068 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_1069 (hc0 : 2 < 1069) (hc1 : 1069 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1069 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1069 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1070 (hc0 : 2 < 1070) (hc1 : 1070 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1070 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1070 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1071 (hc0 : 2 < 1071) (hc1 : 1071 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1071 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1071 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1072 (hc0 : 2 < 1072) (hc1 : 1072 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1072 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1072 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1073 (hc0 : 2 < 1073) (hc1 : 1073 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1073 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1073 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1074 (hc0 : 2 < 1074) (hc1 : 1074 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1074 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1074 ^ k) :=
  by exact ⟨5, by norm_num, by decide⟩
private theorem exists_1075 (hc0 : 2 < 1075) (hc1 : 1075 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1075 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1075 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1076 (hc0 : 2 < 1076) (hc1 : 1076 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1076 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1076 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1077 (hc0 : 2 < 1077) (hc1 : 1077 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1077 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1077 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1078 (hc0 : 2 < 1078) (hc1 : 1078 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1078 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1078 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1079 (hc0 : 2 < 1079) (hc1 : 1079 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1079 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1079 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1080 (hc0 : 2 < 1080) (hc1 : 1080 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1080 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1080 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1081 (hc0 : 2 < 1081) (hc1 : 1081 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1081 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1081 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1082 (hc0 : 2 < 1082) (hc1 : 1082 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1082 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1082 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1083 (hc0 : 2 < 1083) (hc1 : 1083 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1083 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1083 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1084 (hc0 : 2 < 1084) (hc1 : 1084 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1084 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1084 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1085 (hc0 : 2 < 1085) (hc1 : 1085 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1085 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1085 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1086 (hc0 : 2 < 1086) (hc1 : 1086 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1086 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1086 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1087 (hc0 : 2 < 1087) (hc1 : 1087 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1087 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1087 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1088 (hc0 : 2 < 1088) (hc1 : 1088 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1088 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1088 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1089 (hc0 : 2 < 1089) (hc1 : 1089 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1089 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1089 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1090 (hc0 : 2 < 1090) (hc1 : 1090 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1090 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1090 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1091 (hc0 : 2 < 1091) (hc1 : 1091 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1091 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1091 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1092 (hc0 : 2 < 1092) (hc1 : 1092 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1092 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1092 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1093 (hc0 : 2 < 1093) (hc1 : 1093 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1093 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1093 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1094 (hc0 : 2 < 1094) (hc1 : 1094 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1094 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1094 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1095 (hc0 : 2 < 1095) (hc1 : 1095 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1095 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1095 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1096 (hc0 : 2 < 1096) (hc1 : 1096 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1096 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1096 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1097 (hc0 : 2 < 1097) (hc1 : 1097 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1097 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1097 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1098 (hc0 : 2 < 1098) (hc1 : 1098 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1098 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1098 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1099 (hc0 : 2 < 1099) (hc1 : 1099 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1099 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1099 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1100 (hc0 : 2 < 1100) (hc1 : 1100 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1100 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1100 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1101 (hc0 : 2 < 1101) (hc1 : 1101 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1101 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1101 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1102 (hc0 : 2 < 1102) (hc1 : 1102 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1102 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1102 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1103 (hc0 : 2 < 1103) (hc1 : 1103 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1103 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1103 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1104 (hc0 : 2 < 1104) (hc1 : 1104 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1104 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1104 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1105 (hc0 : 2 < 1105) (hc1 : 1105 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1105 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1105 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1106 (hc0 : 2 < 1106) (hc1 : 1106 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1106 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1106 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1107 (hc0 : 2 < 1107) (hc1 : 1107 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1107 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1107 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1108 (hc0 : 2 < 1108) (hc1 : 1108 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1108 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1108 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1109 (hc0 : 2 < 1109) (hc1 : 1109 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1109 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1109 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1110 (hc0 : 2 < 1110) (hc1 : 1110 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1110 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1110 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1111 (hc0 : 2 < 1111) (hc1 : 1111 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1111 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1111 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1112 (hc0 : 2 < 1112) (hc1 : 1112 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1112 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1112 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1113 (hc0 : 2 < 1113) (hc1 : 1113 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1113 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1113 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1114 (hc0 : 2 < 1114) (hc1 : 1114 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1114 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1114 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1115 (hc0 : 2 < 1115) (hc1 : 1115 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1115 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1115 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1116 (hc0 : 2 < 1116) (hc1 : 1116 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1116 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1116 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1117 (hc0 : 2 < 1117) (hc1 : 1117 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1117 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1117 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1118 (hc0 : 2 < 1118) (hc1 : 1118 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1118 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1118 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1119 (hc0 : 2 < 1119) (hc1 : 1119 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1119 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1119 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1120 (hc0 : 2 < 1120) (hc1 : 1120 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1120 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1120 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1121 (hc0 : 2 < 1121) (hc1 : 1121 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1121 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1121 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1122 (hc0 : 2 < 1122) (hc1 : 1122 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1122 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1122 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1123 (hc0 : 2 < 1123) (hc1 : 1123 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1123 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1123 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1124 (hc0 : 2 < 1124) (hc1 : 1124 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1124 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1124 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_1125 (hc0 : 2 < 1125) (hc1 : 1125 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1125 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1125 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1126 (hc0 : 2 < 1126) (hc1 : 1126 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1126 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1126 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1127 (hc0 : 2 < 1127) (hc1 : 1127 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1127 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1127 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1128 (hc0 : 2 < 1128) (hc1 : 1128 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1128 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1128 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1129 (hc0 : 2 < 1129) (hc1 : 1129 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1129 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1129 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1130 (hc0 : 2 < 1130) (hc1 : 1130 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1130 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1130 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1131 (hc0 : 2 < 1131) (hc1 : 1131 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1131 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1131 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1132 (hc0 : 2 < 1132) (hc1 : 1132 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1132 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1132 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1133 (hc0 : 2 < 1133) (hc1 : 1133 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1133 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1133 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1134 (hc0 : 2 < 1134) (hc1 : 1134 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1134 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1134 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1135 (hc0 : 2 < 1135) (hc1 : 1135 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1135 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1135 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1136 (hc0 : 2 < 1136) (hc1 : 1136 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1136 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1136 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1137 (hc0 : 2 < 1137) (hc1 : 1137 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1137 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1137 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1138 (hc0 : 2 < 1138) (hc1 : 1138 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1138 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1138 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1139 (hc0 : 2 < 1139) (hc1 : 1139 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1139 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1139 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1140 (hc0 : 2 < 1140) (hc1 : 1140 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1140 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1140 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1141 (hc0 : 2 < 1141) (hc1 : 1141 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1141 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1141 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1142 (hc0 : 2 < 1142) (hc1 : 1142 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1142 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1142 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1143 (hc0 : 2 < 1143) (hc1 : 1143 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1143 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1143 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1144 (hc0 : 2 < 1144) (hc1 : 1144 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1144 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1144 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1145 (hc0 : 2 < 1145) (hc1 : 1145 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1145 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1145 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1146 (hc0 : 2 < 1146) (hc1 : 1146 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1146 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1146 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1147 (hc0 : 2 < 1147) (hc1 : 1147 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1147 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1147 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1148 (hc0 : 2 < 1148) (hc1 : 1148 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1148 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1148 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1149 (hc0 : 2 < 1149) (hc1 : 1149 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1149 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1149 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1150 (hc0 : 2 < 1150) (hc1 : 1150 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1150 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1150 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1151 (hc0 : 2 < 1151) (hc1 : 1151 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1151 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1151 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1152 (hc0 : 2 < 1152) (hc1 : 1152 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1152 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1152 ^ k) :=
  by exact ⟨5, by norm_num, by decide⟩
private theorem exists_1153 (hc0 : 2 < 1153) (hc1 : 1153 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1153 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1153 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1154 (hc0 : 2 < 1154) (hc1 : 1154 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1154 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1154 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1155 (hc0 : 2 < 1155) (hc1 : 1155 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1155 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1155 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1156 (hc0 : 2 < 1156) (hc1 : 1156 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1156 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1156 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1157 (hc0 : 2 < 1157) (hc1 : 1157 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1157 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1157 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1158 (hc0 : 2 < 1158) (hc1 : 1158 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1158 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1158 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1159 (hc0 : 2 < 1159) (hc1 : 1159 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1159 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1159 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1160 (hc0 : 2 < 1160) (hc1 : 1160 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1160 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1160 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1161 (hc0 : 2 < 1161) (hc1 : 1161 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1161 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1161 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1162 (hc0 : 2 < 1162) (hc1 : 1162 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1162 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1162 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1163 (hc0 : 2 < 1163) (hc1 : 1163 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1163 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1163 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1164 (hc0 : 2 < 1164) (hc1 : 1164 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1164 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1164 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1165 (hc0 : 2 < 1165) (hc1 : 1165 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1165 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1165 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1166 (hc0 : 2 < 1166) (hc1 : 1166 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1166 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1166 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1167 (hc0 : 2 < 1167) (hc1 : 1167 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1167 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1167 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1168 (hc0 : 2 < 1168) (hc1 : 1168 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1168 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1168 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1169 (hc0 : 2 < 1169) (hc1 : 1169 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1169 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1169 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1170 (hc0 : 2 < 1170) (hc1 : 1170 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1170 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1170 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1171 (hc0 : 2 < 1171) (hc1 : 1171 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1171 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1171 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1172 (hc0 : 2 < 1172) (hc1 : 1172 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1172 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1172 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1173 (hc0 : 2 < 1173) (hc1 : 1173 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1173 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1173 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1174 (hc0 : 2 < 1174) (hc1 : 1174 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1174 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1174 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1175 (hc0 : 2 < 1175) (hc1 : 1175 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1175 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1175 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1176 (hc0 : 2 < 1176) (hc1 : 1176 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1176 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1176 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1177 (hc0 : 2 < 1177) (hc1 : 1177 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1177 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1177 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1178 (hc0 : 2 < 1178) (hc1 : 1178 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1178 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1178 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_1179 (hc0 : 2 < 1179) (hc1 : 1179 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1179 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1179 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1180 (hc0 : 2 < 1180) (hc1 : 1180 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1180 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1180 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1181 (hc0 : 2 < 1181) (hc1 : 1181 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1181 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1181 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1182 (hc0 : 2 < 1182) (hc1 : 1182 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1182 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1182 ^ k) :=
  by exact ⟨2, by norm_num, by decide⟩
private theorem exists_1183 (hc0 : 2 < 1183) (hc1 : 1183 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1183 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1183 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1184 (hc0 : 2 < 1184) (hc1 : 1184 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1184 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1184 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1185 (hc0 : 2 < 1185) (hc1 : 1185 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1185 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1185 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1186 (hc0 : 2 < 1186) (hc1 : 1186 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1186 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1186 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1187 (hc0 : 2 < 1187) (hc1 : 1187 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1187 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1187 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1188 (hc0 : 2 < 1188) (hc1 : 1188 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1188 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1188 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1189 (hc0 : 2 < 1189) (hc1 : 1189 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1189 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1189 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1190 (hc0 : 2 < 1190) (hc1 : 1190 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1190 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1190 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1191 (hc0 : 2 < 1191) (hc1 : 1191 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1191 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1191 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1192 (hc0 : 2 < 1192) (hc1 : 1192 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1192 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1192 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1193 (hc0 : 2 < 1193) (hc1 : 1193 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1193 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1193 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1194 (hc0 : 2 < 1194) (hc1 : 1194 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1194 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1194 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1195 (hc0 : 2 < 1195) (hc1 : 1195 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1195 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1195 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1196 (hc0 : 2 < 1196) (hc1 : 1196 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1196 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1196 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1197 (hc0 : 2 < 1197) (hc1 : 1197 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1197 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1197 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1198 (hc0 : 2 < 1198) (hc1 : 1198 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1198 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1198 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1199 (hc0 : 2 < 1199) (hc1 : 1199 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1199 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1199 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1200 (hc0 : 2 < 1200) (hc1 : 1200 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1200 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1200 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1201 (hc0 : 2 < 1201) (hc1 : 1201 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1201 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1201 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1202 (hc0 : 2 < 1202) (hc1 : 1202 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1202 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1202 ^ k) :=
  by exact ⟨4, by norm_num, by decide⟩
private theorem exists_1203 (hc0 : 2 < 1203) (hc1 : 1203 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1203 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1203 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1204 (hc0 : 2 < 1204) (hc1 : 1204 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1204 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1204 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1205 (hc0 : 2 < 1205) (hc1 : 1205 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1205 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1205 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1206 (hc0 : 2 < 1206) (hc1 : 1206 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1206 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1206 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1207 (hc0 : 2 < 1207) (hc1 : 1207 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1207 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1207 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1208 (hc0 : 2 < 1208) (hc1 : 1208 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1208 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1208 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1209 (hc0 : 2 < 1209) (hc1 : 1209 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1209 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1209 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1210 (hc0 : 2 < 1210) (hc1 : 1210 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1210 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1210 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1211 (hc0 : 2 < 1211) (hc1 : 1211 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1211 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1211 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1212 (hc0 : 2 < 1212) (hc1 : 1212 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1212 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1212 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1213 (hc0 : 2 < 1213) (hc1 : 1213 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1213 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1213 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1214 (hc0 : 2 < 1214) (hc1 : 1214 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1214 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1214 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1215 (hc0 : 2 < 1215) (hc1 : 1215 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1215 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1215 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1216 (hc0 : 2 < 1216) (hc1 : 1216 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1216 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1216 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1217 (hc0 : 2 < 1217) (hc1 : 1217 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1217 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1217 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1218 (hc0 : 2 < 1218) (hc1 : 1218 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1218 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1218 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_1219 (hc0 : 2 < 1219) (hc1 : 1219 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1219 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1219 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1220 (hc0 : 2 < 1220) (hc1 : 1220 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1220 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1220 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1221 (hc0 : 2 < 1221) (hc1 : 1221 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1221 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1221 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1222 (hc0 : 2 < 1222) (hc1 : 1222 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1222 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1222 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1223 (hc0 : 2 < 1223) (hc1 : 1223 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1223 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1223 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1224 (hc0 : 2 < 1224) (hc1 : 1224 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1224 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1224 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1225 (hc0 : 2 < 1225) (hc1 : 1225 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1225 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1225 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1226 (hc0 : 2 < 1226) (hc1 : 1226 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1226 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1226 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1227 (hc0 : 2 < 1227) (hc1 : 1227 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1227 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1227 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1228 (hc0 : 2 < 1228) (hc1 : 1228 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1228 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1228 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1229 (hc0 : 2 < 1229) (hc1 : 1229 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1229 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1229 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1230 (hc0 : 2 < 1230) (hc1 : 1230 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1230 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1230 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1231 (hc0 : 2 < 1231) (hc1 : 1231 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1231 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1231 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1232 (hc0 : 2 < 1232) (hc1 : 1232 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1232 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1232 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1233 (hc0 : 2 < 1233) (hc1 : 1233 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1233 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1233 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1234 (hc0 : 2 < 1234) (hc1 : 1234 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1234 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1234 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1235 (hc0 : 2 < 1235) (hc1 : 1235 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1235 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1235 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1236 (hc0 : 2 < 1236) (hc1 : 1236 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1236 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1236 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1237 (hc0 : 2 < 1237) (hc1 : 1237 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1237 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1237 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1238 (hc0 : 2 < 1238) (hc1 : 1238 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1238 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1238 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1239 (hc0 : 2 < 1239) (hc1 : 1239 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1239 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1239 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1240 (hc0 : 2 < 1240) (hc1 : 1240 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1240 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1240 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1241 (hc0 : 2 < 1241) (hc1 : 1241 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1241 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1241 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1242 (hc0 : 2 < 1242) (hc1 : 1242 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1242 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1242 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1243 (hc0 : 2 < 1243) (hc1 : 1243 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1243 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1243 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1244 (hc0 : 2 < 1244) (hc1 : 1244 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1244 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1244 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1245 (hc0 : 2 < 1245) (hc1 : 1245 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1245 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1245 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1246 (hc0 : 2 < 1246) (hc1 : 1246 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1246 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1246 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1247 (hc0 : 2 < 1247) (hc1 : 1247 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1247 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1247 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1248 (hc0 : 2 < 1248) (hc1 : 1248 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1248 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1248 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1249 (hc0 : 2 < 1249) (hc1 : 1249 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1249 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1249 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1250 (hc0 : 2 < 1250) (hc1 : 1250 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1250 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1250 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1251 (hc0 : 2 < 1251) (hc1 : 1251 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1251 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1251 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1252 (hc0 : 2 < 1252) (hc1 : 1252 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1252 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1252 ^ k) :=
  by exact ⟨3, by norm_num, by decide⟩
private theorem exists_1253 (hc0 : 2 < 1253) (hc1 : 1253 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1253 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1253 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1254 (hc0 : 2 < 1254) (hc1 : 1254 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1254 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1254 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1255 (hc0 : 2 < 1255) (hc1 : 1255 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1255 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1255 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1256 (hc0 : 2 < 1256) (hc1 : 1256 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1256 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1256 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1257 (hc0 : 2 < 1257) (hc1 : 1257 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1257 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1257 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1258 (hc0 : 2 < 1258) (hc1 : 1258 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1258 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1258 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1259 (hc0 : 2 < 1259) (hc1 : 1259 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1259 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1259 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1260 (hc0 : 2 < 1260) (hc1 : 1260 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1260 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1260 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1261 (hc0 : 2 < 1261) (hc1 : 1261 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1261 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1261 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1262 (hc0 : 2 < 1262) (hc1 : 1262 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1262 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1262 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1263 (hc0 : 2 < 1263) (hc1 : 1263 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1263 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1263 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1264 (hc0 : 2 < 1264) (hc1 : 1264 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1264 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1264 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1265 (hc0 : 2 < 1265) (hc1 : 1265 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1265 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1265 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1266 (hc0 : 2 < 1266) (hc1 : 1266 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1266 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1266 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1267 (hc0 : 2 < 1267) (hc1 : 1267 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1267 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1267 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1268 (hc0 : 2 < 1268) (hc1 : 1268 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1268 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1268 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1269 (hc0 : 2 < 1269) (hc1 : 1269 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1269 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1269 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1270 (hc0 : 2 < 1270) (hc1 : 1270 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1270 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1270 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1271 (hc0 : 2 < 1271) (hc1 : 1271 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1271 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1271 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1272 (hc0 : 2 < 1272) (hc1 : 1272 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1272 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1272 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1273 (hc0 : 2 < 1273) (hc1 : 1273 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1273 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1273 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1274 (hc0 : 2 < 1274) (hc1 : 1274 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1274 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1274 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1275 (hc0 : 2 < 1275) (hc1 : 1275 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1275 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1275 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1276 (hc0 : 2 < 1276) (hc1 : 1276 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1276 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1276 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1277 (hc0 : 2 < 1277) (hc1 : 1277 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1277 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1277 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1278 (hc0 : 2 < 1278) (hc1 : 1278 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1278 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1278 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1279 (hc0 : 2 < 1279) (hc1 : 1279 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1279 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1279 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1280 (hc0 : 2 < 1280) (hc1 : 1280 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1280 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1280 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1281 (hc0 : 2 < 1281) (hc1 : 1281 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1281 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1281 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1282 (hc0 : 2 < 1282) (hc1 : 1282 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1282 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1282 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1283 (hc0 : 2 < 1283) (hc1 : 1283 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1283 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1283 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1284 (hc0 : 2 < 1284) (hc1 : 1284 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1284 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1284 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1285 (hc0 : 2 < 1285) (hc1 : 1285 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1285 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1285 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1286 (hc0 : 2 < 1286) (hc1 : 1286 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1286 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1286 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1287 (hc0 : 2 < 1287) (hc1 : 1287 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1287 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1287 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1288 (hc0 : 2 < 1288) (hc1 : 1288 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1288 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1288 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1289 (hc0 : 2 < 1289) (hc1 : 1289 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1289 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1289 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1290 (hc0 : 2 < 1290) (hc1 : 1290 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1290 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1290 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1291 (hc0 : 2 < 1291) (hc1 : 1291 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1291 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1291 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1292 (hc0 : 2 < 1292) (hc1 : 1292 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1292 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1292 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1293 (hc0 : 2 < 1293) (hc1 : 1293 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1293 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1293 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1294 (hc0 : 2 < 1294) (hc1 : 1294 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1294 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1294 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1295 (hc0 : 2 < 1295) (hc1 : 1295 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1295 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1295 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1296 (hc0 : 2 < 1296) (hc1 : 1296 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1296 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1296 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1297 (hc0 : 2 < 1297) (hc1 : 1297 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1297 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1297 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1298 (hc0 : 2 < 1298) (hc1 : 1298 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1298 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1298 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1299 (hc0 : 2 < 1299) (hc1 : 1299 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1299 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1299 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_1300 (hc0 : 2 < 1300) (hc1 : 1300 % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : 1300 % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (1300 ^ k) :=
  by exact absurd hc2 (by decide)
private theorem exists_block_3_27 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 27) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_3 hc0 hc1 hc2
  · exact exists_4 hc0 hc1 hc2
  · exact exists_5 hc0 hc1 hc2
  · exact exists_6 hc0 hc1 hc2
  · exact exists_7 hc0 hc1 hc2
  · exact exists_8 hc0 hc1 hc2
  · exact exists_9 hc0 hc1 hc2
  · exact exists_10 hc0 hc1 hc2
  · exact exists_11 hc0 hc1 hc2
  · exact exists_12 hc0 hc1 hc2
  · exact exists_13 hc0 hc1 hc2
  · exact exists_14 hc0 hc1 hc2
  · exact exists_15 hc0 hc1 hc2
  · exact exists_16 hc0 hc1 hc2
  · exact exists_17 hc0 hc1 hc2
  · exact exists_18 hc0 hc1 hc2
  · exact exists_19 hc0 hc1 hc2
  · exact exists_20 hc0 hc1 hc2
  · exact exists_21 hc0 hc1 hc2
  · exact exists_22 hc0 hc1 hc2
  · exact exists_23 hc0 hc1 hc2
  · exact exists_24 hc0 hc1 hc2
  · exact exists_25 hc0 hc1 hc2
  · exact exists_26 hc0 hc1 hc2
  · exact exists_27 hc0 hc1 hc2
private theorem exists_block_28_52 (n : ℕ) (hlo : 28 ≤ n) (hhi : n ≤ 52) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_28 hc0 hc1 hc2
  · exact exists_29 hc0 hc1 hc2
  · exact exists_30 hc0 hc1 hc2
  · exact exists_31 hc0 hc1 hc2
  · exact exists_32 hc0 hc1 hc2
  · exact exists_33 hc0 hc1 hc2
  · exact exists_34 hc0 hc1 hc2
  · exact exists_35 hc0 hc1 hc2
  · exact exists_36 hc0 hc1 hc2
  · exact exists_37 hc0 hc1 hc2
  · exact exists_38 hc0 hc1 hc2
  · exact exists_39 hc0 hc1 hc2
  · exact exists_40 hc0 hc1 hc2
  · exact exists_41 hc0 hc1 hc2
  · exact exists_42 hc0 hc1 hc2
  · exact exists_43 hc0 hc1 hc2
  · exact exists_44 hc0 hc1 hc2
  · exact exists_45 hc0 hc1 hc2
  · exact exists_46 hc0 hc1 hc2
  · exact exists_47 hc0 hc1 hc2
  · exact exists_48 hc0 hc1 hc2
  · exact exists_49 hc0 hc1 hc2
  · exact exists_50 hc0 hc1 hc2
  · exact exists_51 hc0 hc1 hc2
  · exact exists_52 hc0 hc1 hc2
private theorem exists_block_53_77 (n : ℕ) (hlo : 53 ≤ n) (hhi : n ≤ 77) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_53 hc0 hc1 hc2
  · exact exists_54 hc0 hc1 hc2
  · exact exists_55 hc0 hc1 hc2
  · exact exists_56 hc0 hc1 hc2
  · exact exists_57 hc0 hc1 hc2
  · exact exists_58 hc0 hc1 hc2
  · exact exists_59 hc0 hc1 hc2
  · exact exists_60 hc0 hc1 hc2
  · exact exists_61 hc0 hc1 hc2
  · exact exists_62 hc0 hc1 hc2
  · exact exists_63 hc0 hc1 hc2
  · exact exists_64 hc0 hc1 hc2
  · exact exists_65 hc0 hc1 hc2
  · exact exists_66 hc0 hc1 hc2
  · exact exists_67 hc0 hc1 hc2
  · exact exists_68 hc0 hc1 hc2
  · exact exists_69 hc0 hc1 hc2
  · exact exists_70 hc0 hc1 hc2
  · exact exists_71 hc0 hc1 hc2
  · exact exists_72 hc0 hc1 hc2
  · exact exists_73 hc0 hc1 hc2
  · exact exists_74 hc0 hc1 hc2
  · exact exists_75 hc0 hc1 hc2
  · exact exists_76 hc0 hc1 hc2
  · exact exists_77 hc0 hc1 hc2
private theorem exists_block_78_102 (n : ℕ) (hlo : 78 ≤ n) (hhi : n ≤ 102) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_78 hc0 hc1 hc2
  · exact exists_79 hc0 hc1 hc2
  · exact exists_80 hc0 hc1 hc2
  · exact exists_81 hc0 hc1 hc2
  · exact exists_82 hc0 hc1 hc2
  · exact exists_83 hc0 hc1 hc2
  · exact exists_84 hc0 hc1 hc2
  · exact exists_85 hc0 hc1 hc2
  · exact exists_86 hc0 hc1 hc2
  · exact exists_87 hc0 hc1 hc2
  · exact exists_88 hc0 hc1 hc2
  · exact exists_89 hc0 hc1 hc2
  · exact exists_90 hc0 hc1 hc2
  · exact exists_91 hc0 hc1 hc2
  · exact exists_92 hc0 hc1 hc2
  · exact exists_93 hc0 hc1 hc2
  · exact exists_94 hc0 hc1 hc2
  · exact exists_95 hc0 hc1 hc2
  · exact exists_96 hc0 hc1 hc2
  · exact exists_97 hc0 hc1 hc2
  · exact exists_98 hc0 hc1 hc2
  · exact exists_99 hc0 hc1 hc2
  · exact exists_100 hc0 hc1 hc2
  · exact exists_101 hc0 hc1 hc2
  · exact exists_102 hc0 hc1 hc2
private theorem exists_block_103_127 (n : ℕ) (hlo : 103 ≤ n) (hhi : n ≤ 127) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_103 hc0 hc1 hc2
  · exact exists_104 hc0 hc1 hc2
  · exact exists_105 hc0 hc1 hc2
  · exact exists_106 hc0 hc1 hc2
  · exact exists_107 hc0 hc1 hc2
  · exact exists_108 hc0 hc1 hc2
  · exact exists_109 hc0 hc1 hc2
  · exact exists_110 hc0 hc1 hc2
  · exact exists_111 hc0 hc1 hc2
  · exact exists_112 hc0 hc1 hc2
  · exact exists_113 hc0 hc1 hc2
  · exact exists_114 hc0 hc1 hc2
  · exact exists_115 hc0 hc1 hc2
  · exact exists_116 hc0 hc1 hc2
  · exact exists_117 hc0 hc1 hc2
  · exact exists_118 hc0 hc1 hc2
  · exact exists_119 hc0 hc1 hc2
  · exact exists_120 hc0 hc1 hc2
  · exact exists_121 hc0 hc1 hc2
  · exact exists_122 hc0 hc1 hc2
  · exact exists_123 hc0 hc1 hc2
  · exact exists_124 hc0 hc1 hc2
  · exact exists_125 hc0 hc1 hc2
  · exact exists_126 hc0 hc1 hc2
  · exact exists_127 hc0 hc1 hc2
private theorem exists_block_128_152 (n : ℕ) (hlo : 128 ≤ n) (hhi : n ≤ 152) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_128 hc0 hc1 hc2
  · exact exists_129 hc0 hc1 hc2
  · exact exists_130 hc0 hc1 hc2
  · exact exists_131 hc0 hc1 hc2
  · exact exists_132 hc0 hc1 hc2
  · exact exists_133 hc0 hc1 hc2
  · exact exists_134 hc0 hc1 hc2
  · exact exists_135 hc0 hc1 hc2
  · exact exists_136 hc0 hc1 hc2
  · exact exists_137 hc0 hc1 hc2
  · exact exists_138 hc0 hc1 hc2
  · exact exists_139 hc0 hc1 hc2
  · exact exists_140 hc0 hc1 hc2
  · exact exists_141 hc0 hc1 hc2
  · exact exists_142 hc0 hc1 hc2
  · exact exists_143 hc0 hc1 hc2
  · exact exists_144 hc0 hc1 hc2
  · exact exists_145 hc0 hc1 hc2
  · exact exists_146 hc0 hc1 hc2
  · exact exists_147 hc0 hc1 hc2
  · exact exists_148 hc0 hc1 hc2
  · exact exists_149 hc0 hc1 hc2
  · exact exists_150 hc0 hc1 hc2
  · exact exists_151 hc0 hc1 hc2
  · exact exists_152 hc0 hc1 hc2
private theorem exists_block_153_177 (n : ℕ) (hlo : 153 ≤ n) (hhi : n ≤ 177) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_153 hc0 hc1 hc2
  · exact exists_154 hc0 hc1 hc2
  · exact exists_155 hc0 hc1 hc2
  · exact exists_156 hc0 hc1 hc2
  · exact exists_157 hc0 hc1 hc2
  · exact exists_158 hc0 hc1 hc2
  · exact exists_159 hc0 hc1 hc2
  · exact exists_160 hc0 hc1 hc2
  · exact exists_161 hc0 hc1 hc2
  · exact exists_162 hc0 hc1 hc2
  · exact exists_163 hc0 hc1 hc2
  · exact exists_164 hc0 hc1 hc2
  · exact exists_165 hc0 hc1 hc2
  · exact exists_166 hc0 hc1 hc2
  · exact exists_167 hc0 hc1 hc2
  · exact exists_168 hc0 hc1 hc2
  · exact exists_169 hc0 hc1 hc2
  · exact exists_170 hc0 hc1 hc2
  · exact exists_171 hc0 hc1 hc2
  · exact exists_172 hc0 hc1 hc2
  · exact exists_173 hc0 hc1 hc2
  · exact exists_174 hc0 hc1 hc2
  · exact exists_175 hc0 hc1 hc2
  · exact exists_176 hc0 hc1 hc2
  · exact exists_177 hc0 hc1 hc2
private theorem exists_block_178_202 (n : ℕ) (hlo : 178 ≤ n) (hhi : n ≤ 202) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_178 hc0 hc1 hc2
  · exact exists_179 hc0 hc1 hc2
  · exact exists_180 hc0 hc1 hc2
  · exact exists_181 hc0 hc1 hc2
  · exact exists_182 hc0 hc1 hc2
  · exact exists_183 hc0 hc1 hc2
  · exact exists_184 hc0 hc1 hc2
  · exact exists_185 hc0 hc1 hc2
  · exact exists_186 hc0 hc1 hc2
  · exact exists_187 hc0 hc1 hc2
  · exact exists_188 hc0 hc1 hc2
  · exact exists_189 hc0 hc1 hc2
  · exact exists_190 hc0 hc1 hc2
  · exact exists_191 hc0 hc1 hc2
  · exact exists_192 hc0 hc1 hc2
  · exact exists_193 hc0 hc1 hc2
  · exact exists_194 hc0 hc1 hc2
  · exact exists_195 hc0 hc1 hc2
  · exact exists_196 hc0 hc1 hc2
  · exact exists_197 hc0 hc1 hc2
  · exact exists_198 hc0 hc1 hc2
  · exact exists_199 hc0 hc1 hc2
  · exact exists_200 hc0 hc1 hc2
  · exact exists_201 hc0 hc1 hc2
  · exact exists_202 hc0 hc1 hc2
private theorem exists_block_203_227 (n : ℕ) (hlo : 203 ≤ n) (hhi : n ≤ 227) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_203 hc0 hc1 hc2
  · exact exists_204 hc0 hc1 hc2
  · exact exists_205 hc0 hc1 hc2
  · exact exists_206 hc0 hc1 hc2
  · exact exists_207 hc0 hc1 hc2
  · exact exists_208 hc0 hc1 hc2
  · exact exists_209 hc0 hc1 hc2
  · exact exists_210 hc0 hc1 hc2
  · exact exists_211 hc0 hc1 hc2
  · exact exists_212 hc0 hc1 hc2
  · exact exists_213 hc0 hc1 hc2
  · exact exists_214 hc0 hc1 hc2
  · exact exists_215 hc0 hc1 hc2
  · exact exists_216 hc0 hc1 hc2
  · exact exists_217 hc0 hc1 hc2
  · exact exists_218 hc0 hc1 hc2
  · exact exists_219 hc0 hc1 hc2
  · exact exists_220 hc0 hc1 hc2
  · exact exists_221 hc0 hc1 hc2
  · exact exists_222 hc0 hc1 hc2
  · exact exists_223 hc0 hc1 hc2
  · exact exists_224 hc0 hc1 hc2
  · exact exists_225 hc0 hc1 hc2
  · exact exists_226 hc0 hc1 hc2
  · exact exists_227 hc0 hc1 hc2
private theorem exists_block_228_252 (n : ℕ) (hlo : 228 ≤ n) (hhi : n ≤ 252) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_228 hc0 hc1 hc2
  · exact exists_229 hc0 hc1 hc2
  · exact exists_230 hc0 hc1 hc2
  · exact exists_231 hc0 hc1 hc2
  · exact exists_232 hc0 hc1 hc2
  · exact exists_233 hc0 hc1 hc2
  · exact exists_234 hc0 hc1 hc2
  · exact exists_235 hc0 hc1 hc2
  · exact exists_236 hc0 hc1 hc2
  · exact exists_237 hc0 hc1 hc2
  · exact exists_238 hc0 hc1 hc2
  · exact exists_239 hc0 hc1 hc2
  · exact exists_240 hc0 hc1 hc2
  · exact exists_241 hc0 hc1 hc2
  · exact exists_242 hc0 hc1 hc2
  · exact exists_243 hc0 hc1 hc2
  · exact exists_244 hc0 hc1 hc2
  · exact exists_245 hc0 hc1 hc2
  · exact exists_246 hc0 hc1 hc2
  · exact exists_247 hc0 hc1 hc2
  · exact exists_248 hc0 hc1 hc2
  · exact exists_249 hc0 hc1 hc2
  · exact exists_250 hc0 hc1 hc2
  · exact exists_251 hc0 hc1 hc2
  · exact exists_252 hc0 hc1 hc2
private theorem exists_block_253_277 (n : ℕ) (hlo : 253 ≤ n) (hhi : n ≤ 277) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_253 hc0 hc1 hc2
  · exact exists_254 hc0 hc1 hc2
  · exact exists_255 hc0 hc1 hc2
  · exact exists_256 hc0 hc1 hc2
  · exact exists_257 hc0 hc1 hc2
  · exact exists_258 hc0 hc1 hc2
  · exact exists_259 hc0 hc1 hc2
  · exact exists_260 hc0 hc1 hc2
  · exact exists_261 hc0 hc1 hc2
  · exact exists_262 hc0 hc1 hc2
  · exact exists_263 hc0 hc1 hc2
  · exact exists_264 hc0 hc1 hc2
  · exact exists_265 hc0 hc1 hc2
  · exact exists_266 hc0 hc1 hc2
  · exact exists_267 hc0 hc1 hc2
  · exact exists_268 hc0 hc1 hc2
  · exact exists_269 hc0 hc1 hc2
  · exact exists_270 hc0 hc1 hc2
  · exact exists_271 hc0 hc1 hc2
  · exact exists_272 hc0 hc1 hc2
  · exact exists_273 hc0 hc1 hc2
  · exact exists_274 hc0 hc1 hc2
  · exact exists_275 hc0 hc1 hc2
  · exact exists_276 hc0 hc1 hc2
  · exact exists_277 hc0 hc1 hc2
private theorem exists_block_278_302 (n : ℕ) (hlo : 278 ≤ n) (hhi : n ≤ 302) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_278 hc0 hc1 hc2
  · exact exists_279 hc0 hc1 hc2
  · exact exists_280 hc0 hc1 hc2
  · exact exists_281 hc0 hc1 hc2
  · exact exists_282 hc0 hc1 hc2
  · exact exists_283 hc0 hc1 hc2
  · exact exists_284 hc0 hc1 hc2
  · exact exists_285 hc0 hc1 hc2
  · exact exists_286 hc0 hc1 hc2
  · exact exists_287 hc0 hc1 hc2
  · exact exists_288 hc0 hc1 hc2
  · exact exists_289 hc0 hc1 hc2
  · exact exists_290 hc0 hc1 hc2
  · exact exists_291 hc0 hc1 hc2
  · exact exists_292 hc0 hc1 hc2
  · exact exists_293 hc0 hc1 hc2
  · exact exists_294 hc0 hc1 hc2
  · exact exists_295 hc0 hc1 hc2
  · exact exists_296 hc0 hc1 hc2
  · exact exists_297 hc0 hc1 hc2
  · exact exists_298 hc0 hc1 hc2
  · exact exists_299 hc0 hc1 hc2
  · exact exists_300 hc0 hc1 hc2
  · exact exists_301 hc0 hc1 hc2
  · exact exists_302 hc0 hc1 hc2
private theorem exists_block_303_327 (n : ℕ) (hlo : 303 ≤ n) (hhi : n ≤ 327) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_303 hc0 hc1 hc2
  · exact exists_304 hc0 hc1 hc2
  · exact exists_305 hc0 hc1 hc2
  · exact exists_306 hc0 hc1 hc2
  · exact exists_307 hc0 hc1 hc2
  · exact exists_308 hc0 hc1 hc2
  · exact exists_309 hc0 hc1 hc2
  · exact exists_310 hc0 hc1 hc2
  · exact exists_311 hc0 hc1 hc2
  · exact exists_312 hc0 hc1 hc2
  · exact exists_313 hc0 hc1 hc2
  · exact exists_314 hc0 hc1 hc2
  · exact exists_315 hc0 hc1 hc2
  · exact exists_316 hc0 hc1 hc2
  · exact exists_317 hc0 hc1 hc2
  · exact exists_318 hc0 hc1 hc2
  · exact exists_319 hc0 hc1 hc2
  · exact exists_320 hc0 hc1 hc2
  · exact exists_321 hc0 hc1 hc2
  · exact exists_322 hc0 hc1 hc2
  · exact exists_323 hc0 hc1 hc2
  · exact exists_324 hc0 hc1 hc2
  · exact exists_325 hc0 hc1 hc2
  · exact exists_326 hc0 hc1 hc2
  · exact exists_327 hc0 hc1 hc2
private theorem exists_block_328_352 (n : ℕ) (hlo : 328 ≤ n) (hhi : n ≤ 352) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_328 hc0 hc1 hc2
  · exact exists_329 hc0 hc1 hc2
  · exact exists_330 hc0 hc1 hc2
  · exact exists_331 hc0 hc1 hc2
  · exact exists_332 hc0 hc1 hc2
  · exact exists_333 hc0 hc1 hc2
  · exact exists_334 hc0 hc1 hc2
  · exact exists_335 hc0 hc1 hc2
  · exact exists_336 hc0 hc1 hc2
  · exact exists_337 hc0 hc1 hc2
  · exact exists_338 hc0 hc1 hc2
  · exact exists_339 hc0 hc1 hc2
  · exact exists_340 hc0 hc1 hc2
  · exact exists_341 hc0 hc1 hc2
  · exact exists_342 hc0 hc1 hc2
  · exact exists_343 hc0 hc1 hc2
  · exact exists_344 hc0 hc1 hc2
  · exact exists_345 hc0 hc1 hc2
  · exact exists_346 hc0 hc1 hc2
  · exact exists_347 hc0 hc1 hc2
  · exact exists_348 hc0 hc1 hc2
  · exact exists_349 hc0 hc1 hc2
  · exact exists_350 hc0 hc1 hc2
  · exact exists_351 hc0 hc1 hc2
  · exact exists_352 hc0 hc1 hc2
private theorem exists_block_353_377 (n : ℕ) (hlo : 353 ≤ n) (hhi : n ≤ 377) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_353 hc0 hc1 hc2
  · exact exists_354 hc0 hc1 hc2
  · exact exists_355 hc0 hc1 hc2
  · exact exists_356 hc0 hc1 hc2
  · exact exists_357 hc0 hc1 hc2
  · exact exists_358 hc0 hc1 hc2
  · exact exists_359 hc0 hc1 hc2
  · exact exists_360 hc0 hc1 hc2
  · exact exists_361 hc0 hc1 hc2
  · exact exists_362 hc0 hc1 hc2
  · exact exists_363 hc0 hc1 hc2
  · exact exists_364 hc0 hc1 hc2
  · exact exists_365 hc0 hc1 hc2
  · exact exists_366 hc0 hc1 hc2
  · exact exists_367 hc0 hc1 hc2
  · exact exists_368 hc0 hc1 hc2
  · exact exists_369 hc0 hc1 hc2
  · exact exists_370 hc0 hc1 hc2
  · exact exists_371 hc0 hc1 hc2
  · exact exists_372 hc0 hc1 hc2
  · exact exists_373 hc0 hc1 hc2
  · exact exists_374 hc0 hc1 hc2
  · exact exists_375 hc0 hc1 hc2
  · exact exists_376 hc0 hc1 hc2
  · exact exists_377 hc0 hc1 hc2
private theorem exists_block_378_402 (n : ℕ) (hlo : 378 ≤ n) (hhi : n ≤ 402) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_378 hc0 hc1 hc2
  · exact exists_379 hc0 hc1 hc2
  · exact exists_380 hc0 hc1 hc2
  · exact exists_381 hc0 hc1 hc2
  · exact exists_382 hc0 hc1 hc2
  · exact exists_383 hc0 hc1 hc2
  · exact exists_384 hc0 hc1 hc2
  · exact exists_385 hc0 hc1 hc2
  · exact exists_386 hc0 hc1 hc2
  · exact exists_387 hc0 hc1 hc2
  · exact exists_388 hc0 hc1 hc2
  · exact exists_389 hc0 hc1 hc2
  · exact exists_390 hc0 hc1 hc2
  · exact exists_391 hc0 hc1 hc2
  · exact exists_392 hc0 hc1 hc2
  · exact exists_393 hc0 hc1 hc2
  · exact exists_394 hc0 hc1 hc2
  · exact exists_395 hc0 hc1 hc2
  · exact exists_396 hc0 hc1 hc2
  · exact exists_397 hc0 hc1 hc2
  · exact exists_398 hc0 hc1 hc2
  · exact exists_399 hc0 hc1 hc2
  · exact exists_400 hc0 hc1 hc2
  · exact exists_401 hc0 hc1 hc2
  · exact exists_402 hc0 hc1 hc2
private theorem exists_block_403_427 (n : ℕ) (hlo : 403 ≤ n) (hhi : n ≤ 427) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_403 hc0 hc1 hc2
  · exact exists_404 hc0 hc1 hc2
  · exact exists_405 hc0 hc1 hc2
  · exact exists_406 hc0 hc1 hc2
  · exact exists_407 hc0 hc1 hc2
  · exact exists_408 hc0 hc1 hc2
  · exact exists_409 hc0 hc1 hc2
  · exact exists_410 hc0 hc1 hc2
  · exact exists_411 hc0 hc1 hc2
  · exact exists_412 hc0 hc1 hc2
  · exact exists_413 hc0 hc1 hc2
  · exact exists_414 hc0 hc1 hc2
  · exact exists_415 hc0 hc1 hc2
  · exact exists_416 hc0 hc1 hc2
  · exact exists_417 hc0 hc1 hc2
  · exact exists_418 hc0 hc1 hc2
  · exact exists_419 hc0 hc1 hc2
  · exact exists_420 hc0 hc1 hc2
  · exact exists_421 hc0 hc1 hc2
  · exact exists_422 hc0 hc1 hc2
  · exact exists_423 hc0 hc1 hc2
  · exact exists_424 hc0 hc1 hc2
  · exact exists_425 hc0 hc1 hc2
  · exact exists_426 hc0 hc1 hc2
  · exact exists_427 hc0 hc1 hc2
private theorem exists_block_428_452 (n : ℕ) (hlo : 428 ≤ n) (hhi : n ≤ 452) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_428 hc0 hc1 hc2
  · exact exists_429 hc0 hc1 hc2
  · exact exists_430 hc0 hc1 hc2
  · exact exists_431 hc0 hc1 hc2
  · exact exists_432 hc0 hc1 hc2
  · exact exists_433 hc0 hc1 hc2
  · exact exists_434 hc0 hc1 hc2
  · exact exists_435 hc0 hc1 hc2
  · exact exists_436 hc0 hc1 hc2
  · exact exists_437 hc0 hc1 hc2
  · exact exists_438 hc0 hc1 hc2
  · exact exists_439 hc0 hc1 hc2
  · exact exists_440 hc0 hc1 hc2
  · exact exists_441 hc0 hc1 hc2
  · exact exists_442 hc0 hc1 hc2
  · exact exists_443 hc0 hc1 hc2
  · exact exists_444 hc0 hc1 hc2
  · exact exists_445 hc0 hc1 hc2
  · exact exists_446 hc0 hc1 hc2
  · exact exists_447 hc0 hc1 hc2
  · exact exists_448 hc0 hc1 hc2
  · exact exists_449 hc0 hc1 hc2
  · exact exists_450 hc0 hc1 hc2
  · exact exists_451 hc0 hc1 hc2
  · exact exists_452 hc0 hc1 hc2
private theorem exists_block_453_477 (n : ℕ) (hlo : 453 ≤ n) (hhi : n ≤ 477) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_453 hc0 hc1 hc2
  · exact exists_454 hc0 hc1 hc2
  · exact exists_455 hc0 hc1 hc2
  · exact exists_456 hc0 hc1 hc2
  · exact exists_457 hc0 hc1 hc2
  · exact exists_458 hc0 hc1 hc2
  · exact exists_459 hc0 hc1 hc2
  · exact exists_460 hc0 hc1 hc2
  · exact exists_461 hc0 hc1 hc2
  · exact exists_462 hc0 hc1 hc2
  · exact exists_463 hc0 hc1 hc2
  · exact exists_464 hc0 hc1 hc2
  · exact exists_465 hc0 hc1 hc2
  · exact exists_466 hc0 hc1 hc2
  · exact exists_467 hc0 hc1 hc2
  · exact exists_468 hc0 hc1 hc2
  · exact exists_469 hc0 hc1 hc2
  · exact exists_470 hc0 hc1 hc2
  · exact exists_471 hc0 hc1 hc2
  · exact exists_472 hc0 hc1 hc2
  · exact exists_473 hc0 hc1 hc2
  · exact exists_474 hc0 hc1 hc2
  · exact exists_475 hc0 hc1 hc2
  · exact exists_476 hc0 hc1 hc2
  · exact exists_477 hc0 hc1 hc2
private theorem exists_block_478_502 (n : ℕ) (hlo : 478 ≤ n) (hhi : n ≤ 502) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_478 hc0 hc1 hc2
  · exact exists_479 hc0 hc1 hc2
  · exact exists_480 hc0 hc1 hc2
  · exact exists_481 hc0 hc1 hc2
  · exact exists_482 hc0 hc1 hc2
  · exact exists_483 hc0 hc1 hc2
  · exact exists_484 hc0 hc1 hc2
  · exact exists_485 hc0 hc1 hc2
  · exact exists_486 hc0 hc1 hc2
  · exact exists_487 hc0 hc1 hc2
  · exact exists_488 hc0 hc1 hc2
  · exact exists_489 hc0 hc1 hc2
  · exact exists_490 hc0 hc1 hc2
  · exact exists_491 hc0 hc1 hc2
  · exact exists_492 hc0 hc1 hc2
  · exact exists_493 hc0 hc1 hc2
  · exact exists_494 hc0 hc1 hc2
  · exact exists_495 hc0 hc1 hc2
  · exact exists_496 hc0 hc1 hc2
  · exact exists_497 hc0 hc1 hc2
  · exact exists_498 hc0 hc1 hc2
  · exact exists_499 hc0 hc1 hc2
  · exact exists_500 hc0 hc1 hc2
  · exact exists_501 hc0 hc1 hc2
  · exact exists_502 hc0 hc1 hc2
private theorem exists_block_503_527 (n : ℕ) (hlo : 503 ≤ n) (hhi : n ≤ 527) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_503 hc0 hc1 hc2
  · exact exists_504 hc0 hc1 hc2
  · exact exists_505 hc0 hc1 hc2
  · exact exists_506 hc0 hc1 hc2
  · exact exists_507 hc0 hc1 hc2
  · exact exists_508 hc0 hc1 hc2
  · exact exists_509 hc0 hc1 hc2
  · exact exists_510 hc0 hc1 hc2
  · exact exists_511 hc0 hc1 hc2
  · exact exists_512 hc0 hc1 hc2
  · exact exists_513 hc0 hc1 hc2
  · exact exists_514 hc0 hc1 hc2
  · exact exists_515 hc0 hc1 hc2
  · exact exists_516 hc0 hc1 hc2
  · exact exists_517 hc0 hc1 hc2
  · exact exists_518 hc0 hc1 hc2
  · exact exists_519 hc0 hc1 hc2
  · exact exists_520 hc0 hc1 hc2
  · exact exists_521 hc0 hc1 hc2
  · exact exists_522 hc0 hc1 hc2
  · exact exists_523 hc0 hc1 hc2
  · exact exists_524 hc0 hc1 hc2
  · exact exists_525 hc0 hc1 hc2
  · exact exists_526 hc0 hc1 hc2
  · exact exists_527 hc0 hc1 hc2
private theorem exists_block_528_552 (n : ℕ) (hlo : 528 ≤ n) (hhi : n ≤ 552) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_528 hc0 hc1 hc2
  · exact exists_529 hc0 hc1 hc2
  · exact exists_530 hc0 hc1 hc2
  · exact exists_531 hc0 hc1 hc2
  · exact exists_532 hc0 hc1 hc2
  · exact exists_533 hc0 hc1 hc2
  · exact exists_534 hc0 hc1 hc2
  · exact exists_535 hc0 hc1 hc2
  · exact exists_536 hc0 hc1 hc2
  · exact exists_537 hc0 hc1 hc2
  · exact exists_538 hc0 hc1 hc2
  · exact exists_539 hc0 hc1 hc2
  · exact exists_540 hc0 hc1 hc2
  · exact exists_541 hc0 hc1 hc2
  · exact exists_542 hc0 hc1 hc2
  · exact exists_543 hc0 hc1 hc2
  · exact exists_544 hc0 hc1 hc2
  · exact exists_545 hc0 hc1 hc2
  · exact exists_546 hc0 hc1 hc2
  · exact exists_547 hc0 hc1 hc2
  · exact exists_548 hc0 hc1 hc2
  · exact exists_549 hc0 hc1 hc2
  · exact exists_550 hc0 hc1 hc2
  · exact exists_551 hc0 hc1 hc2
  · exact exists_552 hc0 hc1 hc2
private theorem exists_block_553_577 (n : ℕ) (hlo : 553 ≤ n) (hhi : n ≤ 577) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_553 hc0 hc1 hc2
  · exact exists_554 hc0 hc1 hc2
  · exact exists_555 hc0 hc1 hc2
  · exact exists_556 hc0 hc1 hc2
  · exact exists_557 hc0 hc1 hc2
  · exact exists_558 hc0 hc1 hc2
  · exact exists_559 hc0 hc1 hc2
  · exact exists_560 hc0 hc1 hc2
  · exact exists_561 hc0 hc1 hc2
  · exact exists_562 hc0 hc1 hc2
  · exact exists_563 hc0 hc1 hc2
  · exact exists_564 hc0 hc1 hc2
  · exact exists_565 hc0 hc1 hc2
  · exact exists_566 hc0 hc1 hc2
  · exact exists_567 hc0 hc1 hc2
  · exact exists_568 hc0 hc1 hc2
  · exact exists_569 hc0 hc1 hc2
  · exact exists_570 hc0 hc1 hc2
  · exact exists_571 hc0 hc1 hc2
  · exact exists_572 hc0 hc1 hc2
  · exact exists_573 hc0 hc1 hc2
  · exact exists_574 hc0 hc1 hc2
  · exact exists_575 hc0 hc1 hc2
  · exact exists_576 hc0 hc1 hc2
  · exact exists_577 hc0 hc1 hc2
private theorem exists_block_578_602 (n : ℕ) (hlo : 578 ≤ n) (hhi : n ≤ 602) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_578 hc0 hc1 hc2
  · exact exists_579 hc0 hc1 hc2
  · exact exists_580 hc0 hc1 hc2
  · exact exists_581 hc0 hc1 hc2
  · exact exists_582 hc0 hc1 hc2
  · exact exists_583 hc0 hc1 hc2
  · exact exists_584 hc0 hc1 hc2
  · exact exists_585 hc0 hc1 hc2
  · exact exists_586 hc0 hc1 hc2
  · exact exists_587 hc0 hc1 hc2
  · exact exists_588 hc0 hc1 hc2
  · exact exists_589 hc0 hc1 hc2
  · exact exists_590 hc0 hc1 hc2
  · exact exists_591 hc0 hc1 hc2
  · exact exists_592 hc0 hc1 hc2
  · exact exists_593 hc0 hc1 hc2
  · exact exists_594 hc0 hc1 hc2
  · exact exists_595 hc0 hc1 hc2
  · exact exists_596 hc0 hc1 hc2
  · exact exists_597 hc0 hc1 hc2
  · exact exists_598 hc0 hc1 hc2
  · exact exists_599 hc0 hc1 hc2
  · exact exists_600 hc0 hc1 hc2
  · exact exists_601 hc0 hc1 hc2
  · exact exists_602 hc0 hc1 hc2
private theorem exists_block_603_627 (n : ℕ) (hlo : 603 ≤ n) (hhi : n ≤ 627) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_603 hc0 hc1 hc2
  · exact exists_604 hc0 hc1 hc2
  · exact exists_605 hc0 hc1 hc2
  · exact exists_606 hc0 hc1 hc2
  · exact exists_607 hc0 hc1 hc2
  · exact exists_608 hc0 hc1 hc2
  · exact exists_609 hc0 hc1 hc2
  · exact exists_610 hc0 hc1 hc2
  · exact exists_611 hc0 hc1 hc2
  · exact exists_612 hc0 hc1 hc2
  · exact exists_613 hc0 hc1 hc2
  · exact exists_614 hc0 hc1 hc2
  · exact exists_615 hc0 hc1 hc2
  · exact exists_616 hc0 hc1 hc2
  · exact exists_617 hc0 hc1 hc2
  · exact exists_618 hc0 hc1 hc2
  · exact exists_619 hc0 hc1 hc2
  · exact exists_620 hc0 hc1 hc2
  · exact exists_621 hc0 hc1 hc2
  · exact exists_622 hc0 hc1 hc2
  · exact exists_623 hc0 hc1 hc2
  · exact exists_624 hc0 hc1 hc2
  · exact exists_625 hc0 hc1 hc2
  · exact exists_626 hc0 hc1 hc2
  · exact exists_627 hc0 hc1 hc2
private theorem exists_block_628_652 (n : ℕ) (hlo : 628 ≤ n) (hhi : n ≤ 652) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_628 hc0 hc1 hc2
  · exact exists_629 hc0 hc1 hc2
  · exact exists_630 hc0 hc1 hc2
  · exact exists_631 hc0 hc1 hc2
  · exact exists_632 hc0 hc1 hc2
  · exact exists_633 hc0 hc1 hc2
  · exact exists_634 hc0 hc1 hc2
  · exact exists_635 hc0 hc1 hc2
  · exact exists_636 hc0 hc1 hc2
  · exact exists_637 hc0 hc1 hc2
  · exact exists_638 hc0 hc1 hc2
  · exact exists_639 hc0 hc1 hc2
  · exact exists_640 hc0 hc1 hc2
  · exact exists_641 hc0 hc1 hc2
  · exact exists_642 hc0 hc1 hc2
  · exact exists_643 hc0 hc1 hc2
  · exact exists_644 hc0 hc1 hc2
  · exact exists_645 hc0 hc1 hc2
  · exact exists_646 hc0 hc1 hc2
  · exact exists_647 hc0 hc1 hc2
  · exact exists_648 hc0 hc1 hc2
  · exact exists_649 hc0 hc1 hc2
  · exact exists_650 hc0 hc1 hc2
  · exact exists_651 hc0 hc1 hc2
  · exact exists_652 hc0 hc1 hc2
private theorem exists_block_653_677 (n : ℕ) (hlo : 653 ≤ n) (hhi : n ≤ 677) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_653 hc0 hc1 hc2
  · exact exists_654 hc0 hc1 hc2
  · exact exists_655 hc0 hc1 hc2
  · exact exists_656 hc0 hc1 hc2
  · exact exists_657 hc0 hc1 hc2
  · exact exists_658 hc0 hc1 hc2
  · exact exists_659 hc0 hc1 hc2
  · exact exists_660 hc0 hc1 hc2
  · exact exists_661 hc0 hc1 hc2
  · exact exists_662 hc0 hc1 hc2
  · exact exists_663 hc0 hc1 hc2
  · exact exists_664 hc0 hc1 hc2
  · exact exists_665 hc0 hc1 hc2
  · exact exists_666 hc0 hc1 hc2
  · exact exists_667 hc0 hc1 hc2
  · exact exists_668 hc0 hc1 hc2
  · exact exists_669 hc0 hc1 hc2
  · exact exists_670 hc0 hc1 hc2
  · exact exists_671 hc0 hc1 hc2
  · exact exists_672 hc0 hc1 hc2
  · exact exists_673 hc0 hc1 hc2
  · exact exists_674 hc0 hc1 hc2
  · exact exists_675 hc0 hc1 hc2
  · exact exists_676 hc0 hc1 hc2
  · exact exists_677 hc0 hc1 hc2
private theorem exists_block_678_702 (n : ℕ) (hlo : 678 ≤ n) (hhi : n ≤ 702) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_678 hc0 hc1 hc2
  · exact exists_679 hc0 hc1 hc2
  · exact exists_680 hc0 hc1 hc2
  · exact exists_681 hc0 hc1 hc2
  · exact exists_682 hc0 hc1 hc2
  · exact exists_683 hc0 hc1 hc2
  · exact exists_684 hc0 hc1 hc2
  · exact exists_685 hc0 hc1 hc2
  · exact exists_686 hc0 hc1 hc2
  · exact exists_687 hc0 hc1 hc2
  · exact exists_688 hc0 hc1 hc2
  · exact exists_689 hc0 hc1 hc2
  · exact exists_690 hc0 hc1 hc2
  · exact exists_691 hc0 hc1 hc2
  · exact exists_692 hc0 hc1 hc2
  · exact exists_693 hc0 hc1 hc2
  · exact exists_694 hc0 hc1 hc2
  · exact exists_695 hc0 hc1 hc2
  · exact exists_696 hc0 hc1 hc2
  · exact exists_697 hc0 hc1 hc2
  · exact exists_698 hc0 hc1 hc2
  · exact exists_699 hc0 hc1 hc2
  · exact exists_700 hc0 hc1 hc2
  · exact exists_701 hc0 hc1 hc2
  · exact exists_702 hc0 hc1 hc2
private theorem exists_block_703_727 (n : ℕ) (hlo : 703 ≤ n) (hhi : n ≤ 727) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_703 hc0 hc1 hc2
  · exact exists_704 hc0 hc1 hc2
  · exact exists_705 hc0 hc1 hc2
  · exact exists_706 hc0 hc1 hc2
  · exact exists_707 hc0 hc1 hc2
  · exact exists_708 hc0 hc1 hc2
  · exact exists_709 hc0 hc1 hc2
  · exact exists_710 hc0 hc1 hc2
  · exact exists_711 hc0 hc1 hc2
  · exact exists_712 hc0 hc1 hc2
  · exact exists_713 hc0 hc1 hc2
  · exact exists_714 hc0 hc1 hc2
  · exact exists_715 hc0 hc1 hc2
  · exact exists_716 hc0 hc1 hc2
  · exact exists_717 hc0 hc1 hc2
  · exact exists_718 hc0 hc1 hc2
  · exact exists_719 hc0 hc1 hc2
  · exact exists_720 hc0 hc1 hc2
  · exact exists_721 hc0 hc1 hc2
  · exact exists_722 hc0 hc1 hc2
  · exact exists_723 hc0 hc1 hc2
  · exact exists_724 hc0 hc1 hc2
  · exact exists_725 hc0 hc1 hc2
  · exact exists_726 hc0 hc1 hc2
  · exact exists_727 hc0 hc1 hc2
private theorem exists_block_728_752 (n : ℕ) (hlo : 728 ≤ n) (hhi : n ≤ 752) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_728 hc0 hc1 hc2
  · exact exists_729 hc0 hc1 hc2
  · exact exists_730 hc0 hc1 hc2
  · exact exists_731 hc0 hc1 hc2
  · exact exists_732 hc0 hc1 hc2
  · exact exists_733 hc0 hc1 hc2
  · exact exists_734 hc0 hc1 hc2
  · exact exists_735 hc0 hc1 hc2
  · exact exists_736 hc0 hc1 hc2
  · exact exists_737 hc0 hc1 hc2
  · exact exists_738 hc0 hc1 hc2
  · exact exists_739 hc0 hc1 hc2
  · exact exists_740 hc0 hc1 hc2
  · exact exists_741 hc0 hc1 hc2
  · exact exists_742 hc0 hc1 hc2
  · exact exists_743 hc0 hc1 hc2
  · exact exists_744 hc0 hc1 hc2
  · exact exists_745 hc0 hc1 hc2
  · exact exists_746 hc0 hc1 hc2
  · exact exists_747 hc0 hc1 hc2
  · exact exists_748 hc0 hc1 hc2
  · exact exists_749 hc0 hc1 hc2
  · exact exists_750 hc0 hc1 hc2
  · exact exists_751 hc0 hc1 hc2
  · exact exists_752 hc0 hc1 hc2
private theorem exists_block_753_777 (n : ℕ) (hlo : 753 ≤ n) (hhi : n ≤ 777) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_753 hc0 hc1 hc2
  · exact exists_754 hc0 hc1 hc2
  · exact exists_755 hc0 hc1 hc2
  · exact exists_756 hc0 hc1 hc2
  · exact exists_757 hc0 hc1 hc2
  · exact exists_758 hc0 hc1 hc2
  · exact exists_759 hc0 hc1 hc2
  · exact exists_760 hc0 hc1 hc2
  · exact exists_761 hc0 hc1 hc2
  · exact exists_762 hc0 hc1 hc2
  · exact exists_763 hc0 hc1 hc2
  · exact exists_764 hc0 hc1 hc2
  · exact exists_765 hc0 hc1 hc2
  · exact exists_766 hc0 hc1 hc2
  · exact exists_767 hc0 hc1 hc2
  · exact exists_768 hc0 hc1 hc2
  · exact exists_769 hc0 hc1 hc2
  · exact exists_770 hc0 hc1 hc2
  · exact exists_771 hc0 hc1 hc2
  · exact exists_772 hc0 hc1 hc2
  · exact exists_773 hc0 hc1 hc2
  · exact exists_774 hc0 hc1 hc2
  · exact exists_775 hc0 hc1 hc2
  · exact exists_776 hc0 hc1 hc2
  · exact exists_777 hc0 hc1 hc2
private theorem exists_block_778_802 (n : ℕ) (hlo : 778 ≤ n) (hhi : n ≤ 802) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_778 hc0 hc1 hc2
  · exact exists_779 hc0 hc1 hc2
  · exact exists_780 hc0 hc1 hc2
  · exact exists_781 hc0 hc1 hc2
  · exact exists_782 hc0 hc1 hc2
  · exact exists_783 hc0 hc1 hc2
  · exact exists_784 hc0 hc1 hc2
  · exact exists_785 hc0 hc1 hc2
  · exact exists_786 hc0 hc1 hc2
  · exact exists_787 hc0 hc1 hc2
  · exact exists_788 hc0 hc1 hc2
  · exact exists_789 hc0 hc1 hc2
  · exact exists_790 hc0 hc1 hc2
  · exact exists_791 hc0 hc1 hc2
  · exact exists_792 hc0 hc1 hc2
  · exact exists_793 hc0 hc1 hc2
  · exact exists_794 hc0 hc1 hc2
  · exact exists_795 hc0 hc1 hc2
  · exact exists_796 hc0 hc1 hc2
  · exact exists_797 hc0 hc1 hc2
  · exact exists_798 hc0 hc1 hc2
  · exact exists_799 hc0 hc1 hc2
  · exact exists_800 hc0 hc1 hc2
  · exact exists_801 hc0 hc1 hc2
  · exact exists_802 hc0 hc1 hc2
private theorem exists_block_803_827 (n : ℕ) (hlo : 803 ≤ n) (hhi : n ≤ 827) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_803 hc0 hc1 hc2
  · exact exists_804 hc0 hc1 hc2
  · exact exists_805 hc0 hc1 hc2
  · exact exists_806 hc0 hc1 hc2
  · exact exists_807 hc0 hc1 hc2
  · exact exists_808 hc0 hc1 hc2
  · exact exists_809 hc0 hc1 hc2
  · exact exists_810 hc0 hc1 hc2
  · exact exists_811 hc0 hc1 hc2
  · exact exists_812 hc0 hc1 hc2
  · exact exists_813 hc0 hc1 hc2
  · exact exists_814 hc0 hc1 hc2
  · exact exists_815 hc0 hc1 hc2
  · exact exists_816 hc0 hc1 hc2
  · exact exists_817 hc0 hc1 hc2
  · exact exists_818 hc0 hc1 hc2
  · exact exists_819 hc0 hc1 hc2
  · exact exists_820 hc0 hc1 hc2
  · exact exists_821 hc0 hc1 hc2
  · exact exists_822 hc0 hc1 hc2
  · exact exists_823 hc0 hc1 hc2
  · exact exists_824 hc0 hc1 hc2
  · exact exists_825 hc0 hc1 hc2
  · exact exists_826 hc0 hc1 hc2
  · exact exists_827 hc0 hc1 hc2
private theorem exists_block_828_852 (n : ℕ) (hlo : 828 ≤ n) (hhi : n ≤ 852) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_828 hc0 hc1 hc2
  · exact exists_829 hc0 hc1 hc2
  · exact exists_830 hc0 hc1 hc2
  · exact exists_831 hc0 hc1 hc2
  · exact exists_832 hc0 hc1 hc2
  · exact exists_833 hc0 hc1 hc2
  · exact exists_834 hc0 hc1 hc2
  · exact exists_835 hc0 hc1 hc2
  · exact exists_836 hc0 hc1 hc2
  · exact exists_837 hc0 hc1 hc2
  · exact exists_838 hc0 hc1 hc2
  · exact exists_839 hc0 hc1 hc2
  · exact exists_840 hc0 hc1 hc2
  · exact exists_841 hc0 hc1 hc2
  · exact exists_842 hc0 hc1 hc2
  · exact exists_843 hc0 hc1 hc2
  · exact exists_844 hc0 hc1 hc2
  · exact exists_845 hc0 hc1 hc2
  · exact exists_846 hc0 hc1 hc2
  · exact exists_847 hc0 hc1 hc2
  · exact exists_848 hc0 hc1 hc2
  · exact exists_849 hc0 hc1 hc2
  · exact exists_850 hc0 hc1 hc2
  · exact exists_851 hc0 hc1 hc2
  · exact exists_852 hc0 hc1 hc2
private theorem exists_block_853_877 (n : ℕ) (hlo : 853 ≤ n) (hhi : n ≤ 877) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_853 hc0 hc1 hc2
  · exact exists_854 hc0 hc1 hc2
  · exact exists_855 hc0 hc1 hc2
  · exact exists_856 hc0 hc1 hc2
  · exact exists_857 hc0 hc1 hc2
  · exact exists_858 hc0 hc1 hc2
  · exact exists_859 hc0 hc1 hc2
  · exact exists_860 hc0 hc1 hc2
  · exact exists_861 hc0 hc1 hc2
  · exact exists_862 hc0 hc1 hc2
  · exact exists_863 hc0 hc1 hc2
  · exact exists_864 hc0 hc1 hc2
  · exact exists_865 hc0 hc1 hc2
  · exact exists_866 hc0 hc1 hc2
  · exact exists_867 hc0 hc1 hc2
  · exact exists_868 hc0 hc1 hc2
  · exact exists_869 hc0 hc1 hc2
  · exact exists_870 hc0 hc1 hc2
  · exact exists_871 hc0 hc1 hc2
  · exact exists_872 hc0 hc1 hc2
  · exact exists_873 hc0 hc1 hc2
  · exact exists_874 hc0 hc1 hc2
  · exact exists_875 hc0 hc1 hc2
  · exact exists_876 hc0 hc1 hc2
  · exact exists_877 hc0 hc1 hc2
private theorem exists_block_878_902 (n : ℕ) (hlo : 878 ≤ n) (hhi : n ≤ 902) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_878 hc0 hc1 hc2
  · exact exists_879 hc0 hc1 hc2
  · exact exists_880 hc0 hc1 hc2
  · exact exists_881 hc0 hc1 hc2
  · exact exists_882 hc0 hc1 hc2
  · exact exists_883 hc0 hc1 hc2
  · exact exists_884 hc0 hc1 hc2
  · exact exists_885 hc0 hc1 hc2
  · exact exists_886 hc0 hc1 hc2
  · exact exists_887 hc0 hc1 hc2
  · exact exists_888 hc0 hc1 hc2
  · exact exists_889 hc0 hc1 hc2
  · exact exists_890 hc0 hc1 hc2
  · exact exists_891 hc0 hc1 hc2
  · exact exists_892 hc0 hc1 hc2
  · exact exists_893 hc0 hc1 hc2
  · exact exists_894 hc0 hc1 hc2
  · exact exists_895 hc0 hc1 hc2
  · exact exists_896 hc0 hc1 hc2
  · exact exists_897 hc0 hc1 hc2
  · exact exists_898 hc0 hc1 hc2
  · exact exists_899 hc0 hc1 hc2
  · exact exists_900 hc0 hc1 hc2
  · exact exists_901 hc0 hc1 hc2
  · exact exists_902 hc0 hc1 hc2
private theorem exists_block_903_927 (n : ℕ) (hlo : 903 ≤ n) (hhi : n ≤ 927) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_903 hc0 hc1 hc2
  · exact exists_904 hc0 hc1 hc2
  · exact exists_905 hc0 hc1 hc2
  · exact exists_906 hc0 hc1 hc2
  · exact exists_907 hc0 hc1 hc2
  · exact exists_908 hc0 hc1 hc2
  · exact exists_909 hc0 hc1 hc2
  · exact exists_910 hc0 hc1 hc2
  · exact exists_911 hc0 hc1 hc2
  · exact exists_912 hc0 hc1 hc2
  · exact exists_913 hc0 hc1 hc2
  · exact exists_914 hc0 hc1 hc2
  · exact exists_915 hc0 hc1 hc2
  · exact exists_916 hc0 hc1 hc2
  · exact exists_917 hc0 hc1 hc2
  · exact exists_918 hc0 hc1 hc2
  · exact exists_919 hc0 hc1 hc2
  · exact exists_920 hc0 hc1 hc2
  · exact exists_921 hc0 hc1 hc2
  · exact exists_922 hc0 hc1 hc2
  · exact exists_923 hc0 hc1 hc2
  · exact exists_924 hc0 hc1 hc2
  · exact exists_925 hc0 hc1 hc2
  · exact exists_926 hc0 hc1 hc2
  · exact exists_927 hc0 hc1 hc2
private theorem exists_block_928_952 (n : ℕ) (hlo : 928 ≤ n) (hhi : n ≤ 952) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_928 hc0 hc1 hc2
  · exact exists_929 hc0 hc1 hc2
  · exact exists_930 hc0 hc1 hc2
  · exact exists_931 hc0 hc1 hc2
  · exact exists_932 hc0 hc1 hc2
  · exact exists_933 hc0 hc1 hc2
  · exact exists_934 hc0 hc1 hc2
  · exact exists_935 hc0 hc1 hc2
  · exact exists_936 hc0 hc1 hc2
  · exact exists_937 hc0 hc1 hc2
  · exact exists_938 hc0 hc1 hc2
  · exact exists_939 hc0 hc1 hc2
  · exact exists_940 hc0 hc1 hc2
  · exact exists_941 hc0 hc1 hc2
  · exact exists_942 hc0 hc1 hc2
  · exact exists_943 hc0 hc1 hc2
  · exact exists_944 hc0 hc1 hc2
  · exact exists_945 hc0 hc1 hc2
  · exact exists_946 hc0 hc1 hc2
  · exact exists_947 hc0 hc1 hc2
  · exact exists_948 hc0 hc1 hc2
  · exact exists_949 hc0 hc1 hc2
  · exact exists_950 hc0 hc1 hc2
  · exact exists_951 hc0 hc1 hc2
  · exact exists_952 hc0 hc1 hc2
private theorem exists_block_953_977 (n : ℕ) (hlo : 953 ≤ n) (hhi : n ≤ 977) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_953 hc0 hc1 hc2
  · exact exists_954 hc0 hc1 hc2
  · exact exists_955 hc0 hc1 hc2
  · exact exists_956 hc0 hc1 hc2
  · exact exists_957 hc0 hc1 hc2
  · exact exists_958 hc0 hc1 hc2
  · exact exists_959 hc0 hc1 hc2
  · exact exists_960 hc0 hc1 hc2
  · exact exists_961 hc0 hc1 hc2
  · exact exists_962 hc0 hc1 hc2
  · exact exists_963 hc0 hc1 hc2
  · exact exists_964 hc0 hc1 hc2
  · exact exists_965 hc0 hc1 hc2
  · exact exists_966 hc0 hc1 hc2
  · exact exists_967 hc0 hc1 hc2
  · exact exists_968 hc0 hc1 hc2
  · exact exists_969 hc0 hc1 hc2
  · exact exists_970 hc0 hc1 hc2
  · exact exists_971 hc0 hc1 hc2
  · exact exists_972 hc0 hc1 hc2
  · exact exists_973 hc0 hc1 hc2
  · exact exists_974 hc0 hc1 hc2
  · exact exists_975 hc0 hc1 hc2
  · exact exists_976 hc0 hc1 hc2
  · exact exists_977 hc0 hc1 hc2
private theorem exists_block_978_1002 (n : ℕ) (hlo : 978 ≤ n) (hhi : n ≤ 1002) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_978 hc0 hc1 hc2
  · exact exists_979 hc0 hc1 hc2
  · exact exists_980 hc0 hc1 hc2
  · exact exists_981 hc0 hc1 hc2
  · exact exists_982 hc0 hc1 hc2
  · exact exists_983 hc0 hc1 hc2
  · exact exists_984 hc0 hc1 hc2
  · exact exists_985 hc0 hc1 hc2
  · exact exists_986 hc0 hc1 hc2
  · exact exists_987 hc0 hc1 hc2
  · exact exists_988 hc0 hc1 hc2
  · exact exists_989 hc0 hc1 hc2
  · exact exists_990 hc0 hc1 hc2
  · exact exists_991 hc0 hc1 hc2
  · exact exists_992 hc0 hc1 hc2
  · exact exists_993 hc0 hc1 hc2
  · exact exists_994 hc0 hc1 hc2
  · exact exists_995 hc0 hc1 hc2
  · exact exists_996 hc0 hc1 hc2
  · exact exists_997 hc0 hc1 hc2
  · exact exists_998 hc0 hc1 hc2
  · exact exists_999 hc0 hc1 hc2
  · exact exists_1000 hc0 hc1 hc2
  · exact exists_1001 hc0 hc1 hc2
  · exact exists_1002 hc0 hc1 hc2
private theorem exists_block_1003_1027 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1027) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1003 hc0 hc1 hc2
  · exact exists_1004 hc0 hc1 hc2
  · exact exists_1005 hc0 hc1 hc2
  · exact exists_1006 hc0 hc1 hc2
  · exact exists_1007 hc0 hc1 hc2
  · exact exists_1008 hc0 hc1 hc2
  · exact exists_1009 hc0 hc1 hc2
  · exact exists_1010 hc0 hc1 hc2
  · exact exists_1011 hc0 hc1 hc2
  · exact exists_1012 hc0 hc1 hc2
  · exact exists_1013 hc0 hc1 hc2
  · exact exists_1014 hc0 hc1 hc2
  · exact exists_1015 hc0 hc1 hc2
  · exact exists_1016 hc0 hc1 hc2
  · exact exists_1017 hc0 hc1 hc2
  · exact exists_1018 hc0 hc1 hc2
  · exact exists_1019 hc0 hc1 hc2
  · exact exists_1020 hc0 hc1 hc2
  · exact exists_1021 hc0 hc1 hc2
  · exact exists_1022 hc0 hc1 hc2
  · exact exists_1023 hc0 hc1 hc2
  · exact exists_1024 hc0 hc1 hc2
  · exact exists_1025 hc0 hc1 hc2
  · exact exists_1026 hc0 hc1 hc2
  · exact exists_1027 hc0 hc1 hc2
private theorem exists_block_1028_1052 (n : ℕ) (hlo : 1028 ≤ n) (hhi : n ≤ 1052) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1028 hc0 hc1 hc2
  · exact exists_1029 hc0 hc1 hc2
  · exact exists_1030 hc0 hc1 hc2
  · exact exists_1031 hc0 hc1 hc2
  · exact exists_1032 hc0 hc1 hc2
  · exact exists_1033 hc0 hc1 hc2
  · exact exists_1034 hc0 hc1 hc2
  · exact exists_1035 hc0 hc1 hc2
  · exact exists_1036 hc0 hc1 hc2
  · exact exists_1037 hc0 hc1 hc2
  · exact exists_1038 hc0 hc1 hc2
  · exact exists_1039 hc0 hc1 hc2
  · exact exists_1040 hc0 hc1 hc2
  · exact exists_1041 hc0 hc1 hc2
  · exact exists_1042 hc0 hc1 hc2
  · exact exists_1043 hc0 hc1 hc2
  · exact exists_1044 hc0 hc1 hc2
  · exact exists_1045 hc0 hc1 hc2
  · exact exists_1046 hc0 hc1 hc2
  · exact exists_1047 hc0 hc1 hc2
  · exact exists_1048 hc0 hc1 hc2
  · exact exists_1049 hc0 hc1 hc2
  · exact exists_1050 hc0 hc1 hc2
  · exact exists_1051 hc0 hc1 hc2
  · exact exists_1052 hc0 hc1 hc2
private theorem exists_block_1053_1077 (n : ℕ) (hlo : 1053 ≤ n) (hhi : n ≤ 1077) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1053 hc0 hc1 hc2
  · exact exists_1054 hc0 hc1 hc2
  · exact exists_1055 hc0 hc1 hc2
  · exact exists_1056 hc0 hc1 hc2
  · exact exists_1057 hc0 hc1 hc2
  · exact exists_1058 hc0 hc1 hc2
  · exact exists_1059 hc0 hc1 hc2
  · exact exists_1060 hc0 hc1 hc2
  · exact exists_1061 hc0 hc1 hc2
  · exact exists_1062 hc0 hc1 hc2
  · exact exists_1063 hc0 hc1 hc2
  · exact exists_1064 hc0 hc1 hc2
  · exact exists_1065 hc0 hc1 hc2
  · exact exists_1066 hc0 hc1 hc2
  · exact exists_1067 hc0 hc1 hc2
  · exact exists_1068 hc0 hc1 hc2
  · exact exists_1069 hc0 hc1 hc2
  · exact exists_1070 hc0 hc1 hc2
  · exact exists_1071 hc0 hc1 hc2
  · exact exists_1072 hc0 hc1 hc2
  · exact exists_1073 hc0 hc1 hc2
  · exact exists_1074 hc0 hc1 hc2
  · exact exists_1075 hc0 hc1 hc2
  · exact exists_1076 hc0 hc1 hc2
  · exact exists_1077 hc0 hc1 hc2
private theorem exists_block_1078_1102 (n : ℕ) (hlo : 1078 ≤ n) (hhi : n ≤ 1102) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1078 hc0 hc1 hc2
  · exact exists_1079 hc0 hc1 hc2
  · exact exists_1080 hc0 hc1 hc2
  · exact exists_1081 hc0 hc1 hc2
  · exact exists_1082 hc0 hc1 hc2
  · exact exists_1083 hc0 hc1 hc2
  · exact exists_1084 hc0 hc1 hc2
  · exact exists_1085 hc0 hc1 hc2
  · exact exists_1086 hc0 hc1 hc2
  · exact exists_1087 hc0 hc1 hc2
  · exact exists_1088 hc0 hc1 hc2
  · exact exists_1089 hc0 hc1 hc2
  · exact exists_1090 hc0 hc1 hc2
  · exact exists_1091 hc0 hc1 hc2
  · exact exists_1092 hc0 hc1 hc2
  · exact exists_1093 hc0 hc1 hc2
  · exact exists_1094 hc0 hc1 hc2
  · exact exists_1095 hc0 hc1 hc2
  · exact exists_1096 hc0 hc1 hc2
  · exact exists_1097 hc0 hc1 hc2
  · exact exists_1098 hc0 hc1 hc2
  · exact exists_1099 hc0 hc1 hc2
  · exact exists_1100 hc0 hc1 hc2
  · exact exists_1101 hc0 hc1 hc2
  · exact exists_1102 hc0 hc1 hc2
private theorem exists_block_1103_1127 (n : ℕ) (hlo : 1103 ≤ n) (hhi : n ≤ 1127) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1103 hc0 hc1 hc2
  · exact exists_1104 hc0 hc1 hc2
  · exact exists_1105 hc0 hc1 hc2
  · exact exists_1106 hc0 hc1 hc2
  · exact exists_1107 hc0 hc1 hc2
  · exact exists_1108 hc0 hc1 hc2
  · exact exists_1109 hc0 hc1 hc2
  · exact exists_1110 hc0 hc1 hc2
  · exact exists_1111 hc0 hc1 hc2
  · exact exists_1112 hc0 hc1 hc2
  · exact exists_1113 hc0 hc1 hc2
  · exact exists_1114 hc0 hc1 hc2
  · exact exists_1115 hc0 hc1 hc2
  · exact exists_1116 hc0 hc1 hc2
  · exact exists_1117 hc0 hc1 hc2
  · exact exists_1118 hc0 hc1 hc2
  · exact exists_1119 hc0 hc1 hc2
  · exact exists_1120 hc0 hc1 hc2
  · exact exists_1121 hc0 hc1 hc2
  · exact exists_1122 hc0 hc1 hc2
  · exact exists_1123 hc0 hc1 hc2
  · exact exists_1124 hc0 hc1 hc2
  · exact exists_1125 hc0 hc1 hc2
  · exact exists_1126 hc0 hc1 hc2
  · exact exists_1127 hc0 hc1 hc2
private theorem exists_block_1128_1152 (n : ℕ) (hlo : 1128 ≤ n) (hhi : n ≤ 1152) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1128 hc0 hc1 hc2
  · exact exists_1129 hc0 hc1 hc2
  · exact exists_1130 hc0 hc1 hc2
  · exact exists_1131 hc0 hc1 hc2
  · exact exists_1132 hc0 hc1 hc2
  · exact exists_1133 hc0 hc1 hc2
  · exact exists_1134 hc0 hc1 hc2
  · exact exists_1135 hc0 hc1 hc2
  · exact exists_1136 hc0 hc1 hc2
  · exact exists_1137 hc0 hc1 hc2
  · exact exists_1138 hc0 hc1 hc2
  · exact exists_1139 hc0 hc1 hc2
  · exact exists_1140 hc0 hc1 hc2
  · exact exists_1141 hc0 hc1 hc2
  · exact exists_1142 hc0 hc1 hc2
  · exact exists_1143 hc0 hc1 hc2
  · exact exists_1144 hc0 hc1 hc2
  · exact exists_1145 hc0 hc1 hc2
  · exact exists_1146 hc0 hc1 hc2
  · exact exists_1147 hc0 hc1 hc2
  · exact exists_1148 hc0 hc1 hc2
  · exact exists_1149 hc0 hc1 hc2
  · exact exists_1150 hc0 hc1 hc2
  · exact exists_1151 hc0 hc1 hc2
  · exact exists_1152 hc0 hc1 hc2
private theorem exists_block_1153_1177 (n : ℕ) (hlo : 1153 ≤ n) (hhi : n ≤ 1177) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1153 hc0 hc1 hc2
  · exact exists_1154 hc0 hc1 hc2
  · exact exists_1155 hc0 hc1 hc2
  · exact exists_1156 hc0 hc1 hc2
  · exact exists_1157 hc0 hc1 hc2
  · exact exists_1158 hc0 hc1 hc2
  · exact exists_1159 hc0 hc1 hc2
  · exact exists_1160 hc0 hc1 hc2
  · exact exists_1161 hc0 hc1 hc2
  · exact exists_1162 hc0 hc1 hc2
  · exact exists_1163 hc0 hc1 hc2
  · exact exists_1164 hc0 hc1 hc2
  · exact exists_1165 hc0 hc1 hc2
  · exact exists_1166 hc0 hc1 hc2
  · exact exists_1167 hc0 hc1 hc2
  · exact exists_1168 hc0 hc1 hc2
  · exact exists_1169 hc0 hc1 hc2
  · exact exists_1170 hc0 hc1 hc2
  · exact exists_1171 hc0 hc1 hc2
  · exact exists_1172 hc0 hc1 hc2
  · exact exists_1173 hc0 hc1 hc2
  · exact exists_1174 hc0 hc1 hc2
  · exact exists_1175 hc0 hc1 hc2
  · exact exists_1176 hc0 hc1 hc2
  · exact exists_1177 hc0 hc1 hc2
private theorem exists_block_1178_1202 (n : ℕ) (hlo : 1178 ≤ n) (hhi : n ≤ 1202) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1178 hc0 hc1 hc2
  · exact exists_1179 hc0 hc1 hc2
  · exact exists_1180 hc0 hc1 hc2
  · exact exists_1181 hc0 hc1 hc2
  · exact exists_1182 hc0 hc1 hc2
  · exact exists_1183 hc0 hc1 hc2
  · exact exists_1184 hc0 hc1 hc2
  · exact exists_1185 hc0 hc1 hc2
  · exact exists_1186 hc0 hc1 hc2
  · exact exists_1187 hc0 hc1 hc2
  · exact exists_1188 hc0 hc1 hc2
  · exact exists_1189 hc0 hc1 hc2
  · exact exists_1190 hc0 hc1 hc2
  · exact exists_1191 hc0 hc1 hc2
  · exact exists_1192 hc0 hc1 hc2
  · exact exists_1193 hc0 hc1 hc2
  · exact exists_1194 hc0 hc1 hc2
  · exact exists_1195 hc0 hc1 hc2
  · exact exists_1196 hc0 hc1 hc2
  · exact exists_1197 hc0 hc1 hc2
  · exact exists_1198 hc0 hc1 hc2
  · exact exists_1199 hc0 hc1 hc2
  · exact exists_1200 hc0 hc1 hc2
  · exact exists_1201 hc0 hc1 hc2
  · exact exists_1202 hc0 hc1 hc2
private theorem exists_block_1203_1227 (n : ℕ) (hlo : 1203 ≤ n) (hhi : n ≤ 1227) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1203 hc0 hc1 hc2
  · exact exists_1204 hc0 hc1 hc2
  · exact exists_1205 hc0 hc1 hc2
  · exact exists_1206 hc0 hc1 hc2
  · exact exists_1207 hc0 hc1 hc2
  · exact exists_1208 hc0 hc1 hc2
  · exact exists_1209 hc0 hc1 hc2
  · exact exists_1210 hc0 hc1 hc2
  · exact exists_1211 hc0 hc1 hc2
  · exact exists_1212 hc0 hc1 hc2
  · exact exists_1213 hc0 hc1 hc2
  · exact exists_1214 hc0 hc1 hc2
  · exact exists_1215 hc0 hc1 hc2
  · exact exists_1216 hc0 hc1 hc2
  · exact exists_1217 hc0 hc1 hc2
  · exact exists_1218 hc0 hc1 hc2
  · exact exists_1219 hc0 hc1 hc2
  · exact exists_1220 hc0 hc1 hc2
  · exact exists_1221 hc0 hc1 hc2
  · exact exists_1222 hc0 hc1 hc2
  · exact exists_1223 hc0 hc1 hc2
  · exact exists_1224 hc0 hc1 hc2
  · exact exists_1225 hc0 hc1 hc2
  · exact exists_1226 hc0 hc1 hc2
  · exact exists_1227 hc0 hc1 hc2
private theorem exists_block_1228_1252 (n : ℕ) (hlo : 1228 ≤ n) (hhi : n ≤ 1252) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1228 hc0 hc1 hc2
  · exact exists_1229 hc0 hc1 hc2
  · exact exists_1230 hc0 hc1 hc2
  · exact exists_1231 hc0 hc1 hc2
  · exact exists_1232 hc0 hc1 hc2
  · exact exists_1233 hc0 hc1 hc2
  · exact exists_1234 hc0 hc1 hc2
  · exact exists_1235 hc0 hc1 hc2
  · exact exists_1236 hc0 hc1 hc2
  · exact exists_1237 hc0 hc1 hc2
  · exact exists_1238 hc0 hc1 hc2
  · exact exists_1239 hc0 hc1 hc2
  · exact exists_1240 hc0 hc1 hc2
  · exact exists_1241 hc0 hc1 hc2
  · exact exists_1242 hc0 hc1 hc2
  · exact exists_1243 hc0 hc1 hc2
  · exact exists_1244 hc0 hc1 hc2
  · exact exists_1245 hc0 hc1 hc2
  · exact exists_1246 hc0 hc1 hc2
  · exact exists_1247 hc0 hc1 hc2
  · exact exists_1248 hc0 hc1 hc2
  · exact exists_1249 hc0 hc1 hc2
  · exact exists_1250 hc0 hc1 hc2
  · exact exists_1251 hc0 hc1 hc2
  · exact exists_1252 hc0 hc1 hc2
private theorem exists_block_1253_1277 (n : ℕ) (hlo : 1253 ≤ n) (hhi : n ≤ 1277) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1253 hc0 hc1 hc2
  · exact exists_1254 hc0 hc1 hc2
  · exact exists_1255 hc0 hc1 hc2
  · exact exists_1256 hc0 hc1 hc2
  · exact exists_1257 hc0 hc1 hc2
  · exact exists_1258 hc0 hc1 hc2
  · exact exists_1259 hc0 hc1 hc2
  · exact exists_1260 hc0 hc1 hc2
  · exact exists_1261 hc0 hc1 hc2
  · exact exists_1262 hc0 hc1 hc2
  · exact exists_1263 hc0 hc1 hc2
  · exact exists_1264 hc0 hc1 hc2
  · exact exists_1265 hc0 hc1 hc2
  · exact exists_1266 hc0 hc1 hc2
  · exact exists_1267 hc0 hc1 hc2
  · exact exists_1268 hc0 hc1 hc2
  · exact exists_1269 hc0 hc1 hc2
  · exact exists_1270 hc0 hc1 hc2
  · exact exists_1271 hc0 hc1 hc2
  · exact exists_1272 hc0 hc1 hc2
  · exact exists_1273 hc0 hc1 hc2
  · exact exists_1274 hc0 hc1 hc2
  · exact exists_1275 hc0 hc1 hc2
  · exact exists_1276 hc0 hc1 hc2
  · exact exists_1277 hc0 hc1 hc2
private theorem exists_block_1278_1300 (n : ℕ) (hlo : 1278 ≤ n) (hhi : n ≤ 1300) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  interval_cases n
  · exact exists_1278 hc0 hc1 hc2
  · exact exists_1279 hc0 hc1 hc2
  · exact exists_1280 hc0 hc1 hc2
  · exact exists_1281 hc0 hc1 hc2
  · exact exists_1282 hc0 hc1 hc2
  · exact exists_1283 hc0 hc1 hc2
  · exact exists_1284 hc0 hc1 hc2
  · exact exists_1285 hc0 hc1 hc2
  · exact exists_1286 hc0 hc1 hc2
  · exact exists_1287 hc0 hc1 hc2
  · exact exists_1288 hc0 hc1 hc2
  · exact exists_1289 hc0 hc1 hc2
  · exact exists_1290 hc0 hc1 hc2
  · exact exists_1291 hc0 hc1 hc2
  · exact exists_1292 hc0 hc1 hc2
  · exact exists_1293 hc0 hc1 hc2
  · exact exists_1294 hc0 hc1 hc2
  · exact exists_1295 hc0 hc1 hc2
  · exact exists_1296 hc0 hc1 hc2
  · exact exists_1297 hc0 hc1 hc2
  · exact exists_1298 hc0 hc1 hc2
  · exact exists_1299 hc0 hc1 hc2
  · exact exists_1300 hc0 hc1 hc2

private theorem exists_of_range (n : ℕ) (hN : n ≤ 1300) (hc0 : 2 < n) (hc1 : n % 10 ∈ ([2, 4, 8] : List ℕ)) (hc2 : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  rcases Nat.lt_or_ge n 28 with h28 | h28
  · exact exists_block_3_27 n (Nat.succ_le_of_lt hc0) (Nat.lt_succ_iff.mp h28) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 53 with h53 | h53
  · exact exists_block_28_52 n h28 (Nat.lt_succ_iff.mp h53) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 78 with h78 | h78
  · exact exists_block_53_77 n h53 (Nat.lt_succ_iff.mp h78) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 103 with h103 | h103
  · exact exists_block_78_102 n h78 (Nat.lt_succ_iff.mp h103) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 128 with h128 | h128
  · exact exists_block_103_127 n h103 (Nat.lt_succ_iff.mp h128) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 153 with h153 | h153
  · exact exists_block_128_152 n h128 (Nat.lt_succ_iff.mp h153) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 178 with h178 | h178
  · exact exists_block_153_177 n h153 (Nat.lt_succ_iff.mp h178) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 203 with h203 | h203
  · exact exists_block_178_202 n h178 (Nat.lt_succ_iff.mp h203) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 228 with h228 | h228
  · exact exists_block_203_227 n h203 (Nat.lt_succ_iff.mp h228) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 253 with h253 | h253
  · exact exists_block_228_252 n h228 (Nat.lt_succ_iff.mp h253) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 278 with h278 | h278
  · exact exists_block_253_277 n h253 (Nat.lt_succ_iff.mp h278) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 303 with h303 | h303
  · exact exists_block_278_302 n h278 (Nat.lt_succ_iff.mp h303) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 328 with h328 | h328
  · exact exists_block_303_327 n h303 (Nat.lt_succ_iff.mp h328) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 353 with h353 | h353
  · exact exists_block_328_352 n h328 (Nat.lt_succ_iff.mp h353) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 378 with h378 | h378
  · exact exists_block_353_377 n h353 (Nat.lt_succ_iff.mp h378) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 403 with h403 | h403
  · exact exists_block_378_402 n h378 (Nat.lt_succ_iff.mp h403) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 428 with h428 | h428
  · exact exists_block_403_427 n h403 (Nat.lt_succ_iff.mp h428) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 453 with h453 | h453
  · exact exists_block_428_452 n h428 (Nat.lt_succ_iff.mp h453) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 478 with h478 | h478
  · exact exists_block_453_477 n h453 (Nat.lt_succ_iff.mp h478) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 503 with h503 | h503
  · exact exists_block_478_502 n h478 (Nat.lt_succ_iff.mp h503) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 528 with h528 | h528
  · exact exists_block_503_527 n h503 (Nat.lt_succ_iff.mp h528) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 553 with h553 | h553
  · exact exists_block_528_552 n h528 (Nat.lt_succ_iff.mp h553) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 578 with h578 | h578
  · exact exists_block_553_577 n h553 (Nat.lt_succ_iff.mp h578) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 603 with h603 | h603
  · exact exists_block_578_602 n h578 (Nat.lt_succ_iff.mp h603) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 628 with h628 | h628
  · exact exists_block_603_627 n h603 (Nat.lt_succ_iff.mp h628) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 653 with h653 | h653
  · exact exists_block_628_652 n h628 (Nat.lt_succ_iff.mp h653) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 678 with h678 | h678
  · exact exists_block_653_677 n h653 (Nat.lt_succ_iff.mp h678) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 703 with h703 | h703
  · exact exists_block_678_702 n h678 (Nat.lt_succ_iff.mp h703) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 728 with h728 | h728
  · exact exists_block_703_727 n h703 (Nat.lt_succ_iff.mp h728) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 753 with h753 | h753
  · exact exists_block_728_752 n h728 (Nat.lt_succ_iff.mp h753) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 778 with h778 | h778
  · exact exists_block_753_777 n h753 (Nat.lt_succ_iff.mp h778) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 803 with h803 | h803
  · exact exists_block_778_802 n h778 (Nat.lt_succ_iff.mp h803) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 828 with h828 | h828
  · exact exists_block_803_827 n h803 (Nat.lt_succ_iff.mp h828) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 853 with h853 | h853
  · exact exists_block_828_852 n h828 (Nat.lt_succ_iff.mp h853) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 878 with h878 | h878
  · exact exists_block_853_877 n h853 (Nat.lt_succ_iff.mp h878) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 903 with h903 | h903
  · exact exists_block_878_902 n h878 (Nat.lt_succ_iff.mp h903) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 928 with h928 | h928
  · exact exists_block_903_927 n h903 (Nat.lt_succ_iff.mp h928) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 953 with h953 | h953
  · exact exists_block_928_952 n h928 (Nat.lt_succ_iff.mp h953) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 978 with h978 | h978
  · exact exists_block_953_977 n h953 (Nat.lt_succ_iff.mp h978) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1003 with h1003 | h1003
  · exact exists_block_978_1002 n h978 (Nat.lt_succ_iff.mp h1003) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1028 with h1028 | h1028
  · exact exists_block_1003_1027 n h1003 (Nat.lt_succ_iff.mp h1028) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1053 with h1053 | h1053
  · exact exists_block_1028_1052 n h1028 (Nat.lt_succ_iff.mp h1053) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1078 with h1078 | h1078
  · exact exists_block_1053_1077 n h1053 (Nat.lt_succ_iff.mp h1078) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1103 with h1103 | h1103
  · exact exists_block_1078_1102 n h1078 (Nat.lt_succ_iff.mp h1103) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1128 with h1128 | h1128
  · exact exists_block_1103_1127 n h1103 (Nat.lt_succ_iff.mp h1128) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1153 with h1153 | h1153
  · exact exists_block_1128_1152 n h1128 (Nat.lt_succ_iff.mp h1153) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1178 with h1178 | h1178
  · exact exists_block_1153_1177 n h1153 (Nat.lt_succ_iff.mp h1178) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1203 with h1203 | h1203
  · exact exists_block_1178_1202 n h1178 (Nat.lt_succ_iff.mp h1203) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1228 with h1228 | h1228
  · exact exists_block_1203_1227 n h1203 (Nat.lt_succ_iff.mp h1228) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1253 with h1253 | h1253
  · exact exists_block_1228_1252 n h1228 (Nat.lt_succ_iff.mp h1253) hc0 hc1 hc2
  rcases Nat.lt_or_ge n 1278 with h1278 | h1278
  · exact exists_block_1253_1277 n h1253 (Nat.lt_succ_iff.mp h1278) hc0 hc1 hc2
  exact exists_block_1278_1300 n h1278 hN hc0 hc1 hc2

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1300 → 2 < n → n % 10 ∈ ([2, 4, 8] : List ℕ) → n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → 2 < n → n % 10 ∈ ([2, 4, 8] : List ℕ) → n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

theorem H1_holds : H1 := by
  intro n hN hc0 hc1 hc2
  exact exists_of_range n hN hc0 hc1 hc2

theorem main : H1 → H2 → OMA.R_oeis_a391120_R1_H1_R1.H1 := by
  intro h1 h2 n hc0 hc1 hc2
  rcases Nat.lt_or_ge 1300 n with h | h
  · exact h2 n h hc0 hc1 hc2
  · exact h1 n h hc0 hc1 hc2

end OMA.R_oeis_a391120_R1_H1_R1_H1_R1
