import OMAReductions.R_oeis_a340274_R1_H2_R1
import Mathlib


/-
  Every p with 3 < p ≤ 1399 satisfies the leftover claim H2 of oeis-a340274.R1.H2.R1, by explicit witnesses.
  The leftover is every p > 1399.
-/

namespace OMA.R_oeis_a340274_R1_H2_R1_H2_R1

private theorem exists_7 (hc0p : (7).Prime) (hc1p : (7) % 4 = 3) (hc2p : (7) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 7 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨1, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_8 (hc0p : (8).Prime) (hc1p : (8) % 4 = 3) (hc2p : (8) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 8) hc0p)
private theorem exists_9 (hc0p : (9).Prime) (hc1p : (9) % 4 = 3) (hc2p : (9) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 9 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 9) hc0p)
private theorem exists_10 (hc0p : (10).Prime) (hc1p : (10) % 4 = 3) (hc2p : (10) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 10 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 10) hc0p)
private theorem exists_11 (hc0p : (11).Prime) (hc1p : (11) % 4 = 3) (hc2p : (11) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 11 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_12 (hc0p : (12).Prime) (hc1p : (12) % 4 = 3) (hc2p : (12) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 12 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 12) hc0p)
private theorem exists_13 (hc0p : (13).Prime) (hc1p : (13) % 4 = 3) (hc2p : (13) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 13 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_14 (hc0p : (14).Prime) (hc1p : (14) % 4 = 3) (hc2p : (14) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 14 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 14) hc0p)
private theorem exists_15 (hc0p : (15).Prime) (hc1p : (15) % 4 = 3) (hc2p : (15) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 15 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 15) hc0p)
private theorem exists_16 (hc0p : (16).Prime) (hc1p : (16) % 4 = 3) (hc2p : (16) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 16 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 16) hc0p)
private theorem exists_17 (hc0p : (17).Prime) (hc1p : (17) % 4 = 3) (hc2p : (17) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 17 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_18 (hc0p : (18).Prime) (hc1p : (18) % 4 = 3) (hc2p : (18) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 18 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 18) hc0p)
private theorem exists_19 (hc0p : (19).Prime) (hc1p : (19) % 4 = 3) (hc2p : (19) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 19 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_20 (hc0p : (20).Prime) (hc1p : (20) % 4 = 3) (hc2p : (20) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 20) hc0p)
private theorem exists_21 (hc0p : (21).Prime) (hc1p : (21) % 4 = 3) (hc2p : (21) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 21 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 21) hc0p)
private theorem exists_22 (hc0p : (22).Prime) (hc1p : (22) % 4 = 3) (hc2p : (22) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 22 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 22) hc0p)
private theorem exists_23 (hc0p : (23).Prime) (hc1p : (23) % 4 = 3) (hc2p : (23) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 23 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨4, 17, 2, by norm_num, by norm_num, by norm_num, by norm_num, ⟨142, by norm_num⟩⟩
private theorem exists_24 (hc0p : (24).Prime) (hc1p : (24) % 4 = 3) (hc2p : (24) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 24 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 24) hc0p)
private theorem exists_25 (hc0p : (25).Prime) (hc1p : (25) % 4 = 3) (hc2p : (25) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 25 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 25) hc0p)
private theorem exists_26 (hc0p : (26).Prime) (hc1p : (26) % 4 = 3) (hc2p : (26) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 26 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 26) hc0p)
private theorem exists_27 (hc0p : (27).Prime) (hc1p : (27) % 4 = 3) (hc2p : (27) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 27 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 27) hc0p)
private theorem exists_28 (hc0p : (28).Prime) (hc1p : (28) % 4 = 3) (hc2p : (28) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 28 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 28) hc0p)
private theorem exists_29 (hc0p : (29).Prime) (hc1p : (29) % 4 = 3) (hc2p : (29) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 29 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_30 (hc0p : (30).Prime) (hc1p : (30) % 4 = 3) (hc2p : (30) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 30 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 30) hc0p)
private theorem exists_31 (hc0p : (31).Prime) (hc1p : (31) % 4 = 3) (hc2p : (31) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 31 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨1, 4, 26, by norm_num, by norm_num, by norm_num, by norm_num, ⟨244, by norm_num⟩⟩
private theorem exists_32 (hc0p : (32).Prime) (hc1p : (32) % 4 = 3) (hc2p : (32) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 32 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 32) hc0p)
private theorem exists_33 (hc0p : (33).Prime) (hc1p : (33) % 4 = 3) (hc2p : (33) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 33 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 33) hc0p)
private theorem exists_34 (hc0p : (34).Prime) (hc1p : (34) % 4 = 3) (hc2p : (34) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 34 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 34) hc0p)
private theorem exists_35 (hc0p : (35).Prime) (hc1p : (35) % 4 = 3) (hc2p : (35) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 35 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 35) hc0p)
private theorem exists_36 (hc0p : (36).Prime) (hc1p : (36) % 4 = 3) (hc2p : (36) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 36 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 36) hc0p)
private theorem exists_37 (hc0p : (37).Prime) (hc1p : (37) % 4 = 3) (hc2p : (37) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 37 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_38 (hc0p : (38).Prime) (hc1p : (38) % 4 = 3) (hc2p : (38) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 38 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 38) hc0p)
private theorem exists_39 (hc0p : (39).Prime) (hc1p : (39) % 4 = 3) (hc2p : (39) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 39 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 39) hc0p)
private theorem exists_40 (hc0p : (40).Prime) (hc1p : (40) % 4 = 3) (hc2p : (40) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 40 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 40) hc0p)
private theorem exists_41 (hc0p : (41).Prime) (hc1p : (41) % 4 = 3) (hc2p : (41) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 41 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_42 (hc0p : (42).Prime) (hc1p : (42) % 4 = 3) (hc2p : (42) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 42 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 42) hc0p)
private theorem exists_43 (hc0p : (43).Prime) (hc1p : (43) % 4 = 3) (hc2p : (43) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 43 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_44 (hc0p : (44).Prime) (hc1p : (44) % 4 = 3) (hc2p : (44) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 44 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 44) hc0p)
private theorem exists_45 (hc0p : (45).Prime) (hc1p : (45) % 4 = 3) (hc2p : (45) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 45 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 45) hc0p)
private theorem exists_46 (hc0p : (46).Prime) (hc1p : (46) % 4 = 3) (hc2p : (46) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 46 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 46) hc0p)
private theorem exists_47 (hc0p : (47).Prime) (hc1p : (47) % 4 = 3) (hc2p : (47) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 47 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨14, 7, 26, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1120, by norm_num⟩⟩
private theorem exists_48 (hc0p : (48).Prime) (hc1p : (48) % 4 = 3) (hc2p : (48) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 48 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 48) hc0p)
private theorem exists_49 (hc0p : (49).Prime) (hc1p : (49) % 4 = 3) (hc2p : (49) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 49 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 49) hc0p)
private theorem exists_50 (hc0p : (50).Prime) (hc1p : (50) % 4 = 3) (hc2p : (50) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 50 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 50) hc0p)
private theorem exists_51 (hc0p : (51).Prime) (hc1p : (51) % 4 = 3) (hc2p : (51) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 51 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 51) hc0p)
private theorem exists_52 (hc0p : (52).Prime) (hc1p : (52) % 4 = 3) (hc2p : (52) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 52 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 52) hc0p)
private theorem exists_53 (hc0p : (53).Prime) (hc1p : (53) % 4 = 3) (hc2p : (53) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 53 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_54 (hc0p : (54).Prime) (hc1p : (54) % 4 = 3) (hc2p : (54) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 54 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 54) hc0p)
private theorem exists_55 (hc0p : (55).Prime) (hc1p : (55) % 4 = 3) (hc2p : (55) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 55 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 55) hc0p)
private theorem exists_56 (hc0p : (56).Prime) (hc1p : (56) % 4 = 3) (hc2p : (56) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 56 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 56) hc0p)
private theorem exists_57 (hc0p : (57).Prime) (hc1p : (57) % 4 = 3) (hc2p : (57) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 57 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 57) hc0p)
private theorem exists_58 (hc0p : (58).Prime) (hc1p : (58) % 4 = 3) (hc2p : (58) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 58 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 58) hc0p)
private theorem exists_59 (hc0p : (59).Prime) (hc1p : (59) % 4 = 3) (hc2p : (59) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 59 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_60 (hc0p : (60).Prime) (hc1p : (60) % 4 = 3) (hc2p : (60) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 60 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 60) hc0p)
private theorem exists_61 (hc0p : (61).Prime) (hc1p : (61) % 4 = 3) (hc2p : (61) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 61 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_62 (hc0p : (62).Prime) (hc1p : (62) % 4 = 3) (hc2p : (62) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 62 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 62) hc0p)
private theorem exists_63 (hc0p : (63).Prime) (hc1p : (63) % 4 = 3) (hc2p : (63) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 63 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 63) hc0p)
private theorem exists_64 (hc0p : (64).Prime) (hc1p : (64) % 4 = 3) (hc2p : (64) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 64 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 64) hc0p)
private theorem exists_65 (hc0p : (65).Prime) (hc1p : (65) % 4 = 3) (hc2p : (65) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 65 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 65) hc0p)
private theorem exists_66 (hc0p : (66).Prime) (hc1p : (66) % 4 = 3) (hc2p : (66) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 66 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 66) hc0p)
private theorem exists_67 (hc0p : (67).Prime) (hc1p : (67) % 4 = 3) (hc2p : (67) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 67 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_68 (hc0p : (68).Prime) (hc1p : (68) % 4 = 3) (hc2p : (68) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 68 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 68) hc0p)
private theorem exists_69 (hc0p : (69).Prime) (hc1p : (69) % 4 = 3) (hc2p : (69) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 69 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 69) hc0p)
private theorem exists_70 (hc0p : (70).Prime) (hc1p : (70) % 4 = 3) (hc2p : (70) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 70 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 70) hc0p)
private theorem exists_71 (hc0p : (71).Prime) (hc1p : (71) % 4 = 3) (hc2p : (71) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 71 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨6, 42, 23, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2238, by norm_num⟩⟩
private theorem exists_72 (hc0p : (72).Prime) (hc1p : (72) % 4 = 3) (hc2p : (72) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 72 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 72) hc0p)
private theorem exists_73 (hc0p : (73).Prime) (hc1p : (73) % 4 = 3) (hc2p : (73) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 73 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_74 (hc0p : (74).Prime) (hc1p : (74) % 4 = 3) (hc2p : (74) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 74 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 74) hc0p)
private theorem exists_75 (hc0p : (75).Prime) (hc1p : (75) % 4 = 3) (hc2p : (75) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 75 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 75) hc0p)
private theorem exists_76 (hc0p : (76).Prime) (hc1p : (76) % 4 = 3) (hc2p : (76) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 76 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 76) hc0p)
private theorem exists_77 (hc0p : (77).Prime) (hc1p : (77) % 4 = 3) (hc2p : (77) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 77 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 77) hc0p)
private theorem exists_78 (hc0p : (78).Prime) (hc1p : (78) % 4 = 3) (hc2p : (78) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 78 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 78) hc0p)
private theorem exists_79 (hc0p : (79).Prime) (hc1p : (79) % 4 = 3) (hc2p : (79) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 79 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨22, 38, 19, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2470, by norm_num⟩⟩
private theorem exists_80 (hc0p : (80).Prime) (hc1p : (80) % 4 = 3) (hc2p : (80) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 80 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 80) hc0p)
private theorem exists_81 (hc0p : (81).Prime) (hc1p : (81) % 4 = 3) (hc2p : (81) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 81 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 81) hc0p)
private theorem exists_82 (hc0p : (82).Prime) (hc1p : (82) % 4 = 3) (hc2p : (82) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 82 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 82) hc0p)
private theorem exists_83 (hc0p : (83).Prime) (hc1p : (83) % 4 = 3) (hc2p : (83) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 83 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_84 (hc0p : (84).Prime) (hc1p : (84) % 4 = 3) (hc2p : (84) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 84 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 84) hc0p)
private theorem exists_85 (hc0p : (85).Prime) (hc1p : (85) % 4 = 3) (hc2p : (85) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 85 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 85) hc0p)
private theorem exists_86 (hc0p : (86).Prime) (hc1p : (86) % 4 = 3) (hc2p : (86) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 86 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 86) hc0p)
private theorem exists_87 (hc0p : (87).Prime) (hc1p : (87) % 4 = 3) (hc2p : (87) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 87 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 87) hc0p)
private theorem exists_88 (hc0p : (88).Prime) (hc1p : (88) % 4 = 3) (hc2p : (88) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 88 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 88) hc0p)
private theorem exists_89 (hc0p : (89).Prime) (hc1p : (89) % 4 = 3) (hc2p : (89) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 89 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_90 (hc0p : (90).Prime) (hc1p : (90) % 4 = 3) (hc2p : (90) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 90 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 90) hc0p)
private theorem exists_91 (hc0p : (91).Prime) (hc1p : (91) % 4 = 3) (hc2p : (91) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 91 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 91) hc0p)
private theorem exists_92 (hc0p : (92).Prime) (hc1p : (92) % 4 = 3) (hc2p : (92) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 92 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 92) hc0p)
private theorem exists_93 (hc0p : (93).Prime) (hc1p : (93) % 4 = 3) (hc2p : (93) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 93 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 93) hc0p)
private theorem exists_94 (hc0p : (94).Prime) (hc1p : (94) % 4 = 3) (hc2p : (94) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 94 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 94) hc0p)
private theorem exists_95 (hc0p : (95).Prime) (hc1p : (95) % 4 = 3) (hc2p : (95) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 95 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 95) hc0p)
private theorem exists_96 (hc0p : (96).Prime) (hc1p : (96) % 4 = 3) (hc2p : (96) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 96 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 96) hc0p)
private theorem exists_97 (hc0p : (97).Prime) (hc1p : (97) % 4 = 3) (hc2p : (97) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 97 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_98 (hc0p : (98).Prime) (hc1p : (98) % 4 = 3) (hc2p : (98) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 98 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 98) hc0p)
private theorem exists_99 (hc0p : (99).Prime) (hc1p : (99) % 4 = 3) (hc2p : (99) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 99 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 99) hc0p)
private theorem exists_100 (hc0p : (100).Prime) (hc1p : (100) % 4 = 3) (hc2p : (100) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 100 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 100) hc0p)
private theorem exists_101 (hc0p : (101).Prime) (hc1p : (101) % 4 = 3) (hc2p : (101) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 101 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_102 (hc0p : (102).Prime) (hc1p : (102) % 4 = 3) (hc2p : (102) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 102 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 102) hc0p)
private theorem exists_103 (hc0p : (103).Prime) (hc1p : (103) % 4 = 3) (hc2p : (103) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 103 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨33, 69, 1, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3948, by norm_num⟩⟩
private theorem exists_104 (hc0p : (104).Prime) (hc1p : (104) % 4 = 3) (hc2p : (104) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 104 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 104) hc0p)
private theorem exists_105 (hc0p : (105).Prime) (hc1p : (105) % 4 = 3) (hc2p : (105) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 105 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 105) hc0p)
private theorem exists_106 (hc0p : (106).Prime) (hc1p : (106) % 4 = 3) (hc2p : (106) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 106 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 106) hc0p)
private theorem exists_107 (hc0p : (107).Prime) (hc1p : (107) % 4 = 3) (hc2p : (107) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 107 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_108 (hc0p : (108).Prime) (hc1p : (108) % 4 = 3) (hc2p : (108) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 108 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 108) hc0p)
private theorem exists_109 (hc0p : (109).Prime) (hc1p : (109) % 4 = 3) (hc2p : (109) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 109 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_110 (hc0p : (110).Prime) (hc1p : (110) % 4 = 3) (hc2p : (110) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 110 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 110) hc0p)
private theorem exists_111 (hc0p : (111).Prime) (hc1p : (111) % 4 = 3) (hc2p : (111) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 111 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 111) hc0p)
private theorem exists_112 (hc0p : (112).Prime) (hc1p : (112) % 4 = 3) (hc2p : (112) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 112 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 112) hc0p)
private theorem exists_113 (hc0p : (113).Prime) (hc1p : (113) % 4 = 3) (hc2p : (113) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 113 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_114 (hc0p : (114).Prime) (hc1p : (114) % 4 = 3) (hc2p : (114) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 114 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 114) hc0p)
private theorem exists_115 (hc0p : (115).Prime) (hc1p : (115) % 4 = 3) (hc2p : (115) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 115 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 115) hc0p)
private theorem exists_116 (hc0p : (116).Prime) (hc1p : (116) % 4 = 3) (hc2p : (116) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 116 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 116) hc0p)
private theorem exists_117 (hc0p : (117).Prime) (hc1p : (117) % 4 = 3) (hc2p : (117) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 117 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 117) hc0p)
private theorem exists_118 (hc0p : (118).Prime) (hc1p : (118) % 4 = 3) (hc2p : (118) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 118 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 118) hc0p)
private theorem exists_119 (hc0p : (119).Prime) (hc1p : (119) % 4 = 3) (hc2p : (119) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 119 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 119) hc0p)
private theorem exists_120 (hc0p : (120).Prime) (hc1p : (120) % 4 = 3) (hc2p : (120) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 120 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 120) hc0p)
private theorem exists_121 (hc0p : (121).Prime) (hc1p : (121) % 4 = 3) (hc2p : (121) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 121 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 121) hc0p)
private theorem exists_122 (hc0p : (122).Prime) (hc1p : (122) % 4 = 3) (hc2p : (122) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 122 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 122) hc0p)
private theorem exists_123 (hc0p : (123).Prime) (hc1p : (123) % 4 = 3) (hc2p : (123) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 123 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 123) hc0p)
private theorem exists_124 (hc0p : (124).Prime) (hc1p : (124) % 4 = 3) (hc2p : (124) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 124 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 124) hc0p)
private theorem exists_125 (hc0p : (125).Prime) (hc1p : (125) % 4 = 3) (hc2p : (125) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 125 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 125) hc0p)
private theorem exists_126 (hc0p : (126).Prime) (hc1p : (126) % 4 = 3) (hc2p : (126) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 126 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 126) hc0p)
private theorem exists_127 (hc0p : (127).Prime) (hc1p : (127) % 4 = 3) (hc2p : (127) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 127 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨61, 44, 22, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6380, by norm_num⟩⟩
private theorem exists_128 (hc0p : (128).Prime) (hc1p : (128) % 4 = 3) (hc2p : (128) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 128 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 128) hc0p)
private theorem exists_129 (hc0p : (129).Prime) (hc1p : (129) % 4 = 3) (hc2p : (129) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 129 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 129) hc0p)
private theorem exists_130 (hc0p : (130).Prime) (hc1p : (130) % 4 = 3) (hc2p : (130) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 130 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 130) hc0p)
private theorem exists_131 (hc0p : (131).Prime) (hc1p : (131) % 4 = 3) (hc2p : (131) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 131 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_132 (hc0p : (132).Prime) (hc1p : (132) % 4 = 3) (hc2p : (132) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 132 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 132) hc0p)
private theorem exists_133 (hc0p : (133).Prime) (hc1p : (133) % 4 = 3) (hc2p : (133) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 133 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 133) hc0p)
private theorem exists_134 (hc0p : (134).Prime) (hc1p : (134) % 4 = 3) (hc2p : (134) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 134 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 134) hc0p)
private theorem exists_135 (hc0p : (135).Prime) (hc1p : (135) % 4 = 3) (hc2p : (135) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 135 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 135) hc0p)
private theorem exists_136 (hc0p : (136).Prime) (hc1p : (136) % 4 = 3) (hc2p : (136) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 136 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 136) hc0p)
private theorem exists_137 (hc0p : (137).Prime) (hc1p : (137) % 4 = 3) (hc2p : (137) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 137 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_138 (hc0p : (138).Prime) (hc1p : (138) % 4 = 3) (hc2p : (138) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 138 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 138) hc0p)
private theorem exists_139 (hc0p : (139).Prime) (hc1p : (139) % 4 = 3) (hc2p : (139) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 139 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_140 (hc0p : (140).Prime) (hc1p : (140) % 4 = 3) (hc2p : (140) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 140 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 140) hc0p)
private theorem exists_141 (hc0p : (141).Prime) (hc1p : (141) % 4 = 3) (hc2p : (141) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 141 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 141) hc0p)
private theorem exists_142 (hc0p : (142).Prime) (hc1p : (142) % 4 = 3) (hc2p : (142) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 142 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 142) hc0p)
private theorem exists_143 (hc0p : (143).Prime) (hc1p : (143) % 4 = 3) (hc2p : (143) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 143 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 143) hc0p)
private theorem exists_144 (hc0p : (144).Prime) (hc1p : (144) % 4 = 3) (hc2p : (144) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 144 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 144) hc0p)
private theorem exists_145 (hc0p : (145).Prime) (hc1p : (145) % 4 = 3) (hc2p : (145) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 145 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 145) hc0p)
private theorem exists_146 (hc0p : (146).Prime) (hc1p : (146) % 4 = 3) (hc2p : (146) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 146 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 146) hc0p)
private theorem exists_147 (hc0p : (147).Prime) (hc1p : (147) % 4 = 3) (hc2p : (147) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 147 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 147) hc0p)
private theorem exists_148 (hc0p : (148).Prime) (hc1p : (148) % 4 = 3) (hc2p : (148) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 148 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 148) hc0p)
private theorem exists_149 (hc0p : (149).Prime) (hc1p : (149) % 4 = 3) (hc2p : (149) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 149 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_150 (hc0p : (150).Prime) (hc1p : (150) % 4 = 3) (hc2p : (150) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 150 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 150) hc0p)
private theorem exists_151 (hc0p : (151).Prime) (hc1p : (151) % 4 = 3) (hc2p : (151) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 151 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨1, 140, 10, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3140, by norm_num⟩⟩
private theorem exists_152 (hc0p : (152).Prime) (hc1p : (152) % 4 = 3) (hc2p : (152) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 152 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 152) hc0p)
private theorem exists_153 (hc0p : (153).Prime) (hc1p : (153) % 4 = 3) (hc2p : (153) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 153 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 153) hc0p)
private theorem exists_154 (hc0p : (154).Prime) (hc1p : (154) % 4 = 3) (hc2p : (154) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 154 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 154) hc0p)
private theorem exists_155 (hc0p : (155).Prime) (hc1p : (155) % 4 = 3) (hc2p : (155) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 155 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 155) hc0p)
private theorem exists_156 (hc0p : (156).Prime) (hc1p : (156) % 4 = 3) (hc2p : (156) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 156 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 156) hc0p)
private theorem exists_157 (hc0p : (157).Prime) (hc1p : (157) % 4 = 3) (hc2p : (157) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 157 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_158 (hc0p : (158).Prime) (hc1p : (158) % 4 = 3) (hc2p : (158) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 158 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 158) hc0p)
private theorem exists_159 (hc0p : (159).Prime) (hc1p : (159) % 4 = 3) (hc2p : (159) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 159 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 159) hc0p)
private theorem exists_160 (hc0p : (160).Prime) (hc1p : (160) % 4 = 3) (hc2p : (160) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 160 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 160) hc0p)
private theorem exists_161 (hc0p : (161).Prime) (hc1p : (161) % 4 = 3) (hc2p : (161) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 161 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 161) hc0p)
private theorem exists_162 (hc0p : (162).Prime) (hc1p : (162) % 4 = 3) (hc2p : (162) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 162 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 162) hc0p)
private theorem exists_163 (hc0p : (163).Prime) (hc1p : (163) % 4 = 3) (hc2p : (163) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 163 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_164 (hc0p : (164).Prime) (hc1p : (164) % 4 = 3) (hc2p : (164) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 164 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 164) hc0p)
private theorem exists_165 (hc0p : (165).Prime) (hc1p : (165) % 4 = 3) (hc2p : (165) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 165 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 165) hc0p)
private theorem exists_166 (hc0p : (166).Prime) (hc1p : (166) % 4 = 3) (hc2p : (166) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 166 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 166) hc0p)
private theorem exists_167 (hc0p : (167).Prime) (hc1p : (167) % 4 = 3) (hc2p : (167) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 167 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨12, 93, 62, by norm_num, by norm_num, by norm_num, by norm_num, ⟨13206, by norm_num⟩⟩
private theorem exists_168 (hc0p : (168).Prime) (hc1p : (168) % 4 = 3) (hc2p : (168) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 168 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 168) hc0p)
private theorem exists_169 (hc0p : (169).Prime) (hc1p : (169) % 4 = 3) (hc2p : (169) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 169 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 169) hc0p)
private theorem exists_170 (hc0p : (170).Prime) (hc1p : (170) % 4 = 3) (hc2p : (170) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 170 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 170) hc0p)
private theorem exists_171 (hc0p : (171).Prime) (hc1p : (171) % 4 = 3) (hc2p : (171) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 171 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 171) hc0p)
private theorem exists_172 (hc0p : (172).Prime) (hc1p : (172) % 4 = 3) (hc2p : (172) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 172 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 172) hc0p)
private theorem exists_173 (hc0p : (173).Prime) (hc1p : (173) % 4 = 3) (hc2p : (173) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 173 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_174 (hc0p : (174).Prime) (hc1p : (174) % 4 = 3) (hc2p : (174) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 174 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 174) hc0p)
private theorem exists_175 (hc0p : (175).Prime) (hc1p : (175) % 4 = 3) (hc2p : (175) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 175 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 175) hc0p)
private theorem exists_176 (hc0p : (176).Prime) (hc1p : (176) % 4 = 3) (hc2p : (176) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 176 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 176) hc0p)
private theorem exists_177 (hc0p : (177).Prime) (hc1p : (177) % 4 = 3) (hc2p : (177) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 177 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 177) hc0p)
private theorem exists_178 (hc0p : (178).Prime) (hc1p : (178) % 4 = 3) (hc2p : (178) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 178 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 178) hc0p)
private theorem exists_179 (hc0p : (179).Prime) (hc1p : (179) % 4 = 3) (hc2p : (179) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 179 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_180 (hc0p : (180).Prime) (hc1p : (180) % 4 = 3) (hc2p : (180) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 180 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 180) hc0p)
private theorem exists_181 (hc0p : (181).Prime) (hc1p : (181) % 4 = 3) (hc2p : (181) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 181 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_182 (hc0p : (182).Prime) (hc1p : (182) % 4 = 3) (hc2p : (182) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 182 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 182) hc0p)
private theorem exists_183 (hc0p : (183).Prime) (hc1p : (183) % 4 = 3) (hc2p : (183) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 183 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 183) hc0p)
private theorem exists_184 (hc0p : (184).Prime) (hc1p : (184) % 4 = 3) (hc2p : (184) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 184 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 184) hc0p)
private theorem exists_185 (hc0p : (185).Prime) (hc1p : (185) % 4 = 3) (hc2p : (185) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 185 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 185) hc0p)
private theorem exists_186 (hc0p : (186).Prime) (hc1p : (186) % 4 = 3) (hc2p : (186) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 186 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 186) hc0p)
private theorem exists_187 (hc0p : (187).Prime) (hc1p : (187) % 4 = 3) (hc2p : (187) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 187 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 187) hc0p)
private theorem exists_188 (hc0p : (188).Prime) (hc1p : (188) % 4 = 3) (hc2p : (188) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 188 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 188) hc0p)
private theorem exists_189 (hc0p : (189).Prime) (hc1p : (189) % 4 = 3) (hc2p : (189) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 189 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 189) hc0p)
private theorem exists_190 (hc0p : (190).Prime) (hc1p : (190) % 4 = 3) (hc2p : (190) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 190 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 190) hc0p)
private theorem exists_191 (hc0p : (191).Prime) (hc1p : (191) % 4 = 3) (hc2p : (191) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 191 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨29, 116, 46, by norm_num, by norm_num, by norm_num, by norm_num, ⟨13804, by norm_num⟩⟩
private theorem exists_192 (hc0p : (192).Prime) (hc1p : (192) % 4 = 3) (hc2p : (192) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 192 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 192) hc0p)
private theorem exists_193 (hc0p : (193).Prime) (hc1p : (193) % 4 = 3) (hc2p : (193) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 193 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_194 (hc0p : (194).Prime) (hc1p : (194) % 4 = 3) (hc2p : (194) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 194 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 194) hc0p)
private theorem exists_195 (hc0p : (195).Prime) (hc1p : (195) % 4 = 3) (hc2p : (195) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 195 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 195) hc0p)
private theorem exists_196 (hc0p : (196).Prime) (hc1p : (196) % 4 = 3) (hc2p : (196) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 196 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 196) hc0p)
private theorem exists_197 (hc0p : (197).Prime) (hc1p : (197) % 4 = 3) (hc2p : (197) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 197 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_198 (hc0p : (198).Prime) (hc1p : (198) % 4 = 3) (hc2p : (198) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 198 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 198) hc0p)
private theorem exists_199 (hc0p : (199).Prime) (hc1p : (199) % 4 = 3) (hc2p : (199) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 199 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨1, 196, 2, by norm_num, by norm_num, by norm_num, by norm_num, ⟨940, by norm_num⟩⟩
private theorem exists_200 (hc0p : (200).Prime) (hc1p : (200) % 4 = 3) (hc2p : (200) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 200 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 200) hc0p)
private theorem exists_201 (hc0p : (201).Prime) (hc1p : (201) % 4 = 3) (hc2p : (201) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 201 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 201) hc0p)
private theorem exists_202 (hc0p : (202).Prime) (hc1p : (202) % 4 = 3) (hc2p : (202) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 202 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 202) hc0p)
private theorem exists_203 (hc0p : (203).Prime) (hc1p : (203) % 4 = 3) (hc2p : (203) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 203 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 203) hc0p)
private theorem exists_204 (hc0p : (204).Prime) (hc1p : (204) % 4 = 3) (hc2p : (204) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 204 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 204) hc0p)
private theorem exists_205 (hc0p : (205).Prime) (hc1p : (205) % 4 = 3) (hc2p : (205) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 205 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 205) hc0p)
private theorem exists_206 (hc0p : (206).Prime) (hc1p : (206) % 4 = 3) (hc2p : (206) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 206 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 206) hc0p)
private theorem exists_207 (hc0p : (207).Prime) (hc1p : (207) % 4 = 3) (hc2p : (207) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 207 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 207) hc0p)
private theorem exists_208 (hc0p : (208).Prime) (hc1p : (208) % 4 = 3) (hc2p : (208) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 208 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 208) hc0p)
private theorem exists_209 (hc0p : (209).Prime) (hc1p : (209) % 4 = 3) (hc2p : (209) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 209 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 209) hc0p)
private theorem exists_210 (hc0p : (210).Prime) (hc1p : (210) % 4 = 3) (hc2p : (210) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 210 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 210) hc0p)
private theorem exists_211 (hc0p : (211).Prime) (hc1p : (211) % 4 = 3) (hc2p : (211) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 211 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_212 (hc0p : (212).Prime) (hc1p : (212) % 4 = 3) (hc2p : (212) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 212 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 212) hc0p)
private theorem exists_213 (hc0p : (213).Prime) (hc1p : (213) % 4 = 3) (hc2p : (213) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 213 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 213) hc0p)
private theorem exists_214 (hc0p : (214).Prime) (hc1p : (214) % 4 = 3) (hc2p : (214) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 214 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 214) hc0p)
private theorem exists_215 (hc0p : (215).Prime) (hc1p : (215) % 4 = 3) (hc2p : (215) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 215 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 215) hc0p)
private theorem exists_216 (hc0p : (216).Prime) (hc1p : (216) % 4 = 3) (hc2p : (216) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 216 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 216) hc0p)
private theorem exists_217 (hc0p : (217).Prime) (hc1p : (217) % 4 = 3) (hc2p : (217) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 217 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 217) hc0p)
private theorem exists_218 (hc0p : (218).Prime) (hc1p : (218) % 4 = 3) (hc2p : (218) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 218 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 218) hc0p)
private theorem exists_219 (hc0p : (219).Prime) (hc1p : (219) % 4 = 3) (hc2p : (219) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 219 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 219) hc0p)
private theorem exists_220 (hc0p : (220).Prime) (hc1p : (220) % 4 = 3) (hc2p : (220) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 220 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 220) hc0p)
private theorem exists_221 (hc0p : (221).Prime) (hc1p : (221) % 4 = 3) (hc2p : (221) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 221 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 221) hc0p)
private theorem exists_222 (hc0p : (222).Prime) (hc1p : (222) % 4 = 3) (hc2p : (222) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 222 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 222) hc0p)
private theorem exists_223 (hc0p : (223).Prime) (hc1p : (223) % 4 = 3) (hc2p : (223) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 223 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨24, 147, 52, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18492, by norm_num⟩⟩
private theorem exists_224 (hc0p : (224).Prime) (hc1p : (224) % 4 = 3) (hc2p : (224) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 224 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 224) hc0p)
private theorem exists_225 (hc0p : (225).Prime) (hc1p : (225) % 4 = 3) (hc2p : (225) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 225 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 225) hc0p)
private theorem exists_226 (hc0p : (226).Prime) (hc1p : (226) % 4 = 3) (hc2p : (226) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 226 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 226) hc0p)
private theorem exists_227 (hc0p : (227).Prime) (hc1p : (227) % 4 = 3) (hc2p : (227) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 227 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_228 (hc0p : (228).Prime) (hc1p : (228) % 4 = 3) (hc2p : (228) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 228 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 228) hc0p)
private theorem exists_229 (hc0p : (229).Prime) (hc1p : (229) % 4 = 3) (hc2p : (229) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 229 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_230 (hc0p : (230).Prime) (hc1p : (230) % 4 = 3) (hc2p : (230) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 230 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 230) hc0p)
private theorem exists_231 (hc0p : (231).Prime) (hc1p : (231) % 4 = 3) (hc2p : (231) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 231 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 231) hc0p)
private theorem exists_232 (hc0p : (232).Prime) (hc1p : (232) % 4 = 3) (hc2p : (232) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 232 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 232) hc0p)
private theorem exists_233 (hc0p : (233).Prime) (hc1p : (233) % 4 = 3) (hc2p : (233) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 233 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_234 (hc0p : (234).Prime) (hc1p : (234) % 4 = 3) (hc2p : (234) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 234 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 234) hc0p)
private theorem exists_235 (hc0p : (235).Prime) (hc1p : (235) % 4 = 3) (hc2p : (235) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 235 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 235) hc0p)
private theorem exists_236 (hc0p : (236).Prime) (hc1p : (236) % 4 = 3) (hc2p : (236) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 236 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 236) hc0p)
private theorem exists_237 (hc0p : (237).Prime) (hc1p : (237) % 4 = 3) (hc2p : (237) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 237 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 237) hc0p)
private theorem exists_238 (hc0p : (238).Prime) (hc1p : (238) % 4 = 3) (hc2p : (238) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 238 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 238) hc0p)
private theorem exists_239 (hc0p : (239).Prime) (hc1p : (239) % 4 = 3) (hc2p : (239) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 239 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨16, 119, 104, by norm_num, by norm_num, by norm_num, by norm_num, ⟨28264, by norm_num⟩⟩
private theorem exists_240 (hc0p : (240).Prime) (hc1p : (240) % 4 = 3) (hc2p : (240) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 240 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 240) hc0p)
private theorem exists_241 (hc0p : (241).Prime) (hc1p : (241) % 4 = 3) (hc2p : (241) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 241 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_242 (hc0p : (242).Prime) (hc1p : (242) % 4 = 3) (hc2p : (242) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 242 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 242) hc0p)
private theorem exists_243 (hc0p : (243).Prime) (hc1p : (243) % 4 = 3) (hc2p : (243) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 243 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 243) hc0p)
private theorem exists_244 (hc0p : (244).Prime) (hc1p : (244) % 4 = 3) (hc2p : (244) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 244 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 244) hc0p)
private theorem exists_245 (hc0p : (245).Prime) (hc1p : (245) % 4 = 3) (hc2p : (245) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 245 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 245) hc0p)
private theorem exists_246 (hc0p : (246).Prime) (hc1p : (246) % 4 = 3) (hc2p : (246) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 246 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 246) hc0p)
private theorem exists_247 (hc0p : (247).Prime) (hc1p : (247) % 4 = 3) (hc2p : (247) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 247 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 247) hc0p)
private theorem exists_248 (hc0p : (248).Prime) (hc1p : (248) % 4 = 3) (hc2p : (248) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 248 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 248) hc0p)
private theorem exists_249 (hc0p : (249).Prime) (hc1p : (249) % 4 = 3) (hc2p : (249) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 249 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 249) hc0p)
private theorem exists_250 (hc0p : (250).Prime) (hc1p : (250) % 4 = 3) (hc2p : (250) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 250 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 250) hc0p)
private theorem exists_251 (hc0p : (251).Prime) (hc1p : (251) % 4 = 3) (hc2p : (251) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 251 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_252 (hc0p : (252).Prime) (hc1p : (252) % 4 = 3) (hc2p : (252) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 252 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 252) hc0p)
private theorem exists_253 (hc0p : (253).Prime) (hc1p : (253) % 4 = 3) (hc2p : (253) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 253 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 253) hc0p)
private theorem exists_254 (hc0p : (254).Prime) (hc1p : (254) % 4 = 3) (hc2p : (254) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 254 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 254) hc0p)
private theorem exists_255 (hc0p : (255).Prime) (hc1p : (255) % 4 = 3) (hc2p : (255) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 255 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 255) hc0p)
private theorem exists_256 (hc0p : (256).Prime) (hc1p : (256) % 4 = 3) (hc2p : (256) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 256 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 256) hc0p)
private theorem exists_257 (hc0p : (257).Prime) (hc1p : (257) % 4 = 3) (hc2p : (257) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 257 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_258 (hc0p : (258).Prime) (hc1p : (258) % 4 = 3) (hc2p : (258) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 258 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 258) hc0p)
private theorem exists_259 (hc0p : (259).Prime) (hc1p : (259) % 4 = 3) (hc2p : (259) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 259 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 259) hc0p)
private theorem exists_260 (hc0p : (260).Prime) (hc1p : (260) % 4 = 3) (hc2p : (260) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 260 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 260) hc0p)
private theorem exists_261 (hc0p : (261).Prime) (hc1p : (261) % 4 = 3) (hc2p : (261) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 261 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 261) hc0p)
private theorem exists_262 (hc0p : (262).Prime) (hc1p : (262) % 4 = 3) (hc2p : (262) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 262 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 262) hc0p)
private theorem exists_263 (hc0p : (263).Prime) (hc1p : (263) % 4 = 3) (hc2p : (263) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 263 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨9, 63, 191, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27360, by norm_num⟩⟩
private theorem exists_264 (hc0p : (264).Prime) (hc1p : (264) % 4 = 3) (hc2p : (264) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 264 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 264) hc0p)
private theorem exists_265 (hc0p : (265).Prime) (hc1p : (265) % 4 = 3) (hc2p : (265) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 265 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 265) hc0p)
private theorem exists_266 (hc0p : (266).Prime) (hc1p : (266) % 4 = 3) (hc2p : (266) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 266 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 266) hc0p)
private theorem exists_267 (hc0p : (267).Prime) (hc1p : (267) % 4 = 3) (hc2p : (267) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 267 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 267) hc0p)
private theorem exists_268 (hc0p : (268).Prime) (hc1p : (268) % 4 = 3) (hc2p : (268) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 268 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 268) hc0p)
private theorem exists_269 (hc0p : (269).Prime) (hc1p : (269) % 4 = 3) (hc2p : (269) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 269 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_270 (hc0p : (270).Prime) (hc1p : (270) % 4 = 3) (hc2p : (270) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 270 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 270) hc0p)
private theorem exists_271 (hc0p : (271).Prime) (hc1p : (271) % 4 = 3) (hc2p : (271) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 271 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨16, 119, 136, by norm_num, by norm_num, by norm_num, by norm_num, ⟨36856, by norm_num⟩⟩
private theorem exists_272 (hc0p : (272).Prime) (hc1p : (272) % 4 = 3) (hc2p : (272) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 272 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 272) hc0p)
private theorem exists_273 (hc0p : (273).Prime) (hc1p : (273) % 4 = 3) (hc2p : (273) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 273 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 273) hc0p)
private theorem exists_274 (hc0p : (274).Prime) (hc1p : (274) % 4 = 3) (hc2p : (274) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 274 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 274) hc0p)
private theorem exists_275 (hc0p : (275).Prime) (hc1p : (275) % 4 = 3) (hc2p : (275) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 275 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 275) hc0p)
private theorem exists_276 (hc0p : (276).Prime) (hc1p : (276) % 4 = 3) (hc2p : (276) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 276 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 276) hc0p)
private theorem exists_277 (hc0p : (277).Prime) (hc1p : (277) % 4 = 3) (hc2p : (277) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 277 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_278 (hc0p : (278).Prime) (hc1p : (278) % 4 = 3) (hc2p : (278) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 278 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 278) hc0p)
private theorem exists_279 (hc0p : (279).Prime) (hc1p : (279) % 4 = 3) (hc2p : (279) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 279 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 279) hc0p)
private theorem exists_280 (hc0p : (280).Prime) (hc1p : (280) % 4 = 3) (hc2p : (280) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 280 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 280) hc0p)
private theorem exists_281 (hc0p : (281).Prime) (hc1p : (281) % 4 = 3) (hc2p : (281) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 281 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_282 (hc0p : (282).Prime) (hc1p : (282) % 4 = 3) (hc2p : (282) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 282 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 282) hc0p)
private theorem exists_283 (hc0p : (283).Prime) (hc1p : (283) % 4 = 3) (hc2p : (283) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 283 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_284 (hc0p : (284).Prime) (hc1p : (284) % 4 = 3) (hc2p : (284) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 284 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 284) hc0p)
private theorem exists_285 (hc0p : (285).Prime) (hc1p : (285) % 4 = 3) (hc2p : (285) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 285 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 285) hc0p)
private theorem exists_286 (hc0p : (286).Prime) (hc1p : (286) % 4 = 3) (hc2p : (286) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 286 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 286) hc0p)
private theorem exists_287 (hc0p : (287).Prime) (hc1p : (287) % 4 = 3) (hc2p : (287) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 287 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 287) hc0p)
private theorem exists_288 (hc0p : (288).Prime) (hc1p : (288) % 4 = 3) (hc2p : (288) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 288 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 288) hc0p)
private theorem exists_289 (hc0p : (289).Prime) (hc1p : (289) % 4 = 3) (hc2p : (289) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 289 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 289) hc0p)
private theorem exists_290 (hc0p : (290).Prime) (hc1p : (290) % 4 = 3) (hc2p : (290) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 290 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 290) hc0p)
private theorem exists_291 (hc0p : (291).Prime) (hc1p : (291) % 4 = 3) (hc2p : (291) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 291 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 291) hc0p)
private theorem exists_292 (hc0p : (292).Prime) (hc1p : (292) % 4 = 3) (hc2p : (292) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 292 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 292) hc0p)
private theorem exists_293 (hc0p : (293).Prime) (hc1p : (293) % 4 = 3) (hc2p : (293) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 293 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_294 (hc0p : (294).Prime) (hc1p : (294) % 4 = 3) (hc2p : (294) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 294 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 294) hc0p)
private theorem exists_295 (hc0p : (295).Prime) (hc1p : (295) % 4 = 3) (hc2p : (295) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 295 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 295) hc0p)
private theorem exists_296 (hc0p : (296).Prime) (hc1p : (296) % 4 = 3) (hc2p : (296) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 296 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 296) hc0p)
private theorem exists_297 (hc0p : (297).Prime) (hc1p : (297) % 4 = 3) (hc2p : (297) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 297 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 297) hc0p)
private theorem exists_298 (hc0p : (298).Prime) (hc1p : (298) % 4 = 3) (hc2p : (298) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 298 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 298) hc0p)
private theorem exists_299 (hc0p : (299).Prime) (hc1p : (299) % 4 = 3) (hc2p : (299) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 299 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 299) hc0p)
private theorem exists_300 (hc0p : (300).Prime) (hc1p : (300) % 4 = 3) (hc2p : (300) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 300 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 300) hc0p)
private theorem exists_301 (hc0p : (301).Prime) (hc1p : (301) % 4 = 3) (hc2p : (301) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 301 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 301) hc0p)
private theorem exists_302 (hc0p : (302).Prime) (hc1p : (302) % 4 = 3) (hc2p : (302) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 302 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 302) hc0p)
private theorem exists_303 (hc0p : (303).Prime) (hc1p : (303) % 4 = 3) (hc2p : (303) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 303 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 303) hc0p)
private theorem exists_304 (hc0p : (304).Prime) (hc1p : (304) % 4 = 3) (hc2p : (304) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 304 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 304) hc0p)
private theorem exists_305 (hc0p : (305).Prime) (hc1p : (305) % 4 = 3) (hc2p : (305) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 305 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 305) hc0p)
private theorem exists_306 (hc0p : (306).Prime) (hc1p : (306) % 4 = 3) (hc2p : (306) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 306 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 306) hc0p)
private theorem exists_307 (hc0p : (307).Prime) (hc1p : (307) % 4 = 3) (hc2p : (307) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 307 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_308 (hc0p : (308).Prime) (hc1p : (308) % 4 = 3) (hc2p : (308) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 308 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 308) hc0p)
private theorem exists_309 (hc0p : (309).Prime) (hc1p : (309) % 4 = 3) (hc2p : (309) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 309 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 309) hc0p)
private theorem exists_310 (hc0p : (310).Prime) (hc1p : (310) % 4 = 3) (hc2p : (310) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 310 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 310) hc0p)
private theorem exists_311 (hc0p : (311).Prime) (hc1p : (311) % 4 = 3) (hc2p : (311) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 311 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨11, 25, 275, by norm_num, by norm_num, by norm_num, by norm_num, ⟨17600, by norm_num⟩⟩
private theorem exists_312 (hc0p : (312).Prime) (hc1p : (312) % 4 = 3) (hc2p : (312) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 312 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 312) hc0p)
private theorem exists_313 (hc0p : (313).Prime) (hc1p : (313) % 4 = 3) (hc2p : (313) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 313 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_314 (hc0p : (314).Prime) (hc1p : (314) % 4 = 3) (hc2p : (314) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 314 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 314) hc0p)
private theorem exists_315 (hc0p : (315).Prime) (hc1p : (315) % 4 = 3) (hc2p : (315) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 315 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 315) hc0p)
private theorem exists_316 (hc0p : (316).Prime) (hc1p : (316) % 4 = 3) (hc2p : (316) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 316 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 316) hc0p)
private theorem exists_317 (hc0p : (317).Prime) (hc1p : (317) % 4 = 3) (hc2p : (317) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 317 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_318 (hc0p : (318).Prime) (hc1p : (318) % 4 = 3) (hc2p : (318) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 318 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 318) hc0p)
private theorem exists_319 (hc0p : (319).Prime) (hc1p : (319) % 4 = 3) (hc2p : (319) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 319 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 319) hc0p)
private theorem exists_320 (hc0p : (320).Prime) (hc1p : (320) % 4 = 3) (hc2p : (320) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 320 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 320) hc0p)
private theorem exists_321 (hc0p : (321).Prime) (hc1p : (321) % 4 = 3) (hc2p : (321) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 321 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 321) hc0p)
private theorem exists_322 (hc0p : (322).Prime) (hc1p : (322) % 4 = 3) (hc2p : (322) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 322 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 322) hc0p)
private theorem exists_323 (hc0p : (323).Prime) (hc1p : (323) % 4 = 3) (hc2p : (323) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 323 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 323) hc0p)
private theorem exists_324 (hc0p : (324).Prime) (hc1p : (324) % 4 = 3) (hc2p : (324) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 324 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 324) hc0p)
private theorem exists_325 (hc0p : (325).Prime) (hc1p : (325) % 4 = 3) (hc2p : (325) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 325 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 325) hc0p)
private theorem exists_326 (hc0p : (326).Prime) (hc1p : (326) % 4 = 3) (hc2p : (326) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 326 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 326) hc0p)
private theorem exists_327 (hc0p : (327).Prime) (hc1p : (327) % 4 = 3) (hc2p : (327) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 327 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 327) hc0p)
private theorem exists_328 (hc0p : (328).Prime) (hc1p : (328) % 4 = 3) (hc2p : (328) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 328 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 328) hc0p)
private theorem exists_329 (hc0p : (329).Prime) (hc1p : (329) % 4 = 3) (hc2p : (329) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 329 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 329) hc0p)
private theorem exists_330 (hc0p : (330).Prime) (hc1p : (330) % 4 = 3) (hc2p : (330) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 330 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 330) hc0p)
private theorem exists_331 (hc0p : (331).Prime) (hc1p : (331) % 4 = 3) (hc2p : (331) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 331 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_332 (hc0p : (332).Prime) (hc1p : (332) % 4 = 3) (hc2p : (332) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 332 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 332) hc0p)
private theorem exists_333 (hc0p : (333).Prime) (hc1p : (333) % 4 = 3) (hc2p : (333) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 333 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 333) hc0p)
private theorem exists_334 (hc0p : (334).Prime) (hc1p : (334) % 4 = 3) (hc2p : (334) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 334 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 334) hc0p)
private theorem exists_335 (hc0p : (335).Prime) (hc1p : (335) % 4 = 3) (hc2p : (335) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 335 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 335) hc0p)
private theorem exists_336 (hc0p : (336).Prime) (hc1p : (336) % 4 = 3) (hc2p : (336) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 336 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 336) hc0p)
private theorem exists_337 (hc0p : (337).Prime) (hc1p : (337) % 4 = 3) (hc2p : (337) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 337 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_338 (hc0p : (338).Prime) (hc1p : (338) % 4 = 3) (hc2p : (338) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 338 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 338) hc0p)
private theorem exists_339 (hc0p : (339).Prime) (hc1p : (339) % 4 = 3) (hc2p : (339) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 339 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 339) hc0p)
private theorem exists_340 (hc0p : (340).Prime) (hc1p : (340) % 4 = 3) (hc2p : (340) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 340 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 340) hc0p)
private theorem exists_341 (hc0p : (341).Prime) (hc1p : (341) % 4 = 3) (hc2p : (341) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 341 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 341) hc0p)
private theorem exists_342 (hc0p : (342).Prime) (hc1p : (342) % 4 = 3) (hc2p : (342) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 342 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 342) hc0p)
private theorem exists_343 (hc0p : (343).Prime) (hc1p : (343) % 4 = 3) (hc2p : (343) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 343 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 343) hc0p)
private theorem exists_344 (hc0p : (344).Prime) (hc1p : (344) % 4 = 3) (hc2p : (344) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 344 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 344) hc0p)
private theorem exists_345 (hc0p : (345).Prime) (hc1p : (345) % 4 = 3) (hc2p : (345) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 345 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 345) hc0p)
private theorem exists_346 (hc0p : (346).Prime) (hc1p : (346) % 4 = 3) (hc2p : (346) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 346 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 346) hc0p)
private theorem exists_347 (hc0p : (347).Prime) (hc1p : (347) % 4 = 3) (hc2p : (347) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 347 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_348 (hc0p : (348).Prime) (hc1p : (348) % 4 = 3) (hc2p : (348) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 348 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 348) hc0p)
private theorem exists_349 (hc0p : (349).Prime) (hc1p : (349) % 4 = 3) (hc2p : (349) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 349 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_350 (hc0p : (350).Prime) (hc1p : (350) % 4 = 3) (hc2p : (350) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 350 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 350) hc0p)
private theorem exists_351 (hc0p : (351).Prime) (hc1p : (351) % 4 = 3) (hc2p : (351) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 351 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 351) hc0p)
private theorem exists_352 (hc0p : (352).Prime) (hc1p : (352) % 4 = 3) (hc2p : (352) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 352 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 352) hc0p)
private theorem exists_353 (hc0p : (353).Prime) (hc1p : (353) % 4 = 3) (hc2p : (353) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 353 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_354 (hc0p : (354).Prime) (hc1p : (354) % 4 = 3) (hc2p : (354) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 354 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 354) hc0p)
private theorem exists_355 (hc0p : (355).Prime) (hc1p : (355) % 4 = 3) (hc2p : (355) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 355 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 355) hc0p)
private theorem exists_356 (hc0p : (356).Prime) (hc1p : (356) % 4 = 3) (hc2p : (356) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 356 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 356) hc0p)
private theorem exists_357 (hc0p : (357).Prime) (hc1p : (357) % 4 = 3) (hc2p : (357) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 357 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 357) hc0p)
private theorem exists_358 (hc0p : (358).Prime) (hc1p : (358) % 4 = 3) (hc2p : (358) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 358 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 358) hc0p)
private theorem exists_359 (hc0p : (359).Prime) (hc1p : (359) % 4 = 3) (hc2p : (359) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 359 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨26, 91, 242, by norm_num, by norm_num, by norm_num, by norm_num, ⟨52520, by norm_num⟩⟩
private theorem exists_360 (hc0p : (360).Prime) (hc1p : (360) % 4 = 3) (hc2p : (360) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 360 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 360) hc0p)
private theorem exists_361 (hc0p : (361).Prime) (hc1p : (361) % 4 = 3) (hc2p : (361) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 361 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 361) hc0p)
private theorem exists_362 (hc0p : (362).Prime) (hc1p : (362) % 4 = 3) (hc2p : (362) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 362 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 362) hc0p)
private theorem exists_363 (hc0p : (363).Prime) (hc1p : (363) % 4 = 3) (hc2p : (363) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 363 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 363) hc0p)
private theorem exists_364 (hc0p : (364).Prime) (hc1p : (364) % 4 = 3) (hc2p : (364) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 364 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 364) hc0p)
private theorem exists_365 (hc0p : (365).Prime) (hc1p : (365) % 4 = 3) (hc2p : (365) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 365 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 365) hc0p)
private theorem exists_366 (hc0p : (366).Prime) (hc1p : (366) % 4 = 3) (hc2p : (366) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 366 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 366) hc0p)
private theorem exists_367 (hc0p : (367).Prime) (hc1p : (367) % 4 = 3) (hc2p : (367) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 367 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨17, 340, 10, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12580, by norm_num⟩⟩
private theorem exists_368 (hc0p : (368).Prime) (hc1p : (368) % 4 = 3) (hc2p : (368) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 368 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 368) hc0p)
private theorem exists_369 (hc0p : (369).Prime) (hc1p : (369) % 4 = 3) (hc2p : (369) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 369 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 369) hc0p)
private theorem exists_370 (hc0p : (370).Prime) (hc1p : (370) % 4 = 3) (hc2p : (370) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 370 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 370) hc0p)
private theorem exists_371 (hc0p : (371).Prime) (hc1p : (371) % 4 = 3) (hc2p : (371) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 371 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 371) hc0p)
private theorem exists_372 (hc0p : (372).Prime) (hc1p : (372) % 4 = 3) (hc2p : (372) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 372 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 372) hc0p)
private theorem exists_373 (hc0p : (373).Prime) (hc1p : (373) % 4 = 3) (hc2p : (373) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 373 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_374 (hc0p : (374).Prime) (hc1p : (374) % 4 = 3) (hc2p : (374) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 374 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 374) hc0p)
private theorem exists_375 (hc0p : (375).Prime) (hc1p : (375) % 4 = 3) (hc2p : (375) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 375 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 375) hc0p)
private theorem exists_376 (hc0p : (376).Prime) (hc1p : (376) % 4 = 3) (hc2p : (376) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 376 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 376) hc0p)
private theorem exists_377 (hc0p : (377).Prime) (hc1p : (377) % 4 = 3) (hc2p : (377) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 377 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 377) hc0p)
private theorem exists_378 (hc0p : (378).Prime) (hc1p : (378) % 4 = 3) (hc2p : (378) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 378 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 378) hc0p)
private theorem exists_379 (hc0p : (379).Prime) (hc1p : (379) % 4 = 3) (hc2p : (379) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 379 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_380 (hc0p : (380).Prime) (hc1p : (380) % 4 = 3) (hc2p : (380) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 380 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 380) hc0p)
private theorem exists_381 (hc0p : (381).Prime) (hc1p : (381) % 4 = 3) (hc2p : (381) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 381 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 381) hc0p)
private theorem exists_382 (hc0p : (382).Prime) (hc1p : (382) % 4 = 3) (hc2p : (382) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 382 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 382) hc0p)
private theorem exists_383 (hc0p : (383).Prime) (hc1p : (383) % 4 = 3) (hc2p : (383) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 383 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨11, 31, 341, by norm_num, by norm_num, by norm_num, by norm_num, ⟨25916, by norm_num⟩⟩
private theorem exists_384 (hc0p : (384).Prime) (hc1p : (384) % 4 = 3) (hc2p : (384) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 384 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 384) hc0p)
private theorem exists_385 (hc0p : (385).Prime) (hc1p : (385) % 4 = 3) (hc2p : (385) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 385 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 385) hc0p)
private theorem exists_386 (hc0p : (386).Prime) (hc1p : (386) % 4 = 3) (hc2p : (386) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 386 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 386) hc0p)
private theorem exists_387 (hc0p : (387).Prime) (hc1p : (387) % 4 = 3) (hc2p : (387) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 387 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 387) hc0p)
private theorem exists_388 (hc0p : (388).Prime) (hc1p : (388) % 4 = 3) (hc2p : (388) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 388 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 388) hc0p)
private theorem exists_389 (hc0p : (389).Prime) (hc1p : (389) % 4 = 3) (hc2p : (389) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 389 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_390 (hc0p : (390).Prime) (hc1p : (390) % 4 = 3) (hc2p : (390) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 390 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 390) hc0p)
private theorem exists_391 (hc0p : (391).Prime) (hc1p : (391) % 4 = 3) (hc2p : (391) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 391 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 391) hc0p)
private theorem exists_392 (hc0p : (392).Prime) (hc1p : (392) % 4 = 3) (hc2p : (392) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 392 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 392) hc0p)
private theorem exists_393 (hc0p : (393).Prime) (hc1p : (393) % 4 = 3) (hc2p : (393) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 393 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 393) hc0p)
private theorem exists_394 (hc0p : (394).Prime) (hc1p : (394) % 4 = 3) (hc2p : (394) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 394 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 394) hc0p)
private theorem exists_395 (hc0p : (395).Prime) (hc1p : (395) % 4 = 3) (hc2p : (395) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 395 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 395) hc0p)
private theorem exists_396 (hc0p : (396).Prime) (hc1p : (396) % 4 = 3) (hc2p : (396) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 396 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 396) hc0p)
private theorem exists_397 (hc0p : (397).Prime) (hc1p : (397) % 4 = 3) (hc2p : (397) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 397 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_398 (hc0p : (398).Prime) (hc1p : (398) % 4 = 3) (hc2p : (398) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 398 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 398) hc0p)
private theorem exists_399 (hc0p : (399).Prime) (hc1p : (399) % 4 = 3) (hc2p : (399) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 399 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 399) hc0p)
private theorem exists_400 (hc0p : (400).Prime) (hc1p : (400) % 4 = 3) (hc2p : (400) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 400 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 400) hc0p)
private theorem exists_401 (hc0p : (401).Prime) (hc1p : (401) % 4 = 3) (hc2p : (401) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 401 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_402 (hc0p : (402).Prime) (hc1p : (402) % 4 = 3) (hc2p : (402) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 402 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 402) hc0p)
private theorem exists_403 (hc0p : (403).Prime) (hc1p : (403) % 4 = 3) (hc2p : (403) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 403 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 403) hc0p)
private theorem exists_404 (hc0p : (404).Prime) (hc1p : (404) % 4 = 3) (hc2p : (404) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 404 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 404) hc0p)
private theorem exists_405 (hc0p : (405).Prime) (hc1p : (405) % 4 = 3) (hc2p : (405) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 405 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 405) hc0p)
private theorem exists_406 (hc0p : (406).Prime) (hc1p : (406) % 4 = 3) (hc2p : (406) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 406 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 406) hc0p)
private theorem exists_407 (hc0p : (407).Prime) (hc1p : (407) % 4 = 3) (hc2p : (407) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 407 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 407) hc0p)
private theorem exists_408 (hc0p : (408).Prime) (hc1p : (408) % 4 = 3) (hc2p : (408) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 408 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 408) hc0p)
private theorem exists_409 (hc0p : (409).Prime) (hc1p : (409) % 4 = 3) (hc2p : (409) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 409 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_410 (hc0p : (410).Prime) (hc1p : (410) % 4 = 3) (hc2p : (410) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 410 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 410) hc0p)
private theorem exists_411 (hc0p : (411).Prime) (hc1p : (411) % 4 = 3) (hc2p : (411) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 411 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 411) hc0p)
private theorem exists_412 (hc0p : (412).Prime) (hc1p : (412) % 4 = 3) (hc2p : (412) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 412 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 412) hc0p)
private theorem exists_413 (hc0p : (413).Prime) (hc1p : (413) % 4 = 3) (hc2p : (413) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 413 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 413) hc0p)
private theorem exists_414 (hc0p : (414).Prime) (hc1p : (414) % 4 = 3) (hc2p : (414) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 414 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 414) hc0p)
private theorem exists_415 (hc0p : (415).Prime) (hc1p : (415) % 4 = 3) (hc2p : (415) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 415 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 415) hc0p)
private theorem exists_416 (hc0p : (416).Prime) (hc1p : (416) % 4 = 3) (hc2p : (416) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 416 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 416) hc0p)
private theorem exists_417 (hc0p : (417).Prime) (hc1p : (417) % 4 = 3) (hc2p : (417) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 417 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 417) hc0p)
private theorem exists_418 (hc0p : (418).Prime) (hc1p : (418) % 4 = 3) (hc2p : (418) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 418 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 418) hc0p)
private theorem exists_419 (hc0p : (419).Prime) (hc1p : (419) % 4 = 3) (hc2p : (419) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 419 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_420 (hc0p : (420).Prime) (hc1p : (420) % 4 = 3) (hc2p : (420) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 420 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 420) hc0p)
private theorem exists_421 (hc0p : (421).Prime) (hc1p : (421) % 4 = 3) (hc2p : (421) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 421 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_422 (hc0p : (422).Prime) (hc1p : (422) % 4 = 3) (hc2p : (422) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 422 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 422) hc0p)
private theorem exists_423 (hc0p : (423).Prime) (hc1p : (423) % 4 = 3) (hc2p : (423) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 423 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 423) hc0p)
private theorem exists_424 (hc0p : (424).Prime) (hc1p : (424) % 4 = 3) (hc2p : (424) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 424 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 424) hc0p)
private theorem exists_425 (hc0p : (425).Prime) (hc1p : (425) % 4 = 3) (hc2p : (425) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 425 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 425) hc0p)
private theorem exists_426 (hc0p : (426).Prime) (hc1p : (426) % 4 = 3) (hc2p : (426) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 426 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 426) hc0p)
private theorem exists_427 (hc0p : (427).Prime) (hc1p : (427) % 4 = 3) (hc2p : (427) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 427 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 427) hc0p)
private theorem exists_428 (hc0p : (428).Prime) (hc1p : (428) % 4 = 3) (hc2p : (428) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 428 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 428) hc0p)
private theorem exists_429 (hc0p : (429).Prime) (hc1p : (429) % 4 = 3) (hc2p : (429) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 429 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 429) hc0p)
private theorem exists_430 (hc0p : (430).Prime) (hc1p : (430) % 4 = 3) (hc2p : (430) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 430 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 430) hc0p)
private theorem exists_431 (hc0p : (431).Prime) (hc1p : (431) % 4 = 3) (hc2p : (431) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 431 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨38, 262, 131, by norm_num, by norm_num, by norm_num, by norm_num, ⟨79910, by norm_num⟩⟩
private theorem exists_432 (hc0p : (432).Prime) (hc1p : (432) % 4 = 3) (hc2p : (432) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 432 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 432) hc0p)
private theorem exists_433 (hc0p : (433).Prime) (hc1p : (433) % 4 = 3) (hc2p : (433) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 433 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_434 (hc0p : (434).Prime) (hc1p : (434) % 4 = 3) (hc2p : (434) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 434 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 434) hc0p)
private theorem exists_435 (hc0p : (435).Prime) (hc1p : (435) % 4 = 3) (hc2p : (435) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 435 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 435) hc0p)
private theorem exists_436 (hc0p : (436).Prime) (hc1p : (436) % 4 = 3) (hc2p : (436) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 436 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 436) hc0p)
private theorem exists_437 (hc0p : (437).Prime) (hc1p : (437) % 4 = 3) (hc2p : (437) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 437 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 437) hc0p)
private theorem exists_438 (hc0p : (438).Prime) (hc1p : (438) % 4 = 3) (hc2p : (438) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 438 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 438) hc0p)
private theorem exists_439 (hc0p : (439).Prime) (hc1p : (439) % 4 = 3) (hc2p : (439) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 439 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨21, 399, 19, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22344, by norm_num⟩⟩
private theorem exists_440 (hc0p : (440).Prime) (hc1p : (440) % 4 = 3) (hc2p : (440) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 440 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 440) hc0p)
private theorem exists_441 (hc0p : (441).Prime) (hc1p : (441) % 4 = 3) (hc2p : (441) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 441 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 441) hc0p)
private theorem exists_442 (hc0p : (442).Prime) (hc1p : (442) % 4 = 3) (hc2p : (442) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 442 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 442) hc0p)
private theorem exists_443 (hc0p : (443).Prime) (hc1p : (443) % 4 = 3) (hc2p : (443) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 443 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_444 (hc0p : (444).Prime) (hc1p : (444) % 4 = 3) (hc2p : (444) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 444 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 444) hc0p)
private theorem exists_445 (hc0p : (445).Prime) (hc1p : (445) % 4 = 3) (hc2p : (445) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 445 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 445) hc0p)
private theorem exists_446 (hc0p : (446).Prime) (hc1p : (446) % 4 = 3) (hc2p : (446) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 446 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 446) hc0p)
private theorem exists_447 (hc0p : (447).Prime) (hc1p : (447) % 4 = 3) (hc2p : (447) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 447 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 447) hc0p)
private theorem exists_448 (hc0p : (448).Prime) (hc1p : (448) % 4 = 3) (hc2p : (448) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 448 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 448) hc0p)
private theorem exists_449 (hc0p : (449).Prime) (hc1p : (449) % 4 = 3) (hc2p : (449) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 449 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_450 (hc0p : (450).Prime) (hc1p : (450) % 4 = 3) (hc2p : (450) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 450 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 450) hc0p)
private theorem exists_451 (hc0p : (451).Prime) (hc1p : (451) % 4 = 3) (hc2p : (451) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 451 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 451) hc0p)
private theorem exists_452 (hc0p : (452).Prime) (hc1p : (452) % 4 = 3) (hc2p : (452) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 452 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 452) hc0p)
private theorem exists_453 (hc0p : (453).Prime) (hc1p : (453) % 4 = 3) (hc2p : (453) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 453 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 453) hc0p)
private theorem exists_454 (hc0p : (454).Prime) (hc1p : (454) % 4 = 3) (hc2p : (454) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 454 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 454) hc0p)
private theorem exists_455 (hc0p : (455).Prime) (hc1p : (455) % 4 = 3) (hc2p : (455) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 455 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 455) hc0p)
private theorem exists_456 (hc0p : (456).Prime) (hc1p : (456) % 4 = 3) (hc2p : (456) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 456 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 456) hc0p)
private theorem exists_457 (hc0p : (457).Prime) (hc1p : (457) % 4 = 3) (hc2p : (457) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 457 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_458 (hc0p : (458).Prime) (hc1p : (458) % 4 = 3) (hc2p : (458) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 458 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 458) hc0p)
private theorem exists_459 (hc0p : (459).Prime) (hc1p : (459) % 4 = 3) (hc2p : (459) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 459 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 459) hc0p)
private theorem exists_460 (hc0p : (460).Prime) (hc1p : (460) % 4 = 3) (hc2p : (460) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 460 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 460) hc0p)
private theorem exists_461 (hc0p : (461).Prime) (hc1p : (461) % 4 = 3) (hc2p : (461) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 461 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_462 (hc0p : (462).Prime) (hc1p : (462) % 4 = 3) (hc2p : (462) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 462 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 462) hc0p)
private theorem exists_463 (hc0p : (463).Prime) (hc1p : (463) % 4 = 3) (hc2p : (463) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 463 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨4, 23, 436, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22960, by norm_num⟩⟩
private theorem exists_464 (hc0p : (464).Prime) (hc1p : (464) % 4 = 3) (hc2p : (464) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 464 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 464) hc0p)
private theorem exists_465 (hc0p : (465).Prime) (hc1p : (465) % 4 = 3) (hc2p : (465) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 465 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 465) hc0p)
private theorem exists_466 (hc0p : (466).Prime) (hc1p : (466) % 4 = 3) (hc2p : (466) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 466 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 466) hc0p)
private theorem exists_467 (hc0p : (467).Prime) (hc1p : (467) % 4 = 3) (hc2p : (467) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 467 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_468 (hc0p : (468).Prime) (hc1p : (468) % 4 = 3) (hc2p : (468) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 468 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 468) hc0p)
private theorem exists_469 (hc0p : (469).Prime) (hc1p : (469) % 4 = 3) (hc2p : (469) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 469 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 469) hc0p)
private theorem exists_470 (hc0p : (470).Prime) (hc1p : (470) % 4 = 3) (hc2p : (470) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 470 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 470) hc0p)
private theorem exists_471 (hc0p : (471).Prime) (hc1p : (471) % 4 = 3) (hc2p : (471) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 471 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 471) hc0p)
private theorem exists_472 (hc0p : (472).Prime) (hc1p : (472) % 4 = 3) (hc2p : (472) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 472 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 472) hc0p)
private theorem exists_473 (hc0p : (473).Prime) (hc1p : (473) % 4 = 3) (hc2p : (473) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 473 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 473) hc0p)
private theorem exists_474 (hc0p : (474).Prime) (hc1p : (474) % 4 = 3) (hc2p : (474) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 474 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 474) hc0p)
private theorem exists_475 (hc0p : (475).Prime) (hc1p : (475) % 4 = 3) (hc2p : (475) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 475 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 475) hc0p)
private theorem exists_476 (hc0p : (476).Prime) (hc1p : (476) % 4 = 3) (hc2p : (476) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 476 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 476) hc0p)
private theorem exists_477 (hc0p : (477).Prime) (hc1p : (477) % 4 = 3) (hc2p : (477) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 477 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 477) hc0p)
private theorem exists_478 (hc0p : (478).Prime) (hc1p : (478) % 4 = 3) (hc2p : (478) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 478 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 478) hc0p)
private theorem exists_479 (hc0p : (479).Prime) (hc1p : (479) % 4 = 3) (hc2p : (479) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 479 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨38, 14, 427, by norm_num, by norm_num, by norm_num, by norm_num, ⟨47810, by norm_num⟩⟩
private theorem exists_480 (hc0p : (480).Prime) (hc1p : (480) % 4 = 3) (hc2p : (480) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 480 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 480) hc0p)
private theorem exists_481 (hc0p : (481).Prime) (hc1p : (481) % 4 = 3) (hc2p : (481) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 481 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 481) hc0p)
private theorem exists_482 (hc0p : (482).Prime) (hc1p : (482) % 4 = 3) (hc2p : (482) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 482 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 482) hc0p)
private theorem exists_483 (hc0p : (483).Prime) (hc1p : (483) % 4 = 3) (hc2p : (483) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 483 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 483) hc0p)
private theorem exists_484 (hc0p : (484).Prime) (hc1p : (484) % 4 = 3) (hc2p : (484) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 484 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 484) hc0p)
private theorem exists_485 (hc0p : (485).Prime) (hc1p : (485) % 4 = 3) (hc2p : (485) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 485 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 485) hc0p)
private theorem exists_486 (hc0p : (486).Prime) (hc1p : (486) % 4 = 3) (hc2p : (486) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 486 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 486) hc0p)
private theorem exists_487 (hc0p : (487).Prime) (hc1p : (487) % 4 = 3) (hc2p : (487) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 487 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨7, 49, 431, by norm_num, by norm_num, by norm_num, by norm_num, ⟨47992, by norm_num⟩⟩
private theorem exists_488 (hc0p : (488).Prime) (hc1p : (488) % 4 = 3) (hc2p : (488) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 488 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 488) hc0p)
private theorem exists_489 (hc0p : (489).Prime) (hc1p : (489) % 4 = 3) (hc2p : (489) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 489 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 489) hc0p)
private theorem exists_490 (hc0p : (490).Prime) (hc1p : (490) % 4 = 3) (hc2p : (490) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 490 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 490) hc0p)
private theorem exists_491 (hc0p : (491).Prime) (hc1p : (491) % 4 = 3) (hc2p : (491) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 491 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_492 (hc0p : (492).Prime) (hc1p : (492) % 4 = 3) (hc2p : (492) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 492 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 492) hc0p)
private theorem exists_493 (hc0p : (493).Prime) (hc1p : (493) % 4 = 3) (hc2p : (493) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 493 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 493) hc0p)
private theorem exists_494 (hc0p : (494).Prime) (hc1p : (494) % 4 = 3) (hc2p : (494) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 494 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 494) hc0p)
private theorem exists_495 (hc0p : (495).Prime) (hc1p : (495) % 4 = 3) (hc2p : (495) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 495 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 495) hc0p)
private theorem exists_496 (hc0p : (496).Prime) (hc1p : (496) % 4 = 3) (hc2p : (496) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 496 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 496) hc0p)
private theorem exists_497 (hc0p : (497).Prime) (hc1p : (497) % 4 = 3) (hc2p : (497) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 497 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 497) hc0p)
private theorem exists_498 (hc0p : (498).Prime) (hc1p : (498) % 4 = 3) (hc2p : (498) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 498 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 498) hc0p)
private theorem exists_499 (hc0p : (499).Prime) (hc1p : (499) % 4 = 3) (hc2p : (499) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 499 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_500 (hc0p : (500).Prime) (hc1p : (500) % 4 = 3) (hc2p : (500) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 500 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 500) hc0p)
private theorem exists_501 (hc0p : (501).Prime) (hc1p : (501) % 4 = 3) (hc2p : (501) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 501 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 501) hc0p)
private theorem exists_502 (hc0p : (502).Prime) (hc1p : (502) % 4 = 3) (hc2p : (502) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 502 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 502) hc0p)
private theorem exists_503 (hc0p : (503).Prime) (hc1p : (503) % 4 = 3) (hc2p : (503) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 503 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨78, 195, 230, by norm_num, by norm_num, by norm_num, by norm_num, ⟨115440, by norm_num⟩⟩
private theorem exists_504 (hc0p : (504).Prime) (hc1p : (504) % 4 = 3) (hc2p : (504) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 504 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 504) hc0p)
private theorem exists_505 (hc0p : (505).Prime) (hc1p : (505) % 4 = 3) (hc2p : (505) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 505 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 505) hc0p)
private theorem exists_506 (hc0p : (506).Prime) (hc1p : (506) % 4 = 3) (hc2p : (506) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 506 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 506) hc0p)
private theorem exists_507 (hc0p : (507).Prime) (hc1p : (507) % 4 = 3) (hc2p : (507) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 507 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 507) hc0p)
private theorem exists_508 (hc0p : (508).Prime) (hc1p : (508) % 4 = 3) (hc2p : (508) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 508 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 508) hc0p)
private theorem exists_509 (hc0p : (509).Prime) (hc1p : (509) % 4 = 3) (hc2p : (509) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 509 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_510 (hc0p : (510).Prime) (hc1p : (510) % 4 = 3) (hc2p : (510) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 510 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 510) hc0p)
private theorem exists_511 (hc0p : (511).Prime) (hc1p : (511) % 4 = 3) (hc2p : (511) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 511 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 511) hc0p)
private theorem exists_512 (hc0p : (512).Prime) (hc1p : (512) % 4 = 3) (hc2p : (512) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 512 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 512) hc0p)
private theorem exists_513 (hc0p : (513).Prime) (hc1p : (513) % 4 = 3) (hc2p : (513) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 513 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 513) hc0p)
private theorem exists_514 (hc0p : (514).Prime) (hc1p : (514) % 4 = 3) (hc2p : (514) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 514 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 514) hc0p)
private theorem exists_515 (hc0p : (515).Prime) (hc1p : (515) % 4 = 3) (hc2p : (515) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 515 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 515) hc0p)
private theorem exists_516 (hc0p : (516).Prime) (hc1p : (516) % 4 = 3) (hc2p : (516) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 516 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 516) hc0p)
private theorem exists_517 (hc0p : (517).Prime) (hc1p : (517) % 4 = 3) (hc2p : (517) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 517 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 517) hc0p)
private theorem exists_518 (hc0p : (518).Prime) (hc1p : (518) % 4 = 3) (hc2p : (518) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 518 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 518) hc0p)
private theorem exists_519 (hc0p : (519).Prime) (hc1p : (519) % 4 = 3) (hc2p : (519) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 519 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 519) hc0p)
private theorem exists_520 (hc0p : (520).Prime) (hc1p : (520) % 4 = 3) (hc2p : (520) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 520 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 520) hc0p)
private theorem exists_521 (hc0p : (521).Prime) (hc1p : (521) % 4 = 3) (hc2p : (521) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 521 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_522 (hc0p : (522).Prime) (hc1p : (522) % 4 = 3) (hc2p : (522) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 522 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 522) hc0p)
private theorem exists_523 (hc0p : (523).Prime) (hc1p : (523) % 4 = 3) (hc2p : (523) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 523 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_524 (hc0p : (524).Prime) (hc1p : (524) % 4 = 3) (hc2p : (524) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 524 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 524) hc0p)
private theorem exists_525 (hc0p : (525).Prime) (hc1p : (525) % 4 = 3) (hc2p : (525) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 525 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 525) hc0p)
private theorem exists_526 (hc0p : (526).Prime) (hc1p : (526) % 4 = 3) (hc2p : (526) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 526 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 526) hc0p)
private theorem exists_527 (hc0p : (527).Prime) (hc1p : (527) % 4 = 3) (hc2p : (527) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 527 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 527) hc0p)
private theorem exists_528 (hc0p : (528).Prime) (hc1p : (528) % 4 = 3) (hc2p : (528) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 528 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 528) hc0p)
private theorem exists_529 (hc0p : (529).Prime) (hc1p : (529) % 4 = 3) (hc2p : (529) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 529 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 529) hc0p)
private theorem exists_530 (hc0p : (530).Prime) (hc1p : (530) % 4 = 3) (hc2p : (530) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 530 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 530) hc0p)
private theorem exists_531 (hc0p : (531).Prime) (hc1p : (531) % 4 = 3) (hc2p : (531) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 531 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 531) hc0p)
private theorem exists_532 (hc0p : (532).Prime) (hc1p : (532) % 4 = 3) (hc2p : (532) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 532 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 532) hc0p)
private theorem exists_533 (hc0p : (533).Prime) (hc1p : (533) % 4 = 3) (hc2p : (533) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 533 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 533) hc0p)
private theorem exists_534 (hc0p : (534).Prime) (hc1p : (534) % 4 = 3) (hc2p : (534) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 534 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 534) hc0p)
private theorem exists_535 (hc0p : (535).Prime) (hc1p : (535) % 4 = 3) (hc2p : (535) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 535 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 535) hc0p)
private theorem exists_536 (hc0p : (536).Prime) (hc1p : (536) % 4 = 3) (hc2p : (536) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 536 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 536) hc0p)
private theorem exists_537 (hc0p : (537).Prime) (hc1p : (537) % 4 = 3) (hc2p : (537) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 537 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 537) hc0p)
private theorem exists_538 (hc0p : (538).Prime) (hc1p : (538) % 4 = 3) (hc2p : (538) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 538 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 538) hc0p)
private theorem exists_539 (hc0p : (539).Prime) (hc1p : (539) % 4 = 3) (hc2p : (539) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 539 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 539) hc0p)
private theorem exists_540 (hc0p : (540).Prime) (hc1p : (540) % 4 = 3) (hc2p : (540) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 540 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 540) hc0p)
private theorem exists_541 (hc0p : (541).Prime) (hc1p : (541) % 4 = 3) (hc2p : (541) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 541 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_542 (hc0p : (542).Prime) (hc1p : (542) % 4 = 3) (hc2p : (542) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 542 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 542) hc0p)
private theorem exists_543 (hc0p : (543).Prime) (hc1p : (543) % 4 = 3) (hc2p : (543) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 543 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 543) hc0p)
private theorem exists_544 (hc0p : (544).Prime) (hc1p : (544) % 4 = 3) (hc2p : (544) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 544 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 544) hc0p)
private theorem exists_545 (hc0p : (545).Prime) (hc1p : (545) % 4 = 3) (hc2p : (545) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 545 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 545) hc0p)
private theorem exists_546 (hc0p : (546).Prime) (hc1p : (546) % 4 = 3) (hc2p : (546) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 546 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 546) hc0p)
private theorem exists_547 (hc0p : (547).Prime) (hc1p : (547) % 4 = 3) (hc2p : (547) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 547 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_548 (hc0p : (548).Prime) (hc1p : (548) % 4 = 3) (hc2p : (548) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 548 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 548) hc0p)
private theorem exists_549 (hc0p : (549).Prime) (hc1p : (549) % 4 = 3) (hc2p : (549) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 549 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 549) hc0p)
private theorem exists_550 (hc0p : (550).Prime) (hc1p : (550) % 4 = 3) (hc2p : (550) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 550 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 550) hc0p)
private theorem exists_551 (hc0p : (551).Prime) (hc1p : (551) % 4 = 3) (hc2p : (551) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 551 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 551) hc0p)
private theorem exists_552 (hc0p : (552).Prime) (hc1p : (552) % 4 = 3) (hc2p : (552) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 552 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 552) hc0p)
private theorem exists_553 (hc0p : (553).Prime) (hc1p : (553) % 4 = 3) (hc2p : (553) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 553 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 553) hc0p)
private theorem exists_554 (hc0p : (554).Prime) (hc1p : (554) % 4 = 3) (hc2p : (554) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 554 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 554) hc0p)
private theorem exists_555 (hc0p : (555).Prime) (hc1p : (555) % 4 = 3) (hc2p : (555) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 555 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 555) hc0p)
private theorem exists_556 (hc0p : (556).Prime) (hc1p : (556) % 4 = 3) (hc2p : (556) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 556 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 556) hc0p)
private theorem exists_557 (hc0p : (557).Prime) (hc1p : (557) % 4 = 3) (hc2p : (557) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 557 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_558 (hc0p : (558).Prime) (hc1p : (558) % 4 = 3) (hc2p : (558) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 558 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 558) hc0p)
private theorem exists_559 (hc0p : (559).Prime) (hc1p : (559) % 4 = 3) (hc2p : (559) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 559 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 559) hc0p)
private theorem exists_560 (hc0p : (560).Prime) (hc1p : (560) % 4 = 3) (hc2p : (560) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 560 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 560) hc0p)
private theorem exists_561 (hc0p : (561).Prime) (hc1p : (561) % 4 = 3) (hc2p : (561) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 561 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 561) hc0p)
private theorem exists_562 (hc0p : (562).Prime) (hc1p : (562) % 4 = 3) (hc2p : (562) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 562 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 562) hc0p)
private theorem exists_563 (hc0p : (563).Prime) (hc1p : (563) % 4 = 3) (hc2p : (563) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 563 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_564 (hc0p : (564).Prime) (hc1p : (564) % 4 = 3) (hc2p : (564) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 564 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 564) hc0p)
private theorem exists_565 (hc0p : (565).Prime) (hc1p : (565) % 4 = 3) (hc2p : (565) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 565 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 565) hc0p)
private theorem exists_566 (hc0p : (566).Prime) (hc1p : (566) % 4 = 3) (hc2p : (566) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 566 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 566) hc0p)
private theorem exists_567 (hc0p : (567).Prime) (hc1p : (567) % 4 = 3) (hc2p : (567) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 567 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 567) hc0p)
private theorem exists_568 (hc0p : (568).Prime) (hc1p : (568) % 4 = 3) (hc2p : (568) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 568 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 568) hc0p)
private theorem exists_569 (hc0p : (569).Prime) (hc1p : (569) % 4 = 3) (hc2p : (569) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 569 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_570 (hc0p : (570).Prime) (hc1p : (570) % 4 = 3) (hc2p : (570) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 570 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 570) hc0p)
private theorem exists_571 (hc0p : (571).Prime) (hc1p : (571) % 4 = 3) (hc2p : (571) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 571 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_572 (hc0p : (572).Prime) (hc1p : (572) % 4 = 3) (hc2p : (572) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 572 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 572) hc0p)
private theorem exists_573 (hc0p : (573).Prime) (hc1p : (573) % 4 = 3) (hc2p : (573) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 573 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 573) hc0p)
private theorem exists_574 (hc0p : (574).Prime) (hc1p : (574) % 4 = 3) (hc2p : (574) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 574 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 574) hc0p)
private theorem exists_575 (hc0p : (575).Prime) (hc1p : (575) % 4 = 3) (hc2p : (575) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 575 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 575) hc0p)
private theorem exists_576 (hc0p : (576).Prime) (hc1p : (576) % 4 = 3) (hc2p : (576) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 576 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 576) hc0p)
private theorem exists_577 (hc0p : (577).Prime) (hc1p : (577) % 4 = 3) (hc2p : (577) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 577 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_578 (hc0p : (578).Prime) (hc1p : (578) % 4 = 3) (hc2p : (578) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 578 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 578) hc0p)
private theorem exists_579 (hc0p : (579).Prime) (hc1p : (579) % 4 = 3) (hc2p : (579) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 579 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 579) hc0p)
private theorem exists_580 (hc0p : (580).Prime) (hc1p : (580) % 4 = 3) (hc2p : (580) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 580 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 580) hc0p)
private theorem exists_581 (hc0p : (581).Prime) (hc1p : (581) % 4 = 3) (hc2p : (581) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 581 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 581) hc0p)
private theorem exists_582 (hc0p : (582).Prime) (hc1p : (582) % 4 = 3) (hc2p : (582) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 582 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 582) hc0p)
private theorem exists_583 (hc0p : (583).Prime) (hc1p : (583) % 4 = 3) (hc2p : (583) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 583 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 583) hc0p)
private theorem exists_584 (hc0p : (584).Prime) (hc1p : (584) % 4 = 3) (hc2p : (584) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 584 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 584) hc0p)
private theorem exists_585 (hc0p : (585).Prime) (hc1p : (585) % 4 = 3) (hc2p : (585) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 585 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 585) hc0p)
private theorem exists_586 (hc0p : (586).Prime) (hc1p : (586) % 4 = 3) (hc2p : (586) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 586 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 586) hc0p)
private theorem exists_587 (hc0p : (587).Prime) (hc1p : (587) % 4 = 3) (hc2p : (587) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 587 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_588 (hc0p : (588).Prime) (hc1p : (588) % 4 = 3) (hc2p : (588) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 588 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 588) hc0p)
private theorem exists_589 (hc0p : (589).Prime) (hc1p : (589) % 4 = 3) (hc2p : (589) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 589 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 589) hc0p)
private theorem exists_590 (hc0p : (590).Prime) (hc1p : (590) % 4 = 3) (hc2p : (590) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 590 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 590) hc0p)
private theorem exists_591 (hc0p : (591).Prime) (hc1p : (591) % 4 = 3) (hc2p : (591) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 591 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 591) hc0p)
private theorem exists_592 (hc0p : (592).Prime) (hc1p : (592) % 4 = 3) (hc2p : (592) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 592 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 592) hc0p)
private theorem exists_593 (hc0p : (593).Prime) (hc1p : (593) % 4 = 3) (hc2p : (593) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 593 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_594 (hc0p : (594).Prime) (hc1p : (594) % 4 = 3) (hc2p : (594) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 594 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 594) hc0p)
private theorem exists_595 (hc0p : (595).Prime) (hc1p : (595) % 4 = 3) (hc2p : (595) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 595 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 595) hc0p)
private theorem exists_596 (hc0p : (596).Prime) (hc1p : (596) % 4 = 3) (hc2p : (596) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 596 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 596) hc0p)
private theorem exists_597 (hc0p : (597).Prime) (hc1p : (597) % 4 = 3) (hc2p : (597) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 597 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 597) hc0p)
private theorem exists_598 (hc0p : (598).Prime) (hc1p : (598) % 4 = 3) (hc2p : (598) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 598 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 598) hc0p)
private theorem exists_599 (hc0p : (599).Prime) (hc1p : (599) % 4 = 3) (hc2p : (599) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 599 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨2, 398, 199, by norm_num, by norm_num, by norm_num, by norm_num, ⟨177110, by norm_num⟩⟩
private theorem exists_600 (hc0p : (600).Prime) (hc1p : (600) % 4 = 3) (hc2p : (600) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 600 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 600) hc0p)
private theorem exists_601 (hc0p : (601).Prime) (hc1p : (601) % 4 = 3) (hc2p : (601) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 601 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_602 (hc0p : (602).Prime) (hc1p : (602) % 4 = 3) (hc2p : (602) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 602 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 602) hc0p)
private theorem exists_603 (hc0p : (603).Prime) (hc1p : (603) % 4 = 3) (hc2p : (603) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 603 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 603) hc0p)
private theorem exists_604 (hc0p : (604).Prime) (hc1p : (604) % 4 = 3) (hc2p : (604) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 604 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 604) hc0p)
private theorem exists_605 (hc0p : (605).Prime) (hc1p : (605) % 4 = 3) (hc2p : (605) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 605 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 605) hc0p)
private theorem exists_606 (hc0p : (606).Prime) (hc1p : (606) % 4 = 3) (hc2p : (606) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 606 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 606) hc0p)
private theorem exists_607 (hc0p : (607).Prime) (hc1p : (607) % 4 = 3) (hc2p : (607) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 607 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨22, 455, 130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨133640, by norm_num⟩⟩
private theorem exists_608 (hc0p : (608).Prime) (hc1p : (608) % 4 = 3) (hc2p : (608) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 608 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 608) hc0p)
private theorem exists_609 (hc0p : (609).Prime) (hc1p : (609) % 4 = 3) (hc2p : (609) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 609 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 609) hc0p)
private theorem exists_610 (hc0p : (610).Prime) (hc1p : (610) % 4 = 3) (hc2p : (610) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 610 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 610) hc0p)
private theorem exists_611 (hc0p : (611).Prime) (hc1p : (611) % 4 = 3) (hc2p : (611) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 611 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 611) hc0p)
private theorem exists_612 (hc0p : (612).Prime) (hc1p : (612) % 4 = 3) (hc2p : (612) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 612 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 612) hc0p)
private theorem exists_613 (hc0p : (613).Prime) (hc1p : (613) % 4 = 3) (hc2p : (613) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 613 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_614 (hc0p : (614).Prime) (hc1p : (614) % 4 = 3) (hc2p : (614) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 614 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 614) hc0p)
private theorem exists_615 (hc0p : (615).Prime) (hc1p : (615) % 4 = 3) (hc2p : (615) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 615 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 615) hc0p)
private theorem exists_616 (hc0p : (616).Prime) (hc1p : (616) % 4 = 3) (hc2p : (616) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 616 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 616) hc0p)
private theorem exists_617 (hc0p : (617).Prime) (hc1p : (617) % 4 = 3) (hc2p : (617) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 617 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_618 (hc0p : (618).Prime) (hc1p : (618) % 4 = 3) (hc2p : (618) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 618 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 618) hc0p)
private theorem exists_619 (hc0p : (619).Prime) (hc1p : (619) % 4 = 3) (hc2p : (619) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 619 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_620 (hc0p : (620).Prime) (hc1p : (620) % 4 = 3) (hc2p : (620) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 620 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 620) hc0p)
private theorem exists_621 (hc0p : (621).Prime) (hc1p : (621) % 4 = 3) (hc2p : (621) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 621 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 621) hc0p)
private theorem exists_622 (hc0p : (622).Prime) (hc1p : (622) % 4 = 3) (hc2p : (622) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 622 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 622) hc0p)
private theorem exists_623 (hc0p : (623).Prime) (hc1p : (623) % 4 = 3) (hc2p : (623) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 623 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 623) hc0p)
private theorem exists_624 (hc0p : (624).Prime) (hc1p : (624) % 4 = 3) (hc2p : (624) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 624 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 624) hc0p)
private theorem exists_625 (hc0p : (625).Prime) (hc1p : (625) % 4 = 3) (hc2p : (625) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 625 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 625) hc0p)
private theorem exists_626 (hc0p : (626).Prime) (hc1p : (626) % 4 = 3) (hc2p : (626) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 626 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 626) hc0p)
private theorem exists_627 (hc0p : (627).Prime) (hc1p : (627) % 4 = 3) (hc2p : (627) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 627 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 627) hc0p)
private theorem exists_628 (hc0p : (628).Prime) (hc1p : (628) % 4 = 3) (hc2p : (628) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 628 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 628) hc0p)
private theorem exists_629 (hc0p : (629).Prime) (hc1p : (629) % 4 = 3) (hc2p : (629) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 629 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 629) hc0p)
private theorem exists_630 (hc0p : (630).Prime) (hc1p : (630) % 4 = 3) (hc2p : (630) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 630 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 630) hc0p)
private theorem exists_631 (hc0p : (631).Prime) (hc1p : (631) % 4 = 3) (hc2p : (631) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 631 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨61, 532, 38, by norm_num, by norm_num, by norm_num, by norm_num, ⟨72428, by norm_num⟩⟩
private theorem exists_632 (hc0p : (632).Prime) (hc1p : (632) % 4 = 3) (hc2p : (632) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 632 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 632) hc0p)
private theorem exists_633 (hc0p : (633).Prime) (hc1p : (633) % 4 = 3) (hc2p : (633) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 633 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 633) hc0p)
private theorem exists_634 (hc0p : (634).Prime) (hc1p : (634) % 4 = 3) (hc2p : (634) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 634 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 634) hc0p)
private theorem exists_635 (hc0p : (635).Prime) (hc1p : (635) % 4 = 3) (hc2p : (635) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 635 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 635) hc0p)
private theorem exists_636 (hc0p : (636).Prime) (hc1p : (636) % 4 = 3) (hc2p : (636) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 636 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 636) hc0p)
private theorem exists_637 (hc0p : (637).Prime) (hc1p : (637) % 4 = 3) (hc2p : (637) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 637 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 637) hc0p)
private theorem exists_638 (hc0p : (638).Prime) (hc1p : (638) % 4 = 3) (hc2p : (638) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 638 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 638) hc0p)
private theorem exists_639 (hc0p : (639).Prime) (hc1p : (639) % 4 = 3) (hc2p : (639) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 639 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 639) hc0p)
private theorem exists_640 (hc0p : (640).Prime) (hc1p : (640) % 4 = 3) (hc2p : (640) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 640 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 640) hc0p)
private theorem exists_641 (hc0p : (641).Prime) (hc1p : (641) % 4 = 3) (hc2p : (641) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 641 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_642 (hc0p : (642).Prime) (hc1p : (642) % 4 = 3) (hc2p : (642) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 642 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 642) hc0p)
private theorem exists_643 (hc0p : (643).Prime) (hc1p : (643) % 4 = 3) (hc2p : (643) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 643 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_644 (hc0p : (644).Prime) (hc1p : (644) % 4 = 3) (hc2p : (644) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 644 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 644) hc0p)
private theorem exists_645 (hc0p : (645).Prime) (hc1p : (645) % 4 = 3) (hc2p : (645) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 645 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 645) hc0p)
private theorem exists_646 (hc0p : (646).Prime) (hc1p : (646) % 4 = 3) (hc2p : (646) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 646 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 646) hc0p)
private theorem exists_647 (hc0p : (647).Prime) (hc1p : (647) % 4 = 3) (hc2p : (647) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 647 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨33, 372, 242, by norm_num, by norm_num, by norm_num, by norm_num, ⟨203676, by norm_num⟩⟩
private theorem exists_648 (hc0p : (648).Prime) (hc1p : (648) % 4 = 3) (hc2p : (648) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 648 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 648) hc0p)
private theorem exists_649 (hc0p : (649).Prime) (hc1p : (649) % 4 = 3) (hc2p : (649) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 649 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 649) hc0p)
private theorem exists_650 (hc0p : (650).Prime) (hc1p : (650) % 4 = 3) (hc2p : (650) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 650 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 650) hc0p)
private theorem exists_651 (hc0p : (651).Prime) (hc1p : (651) % 4 = 3) (hc2p : (651) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 651 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 651) hc0p)
private theorem exists_652 (hc0p : (652).Prime) (hc1p : (652) % 4 = 3) (hc2p : (652) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 652 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 652) hc0p)
private theorem exists_653 (hc0p : (653).Prime) (hc1p : (653) % 4 = 3) (hc2p : (653) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 653 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_654 (hc0p : (654).Prime) (hc1p : (654) % 4 = 3) (hc2p : (654) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 654 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 654) hc0p)
private theorem exists_655 (hc0p : (655).Prime) (hc1p : (655) % 4 = 3) (hc2p : (655) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 655 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 655) hc0p)
private theorem exists_656 (hc0p : (656).Prime) (hc1p : (656) % 4 = 3) (hc2p : (656) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 656 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 656) hc0p)
private theorem exists_657 (hc0p : (657).Prime) (hc1p : (657) % 4 = 3) (hc2p : (657) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 657 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 657) hc0p)
private theorem exists_658 (hc0p : (658).Prime) (hc1p : (658) % 4 = 3) (hc2p : (658) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 658 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 658) hc0p)
private theorem exists_659 (hc0p : (659).Prime) (hc1p : (659) % 4 = 3) (hc2p : (659) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 659 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_660 (hc0p : (660).Prime) (hc1p : (660) % 4 = 3) (hc2p : (660) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 660 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 660) hc0p)
private theorem exists_661 (hc0p : (661).Prime) (hc1p : (661) % 4 = 3) (hc2p : (661) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 661 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_662 (hc0p : (662).Prime) (hc1p : (662) % 4 = 3) (hc2p : (662) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 662 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 662) hc0p)
private theorem exists_663 (hc0p : (663).Prime) (hc1p : (663) % 4 = 3) (hc2p : (663) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 663 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 663) hc0p)
private theorem exists_664 (hc0p : (664).Prime) (hc1p : (664) % 4 = 3) (hc2p : (664) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 664 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 664) hc0p)
private theorem exists_665 (hc0p : (665).Prime) (hc1p : (665) % 4 = 3) (hc2p : (665) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 665 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 665) hc0p)
private theorem exists_666 (hc0p : (666).Prime) (hc1p : (666) % 4 = 3) (hc2p : (666) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 666 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 666) hc0p)
private theorem exists_667 (hc0p : (667).Prime) (hc1p : (667) % 4 = 3) (hc2p : (667) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 667 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 667) hc0p)
private theorem exists_668 (hc0p : (668).Prime) (hc1p : (668) % 4 = 3) (hc2p : (668) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 668 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 668) hc0p)
private theorem exists_669 (hc0p : (669).Prime) (hc1p : (669) % 4 = 3) (hc2p : (669) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 669 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 669) hc0p)
private theorem exists_670 (hc0p : (670).Prime) (hc1p : (670) % 4 = 3) (hc2p : (670) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 670 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 670) hc0p)
private theorem exists_671 (hc0p : (671).Prime) (hc1p : (671) % 4 = 3) (hc2p : (671) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 671 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 671) hc0p)
private theorem exists_672 (hc0p : (672).Prime) (hc1p : (672) % 4 = 3) (hc2p : (672) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 672 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 672) hc0p)
private theorem exists_673 (hc0p : (673).Prime) (hc1p : (673) % 4 = 3) (hc2p : (673) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 673 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_674 (hc0p : (674).Prime) (hc1p : (674) % 4 = 3) (hc2p : (674) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 674 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 674) hc0p)
private theorem exists_675 (hc0p : (675).Prime) (hc1p : (675) % 4 = 3) (hc2p : (675) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 675 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 675) hc0p)
private theorem exists_676 (hc0p : (676).Prime) (hc1p : (676) % 4 = 3) (hc2p : (676) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 676 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 676) hc0p)
private theorem exists_677 (hc0p : (677).Prime) (hc1p : (677) % 4 = 3) (hc2p : (677) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 677 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_678 (hc0p : (678).Prime) (hc1p : (678) % 4 = 3) (hc2p : (678) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 678 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 678) hc0p)
private theorem exists_679 (hc0p : (679).Prime) (hc1p : (679) % 4 = 3) (hc2p : (679) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 679 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 679) hc0p)
private theorem exists_680 (hc0p : (680).Prime) (hc1p : (680) % 4 = 3) (hc2p : (680) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 680 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 680) hc0p)
private theorem exists_681 (hc0p : (681).Prime) (hc1p : (681) % 4 = 3) (hc2p : (681) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 681 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 681) hc0p)
private theorem exists_682 (hc0p : (682).Prime) (hc1p : (682) % 4 = 3) (hc2p : (682) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 682 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 682) hc0p)
private theorem exists_683 (hc0p : (683).Prime) (hc1p : (683) % 4 = 3) (hc2p : (683) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 683 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_684 (hc0p : (684).Prime) (hc1p : (684) % 4 = 3) (hc2p : (684) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 684 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 684) hc0p)
private theorem exists_685 (hc0p : (685).Prime) (hc1p : (685) % 4 = 3) (hc2p : (685) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 685 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 685) hc0p)
private theorem exists_686 (hc0p : (686).Prime) (hc1p : (686) % 4 = 3) (hc2p : (686) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 686 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 686) hc0p)
private theorem exists_687 (hc0p : (687).Prime) (hc1p : (687) % 4 = 3) (hc2p : (687) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 687 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 687) hc0p)
private theorem exists_688 (hc0p : (688).Prime) (hc1p : (688) % 4 = 3) (hc2p : (688) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 688 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 688) hc0p)
private theorem exists_689 (hc0p : (689).Prime) (hc1p : (689) % 4 = 3) (hc2p : (689) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 689 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 689) hc0p)
private theorem exists_690 (hc0p : (690).Prime) (hc1p : (690) % 4 = 3) (hc2p : (690) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 690 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 690) hc0p)
private theorem exists_691 (hc0p : (691).Prime) (hc1p : (691) % 4 = 3) (hc2p : (691) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 691 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_692 (hc0p : (692).Prime) (hc1p : (692) % 4 = 3) (hc2p : (692) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 692 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 692) hc0p)
private theorem exists_693 (hc0p : (693).Prime) (hc1p : (693) % 4 = 3) (hc2p : (693) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 693 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 693) hc0p)
private theorem exists_694 (hc0p : (694).Prime) (hc1p : (694) % 4 = 3) (hc2p : (694) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 694 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 694) hc0p)
private theorem exists_695 (hc0p : (695).Prime) (hc1p : (695) % 4 = 3) (hc2p : (695) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 695 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 695) hc0p)
private theorem exists_696 (hc0p : (696).Prime) (hc1p : (696) % 4 = 3) (hc2p : (696) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 696 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 696) hc0p)
private theorem exists_697 (hc0p : (697).Prime) (hc1p : (697) % 4 = 3) (hc2p : (697) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 697 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 697) hc0p)
private theorem exists_698 (hc0p : (698).Prime) (hc1p : (698) % 4 = 3) (hc2p : (698) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 698 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 698) hc0p)
private theorem exists_699 (hc0p : (699).Prime) (hc1p : (699) % 4 = 3) (hc2p : (699) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 699 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 699) hc0p)
private theorem exists_700 (hc0p : (700).Prime) (hc1p : (700) % 4 = 3) (hc2p : (700) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 700 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 700) hc0p)
private theorem exists_701 (hc0p : (701).Prime) (hc1p : (701) % 4 = 3) (hc2p : (701) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 701 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_702 (hc0p : (702).Prime) (hc1p : (702) % 4 = 3) (hc2p : (702) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 702 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 702) hc0p)
private theorem exists_703 (hc0p : (703).Prime) (hc1p : (703) % 4 = 3) (hc2p : (703) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 703 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 703) hc0p)
private theorem exists_704 (hc0p : (704).Prime) (hc1p : (704) % 4 = 3) (hc2p : (704) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 704 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 704) hc0p)
private theorem exists_705 (hc0p : (705).Prime) (hc1p : (705) % 4 = 3) (hc2p : (705) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 705 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 705) hc0p)
private theorem exists_706 (hc0p : (706).Prime) (hc1p : (706) % 4 = 3) (hc2p : (706) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 706 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 706) hc0p)
private theorem exists_707 (hc0p : (707).Prime) (hc1p : (707) % 4 = 3) (hc2p : (707) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 707 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 707) hc0p)
private theorem exists_708 (hc0p : (708).Prime) (hc1p : (708) % 4 = 3) (hc2p : (708) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 708 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 708) hc0p)
private theorem exists_709 (hc0p : (709).Prime) (hc1p : (709) % 4 = 3) (hc2p : (709) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 709 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_710 (hc0p : (710).Prime) (hc1p : (710) % 4 = 3) (hc2p : (710) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 710 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 710) hc0p)
private theorem exists_711 (hc0p : (711).Prime) (hc1p : (711) % 4 = 3) (hc2p : (711) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 711 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 711) hc0p)
private theorem exists_712 (hc0p : (712).Prime) (hc1p : (712) % 4 = 3) (hc2p : (712) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 712 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 712) hc0p)
private theorem exists_713 (hc0p : (713).Prime) (hc1p : (713) % 4 = 3) (hc2p : (713) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 713 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 713) hc0p)
private theorem exists_714 (hc0p : (714).Prime) (hc1p : (714) % 4 = 3) (hc2p : (714) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 714 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 714) hc0p)
private theorem exists_715 (hc0p : (715).Prime) (hc1p : (715) % 4 = 3) (hc2p : (715) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 715 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 715) hc0p)
private theorem exists_716 (hc0p : (716).Prime) (hc1p : (716) % 4 = 3) (hc2p : (716) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 716 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 716) hc0p)
private theorem exists_717 (hc0p : (717).Prime) (hc1p : (717) % 4 = 3) (hc2p : (717) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 717 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 717) hc0p)
private theorem exists_718 (hc0p : (718).Prime) (hc1p : (718) % 4 = 3) (hc2p : (718) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 718 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 718) hc0p)
private theorem exists_719 (hc0p : (719).Prime) (hc1p : (719) % 4 = 3) (hc2p : (719) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 719 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨7, 89, 623, by norm_num, by norm_num, by norm_num, by norm_num, ⟨124600, by norm_num⟩⟩
private theorem exists_720 (hc0p : (720).Prime) (hc1p : (720) % 4 = 3) (hc2p : (720) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 720 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 720) hc0p)
private theorem exists_721 (hc0p : (721).Prime) (hc1p : (721) % 4 = 3) (hc2p : (721) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 721 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 721) hc0p)
private theorem exists_722 (hc0p : (722).Prime) (hc1p : (722) % 4 = 3) (hc2p : (722) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 722 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 722) hc0p)
private theorem exists_723 (hc0p : (723).Prime) (hc1p : (723) % 4 = 3) (hc2p : (723) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 723 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 723) hc0p)
private theorem exists_724 (hc0p : (724).Prime) (hc1p : (724) % 4 = 3) (hc2p : (724) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 724 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 724) hc0p)
private theorem exists_725 (hc0p : (725).Prime) (hc1p : (725) % 4 = 3) (hc2p : (725) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 725 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 725) hc0p)
private theorem exists_726 (hc0p : (726).Prime) (hc1p : (726) % 4 = 3) (hc2p : (726) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 726 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 726) hc0p)
private theorem exists_727 (hc0p : (727).Prime) (hc1p : (727) % 4 = 3) (hc2p : (727) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 727 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨2, 667, 58, by norm_num, by norm_num, by norm_num, by norm_num, ⟨86536, by norm_num⟩⟩
private theorem exists_728 (hc0p : (728).Prime) (hc1p : (728) % 4 = 3) (hc2p : (728) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 728 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 728) hc0p)
private theorem exists_729 (hc0p : (729).Prime) (hc1p : (729) % 4 = 3) (hc2p : (729) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 729 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 729) hc0p)
private theorem exists_730 (hc0p : (730).Prime) (hc1p : (730) % 4 = 3) (hc2p : (730) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 730 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 730) hc0p)
private theorem exists_731 (hc0p : (731).Prime) (hc1p : (731) % 4 = 3) (hc2p : (731) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 731 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 731) hc0p)
private theorem exists_732 (hc0p : (732).Prime) (hc1p : (732) % 4 = 3) (hc2p : (732) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 732 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 732) hc0p)
private theorem exists_733 (hc0p : (733).Prime) (hc1p : (733) % 4 = 3) (hc2p : (733) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 733 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_734 (hc0p : (734).Prime) (hc1p : (734) % 4 = 3) (hc2p : (734) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 734 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 734) hc0p)
private theorem exists_735 (hc0p : (735).Prime) (hc1p : (735) % 4 = 3) (hc2p : (735) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 735 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 735) hc0p)
private theorem exists_736 (hc0p : (736).Prime) (hc1p : (736) % 4 = 3) (hc2p : (736) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 736 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 736) hc0p)
private theorem exists_737 (hc0p : (737).Prime) (hc1p : (737) % 4 = 3) (hc2p : (737) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 737 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 737) hc0p)
private theorem exists_738 (hc0p : (738).Prime) (hc1p : (738) % 4 = 3) (hc2p : (738) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 738 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 738) hc0p)
private theorem exists_739 (hc0p : (739).Prime) (hc1p : (739) % 4 = 3) (hc2p : (739) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 739 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_740 (hc0p : (740).Prime) (hc1p : (740) % 4 = 3) (hc2p : (740) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 740 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 740) hc0p)
private theorem exists_741 (hc0p : (741).Prime) (hc1p : (741) % 4 = 3) (hc2p : (741) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 741 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 741) hc0p)
private theorem exists_742 (hc0p : (742).Prime) (hc1p : (742) % 4 = 3) (hc2p : (742) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 742 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 742) hc0p)
private theorem exists_743 (hc0p : (743).Prime) (hc1p : (743) % 4 = 3) (hc2p : (743) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 743 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨77, 148, 518, by norm_num, by norm_num, by norm_num, by norm_num, ⟨206164, by norm_num⟩⟩
private theorem exists_744 (hc0p : (744).Prime) (hc1p : (744) % 4 = 3) (hc2p : (744) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 744 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 744) hc0p)
private theorem exists_745 (hc0p : (745).Prime) (hc1p : (745) % 4 = 3) (hc2p : (745) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 745 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 745) hc0p)
private theorem exists_746 (hc0p : (746).Prime) (hc1p : (746) % 4 = 3) (hc2p : (746) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 746 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 746) hc0p)
private theorem exists_747 (hc0p : (747).Prime) (hc1p : (747) % 4 = 3) (hc2p : (747) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 747 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 747) hc0p)
private theorem exists_748 (hc0p : (748).Prime) (hc1p : (748) % 4 = 3) (hc2p : (748) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 748 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 748) hc0p)
private theorem exists_749 (hc0p : (749).Prime) (hc1p : (749) % 4 = 3) (hc2p : (749) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 749 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 749) hc0p)
private theorem exists_750 (hc0p : (750).Prime) (hc1p : (750) % 4 = 3) (hc2p : (750) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 750 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 750) hc0p)
private theorem exists_751 (hc0p : (751).Prime) (hc1p : (751) % 4 = 3) (hc2p : (751) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 751 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨24, 579, 148, by norm_num, by norm_num, by norm_num, by norm_num, ⟨193380, by norm_num⟩⟩
private theorem exists_752 (hc0p : (752).Prime) (hc1p : (752) % 4 = 3) (hc2p : (752) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 752 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 752) hc0p)
private theorem exists_753 (hc0p : (753).Prime) (hc1p : (753) % 4 = 3) (hc2p : (753) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 753 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 753) hc0p)
private theorem exists_754 (hc0p : (754).Prime) (hc1p : (754) % 4 = 3) (hc2p : (754) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 754 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 754) hc0p)
private theorem exists_755 (hc0p : (755).Prime) (hc1p : (755) % 4 = 3) (hc2p : (755) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 755 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 755) hc0p)
private theorem exists_756 (hc0p : (756).Prime) (hc1p : (756) % 4 = 3) (hc2p : (756) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 756 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 756) hc0p)
private theorem exists_757 (hc0p : (757).Prime) (hc1p : (757) % 4 = 3) (hc2p : (757) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 757 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_758 (hc0p : (758).Prime) (hc1p : (758) % 4 = 3) (hc2p : (758) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 758 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 758) hc0p)
private theorem exists_759 (hc0p : (759).Prime) (hc1p : (759) % 4 = 3) (hc2p : (759) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 759 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 759) hc0p)
private theorem exists_760 (hc0p : (760).Prime) (hc1p : (760) % 4 = 3) (hc2p : (760) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 760 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 760) hc0p)
private theorem exists_761 (hc0p : (761).Prime) (hc1p : (761) % 4 = 3) (hc2p : (761) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 761 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_762 (hc0p : (762).Prime) (hc1p : (762) % 4 = 3) (hc2p : (762) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 762 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 762) hc0p)
private theorem exists_763 (hc0p : (763).Prime) (hc1p : (763) % 4 = 3) (hc2p : (763) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 763 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 763) hc0p)
private theorem exists_764 (hc0p : (764).Prime) (hc1p : (764) % 4 = 3) (hc2p : (764) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 764 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 764) hc0p)
private theorem exists_765 (hc0p : (765).Prime) (hc1p : (765) % 4 = 3) (hc2p : (765) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 765 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 765) hc0p)
private theorem exists_766 (hc0p : (766).Prime) (hc1p : (766) % 4 = 3) (hc2p : (766) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 766 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 766) hc0p)
private theorem exists_767 (hc0p : (767).Prime) (hc1p : (767) % 4 = 3) (hc2p : (767) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 767 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 767) hc0p)
private theorem exists_768 (hc0p : (768).Prime) (hc1p : (768) % 4 = 3) (hc2p : (768) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 768 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 768) hc0p)
private theorem exists_769 (hc0p : (769).Prime) (hc1p : (769) % 4 = 3) (hc2p : (769) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 769 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_770 (hc0p : (770).Prime) (hc1p : (770) % 4 = 3) (hc2p : (770) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 770 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 770) hc0p)
private theorem exists_771 (hc0p : (771).Prime) (hc1p : (771) % 4 = 3) (hc2p : (771) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 771 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 771) hc0p)
private theorem exists_772 (hc0p : (772).Prime) (hc1p : (772) % 4 = 3) (hc2p : (772) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 772 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 772) hc0p)
private theorem exists_773 (hc0p : (773).Prime) (hc1p : (773) % 4 = 3) (hc2p : (773) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 773 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_774 (hc0p : (774).Prime) (hc1p : (774) % 4 = 3) (hc2p : (774) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 774 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 774) hc0p)
private theorem exists_775 (hc0p : (775).Prime) (hc1p : (775) % 4 = 3) (hc2p : (775) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 775 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 775) hc0p)
private theorem exists_776 (hc0p : (776).Prime) (hc1p : (776) % 4 = 3) (hc2p : (776) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 776 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 776) hc0p)
private theorem exists_777 (hc0p : (777).Prime) (hc1p : (777) % 4 = 3) (hc2p : (777) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 777 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 777) hc0p)
private theorem exists_778 (hc0p : (778).Prime) (hc1p : (778) % 4 = 3) (hc2p : (778) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 778 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 778) hc0p)
private theorem exists_779 (hc0p : (779).Prime) (hc1p : (779) % 4 = 3) (hc2p : (779) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 779 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 779) hc0p)
private theorem exists_780 (hc0p : (780).Prime) (hc1p : (780) % 4 = 3) (hc2p : (780) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 780 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 780) hc0p)
private theorem exists_781 (hc0p : (781).Prime) (hc1p : (781) % 4 = 3) (hc2p : (781) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 781 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 781) hc0p)
private theorem exists_782 (hc0p : (782).Prime) (hc1p : (782) % 4 = 3) (hc2p : (782) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 782 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 782) hc0p)
private theorem exists_783 (hc0p : (783).Prime) (hc1p : (783) % 4 = 3) (hc2p : (783) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 783 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 783) hc0p)
private theorem exists_784 (hc0p : (784).Prime) (hc1p : (784) % 4 = 3) (hc2p : (784) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 784 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 784) hc0p)
private theorem exists_785 (hc0p : (785).Prime) (hc1p : (785) % 4 = 3) (hc2p : (785) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 785 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 785) hc0p)
private theorem exists_786 (hc0p : (786).Prime) (hc1p : (786) % 4 = 3) (hc2p : (786) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 786 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 786) hc0p)
private theorem exists_787 (hc0p : (787).Prime) (hc1p : (787) % 4 = 3) (hc2p : (787) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 787 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_788 (hc0p : (788).Prime) (hc1p : (788) % 4 = 3) (hc2p : (788) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 788 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 788) hc0p)
private theorem exists_789 (hc0p : (789).Prime) (hc1p : (789) % 4 = 3) (hc2p : (789) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 789 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 789) hc0p)
private theorem exists_790 (hc0p : (790).Prime) (hc1p : (790) % 4 = 3) (hc2p : (790) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 790 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 790) hc0p)
private theorem exists_791 (hc0p : (791).Prime) (hc1p : (791) % 4 = 3) (hc2p : (791) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 791 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 791) hc0p)
private theorem exists_792 (hc0p : (792).Prime) (hc1p : (792) % 4 = 3) (hc2p : (792) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 792 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 792) hc0p)
private theorem exists_793 (hc0p : (793).Prime) (hc1p : (793) % 4 = 3) (hc2p : (793) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 793 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 793) hc0p)
private theorem exists_794 (hc0p : (794).Prime) (hc1p : (794) % 4 = 3) (hc2p : (794) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 794 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 794) hc0p)
private theorem exists_795 (hc0p : (795).Prime) (hc1p : (795) % 4 = 3) (hc2p : (795) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 795 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 795) hc0p)
private theorem exists_796 (hc0p : (796).Prime) (hc1p : (796) % 4 = 3) (hc2p : (796) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 796 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 796) hc0p)
private theorem exists_797 (hc0p : (797).Prime) (hc1p : (797) % 4 = 3) (hc2p : (797) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 797 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_798 (hc0p : (798).Prime) (hc1p : (798) % 4 = 3) (hc2p : (798) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 798 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 798) hc0p)
private theorem exists_799 (hc0p : (799).Prime) (hc1p : (799) % 4 = 3) (hc2p : (799) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 799 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 799) hc0p)
private theorem exists_800 (hc0p : (800).Prime) (hc1p : (800) % 4 = 3) (hc2p : (800) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 800 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 800) hc0p)
private theorem exists_801 (hc0p : (801).Prime) (hc1p : (801) % 4 = 3) (hc2p : (801) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 801 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 801) hc0p)
private theorem exists_802 (hc0p : (802).Prime) (hc1p : (802) % 4 = 3) (hc2p : (802) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 802 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 802) hc0p)
private theorem exists_803 (hc0p : (803).Prime) (hc1p : (803) % 4 = 3) (hc2p : (803) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 803 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 803) hc0p)
private theorem exists_804 (hc0p : (804).Prime) (hc1p : (804) % 4 = 3) (hc2p : (804) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 804 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 804) hc0p)
private theorem exists_805 (hc0p : (805).Prime) (hc1p : (805) % 4 = 3) (hc2p : (805) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 805 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 805) hc0p)
private theorem exists_806 (hc0p : (806).Prime) (hc1p : (806) % 4 = 3) (hc2p : (806) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 806 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 806) hc0p)
private theorem exists_807 (hc0p : (807).Prime) (hc1p : (807) % 4 = 3) (hc2p : (807) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 807 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 807) hc0p)
private theorem exists_808 (hc0p : (808).Prime) (hc1p : (808) % 4 = 3) (hc2p : (808) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 808 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 808) hc0p)
private theorem exists_809 (hc0p : (809).Prime) (hc1p : (809) % 4 = 3) (hc2p : (809) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 809 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_810 (hc0p : (810).Prime) (hc1p : (810) % 4 = 3) (hc2p : (810) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 810 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 810) hc0p)
private theorem exists_811 (hc0p : (811).Prime) (hc1p : (811) % 4 = 3) (hc2p : (811) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 811 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_812 (hc0p : (812).Prime) (hc1p : (812) % 4 = 3) (hc2p : (812) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 812 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 812) hc0p)
private theorem exists_813 (hc0p : (813).Prime) (hc1p : (813) % 4 = 3) (hc2p : (813) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 813 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 813) hc0p)
private theorem exists_814 (hc0p : (814).Prime) (hc1p : (814) % 4 = 3) (hc2p : (814) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 814 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 814) hc0p)
private theorem exists_815 (hc0p : (815).Prime) (hc1p : (815) % 4 = 3) (hc2p : (815) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 815 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 815) hc0p)
private theorem exists_816 (hc0p : (816).Prime) (hc1p : (816) % 4 = 3) (hc2p : (816) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 816 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 816) hc0p)
private theorem exists_817 (hc0p : (817).Prime) (hc1p : (817) % 4 = 3) (hc2p : (817) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 817 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 817) hc0p)
private theorem exists_818 (hc0p : (818).Prime) (hc1p : (818) % 4 = 3) (hc2p : (818) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 818 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 818) hc0p)
private theorem exists_819 (hc0p : (819).Prime) (hc1p : (819) % 4 = 3) (hc2p : (819) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 819 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 819) hc0p)
private theorem exists_820 (hc0p : (820).Prime) (hc1p : (820) % 4 = 3) (hc2p : (820) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 820 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 820) hc0p)
private theorem exists_821 (hc0p : (821).Prime) (hc1p : (821) % 4 = 3) (hc2p : (821) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 821 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_822 (hc0p : (822).Prime) (hc1p : (822) % 4 = 3) (hc2p : (822) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 822 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 822) hc0p)
private theorem exists_823 (hc0p : (823).Prime) (hc1p : (823) % 4 = 3) (hc2p : (823) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 823 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨33, 789, 1, by norm_num, by norm_num, by norm_num, by norm_num, ⟨45132, by norm_num⟩⟩
private theorem exists_824 (hc0p : (824).Prime) (hc1p : (824) % 4 = 3) (hc2p : (824) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 824 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 824) hc0p)
private theorem exists_825 (hc0p : (825).Prime) (hc1p : (825) % 4 = 3) (hc2p : (825) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 825 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 825) hc0p)
private theorem exists_826 (hc0p : (826).Prime) (hc1p : (826) % 4 = 3) (hc2p : (826) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 826 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 826) hc0p)
private theorem exists_827 (hc0p : (827).Prime) (hc1p : (827) % 4 = 3) (hc2p : (827) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 827 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_828 (hc0p : (828).Prime) (hc1p : (828) % 4 = 3) (hc2p : (828) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 828 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 828) hc0p)
private theorem exists_829 (hc0p : (829).Prime) (hc1p : (829) % 4 = 3) (hc2p : (829) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 829 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_830 (hc0p : (830).Prime) (hc1p : (830) % 4 = 3) (hc2p : (830) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 830 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 830) hc0p)
private theorem exists_831 (hc0p : (831).Prime) (hc1p : (831) % 4 = 3) (hc2p : (831) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 831 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 831) hc0p)
private theorem exists_832 (hc0p : (832).Prime) (hc1p : (832) % 4 = 3) (hc2p : (832) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 832 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 832) hc0p)
private theorem exists_833 (hc0p : (833).Prime) (hc1p : (833) % 4 = 3) (hc2p : (833) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 833 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 833) hc0p)
private theorem exists_834 (hc0p : (834).Prime) (hc1p : (834) % 4 = 3) (hc2p : (834) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 834 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 834) hc0p)
private theorem exists_835 (hc0p : (835).Prime) (hc1p : (835) % 4 = 3) (hc2p : (835) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 835 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 835) hc0p)
private theorem exists_836 (hc0p : (836).Prime) (hc1p : (836) % 4 = 3) (hc2p : (836) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 836 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 836) hc0p)
private theorem exists_837 (hc0p : (837).Prime) (hc1p : (837) % 4 = 3) (hc2p : (837) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 837 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 837) hc0p)
private theorem exists_838 (hc0p : (838).Prime) (hc1p : (838) % 4 = 3) (hc2p : (838) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 838 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 838) hc0p)
private theorem exists_839 (hc0p : (839).Prime) (hc1p : (839) % 4 = 3) (hc2p : (839) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 839 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨9, 828, 2, by norm_num, by norm_num, by norm_num, by norm_num, ⟨13428, by norm_num⟩⟩
private theorem exists_840 (hc0p : (840).Prime) (hc1p : (840) % 4 = 3) (hc2p : (840) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 840 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 840) hc0p)
private theorem exists_841 (hc0p : (841).Prime) (hc1p : (841) % 4 = 3) (hc2p : (841) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 841 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 841) hc0p)
private theorem exists_842 (hc0p : (842).Prime) (hc1p : (842) % 4 = 3) (hc2p : (842) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 842 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 842) hc0p)
private theorem exists_843 (hc0p : (843).Prime) (hc1p : (843) % 4 = 3) (hc2p : (843) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 843 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 843) hc0p)
private theorem exists_844 (hc0p : (844).Prime) (hc1p : (844) % 4 = 3) (hc2p : (844) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 844 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 844) hc0p)
private theorem exists_845 (hc0p : (845).Prime) (hc1p : (845) % 4 = 3) (hc2p : (845) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 845 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 845) hc0p)
private theorem exists_846 (hc0p : (846).Prime) (hc1p : (846) % 4 = 3) (hc2p : (846) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 846 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 846) hc0p)
private theorem exists_847 (hc0p : (847).Prime) (hc1p : (847) % 4 = 3) (hc2p : (847) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 847 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 847) hc0p)
private theorem exists_848 (hc0p : (848).Prime) (hc1p : (848) % 4 = 3) (hc2p : (848) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 848 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 848) hc0p)
private theorem exists_849 (hc0p : (849).Prime) (hc1p : (849) % 4 = 3) (hc2p : (849) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 849 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 849) hc0p)
private theorem exists_850 (hc0p : (850).Prime) (hc1p : (850) % 4 = 3) (hc2p : (850) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 850 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 850) hc0p)
private theorem exists_851 (hc0p : (851).Prime) (hc1p : (851) % 4 = 3) (hc2p : (851) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 851 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 851) hc0p)
private theorem exists_852 (hc0p : (852).Prime) (hc1p : (852) % 4 = 3) (hc2p : (852) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 852 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 852) hc0p)
private theorem exists_853 (hc0p : (853).Prime) (hc1p : (853) % 4 = 3) (hc2p : (853) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 853 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_854 (hc0p : (854).Prime) (hc1p : (854) % 4 = 3) (hc2p : (854) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 854 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 854) hc0p)
private theorem exists_855 (hc0p : (855).Prime) (hc1p : (855) % 4 = 3) (hc2p : (855) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 855 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 855) hc0p)
private theorem exists_856 (hc0p : (856).Prime) (hc1p : (856) % 4 = 3) (hc2p : (856) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 856 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 856) hc0p)
private theorem exists_857 (hc0p : (857).Prime) (hc1p : (857) % 4 = 3) (hc2p : (857) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 857 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_858 (hc0p : (858).Prime) (hc1p : (858) % 4 = 3) (hc2p : (858) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 858 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 858) hc0p)
private theorem exists_859 (hc0p : (859).Prime) (hc1p : (859) % 4 = 3) (hc2p : (859) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 859 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_860 (hc0p : (860).Prime) (hc1p : (860) % 4 = 3) (hc2p : (860) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 860 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 860) hc0p)
private theorem exists_861 (hc0p : (861).Prime) (hc1p : (861) % 4 = 3) (hc2p : (861) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 861 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 861) hc0p)
private theorem exists_862 (hc0p : (862).Prime) (hc1p : (862) % 4 = 3) (hc2p : (862) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 862 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 862) hc0p)
private theorem exists_863 (hc0p : (863).Prime) (hc1p : (863) % 4 = 3) (hc2p : (863) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 863 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨29, 556, 278, by norm_num, by norm_num, by norm_num, by norm_num, ⟨347500, by norm_num⟩⟩
private theorem exists_864 (hc0p : (864).Prime) (hc1p : (864) % 4 = 3) (hc2p : (864) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 864 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 864) hc0p)
private theorem exists_865 (hc0p : (865).Prime) (hc1p : (865) % 4 = 3) (hc2p : (865) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 865 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 865) hc0p)
private theorem exists_866 (hc0p : (866).Prime) (hc1p : (866) % 4 = 3) (hc2p : (866) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 866 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 866) hc0p)
private theorem exists_867 (hc0p : (867).Prime) (hc1p : (867) % 4 = 3) (hc2p : (867) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 867 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 867) hc0p)
private theorem exists_868 (hc0p : (868).Prime) (hc1p : (868) % 4 = 3) (hc2p : (868) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 868 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 868) hc0p)
private theorem exists_869 (hc0p : (869).Prime) (hc1p : (869) % 4 = 3) (hc2p : (869) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 869 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 869) hc0p)
private theorem exists_870 (hc0p : (870).Prime) (hc1p : (870) % 4 = 3) (hc2p : (870) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 870 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 870) hc0p)
private theorem exists_871 (hc0p : (871).Prime) (hc1p : (871) % 4 = 3) (hc2p : (871) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 871 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 871) hc0p)
private theorem exists_872 (hc0p : (872).Prime) (hc1p : (872) % 4 = 3) (hc2p : (872) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 872 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 872) hc0p)
private theorem exists_873 (hc0p : (873).Prime) (hc1p : (873) % 4 = 3) (hc2p : (873) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 873 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 873) hc0p)
private theorem exists_874 (hc0p : (874).Prime) (hc1p : (874) % 4 = 3) (hc2p : (874) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 874 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 874) hc0p)
private theorem exists_875 (hc0p : (875).Prime) (hc1p : (875) % 4 = 3) (hc2p : (875) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 875 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 875) hc0p)
private theorem exists_876 (hc0p : (876).Prime) (hc1p : (876) % 4 = 3) (hc2p : (876) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 876 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 876) hc0p)
private theorem exists_877 (hc0p : (877).Prime) (hc1p : (877) % 4 = 3) (hc2p : (877) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 877 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_878 (hc0p : (878).Prime) (hc1p : (878) % 4 = 3) (hc2p : (878) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 878 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 878) hc0p)
private theorem exists_879 (hc0p : (879).Prime) (hc1p : (879) % 4 = 3) (hc2p : (879) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 879 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 879) hc0p)
private theorem exists_880 (hc0p : (880).Prime) (hc1p : (880) % 4 = 3) (hc2p : (880) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 880 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 880) hc0p)
private theorem exists_881 (hc0p : (881).Prime) (hc1p : (881) % 4 = 3) (hc2p : (881) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 881 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_882 (hc0p : (882).Prime) (hc1p : (882) % 4 = 3) (hc2p : (882) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 882 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 882) hc0p)
private theorem exists_883 (hc0p : (883).Prime) (hc1p : (883) % 4 = 3) (hc2p : (883) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 883 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_884 (hc0p : (884).Prime) (hc1p : (884) % 4 = 3) (hc2p : (884) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 884 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 884) hc0p)
private theorem exists_885 (hc0p : (885).Prime) (hc1p : (885) % 4 = 3) (hc2p : (885) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 885 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 885) hc0p)
private theorem exists_886 (hc0p : (886).Prime) (hc1p : (886) % 4 = 3) (hc2p : (886) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 886 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 886) hc0p)
private theorem exists_887 (hc0p : (887).Prime) (hc1p : (887) % 4 = 3) (hc2p : (887) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 887 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨33, 183, 671, by norm_num, by norm_num, by norm_num, by norm_num, ⟨281820, by norm_num⟩⟩
private theorem exists_888 (hc0p : (888).Prime) (hc1p : (888) % 4 = 3) (hc2p : (888) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 888 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 888) hc0p)
private theorem exists_889 (hc0p : (889).Prime) (hc1p : (889) % 4 = 3) (hc2p : (889) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 889 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 889) hc0p)
private theorem exists_890 (hc0p : (890).Prime) (hc1p : (890) % 4 = 3) (hc2p : (890) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 890 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 890) hc0p)
private theorem exists_891 (hc0p : (891).Prime) (hc1p : (891) % 4 = 3) (hc2p : (891) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 891 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 891) hc0p)
private theorem exists_892 (hc0p : (892).Prime) (hc1p : (892) % 4 = 3) (hc2p : (892) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 892 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 892) hc0p)
private theorem exists_893 (hc0p : (893).Prime) (hc1p : (893) % 4 = 3) (hc2p : (893) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 893 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 893) hc0p)
private theorem exists_894 (hc0p : (894).Prime) (hc1p : (894) % 4 = 3) (hc2p : (894) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 894 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 894) hc0p)
private theorem exists_895 (hc0p : (895).Prime) (hc1p : (895) % 4 = 3) (hc2p : (895) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 895 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 895) hc0p)
private theorem exists_896 (hc0p : (896).Prime) (hc1p : (896) % 4 = 3) (hc2p : (896) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 896 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 896) hc0p)
private theorem exists_897 (hc0p : (897).Prime) (hc1p : (897) % 4 = 3) (hc2p : (897) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 897 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 897) hc0p)
private theorem exists_898 (hc0p : (898).Prime) (hc1p : (898) % 4 = 3) (hc2p : (898) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 898 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 898) hc0p)
private theorem exists_899 (hc0p : (899).Prime) (hc1p : (899) % 4 = 3) (hc2p : (899) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 899 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 899) hc0p)
private theorem exists_900 (hc0p : (900).Prime) (hc1p : (900) % 4 = 3) (hc2p : (900) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 900 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 900) hc0p)
private theorem exists_901 (hc0p : (901).Prime) (hc1p : (901) % 4 = 3) (hc2p : (901) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 901 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 901) hc0p)
private theorem exists_902 (hc0p : (902).Prime) (hc1p : (902) % 4 = 3) (hc2p : (902) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 902 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 902) hc0p)
private theorem exists_903 (hc0p : (903).Prime) (hc1p : (903) % 4 = 3) (hc2p : (903) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 903 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 903) hc0p)
private theorem exists_904 (hc0p : (904).Prime) (hc1p : (904) % 4 = 3) (hc2p : (904) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 904 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 904) hc0p)
private theorem exists_905 (hc0p : (905).Prime) (hc1p : (905) % 4 = 3) (hc2p : (905) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 905 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 905) hc0p)
private theorem exists_906 (hc0p : (906).Prime) (hc1p : (906) % 4 = 3) (hc2p : (906) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 906 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 906) hc0p)
private theorem exists_907 (hc0p : (907).Prime) (hc1p : (907) % 4 = 3) (hc2p : (907) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 907 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_908 (hc0p : (908).Prime) (hc1p : (908) % 4 = 3) (hc2p : (908) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 908 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 908) hc0p)
private theorem exists_909 (hc0p : (909).Prime) (hc1p : (909) % 4 = 3) (hc2p : (909) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 909 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 909) hc0p)
private theorem exists_910 (hc0p : (910).Prime) (hc1p : (910) % 4 = 3) (hc2p : (910) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 910 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 910) hc0p)
private theorem exists_911 (hc0p : (911).Prime) (hc1p : (911) % 4 = 3) (hc2p : (911) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 911 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨26, 118, 767, by norm_num, by norm_num, by norm_num, by norm_num, ⟨210158, by norm_num⟩⟩
private theorem exists_912 (hc0p : (912).Prime) (hc1p : (912) % 4 = 3) (hc2p : (912) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 912 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 912) hc0p)
private theorem exists_913 (hc0p : (913).Prime) (hc1p : (913) % 4 = 3) (hc2p : (913) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 913 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 913) hc0p)
private theorem exists_914 (hc0p : (914).Prime) (hc1p : (914) % 4 = 3) (hc2p : (914) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 914 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 914) hc0p)
private theorem exists_915 (hc0p : (915).Prime) (hc1p : (915) % 4 = 3) (hc2p : (915) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 915 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 915) hc0p)
private theorem exists_916 (hc0p : (916).Prime) (hc1p : (916) % 4 = 3) (hc2p : (916) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 916 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 916) hc0p)
private theorem exists_917 (hc0p : (917).Prime) (hc1p : (917) % 4 = 3) (hc2p : (917) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 917 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 917) hc0p)
private theorem exists_918 (hc0p : (918).Prime) (hc1p : (918) % 4 = 3) (hc2p : (918) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 918 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 918) hc0p)
private theorem exists_919 (hc0p : (919).Prime) (hc1p : (919) % 4 = 3) (hc2p : (919) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 919 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨58, 58, 803, by norm_num, by norm_num, by norm_num, by norm_num, ⟨168026, by norm_num⟩⟩
private theorem exists_920 (hc0p : (920).Prime) (hc1p : (920) % 4 = 3) (hc2p : (920) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 920 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 920) hc0p)
private theorem exists_921 (hc0p : (921).Prime) (hc1p : (921) % 4 = 3) (hc2p : (921) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 921 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 921) hc0p)
private theorem exists_922 (hc0p : (922).Prime) (hc1p : (922) % 4 = 3) (hc2p : (922) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 922 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 922) hc0p)
private theorem exists_923 (hc0p : (923).Prime) (hc1p : (923) % 4 = 3) (hc2p : (923) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 923 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 923) hc0p)
private theorem exists_924 (hc0p : (924).Prime) (hc1p : (924) % 4 = 3) (hc2p : (924) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 924 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 924) hc0p)
private theorem exists_925 (hc0p : (925).Prime) (hc1p : (925) % 4 = 3) (hc2p : (925) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 925 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 925) hc0p)
private theorem exists_926 (hc0p : (926).Prime) (hc1p : (926) % 4 = 3) (hc2p : (926) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 926 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 926) hc0p)
private theorem exists_927 (hc0p : (927).Prime) (hc1p : (927) % 4 = 3) (hc2p : (927) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 927 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 927) hc0p)
private theorem exists_928 (hc0p : (928).Prime) (hc1p : (928) % 4 = 3) (hc2p : (928) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 928 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 928) hc0p)
private theorem exists_929 (hc0p : (929).Prime) (hc1p : (929) % 4 = 3) (hc2p : (929) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 929 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_930 (hc0p : (930).Prime) (hc1p : (930) % 4 = 3) (hc2p : (930) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 930 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 930) hc0p)
private theorem exists_931 (hc0p : (931).Prime) (hc1p : (931) % 4 = 3) (hc2p : (931) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 931 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 931) hc0p)
private theorem exists_932 (hc0p : (932).Prime) (hc1p : (932) % 4 = 3) (hc2p : (932) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 932 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 932) hc0p)
private theorem exists_933 (hc0p : (933).Prime) (hc1p : (933) % 4 = 3) (hc2p : (933) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 933 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 933) hc0p)
private theorem exists_934 (hc0p : (934).Prime) (hc1p : (934) % 4 = 3) (hc2p : (934) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 934 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 934) hc0p)
private theorem exists_935 (hc0p : (935).Prime) (hc1p : (935) % 4 = 3) (hc2p : (935) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 935 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 935) hc0p)
private theorem exists_936 (hc0p : (936).Prime) (hc1p : (936) % 4 = 3) (hc2p : (936) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 936 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 936) hc0p)
private theorem exists_937 (hc0p : (937).Prime) (hc1p : (937) % 4 = 3) (hc2p : (937) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 937 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_938 (hc0p : (938).Prime) (hc1p : (938) % 4 = 3) (hc2p : (938) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 938 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 938) hc0p)
private theorem exists_939 (hc0p : (939).Prime) (hc1p : (939) % 4 = 3) (hc2p : (939) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 939 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 939) hc0p)
private theorem exists_940 (hc0p : (940).Prime) (hc1p : (940) % 4 = 3) (hc2p : (940) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 940 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 940) hc0p)
private theorem exists_941 (hc0p : (941).Prime) (hc1p : (941) % 4 = 3) (hc2p : (941) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 941 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_942 (hc0p : (942).Prime) (hc1p : (942) % 4 = 3) (hc2p : (942) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 942 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 942) hc0p)
private theorem exists_943 (hc0p : (943).Prime) (hc1p : (943) % 4 = 3) (hc2p : (943) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 943 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 943) hc0p)
private theorem exists_944 (hc0p : (944).Prime) (hc1p : (944) % 4 = 3) (hc2p : (944) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 944 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 944) hc0p)
private theorem exists_945 (hc0p : (945).Prime) (hc1p : (945) % 4 = 3) (hc2p : (945) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 945 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 945) hc0p)
private theorem exists_946 (hc0p : (946).Prime) (hc1p : (946) % 4 = 3) (hc2p : (946) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 946 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 946) hc0p)
private theorem exists_947 (hc0p : (947).Prime) (hc1p : (947) % 4 = 3) (hc2p : (947) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 947 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_948 (hc0p : (948).Prime) (hc1p : (948) % 4 = 3) (hc2p : (948) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 948 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 948) hc0p)
private theorem exists_949 (hc0p : (949).Prime) (hc1p : (949) % 4 = 3) (hc2p : (949) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 949 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 949) hc0p)
private theorem exists_950 (hc0p : (950).Prime) (hc1p : (950) % 4 = 3) (hc2p : (950) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 950 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 950) hc0p)
private theorem exists_951 (hc0p : (951).Prime) (hc1p : (951) % 4 = 3) (hc2p : (951) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 951 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 951) hc0p)
private theorem exists_952 (hc0p : (952).Prime) (hc1p : (952) % 4 = 3) (hc2p : (952) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 952 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 952) hc0p)
private theorem exists_953 (hc0p : (953).Prime) (hc1p : (953) % 4 = 3) (hc2p : (953) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 953 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_954 (hc0p : (954).Prime) (hc1p : (954) % 4 = 3) (hc2p : (954) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 954 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 954) hc0p)
private theorem exists_955 (hc0p : (955).Prime) (hc1p : (955) % 4 = 3) (hc2p : (955) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 955 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 955) hc0p)
private theorem exists_956 (hc0p : (956).Prime) (hc1p : (956) % 4 = 3) (hc2p : (956) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 956 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 956) hc0p)
private theorem exists_957 (hc0p : (957).Prime) (hc1p : (957) % 4 = 3) (hc2p : (957) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 957 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 957) hc0p)
private theorem exists_958 (hc0p : (958).Prime) (hc1p : (958) % 4 = 3) (hc2p : (958) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 958 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 958) hc0p)
private theorem exists_959 (hc0p : (959).Prime) (hc1p : (959) % 4 = 3) (hc2p : (959) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 959 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 959) hc0p)
private theorem exists_960 (hc0p : (960).Prime) (hc1p : (960) % 4 = 3) (hc2p : (960) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 960 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 960) hc0p)
private theorem exists_961 (hc0p : (961).Prime) (hc1p : (961) % 4 = 3) (hc2p : (961) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 961 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 961) hc0p)
private theorem exists_962 (hc0p : (962).Prime) (hc1p : (962) % 4 = 3) (hc2p : (962) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 962 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 962) hc0p)
private theorem exists_963 (hc0p : (963).Prime) (hc1p : (963) % 4 = 3) (hc2p : (963) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 963 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 963) hc0p)
private theorem exists_964 (hc0p : (964).Prime) (hc1p : (964) % 4 = 3) (hc2p : (964) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 964 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 964) hc0p)
private theorem exists_965 (hc0p : (965).Prime) (hc1p : (965) % 4 = 3) (hc2p : (965) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 965 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 965) hc0p)
private theorem exists_966 (hc0p : (966).Prime) (hc1p : (966) % 4 = 3) (hc2p : (966) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 966 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 966) hc0p)
private theorem exists_967 (hc0p : (967).Prime) (hc1p : (967) % 4 = 3) (hc2p : (967) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 967 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨76, 869, 22, by norm_num, by norm_num, by norm_num, by norm_num, ⟨122210, by norm_num⟩⟩
private theorem exists_968 (hc0p : (968).Prime) (hc1p : (968) % 4 = 3) (hc2p : (968) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 968 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 968) hc0p)
private theorem exists_969 (hc0p : (969).Prime) (hc1p : (969) % 4 = 3) (hc2p : (969) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 969 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 969) hc0p)
private theorem exists_970 (hc0p : (970).Prime) (hc1p : (970) % 4 = 3) (hc2p : (970) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 970 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 970) hc0p)
private theorem exists_971 (hc0p : (971).Prime) (hc1p : (971) % 4 = 3) (hc2p : (971) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 971 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_972 (hc0p : (972).Prime) (hc1p : (972) % 4 = 3) (hc2p : (972) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 972 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 972) hc0p)
private theorem exists_973 (hc0p : (973).Prime) (hc1p : (973) % 4 = 3) (hc2p : (973) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 973 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 973) hc0p)
private theorem exists_974 (hc0p : (974).Prime) (hc1p : (974) % 4 = 3) (hc2p : (974) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 974 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 974) hc0p)
private theorem exists_975 (hc0p : (975).Prime) (hc1p : (975) % 4 = 3) (hc2p : (975) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 975 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 975) hc0p)
private theorem exists_976 (hc0p : (976).Prime) (hc1p : (976) % 4 = 3) (hc2p : (976) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 976 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 976) hc0p)
private theorem exists_977 (hc0p : (977).Prime) (hc1p : (977) % 4 = 3) (hc2p : (977) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 977 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_978 (hc0p : (978).Prime) (hc1p : (978) % 4 = 3) (hc2p : (978) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 978 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 978) hc0p)
private theorem exists_979 (hc0p : (979).Prime) (hc1p : (979) % 4 = 3) (hc2p : (979) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 979 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 979) hc0p)
private theorem exists_980 (hc0p : (980).Prime) (hc1p : (980) % 4 = 3) (hc2p : (980) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 980 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 980) hc0p)
private theorem exists_981 (hc0p : (981).Prime) (hc1p : (981) % 4 = 3) (hc2p : (981) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 981 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 981) hc0p)
private theorem exists_982 (hc0p : (982).Prime) (hc1p : (982) % 4 = 3) (hc2p : (982) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 982 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 982) hc0p)
private theorem exists_983 (hc0p : (983).Prime) (hc1p : (983) % 4 = 3) (hc2p : (983) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 983 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨26, 203, 754, by norm_num, by norm_num, by norm_num, by norm_num, ⟨346840, by norm_num⟩⟩
private theorem exists_984 (hc0p : (984).Prime) (hc1p : (984) % 4 = 3) (hc2p : (984) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 984 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 984) hc0p)
private theorem exists_985 (hc0p : (985).Prime) (hc1p : (985) % 4 = 3) (hc2p : (985) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 985 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 985) hc0p)
private theorem exists_986 (hc0p : (986).Prime) (hc1p : (986) % 4 = 3) (hc2p : (986) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 986 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 986) hc0p)
private theorem exists_987 (hc0p : (987).Prime) (hc1p : (987) % 4 = 3) (hc2p : (987) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 987 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 987) hc0p)
private theorem exists_988 (hc0p : (988).Prime) (hc1p : (988) % 4 = 3) (hc2p : (988) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 988 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 988) hc0p)
private theorem exists_989 (hc0p : (989).Prime) (hc1p : (989) % 4 = 3) (hc2p : (989) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 989 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 989) hc0p)
private theorem exists_990 (hc0p : (990).Prime) (hc1p : (990) % 4 = 3) (hc2p : (990) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 990 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 990) hc0p)
private theorem exists_991 (hc0p : (991).Prime) (hc1p : (991) % 4 = 3) (hc2p : (991) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 991 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨158, 322, 511, by norm_num, by norm_num, by norm_num, by norm_num, ⟨441910, by norm_num⟩⟩
private theorem exists_992 (hc0p : (992).Prime) (hc1p : (992) % 4 = 3) (hc2p : (992) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 992 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 992) hc0p)
private theorem exists_993 (hc0p : (993).Prime) (hc1p : (993) % 4 = 3) (hc2p : (993) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 993 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 993) hc0p)
private theorem exists_994 (hc0p : (994).Prime) (hc1p : (994) % 4 = 3) (hc2p : (994) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 994 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 994) hc0p)
private theorem exists_995 (hc0p : (995).Prime) (hc1p : (995) % 4 = 3) (hc2p : (995) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 995 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 995) hc0p)
private theorem exists_996 (hc0p : (996).Prime) (hc1p : (996) % 4 = 3) (hc2p : (996) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 996 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 996) hc0p)
private theorem exists_997 (hc0p : (997).Prime) (hc1p : (997) % 4 = 3) (hc2p : (997) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 997 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_998 (hc0p : (998).Prime) (hc1p : (998) % 4 = 3) (hc2p : (998) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 998 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 998) hc0p)
private theorem exists_999 (hc0p : (999).Prime) (hc1p : (999) % 4 = 3) (hc2p : (999) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 999 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 999) hc0p)
private theorem exists_1000 (hc0p : (1000).Prime) (hc1p : (1000) % 4 = 3) (hc2p : (1000) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1000 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1000) hc0p)
private theorem exists_1001 (hc0p : (1001).Prime) (hc1p : (1001) % 4 = 3) (hc2p : (1001) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1001 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1001) hc0p)
private theorem exists_1002 (hc0p : (1002).Prime) (hc1p : (1002) % 4 = 3) (hc2p : (1002) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1002 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1002) hc0p)
private theorem exists_1003 (hc0p : (1003).Prime) (hc1p : (1003) % 4 = 3) (hc2p : (1003) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1003 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1003) hc0p)
private theorem exists_1004 (hc0p : (1004).Prime) (hc1p : (1004) % 4 = 3) (hc2p : (1004) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1004 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1004) hc0p)
private theorem exists_1005 (hc0p : (1005).Prime) (hc1p : (1005) % 4 = 3) (hc2p : (1005) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1005 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1005) hc0p)
private theorem exists_1006 (hc0p : (1006).Prime) (hc1p : (1006) % 4 = 3) (hc2p : (1006) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1006 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1006) hc0p)
private theorem exists_1007 (hc0p : (1007).Prime) (hc1p : (1007) % 4 = 3) (hc2p : (1007) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1007 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1007) hc0p)
private theorem exists_1008 (hc0p : (1008).Prime) (hc1p : (1008) % 4 = 3) (hc2p : (1008) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1008 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1008) hc0p)
private theorem exists_1009 (hc0p : (1009).Prime) (hc1p : (1009) % 4 = 3) (hc2p : (1009) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1009 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1010 (hc0p : (1010).Prime) (hc1p : (1010) % 4 = 3) (hc2p : (1010) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1010 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1010) hc0p)
private theorem exists_1011 (hc0p : (1011).Prime) (hc1p : (1011) % 4 = 3) (hc2p : (1011) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1011 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1011) hc0p)
private theorem exists_1012 (hc0p : (1012).Prime) (hc1p : (1012) % 4 = 3) (hc2p : (1012) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1012 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1012) hc0p)
private theorem exists_1013 (hc0p : (1013).Prime) (hc1p : (1013) % 4 = 3) (hc2p : (1013) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1013 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1014 (hc0p : (1014).Prime) (hc1p : (1014) % 4 = 3) (hc2p : (1014) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1014 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1014) hc0p)
private theorem exists_1015 (hc0p : (1015).Prime) (hc1p : (1015) % 4 = 3) (hc2p : (1015) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1015 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1015) hc0p)
private theorem exists_1016 (hc0p : (1016).Prime) (hc1p : (1016) % 4 = 3) (hc2p : (1016) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1016 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1016) hc0p)
private theorem exists_1017 (hc0p : (1017).Prime) (hc1p : (1017) % 4 = 3) (hc2p : (1017) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1017 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1017) hc0p)
private theorem exists_1018 (hc0p : (1018).Prime) (hc1p : (1018) % 4 = 3) (hc2p : (1018) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1018 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1018) hc0p)
private theorem exists_1019 (hc0p : (1019).Prime) (hc1p : (1019) % 4 = 3) (hc2p : (1019) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1019 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1020 (hc0p : (1020).Prime) (hc1p : (1020) % 4 = 3) (hc2p : (1020) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1020 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1020) hc0p)
private theorem exists_1021 (hc0p : (1021).Prime) (hc1p : (1021) % 4 = 3) (hc2p : (1021) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1021 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1022 (hc0p : (1022).Prime) (hc1p : (1022) % 4 = 3) (hc2p : (1022) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1022 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1022) hc0p)
private theorem exists_1023 (hc0p : (1023).Prime) (hc1p : (1023) % 4 = 3) (hc2p : (1023) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1023 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1023) hc0p)
private theorem exists_1024 (hc0p : (1024).Prime) (hc1p : (1024) % 4 = 3) (hc2p : (1024) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1024 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1024) hc0p)
private theorem exists_1025 (hc0p : (1025).Prime) (hc1p : (1025) % 4 = 3) (hc2p : (1025) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1025 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1025) hc0p)
private theorem exists_1026 (hc0p : (1026).Prime) (hc1p : (1026) % 4 = 3) (hc2p : (1026) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1026 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1026) hc0p)
private theorem exists_1027 (hc0p : (1027).Prime) (hc1p : (1027) % 4 = 3) (hc2p : (1027) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1027 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1027) hc0p)
private theorem exists_1028 (hc0p : (1028).Prime) (hc1p : (1028) % 4 = 3) (hc2p : (1028) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1028 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1028) hc0p)
private theorem exists_1029 (hc0p : (1029).Prime) (hc1p : (1029) % 4 = 3) (hc2p : (1029) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1029 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1029) hc0p)
private theorem exists_1030 (hc0p : (1030).Prime) (hc1p : (1030) % 4 = 3) (hc2p : (1030) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1030 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1030) hc0p)
private theorem exists_1031 (hc0p : (1031).Prime) (hc1p : (1031) % 4 = 3) (hc2p : (1031) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1031 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨38, 662, 331, by norm_num, by norm_num, by norm_num, by norm_num, ⟨493190, by norm_num⟩⟩
private theorem exists_1032 (hc0p : (1032).Prime) (hc1p : (1032) % 4 = 3) (hc2p : (1032) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1032 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1032) hc0p)
private theorem exists_1033 (hc0p : (1033).Prime) (hc1p : (1033) % 4 = 3) (hc2p : (1033) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1033 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1034 (hc0p : (1034).Prime) (hc1p : (1034) % 4 = 3) (hc2p : (1034) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1034 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1034) hc0p)
private theorem exists_1035 (hc0p : (1035).Prime) (hc1p : (1035) % 4 = 3) (hc2p : (1035) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1035 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1035) hc0p)
private theorem exists_1036 (hc0p : (1036).Prime) (hc1p : (1036) % 4 = 3) (hc2p : (1036) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1036 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1036) hc0p)
private theorem exists_1037 (hc0p : (1037).Prime) (hc1p : (1037) % 4 = 3) (hc2p : (1037) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1037 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1037) hc0p)
private theorem exists_1038 (hc0p : (1038).Prime) (hc1p : (1038) % 4 = 3) (hc2p : (1038) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1038 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1038) hc0p)
private theorem exists_1039 (hc0p : (1039).Prime) (hc1p : (1039) % 4 = 3) (hc2p : (1039) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1039 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨32, 991, 16, by norm_num, by norm_num, by norm_num, by norm_num, ⟨65392, by norm_num⟩⟩
private theorem exists_1040 (hc0p : (1040).Prime) (hc1p : (1040) % 4 = 3) (hc2p : (1040) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1040 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1040) hc0p)
private theorem exists_1041 (hc0p : (1041).Prime) (hc1p : (1041) % 4 = 3) (hc2p : (1041) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1041 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1041) hc0p)
private theorem exists_1042 (hc0p : (1042).Prime) (hc1p : (1042) % 4 = 3) (hc2p : (1042) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1042 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1042) hc0p)
private theorem exists_1043 (hc0p : (1043).Prime) (hc1p : (1043) % 4 = 3) (hc2p : (1043) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1043 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1043) hc0p)
private theorem exists_1044 (hc0p : (1044).Prime) (hc1p : (1044) % 4 = 3) (hc2p : (1044) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1044 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1044) hc0p)
private theorem exists_1045 (hc0p : (1045).Prime) (hc1p : (1045) % 4 = 3) (hc2p : (1045) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1045 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1045) hc0p)
private theorem exists_1046 (hc0p : (1046).Prime) (hc1p : (1046) % 4 = 3) (hc2p : (1046) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1046 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1046) hc0p)
private theorem exists_1047 (hc0p : (1047).Prime) (hc1p : (1047) % 4 = 3) (hc2p : (1047) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1047 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1047) hc0p)
private theorem exists_1048 (hc0p : (1048).Prime) (hc1p : (1048) % 4 = 3) (hc2p : (1048) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1048 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1048) hc0p)
private theorem exists_1049 (hc0p : (1049).Prime) (hc1p : (1049) % 4 = 3) (hc2p : (1049) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1049 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1050 (hc0p : (1050).Prime) (hc1p : (1050) % 4 = 3) (hc2p : (1050) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1050 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1050) hc0p)
private theorem exists_1051 (hc0p : (1051).Prime) (hc1p : (1051) % 4 = 3) (hc2p : (1051) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1051 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1052 (hc0p : (1052).Prime) (hc1p : (1052) % 4 = 3) (hc2p : (1052) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1052 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1052) hc0p)
private theorem exists_1053 (hc0p : (1053).Prime) (hc1p : (1053) % 4 = 3) (hc2p : (1053) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1053 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1053) hc0p)
private theorem exists_1054 (hc0p : (1054).Prime) (hc1p : (1054) % 4 = 3) (hc2p : (1054) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1054 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1054) hc0p)
private theorem exists_1055 (hc0p : (1055).Prime) (hc1p : (1055) % 4 = 3) (hc2p : (1055) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1055 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1055) hc0p)
private theorem exists_1056 (hc0p : (1056).Prime) (hc1p : (1056) % 4 = 3) (hc2p : (1056) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1056 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1056) hc0p)
private theorem exists_1057 (hc0p : (1057).Prime) (hc1p : (1057) % 4 = 3) (hc2p : (1057) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1057 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1057) hc0p)
private theorem exists_1058 (hc0p : (1058).Prime) (hc1p : (1058) % 4 = 3) (hc2p : (1058) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1058 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1058) hc0p)
private theorem exists_1059 (hc0p : (1059).Prime) (hc1p : (1059) % 4 = 3) (hc2p : (1059) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1059 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1059) hc0p)
private theorem exists_1060 (hc0p : (1060).Prime) (hc1p : (1060) % 4 = 3) (hc2p : (1060) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1060 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1060) hc0p)
private theorem exists_1061 (hc0p : (1061).Prime) (hc1p : (1061) % 4 = 3) (hc2p : (1061) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1061 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1062 (hc0p : (1062).Prime) (hc1p : (1062) % 4 = 3) (hc2p : (1062) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1062 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1062) hc0p)
private theorem exists_1063 (hc0p : (1063).Prime) (hc1p : (1063) % 4 = 3) (hc2p : (1063) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1063 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨62, 598, 403, by norm_num, by norm_num, by norm_num, by norm_num, ⟨547274, by norm_num⟩⟩
private theorem exists_1064 (hc0p : (1064).Prime) (hc1p : (1064) % 4 = 3) (hc2p : (1064) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1064 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1064) hc0p)
private theorem exists_1065 (hc0p : (1065).Prime) (hc1p : (1065) % 4 = 3) (hc2p : (1065) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1065 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1065) hc0p)
private theorem exists_1066 (hc0p : (1066).Prime) (hc1p : (1066) % 4 = 3) (hc2p : (1066) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1066 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1066) hc0p)
private theorem exists_1067 (hc0p : (1067).Prime) (hc1p : (1067) % 4 = 3) (hc2p : (1067) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1067 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1067) hc0p)
private theorem exists_1068 (hc0p : (1068).Prime) (hc1p : (1068) % 4 = 3) (hc2p : (1068) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1068 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1068) hc0p)
private theorem exists_1069 (hc0p : (1069).Prime) (hc1p : (1069) % 4 = 3) (hc2p : (1069) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1069 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1070 (hc0p : (1070).Prime) (hc1p : (1070) % 4 = 3) (hc2p : (1070) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1070 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1070) hc0p)
private theorem exists_1071 (hc0p : (1071).Prime) (hc1p : (1071) % 4 = 3) (hc2p : (1071) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1071 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1071) hc0p)
private theorem exists_1072 (hc0p : (1072).Prime) (hc1p : (1072) % 4 = 3) (hc2p : (1072) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1072 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1072) hc0p)
private theorem exists_1073 (hc0p : (1073).Prime) (hc1p : (1073) % 4 = 3) (hc2p : (1073) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1073 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1073) hc0p)
private theorem exists_1074 (hc0p : (1074).Prime) (hc1p : (1074) % 4 = 3) (hc2p : (1074) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1074 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1074) hc0p)
private theorem exists_1075 (hc0p : (1075).Prime) (hc1p : (1075) % 4 = 3) (hc2p : (1075) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1075 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1075) hc0p)
private theorem exists_1076 (hc0p : (1076).Prime) (hc1p : (1076) % 4 = 3) (hc2p : (1076) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1076 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1076) hc0p)
private theorem exists_1077 (hc0p : (1077).Prime) (hc1p : (1077) % 4 = 3) (hc2p : (1077) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1077 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1077) hc0p)
private theorem exists_1078 (hc0p : (1078).Prime) (hc1p : (1078) % 4 = 3) (hc2p : (1078) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1078 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1078) hc0p)
private theorem exists_1079 (hc0p : (1079).Prime) (hc1p : (1079) % 4 = 3) (hc2p : (1079) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1079 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1079) hc0p)
private theorem exists_1080 (hc0p : (1080).Prime) (hc1p : (1080) % 4 = 3) (hc2p : (1080) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1080 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1080) hc0p)
private theorem exists_1081 (hc0p : (1081).Prime) (hc1p : (1081) % 4 = 3) (hc2p : (1081) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1081 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1081) hc0p)
private theorem exists_1082 (hc0p : (1082).Prime) (hc1p : (1082) % 4 = 3) (hc2p : (1082) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1082 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1082) hc0p)
private theorem exists_1083 (hc0p : (1083).Prime) (hc1p : (1083) % 4 = 3) (hc2p : (1083) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1083 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1083) hc0p)
private theorem exists_1084 (hc0p : (1084).Prime) (hc1p : (1084) % 4 = 3) (hc2p : (1084) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1084 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1084) hc0p)
private theorem exists_1085 (hc0p : (1085).Prime) (hc1p : (1085) % 4 = 3) (hc2p : (1085) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1085 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1085) hc0p)
private theorem exists_1086 (hc0p : (1086).Prime) (hc1p : (1086) % 4 = 3) (hc2p : (1086) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1086 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1086) hc0p)
private theorem exists_1087 (hc0p : (1087).Prime) (hc1p : (1087) % 4 = 3) (hc2p : (1087) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1087 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨12, 645, 430, by norm_num, by norm_num, by norm_num, by norm_num, ⟨620490, by norm_num⟩⟩
private theorem exists_1088 (hc0p : (1088).Prime) (hc1p : (1088) % 4 = 3) (hc2p : (1088) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1088 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1088) hc0p)
private theorem exists_1089 (hc0p : (1089).Prime) (hc1p : (1089) % 4 = 3) (hc2p : (1089) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1089 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1089) hc0p)
private theorem exists_1090 (hc0p : (1090).Prime) (hc1p : (1090) % 4 = 3) (hc2p : (1090) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1090 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1090) hc0p)
private theorem exists_1091 (hc0p : (1091).Prime) (hc1p : (1091) % 4 = 3) (hc2p : (1091) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1091 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1092 (hc0p : (1092).Prime) (hc1p : (1092) % 4 = 3) (hc2p : (1092) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1092 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1092) hc0p)
private theorem exists_1093 (hc0p : (1093).Prime) (hc1p : (1093) % 4 = 3) (hc2p : (1093) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1093 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1094 (hc0p : (1094).Prime) (hc1p : (1094) % 4 = 3) (hc2p : (1094) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1094 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1094) hc0p)
private theorem exists_1095 (hc0p : (1095).Prime) (hc1p : (1095) % 4 = 3) (hc2p : (1095) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1095 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1095) hc0p)
private theorem exists_1096 (hc0p : (1096).Prime) (hc1p : (1096) % 4 = 3) (hc2p : (1096) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1096 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1096) hc0p)
private theorem exists_1097 (hc0p : (1097).Prime) (hc1p : (1097) % 4 = 3) (hc2p : (1097) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1097 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1098 (hc0p : (1098).Prime) (hc1p : (1098) % 4 = 3) (hc2p : (1098) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1098 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1098) hc0p)
private theorem exists_1099 (hc0p : (1099).Prime) (hc1p : (1099) % 4 = 3) (hc2p : (1099) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1099 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1099) hc0p)
private theorem exists_1100 (hc0p : (1100).Prime) (hc1p : (1100) % 4 = 3) (hc2p : (1100) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1100 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1100) hc0p)
private theorem exists_1101 (hc0p : (1101).Prime) (hc1p : (1101) % 4 = 3) (hc2p : (1101) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1101 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1101) hc0p)
private theorem exists_1102 (hc0p : (1102).Prime) (hc1p : (1102) % 4 = 3) (hc2p : (1102) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1102 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1102) hc0p)
private theorem exists_1103 (hc0p : (1103).Prime) (hc1p : (1103) % 4 = 3) (hc2p : (1103) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1103 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨168, 651, 284, by norm_num, by norm_num, by norm_num, by norm_num, ⟨474348, by norm_num⟩⟩
private theorem exists_1104 (hc0p : (1104).Prime) (hc1p : (1104) % 4 = 3) (hc2p : (1104) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1104 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1104) hc0p)
private theorem exists_1105 (hc0p : (1105).Prime) (hc1p : (1105) % 4 = 3) (hc2p : (1105) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1105 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1105) hc0p)
private theorem exists_1106 (hc0p : (1106).Prime) (hc1p : (1106) % 4 = 3) (hc2p : (1106) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1106 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1106) hc0p)
private theorem exists_1107 (hc0p : (1107).Prime) (hc1p : (1107) % 4 = 3) (hc2p : (1107) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1107 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1107) hc0p)
private theorem exists_1108 (hc0p : (1108).Prime) (hc1p : (1108) % 4 = 3) (hc2p : (1108) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1108 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1108) hc0p)
private theorem exists_1109 (hc0p : (1109).Prime) (hc1p : (1109) % 4 = 3) (hc2p : (1109) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1109 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1110 (hc0p : (1110).Prime) (hc1p : (1110) % 4 = 3) (hc2p : (1110) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1110 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1110) hc0p)
private theorem exists_1111 (hc0p : (1111).Prime) (hc1p : (1111) % 4 = 3) (hc2p : (1111) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1111 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1111) hc0p)
private theorem exists_1112 (hc0p : (1112).Prime) (hc1p : (1112) % 4 = 3) (hc2p : (1112) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1112 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1112) hc0p)
private theorem exists_1113 (hc0p : (1113).Prime) (hc1p : (1113) % 4 = 3) (hc2p : (1113) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1113 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1113) hc0p)
private theorem exists_1114 (hc0p : (1114).Prime) (hc1p : (1114) % 4 = 3) (hc2p : (1114) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1114 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1114) hc0p)
private theorem exists_1115 (hc0p : (1115).Prime) (hc1p : (1115) % 4 = 3) (hc2p : (1115) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1115 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1115) hc0p)
private theorem exists_1116 (hc0p : (1116).Prime) (hc1p : (1116) % 4 = 3) (hc2p : (1116) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1116 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1116) hc0p)
private theorem exists_1117 (hc0p : (1117).Prime) (hc1p : (1117) % 4 = 3) (hc2p : (1117) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1117 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1118 (hc0p : (1118).Prime) (hc1p : (1118) % 4 = 3) (hc2p : (1118) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1118 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1118) hc0p)
private theorem exists_1119 (hc0p : (1119).Prime) (hc1p : (1119) % 4 = 3) (hc2p : (1119) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1119 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1119) hc0p)
private theorem exists_1120 (hc0p : (1120).Prime) (hc1p : (1120) % 4 = 3) (hc2p : (1120) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1120 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1120) hc0p)
private theorem exists_1121 (hc0p : (1121).Prime) (hc1p : (1121) % 4 = 3) (hc2p : (1121) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1121 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1121) hc0p)
private theorem exists_1122 (hc0p : (1122).Prime) (hc1p : (1122) % 4 = 3) (hc2p : (1122) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1122 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1122) hc0p)
private theorem exists_1123 (hc0p : (1123).Prime) (hc1p : (1123) % 4 = 3) (hc2p : (1123) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1123 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1124 (hc0p : (1124).Prime) (hc1p : (1124) % 4 = 3) (hc2p : (1124) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1124 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1124) hc0p)
private theorem exists_1125 (hc0p : (1125).Prime) (hc1p : (1125) % 4 = 3) (hc2p : (1125) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1125 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1125) hc0p)
private theorem exists_1126 (hc0p : (1126).Prime) (hc1p : (1126) % 4 = 3) (hc2p : (1126) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1126 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1126) hc0p)
private theorem exists_1127 (hc0p : (1127).Prime) (hc1p : (1127) % 4 = 3) (hc2p : (1127) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1127 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1127) hc0p)
private theorem exists_1128 (hc0p : (1128).Prime) (hc1p : (1128) % 4 = 3) (hc2p : (1128) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1128 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1128) hc0p)
private theorem exists_1129 (hc0p : (1129).Prime) (hc1p : (1129) % 4 = 3) (hc2p : (1129) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1129 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1130 (hc0p : (1130).Prime) (hc1p : (1130) % 4 = 3) (hc2p : (1130) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1130 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1130) hc0p)
private theorem exists_1131 (hc0p : (1131).Prime) (hc1p : (1131) % 4 = 3) (hc2p : (1131) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1131 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1131) hc0p)
private theorem exists_1132 (hc0p : (1132).Prime) (hc1p : (1132) % 4 = 3) (hc2p : (1132) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1132 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1132) hc0p)
private theorem exists_1133 (hc0p : (1133).Prime) (hc1p : (1133) % 4 = 3) (hc2p : (1133) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1133 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1133) hc0p)
private theorem exists_1134 (hc0p : (1134).Prime) (hc1p : (1134) % 4 = 3) (hc2p : (1134) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1134 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1134) hc0p)
private theorem exists_1135 (hc0p : (1135).Prime) (hc1p : (1135) % 4 = 3) (hc2p : (1135) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1135 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1135) hc0p)
private theorem exists_1136 (hc0p : (1136).Prime) (hc1p : (1136) % 4 = 3) (hc2p : (1136) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1136 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1136) hc0p)
private theorem exists_1137 (hc0p : (1137).Prime) (hc1p : (1137) % 4 = 3) (hc2p : (1137) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1137 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1137) hc0p)
private theorem exists_1138 (hc0p : (1138).Prime) (hc1p : (1138) % 4 = 3) (hc2p : (1138) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1138 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1138) hc0p)
private theorem exists_1139 (hc0p : (1139).Prime) (hc1p : (1139) % 4 = 3) (hc2p : (1139) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1139 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1139) hc0p)
private theorem exists_1140 (hc0p : (1140).Prime) (hc1p : (1140) % 4 = 3) (hc2p : (1140) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1140 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1140) hc0p)
private theorem exists_1141 (hc0p : (1141).Prime) (hc1p : (1141) % 4 = 3) (hc2p : (1141) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1141 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1141) hc0p)
private theorem exists_1142 (hc0p : (1142).Prime) (hc1p : (1142) % 4 = 3) (hc2p : (1142) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1142 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1142) hc0p)
private theorem exists_1143 (hc0p : (1143).Prime) (hc1p : (1143) % 4 = 3) (hc2p : (1143) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1143 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1143) hc0p)
private theorem exists_1144 (hc0p : (1144).Prime) (hc1p : (1144) % 4 = 3) (hc2p : (1144) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1144 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1144) hc0p)
private theorem exists_1145 (hc0p : (1145).Prime) (hc1p : (1145) % 4 = 3) (hc2p : (1145) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1145 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1145) hc0p)
private theorem exists_1146 (hc0p : (1146).Prime) (hc1p : (1146) % 4 = 3) (hc2p : (1146) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1146 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1146) hc0p)
private theorem exists_1147 (hc0p : (1147).Prime) (hc1p : (1147) % 4 = 3) (hc2p : (1147) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1147 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1147) hc0p)
private theorem exists_1148 (hc0p : (1148).Prime) (hc1p : (1148) % 4 = 3) (hc2p : (1148) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1148 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1148) hc0p)
private theorem exists_1149 (hc0p : (1149).Prime) (hc1p : (1149) % 4 = 3) (hc2p : (1149) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1149 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1149) hc0p)
private theorem exists_1150 (hc0p : (1150).Prime) (hc1p : (1150) % 4 = 3) (hc2p : (1150) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1150 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1150) hc0p)
private theorem exists_1151 (hc0p : (1151).Prime) (hc1p : (1151) % 4 = 3) (hc2p : (1151) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1151 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨7, 1001, 143, by norm_num, by norm_num, by norm_num, by norm_num, ⟨320320, by norm_num⟩⟩
private theorem exists_1152 (hc0p : (1152).Prime) (hc1p : (1152) % 4 = 3) (hc2p : (1152) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1152 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1152) hc0p)
private theorem exists_1153 (hc0p : (1153).Prime) (hc1p : (1153) % 4 = 3) (hc2p : (1153) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1153 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1154 (hc0p : (1154).Prime) (hc1p : (1154) % 4 = 3) (hc2p : (1154) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1154 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1154) hc0p)
private theorem exists_1155 (hc0p : (1155).Prime) (hc1p : (1155) % 4 = 3) (hc2p : (1155) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1155 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1155) hc0p)
private theorem exists_1156 (hc0p : (1156).Prime) (hc1p : (1156) % 4 = 3) (hc2p : (1156) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1156 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1156) hc0p)
private theorem exists_1157 (hc0p : (1157).Prime) (hc1p : (1157) % 4 = 3) (hc2p : (1157) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1157 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1157) hc0p)
private theorem exists_1158 (hc0p : (1158).Prime) (hc1p : (1158) % 4 = 3) (hc2p : (1158) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1158 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1158) hc0p)
private theorem exists_1159 (hc0p : (1159).Prime) (hc1p : (1159) % 4 = 3) (hc2p : (1159) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1159 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1159) hc0p)
private theorem exists_1160 (hc0p : (1160).Prime) (hc1p : (1160) % 4 = 3) (hc2p : (1160) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1160 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1160) hc0p)
private theorem exists_1161 (hc0p : (1161).Prime) (hc1p : (1161) % 4 = 3) (hc2p : (1161) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1161 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1161) hc0p)
private theorem exists_1162 (hc0p : (1162).Prime) (hc1p : (1162) % 4 = 3) (hc2p : (1162) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1162 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1162) hc0p)
private theorem exists_1163 (hc0p : (1163).Prime) (hc1p : (1163) % 4 = 3) (hc2p : (1163) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1163 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1164 (hc0p : (1164).Prime) (hc1p : (1164) % 4 = 3) (hc2p : (1164) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1164 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1164) hc0p)
private theorem exists_1165 (hc0p : (1165).Prime) (hc1p : (1165) % 4 = 3) (hc2p : (1165) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1165 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1165) hc0p)
private theorem exists_1166 (hc0p : (1166).Prime) (hc1p : (1166) % 4 = 3) (hc2p : (1166) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1166 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1166) hc0p)
private theorem exists_1167 (hc0p : (1167).Prime) (hc1p : (1167) % 4 = 3) (hc2p : (1167) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1167 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1167) hc0p)
private theorem exists_1168 (hc0p : (1168).Prime) (hc1p : (1168) % 4 = 3) (hc2p : (1168) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1168 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1168) hc0p)
private theorem exists_1169 (hc0p : (1169).Prime) (hc1p : (1169) % 4 = 3) (hc2p : (1169) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1169 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1169) hc0p)
private theorem exists_1170 (hc0p : (1170).Prime) (hc1p : (1170) % 4 = 3) (hc2p : (1170) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1170 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1170) hc0p)
private theorem exists_1171 (hc0p : (1171).Prime) (hc1p : (1171) % 4 = 3) (hc2p : (1171) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1171 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1172 (hc0p : (1172).Prime) (hc1p : (1172) % 4 = 3) (hc2p : (1172) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1172 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1172) hc0p)
private theorem exists_1173 (hc0p : (1173).Prime) (hc1p : (1173) % 4 = 3) (hc2p : (1173) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1173 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1173) hc0p)
private theorem exists_1174 (hc0p : (1174).Prime) (hc1p : (1174) % 4 = 3) (hc2p : (1174) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1174 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1174) hc0p)
private theorem exists_1175 (hc0p : (1175).Prime) (hc1p : (1175) % 4 = 3) (hc2p : (1175) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1175 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1175) hc0p)
private theorem exists_1176 (hc0p : (1176).Prime) (hc1p : (1176) % 4 = 3) (hc2p : (1176) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1176 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1176) hc0p)
private theorem exists_1177 (hc0p : (1177).Prime) (hc1p : (1177) % 4 = 3) (hc2p : (1177) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1177 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1177) hc0p)
private theorem exists_1178 (hc0p : (1178).Prime) (hc1p : (1178) % 4 = 3) (hc2p : (1178) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1178 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1178) hc0p)
private theorem exists_1179 (hc0p : (1179).Prime) (hc1p : (1179) % 4 = 3) (hc2p : (1179) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1179 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1179) hc0p)
private theorem exists_1180 (hc0p : (1180).Prime) (hc1p : (1180) % 4 = 3) (hc2p : (1180) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1180 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1180) hc0p)
private theorem exists_1181 (hc0p : (1181).Prime) (hc1p : (1181) % 4 = 3) (hc2p : (1181) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1181 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1182 (hc0p : (1182).Prime) (hc1p : (1182) % 4 = 3) (hc2p : (1182) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1182 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1182) hc0p)
private theorem exists_1183 (hc0p : (1183).Prime) (hc1p : (1183) % 4 = 3) (hc2p : (1183) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1183 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1183) hc0p)
private theorem exists_1184 (hc0p : (1184).Prime) (hc1p : (1184) % 4 = 3) (hc2p : (1184) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1184 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1184) hc0p)
private theorem exists_1185 (hc0p : (1185).Prime) (hc1p : (1185) % 4 = 3) (hc2p : (1185) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1185 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1185) hc0p)
private theorem exists_1186 (hc0p : (1186).Prime) (hc1p : (1186) % 4 = 3) (hc2p : (1186) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1186 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1186) hc0p)
private theorem exists_1187 (hc0p : (1187).Prime) (hc1p : (1187) % 4 = 3) (hc2p : (1187) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1187 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1188 (hc0p : (1188).Prime) (hc1p : (1188) % 4 = 3) (hc2p : (1188) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1188 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1188) hc0p)
private theorem exists_1189 (hc0p : (1189).Prime) (hc1p : (1189) % 4 = 3) (hc2p : (1189) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1189 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1189) hc0p)
private theorem exists_1190 (hc0p : (1190).Prime) (hc1p : (1190) % 4 = 3) (hc2p : (1190) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1190 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1190) hc0p)
private theorem exists_1191 (hc0p : (1191).Prime) (hc1p : (1191) % 4 = 3) (hc2p : (1191) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1191 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1191) hc0p)
private theorem exists_1192 (hc0p : (1192).Prime) (hc1p : (1192) % 4 = 3) (hc2p : (1192) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1192 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1192) hc0p)
private theorem exists_1193 (hc0p : (1193).Prime) (hc1p : (1193) % 4 = 3) (hc2p : (1193) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1193 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1194 (hc0p : (1194).Prime) (hc1p : (1194) % 4 = 3) (hc2p : (1194) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1194 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1194) hc0p)
private theorem exists_1195 (hc0p : (1195).Prime) (hc1p : (1195) % 4 = 3) (hc2p : (1195) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1195 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1195) hc0p)
private theorem exists_1196 (hc0p : (1196).Prime) (hc1p : (1196) % 4 = 3) (hc2p : (1196) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1196 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1196) hc0p)
private theorem exists_1197 (hc0p : (1197).Prime) (hc1p : (1197) % 4 = 3) (hc2p : (1197) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1197 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1197) hc0p)
private theorem exists_1198 (hc0p : (1198).Prime) (hc1p : (1198) % 4 = 3) (hc2p : (1198) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1198 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1198) hc0p)
private theorem exists_1199 (hc0p : (1199).Prime) (hc1p : (1199) % 4 = 3) (hc2p : (1199) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1199 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1199) hc0p)
private theorem exists_1200 (hc0p : (1200).Prime) (hc1p : (1200) % 4 = 3) (hc2p : (1200) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1200 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1200) hc0p)
private theorem exists_1201 (hc0p : (1201).Prime) (hc1p : (1201) % 4 = 3) (hc2p : (1201) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1201 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1202 (hc0p : (1202).Prime) (hc1p : (1202) % 4 = 3) (hc2p : (1202) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1202 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1202) hc0p)
private theorem exists_1203 (hc0p : (1203).Prime) (hc1p : (1203) % 4 = 3) (hc2p : (1203) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1203 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1203) hc0p)
private theorem exists_1204 (hc0p : (1204).Prime) (hc1p : (1204) % 4 = 3) (hc2p : (1204) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1204 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1204) hc0p)
private theorem exists_1205 (hc0p : (1205).Prime) (hc1p : (1205) % 4 = 3) (hc2p : (1205) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1205 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1205) hc0p)
private theorem exists_1206 (hc0p : (1206).Prime) (hc1p : (1206) % 4 = 3) (hc2p : (1206) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1206 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1206) hc0p)
private theorem exists_1207 (hc0p : (1207).Prime) (hc1p : (1207) % 4 = 3) (hc2p : (1207) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1207 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1207) hc0p)
private theorem exists_1208 (hc0p : (1208).Prime) (hc1p : (1208) % 4 = 3) (hc2p : (1208) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1208 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1208) hc0p)
private theorem exists_1209 (hc0p : (1209).Prime) (hc1p : (1209) % 4 = 3) (hc2p : (1209) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1209 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1209) hc0p)
private theorem exists_1210 (hc0p : (1210).Prime) (hc1p : (1210) % 4 = 3) (hc2p : (1210) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1210 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1210) hc0p)
private theorem exists_1211 (hc0p : (1211).Prime) (hc1p : (1211) % 4 = 3) (hc2p : (1211) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1211 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1211) hc0p)
private theorem exists_1212 (hc0p : (1212).Prime) (hc1p : (1212) % 4 = 3) (hc2p : (1212) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1212 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1212) hc0p)
private theorem exists_1213 (hc0p : (1213).Prime) (hc1p : (1213) % 4 = 3) (hc2p : (1213) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1213 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1214 (hc0p : (1214).Prime) (hc1p : (1214) % 4 = 3) (hc2p : (1214) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1214 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1214) hc0p)
private theorem exists_1215 (hc0p : (1215).Prime) (hc1p : (1215) % 4 = 3) (hc2p : (1215) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1215 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1215) hc0p)
private theorem exists_1216 (hc0p : (1216).Prime) (hc1p : (1216) % 4 = 3) (hc2p : (1216) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1216 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1216) hc0p)
private theorem exists_1217 (hc0p : (1217).Prime) (hc1p : (1217) % 4 = 3) (hc2p : (1217) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1217 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1218 (hc0p : (1218).Prime) (hc1p : (1218) % 4 = 3) (hc2p : (1218) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1218 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1218) hc0p)
private theorem exists_1219 (hc0p : (1219).Prime) (hc1p : (1219) % 4 = 3) (hc2p : (1219) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1219 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1219) hc0p)
private theorem exists_1220 (hc0p : (1220).Prime) (hc1p : (1220) % 4 = 3) (hc2p : (1220) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1220 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1220) hc0p)
private theorem exists_1221 (hc0p : (1221).Prime) (hc1p : (1221) % 4 = 3) (hc2p : (1221) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1221 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1221) hc0p)
private theorem exists_1222 (hc0p : (1222).Prime) (hc1p : (1222) % 4 = 3) (hc2p : (1222) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1222 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1222) hc0p)
private theorem exists_1223 (hc0p : (1223).Prime) (hc1p : (1223) % 4 = 3) (hc2p : (1223) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1223 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨26, 1106, 91, by norm_num, by norm_num, by norm_num, by norm_num, ⟨230594, by norm_num⟩⟩
private theorem exists_1224 (hc0p : (1224).Prime) (hc1p : (1224) % 4 = 3) (hc2p : (1224) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1224 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1224) hc0p)
private theorem exists_1225 (hc0p : (1225).Prime) (hc1p : (1225) % 4 = 3) (hc2p : (1225) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1225 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1225) hc0p)
private theorem exists_1226 (hc0p : (1226).Prime) (hc1p : (1226) % 4 = 3) (hc2p : (1226) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1226 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1226) hc0p)
private theorem exists_1227 (hc0p : (1227).Prime) (hc1p : (1227) % 4 = 3) (hc2p : (1227) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1227 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1227) hc0p)
private theorem exists_1228 (hc0p : (1228).Prime) (hc1p : (1228) % 4 = 3) (hc2p : (1228) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1228 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1228) hc0p)
private theorem exists_1229 (hc0p : (1229).Prime) (hc1p : (1229) % 4 = 3) (hc2p : (1229) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1229 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1230 (hc0p : (1230).Prime) (hc1p : (1230) % 4 = 3) (hc2p : (1230) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1230 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1230) hc0p)
private theorem exists_1231 (hc0p : (1231).Prime) (hc1p : (1231) % 4 = 3) (hc2p : (1231) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1231 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨22, 442, 767, by norm_num, by norm_num, by norm_num, by norm_num, ⟨759746, by norm_num⟩⟩
private theorem exists_1232 (hc0p : (1232).Prime) (hc1p : (1232) % 4 = 3) (hc2p : (1232) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1232 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1232) hc0p)
private theorem exists_1233 (hc0p : (1233).Prime) (hc1p : (1233) % 4 = 3) (hc2p : (1233) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1233 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1233) hc0p)
private theorem exists_1234 (hc0p : (1234).Prime) (hc1p : (1234) % 4 = 3) (hc2p : (1234) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1234 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1234) hc0p)
private theorem exists_1235 (hc0p : (1235).Prime) (hc1p : (1235) % 4 = 3) (hc2p : (1235) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1235 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1235) hc0p)
private theorem exists_1236 (hc0p : (1236).Prime) (hc1p : (1236) % 4 = 3) (hc2p : (1236) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1236 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1236) hc0p)
private theorem exists_1237 (hc0p : (1237).Prime) (hc1p : (1237) % 4 = 3) (hc2p : (1237) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1237 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1238 (hc0p : (1238).Prime) (hc1p : (1238) % 4 = 3) (hc2p : (1238) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1238 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1238) hc0p)
private theorem exists_1239 (hc0p : (1239).Prime) (hc1p : (1239) % 4 = 3) (hc2p : (1239) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1239 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1239) hc0p)
private theorem exists_1240 (hc0p : (1240).Prime) (hc1p : (1240) % 4 = 3) (hc2p : (1240) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1240 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1240) hc0p)
private theorem exists_1241 (hc0p : (1241).Prime) (hc1p : (1241) % 4 = 3) (hc2p : (1241) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1241 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1241) hc0p)
private theorem exists_1242 (hc0p : (1242).Prime) (hc1p : (1242) % 4 = 3) (hc2p : (1242) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1242 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1242) hc0p)
private theorem exists_1243 (hc0p : (1243).Prime) (hc1p : (1243) % 4 = 3) (hc2p : (1243) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1243 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1243) hc0p)
private theorem exists_1244 (hc0p : (1244).Prime) (hc1p : (1244) % 4 = 3) (hc2p : (1244) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1244 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1244) hc0p)
private theorem exists_1245 (hc0p : (1245).Prime) (hc1p : (1245) % 4 = 3) (hc2p : (1245) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1245 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1245) hc0p)
private theorem exists_1246 (hc0p : (1246).Prime) (hc1p : (1246) % 4 = 3) (hc2p : (1246) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1246 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1246) hc0p)
private theorem exists_1247 (hc0p : (1247).Prime) (hc1p : (1247) % 4 = 3) (hc2p : (1247) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1247 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1247) hc0p)
private theorem exists_1248 (hc0p : (1248).Prime) (hc1p : (1248) % 4 = 3) (hc2p : (1248) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1248 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1248) hc0p)
private theorem exists_1249 (hc0p : (1249).Prime) (hc1p : (1249) % 4 = 3) (hc2p : (1249) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1249 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1250 (hc0p : (1250).Prime) (hc1p : (1250) % 4 = 3) (hc2p : (1250) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1250 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1250) hc0p)
private theorem exists_1251 (hc0p : (1251).Prime) (hc1p : (1251) % 4 = 3) (hc2p : (1251) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1251 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1251) hc0p)
private theorem exists_1252 (hc0p : (1252).Prime) (hc1p : (1252) % 4 = 3) (hc2p : (1252) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1252 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1252) hc0p)
private theorem exists_1253 (hc0p : (1253).Prime) (hc1p : (1253) % 4 = 3) (hc2p : (1253) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1253 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1253) hc0p)
private theorem exists_1254 (hc0p : (1254).Prime) (hc1p : (1254) % 4 = 3) (hc2p : (1254) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1254 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1254) hc0p)
private theorem exists_1255 (hc0p : (1255).Prime) (hc1p : (1255) % 4 = 3) (hc2p : (1255) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1255 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1255) hc0p)
private theorem exists_1256 (hc0p : (1256).Prime) (hc1p : (1256) % 4 = 3) (hc2p : (1256) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1256 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1256) hc0p)
private theorem exists_1257 (hc0p : (1257).Prime) (hc1p : (1257) % 4 = 3) (hc2p : (1257) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1257 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1257) hc0p)
private theorem exists_1258 (hc0p : (1258).Prime) (hc1p : (1258) % 4 = 3) (hc2p : (1258) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1258 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1258) hc0p)
private theorem exists_1259 (hc0p : (1259).Prime) (hc1p : (1259) % 4 = 3) (hc2p : (1259) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1259 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1260 (hc0p : (1260).Prime) (hc1p : (1260) % 4 = 3) (hc2p : (1260) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1260 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1260) hc0p)
private theorem exists_1261 (hc0p : (1261).Prime) (hc1p : (1261) % 4 = 3) (hc2p : (1261) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1261 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1261) hc0p)
private theorem exists_1262 (hc0p : (1262).Prime) (hc1p : (1262) % 4 = 3) (hc2p : (1262) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1262 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1262) hc0p)
private theorem exists_1263 (hc0p : (1263).Prime) (hc1p : (1263) % 4 = 3) (hc2p : (1263) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1263 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1263) hc0p)
private theorem exists_1264 (hc0p : (1264).Prime) (hc1p : (1264) % 4 = 3) (hc2p : (1264) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1264 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1264) hc0p)
private theorem exists_1265 (hc0p : (1265).Prime) (hc1p : (1265) % 4 = 3) (hc2p : (1265) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1265 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1265) hc0p)
private theorem exists_1266 (hc0p : (1266).Prime) (hc1p : (1266) % 4 = 3) (hc2p : (1266) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1266 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1266) hc0p)
private theorem exists_1267 (hc0p : (1267).Prime) (hc1p : (1267) % 4 = 3) (hc2p : (1267) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1267 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1267) hc0p)
private theorem exists_1268 (hc0p : (1268).Prime) (hc1p : (1268) % 4 = 3) (hc2p : (1268) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1268 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1268) hc0p)
private theorem exists_1269 (hc0p : (1269).Prime) (hc1p : (1269) % 4 = 3) (hc2p : (1269) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1269 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1269) hc0p)
private theorem exists_1270 (hc0p : (1270).Prime) (hc1p : (1270) % 4 = 3) (hc2p : (1270) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1270 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1270) hc0p)
private theorem exists_1271 (hc0p : (1271).Prime) (hc1p : (1271) % 4 = 3) (hc2p : (1271) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1271 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1271) hc0p)
private theorem exists_1272 (hc0p : (1272).Prime) (hc1p : (1272) % 4 = 3) (hc2p : (1272) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1272 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1272) hc0p)
private theorem exists_1273 (hc0p : (1273).Prime) (hc1p : (1273) % 4 = 3) (hc2p : (1273) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1273 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1273) hc0p)
private theorem exists_1274 (hc0p : (1274).Prime) (hc1p : (1274) % 4 = 3) (hc2p : (1274) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1274 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1274) hc0p)
private theorem exists_1275 (hc0p : (1275).Prime) (hc1p : (1275) % 4 = 3) (hc2p : (1275) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1275 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1275) hc0p)
private theorem exists_1276 (hc0p : (1276).Prime) (hc1p : (1276) % 4 = 3) (hc2p : (1276) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1276 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1276) hc0p)
private theorem exists_1277 (hc0p : (1277).Prime) (hc1p : (1277) % 4 = 3) (hc2p : (1277) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1277 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1278 (hc0p : (1278).Prime) (hc1p : (1278) % 4 = 3) (hc2p : (1278) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1278 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1278) hc0p)
private theorem exists_1279 (hc0p : (1279).Prime) (hc1p : (1279) % 4 = 3) (hc2p : (1279) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1279 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨19, 1127, 133, by norm_num, by norm_num, by norm_num, by norm_num, ⟨337288, by norm_num⟩⟩
private theorem exists_1280 (hc0p : (1280).Prime) (hc1p : (1280) % 4 = 3) (hc2p : (1280) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1280 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1280) hc0p)
private theorem exists_1281 (hc0p : (1281).Prime) (hc1p : (1281) % 4 = 3) (hc2p : (1281) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1281 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1281) hc0p)
private theorem exists_1282 (hc0p : (1282).Prime) (hc1p : (1282) % 4 = 3) (hc2p : (1282) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1282 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1282) hc0p)
private theorem exists_1283 (hc0p : (1283).Prime) (hc1p : (1283) % 4 = 3) (hc2p : (1283) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1283 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1284 (hc0p : (1284).Prime) (hc1p : (1284) % 4 = 3) (hc2p : (1284) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1284 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1284) hc0p)
private theorem exists_1285 (hc0p : (1285).Prime) (hc1p : (1285) % 4 = 3) (hc2p : (1285) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1285 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1285) hc0p)
private theorem exists_1286 (hc0p : (1286).Prime) (hc1p : (1286) % 4 = 3) (hc2p : (1286) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1286 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1286) hc0p)
private theorem exists_1287 (hc0p : (1287).Prime) (hc1p : (1287) % 4 = 3) (hc2p : (1287) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1287 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1287) hc0p)
private theorem exists_1288 (hc0p : (1288).Prime) (hc1p : (1288) % 4 = 3) (hc2p : (1288) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1288 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1288) hc0p)
private theorem exists_1289 (hc0p : (1289).Prime) (hc1p : (1289) % 4 = 3) (hc2p : (1289) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1289 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1290 (hc0p : (1290).Prime) (hc1p : (1290) % 4 = 3) (hc2p : (1290) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1290 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1290) hc0p)
private theorem exists_1291 (hc0p : (1291).Prime) (hc1p : (1291) % 4 = 3) (hc2p : (1291) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1291 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1292 (hc0p : (1292).Prime) (hc1p : (1292) % 4 = 3) (hc2p : (1292) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1292 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1292) hc0p)
private theorem exists_1293 (hc0p : (1293).Prime) (hc1p : (1293) % 4 = 3) (hc2p : (1293) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1293 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1293) hc0p)
private theorem exists_1294 (hc0p : (1294).Prime) (hc1p : (1294) % 4 = 3) (hc2p : (1294) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1294 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1294) hc0p)
private theorem exists_1295 (hc0p : (1295).Prime) (hc1p : (1295) % 4 = 3) (hc2p : (1295) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1295 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1295) hc0p)
private theorem exists_1296 (hc0p : (1296).Prime) (hc1p : (1296) % 4 = 3) (hc2p : (1296) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1296 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1296) hc0p)
private theorem exists_1297 (hc0p : (1297).Prime) (hc1p : (1297) % 4 = 3) (hc2p : (1297) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1297 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1298 (hc0p : (1298).Prime) (hc1p : (1298) % 4 = 3) (hc2p : (1298) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1298 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1298) hc0p)
private theorem exists_1299 (hc0p : (1299).Prime) (hc1p : (1299) % 4 = 3) (hc2p : (1299) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1299 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1299) hc0p)
private theorem exists_1300 (hc0p : (1300).Prime) (hc1p : (1300) % 4 = 3) (hc2p : (1300) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1300 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1300) hc0p)
private theorem exists_1301 (hc0p : (1301).Prime) (hc1p : (1301) % 4 = 3) (hc2p : (1301) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1301 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1302 (hc0p : (1302).Prime) (hc1p : (1302) % 4 = 3) (hc2p : (1302) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1302 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1302) hc0p)
private theorem exists_1303 (hc0p : (1303).Prime) (hc1p : (1303) % 4 = 3) (hc2p : (1303) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1303 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨118, 890, 295, by norm_num, by norm_num, by norm_num, by norm_num, ⟨622450, by norm_num⟩⟩
private theorem exists_1304 (hc0p : (1304).Prime) (hc1p : (1304) % 4 = 3) (hc2p : (1304) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1304 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1304) hc0p)
private theorem exists_1305 (hc0p : (1305).Prime) (hc1p : (1305) % 4 = 3) (hc2p : (1305) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1305 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1305) hc0p)
private theorem exists_1306 (hc0p : (1306).Prime) (hc1p : (1306) % 4 = 3) (hc2p : (1306) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1306 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1306) hc0p)
private theorem exists_1307 (hc0p : (1307).Prime) (hc1p : (1307) % 4 = 3) (hc2p : (1307) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1307 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc2p (by decide)
private theorem exists_1308 (hc0p : (1308).Prime) (hc1p : (1308) % 4 = 3) (hc2p : (1308) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1308 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1308) hc0p)
private theorem exists_1309 (hc0p : (1309).Prime) (hc1p : (1309) % 4 = 3) (hc2p : (1309) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1309 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1309) hc0p)
private theorem exists_1310 (hc0p : (1310).Prime) (hc1p : (1310) % 4 = 3) (hc2p : (1310) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1310 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1310) hc0p)
private theorem exists_1311 (hc0p : (1311).Prime) (hc1p : (1311) % 4 = 3) (hc2p : (1311) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1311 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1311) hc0p)
private theorem exists_1312 (hc0p : (1312).Prime) (hc1p : (1312) % 4 = 3) (hc2p : (1312) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1312 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1312) hc0p)
private theorem exists_1313 (hc0p : (1313).Prime) (hc1p : (1313) % 4 = 3) (hc2p : (1313) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1313 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1313) hc0p)
private theorem exists_1314 (hc0p : (1314).Prime) (hc1p : (1314) % 4 = 3) (hc2p : (1314) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1314 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1314) hc0p)
private theorem exists_1315 (hc0p : (1315).Prime) (hc1p : (1315) % 4 = 3) (hc2p : (1315) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1315 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1315) hc0p)
private theorem exists_1316 (hc0p : (1316).Prime) (hc1p : (1316) % 4 = 3) (hc2p : (1316) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1316 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1316) hc0p)
private theorem exists_1317 (hc0p : (1317).Prime) (hc1p : (1317) % 4 = 3) (hc2p : (1317) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1317 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1317) hc0p)
private theorem exists_1318 (hc0p : (1318).Prime) (hc1p : (1318) % 4 = 3) (hc2p : (1318) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1318 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1318) hc0p)
private theorem exists_1319 (hc0p : (1319).Prime) (hc1p : (1319) % 4 = 3) (hc2p : (1319) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1319 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨88, 803, 428, by norm_num, by norm_num, by norm_num, by norm_num, ⟨785444, by norm_num⟩⟩
private theorem exists_1320 (hc0p : (1320).Prime) (hc1p : (1320) % 4 = 3) (hc2p : (1320) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1320 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1320) hc0p)
private theorem exists_1321 (hc0p : (1321).Prime) (hc1p : (1321) % 4 = 3) (hc2p : (1321) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1321 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1322 (hc0p : (1322).Prime) (hc1p : (1322) % 4 = 3) (hc2p : (1322) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1322 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1322) hc0p)
private theorem exists_1323 (hc0p : (1323).Prime) (hc1p : (1323) % 4 = 3) (hc2p : (1323) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1323 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1323) hc0p)
private theorem exists_1324 (hc0p : (1324).Prime) (hc1p : (1324) % 4 = 3) (hc2p : (1324) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1324 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1324) hc0p)
private theorem exists_1325 (hc0p : (1325).Prime) (hc1p : (1325) % 4 = 3) (hc2p : (1325) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1325 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1325) hc0p)
private theorem exists_1326 (hc0p : (1326).Prime) (hc1p : (1326) % 4 = 3) (hc2p : (1326) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1326 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1326) hc0p)
private theorem exists_1327 (hc0p : (1327).Prime) (hc1p : (1327) % 4 = 3) (hc2p : (1327) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1327 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨202, 850, 275, by norm_num, by norm_num, by norm_num, by norm_num, ⟨621550, by norm_num⟩⟩
private theorem exists_1328 (hc0p : (1328).Prime) (hc1p : (1328) % 4 = 3) (hc2p : (1328) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1328 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1328) hc0p)
private theorem exists_1329 (hc0p : (1329).Prime) (hc1p : (1329) % 4 = 3) (hc2p : (1329) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1329 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1329) hc0p)
private theorem exists_1330 (hc0p : (1330).Prime) (hc1p : (1330) % 4 = 3) (hc2p : (1330) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1330 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1330) hc0p)
private theorem exists_1331 (hc0p : (1331).Prime) (hc1p : (1331) % 4 = 3) (hc2p : (1331) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1331 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1331) hc0p)
private theorem exists_1332 (hc0p : (1332).Prime) (hc1p : (1332) % 4 = 3) (hc2p : (1332) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1332 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1332) hc0p)
private theorem exists_1333 (hc0p : (1333).Prime) (hc1p : (1333) % 4 = 3) (hc2p : (1333) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1333 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1333) hc0p)
private theorem exists_1334 (hc0p : (1334).Prime) (hc1p : (1334) % 4 = 3) (hc2p : (1334) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1334 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1334) hc0p)
private theorem exists_1335 (hc0p : (1335).Prime) (hc1p : (1335) % 4 = 3) (hc2p : (1335) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1335 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1335) hc0p)
private theorem exists_1336 (hc0p : (1336).Prime) (hc1p : (1336) % 4 = 3) (hc2p : (1336) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1336 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1336) hc0p)
private theorem exists_1337 (hc0p : (1337).Prime) (hc1p : (1337) % 4 = 3) (hc2p : (1337) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1337 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1337) hc0p)
private theorem exists_1338 (hc0p : (1338).Prime) (hc1p : (1338) % 4 = 3) (hc2p : (1338) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1338 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1338) hc0p)
private theorem exists_1339 (hc0p : (1339).Prime) (hc1p : (1339) % 4 = 3) (hc2p : (1339) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1339 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1339) hc0p)
private theorem exists_1340 (hc0p : (1340).Prime) (hc1p : (1340) % 4 = 3) (hc2p : (1340) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1340 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1340) hc0p)
private theorem exists_1341 (hc0p : (1341).Prime) (hc1p : (1341) % 4 = 3) (hc2p : (1341) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1341 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1341) hc0p)
private theorem exists_1342 (hc0p : (1342).Prime) (hc1p : (1342) % 4 = 3) (hc2p : (1342) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1342 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1342) hc0p)
private theorem exists_1343 (hc0p : (1343).Prime) (hc1p : (1343) % 4 = 3) (hc2p : (1343) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1343 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1343) hc0p)
private theorem exists_1344 (hc0p : (1344).Prime) (hc1p : (1344) % 4 = 3) (hc2p : (1344) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1344 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1344) hc0p)
private theorem exists_1345 (hc0p : (1345).Prime) (hc1p : (1345) % 4 = 3) (hc2p : (1345) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1345 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1345) hc0p)
private theorem exists_1346 (hc0p : (1346).Prime) (hc1p : (1346) % 4 = 3) (hc2p : (1346) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1346 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1346) hc0p)
private theorem exists_1347 (hc0p : (1347).Prime) (hc1p : (1347) % 4 = 3) (hc2p : (1347) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1347 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1347) hc0p)
private theorem exists_1348 (hc0p : (1348).Prime) (hc1p : (1348) % 4 = 3) (hc2p : (1348) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1348 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1348) hc0p)
private theorem exists_1349 (hc0p : (1349).Prime) (hc1p : (1349) % 4 = 3) (hc2p : (1349) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1349 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1349) hc0p)
private theorem exists_1350 (hc0p : (1350).Prime) (hc1p : (1350) % 4 = 3) (hc2p : (1350) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1350 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1350) hc0p)
private theorem exists_1351 (hc0p : (1351).Prime) (hc1p : (1351) % 4 = 3) (hc2p : (1351) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1351 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1351) hc0p)
private theorem exists_1352 (hc0p : (1352).Prime) (hc1p : (1352) % 4 = 3) (hc2p : (1352) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1352 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1352) hc0p)
private theorem exists_1353 (hc0p : (1353).Prime) (hc1p : (1353) % 4 = 3) (hc2p : (1353) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1353 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1353) hc0p)
private theorem exists_1354 (hc0p : (1354).Prime) (hc1p : (1354) % 4 = 3) (hc2p : (1354) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1354 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1354) hc0p)
private theorem exists_1355 (hc0p : (1355).Prime) (hc1p : (1355) % 4 = 3) (hc2p : (1355) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1355 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1355) hc0p)
private theorem exists_1356 (hc0p : (1356).Prime) (hc1p : (1356) % 4 = 3) (hc2p : (1356) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1356 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1356) hc0p)
private theorem exists_1357 (hc0p : (1357).Prime) (hc1p : (1357) % 4 = 3) (hc2p : (1357) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1357 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1357) hc0p)
private theorem exists_1358 (hc0p : (1358).Prime) (hc1p : (1358) % 4 = 3) (hc2p : (1358) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1358 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1358) hc0p)
private theorem exists_1359 (hc0p : (1359).Prime) (hc1p : (1359) % 4 = 3) (hc2p : (1359) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1359 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1359) hc0p)
private theorem exists_1360 (hc0p : (1360).Prime) (hc1p : (1360) % 4 = 3) (hc2p : (1360) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1360 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1360) hc0p)
private theorem exists_1361 (hc0p : (1361).Prime) (hc1p : (1361) % 4 = 3) (hc2p : (1361) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1361 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1362 (hc0p : (1362).Prime) (hc1p : (1362) % 4 = 3) (hc2p : (1362) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1362 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1362) hc0p)
private theorem exists_1363 (hc0p : (1363).Prime) (hc1p : (1363) % 4 = 3) (hc2p : (1363) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1363 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1363) hc0p)
private theorem exists_1364 (hc0p : (1364).Prime) (hc1p : (1364) % 4 = 3) (hc2p : (1364) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1364 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1364) hc0p)
private theorem exists_1365 (hc0p : (1365).Prime) (hc1p : (1365) % 4 = 3) (hc2p : (1365) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1365 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1365) hc0p)
private theorem exists_1366 (hc0p : (1366).Prime) (hc1p : (1366) % 4 = 3) (hc2p : (1366) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1366 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1366) hc0p)
private theorem exists_1367 (hc0p : (1367).Prime) (hc1p : (1367) % 4 = 3) (hc2p : (1367) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1367 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨62, 1190, 115, by norm_num, by norm_num, by norm_num, by norm_num, ⟨332230, by norm_num⟩⟩
private theorem exists_1368 (hc0p : (1368).Prime) (hc1p : (1368) % 4 = 3) (hc2p : (1368) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1368 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1368) hc0p)
private theorem exists_1369 (hc0p : (1369).Prime) (hc1p : (1369) % 4 = 3) (hc2p : (1369) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1369 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1369) hc0p)
private theorem exists_1370 (hc0p : (1370).Prime) (hc1p : (1370) % 4 = 3) (hc2p : (1370) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1370 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1370) hc0p)
private theorem exists_1371 (hc0p : (1371).Prime) (hc1p : (1371) % 4 = 3) (hc2p : (1371) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1371 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1371) hc0p)
private theorem exists_1372 (hc0p : (1372).Prime) (hc1p : (1372) % 4 = 3) (hc2p : (1372) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1372 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1372) hc0p)
private theorem exists_1373 (hc0p : (1373).Prime) (hc1p : (1373) % 4 = 3) (hc2p : (1373) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1373 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1374 (hc0p : (1374).Prime) (hc1p : (1374) % 4 = 3) (hc2p : (1374) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1374 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1374) hc0p)
private theorem exists_1375 (hc0p : (1375).Prime) (hc1p : (1375) % 4 = 3) (hc2p : (1375) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1375 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1375) hc0p)
private theorem exists_1376 (hc0p : (1376).Prime) (hc1p : (1376) % 4 = 3) (hc2p : (1376) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1376 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1376) hc0p)
private theorem exists_1377 (hc0p : (1377).Prime) (hc1p : (1377) % 4 = 3) (hc2p : (1377) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1377 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1377) hc0p)
private theorem exists_1378 (hc0p : (1378).Prime) (hc1p : (1378) % 4 = 3) (hc2p : (1378) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1378 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1378) hc0p)
private theorem exists_1379 (hc0p : (1379).Prime) (hc1p : (1379) % 4 = 3) (hc2p : (1379) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1379 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1379) hc0p)
private theorem exists_1380 (hc0p : (1380).Prime) (hc1p : (1380) % 4 = 3) (hc2p : (1380) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1380 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1380) hc0p)
private theorem exists_1381 (hc0p : (1381).Prime) (hc1p : (1381) % 4 = 3) (hc2p : (1381) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1381 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact absurd hc1p (by decide)
private theorem exists_1382 (hc0p : (1382).Prime) (hc1p : (1382) % 4 = 3) (hc2p : (1382) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1382 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1382) hc0p)
private theorem exists_1383 (hc0p : (1383).Prime) (hc1p : (1383) % 4 = 3) (hc2p : (1383) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1383 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1383) hc0p)
private theorem exists_1384 (hc0p : (1384).Prime) (hc1p : (1384) % 4 = 3) (hc2p : (1384) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1384 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1384) hc0p)
private theorem exists_1385 (hc0p : (1385).Prime) (hc1p : (1385) % 4 = 3) (hc2p : (1385) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1385 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1385) hc0p)
private theorem exists_1386 (hc0p : (1386).Prime) (hc1p : (1386) % 4 = 3) (hc2p : (1386) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1386 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1386) hc0p)
private theorem exists_1387 (hc0p : (1387).Prime) (hc1p : (1387) % 4 = 3) (hc2p : (1387) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1387 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1387) hc0p)
private theorem exists_1388 (hc0p : (1388).Prime) (hc1p : (1388) % 4 = 3) (hc2p : (1388) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1388 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1388) hc0p)
private theorem exists_1389 (hc0p : (1389).Prime) (hc1p : (1389) % 4 = 3) (hc2p : (1389) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1389 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1389) hc0p)
private theorem exists_1390 (hc0p : (1390).Prime) (hc1p : (1390) % 4 = 3) (hc2p : (1390) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1390 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1390) hc0p)
private theorem exists_1391 (hc0p : (1391).Prime) (hc1p : (1391) % 4 = 3) (hc2p : (1391) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1391 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1391) hc0p)
private theorem exists_1392 (hc0p : (1392).Prime) (hc1p : (1392) % 4 = 3) (hc2p : (1392) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1392 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1392) hc0p)
private theorem exists_1393 (hc0p : (1393).Prime) (hc1p : (1393) % 4 = 3) (hc2p : (1393) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1393 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1393) hc0p)
private theorem exists_1394 (hc0p : (1394).Prime) (hc1p : (1394) % 4 = 3) (hc2p : (1394) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1394 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1394) hc0p)
private theorem exists_1395 (hc0p : (1395).Prime) (hc1p : (1395) % 4 = 3) (hc2p : (1395) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1395 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1395) hc0p)
private theorem exists_1396 (hc0p : (1396).Prime) (hc1p : (1396) % 4 = 3) (hc2p : (1396) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1396 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1396) hc0p)
private theorem exists_1397 (hc0p : (1397).Prime) (hc1p : (1397) % 4 = 3) (hc2p : (1397) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1397 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1397) hc0p)
private theorem exists_1398 (hc0p : (1398).Prime) (hc1p : (1398) % 4 = 3) (hc2p : (1398) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1398 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact False.elim ((by decide +kernel : ¬ Nat.Prime 1398) hc0p)
private theorem exists_1399 (hc0p : (1399).Prime) (hc1p : (1399) % 4 = 3) (hc2p : (1399) % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1399 ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) :=
  by exact ⟨44, 385, 970, by norm_num, by norm_num, by norm_num, by norm_num, ⟨844250, by norm_num⟩⟩
private theorem exists_block_7_26 (p : ℕ) (hlo : 7 ≤ p) (hhi : p ≤ 26) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_7 hc0p hc1p hc2p
  · exact exists_8 hc0p hc1p hc2p
  · exact exists_9 hc0p hc1p hc2p
  · exact exists_10 hc0p hc1p hc2p
  · exact exists_11 hc0p hc1p hc2p
  · exact exists_12 hc0p hc1p hc2p
  · exact exists_13 hc0p hc1p hc2p
  · exact exists_14 hc0p hc1p hc2p
  · exact exists_15 hc0p hc1p hc2p
  · exact exists_16 hc0p hc1p hc2p
  · exact exists_17 hc0p hc1p hc2p
  · exact exists_18 hc0p hc1p hc2p
  · exact exists_19 hc0p hc1p hc2p
  · exact exists_20 hc0p hc1p hc2p
  · exact exists_21 hc0p hc1p hc2p
  · exact exists_22 hc0p hc1p hc2p
  · exact exists_23 hc0p hc1p hc2p
  · exact exists_24 hc0p hc1p hc2p
  · exact exists_25 hc0p hc1p hc2p
  · exact exists_26 hc0p hc1p hc2p
private theorem exists_block_27_46 (p : ℕ) (hlo : 27 ≤ p) (hhi : p ≤ 46) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_27 hc0p hc1p hc2p
  · exact exists_28 hc0p hc1p hc2p
  · exact exists_29 hc0p hc1p hc2p
  · exact exists_30 hc0p hc1p hc2p
  · exact exists_31 hc0p hc1p hc2p
  · exact exists_32 hc0p hc1p hc2p
  · exact exists_33 hc0p hc1p hc2p
  · exact exists_34 hc0p hc1p hc2p
  · exact exists_35 hc0p hc1p hc2p
  · exact exists_36 hc0p hc1p hc2p
  · exact exists_37 hc0p hc1p hc2p
  · exact exists_38 hc0p hc1p hc2p
  · exact exists_39 hc0p hc1p hc2p
  · exact exists_40 hc0p hc1p hc2p
  · exact exists_41 hc0p hc1p hc2p
  · exact exists_42 hc0p hc1p hc2p
  · exact exists_43 hc0p hc1p hc2p
  · exact exists_44 hc0p hc1p hc2p
  · exact exists_45 hc0p hc1p hc2p
  · exact exists_46 hc0p hc1p hc2p
private theorem exists_block_47_66 (p : ℕ) (hlo : 47 ≤ p) (hhi : p ≤ 66) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_47 hc0p hc1p hc2p
  · exact exists_48 hc0p hc1p hc2p
  · exact exists_49 hc0p hc1p hc2p
  · exact exists_50 hc0p hc1p hc2p
  · exact exists_51 hc0p hc1p hc2p
  · exact exists_52 hc0p hc1p hc2p
  · exact exists_53 hc0p hc1p hc2p
  · exact exists_54 hc0p hc1p hc2p
  · exact exists_55 hc0p hc1p hc2p
  · exact exists_56 hc0p hc1p hc2p
  · exact exists_57 hc0p hc1p hc2p
  · exact exists_58 hc0p hc1p hc2p
  · exact exists_59 hc0p hc1p hc2p
  · exact exists_60 hc0p hc1p hc2p
  · exact exists_61 hc0p hc1p hc2p
  · exact exists_62 hc0p hc1p hc2p
  · exact exists_63 hc0p hc1p hc2p
  · exact exists_64 hc0p hc1p hc2p
  · exact exists_65 hc0p hc1p hc2p
  · exact exists_66 hc0p hc1p hc2p
private theorem exists_block_67_86 (p : ℕ) (hlo : 67 ≤ p) (hhi : p ≤ 86) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_67 hc0p hc1p hc2p
  · exact exists_68 hc0p hc1p hc2p
  · exact exists_69 hc0p hc1p hc2p
  · exact exists_70 hc0p hc1p hc2p
  · exact exists_71 hc0p hc1p hc2p
  · exact exists_72 hc0p hc1p hc2p
  · exact exists_73 hc0p hc1p hc2p
  · exact exists_74 hc0p hc1p hc2p
  · exact exists_75 hc0p hc1p hc2p
  · exact exists_76 hc0p hc1p hc2p
  · exact exists_77 hc0p hc1p hc2p
  · exact exists_78 hc0p hc1p hc2p
  · exact exists_79 hc0p hc1p hc2p
  · exact exists_80 hc0p hc1p hc2p
  · exact exists_81 hc0p hc1p hc2p
  · exact exists_82 hc0p hc1p hc2p
  · exact exists_83 hc0p hc1p hc2p
  · exact exists_84 hc0p hc1p hc2p
  · exact exists_85 hc0p hc1p hc2p
  · exact exists_86 hc0p hc1p hc2p
private theorem exists_block_87_106 (p : ℕ) (hlo : 87 ≤ p) (hhi : p ≤ 106) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_87 hc0p hc1p hc2p
  · exact exists_88 hc0p hc1p hc2p
  · exact exists_89 hc0p hc1p hc2p
  · exact exists_90 hc0p hc1p hc2p
  · exact exists_91 hc0p hc1p hc2p
  · exact exists_92 hc0p hc1p hc2p
  · exact exists_93 hc0p hc1p hc2p
  · exact exists_94 hc0p hc1p hc2p
  · exact exists_95 hc0p hc1p hc2p
  · exact exists_96 hc0p hc1p hc2p
  · exact exists_97 hc0p hc1p hc2p
  · exact exists_98 hc0p hc1p hc2p
  · exact exists_99 hc0p hc1p hc2p
  · exact exists_100 hc0p hc1p hc2p
  · exact exists_101 hc0p hc1p hc2p
  · exact exists_102 hc0p hc1p hc2p
  · exact exists_103 hc0p hc1p hc2p
  · exact exists_104 hc0p hc1p hc2p
  · exact exists_105 hc0p hc1p hc2p
  · exact exists_106 hc0p hc1p hc2p
private theorem exists_block_107_126 (p : ℕ) (hlo : 107 ≤ p) (hhi : p ≤ 126) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_107 hc0p hc1p hc2p
  · exact exists_108 hc0p hc1p hc2p
  · exact exists_109 hc0p hc1p hc2p
  · exact exists_110 hc0p hc1p hc2p
  · exact exists_111 hc0p hc1p hc2p
  · exact exists_112 hc0p hc1p hc2p
  · exact exists_113 hc0p hc1p hc2p
  · exact exists_114 hc0p hc1p hc2p
  · exact exists_115 hc0p hc1p hc2p
  · exact exists_116 hc0p hc1p hc2p
  · exact exists_117 hc0p hc1p hc2p
  · exact exists_118 hc0p hc1p hc2p
  · exact exists_119 hc0p hc1p hc2p
  · exact exists_120 hc0p hc1p hc2p
  · exact exists_121 hc0p hc1p hc2p
  · exact exists_122 hc0p hc1p hc2p
  · exact exists_123 hc0p hc1p hc2p
  · exact exists_124 hc0p hc1p hc2p
  · exact exists_125 hc0p hc1p hc2p
  · exact exists_126 hc0p hc1p hc2p
private theorem exists_block_127_146 (p : ℕ) (hlo : 127 ≤ p) (hhi : p ≤ 146) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_127 hc0p hc1p hc2p
  · exact exists_128 hc0p hc1p hc2p
  · exact exists_129 hc0p hc1p hc2p
  · exact exists_130 hc0p hc1p hc2p
  · exact exists_131 hc0p hc1p hc2p
  · exact exists_132 hc0p hc1p hc2p
  · exact exists_133 hc0p hc1p hc2p
  · exact exists_134 hc0p hc1p hc2p
  · exact exists_135 hc0p hc1p hc2p
  · exact exists_136 hc0p hc1p hc2p
  · exact exists_137 hc0p hc1p hc2p
  · exact exists_138 hc0p hc1p hc2p
  · exact exists_139 hc0p hc1p hc2p
  · exact exists_140 hc0p hc1p hc2p
  · exact exists_141 hc0p hc1p hc2p
  · exact exists_142 hc0p hc1p hc2p
  · exact exists_143 hc0p hc1p hc2p
  · exact exists_144 hc0p hc1p hc2p
  · exact exists_145 hc0p hc1p hc2p
  · exact exists_146 hc0p hc1p hc2p
private theorem exists_block_147_166 (p : ℕ) (hlo : 147 ≤ p) (hhi : p ≤ 166) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_147 hc0p hc1p hc2p
  · exact exists_148 hc0p hc1p hc2p
  · exact exists_149 hc0p hc1p hc2p
  · exact exists_150 hc0p hc1p hc2p
  · exact exists_151 hc0p hc1p hc2p
  · exact exists_152 hc0p hc1p hc2p
  · exact exists_153 hc0p hc1p hc2p
  · exact exists_154 hc0p hc1p hc2p
  · exact exists_155 hc0p hc1p hc2p
  · exact exists_156 hc0p hc1p hc2p
  · exact exists_157 hc0p hc1p hc2p
  · exact exists_158 hc0p hc1p hc2p
  · exact exists_159 hc0p hc1p hc2p
  · exact exists_160 hc0p hc1p hc2p
  · exact exists_161 hc0p hc1p hc2p
  · exact exists_162 hc0p hc1p hc2p
  · exact exists_163 hc0p hc1p hc2p
  · exact exists_164 hc0p hc1p hc2p
  · exact exists_165 hc0p hc1p hc2p
  · exact exists_166 hc0p hc1p hc2p
private theorem exists_block_167_186 (p : ℕ) (hlo : 167 ≤ p) (hhi : p ≤ 186) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_167 hc0p hc1p hc2p
  · exact exists_168 hc0p hc1p hc2p
  · exact exists_169 hc0p hc1p hc2p
  · exact exists_170 hc0p hc1p hc2p
  · exact exists_171 hc0p hc1p hc2p
  · exact exists_172 hc0p hc1p hc2p
  · exact exists_173 hc0p hc1p hc2p
  · exact exists_174 hc0p hc1p hc2p
  · exact exists_175 hc0p hc1p hc2p
  · exact exists_176 hc0p hc1p hc2p
  · exact exists_177 hc0p hc1p hc2p
  · exact exists_178 hc0p hc1p hc2p
  · exact exists_179 hc0p hc1p hc2p
  · exact exists_180 hc0p hc1p hc2p
  · exact exists_181 hc0p hc1p hc2p
  · exact exists_182 hc0p hc1p hc2p
  · exact exists_183 hc0p hc1p hc2p
  · exact exists_184 hc0p hc1p hc2p
  · exact exists_185 hc0p hc1p hc2p
  · exact exists_186 hc0p hc1p hc2p
private theorem exists_block_187_206 (p : ℕ) (hlo : 187 ≤ p) (hhi : p ≤ 206) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_187 hc0p hc1p hc2p
  · exact exists_188 hc0p hc1p hc2p
  · exact exists_189 hc0p hc1p hc2p
  · exact exists_190 hc0p hc1p hc2p
  · exact exists_191 hc0p hc1p hc2p
  · exact exists_192 hc0p hc1p hc2p
  · exact exists_193 hc0p hc1p hc2p
  · exact exists_194 hc0p hc1p hc2p
  · exact exists_195 hc0p hc1p hc2p
  · exact exists_196 hc0p hc1p hc2p
  · exact exists_197 hc0p hc1p hc2p
  · exact exists_198 hc0p hc1p hc2p
  · exact exists_199 hc0p hc1p hc2p
  · exact exists_200 hc0p hc1p hc2p
  · exact exists_201 hc0p hc1p hc2p
  · exact exists_202 hc0p hc1p hc2p
  · exact exists_203 hc0p hc1p hc2p
  · exact exists_204 hc0p hc1p hc2p
  · exact exists_205 hc0p hc1p hc2p
  · exact exists_206 hc0p hc1p hc2p
private theorem exists_block_207_226 (p : ℕ) (hlo : 207 ≤ p) (hhi : p ≤ 226) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_207 hc0p hc1p hc2p
  · exact exists_208 hc0p hc1p hc2p
  · exact exists_209 hc0p hc1p hc2p
  · exact exists_210 hc0p hc1p hc2p
  · exact exists_211 hc0p hc1p hc2p
  · exact exists_212 hc0p hc1p hc2p
  · exact exists_213 hc0p hc1p hc2p
  · exact exists_214 hc0p hc1p hc2p
  · exact exists_215 hc0p hc1p hc2p
  · exact exists_216 hc0p hc1p hc2p
  · exact exists_217 hc0p hc1p hc2p
  · exact exists_218 hc0p hc1p hc2p
  · exact exists_219 hc0p hc1p hc2p
  · exact exists_220 hc0p hc1p hc2p
  · exact exists_221 hc0p hc1p hc2p
  · exact exists_222 hc0p hc1p hc2p
  · exact exists_223 hc0p hc1p hc2p
  · exact exists_224 hc0p hc1p hc2p
  · exact exists_225 hc0p hc1p hc2p
  · exact exists_226 hc0p hc1p hc2p
private theorem exists_block_227_246 (p : ℕ) (hlo : 227 ≤ p) (hhi : p ≤ 246) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_227 hc0p hc1p hc2p
  · exact exists_228 hc0p hc1p hc2p
  · exact exists_229 hc0p hc1p hc2p
  · exact exists_230 hc0p hc1p hc2p
  · exact exists_231 hc0p hc1p hc2p
  · exact exists_232 hc0p hc1p hc2p
  · exact exists_233 hc0p hc1p hc2p
  · exact exists_234 hc0p hc1p hc2p
  · exact exists_235 hc0p hc1p hc2p
  · exact exists_236 hc0p hc1p hc2p
  · exact exists_237 hc0p hc1p hc2p
  · exact exists_238 hc0p hc1p hc2p
  · exact exists_239 hc0p hc1p hc2p
  · exact exists_240 hc0p hc1p hc2p
  · exact exists_241 hc0p hc1p hc2p
  · exact exists_242 hc0p hc1p hc2p
  · exact exists_243 hc0p hc1p hc2p
  · exact exists_244 hc0p hc1p hc2p
  · exact exists_245 hc0p hc1p hc2p
  · exact exists_246 hc0p hc1p hc2p
private theorem exists_block_247_266 (p : ℕ) (hlo : 247 ≤ p) (hhi : p ≤ 266) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_247 hc0p hc1p hc2p
  · exact exists_248 hc0p hc1p hc2p
  · exact exists_249 hc0p hc1p hc2p
  · exact exists_250 hc0p hc1p hc2p
  · exact exists_251 hc0p hc1p hc2p
  · exact exists_252 hc0p hc1p hc2p
  · exact exists_253 hc0p hc1p hc2p
  · exact exists_254 hc0p hc1p hc2p
  · exact exists_255 hc0p hc1p hc2p
  · exact exists_256 hc0p hc1p hc2p
  · exact exists_257 hc0p hc1p hc2p
  · exact exists_258 hc0p hc1p hc2p
  · exact exists_259 hc0p hc1p hc2p
  · exact exists_260 hc0p hc1p hc2p
  · exact exists_261 hc0p hc1p hc2p
  · exact exists_262 hc0p hc1p hc2p
  · exact exists_263 hc0p hc1p hc2p
  · exact exists_264 hc0p hc1p hc2p
  · exact exists_265 hc0p hc1p hc2p
  · exact exists_266 hc0p hc1p hc2p
private theorem exists_block_267_286 (p : ℕ) (hlo : 267 ≤ p) (hhi : p ≤ 286) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_267 hc0p hc1p hc2p
  · exact exists_268 hc0p hc1p hc2p
  · exact exists_269 hc0p hc1p hc2p
  · exact exists_270 hc0p hc1p hc2p
  · exact exists_271 hc0p hc1p hc2p
  · exact exists_272 hc0p hc1p hc2p
  · exact exists_273 hc0p hc1p hc2p
  · exact exists_274 hc0p hc1p hc2p
  · exact exists_275 hc0p hc1p hc2p
  · exact exists_276 hc0p hc1p hc2p
  · exact exists_277 hc0p hc1p hc2p
  · exact exists_278 hc0p hc1p hc2p
  · exact exists_279 hc0p hc1p hc2p
  · exact exists_280 hc0p hc1p hc2p
  · exact exists_281 hc0p hc1p hc2p
  · exact exists_282 hc0p hc1p hc2p
  · exact exists_283 hc0p hc1p hc2p
  · exact exists_284 hc0p hc1p hc2p
  · exact exists_285 hc0p hc1p hc2p
  · exact exists_286 hc0p hc1p hc2p
private theorem exists_block_287_306 (p : ℕ) (hlo : 287 ≤ p) (hhi : p ≤ 306) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_287 hc0p hc1p hc2p
  · exact exists_288 hc0p hc1p hc2p
  · exact exists_289 hc0p hc1p hc2p
  · exact exists_290 hc0p hc1p hc2p
  · exact exists_291 hc0p hc1p hc2p
  · exact exists_292 hc0p hc1p hc2p
  · exact exists_293 hc0p hc1p hc2p
  · exact exists_294 hc0p hc1p hc2p
  · exact exists_295 hc0p hc1p hc2p
  · exact exists_296 hc0p hc1p hc2p
  · exact exists_297 hc0p hc1p hc2p
  · exact exists_298 hc0p hc1p hc2p
  · exact exists_299 hc0p hc1p hc2p
  · exact exists_300 hc0p hc1p hc2p
  · exact exists_301 hc0p hc1p hc2p
  · exact exists_302 hc0p hc1p hc2p
  · exact exists_303 hc0p hc1p hc2p
  · exact exists_304 hc0p hc1p hc2p
  · exact exists_305 hc0p hc1p hc2p
  · exact exists_306 hc0p hc1p hc2p
private theorem exists_block_307_326 (p : ℕ) (hlo : 307 ≤ p) (hhi : p ≤ 326) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_307 hc0p hc1p hc2p
  · exact exists_308 hc0p hc1p hc2p
  · exact exists_309 hc0p hc1p hc2p
  · exact exists_310 hc0p hc1p hc2p
  · exact exists_311 hc0p hc1p hc2p
  · exact exists_312 hc0p hc1p hc2p
  · exact exists_313 hc0p hc1p hc2p
  · exact exists_314 hc0p hc1p hc2p
  · exact exists_315 hc0p hc1p hc2p
  · exact exists_316 hc0p hc1p hc2p
  · exact exists_317 hc0p hc1p hc2p
  · exact exists_318 hc0p hc1p hc2p
  · exact exists_319 hc0p hc1p hc2p
  · exact exists_320 hc0p hc1p hc2p
  · exact exists_321 hc0p hc1p hc2p
  · exact exists_322 hc0p hc1p hc2p
  · exact exists_323 hc0p hc1p hc2p
  · exact exists_324 hc0p hc1p hc2p
  · exact exists_325 hc0p hc1p hc2p
  · exact exists_326 hc0p hc1p hc2p
private theorem exists_block_327_346 (p : ℕ) (hlo : 327 ≤ p) (hhi : p ≤ 346) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_327 hc0p hc1p hc2p
  · exact exists_328 hc0p hc1p hc2p
  · exact exists_329 hc0p hc1p hc2p
  · exact exists_330 hc0p hc1p hc2p
  · exact exists_331 hc0p hc1p hc2p
  · exact exists_332 hc0p hc1p hc2p
  · exact exists_333 hc0p hc1p hc2p
  · exact exists_334 hc0p hc1p hc2p
  · exact exists_335 hc0p hc1p hc2p
  · exact exists_336 hc0p hc1p hc2p
  · exact exists_337 hc0p hc1p hc2p
  · exact exists_338 hc0p hc1p hc2p
  · exact exists_339 hc0p hc1p hc2p
  · exact exists_340 hc0p hc1p hc2p
  · exact exists_341 hc0p hc1p hc2p
  · exact exists_342 hc0p hc1p hc2p
  · exact exists_343 hc0p hc1p hc2p
  · exact exists_344 hc0p hc1p hc2p
  · exact exists_345 hc0p hc1p hc2p
  · exact exists_346 hc0p hc1p hc2p
private theorem exists_block_347_366 (p : ℕ) (hlo : 347 ≤ p) (hhi : p ≤ 366) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_347 hc0p hc1p hc2p
  · exact exists_348 hc0p hc1p hc2p
  · exact exists_349 hc0p hc1p hc2p
  · exact exists_350 hc0p hc1p hc2p
  · exact exists_351 hc0p hc1p hc2p
  · exact exists_352 hc0p hc1p hc2p
  · exact exists_353 hc0p hc1p hc2p
  · exact exists_354 hc0p hc1p hc2p
  · exact exists_355 hc0p hc1p hc2p
  · exact exists_356 hc0p hc1p hc2p
  · exact exists_357 hc0p hc1p hc2p
  · exact exists_358 hc0p hc1p hc2p
  · exact exists_359 hc0p hc1p hc2p
  · exact exists_360 hc0p hc1p hc2p
  · exact exists_361 hc0p hc1p hc2p
  · exact exists_362 hc0p hc1p hc2p
  · exact exists_363 hc0p hc1p hc2p
  · exact exists_364 hc0p hc1p hc2p
  · exact exists_365 hc0p hc1p hc2p
  · exact exists_366 hc0p hc1p hc2p
private theorem exists_block_367_386 (p : ℕ) (hlo : 367 ≤ p) (hhi : p ≤ 386) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_367 hc0p hc1p hc2p
  · exact exists_368 hc0p hc1p hc2p
  · exact exists_369 hc0p hc1p hc2p
  · exact exists_370 hc0p hc1p hc2p
  · exact exists_371 hc0p hc1p hc2p
  · exact exists_372 hc0p hc1p hc2p
  · exact exists_373 hc0p hc1p hc2p
  · exact exists_374 hc0p hc1p hc2p
  · exact exists_375 hc0p hc1p hc2p
  · exact exists_376 hc0p hc1p hc2p
  · exact exists_377 hc0p hc1p hc2p
  · exact exists_378 hc0p hc1p hc2p
  · exact exists_379 hc0p hc1p hc2p
  · exact exists_380 hc0p hc1p hc2p
  · exact exists_381 hc0p hc1p hc2p
  · exact exists_382 hc0p hc1p hc2p
  · exact exists_383 hc0p hc1p hc2p
  · exact exists_384 hc0p hc1p hc2p
  · exact exists_385 hc0p hc1p hc2p
  · exact exists_386 hc0p hc1p hc2p
private theorem exists_block_387_406 (p : ℕ) (hlo : 387 ≤ p) (hhi : p ≤ 406) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_387 hc0p hc1p hc2p
  · exact exists_388 hc0p hc1p hc2p
  · exact exists_389 hc0p hc1p hc2p
  · exact exists_390 hc0p hc1p hc2p
  · exact exists_391 hc0p hc1p hc2p
  · exact exists_392 hc0p hc1p hc2p
  · exact exists_393 hc0p hc1p hc2p
  · exact exists_394 hc0p hc1p hc2p
  · exact exists_395 hc0p hc1p hc2p
  · exact exists_396 hc0p hc1p hc2p
  · exact exists_397 hc0p hc1p hc2p
  · exact exists_398 hc0p hc1p hc2p
  · exact exists_399 hc0p hc1p hc2p
  · exact exists_400 hc0p hc1p hc2p
  · exact exists_401 hc0p hc1p hc2p
  · exact exists_402 hc0p hc1p hc2p
  · exact exists_403 hc0p hc1p hc2p
  · exact exists_404 hc0p hc1p hc2p
  · exact exists_405 hc0p hc1p hc2p
  · exact exists_406 hc0p hc1p hc2p
private theorem exists_block_407_426 (p : ℕ) (hlo : 407 ≤ p) (hhi : p ≤ 426) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_407 hc0p hc1p hc2p
  · exact exists_408 hc0p hc1p hc2p
  · exact exists_409 hc0p hc1p hc2p
  · exact exists_410 hc0p hc1p hc2p
  · exact exists_411 hc0p hc1p hc2p
  · exact exists_412 hc0p hc1p hc2p
  · exact exists_413 hc0p hc1p hc2p
  · exact exists_414 hc0p hc1p hc2p
  · exact exists_415 hc0p hc1p hc2p
  · exact exists_416 hc0p hc1p hc2p
  · exact exists_417 hc0p hc1p hc2p
  · exact exists_418 hc0p hc1p hc2p
  · exact exists_419 hc0p hc1p hc2p
  · exact exists_420 hc0p hc1p hc2p
  · exact exists_421 hc0p hc1p hc2p
  · exact exists_422 hc0p hc1p hc2p
  · exact exists_423 hc0p hc1p hc2p
  · exact exists_424 hc0p hc1p hc2p
  · exact exists_425 hc0p hc1p hc2p
  · exact exists_426 hc0p hc1p hc2p
private theorem exists_block_427_446 (p : ℕ) (hlo : 427 ≤ p) (hhi : p ≤ 446) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_427 hc0p hc1p hc2p
  · exact exists_428 hc0p hc1p hc2p
  · exact exists_429 hc0p hc1p hc2p
  · exact exists_430 hc0p hc1p hc2p
  · exact exists_431 hc0p hc1p hc2p
  · exact exists_432 hc0p hc1p hc2p
  · exact exists_433 hc0p hc1p hc2p
  · exact exists_434 hc0p hc1p hc2p
  · exact exists_435 hc0p hc1p hc2p
  · exact exists_436 hc0p hc1p hc2p
  · exact exists_437 hc0p hc1p hc2p
  · exact exists_438 hc0p hc1p hc2p
  · exact exists_439 hc0p hc1p hc2p
  · exact exists_440 hc0p hc1p hc2p
  · exact exists_441 hc0p hc1p hc2p
  · exact exists_442 hc0p hc1p hc2p
  · exact exists_443 hc0p hc1p hc2p
  · exact exists_444 hc0p hc1p hc2p
  · exact exists_445 hc0p hc1p hc2p
  · exact exists_446 hc0p hc1p hc2p
private theorem exists_block_447_466 (p : ℕ) (hlo : 447 ≤ p) (hhi : p ≤ 466) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_447 hc0p hc1p hc2p
  · exact exists_448 hc0p hc1p hc2p
  · exact exists_449 hc0p hc1p hc2p
  · exact exists_450 hc0p hc1p hc2p
  · exact exists_451 hc0p hc1p hc2p
  · exact exists_452 hc0p hc1p hc2p
  · exact exists_453 hc0p hc1p hc2p
  · exact exists_454 hc0p hc1p hc2p
  · exact exists_455 hc0p hc1p hc2p
  · exact exists_456 hc0p hc1p hc2p
  · exact exists_457 hc0p hc1p hc2p
  · exact exists_458 hc0p hc1p hc2p
  · exact exists_459 hc0p hc1p hc2p
  · exact exists_460 hc0p hc1p hc2p
  · exact exists_461 hc0p hc1p hc2p
  · exact exists_462 hc0p hc1p hc2p
  · exact exists_463 hc0p hc1p hc2p
  · exact exists_464 hc0p hc1p hc2p
  · exact exists_465 hc0p hc1p hc2p
  · exact exists_466 hc0p hc1p hc2p
private theorem exists_block_467_486 (p : ℕ) (hlo : 467 ≤ p) (hhi : p ≤ 486) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_467 hc0p hc1p hc2p
  · exact exists_468 hc0p hc1p hc2p
  · exact exists_469 hc0p hc1p hc2p
  · exact exists_470 hc0p hc1p hc2p
  · exact exists_471 hc0p hc1p hc2p
  · exact exists_472 hc0p hc1p hc2p
  · exact exists_473 hc0p hc1p hc2p
  · exact exists_474 hc0p hc1p hc2p
  · exact exists_475 hc0p hc1p hc2p
  · exact exists_476 hc0p hc1p hc2p
  · exact exists_477 hc0p hc1p hc2p
  · exact exists_478 hc0p hc1p hc2p
  · exact exists_479 hc0p hc1p hc2p
  · exact exists_480 hc0p hc1p hc2p
  · exact exists_481 hc0p hc1p hc2p
  · exact exists_482 hc0p hc1p hc2p
  · exact exists_483 hc0p hc1p hc2p
  · exact exists_484 hc0p hc1p hc2p
  · exact exists_485 hc0p hc1p hc2p
  · exact exists_486 hc0p hc1p hc2p
private theorem exists_block_487_506 (p : ℕ) (hlo : 487 ≤ p) (hhi : p ≤ 506) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_487 hc0p hc1p hc2p
  · exact exists_488 hc0p hc1p hc2p
  · exact exists_489 hc0p hc1p hc2p
  · exact exists_490 hc0p hc1p hc2p
  · exact exists_491 hc0p hc1p hc2p
  · exact exists_492 hc0p hc1p hc2p
  · exact exists_493 hc0p hc1p hc2p
  · exact exists_494 hc0p hc1p hc2p
  · exact exists_495 hc0p hc1p hc2p
  · exact exists_496 hc0p hc1p hc2p
  · exact exists_497 hc0p hc1p hc2p
  · exact exists_498 hc0p hc1p hc2p
  · exact exists_499 hc0p hc1p hc2p
  · exact exists_500 hc0p hc1p hc2p
  · exact exists_501 hc0p hc1p hc2p
  · exact exists_502 hc0p hc1p hc2p
  · exact exists_503 hc0p hc1p hc2p
  · exact exists_504 hc0p hc1p hc2p
  · exact exists_505 hc0p hc1p hc2p
  · exact exists_506 hc0p hc1p hc2p
private theorem exists_block_507_526 (p : ℕ) (hlo : 507 ≤ p) (hhi : p ≤ 526) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_507 hc0p hc1p hc2p
  · exact exists_508 hc0p hc1p hc2p
  · exact exists_509 hc0p hc1p hc2p
  · exact exists_510 hc0p hc1p hc2p
  · exact exists_511 hc0p hc1p hc2p
  · exact exists_512 hc0p hc1p hc2p
  · exact exists_513 hc0p hc1p hc2p
  · exact exists_514 hc0p hc1p hc2p
  · exact exists_515 hc0p hc1p hc2p
  · exact exists_516 hc0p hc1p hc2p
  · exact exists_517 hc0p hc1p hc2p
  · exact exists_518 hc0p hc1p hc2p
  · exact exists_519 hc0p hc1p hc2p
  · exact exists_520 hc0p hc1p hc2p
  · exact exists_521 hc0p hc1p hc2p
  · exact exists_522 hc0p hc1p hc2p
  · exact exists_523 hc0p hc1p hc2p
  · exact exists_524 hc0p hc1p hc2p
  · exact exists_525 hc0p hc1p hc2p
  · exact exists_526 hc0p hc1p hc2p
private theorem exists_block_527_546 (p : ℕ) (hlo : 527 ≤ p) (hhi : p ≤ 546) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_527 hc0p hc1p hc2p
  · exact exists_528 hc0p hc1p hc2p
  · exact exists_529 hc0p hc1p hc2p
  · exact exists_530 hc0p hc1p hc2p
  · exact exists_531 hc0p hc1p hc2p
  · exact exists_532 hc0p hc1p hc2p
  · exact exists_533 hc0p hc1p hc2p
  · exact exists_534 hc0p hc1p hc2p
  · exact exists_535 hc0p hc1p hc2p
  · exact exists_536 hc0p hc1p hc2p
  · exact exists_537 hc0p hc1p hc2p
  · exact exists_538 hc0p hc1p hc2p
  · exact exists_539 hc0p hc1p hc2p
  · exact exists_540 hc0p hc1p hc2p
  · exact exists_541 hc0p hc1p hc2p
  · exact exists_542 hc0p hc1p hc2p
  · exact exists_543 hc0p hc1p hc2p
  · exact exists_544 hc0p hc1p hc2p
  · exact exists_545 hc0p hc1p hc2p
  · exact exists_546 hc0p hc1p hc2p
private theorem exists_block_547_566 (p : ℕ) (hlo : 547 ≤ p) (hhi : p ≤ 566) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_547 hc0p hc1p hc2p
  · exact exists_548 hc0p hc1p hc2p
  · exact exists_549 hc0p hc1p hc2p
  · exact exists_550 hc0p hc1p hc2p
  · exact exists_551 hc0p hc1p hc2p
  · exact exists_552 hc0p hc1p hc2p
  · exact exists_553 hc0p hc1p hc2p
  · exact exists_554 hc0p hc1p hc2p
  · exact exists_555 hc0p hc1p hc2p
  · exact exists_556 hc0p hc1p hc2p
  · exact exists_557 hc0p hc1p hc2p
  · exact exists_558 hc0p hc1p hc2p
  · exact exists_559 hc0p hc1p hc2p
  · exact exists_560 hc0p hc1p hc2p
  · exact exists_561 hc0p hc1p hc2p
  · exact exists_562 hc0p hc1p hc2p
  · exact exists_563 hc0p hc1p hc2p
  · exact exists_564 hc0p hc1p hc2p
  · exact exists_565 hc0p hc1p hc2p
  · exact exists_566 hc0p hc1p hc2p
private theorem exists_block_567_586 (p : ℕ) (hlo : 567 ≤ p) (hhi : p ≤ 586) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_567 hc0p hc1p hc2p
  · exact exists_568 hc0p hc1p hc2p
  · exact exists_569 hc0p hc1p hc2p
  · exact exists_570 hc0p hc1p hc2p
  · exact exists_571 hc0p hc1p hc2p
  · exact exists_572 hc0p hc1p hc2p
  · exact exists_573 hc0p hc1p hc2p
  · exact exists_574 hc0p hc1p hc2p
  · exact exists_575 hc0p hc1p hc2p
  · exact exists_576 hc0p hc1p hc2p
  · exact exists_577 hc0p hc1p hc2p
  · exact exists_578 hc0p hc1p hc2p
  · exact exists_579 hc0p hc1p hc2p
  · exact exists_580 hc0p hc1p hc2p
  · exact exists_581 hc0p hc1p hc2p
  · exact exists_582 hc0p hc1p hc2p
  · exact exists_583 hc0p hc1p hc2p
  · exact exists_584 hc0p hc1p hc2p
  · exact exists_585 hc0p hc1p hc2p
  · exact exists_586 hc0p hc1p hc2p
private theorem exists_block_587_606 (p : ℕ) (hlo : 587 ≤ p) (hhi : p ≤ 606) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_587 hc0p hc1p hc2p
  · exact exists_588 hc0p hc1p hc2p
  · exact exists_589 hc0p hc1p hc2p
  · exact exists_590 hc0p hc1p hc2p
  · exact exists_591 hc0p hc1p hc2p
  · exact exists_592 hc0p hc1p hc2p
  · exact exists_593 hc0p hc1p hc2p
  · exact exists_594 hc0p hc1p hc2p
  · exact exists_595 hc0p hc1p hc2p
  · exact exists_596 hc0p hc1p hc2p
  · exact exists_597 hc0p hc1p hc2p
  · exact exists_598 hc0p hc1p hc2p
  · exact exists_599 hc0p hc1p hc2p
  · exact exists_600 hc0p hc1p hc2p
  · exact exists_601 hc0p hc1p hc2p
  · exact exists_602 hc0p hc1p hc2p
  · exact exists_603 hc0p hc1p hc2p
  · exact exists_604 hc0p hc1p hc2p
  · exact exists_605 hc0p hc1p hc2p
  · exact exists_606 hc0p hc1p hc2p
private theorem exists_block_607_626 (p : ℕ) (hlo : 607 ≤ p) (hhi : p ≤ 626) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_607 hc0p hc1p hc2p
  · exact exists_608 hc0p hc1p hc2p
  · exact exists_609 hc0p hc1p hc2p
  · exact exists_610 hc0p hc1p hc2p
  · exact exists_611 hc0p hc1p hc2p
  · exact exists_612 hc0p hc1p hc2p
  · exact exists_613 hc0p hc1p hc2p
  · exact exists_614 hc0p hc1p hc2p
  · exact exists_615 hc0p hc1p hc2p
  · exact exists_616 hc0p hc1p hc2p
  · exact exists_617 hc0p hc1p hc2p
  · exact exists_618 hc0p hc1p hc2p
  · exact exists_619 hc0p hc1p hc2p
  · exact exists_620 hc0p hc1p hc2p
  · exact exists_621 hc0p hc1p hc2p
  · exact exists_622 hc0p hc1p hc2p
  · exact exists_623 hc0p hc1p hc2p
  · exact exists_624 hc0p hc1p hc2p
  · exact exists_625 hc0p hc1p hc2p
  · exact exists_626 hc0p hc1p hc2p
private theorem exists_block_627_646 (p : ℕ) (hlo : 627 ≤ p) (hhi : p ≤ 646) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_627 hc0p hc1p hc2p
  · exact exists_628 hc0p hc1p hc2p
  · exact exists_629 hc0p hc1p hc2p
  · exact exists_630 hc0p hc1p hc2p
  · exact exists_631 hc0p hc1p hc2p
  · exact exists_632 hc0p hc1p hc2p
  · exact exists_633 hc0p hc1p hc2p
  · exact exists_634 hc0p hc1p hc2p
  · exact exists_635 hc0p hc1p hc2p
  · exact exists_636 hc0p hc1p hc2p
  · exact exists_637 hc0p hc1p hc2p
  · exact exists_638 hc0p hc1p hc2p
  · exact exists_639 hc0p hc1p hc2p
  · exact exists_640 hc0p hc1p hc2p
  · exact exists_641 hc0p hc1p hc2p
  · exact exists_642 hc0p hc1p hc2p
  · exact exists_643 hc0p hc1p hc2p
  · exact exists_644 hc0p hc1p hc2p
  · exact exists_645 hc0p hc1p hc2p
  · exact exists_646 hc0p hc1p hc2p
private theorem exists_block_647_666 (p : ℕ) (hlo : 647 ≤ p) (hhi : p ≤ 666) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_647 hc0p hc1p hc2p
  · exact exists_648 hc0p hc1p hc2p
  · exact exists_649 hc0p hc1p hc2p
  · exact exists_650 hc0p hc1p hc2p
  · exact exists_651 hc0p hc1p hc2p
  · exact exists_652 hc0p hc1p hc2p
  · exact exists_653 hc0p hc1p hc2p
  · exact exists_654 hc0p hc1p hc2p
  · exact exists_655 hc0p hc1p hc2p
  · exact exists_656 hc0p hc1p hc2p
  · exact exists_657 hc0p hc1p hc2p
  · exact exists_658 hc0p hc1p hc2p
  · exact exists_659 hc0p hc1p hc2p
  · exact exists_660 hc0p hc1p hc2p
  · exact exists_661 hc0p hc1p hc2p
  · exact exists_662 hc0p hc1p hc2p
  · exact exists_663 hc0p hc1p hc2p
  · exact exists_664 hc0p hc1p hc2p
  · exact exists_665 hc0p hc1p hc2p
  · exact exists_666 hc0p hc1p hc2p
private theorem exists_block_667_686 (p : ℕ) (hlo : 667 ≤ p) (hhi : p ≤ 686) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_667 hc0p hc1p hc2p
  · exact exists_668 hc0p hc1p hc2p
  · exact exists_669 hc0p hc1p hc2p
  · exact exists_670 hc0p hc1p hc2p
  · exact exists_671 hc0p hc1p hc2p
  · exact exists_672 hc0p hc1p hc2p
  · exact exists_673 hc0p hc1p hc2p
  · exact exists_674 hc0p hc1p hc2p
  · exact exists_675 hc0p hc1p hc2p
  · exact exists_676 hc0p hc1p hc2p
  · exact exists_677 hc0p hc1p hc2p
  · exact exists_678 hc0p hc1p hc2p
  · exact exists_679 hc0p hc1p hc2p
  · exact exists_680 hc0p hc1p hc2p
  · exact exists_681 hc0p hc1p hc2p
  · exact exists_682 hc0p hc1p hc2p
  · exact exists_683 hc0p hc1p hc2p
  · exact exists_684 hc0p hc1p hc2p
  · exact exists_685 hc0p hc1p hc2p
  · exact exists_686 hc0p hc1p hc2p
private theorem exists_block_687_706 (p : ℕ) (hlo : 687 ≤ p) (hhi : p ≤ 706) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_687 hc0p hc1p hc2p
  · exact exists_688 hc0p hc1p hc2p
  · exact exists_689 hc0p hc1p hc2p
  · exact exists_690 hc0p hc1p hc2p
  · exact exists_691 hc0p hc1p hc2p
  · exact exists_692 hc0p hc1p hc2p
  · exact exists_693 hc0p hc1p hc2p
  · exact exists_694 hc0p hc1p hc2p
  · exact exists_695 hc0p hc1p hc2p
  · exact exists_696 hc0p hc1p hc2p
  · exact exists_697 hc0p hc1p hc2p
  · exact exists_698 hc0p hc1p hc2p
  · exact exists_699 hc0p hc1p hc2p
  · exact exists_700 hc0p hc1p hc2p
  · exact exists_701 hc0p hc1p hc2p
  · exact exists_702 hc0p hc1p hc2p
  · exact exists_703 hc0p hc1p hc2p
  · exact exists_704 hc0p hc1p hc2p
  · exact exists_705 hc0p hc1p hc2p
  · exact exists_706 hc0p hc1p hc2p
private theorem exists_block_707_726 (p : ℕ) (hlo : 707 ≤ p) (hhi : p ≤ 726) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_707 hc0p hc1p hc2p
  · exact exists_708 hc0p hc1p hc2p
  · exact exists_709 hc0p hc1p hc2p
  · exact exists_710 hc0p hc1p hc2p
  · exact exists_711 hc0p hc1p hc2p
  · exact exists_712 hc0p hc1p hc2p
  · exact exists_713 hc0p hc1p hc2p
  · exact exists_714 hc0p hc1p hc2p
  · exact exists_715 hc0p hc1p hc2p
  · exact exists_716 hc0p hc1p hc2p
  · exact exists_717 hc0p hc1p hc2p
  · exact exists_718 hc0p hc1p hc2p
  · exact exists_719 hc0p hc1p hc2p
  · exact exists_720 hc0p hc1p hc2p
  · exact exists_721 hc0p hc1p hc2p
  · exact exists_722 hc0p hc1p hc2p
  · exact exists_723 hc0p hc1p hc2p
  · exact exists_724 hc0p hc1p hc2p
  · exact exists_725 hc0p hc1p hc2p
  · exact exists_726 hc0p hc1p hc2p
private theorem exists_block_727_746 (p : ℕ) (hlo : 727 ≤ p) (hhi : p ≤ 746) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_727 hc0p hc1p hc2p
  · exact exists_728 hc0p hc1p hc2p
  · exact exists_729 hc0p hc1p hc2p
  · exact exists_730 hc0p hc1p hc2p
  · exact exists_731 hc0p hc1p hc2p
  · exact exists_732 hc0p hc1p hc2p
  · exact exists_733 hc0p hc1p hc2p
  · exact exists_734 hc0p hc1p hc2p
  · exact exists_735 hc0p hc1p hc2p
  · exact exists_736 hc0p hc1p hc2p
  · exact exists_737 hc0p hc1p hc2p
  · exact exists_738 hc0p hc1p hc2p
  · exact exists_739 hc0p hc1p hc2p
  · exact exists_740 hc0p hc1p hc2p
  · exact exists_741 hc0p hc1p hc2p
  · exact exists_742 hc0p hc1p hc2p
  · exact exists_743 hc0p hc1p hc2p
  · exact exists_744 hc0p hc1p hc2p
  · exact exists_745 hc0p hc1p hc2p
  · exact exists_746 hc0p hc1p hc2p
private theorem exists_block_747_766 (p : ℕ) (hlo : 747 ≤ p) (hhi : p ≤ 766) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_747 hc0p hc1p hc2p
  · exact exists_748 hc0p hc1p hc2p
  · exact exists_749 hc0p hc1p hc2p
  · exact exists_750 hc0p hc1p hc2p
  · exact exists_751 hc0p hc1p hc2p
  · exact exists_752 hc0p hc1p hc2p
  · exact exists_753 hc0p hc1p hc2p
  · exact exists_754 hc0p hc1p hc2p
  · exact exists_755 hc0p hc1p hc2p
  · exact exists_756 hc0p hc1p hc2p
  · exact exists_757 hc0p hc1p hc2p
  · exact exists_758 hc0p hc1p hc2p
  · exact exists_759 hc0p hc1p hc2p
  · exact exists_760 hc0p hc1p hc2p
  · exact exists_761 hc0p hc1p hc2p
  · exact exists_762 hc0p hc1p hc2p
  · exact exists_763 hc0p hc1p hc2p
  · exact exists_764 hc0p hc1p hc2p
  · exact exists_765 hc0p hc1p hc2p
  · exact exists_766 hc0p hc1p hc2p
private theorem exists_block_767_786 (p : ℕ) (hlo : 767 ≤ p) (hhi : p ≤ 786) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_767 hc0p hc1p hc2p
  · exact exists_768 hc0p hc1p hc2p
  · exact exists_769 hc0p hc1p hc2p
  · exact exists_770 hc0p hc1p hc2p
  · exact exists_771 hc0p hc1p hc2p
  · exact exists_772 hc0p hc1p hc2p
  · exact exists_773 hc0p hc1p hc2p
  · exact exists_774 hc0p hc1p hc2p
  · exact exists_775 hc0p hc1p hc2p
  · exact exists_776 hc0p hc1p hc2p
  · exact exists_777 hc0p hc1p hc2p
  · exact exists_778 hc0p hc1p hc2p
  · exact exists_779 hc0p hc1p hc2p
  · exact exists_780 hc0p hc1p hc2p
  · exact exists_781 hc0p hc1p hc2p
  · exact exists_782 hc0p hc1p hc2p
  · exact exists_783 hc0p hc1p hc2p
  · exact exists_784 hc0p hc1p hc2p
  · exact exists_785 hc0p hc1p hc2p
  · exact exists_786 hc0p hc1p hc2p
private theorem exists_block_787_806 (p : ℕ) (hlo : 787 ≤ p) (hhi : p ≤ 806) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_787 hc0p hc1p hc2p
  · exact exists_788 hc0p hc1p hc2p
  · exact exists_789 hc0p hc1p hc2p
  · exact exists_790 hc0p hc1p hc2p
  · exact exists_791 hc0p hc1p hc2p
  · exact exists_792 hc0p hc1p hc2p
  · exact exists_793 hc0p hc1p hc2p
  · exact exists_794 hc0p hc1p hc2p
  · exact exists_795 hc0p hc1p hc2p
  · exact exists_796 hc0p hc1p hc2p
  · exact exists_797 hc0p hc1p hc2p
  · exact exists_798 hc0p hc1p hc2p
  · exact exists_799 hc0p hc1p hc2p
  · exact exists_800 hc0p hc1p hc2p
  · exact exists_801 hc0p hc1p hc2p
  · exact exists_802 hc0p hc1p hc2p
  · exact exists_803 hc0p hc1p hc2p
  · exact exists_804 hc0p hc1p hc2p
  · exact exists_805 hc0p hc1p hc2p
  · exact exists_806 hc0p hc1p hc2p
private theorem exists_block_807_826 (p : ℕ) (hlo : 807 ≤ p) (hhi : p ≤ 826) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_807 hc0p hc1p hc2p
  · exact exists_808 hc0p hc1p hc2p
  · exact exists_809 hc0p hc1p hc2p
  · exact exists_810 hc0p hc1p hc2p
  · exact exists_811 hc0p hc1p hc2p
  · exact exists_812 hc0p hc1p hc2p
  · exact exists_813 hc0p hc1p hc2p
  · exact exists_814 hc0p hc1p hc2p
  · exact exists_815 hc0p hc1p hc2p
  · exact exists_816 hc0p hc1p hc2p
  · exact exists_817 hc0p hc1p hc2p
  · exact exists_818 hc0p hc1p hc2p
  · exact exists_819 hc0p hc1p hc2p
  · exact exists_820 hc0p hc1p hc2p
  · exact exists_821 hc0p hc1p hc2p
  · exact exists_822 hc0p hc1p hc2p
  · exact exists_823 hc0p hc1p hc2p
  · exact exists_824 hc0p hc1p hc2p
  · exact exists_825 hc0p hc1p hc2p
  · exact exists_826 hc0p hc1p hc2p
private theorem exists_block_827_846 (p : ℕ) (hlo : 827 ≤ p) (hhi : p ≤ 846) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_827 hc0p hc1p hc2p
  · exact exists_828 hc0p hc1p hc2p
  · exact exists_829 hc0p hc1p hc2p
  · exact exists_830 hc0p hc1p hc2p
  · exact exists_831 hc0p hc1p hc2p
  · exact exists_832 hc0p hc1p hc2p
  · exact exists_833 hc0p hc1p hc2p
  · exact exists_834 hc0p hc1p hc2p
  · exact exists_835 hc0p hc1p hc2p
  · exact exists_836 hc0p hc1p hc2p
  · exact exists_837 hc0p hc1p hc2p
  · exact exists_838 hc0p hc1p hc2p
  · exact exists_839 hc0p hc1p hc2p
  · exact exists_840 hc0p hc1p hc2p
  · exact exists_841 hc0p hc1p hc2p
  · exact exists_842 hc0p hc1p hc2p
  · exact exists_843 hc0p hc1p hc2p
  · exact exists_844 hc0p hc1p hc2p
  · exact exists_845 hc0p hc1p hc2p
  · exact exists_846 hc0p hc1p hc2p
private theorem exists_block_847_866 (p : ℕ) (hlo : 847 ≤ p) (hhi : p ≤ 866) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_847 hc0p hc1p hc2p
  · exact exists_848 hc0p hc1p hc2p
  · exact exists_849 hc0p hc1p hc2p
  · exact exists_850 hc0p hc1p hc2p
  · exact exists_851 hc0p hc1p hc2p
  · exact exists_852 hc0p hc1p hc2p
  · exact exists_853 hc0p hc1p hc2p
  · exact exists_854 hc0p hc1p hc2p
  · exact exists_855 hc0p hc1p hc2p
  · exact exists_856 hc0p hc1p hc2p
  · exact exists_857 hc0p hc1p hc2p
  · exact exists_858 hc0p hc1p hc2p
  · exact exists_859 hc0p hc1p hc2p
  · exact exists_860 hc0p hc1p hc2p
  · exact exists_861 hc0p hc1p hc2p
  · exact exists_862 hc0p hc1p hc2p
  · exact exists_863 hc0p hc1p hc2p
  · exact exists_864 hc0p hc1p hc2p
  · exact exists_865 hc0p hc1p hc2p
  · exact exists_866 hc0p hc1p hc2p
private theorem exists_block_867_886 (p : ℕ) (hlo : 867 ≤ p) (hhi : p ≤ 886) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_867 hc0p hc1p hc2p
  · exact exists_868 hc0p hc1p hc2p
  · exact exists_869 hc0p hc1p hc2p
  · exact exists_870 hc0p hc1p hc2p
  · exact exists_871 hc0p hc1p hc2p
  · exact exists_872 hc0p hc1p hc2p
  · exact exists_873 hc0p hc1p hc2p
  · exact exists_874 hc0p hc1p hc2p
  · exact exists_875 hc0p hc1p hc2p
  · exact exists_876 hc0p hc1p hc2p
  · exact exists_877 hc0p hc1p hc2p
  · exact exists_878 hc0p hc1p hc2p
  · exact exists_879 hc0p hc1p hc2p
  · exact exists_880 hc0p hc1p hc2p
  · exact exists_881 hc0p hc1p hc2p
  · exact exists_882 hc0p hc1p hc2p
  · exact exists_883 hc0p hc1p hc2p
  · exact exists_884 hc0p hc1p hc2p
  · exact exists_885 hc0p hc1p hc2p
  · exact exists_886 hc0p hc1p hc2p
private theorem exists_block_887_906 (p : ℕ) (hlo : 887 ≤ p) (hhi : p ≤ 906) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_887 hc0p hc1p hc2p
  · exact exists_888 hc0p hc1p hc2p
  · exact exists_889 hc0p hc1p hc2p
  · exact exists_890 hc0p hc1p hc2p
  · exact exists_891 hc0p hc1p hc2p
  · exact exists_892 hc0p hc1p hc2p
  · exact exists_893 hc0p hc1p hc2p
  · exact exists_894 hc0p hc1p hc2p
  · exact exists_895 hc0p hc1p hc2p
  · exact exists_896 hc0p hc1p hc2p
  · exact exists_897 hc0p hc1p hc2p
  · exact exists_898 hc0p hc1p hc2p
  · exact exists_899 hc0p hc1p hc2p
  · exact exists_900 hc0p hc1p hc2p
  · exact exists_901 hc0p hc1p hc2p
  · exact exists_902 hc0p hc1p hc2p
  · exact exists_903 hc0p hc1p hc2p
  · exact exists_904 hc0p hc1p hc2p
  · exact exists_905 hc0p hc1p hc2p
  · exact exists_906 hc0p hc1p hc2p
private theorem exists_block_907_926 (p : ℕ) (hlo : 907 ≤ p) (hhi : p ≤ 926) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_907 hc0p hc1p hc2p
  · exact exists_908 hc0p hc1p hc2p
  · exact exists_909 hc0p hc1p hc2p
  · exact exists_910 hc0p hc1p hc2p
  · exact exists_911 hc0p hc1p hc2p
  · exact exists_912 hc0p hc1p hc2p
  · exact exists_913 hc0p hc1p hc2p
  · exact exists_914 hc0p hc1p hc2p
  · exact exists_915 hc0p hc1p hc2p
  · exact exists_916 hc0p hc1p hc2p
  · exact exists_917 hc0p hc1p hc2p
  · exact exists_918 hc0p hc1p hc2p
  · exact exists_919 hc0p hc1p hc2p
  · exact exists_920 hc0p hc1p hc2p
  · exact exists_921 hc0p hc1p hc2p
  · exact exists_922 hc0p hc1p hc2p
  · exact exists_923 hc0p hc1p hc2p
  · exact exists_924 hc0p hc1p hc2p
  · exact exists_925 hc0p hc1p hc2p
  · exact exists_926 hc0p hc1p hc2p
private theorem exists_block_927_946 (p : ℕ) (hlo : 927 ≤ p) (hhi : p ≤ 946) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_927 hc0p hc1p hc2p
  · exact exists_928 hc0p hc1p hc2p
  · exact exists_929 hc0p hc1p hc2p
  · exact exists_930 hc0p hc1p hc2p
  · exact exists_931 hc0p hc1p hc2p
  · exact exists_932 hc0p hc1p hc2p
  · exact exists_933 hc0p hc1p hc2p
  · exact exists_934 hc0p hc1p hc2p
  · exact exists_935 hc0p hc1p hc2p
  · exact exists_936 hc0p hc1p hc2p
  · exact exists_937 hc0p hc1p hc2p
  · exact exists_938 hc0p hc1p hc2p
  · exact exists_939 hc0p hc1p hc2p
  · exact exists_940 hc0p hc1p hc2p
  · exact exists_941 hc0p hc1p hc2p
  · exact exists_942 hc0p hc1p hc2p
  · exact exists_943 hc0p hc1p hc2p
  · exact exists_944 hc0p hc1p hc2p
  · exact exists_945 hc0p hc1p hc2p
  · exact exists_946 hc0p hc1p hc2p
private theorem exists_block_947_966 (p : ℕ) (hlo : 947 ≤ p) (hhi : p ≤ 966) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_947 hc0p hc1p hc2p
  · exact exists_948 hc0p hc1p hc2p
  · exact exists_949 hc0p hc1p hc2p
  · exact exists_950 hc0p hc1p hc2p
  · exact exists_951 hc0p hc1p hc2p
  · exact exists_952 hc0p hc1p hc2p
  · exact exists_953 hc0p hc1p hc2p
  · exact exists_954 hc0p hc1p hc2p
  · exact exists_955 hc0p hc1p hc2p
  · exact exists_956 hc0p hc1p hc2p
  · exact exists_957 hc0p hc1p hc2p
  · exact exists_958 hc0p hc1p hc2p
  · exact exists_959 hc0p hc1p hc2p
  · exact exists_960 hc0p hc1p hc2p
  · exact exists_961 hc0p hc1p hc2p
  · exact exists_962 hc0p hc1p hc2p
  · exact exists_963 hc0p hc1p hc2p
  · exact exists_964 hc0p hc1p hc2p
  · exact exists_965 hc0p hc1p hc2p
  · exact exists_966 hc0p hc1p hc2p
private theorem exists_block_967_986 (p : ℕ) (hlo : 967 ≤ p) (hhi : p ≤ 986) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_967 hc0p hc1p hc2p
  · exact exists_968 hc0p hc1p hc2p
  · exact exists_969 hc0p hc1p hc2p
  · exact exists_970 hc0p hc1p hc2p
  · exact exists_971 hc0p hc1p hc2p
  · exact exists_972 hc0p hc1p hc2p
  · exact exists_973 hc0p hc1p hc2p
  · exact exists_974 hc0p hc1p hc2p
  · exact exists_975 hc0p hc1p hc2p
  · exact exists_976 hc0p hc1p hc2p
  · exact exists_977 hc0p hc1p hc2p
  · exact exists_978 hc0p hc1p hc2p
  · exact exists_979 hc0p hc1p hc2p
  · exact exists_980 hc0p hc1p hc2p
  · exact exists_981 hc0p hc1p hc2p
  · exact exists_982 hc0p hc1p hc2p
  · exact exists_983 hc0p hc1p hc2p
  · exact exists_984 hc0p hc1p hc2p
  · exact exists_985 hc0p hc1p hc2p
  · exact exists_986 hc0p hc1p hc2p
private theorem exists_block_987_1006 (p : ℕ) (hlo : 987 ≤ p) (hhi : p ≤ 1006) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_987 hc0p hc1p hc2p
  · exact exists_988 hc0p hc1p hc2p
  · exact exists_989 hc0p hc1p hc2p
  · exact exists_990 hc0p hc1p hc2p
  · exact exists_991 hc0p hc1p hc2p
  · exact exists_992 hc0p hc1p hc2p
  · exact exists_993 hc0p hc1p hc2p
  · exact exists_994 hc0p hc1p hc2p
  · exact exists_995 hc0p hc1p hc2p
  · exact exists_996 hc0p hc1p hc2p
  · exact exists_997 hc0p hc1p hc2p
  · exact exists_998 hc0p hc1p hc2p
  · exact exists_999 hc0p hc1p hc2p
  · exact exists_1000 hc0p hc1p hc2p
  · exact exists_1001 hc0p hc1p hc2p
  · exact exists_1002 hc0p hc1p hc2p
  · exact exists_1003 hc0p hc1p hc2p
  · exact exists_1004 hc0p hc1p hc2p
  · exact exists_1005 hc0p hc1p hc2p
  · exact exists_1006 hc0p hc1p hc2p
private theorem exists_block_1007_1026 (p : ℕ) (hlo : 1007 ≤ p) (hhi : p ≤ 1026) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1007 hc0p hc1p hc2p
  · exact exists_1008 hc0p hc1p hc2p
  · exact exists_1009 hc0p hc1p hc2p
  · exact exists_1010 hc0p hc1p hc2p
  · exact exists_1011 hc0p hc1p hc2p
  · exact exists_1012 hc0p hc1p hc2p
  · exact exists_1013 hc0p hc1p hc2p
  · exact exists_1014 hc0p hc1p hc2p
  · exact exists_1015 hc0p hc1p hc2p
  · exact exists_1016 hc0p hc1p hc2p
  · exact exists_1017 hc0p hc1p hc2p
  · exact exists_1018 hc0p hc1p hc2p
  · exact exists_1019 hc0p hc1p hc2p
  · exact exists_1020 hc0p hc1p hc2p
  · exact exists_1021 hc0p hc1p hc2p
  · exact exists_1022 hc0p hc1p hc2p
  · exact exists_1023 hc0p hc1p hc2p
  · exact exists_1024 hc0p hc1p hc2p
  · exact exists_1025 hc0p hc1p hc2p
  · exact exists_1026 hc0p hc1p hc2p
private theorem exists_block_1027_1046 (p : ℕ) (hlo : 1027 ≤ p) (hhi : p ≤ 1046) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1027 hc0p hc1p hc2p
  · exact exists_1028 hc0p hc1p hc2p
  · exact exists_1029 hc0p hc1p hc2p
  · exact exists_1030 hc0p hc1p hc2p
  · exact exists_1031 hc0p hc1p hc2p
  · exact exists_1032 hc0p hc1p hc2p
  · exact exists_1033 hc0p hc1p hc2p
  · exact exists_1034 hc0p hc1p hc2p
  · exact exists_1035 hc0p hc1p hc2p
  · exact exists_1036 hc0p hc1p hc2p
  · exact exists_1037 hc0p hc1p hc2p
  · exact exists_1038 hc0p hc1p hc2p
  · exact exists_1039 hc0p hc1p hc2p
  · exact exists_1040 hc0p hc1p hc2p
  · exact exists_1041 hc0p hc1p hc2p
  · exact exists_1042 hc0p hc1p hc2p
  · exact exists_1043 hc0p hc1p hc2p
  · exact exists_1044 hc0p hc1p hc2p
  · exact exists_1045 hc0p hc1p hc2p
  · exact exists_1046 hc0p hc1p hc2p
private theorem exists_block_1047_1066 (p : ℕ) (hlo : 1047 ≤ p) (hhi : p ≤ 1066) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1047 hc0p hc1p hc2p
  · exact exists_1048 hc0p hc1p hc2p
  · exact exists_1049 hc0p hc1p hc2p
  · exact exists_1050 hc0p hc1p hc2p
  · exact exists_1051 hc0p hc1p hc2p
  · exact exists_1052 hc0p hc1p hc2p
  · exact exists_1053 hc0p hc1p hc2p
  · exact exists_1054 hc0p hc1p hc2p
  · exact exists_1055 hc0p hc1p hc2p
  · exact exists_1056 hc0p hc1p hc2p
  · exact exists_1057 hc0p hc1p hc2p
  · exact exists_1058 hc0p hc1p hc2p
  · exact exists_1059 hc0p hc1p hc2p
  · exact exists_1060 hc0p hc1p hc2p
  · exact exists_1061 hc0p hc1p hc2p
  · exact exists_1062 hc0p hc1p hc2p
  · exact exists_1063 hc0p hc1p hc2p
  · exact exists_1064 hc0p hc1p hc2p
  · exact exists_1065 hc0p hc1p hc2p
  · exact exists_1066 hc0p hc1p hc2p
private theorem exists_block_1067_1086 (p : ℕ) (hlo : 1067 ≤ p) (hhi : p ≤ 1086) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1067 hc0p hc1p hc2p
  · exact exists_1068 hc0p hc1p hc2p
  · exact exists_1069 hc0p hc1p hc2p
  · exact exists_1070 hc0p hc1p hc2p
  · exact exists_1071 hc0p hc1p hc2p
  · exact exists_1072 hc0p hc1p hc2p
  · exact exists_1073 hc0p hc1p hc2p
  · exact exists_1074 hc0p hc1p hc2p
  · exact exists_1075 hc0p hc1p hc2p
  · exact exists_1076 hc0p hc1p hc2p
  · exact exists_1077 hc0p hc1p hc2p
  · exact exists_1078 hc0p hc1p hc2p
  · exact exists_1079 hc0p hc1p hc2p
  · exact exists_1080 hc0p hc1p hc2p
  · exact exists_1081 hc0p hc1p hc2p
  · exact exists_1082 hc0p hc1p hc2p
  · exact exists_1083 hc0p hc1p hc2p
  · exact exists_1084 hc0p hc1p hc2p
  · exact exists_1085 hc0p hc1p hc2p
  · exact exists_1086 hc0p hc1p hc2p
private theorem exists_block_1087_1106 (p : ℕ) (hlo : 1087 ≤ p) (hhi : p ≤ 1106) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1087 hc0p hc1p hc2p
  · exact exists_1088 hc0p hc1p hc2p
  · exact exists_1089 hc0p hc1p hc2p
  · exact exists_1090 hc0p hc1p hc2p
  · exact exists_1091 hc0p hc1p hc2p
  · exact exists_1092 hc0p hc1p hc2p
  · exact exists_1093 hc0p hc1p hc2p
  · exact exists_1094 hc0p hc1p hc2p
  · exact exists_1095 hc0p hc1p hc2p
  · exact exists_1096 hc0p hc1p hc2p
  · exact exists_1097 hc0p hc1p hc2p
  · exact exists_1098 hc0p hc1p hc2p
  · exact exists_1099 hc0p hc1p hc2p
  · exact exists_1100 hc0p hc1p hc2p
  · exact exists_1101 hc0p hc1p hc2p
  · exact exists_1102 hc0p hc1p hc2p
  · exact exists_1103 hc0p hc1p hc2p
  · exact exists_1104 hc0p hc1p hc2p
  · exact exists_1105 hc0p hc1p hc2p
  · exact exists_1106 hc0p hc1p hc2p
private theorem exists_block_1107_1126 (p : ℕ) (hlo : 1107 ≤ p) (hhi : p ≤ 1126) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1107 hc0p hc1p hc2p
  · exact exists_1108 hc0p hc1p hc2p
  · exact exists_1109 hc0p hc1p hc2p
  · exact exists_1110 hc0p hc1p hc2p
  · exact exists_1111 hc0p hc1p hc2p
  · exact exists_1112 hc0p hc1p hc2p
  · exact exists_1113 hc0p hc1p hc2p
  · exact exists_1114 hc0p hc1p hc2p
  · exact exists_1115 hc0p hc1p hc2p
  · exact exists_1116 hc0p hc1p hc2p
  · exact exists_1117 hc0p hc1p hc2p
  · exact exists_1118 hc0p hc1p hc2p
  · exact exists_1119 hc0p hc1p hc2p
  · exact exists_1120 hc0p hc1p hc2p
  · exact exists_1121 hc0p hc1p hc2p
  · exact exists_1122 hc0p hc1p hc2p
  · exact exists_1123 hc0p hc1p hc2p
  · exact exists_1124 hc0p hc1p hc2p
  · exact exists_1125 hc0p hc1p hc2p
  · exact exists_1126 hc0p hc1p hc2p
private theorem exists_block_1127_1146 (p : ℕ) (hlo : 1127 ≤ p) (hhi : p ≤ 1146) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1127 hc0p hc1p hc2p
  · exact exists_1128 hc0p hc1p hc2p
  · exact exists_1129 hc0p hc1p hc2p
  · exact exists_1130 hc0p hc1p hc2p
  · exact exists_1131 hc0p hc1p hc2p
  · exact exists_1132 hc0p hc1p hc2p
  · exact exists_1133 hc0p hc1p hc2p
  · exact exists_1134 hc0p hc1p hc2p
  · exact exists_1135 hc0p hc1p hc2p
  · exact exists_1136 hc0p hc1p hc2p
  · exact exists_1137 hc0p hc1p hc2p
  · exact exists_1138 hc0p hc1p hc2p
  · exact exists_1139 hc0p hc1p hc2p
  · exact exists_1140 hc0p hc1p hc2p
  · exact exists_1141 hc0p hc1p hc2p
  · exact exists_1142 hc0p hc1p hc2p
  · exact exists_1143 hc0p hc1p hc2p
  · exact exists_1144 hc0p hc1p hc2p
  · exact exists_1145 hc0p hc1p hc2p
  · exact exists_1146 hc0p hc1p hc2p
private theorem exists_block_1147_1166 (p : ℕ) (hlo : 1147 ≤ p) (hhi : p ≤ 1166) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1147 hc0p hc1p hc2p
  · exact exists_1148 hc0p hc1p hc2p
  · exact exists_1149 hc0p hc1p hc2p
  · exact exists_1150 hc0p hc1p hc2p
  · exact exists_1151 hc0p hc1p hc2p
  · exact exists_1152 hc0p hc1p hc2p
  · exact exists_1153 hc0p hc1p hc2p
  · exact exists_1154 hc0p hc1p hc2p
  · exact exists_1155 hc0p hc1p hc2p
  · exact exists_1156 hc0p hc1p hc2p
  · exact exists_1157 hc0p hc1p hc2p
  · exact exists_1158 hc0p hc1p hc2p
  · exact exists_1159 hc0p hc1p hc2p
  · exact exists_1160 hc0p hc1p hc2p
  · exact exists_1161 hc0p hc1p hc2p
  · exact exists_1162 hc0p hc1p hc2p
  · exact exists_1163 hc0p hc1p hc2p
  · exact exists_1164 hc0p hc1p hc2p
  · exact exists_1165 hc0p hc1p hc2p
  · exact exists_1166 hc0p hc1p hc2p
private theorem exists_block_1167_1186 (p : ℕ) (hlo : 1167 ≤ p) (hhi : p ≤ 1186) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1167 hc0p hc1p hc2p
  · exact exists_1168 hc0p hc1p hc2p
  · exact exists_1169 hc0p hc1p hc2p
  · exact exists_1170 hc0p hc1p hc2p
  · exact exists_1171 hc0p hc1p hc2p
  · exact exists_1172 hc0p hc1p hc2p
  · exact exists_1173 hc0p hc1p hc2p
  · exact exists_1174 hc0p hc1p hc2p
  · exact exists_1175 hc0p hc1p hc2p
  · exact exists_1176 hc0p hc1p hc2p
  · exact exists_1177 hc0p hc1p hc2p
  · exact exists_1178 hc0p hc1p hc2p
  · exact exists_1179 hc0p hc1p hc2p
  · exact exists_1180 hc0p hc1p hc2p
  · exact exists_1181 hc0p hc1p hc2p
  · exact exists_1182 hc0p hc1p hc2p
  · exact exists_1183 hc0p hc1p hc2p
  · exact exists_1184 hc0p hc1p hc2p
  · exact exists_1185 hc0p hc1p hc2p
  · exact exists_1186 hc0p hc1p hc2p
private theorem exists_block_1187_1206 (p : ℕ) (hlo : 1187 ≤ p) (hhi : p ≤ 1206) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1187 hc0p hc1p hc2p
  · exact exists_1188 hc0p hc1p hc2p
  · exact exists_1189 hc0p hc1p hc2p
  · exact exists_1190 hc0p hc1p hc2p
  · exact exists_1191 hc0p hc1p hc2p
  · exact exists_1192 hc0p hc1p hc2p
  · exact exists_1193 hc0p hc1p hc2p
  · exact exists_1194 hc0p hc1p hc2p
  · exact exists_1195 hc0p hc1p hc2p
  · exact exists_1196 hc0p hc1p hc2p
  · exact exists_1197 hc0p hc1p hc2p
  · exact exists_1198 hc0p hc1p hc2p
  · exact exists_1199 hc0p hc1p hc2p
  · exact exists_1200 hc0p hc1p hc2p
  · exact exists_1201 hc0p hc1p hc2p
  · exact exists_1202 hc0p hc1p hc2p
  · exact exists_1203 hc0p hc1p hc2p
  · exact exists_1204 hc0p hc1p hc2p
  · exact exists_1205 hc0p hc1p hc2p
  · exact exists_1206 hc0p hc1p hc2p
private theorem exists_block_1207_1226 (p : ℕ) (hlo : 1207 ≤ p) (hhi : p ≤ 1226) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1207 hc0p hc1p hc2p
  · exact exists_1208 hc0p hc1p hc2p
  · exact exists_1209 hc0p hc1p hc2p
  · exact exists_1210 hc0p hc1p hc2p
  · exact exists_1211 hc0p hc1p hc2p
  · exact exists_1212 hc0p hc1p hc2p
  · exact exists_1213 hc0p hc1p hc2p
  · exact exists_1214 hc0p hc1p hc2p
  · exact exists_1215 hc0p hc1p hc2p
  · exact exists_1216 hc0p hc1p hc2p
  · exact exists_1217 hc0p hc1p hc2p
  · exact exists_1218 hc0p hc1p hc2p
  · exact exists_1219 hc0p hc1p hc2p
  · exact exists_1220 hc0p hc1p hc2p
  · exact exists_1221 hc0p hc1p hc2p
  · exact exists_1222 hc0p hc1p hc2p
  · exact exists_1223 hc0p hc1p hc2p
  · exact exists_1224 hc0p hc1p hc2p
  · exact exists_1225 hc0p hc1p hc2p
  · exact exists_1226 hc0p hc1p hc2p
private theorem exists_block_1227_1246 (p : ℕ) (hlo : 1227 ≤ p) (hhi : p ≤ 1246) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1227 hc0p hc1p hc2p
  · exact exists_1228 hc0p hc1p hc2p
  · exact exists_1229 hc0p hc1p hc2p
  · exact exists_1230 hc0p hc1p hc2p
  · exact exists_1231 hc0p hc1p hc2p
  · exact exists_1232 hc0p hc1p hc2p
  · exact exists_1233 hc0p hc1p hc2p
  · exact exists_1234 hc0p hc1p hc2p
  · exact exists_1235 hc0p hc1p hc2p
  · exact exists_1236 hc0p hc1p hc2p
  · exact exists_1237 hc0p hc1p hc2p
  · exact exists_1238 hc0p hc1p hc2p
  · exact exists_1239 hc0p hc1p hc2p
  · exact exists_1240 hc0p hc1p hc2p
  · exact exists_1241 hc0p hc1p hc2p
  · exact exists_1242 hc0p hc1p hc2p
  · exact exists_1243 hc0p hc1p hc2p
  · exact exists_1244 hc0p hc1p hc2p
  · exact exists_1245 hc0p hc1p hc2p
  · exact exists_1246 hc0p hc1p hc2p
private theorem exists_block_1247_1266 (p : ℕ) (hlo : 1247 ≤ p) (hhi : p ≤ 1266) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1247 hc0p hc1p hc2p
  · exact exists_1248 hc0p hc1p hc2p
  · exact exists_1249 hc0p hc1p hc2p
  · exact exists_1250 hc0p hc1p hc2p
  · exact exists_1251 hc0p hc1p hc2p
  · exact exists_1252 hc0p hc1p hc2p
  · exact exists_1253 hc0p hc1p hc2p
  · exact exists_1254 hc0p hc1p hc2p
  · exact exists_1255 hc0p hc1p hc2p
  · exact exists_1256 hc0p hc1p hc2p
  · exact exists_1257 hc0p hc1p hc2p
  · exact exists_1258 hc0p hc1p hc2p
  · exact exists_1259 hc0p hc1p hc2p
  · exact exists_1260 hc0p hc1p hc2p
  · exact exists_1261 hc0p hc1p hc2p
  · exact exists_1262 hc0p hc1p hc2p
  · exact exists_1263 hc0p hc1p hc2p
  · exact exists_1264 hc0p hc1p hc2p
  · exact exists_1265 hc0p hc1p hc2p
  · exact exists_1266 hc0p hc1p hc2p
private theorem exists_block_1267_1286 (p : ℕ) (hlo : 1267 ≤ p) (hhi : p ≤ 1286) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1267 hc0p hc1p hc2p
  · exact exists_1268 hc0p hc1p hc2p
  · exact exists_1269 hc0p hc1p hc2p
  · exact exists_1270 hc0p hc1p hc2p
  · exact exists_1271 hc0p hc1p hc2p
  · exact exists_1272 hc0p hc1p hc2p
  · exact exists_1273 hc0p hc1p hc2p
  · exact exists_1274 hc0p hc1p hc2p
  · exact exists_1275 hc0p hc1p hc2p
  · exact exists_1276 hc0p hc1p hc2p
  · exact exists_1277 hc0p hc1p hc2p
  · exact exists_1278 hc0p hc1p hc2p
  · exact exists_1279 hc0p hc1p hc2p
  · exact exists_1280 hc0p hc1p hc2p
  · exact exists_1281 hc0p hc1p hc2p
  · exact exists_1282 hc0p hc1p hc2p
  · exact exists_1283 hc0p hc1p hc2p
  · exact exists_1284 hc0p hc1p hc2p
  · exact exists_1285 hc0p hc1p hc2p
  · exact exists_1286 hc0p hc1p hc2p
private theorem exists_block_1287_1306 (p : ℕ) (hlo : 1287 ≤ p) (hhi : p ≤ 1306) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1287 hc0p hc1p hc2p
  · exact exists_1288 hc0p hc1p hc2p
  · exact exists_1289 hc0p hc1p hc2p
  · exact exists_1290 hc0p hc1p hc2p
  · exact exists_1291 hc0p hc1p hc2p
  · exact exists_1292 hc0p hc1p hc2p
  · exact exists_1293 hc0p hc1p hc2p
  · exact exists_1294 hc0p hc1p hc2p
  · exact exists_1295 hc0p hc1p hc2p
  · exact exists_1296 hc0p hc1p hc2p
  · exact exists_1297 hc0p hc1p hc2p
  · exact exists_1298 hc0p hc1p hc2p
  · exact exists_1299 hc0p hc1p hc2p
  · exact exists_1300 hc0p hc1p hc2p
  · exact exists_1301 hc0p hc1p hc2p
  · exact exists_1302 hc0p hc1p hc2p
  · exact exists_1303 hc0p hc1p hc2p
  · exact exists_1304 hc0p hc1p hc2p
  · exact exists_1305 hc0p hc1p hc2p
  · exact exists_1306 hc0p hc1p hc2p
private theorem exists_block_1307_1326 (p : ℕ) (hlo : 1307 ≤ p) (hhi : p ≤ 1326) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1307 hc0p hc1p hc2p
  · exact exists_1308 hc0p hc1p hc2p
  · exact exists_1309 hc0p hc1p hc2p
  · exact exists_1310 hc0p hc1p hc2p
  · exact exists_1311 hc0p hc1p hc2p
  · exact exists_1312 hc0p hc1p hc2p
  · exact exists_1313 hc0p hc1p hc2p
  · exact exists_1314 hc0p hc1p hc2p
  · exact exists_1315 hc0p hc1p hc2p
  · exact exists_1316 hc0p hc1p hc2p
  · exact exists_1317 hc0p hc1p hc2p
  · exact exists_1318 hc0p hc1p hc2p
  · exact exists_1319 hc0p hc1p hc2p
  · exact exists_1320 hc0p hc1p hc2p
  · exact exists_1321 hc0p hc1p hc2p
  · exact exists_1322 hc0p hc1p hc2p
  · exact exists_1323 hc0p hc1p hc2p
  · exact exists_1324 hc0p hc1p hc2p
  · exact exists_1325 hc0p hc1p hc2p
  · exact exists_1326 hc0p hc1p hc2p
private theorem exists_block_1327_1346 (p : ℕ) (hlo : 1327 ≤ p) (hhi : p ≤ 1346) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1327 hc0p hc1p hc2p
  · exact exists_1328 hc0p hc1p hc2p
  · exact exists_1329 hc0p hc1p hc2p
  · exact exists_1330 hc0p hc1p hc2p
  · exact exists_1331 hc0p hc1p hc2p
  · exact exists_1332 hc0p hc1p hc2p
  · exact exists_1333 hc0p hc1p hc2p
  · exact exists_1334 hc0p hc1p hc2p
  · exact exists_1335 hc0p hc1p hc2p
  · exact exists_1336 hc0p hc1p hc2p
  · exact exists_1337 hc0p hc1p hc2p
  · exact exists_1338 hc0p hc1p hc2p
  · exact exists_1339 hc0p hc1p hc2p
  · exact exists_1340 hc0p hc1p hc2p
  · exact exists_1341 hc0p hc1p hc2p
  · exact exists_1342 hc0p hc1p hc2p
  · exact exists_1343 hc0p hc1p hc2p
  · exact exists_1344 hc0p hc1p hc2p
  · exact exists_1345 hc0p hc1p hc2p
  · exact exists_1346 hc0p hc1p hc2p
private theorem exists_block_1347_1366 (p : ℕ) (hlo : 1347 ≤ p) (hhi : p ≤ 1366) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1347 hc0p hc1p hc2p
  · exact exists_1348 hc0p hc1p hc2p
  · exact exists_1349 hc0p hc1p hc2p
  · exact exists_1350 hc0p hc1p hc2p
  · exact exists_1351 hc0p hc1p hc2p
  · exact exists_1352 hc0p hc1p hc2p
  · exact exists_1353 hc0p hc1p hc2p
  · exact exists_1354 hc0p hc1p hc2p
  · exact exists_1355 hc0p hc1p hc2p
  · exact exists_1356 hc0p hc1p hc2p
  · exact exists_1357 hc0p hc1p hc2p
  · exact exists_1358 hc0p hc1p hc2p
  · exact exists_1359 hc0p hc1p hc2p
  · exact exists_1360 hc0p hc1p hc2p
  · exact exists_1361 hc0p hc1p hc2p
  · exact exists_1362 hc0p hc1p hc2p
  · exact exists_1363 hc0p hc1p hc2p
  · exact exists_1364 hc0p hc1p hc2p
  · exact exists_1365 hc0p hc1p hc2p
  · exact exists_1366 hc0p hc1p hc2p
private theorem exists_block_1367_1386 (p : ℕ) (hlo : 1367 ≤ p) (hhi : p ≤ 1386) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1367 hc0p hc1p hc2p
  · exact exists_1368 hc0p hc1p hc2p
  · exact exists_1369 hc0p hc1p hc2p
  · exact exists_1370 hc0p hc1p hc2p
  · exact exists_1371 hc0p hc1p hc2p
  · exact exists_1372 hc0p hc1p hc2p
  · exact exists_1373 hc0p hc1p hc2p
  · exact exists_1374 hc0p hc1p hc2p
  · exact exists_1375 hc0p hc1p hc2p
  · exact exists_1376 hc0p hc1p hc2p
  · exact exists_1377 hc0p hc1p hc2p
  · exact exists_1378 hc0p hc1p hc2p
  · exact exists_1379 hc0p hc1p hc2p
  · exact exists_1380 hc0p hc1p hc2p
  · exact exists_1381 hc0p hc1p hc2p
  · exact exists_1382 hc0p hc1p hc2p
  · exact exists_1383 hc0p hc1p hc2p
  · exact exists_1384 hc0p hc1p hc2p
  · exact exists_1385 hc0p hc1p hc2p
  · exact exists_1386 hc0p hc1p hc2p
private theorem exists_block_1387_1399 (p : ℕ) (hlo : 1387 ≤ p) (hhi : p ≤ 1399) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · exact exists_1387 hc0p hc1p hc2p
  · exact exists_1388 hc0p hc1p hc2p
  · exact exists_1389 hc0p hc1p hc2p
  · exact exists_1390 hc0p hc1p hc2p
  · exact exists_1391 hc0p hc1p hc2p
  · exact exists_1392 hc0p hc1p hc2p
  · exact exists_1393 hc0p hc1p hc2p
  · exact exists_1394 hc0p hc1p hc2p
  · exact exists_1395 hc0p hc1p hc2p
  · exact exists_1396 hc0p hc1p hc2p
  · exact exists_1397 hc0p hc1p hc2p
  · exact exists_1398 hc0p hc1p hc2p
  · exact exists_1399 hc0p hc1p hc2p

private theorem exists_of_range (p : ℕ) (hn : 3 < p) (hN : p ≤ 1399) (hc0p : p.Prime) (hc1p : p % 4 = 3) (hc2p : p % 8 = 7) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  rcases Nat.lt_or_ge p 27 with h27 | h27
  · exact exists_block_7_26 p (by omega) (Nat.lt_succ_iff.mp h27) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 47 with h47 | h47
  · exact exists_block_27_46 p h27 (Nat.lt_succ_iff.mp h47) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 67 with h67 | h67
  · exact exists_block_47_66 p h47 (Nat.lt_succ_iff.mp h67) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 87 with h87 | h87
  · exact exists_block_67_86 p h67 (Nat.lt_succ_iff.mp h87) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 107 with h107 | h107
  · exact exists_block_87_106 p h87 (Nat.lt_succ_iff.mp h107) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 127 with h127 | h127
  · exact exists_block_107_126 p h107 (Nat.lt_succ_iff.mp h127) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 147 with h147 | h147
  · exact exists_block_127_146 p h127 (Nat.lt_succ_iff.mp h147) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 167 with h167 | h167
  · exact exists_block_147_166 p h147 (Nat.lt_succ_iff.mp h167) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 187 with h187 | h187
  · exact exists_block_167_186 p h167 (Nat.lt_succ_iff.mp h187) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 207 with h207 | h207
  · exact exists_block_187_206 p h187 (Nat.lt_succ_iff.mp h207) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 227 with h227 | h227
  · exact exists_block_207_226 p h207 (Nat.lt_succ_iff.mp h227) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 247 with h247 | h247
  · exact exists_block_227_246 p h227 (Nat.lt_succ_iff.mp h247) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 267 with h267 | h267
  · exact exists_block_247_266 p h247 (Nat.lt_succ_iff.mp h267) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 287 with h287 | h287
  · exact exists_block_267_286 p h267 (Nat.lt_succ_iff.mp h287) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 307 with h307 | h307
  · exact exists_block_287_306 p h287 (Nat.lt_succ_iff.mp h307) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 327 with h327 | h327
  · exact exists_block_307_326 p h307 (Nat.lt_succ_iff.mp h327) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 347 with h347 | h347
  · exact exists_block_327_346 p h327 (Nat.lt_succ_iff.mp h347) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 367 with h367 | h367
  · exact exists_block_347_366 p h347 (Nat.lt_succ_iff.mp h367) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 387 with h387 | h387
  · exact exists_block_367_386 p h367 (Nat.lt_succ_iff.mp h387) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 407 with h407 | h407
  · exact exists_block_387_406 p h387 (Nat.lt_succ_iff.mp h407) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 427 with h427 | h427
  · exact exists_block_407_426 p h407 (Nat.lt_succ_iff.mp h427) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 447 with h447 | h447
  · exact exists_block_427_446 p h427 (Nat.lt_succ_iff.mp h447) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 467 with h467 | h467
  · exact exists_block_447_466 p h447 (Nat.lt_succ_iff.mp h467) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 487 with h487 | h487
  · exact exists_block_467_486 p h467 (Nat.lt_succ_iff.mp h487) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 507 with h507 | h507
  · exact exists_block_487_506 p h487 (Nat.lt_succ_iff.mp h507) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 527 with h527 | h527
  · exact exists_block_507_526 p h507 (Nat.lt_succ_iff.mp h527) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 547 with h547 | h547
  · exact exists_block_527_546 p h527 (Nat.lt_succ_iff.mp h547) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 567 with h567 | h567
  · exact exists_block_547_566 p h547 (Nat.lt_succ_iff.mp h567) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 587 with h587 | h587
  · exact exists_block_567_586 p h567 (Nat.lt_succ_iff.mp h587) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 607 with h607 | h607
  · exact exists_block_587_606 p h587 (Nat.lt_succ_iff.mp h607) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 627 with h627 | h627
  · exact exists_block_607_626 p h607 (Nat.lt_succ_iff.mp h627) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 647 with h647 | h647
  · exact exists_block_627_646 p h627 (Nat.lt_succ_iff.mp h647) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 667 with h667 | h667
  · exact exists_block_647_666 p h647 (Nat.lt_succ_iff.mp h667) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 687 with h687 | h687
  · exact exists_block_667_686 p h667 (Nat.lt_succ_iff.mp h687) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 707 with h707 | h707
  · exact exists_block_687_706 p h687 (Nat.lt_succ_iff.mp h707) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 727 with h727 | h727
  · exact exists_block_707_726 p h707 (Nat.lt_succ_iff.mp h727) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 747 with h747 | h747
  · exact exists_block_727_746 p h727 (Nat.lt_succ_iff.mp h747) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 767 with h767 | h767
  · exact exists_block_747_766 p h747 (Nat.lt_succ_iff.mp h767) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 787 with h787 | h787
  · exact exists_block_767_786 p h767 (Nat.lt_succ_iff.mp h787) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 807 with h807 | h807
  · exact exists_block_787_806 p h787 (Nat.lt_succ_iff.mp h807) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 827 with h827 | h827
  · exact exists_block_807_826 p h807 (Nat.lt_succ_iff.mp h827) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 847 with h847 | h847
  · exact exists_block_827_846 p h827 (Nat.lt_succ_iff.mp h847) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 867 with h867 | h867
  · exact exists_block_847_866 p h847 (Nat.lt_succ_iff.mp h867) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 887 with h887 | h887
  · exact exists_block_867_886 p h867 (Nat.lt_succ_iff.mp h887) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 907 with h907 | h907
  · exact exists_block_887_906 p h887 (Nat.lt_succ_iff.mp h907) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 927 with h927 | h927
  · exact exists_block_907_926 p h907 (Nat.lt_succ_iff.mp h927) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 947 with h947 | h947
  · exact exists_block_927_946 p h927 (Nat.lt_succ_iff.mp h947) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 967 with h967 | h967
  · exact exists_block_947_966 p h947 (Nat.lt_succ_iff.mp h967) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 987 with h987 | h987
  · exact exists_block_967_986 p h967 (Nat.lt_succ_iff.mp h987) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1007 with h1007 | h1007
  · exact exists_block_987_1006 p h987 (Nat.lt_succ_iff.mp h1007) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1027 with h1027 | h1027
  · exact exists_block_1007_1026 p h1007 (Nat.lt_succ_iff.mp h1027) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1047 with h1047 | h1047
  · exact exists_block_1027_1046 p h1027 (Nat.lt_succ_iff.mp h1047) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1067 with h1067 | h1067
  · exact exists_block_1047_1066 p h1047 (Nat.lt_succ_iff.mp h1067) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1087 with h1087 | h1087
  · exact exists_block_1067_1086 p h1067 (Nat.lt_succ_iff.mp h1087) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1107 with h1107 | h1107
  · exact exists_block_1087_1106 p h1087 (Nat.lt_succ_iff.mp h1107) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1127 with h1127 | h1127
  · exact exists_block_1107_1126 p h1107 (Nat.lt_succ_iff.mp h1127) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1147 with h1147 | h1147
  · exact exists_block_1127_1146 p h1127 (Nat.lt_succ_iff.mp h1147) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1167 with h1167 | h1167
  · exact exists_block_1147_1166 p h1147 (Nat.lt_succ_iff.mp h1167) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1187 with h1187 | h1187
  · exact exists_block_1167_1186 p h1167 (Nat.lt_succ_iff.mp h1187) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1207 with h1207 | h1207
  · exact exists_block_1187_1206 p h1187 (Nat.lt_succ_iff.mp h1207) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1227 with h1227 | h1227
  · exact exists_block_1207_1226 p h1207 (Nat.lt_succ_iff.mp h1227) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1247 with h1247 | h1247
  · exact exists_block_1227_1246 p h1227 (Nat.lt_succ_iff.mp h1247) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1267 with h1267 | h1267
  · exact exists_block_1247_1266 p h1247 (Nat.lt_succ_iff.mp h1267) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1287 with h1287 | h1287
  · exact exists_block_1267_1286 p h1267 (Nat.lt_succ_iff.mp h1287) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1307 with h1307 | h1307
  · exact exists_block_1287_1306 p h1287 (Nat.lt_succ_iff.mp h1307) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1327 with h1327 | h1327
  · exact exists_block_1307_1326 p h1307 (Nat.lt_succ_iff.mp h1327) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1347 with h1347 | h1347
  · exact exists_block_1327_1346 p h1327 (Nat.lt_succ_iff.mp h1347) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1367 with h1367 | h1367
  · exact exists_block_1347_1366 p h1347 (Nat.lt_succ_iff.mp h1367) hc0p hc1p hc2p
  rcases Nat.lt_or_ge p 1387 with h1387 | h1387
  · exact exists_block_1367_1386 p h1367 (Nat.lt_succ_iff.mp h1387) hc0p hc1p hc2p
  exact exists_block_1387_1399 p h1387 hN hc0p hc1p hc2p

def H1 : Prop :=
  ∀ p : ℕ, 3 < p → p ≤ 1399 → p.Prime → p % 4 = 3 → p % 8 = 7 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 1399 < p → p.Prime → p % 4 = 3 → p % 8 = 7 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro p hn hN hc0p hc1p hc2p
  exact exists_of_range p hn hN hc0p hc1p hc2p

theorem main : H1 → H2 → OMA.R_oeis_a340274_R1_H2_R1.H2 := by
  intro h1 h2 p hc0p hc1p hc2p hn
  rcases Nat.lt_or_ge 1399 p with h | h
  · exact h2 p h hc0p hc1p hc2p
  · exact h1 p hn h hc0p hc1p hc2p

end OMA.R_oeis_a340274_R1_H2_R1_H2_R1
