import OMAReductions.R_oeis_a397155_R2
import Mathlib

/-
  Every n with 2 ≤ n ≤ 151: if n is even and n^3/2 - 1 is not prime, n^3 = pq + r with p, q, r prime.
  The leftover is every n > 151.
-/

namespace OMA.R_oeis_a397155_R2_H2_R1

private theorem exists_2 (he : Even 2) (hq : ¬ (2 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_3 (he : Even 3) (hq : ¬ (3 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_4 (he : Even 4) (hq : ¬ (4 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 4 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_5 (he : Even 5) (hq : ¬ (5 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 5 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_6 (he : Even 6) (hq : ¬ (6 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 6 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_7 (he : Even 7) (hq : ¬ (7 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 7 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_8 (he : Even 8) (hq : ¬ (8 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 8 ^ 3 = p * q + r :=
  ⟨3, 3, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (he : Even 9) (hq : ¬ (9 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 9 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_10 (he : Even 10) (hq : ¬ (10 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 10 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_11 (he : Even 11) (hq : ¬ (11 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 11 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_12 (he : Even 12) (hq : ¬ (12 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 12 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_13 (he : Even 13) (hq : ¬ (13 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 13 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_14 (he : Even 14) (hq : ¬ (14 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 14 ^ 3 = p * q + r :=
  ⟨3, 5, 2729, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (he : Even 15) (hq : ¬ (15 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 15 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_16 (he : Even 16) (hq : ¬ (16 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 16 ^ 3 = p * q + r :=
  ⟨3, 13, 4057, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (he : Even 17) (hq : ¬ (17 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 17 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_18 (he : Even 18) (hq : ¬ (18 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 18 ^ 3 = p * q + r :=
  ⟨5, 5, 5807, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (he : Even 19) (hq : ¬ (19 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 19 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_20 (he : Even 20) (hq : ¬ (20 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 20 ^ 3 = p * q + r :=
  ⟨3, 17, 7949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (he : Even 21) (hq : ¬ (21 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 21 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_22 (he : Even 22) (hq : ¬ (22 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 22 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_23 (he : Even 23) (hq : ¬ (23 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 23 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_24 (he : Even 24) (hq : ¬ (24 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 24 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_25 (he : Even 25) (hq : ¬ (25 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 25 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_26 (he : Even 26) (hq : ¬ (26 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 26 ^ 3 = p * q + r :=
  ⟨3, 19, 17519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (he : Even 27) (hq : ¬ (27 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 27 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_28 (he : Even 28) (hq : ¬ (28 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 28 ^ 3 = p * q + r :=
  ⟨3, 3, 21943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (he : Even 29) (hq : ¬ (29 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 29 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_30 (he : Even 30) (hq : ¬ (30 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 30 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_31 (he : Even 31) (hq : ¬ (31 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 31 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_32 (he : Even 32) (hq : ¬ (32 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 32 ^ 3 = p * q + r :=
  ⟨3, 17, 32717, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (he : Even 33) (hq : ¬ (33 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 33 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_34 (he : Even 34) (hq : ¬ (34 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 34 ^ 3 = p * q + r :=
  ⟨3, 29, 39217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (he : Even 35) (hq : ¬ (35 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 35 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_36 (he : Even 36) (hq : ¬ (36 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 36 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_37 (he : Even 37) (hq : ¬ (37 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 37 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_38 (he : Even 38) (hq : ¬ (38 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 38 ^ 3 = p * q + r :=
  ⟨3, 7, 54851, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (he : Even 39) (hq : ¬ (39 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 39 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_40 (he : Even 40) (hq : ¬ (40 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 40 ^ 3 = p * q + r :=
  ⟨3, 17, 63949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (he : Even 41) (hq : ¬ (41 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 41 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_42 (he : Even 42) (hq : ¬ (42 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 42 ^ 3 = p * q + r :=
  ⟨5, 23, 73973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (he : Even 43) (hq : ¬ (43 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 43 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_44 (he : Even 44) (hq : ¬ (44 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 44 ^ 3 = p * q + r :=
  ⟨3, 17, 85133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (he : Even 45) (hq : ¬ (45 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 45 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_46 (he : Even 46) (hq : ¬ (46 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 46 ^ 3 = p * q + r :=
  ⟨3, 3, 97327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (he : Even 47) (hq : ¬ (47 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 47 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_48 (he : Even 48) (hq : ¬ (48 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 48 ^ 3 = p * q + r :=
  ⟨5, 5, 110567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (he : Even 49) (hq : ¬ (49 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 49 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_50 (he : Even 50) (hq : ¬ (50 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 50 ^ 3 = p * q + r :=
  ⟨3, 3, 124991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (he : Even 51) (hq : ¬ (51 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 51 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_52 (he : Even 52) (hq : ¬ (52 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 52 ^ 3 = p * q + r :=
  ⟨3, 5, 140593, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) (hq : ¬ (53 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 53 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_54 (he : Even 54) (hq : ¬ (54 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 54 ^ 3 = p * q + r :=
  ⟨5, 7, 157429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) (hq : ¬ (55 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 55 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_56 (he : Even 56) (hq : ¬ (56 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 56 ^ 3 = p * q + r :=
  ⟨3, 5, 175601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) (hq : ¬ (57 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 57 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_58 (he : Even 58) (hq : ¬ (58 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 58 ^ 3 = p * q + r :=
  ⟨3, 3, 195103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) (hq : ¬ (59 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 59 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_60 (he : Even 60) (hq : ¬ (60 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 60 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_61 (he : Even 61) (hq : ¬ (61 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 61 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_62 (he : Even 62) (hq : ¬ (62 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 62 ^ 3 = p * q + r :=
  ⟨3, 5, 238313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) (hq : ¬ (63 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 63 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_64 (he : Even 64) (hq : ¬ (64 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 64 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_65 (he : Even 65) (hq : ¬ (65 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 65 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_66 (he : Even 66) (hq : ¬ (66 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 66 ^ 3 = p * q + r :=
  ⟨5, 31, 287341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) (hq : ¬ (67 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 67 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_68 (he : Even 68) (hq : ¬ (68 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 68 ^ 3 = p * q + r :=
  ⟨3, 3, 314423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) (hq : ¬ (69 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 69 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_70 (he : Even 70) (hq : ¬ (70 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 70 ^ 3 = p * q + r :=
  ⟨3, 17, 342949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) (hq : ¬ (71 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 71 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_72 (he : Even 72) (hq : ¬ (72 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 72 ^ 3 = p * q + r :=
  ⟨5, 7, 373213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) (hq : ¬ (73 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 73 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_74 (he : Even 74) (hq : ¬ (74 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 74 ^ 3 = p * q + r :=
  ⟨3, 59, 405047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) (hq : ¬ (75 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 75 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_76 (he : Even 76) (hq : ¬ (76 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 76 ^ 3 = p * q + r :=
  ⟨3, 3, 438967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) (hq : ¬ (77 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 77 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_78 (he : Even 78) (hq : ¬ (78 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 78 ^ 3 = p * q + r :=
  ⟨5, 11, 474497, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) (hq : ¬ (79 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 79 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_80 (he : Even 80) (hq : ¬ (80 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 80 ^ 3 = p * q + r :=
  ⟨3, 3, 511991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) (hq : ¬ (81 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 81 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_82 (he : Even 82) (hq : ¬ (82 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 82 ^ 3 = p * q + r :=
  ⟨3, 7, 551347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) (hq : ¬ (83 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 83 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_84 (he : Even 84) (hq : ¬ (84 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 84 ^ 3 = p * q + r :=
  ⟨3, 197567, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) (hq : ¬ (85 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 85 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_86 (he : Even 86) (hq : ¬ (86 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 86 ^ 3 = p * q + r :=
  ⟨3, 11, 636023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) (hq : ¬ (87 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 87 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_88 (he : Even 88) (hq : ¬ (88 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 88 ^ 3 = p * q + r :=
  ⟨3, 7, 681451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) (hq : ¬ (89 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 89 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_90 (he : Even 90) (hq : ¬ (90 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 90 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_91 (he : Even 91) (hq : ¬ (91 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 91 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_92 (he : Even 92) (hq : ¬ (92 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 92 ^ 3 = p * q + r :=
  ⟨3, 7, 778667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) (hq : ¬ (93 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 93 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_94 (he : Even 94) (hq : ¬ (94 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 94 ^ 3 = p * q + r :=
  ⟨3, 11, 830551, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) (hq : ¬ (95 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 95 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_96 (he : Even 96) (hq : ¬ (96 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 96 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_97 (he : Even 97) (hq : ¬ (97 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 97 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_98 (he : Even 98) (hq : ¬ (98 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 98 ^ 3 = p * q + r :=
  ⟨3, 11, 941159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) (hq : ¬ (99 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 99 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_100 (he : Even 100) (hq : ¬ (100 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 100 ^ 3 = p * q + r :=
  ⟨3, 7, 999979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) (hq : ¬ (101 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 101 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_102 (he : Even 102) (hq : ¬ (102 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 102 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_103 (he : Even 103) (hq : ¬ (103 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 103 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_104 (he : Even 104) (hq : ¬ (104 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 104 ^ 3 = p * q + r :=
  ⟨3, 11, 1124831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) (hq : ¬ (105 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 105 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_106 (he : Even 106) (hq : ¬ (106 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 106 ^ 3 = p * q + r :=
  ⟨3, 11, 1190983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) (hq : ¬ (107 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 107 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_108 (he : Even 108) (hq : ¬ (108 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 108 ^ 3 = p * q + r :=
  ⟨5, 7, 1259677, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) (hq : ¬ (109 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 109 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_110 (he : Even 110) (hq : ¬ (110 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 110 ^ 3 = p * q + r :=
  ⟨3, 13, 1330961, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) (hq : ¬ (111 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 111 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_112 (he : Even 112) (hq : ¬ (112 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 112 ^ 3 = p * q + r :=
  ⟨3, 3, 1404919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) (hq : ¬ (113 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 113 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_114 (he : Even 114) (hq : ¬ (114 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 114 ^ 3 = p * q + r :=
  ⟨5, 11, 1481489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) (hq : ¬ (115 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 115 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_116 (he : Even 116) (hq : ¬ (116 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 116 ^ 3 = p * q + r :=
  ⟨3, 71, 1560683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) (hq : ¬ (117 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 117 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_118 (he : Even 118) (hq : ¬ (118 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 118 ^ 3 = p * q + r :=
  ⟨3, 31, 1642939, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) (hq : ¬ (119 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 119 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_120 (he : Even 120) (hq : ¬ (120 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 120 ^ 3 = p * q + r :=
  ⟨5, 345599, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) (hq : ¬ (121 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 121 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_122 (he : Even 122) (hq : ¬ (122 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 122 ^ 3 = p * q + r :=
  ⟨3, 3, 1815839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) (hq : ¬ (123 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 123 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_124 (he : Even 124) (hq : ¬ (124 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 124 ^ 3 = p * q + r :=
  ⟨3, 7, 1906603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) (hq : ¬ (125 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 125 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_126 (he : Even 126) (hq : ¬ (126 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 126 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_127 (he : Even 127) (hq : ¬ (127 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 127 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_128 (he : Even 128) (hq : ¬ (128 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 128 ^ 3 = p * q + r :=
  ⟨3, 3, 2097143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) (hq : ¬ (129 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 129 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_130 (he : Even 130) (hq : ¬ (130 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 130 ^ 3 = p * q + r :=
  ⟨3, 7, 2196979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) (hq : ¬ (131 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 131 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_132 (he : Even 132) (hq : ¬ (132 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 132 ^ 3 = p * q + r :=
  absurd hq (by norm_num)
private theorem exists_133 (he : Even 133) (hq : ¬ (133 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 133 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_134 (he : Even 134) (hq : ¬ (134 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 134 ^ 3 = p * q + r :=
  ⟨3, 7, 2406083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) (hq : ¬ (135 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 135 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_136 (he : Even 136) (hq : ¬ (136 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 136 ^ 3 = p * q + r :=
  ⟨3, 13, 2515417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) (hq : ¬ (137 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 137 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_138 (he : Even 138) (hq : ¬ (138 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 138 ^ 3 = p * q + r :=
  ⟨3, 876023, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) (hq : ¬ (139 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 139 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_140 (he : Even 140) (hq : ¬ (140 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 140 ^ 3 = p * q + r :=
  ⟨3, 3, 2743991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) (hq : ¬ (141 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 141 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_142 (he : Even 142) (hq : ¬ (142 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 142 ^ 3 = p * q + r :=
  ⟨3, 97, 2862997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) (hq : ¬ (143 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 143 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_144 (he : Even 144) (hq : ¬ (144 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 144 ^ 3 = p * q + r :=
  ⟨3, 995327, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) (hq : ¬ (145 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 145 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_146 (he : Even 146) (hq : ¬ (146 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 146 ^ 3 = p * q + r :=
  ⟨3, 3, 3112127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) (hq : ¬ (147 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 147 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_148 (he : Even 148) (hq : ¬ (148 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 148 ^ 3 = p * q + r :=
  ⟨3, 3, 3241783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) (hq : ¬ (149 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 149 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_150 (he : Even 150) (hq : ¬ (150 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 150 ^ 3 = p * q + r :=
  ⟨7, 11, 3374923, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) (hq : ¬ (151 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 151 ^ 3 = p * q + r :=
  absurd he (by decide)
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_2 he hq
  · exact exists_3 he hq
  · exact exists_4 he hq
  · exact exists_5 he hq
  · exact exists_6 he hq
  · exact exists_7 he hq
  · exact exists_8 he hq
  · exact exists_9 he hq
  · exact exists_10 he hq
  · exact exists_11 he hq
  · exact exists_12 he hq
  · exact exists_13 he hq
  · exact exists_14 he hq
  · exact exists_15 he hq
  · exact exists_16 he hq
  · exact exists_17 he hq
  · exact exists_18 he hq
  · exact exists_19 he hq
  · exact exists_20 he hq
  · exact exists_21 he hq
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_22 he hq
  · exact exists_23 he hq
  · exact exists_24 he hq
  · exact exists_25 he hq
  · exact exists_26 he hq
  · exact exists_27 he hq
  · exact exists_28 he hq
  · exact exists_29 he hq
  · exact exists_30 he hq
  · exact exists_31 he hq
  · exact exists_32 he hq
  · exact exists_33 he hq
  · exact exists_34 he hq
  · exact exists_35 he hq
  · exact exists_36 he hq
  · exact exists_37 he hq
  · exact exists_38 he hq
  · exact exists_39 he hq
  · exact exists_40 he hq
  · exact exists_41 he hq
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_42 he hq
  · exact exists_43 he hq
  · exact exists_44 he hq
  · exact exists_45 he hq
  · exact exists_46 he hq
  · exact exists_47 he hq
  · exact exists_48 he hq
  · exact exists_49 he hq
  · exact exists_50 he hq
  · exact exists_51 he hq
  · exact exists_52 he hq
  · exact exists_53 he hq
  · exact exists_54 he hq
  · exact exists_55 he hq
  · exact exists_56 he hq
  · exact exists_57 he hq
  · exact exists_58 he hq
  · exact exists_59 he hq
  · exact exists_60 he hq
  · exact exists_61 he hq
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_62 he hq
  · exact exists_63 he hq
  · exact exists_64 he hq
  · exact exists_65 he hq
  · exact exists_66 he hq
  · exact exists_67 he hq
  · exact exists_68 he hq
  · exact exists_69 he hq
  · exact exists_70 he hq
  · exact exists_71 he hq
  · exact exists_72 he hq
  · exact exists_73 he hq
  · exact exists_74 he hq
  · exact exists_75 he hq
  · exact exists_76 he hq
  · exact exists_77 he hq
  · exact exists_78 he hq
  · exact exists_79 he hq
  · exact exists_80 he hq
  · exact exists_81 he hq
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_82 he hq
  · exact exists_83 he hq
  · exact exists_84 he hq
  · exact exists_85 he hq
  · exact exists_86 he hq
  · exact exists_87 he hq
  · exact exists_88 he hq
  · exact exists_89 he hq
  · exact exists_90 he hq
  · exact exists_91 he hq
  · exact exists_92 he hq
  · exact exists_93 he hq
  · exact exists_94 he hq
  · exact exists_95 he hq
  · exact exists_96 he hq
  · exact exists_97 he hq
  · exact exists_98 he hq
  · exact exists_99 he hq
  · exact exists_100 he hq
  · exact exists_101 he hq
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_102 he hq
  · exact exists_103 he hq
  · exact exists_104 he hq
  · exact exists_105 he hq
  · exact exists_106 he hq
  · exact exists_107 he hq
  · exact exists_108 he hq
  · exact exists_109 he hq
  · exact exists_110 he hq
  · exact exists_111 he hq
  · exact exists_112 he hq
  · exact exists_113 he hq
  · exact exists_114 he hq
  · exact exists_115 he hq
  · exact exists_116 he hq
  · exact exists_117 he hq
  · exact exists_118 he hq
  · exact exists_119 he hq
  · exact exists_120 he hq
  · exact exists_121 he hq
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_122 he hq
  · exact exists_123 he hq
  · exact exists_124 he hq
  · exact exists_125 he hq
  · exact exists_126 he hq
  · exact exists_127 he hq
  · exact exists_128 he hq
  · exact exists_129 he hq
  · exact exists_130 he hq
  · exact exists_131 he hq
  · exact exists_132 he hq
  · exact exists_133 he hq
  · exact exists_134 he hq
  · exact exists_135 he hq
  · exact exists_136 he hq
  · exact exists_137 he hq
  · exact exists_138 he hq
  · exact exists_139 he hq
  · exact exists_140 he hq
  · exact exists_141 he hq
private theorem exists_block_142_151 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 151) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_142 he hq
  · exact exists_143 he hq
  · exact exists_144 he hq
  · exact exists_145 he hq
  · exact exists_146 he hq
  · exact exists_147 he hq
  · exact exists_148 he hq
  · exact exists_149 he hq
  · exact exists_150 he hq
  · exact exists_151 he hq

private theorem exists_of_range (n : ℕ) (hn : 1 < n) (hN : n ≤ 151) (he : Even n) (hq : ¬ (n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22) he hq
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) he hq
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) he hq
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) he hq
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) he hq
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122) he hq
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142) he hq
  exact exists_block_142_151 n h142 hN he hq

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → Even n → ¬ (n ^ 3 / 2 - 1).Prime → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → Even n → ¬ (n ^ 3 / 2 - 1).Prime → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r

theorem H1_holds : H1 := by
  intro n hn hN he hq
  exact exists_of_range n hn hN he hq

theorem main : H1 → H2 → OMA.R_oeis_a397155_R2.H2 := by
  intro h1 h2 n he hl hq
  rcases Nat.lt_or_ge 151 n with h | h
  · exact h2 n h he hq
  · exact h1 n hl h he hq

end OMA.R_oeis_a397155_R2_H2_R1
