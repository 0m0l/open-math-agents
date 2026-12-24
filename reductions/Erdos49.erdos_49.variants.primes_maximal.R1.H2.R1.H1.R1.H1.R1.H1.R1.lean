import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
  Explicit prime witnesses for odd primes p with 3 ≤ p ≤ 200 of H1 of Erdos49.erdos_49.variants.primes_maximal.R1.H2.R1.H1.R1.H1.R1.
  The leftover is the same statement for odd primes p > 200.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H1_R1

private theorem exists_3 (hp : Nat.Prime 3) (ho : Odd 3) : ∃ q : ℕ, q.Prime ∧ 3 * (3 - 1) < q ∧ q < 3 ^ 2 :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hp : Nat.Prime 4) (ho : Odd 4) : ∃ q : ℕ, q.Prime ∧ 4 * (4 - 1) < q ∧ q < 4 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) (ho : Odd 5) : ∃ q : ℕ, q.Prime ∧ 5 * (5 - 1) < q ∧ q < 5 ^ 2 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) (ho : Odd 6) : ∃ q : ℕ, q.Prime ∧ 6 * (6 - 1) < q ∧ q < 6 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) (ho : Odd 7) : ∃ q : ℕ, q.Prime ∧ 7 * (7 - 1) < q ∧ q < 7 ^ 2 :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hp : Nat.Prime 8) (ho : Odd 8) : ∃ q : ℕ, q.Prime ∧ 8 * (8 - 1) < q ∧ q < 8 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) (ho : Odd 9) : ∃ q : ℕ, q.Prime ∧ 9 * (9 - 1) < q ∧ q < 9 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (ho : Odd 10) : ∃ q : ℕ, q.Prime ∧ 10 * (10 - 1) < q ∧ q < 10 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) (ho : Odd 11) : ∃ q : ℕ, q.Prime ∧ 11 * (11 - 1) < q ∧ q < 11 ^ 2 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) (ho : Odd 12) : ∃ q : ℕ, q.Prime ∧ 12 * (12 - 1) < q ∧ q < 12 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) (ho : Odd 13) : ∃ q : ℕ, q.Prime ∧ 13 * (13 - 1) < q ∧ q < 13 ^ 2 :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) (ho : Odd 14) : ∃ q : ℕ, q.Prime ∧ 14 * (14 - 1) < q ∧ q < 14 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (ho : Odd 15) : ∃ q : ℕ, q.Prime ∧ 15 * (15 - 1) < q ∧ q < 15 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (ho : Odd 16) : ∃ q : ℕ, q.Prime ∧ 16 * (16 - 1) < q ∧ q < 16 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) (ho : Odd 17) : ∃ q : ℕ, q.Prime ∧ 17 * (17 - 1) < q ∧ q < 17 ^ 2 :=
  ⟨277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) (ho : Odd 18) : ∃ q : ℕ, q.Prime ∧ 18 * (18 - 1) < q ∧ q < 18 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) (ho : Odd 19) : ∃ q : ℕ, q.Prime ∧ 19 * (19 - 1) < q ∧ q < 19 ^ 2 :=
  ⟨347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) (ho : Odd 20) : ∃ q : ℕ, q.Prime ∧ 20 * (20 - 1) < q ∧ q < 20 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (ho : Odd 21) : ∃ q : ℕ, q.Prime ∧ 21 * (21 - 1) < q ∧ q < 21 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (ho : Odd 22) : ∃ q : ℕ, q.Prime ∧ 22 * (22 - 1) < q ∧ q < 22 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) (ho : Odd 23) : ∃ q : ℕ, q.Prime ∧ 23 * (23 - 1) < q ∧ q < 23 ^ 2 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) (ho : Odd 24) : ∃ q : ℕ, q.Prime ∧ 24 * (24 - 1) < q ∧ q < 24 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (ho : Odd 25) : ∃ q : ℕ, q.Prime ∧ 25 * (25 - 1) < q ∧ q < 25 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (ho : Odd 26) : ∃ q : ℕ, q.Prime ∧ 26 * (26 - 1) < q ∧ q < 26 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (ho : Odd 27) : ∃ q : ℕ, q.Prime ∧ 27 * (27 - 1) < q ∧ q < 27 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (ho : Odd 28) : ∃ q : ℕ, q.Prime ∧ 28 * (28 - 1) < q ∧ q < 28 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) (ho : Odd 29) : ∃ q : ℕ, q.Prime ∧ 29 * (29 - 1) < q ∧ q < 29 ^ 2 :=
  ⟨821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) (ho : Odd 30) : ∃ q : ℕ, q.Prime ∧ 30 * (30 - 1) < q ∧ q < 30 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) (ho : Odd 31) : ∃ q : ℕ, q.Prime ∧ 31 * (31 - 1) < q ∧ q < 31 ^ 2 :=
  ⟨937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) (ho : Odd 32) : ∃ q : ℕ, q.Prime ∧ 32 * (32 - 1) < q ∧ q < 32 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (ho : Odd 33) : ∃ q : ℕ, q.Prime ∧ 33 * (33 - 1) < q ∧ q < 33 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (ho : Odd 34) : ∃ q : ℕ, q.Prime ∧ 34 * (34 - 1) < q ∧ q < 34 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (ho : Odd 35) : ∃ q : ℕ, q.Prime ∧ 35 * (35 - 1) < q ∧ q < 35 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (ho : Odd 36) : ∃ q : ℕ, q.Prime ∧ 36 * (36 - 1) < q ∧ q < 36 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) (ho : Odd 37) : ∃ q : ℕ, q.Prime ∧ 37 * (37 - 1) < q ∧ q < 37 ^ 2 :=
  ⟨1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) (ho : Odd 38) : ∃ q : ℕ, q.Prime ∧ 38 * (38 - 1) < q ∧ q < 38 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (ho : Odd 39) : ∃ q : ℕ, q.Prime ∧ 39 * (39 - 1) < q ∧ q < 39 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (ho : Odd 40) : ∃ q : ℕ, q.Prime ∧ 40 * (40 - 1) < q ∧ q < 40 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) (ho : Odd 41) : ∃ q : ℕ, q.Prime ∧ 41 * (41 - 1) < q ∧ q < 41 ^ 2 :=
  ⟨1657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) (ho : Odd 42) : ∃ q : ℕ, q.Prime ∧ 42 * (42 - 1) < q ∧ q < 42 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) (ho : Odd 43) : ∃ q : ℕ, q.Prime ∧ 43 * (43 - 1) < q ∧ q < 43 ^ 2 :=
  ⟨1811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) (ho : Odd 44) : ∃ q : ℕ, q.Prime ∧ 44 * (44 - 1) < q ∧ q < 44 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (ho : Odd 45) : ∃ q : ℕ, q.Prime ∧ 45 * (45 - 1) < q ∧ q < 45 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (ho : Odd 46) : ∃ q : ℕ, q.Prime ∧ 46 * (46 - 1) < q ∧ q < 46 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) (ho : Odd 47) : ∃ q : ℕ, q.Prime ∧ 47 * (47 - 1) < q ∧ q < 47 ^ 2 :=
  ⟨2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) (ho : Odd 48) : ∃ q : ℕ, q.Prime ∧ 48 * (48 - 1) < q ∧ q < 48 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (ho : Odd 49) : ∃ q : ℕ, q.Prime ∧ 49 * (49 - 1) < q ∧ q < 49 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (ho : Odd 50) : ∃ q : ℕ, q.Prime ∧ 50 * (50 - 1) < q ∧ q < 50 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (ho : Odd 51) : ∃ q : ℕ, q.Prime ∧ 51 * (51 - 1) < q ∧ q < 51 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (ho : Odd 52) : ∃ q : ℕ, q.Prime ∧ 52 * (52 - 1) < q ∧ q < 52 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) (ho : Odd 53) : ∃ q : ℕ, q.Prime ∧ 53 * (53 - 1) < q ∧ q < 53 ^ 2 :=
  ⟨2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) (ho : Odd 54) : ∃ q : ℕ, q.Prime ∧ 54 * (54 - 1) < q ∧ q < 54 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (ho : Odd 55) : ∃ q : ℕ, q.Prime ∧ 55 * (55 - 1) < q ∧ q < 55 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (ho : Odd 56) : ∃ q : ℕ, q.Prime ∧ 56 * (56 - 1) < q ∧ q < 56 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (ho : Odd 57) : ∃ q : ℕ, q.Prime ∧ 57 * (57 - 1) < q ∧ q < 57 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (ho : Odd 58) : ∃ q : ℕ, q.Prime ∧ 58 * (58 - 1) < q ∧ q < 58 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) (ho : Odd 59) : ∃ q : ℕ, q.Prime ∧ 59 * (59 - 1) < q ∧ q < 59 ^ 2 :=
  ⟨3433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) (ho : Odd 60) : ∃ q : ℕ, q.Prime ∧ 60 * (60 - 1) < q ∧ q < 60 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) (ho : Odd 61) : ∃ q : ℕ, q.Prime ∧ 61 * (61 - 1) < q ∧ q < 61 ^ 2 :=
  ⟨3671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) (ho : Odd 62) : ∃ q : ℕ, q.Prime ∧ 62 * (62 - 1) < q ∧ q < 62 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (ho : Odd 63) : ∃ q : ℕ, q.Prime ∧ 63 * (63 - 1) < q ∧ q < 63 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (ho : Odd 64) : ∃ q : ℕ, q.Prime ∧ 64 * (64 - 1) < q ∧ q < 64 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (ho : Odd 65) : ∃ q : ℕ, q.Prime ∧ 65 * (65 - 1) < q ∧ q < 65 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (ho : Odd 66) : ∃ q : ℕ, q.Prime ∧ 66 * (66 - 1) < q ∧ q < 66 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) (ho : Odd 67) : ∃ q : ℕ, q.Prime ∧ 67 * (67 - 1) < q ∧ q < 67 ^ 2 :=
  ⟨4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) (ho : Odd 68) : ∃ q : ℕ, q.Prime ∧ 68 * (68 - 1) < q ∧ q < 68 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (ho : Odd 69) : ∃ q : ℕ, q.Prime ∧ 69 * (69 - 1) < q ∧ q < 69 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (ho : Odd 70) : ∃ q : ℕ, q.Prime ∧ 70 * (70 - 1) < q ∧ q < 70 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) (ho : Odd 71) : ∃ q : ℕ, q.Prime ∧ 71 * (71 - 1) < q ∧ q < 71 ^ 2 :=
  ⟨4973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) (ho : Odd 72) : ∃ q : ℕ, q.Prime ∧ 72 * (72 - 1) < q ∧ q < 72 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) (ho : Odd 73) : ∃ q : ℕ, q.Prime ∧ 73 * (73 - 1) < q ∧ q < 73 ^ 2 :=
  ⟨5261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) (ho : Odd 74) : ∃ q : ℕ, q.Prime ∧ 74 * (74 - 1) < q ∧ q < 74 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (ho : Odd 75) : ∃ q : ℕ, q.Prime ∧ 75 * (75 - 1) < q ∧ q < 75 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (ho : Odd 76) : ∃ q : ℕ, q.Prime ∧ 76 * (76 - 1) < q ∧ q < 76 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (ho : Odd 77) : ∃ q : ℕ, q.Prime ∧ 77 * (77 - 1) < q ∧ q < 77 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (ho : Odd 78) : ∃ q : ℕ, q.Prime ∧ 78 * (78 - 1) < q ∧ q < 78 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) (ho : Odd 79) : ∃ q : ℕ, q.Prime ∧ 79 * (79 - 1) < q ∧ q < 79 ^ 2 :=
  ⟨6163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) (ho : Odd 80) : ∃ q : ℕ, q.Prime ∧ 80 * (80 - 1) < q ∧ q < 80 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (ho : Odd 81) : ∃ q : ℕ, q.Prime ∧ 81 * (81 - 1) < q ∧ q < 81 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (ho : Odd 82) : ∃ q : ℕ, q.Prime ∧ 82 * (82 - 1) < q ∧ q < 82 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) (ho : Odd 83) : ∃ q : ℕ, q.Prime ∧ 83 * (83 - 1) < q ∧ q < 83 ^ 2 :=
  ⟨6823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) (ho : Odd 84) : ∃ q : ℕ, q.Prime ∧ 84 * (84 - 1) < q ∧ q < 84 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (ho : Odd 85) : ∃ q : ℕ, q.Prime ∧ 85 * (85 - 1) < q ∧ q < 85 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (ho : Odd 86) : ∃ q : ℕ, q.Prime ∧ 86 * (86 - 1) < q ∧ q < 86 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (ho : Odd 87) : ∃ q : ℕ, q.Prime ∧ 87 * (87 - 1) < q ∧ q < 87 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (ho : Odd 88) : ∃ q : ℕ, q.Prime ∧ 88 * (88 - 1) < q ∧ q < 88 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) (ho : Odd 89) : ∃ q : ℕ, q.Prime ∧ 89 * (89 - 1) < q ∧ q < 89 ^ 2 :=
  ⟨7841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) (ho : Odd 90) : ∃ q : ℕ, q.Prime ∧ 90 * (90 - 1) < q ∧ q < 90 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (ho : Odd 91) : ∃ q : ℕ, q.Prime ∧ 91 * (91 - 1) < q ∧ q < 91 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (ho : Odd 92) : ∃ q : ℕ, q.Prime ∧ 92 * (92 - 1) < q ∧ q < 92 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (ho : Odd 93) : ∃ q : ℕ, q.Prime ∧ 93 * (93 - 1) < q ∧ q < 93 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (ho : Odd 94) : ∃ q : ℕ, q.Prime ∧ 94 * (94 - 1) < q ∧ q < 94 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (ho : Odd 95) : ∃ q : ℕ, q.Prime ∧ 95 * (95 - 1) < q ∧ q < 95 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (ho : Odd 96) : ∃ q : ℕ, q.Prime ∧ 96 * (96 - 1) < q ∧ q < 96 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) (ho : Odd 97) : ∃ q : ℕ, q.Prime ∧ 97 * (97 - 1) < q ∧ q < 97 ^ 2 :=
  ⟨9319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) (ho : Odd 98) : ∃ q : ℕ, q.Prime ∧ 98 * (98 - 1) < q ∧ q < 98 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (ho : Odd 99) : ∃ q : ℕ, q.Prime ∧ 99 * (99 - 1) < q ∧ q < 99 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (ho : Odd 100) : ∃ q : ℕ, q.Prime ∧ 100 * (100 - 1) < q ∧ q < 100 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) (ho : Odd 101) : ∃ q : ℕ, q.Prime ∧ 101 * (101 - 1) < q ∧ q < 101 ^ 2 :=
  ⟨10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (ho : Odd 102) : ∃ q : ℕ, q.Prime ∧ 102 * (102 - 1) < q ∧ q < 102 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (ho : Odd 103) : ∃ q : ℕ, q.Prime ∧ 103 * (103 - 1) < q ∧ q < 103 ^ 2 :=
  ⟨10513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) (ho : Odd 104) : ∃ q : ℕ, q.Prime ∧ 104 * (104 - 1) < q ∧ q < 104 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (ho : Odd 105) : ∃ q : ℕ, q.Prime ∧ 105 * (105 - 1) < q ∧ q < 105 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (ho : Odd 106) : ∃ q : ℕ, q.Prime ∧ 106 * (106 - 1) < q ∧ q < 106 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (ho : Odd 107) : ∃ q : ℕ, q.Prime ∧ 107 * (107 - 1) < q ∧ q < 107 ^ 2 :=
  ⟨11351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) (ho : Odd 108) : ∃ q : ℕ, q.Prime ∧ 108 * (108 - 1) < q ∧ q < 108 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (ho : Odd 109) : ∃ q : ℕ, q.Prime ∧ 109 * (109 - 1) < q ∧ q < 109 ^ 2 :=
  ⟨11777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) (ho : Odd 110) : ∃ q : ℕ, q.Prime ∧ 110 * (110 - 1) < q ∧ q < 110 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (ho : Odd 111) : ∃ q : ℕ, q.Prime ∧ 111 * (111 - 1) < q ∧ q < 111 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (ho : Odd 112) : ∃ q : ℕ, q.Prime ∧ 112 * (112 - 1) < q ∧ q < 112 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (ho : Odd 113) : ∃ q : ℕ, q.Prime ∧ 113 * (113 - 1) < q ∧ q < 113 ^ 2 :=
  ⟨12659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) (ho : Odd 114) : ∃ q : ℕ, q.Prime ∧ 114 * (114 - 1) < q ∧ q < 114 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (ho : Odd 115) : ∃ q : ℕ, q.Prime ∧ 115 * (115 - 1) < q ∧ q < 115 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (ho : Odd 116) : ∃ q : ℕ, q.Prime ∧ 116 * (116 - 1) < q ∧ q < 116 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (ho : Odd 117) : ∃ q : ℕ, q.Prime ∧ 117 * (117 - 1) < q ∧ q < 117 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (ho : Odd 118) : ∃ q : ℕ, q.Prime ∧ 118 * (118 - 1) < q ∧ q < 118 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (ho : Odd 119) : ∃ q : ℕ, q.Prime ∧ 119 * (119 - 1) < q ∧ q < 119 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (ho : Odd 120) : ∃ q : ℕ, q.Prime ∧ 120 * (120 - 1) < q ∧ q < 120 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (ho : Odd 121) : ∃ q : ℕ, q.Prime ∧ 121 * (121 - 1) < q ∧ q < 121 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (ho : Odd 122) : ∃ q : ℕ, q.Prime ∧ 122 * (122 - 1) < q ∧ q < 122 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (ho : Odd 123) : ∃ q : ℕ, q.Prime ∧ 123 * (123 - 1) < q ∧ q < 123 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (ho : Odd 124) : ∃ q : ℕ, q.Prime ∧ 124 * (124 - 1) < q ∧ q < 124 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (ho : Odd 125) : ∃ q : ℕ, q.Prime ∧ 125 * (125 - 1) < q ∧ q < 125 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (ho : Odd 126) : ∃ q : ℕ, q.Prime ∧ 126 * (126 - 1) < q ∧ q < 126 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (ho : Odd 127) : ∃ q : ℕ, q.Prime ∧ 127 * (127 - 1) < q ∧ q < 127 ^ 2 :=
  ⟨16007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) (ho : Odd 128) : ∃ q : ℕ, q.Prime ∧ 128 * (128 - 1) < q ∧ q < 128 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (ho : Odd 129) : ∃ q : ℕ, q.Prime ∧ 129 * (129 - 1) < q ∧ q < 129 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (ho : Odd 130) : ∃ q : ℕ, q.Prime ∧ 130 * (130 - 1) < q ∧ q < 130 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (ho : Odd 131) : ∃ q : ℕ, q.Prime ∧ 131 * (131 - 1) < q ∧ q < 131 ^ 2 :=
  ⟨17033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (ho : Odd 132) : ∃ q : ℕ, q.Prime ∧ 132 * (132 - 1) < q ∧ q < 132 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (ho : Odd 133) : ∃ q : ℕ, q.Prime ∧ 133 * (133 - 1) < q ∧ q < 133 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (ho : Odd 134) : ∃ q : ℕ, q.Prime ∧ 134 * (134 - 1) < q ∧ q < 134 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (ho : Odd 135) : ∃ q : ℕ, q.Prime ∧ 135 * (135 - 1) < q ∧ q < 135 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (ho : Odd 136) : ∃ q : ℕ, q.Prime ∧ 136 * (136 - 1) < q ∧ q < 136 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (ho : Odd 137) : ∃ q : ℕ, q.Prime ∧ 137 * (137 - 1) < q ∧ q < 137 ^ 2 :=
  ⟨18637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) (ho : Odd 138) : ∃ q : ℕ, q.Prime ∧ 138 * (138 - 1) < q ∧ q < 138 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (ho : Odd 139) : ∃ q : ℕ, q.Prime ∧ 139 * (139 - 1) < q ∧ q < 139 ^ 2 :=
  ⟨19183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) (ho : Odd 140) : ∃ q : ℕ, q.Prime ∧ 140 * (140 - 1) < q ∧ q < 140 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (ho : Odd 141) : ∃ q : ℕ, q.Prime ∧ 141 * (141 - 1) < q ∧ q < 141 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (ho : Odd 142) : ∃ q : ℕ, q.Prime ∧ 142 * (142 - 1) < q ∧ q < 142 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (ho : Odd 143) : ∃ q : ℕ, q.Prime ∧ 143 * (143 - 1) < q ∧ q < 143 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (ho : Odd 144) : ∃ q : ℕ, q.Prime ∧ 144 * (144 - 1) < q ∧ q < 144 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (ho : Odd 145) : ∃ q : ℕ, q.Prime ∧ 145 * (145 - 1) < q ∧ q < 145 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (ho : Odd 146) : ∃ q : ℕ, q.Prime ∧ 146 * (146 - 1) < q ∧ q < 146 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (ho : Odd 147) : ∃ q : ℕ, q.Prime ∧ 147 * (147 - 1) < q ∧ q < 147 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (ho : Odd 148) : ∃ q : ℕ, q.Prime ∧ 148 * (148 - 1) < q ∧ q < 148 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (ho : Odd 149) : ∃ q : ℕ, q.Prime ∧ 149 * (149 - 1) < q ∧ q < 149 ^ 2 :=
  ⟨22063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (ho : Odd 150) : ∃ q : ℕ, q.Prime ∧ 150 * (150 - 1) < q ∧ q < 150 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (ho : Odd 151) : ∃ q : ℕ, q.Prime ∧ 151 * (151 - 1) < q ∧ q < 151 ^ 2 :=
  ⟨22651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) (ho : Odd 152) : ∃ q : ℕ, q.Prime ∧ 152 * (152 - 1) < q ∧ q < 152 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (ho : Odd 153) : ∃ q : ℕ, q.Prime ∧ 153 * (153 - 1) < q ∧ q < 153 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (ho : Odd 154) : ∃ q : ℕ, q.Prime ∧ 154 * (154 - 1) < q ∧ q < 154 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (ho : Odd 155) : ∃ q : ℕ, q.Prime ∧ 155 * (155 - 1) < q ∧ q < 155 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) (ho : Odd 156) : ∃ q : ℕ, q.Prime ∧ 156 * (156 - 1) < q ∧ q < 156 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) (ho : Odd 157) : ∃ q : ℕ, q.Prime ∧ 157 * (157 - 1) < q ∧ q < 157 ^ 2 :=
  ⟨24499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) (ho : Odd 158) : ∃ q : ℕ, q.Prime ∧ 158 * (158 - 1) < q ∧ q < 158 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) (ho : Odd 159) : ∃ q : ℕ, q.Prime ∧ 159 * (159 - 1) < q ∧ q < 159 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) (ho : Odd 160) : ∃ q : ℕ, q.Prime ∧ 160 * (160 - 1) < q ∧ q < 160 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) (ho : Odd 161) : ∃ q : ℕ, q.Prime ∧ 161 * (161 - 1) < q ∧ q < 161 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (ho : Odd 162) : ∃ q : ℕ, q.Prime ∧ 162 * (162 - 1) < q ∧ q < 162 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) (ho : Odd 163) : ∃ q : ℕ, q.Prime ∧ 163 * (163 - 1) < q ∧ q < 163 ^ 2 :=
  ⟨26407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) (ho : Odd 164) : ∃ q : ℕ, q.Prime ∧ 164 * (164 - 1) < q ∧ q < 164 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) (ho : Odd 165) : ∃ q : ℕ, q.Prime ∧ 165 * (165 - 1) < q ∧ q < 165 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (ho : Odd 166) : ∃ q : ℕ, q.Prime ∧ 166 * (166 - 1) < q ∧ q < 166 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) (ho : Odd 167) : ∃ q : ℕ, q.Prime ∧ 167 * (167 - 1) < q ∧ q < 167 ^ 2 :=
  ⟨27733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) (ho : Odd 168) : ∃ q : ℕ, q.Prime ∧ 168 * (168 - 1) < q ∧ q < 168 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) (ho : Odd 169) : ∃ q : ℕ, q.Prime ∧ 169 * (169 - 1) < q ∧ q < 169 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (ho : Odd 170) : ∃ q : ℕ, q.Prime ∧ 170 * (170 - 1) < q ∧ q < 170 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) (ho : Odd 171) : ∃ q : ℕ, q.Prime ∧ 171 * (171 - 1) < q ∧ q < 171 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) (ho : Odd 172) : ∃ q : ℕ, q.Prime ∧ 172 * (172 - 1) < q ∧ q < 172 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) (ho : Odd 173) : ∃ q : ℕ, q.Prime ∧ 173 * (173 - 1) < q ∧ q < 173 ^ 2 :=
  ⟨29759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) (ho : Odd 174) : ∃ q : ℕ, q.Prime ∧ 174 * (174 - 1) < q ∧ q < 174 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) (ho : Odd 175) : ∃ q : ℕ, q.Prime ∧ 175 * (175 - 1) < q ∧ q < 175 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) (ho : Odd 176) : ∃ q : ℕ, q.Prime ∧ 176 * (176 - 1) < q ∧ q < 176 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) (ho : Odd 177) : ∃ q : ℕ, q.Prime ∧ 177 * (177 - 1) < q ∧ q < 177 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (ho : Odd 178) : ∃ q : ℕ, q.Prime ∧ 178 * (178 - 1) < q ∧ q < 178 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) (ho : Odd 179) : ∃ q : ℕ, q.Prime ∧ 179 * (179 - 1) < q ∧ q < 179 ^ 2 :=
  ⟨31873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) (ho : Odd 180) : ∃ q : ℕ, q.Prime ∧ 180 * (180 - 1) < q ∧ q < 180 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) (ho : Odd 181) : ∃ q : ℕ, q.Prime ∧ 181 * (181 - 1) < q ∧ q < 181 ^ 2 :=
  ⟨32587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) (ho : Odd 182) : ∃ q : ℕ, q.Prime ∧ 182 * (182 - 1) < q ∧ q < 182 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) (ho : Odd 183) : ∃ q : ℕ, q.Prime ∧ 183 * (183 - 1) < q ∧ q < 183 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) (ho : Odd 184) : ∃ q : ℕ, q.Prime ∧ 184 * (184 - 1) < q ∧ q < 184 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) (ho : Odd 185) : ∃ q : ℕ, q.Prime ∧ 185 * (185 - 1) < q ∧ q < 185 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (ho : Odd 186) : ∃ q : ℕ, q.Prime ∧ 186 * (186 - 1) < q ∧ q < 186 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) (ho : Odd 187) : ∃ q : ℕ, q.Prime ∧ 187 * (187 - 1) < q ∧ q < 187 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) (ho : Odd 188) : ∃ q : ℕ, q.Prime ∧ 188 * (188 - 1) < q ∧ q < 188 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) (ho : Odd 189) : ∃ q : ℕ, q.Prime ∧ 189 * (189 - 1) < q ∧ q < 189 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (ho : Odd 190) : ∃ q : ℕ, q.Prime ∧ 190 * (190 - 1) < q ∧ q < 190 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) (ho : Odd 191) : ∃ q : ℕ, q.Prime ∧ 191 * (191 - 1) < q ∧ q < 191 ^ 2 :=
  ⟨36293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) (ho : Odd 192) : ∃ q : ℕ, q.Prime ∧ 192 * (192 - 1) < q ∧ q < 192 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) (ho : Odd 193) : ∃ q : ℕ, q.Prime ∧ 193 * (193 - 1) < q ∧ q < 193 ^ 2 :=
  ⟨37057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) (ho : Odd 194) : ∃ q : ℕ, q.Prime ∧ 194 * (194 - 1) < q ∧ q < 194 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) (ho : Odd 195) : ∃ q : ℕ, q.Prime ∧ 195 * (195 - 1) < q ∧ q < 195 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) (ho : Odd 196) : ∃ q : ℕ, q.Prime ∧ 196 * (196 - 1) < q ∧ q < 196 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) (ho : Odd 197) : ∃ q : ℕ, q.Prime ∧ 197 * (197 - 1) < q ∧ q < 197 ^ 2 :=
  ⟨38629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) (ho : Odd 198) : ∃ q : ℕ, q.Prime ∧ 198 * (198 - 1) < q ∧ q < 198 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) (ho : Odd 199) : ∃ q : ℕ, q.Prime ∧ 199 * (199 - 1) < q ∧ q < 199 ^ 2 :=
  ⟨39409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) (ho : Odd 200) : ∃ q : ℕ, q.Prime ∧ 200 * (200 - 1) < q ∧ q < 200 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_block_3_22 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 22) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_3 hp ho
  · exact exists_4 hp ho
  · exact exists_5 hp ho
  · exact exists_6 hp ho
  · exact exists_7 hp ho
  · exact exists_8 hp ho
  · exact exists_9 hp ho
  · exact exists_10 hp ho
  · exact exists_11 hp ho
  · exact exists_12 hp ho
  · exact exists_13 hp ho
  · exact exists_14 hp ho
  · exact exists_15 hp ho
  · exact exists_16 hp ho
  · exact exists_17 hp ho
  · exact exists_18 hp ho
  · exact exists_19 hp ho
  · exact exists_20 hp ho
  · exact exists_21 hp ho
  · exact exists_22 hp ho
private theorem exists_block_23_42 (p : ℕ) (hlo : 23 ≤ p) (hhi : p ≤ 42) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_23 hp ho
  · exact exists_24 hp ho
  · exact exists_25 hp ho
  · exact exists_26 hp ho
  · exact exists_27 hp ho
  · exact exists_28 hp ho
  · exact exists_29 hp ho
  · exact exists_30 hp ho
  · exact exists_31 hp ho
  · exact exists_32 hp ho
  · exact exists_33 hp ho
  · exact exists_34 hp ho
  · exact exists_35 hp ho
  · exact exists_36 hp ho
  · exact exists_37 hp ho
  · exact exists_38 hp ho
  · exact exists_39 hp ho
  · exact exists_40 hp ho
  · exact exists_41 hp ho
  · exact exists_42 hp ho
private theorem exists_block_43_62 (p : ℕ) (hlo : 43 ≤ p) (hhi : p ≤ 62) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_43 hp ho
  · exact exists_44 hp ho
  · exact exists_45 hp ho
  · exact exists_46 hp ho
  · exact exists_47 hp ho
  · exact exists_48 hp ho
  · exact exists_49 hp ho
  · exact exists_50 hp ho
  · exact exists_51 hp ho
  · exact exists_52 hp ho
  · exact exists_53 hp ho
  · exact exists_54 hp ho
  · exact exists_55 hp ho
  · exact exists_56 hp ho
  · exact exists_57 hp ho
  · exact exists_58 hp ho
  · exact exists_59 hp ho
  · exact exists_60 hp ho
  · exact exists_61 hp ho
  · exact exists_62 hp ho
private theorem exists_block_63_82 (p : ℕ) (hlo : 63 ≤ p) (hhi : p ≤ 82) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_63 hp ho
  · exact exists_64 hp ho
  · exact exists_65 hp ho
  · exact exists_66 hp ho
  · exact exists_67 hp ho
  · exact exists_68 hp ho
  · exact exists_69 hp ho
  · exact exists_70 hp ho
  · exact exists_71 hp ho
  · exact exists_72 hp ho
  · exact exists_73 hp ho
  · exact exists_74 hp ho
  · exact exists_75 hp ho
  · exact exists_76 hp ho
  · exact exists_77 hp ho
  · exact exists_78 hp ho
  · exact exists_79 hp ho
  · exact exists_80 hp ho
  · exact exists_81 hp ho
  · exact exists_82 hp ho
private theorem exists_block_83_102 (p : ℕ) (hlo : 83 ≤ p) (hhi : p ≤ 102) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_83 hp ho
  · exact exists_84 hp ho
  · exact exists_85 hp ho
  · exact exists_86 hp ho
  · exact exists_87 hp ho
  · exact exists_88 hp ho
  · exact exists_89 hp ho
  · exact exists_90 hp ho
  · exact exists_91 hp ho
  · exact exists_92 hp ho
  · exact exists_93 hp ho
  · exact exists_94 hp ho
  · exact exists_95 hp ho
  · exact exists_96 hp ho
  · exact exists_97 hp ho
  · exact exists_98 hp ho
  · exact exists_99 hp ho
  · exact exists_100 hp ho
  · exact exists_101 hp ho
  · exact exists_102 hp ho
private theorem exists_block_103_122 (p : ℕ) (hlo : 103 ≤ p) (hhi : p ≤ 122) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_103 hp ho
  · exact exists_104 hp ho
  · exact exists_105 hp ho
  · exact exists_106 hp ho
  · exact exists_107 hp ho
  · exact exists_108 hp ho
  · exact exists_109 hp ho
  · exact exists_110 hp ho
  · exact exists_111 hp ho
  · exact exists_112 hp ho
  · exact exists_113 hp ho
  · exact exists_114 hp ho
  · exact exists_115 hp ho
  · exact exists_116 hp ho
  · exact exists_117 hp ho
  · exact exists_118 hp ho
  · exact exists_119 hp ho
  · exact exists_120 hp ho
  · exact exists_121 hp ho
  · exact exists_122 hp ho
private theorem exists_block_123_142 (p : ℕ) (hlo : 123 ≤ p) (hhi : p ≤ 142) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_123 hp ho
  · exact exists_124 hp ho
  · exact exists_125 hp ho
  · exact exists_126 hp ho
  · exact exists_127 hp ho
  · exact exists_128 hp ho
  · exact exists_129 hp ho
  · exact exists_130 hp ho
  · exact exists_131 hp ho
  · exact exists_132 hp ho
  · exact exists_133 hp ho
  · exact exists_134 hp ho
  · exact exists_135 hp ho
  · exact exists_136 hp ho
  · exact exists_137 hp ho
  · exact exists_138 hp ho
  · exact exists_139 hp ho
  · exact exists_140 hp ho
  · exact exists_141 hp ho
  · exact exists_142 hp ho
private theorem exists_block_143_162 (p : ℕ) (hlo : 143 ≤ p) (hhi : p ≤ 162) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_143 hp ho
  · exact exists_144 hp ho
  · exact exists_145 hp ho
  · exact exists_146 hp ho
  · exact exists_147 hp ho
  · exact exists_148 hp ho
  · exact exists_149 hp ho
  · exact exists_150 hp ho
  · exact exists_151 hp ho
  · exact exists_152 hp ho
  · exact exists_153 hp ho
  · exact exists_154 hp ho
  · exact exists_155 hp ho
  · exact exists_156 hp ho
  · exact exists_157 hp ho
  · exact exists_158 hp ho
  · exact exists_159 hp ho
  · exact exists_160 hp ho
  · exact exists_161 hp ho
  · exact exists_162 hp ho
private theorem exists_block_163_182 (p : ℕ) (hlo : 163 ≤ p) (hhi : p ≤ 182) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_163 hp ho
  · exact exists_164 hp ho
  · exact exists_165 hp ho
  · exact exists_166 hp ho
  · exact exists_167 hp ho
  · exact exists_168 hp ho
  · exact exists_169 hp ho
  · exact exists_170 hp ho
  · exact exists_171 hp ho
  · exact exists_172 hp ho
  · exact exists_173 hp ho
  · exact exists_174 hp ho
  · exact exists_175 hp ho
  · exact exists_176 hp ho
  · exact exists_177 hp ho
  · exact exists_178 hp ho
  · exact exists_179 hp ho
  · exact exists_180 hp ho
  · exact exists_181 hp ho
  · exact exists_182 hp ho
private theorem exists_block_183_200 (p : ℕ) (hlo : 183 ≤ p) (hhi : p ≤ 200) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_183 hp ho
  · exact exists_184 hp ho
  · exact exists_185 hp ho
  · exact exists_186 hp ho
  · exact exists_187 hp ho
  · exact exists_188 hp ho
  · exact exists_189 hp ho
  · exact exists_190 hp ho
  · exact exists_191 hp ho
  · exact exists_192 hp ho
  · exact exists_193 hp ho
  · exact exists_194 hp ho
  · exact exists_195 hp ho
  · exact exists_196 hp ho
  · exact exists_197 hp ho
  · exact exists_198 hp ho
  · exact exists_199 hp ho
  · exact exists_200 hp ho

private theorem exists_of_range (p : ℕ) (hlo : 3 ≤ p) (hN : p ≤ 200) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  rcases Nat.lt_or_ge p 23 with h23 | h23
  · exact exists_block_3_22 p hlo (Nat.lt_succ_iff.mp h23) hp ho
  rcases Nat.lt_or_ge p 43 with h43 | h43
  · exact exists_block_23_42 p h23 (Nat.lt_succ_iff.mp h43) hp ho
  rcases Nat.lt_or_ge p 63 with h63 | h63
  · exact exists_block_43_62 p h43 (Nat.lt_succ_iff.mp h63) hp ho
  rcases Nat.lt_or_ge p 83 with h83 | h83
  · exact exists_block_63_82 p h63 (Nat.lt_succ_iff.mp h83) hp ho
  rcases Nat.lt_or_ge p 103 with h103 | h103
  · exact exists_block_83_102 p h83 (Nat.lt_succ_iff.mp h103) hp ho
  rcases Nat.lt_or_ge p 123 with h123 | h123
  · exact exists_block_103_122 p h103 (Nat.lt_succ_iff.mp h123) hp ho
  rcases Nat.lt_or_ge p 143 with h143 | h143
  · exact exists_block_123_142 p h123 (Nat.lt_succ_iff.mp h143) hp ho
  rcases Nat.lt_or_ge p 163 with h163 | h163
  · exact exists_block_143_162 p h143 (Nat.lt_succ_iff.mp h163) hp ho
  rcases Nat.lt_or_ge p 183 with h183 | h183
  · exact exists_block_163_182 p h163 (Nat.lt_succ_iff.mp h183) hp ho
  exact exists_block_183_200 p h183 hN hp ho

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≤ 200 → ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 200 < p → ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2

theorem H1_holds : H1 := by
  intro p hp ho hhi
  have h3 : 3 ≤ p := by have := hp.two_le; rcases ho with ⟨k, hk⟩; omega
  exact exists_of_range p h3 hhi hp ho

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p hp ho
  rcases Nat.lt_or_ge 200 p with h | h
  · exact h2 p hp ho h
  · exact h1 p hp ho h

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H1_R1
