import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1
import Mathlib

/-
  Every k with 7 ≤ k ≤ 200 has primes in (k*(k-1), k^2) and (k^2, k*(k+1)).
  The leftover is every k > 200.
-/

namespace OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1

private theorem exists_7 : (∃ p : ℕ, p.Prime ∧ 7 * (7 - 1) < p ∧ p < 7 * 7) ∧ (∃ p : ℕ, p.Prime ∧ 7 * 7 < p ∧ p < 7 * (7 + 1)) :=
  ⟨⟨43, by norm_num, by norm_num, by norm_num⟩, ⟨53, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_8 : (∃ p : ℕ, p.Prime ∧ 8 * (8 - 1) < p ∧ p < 8 * 8) ∧ (∃ p : ℕ, p.Prime ∧ 8 * 8 < p ∧ p < 8 * (8 + 1)) :=
  ⟨⟨59, by norm_num, by norm_num, by norm_num⟩, ⟨67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_9 : (∃ p : ℕ, p.Prime ∧ 9 * (9 - 1) < p ∧ p < 9 * 9) ∧ (∃ p : ℕ, p.Prime ∧ 9 * 9 < p ∧ p < 9 * (9 + 1)) :=
  ⟨⟨73, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_10 : (∃ p : ℕ, p.Prime ∧ 10 * (10 - 1) < p ∧ p < 10 * 10) ∧ (∃ p : ℕ, p.Prime ∧ 10 * 10 < p ∧ p < 10 * (10 + 1)) :=
  ⟨⟨97, by norm_num, by norm_num, by norm_num⟩, ⟨101, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_11 : (∃ p : ℕ, p.Prime ∧ 11 * (11 - 1) < p ∧ p < 11 * 11) ∧ (∃ p : ℕ, p.Prime ∧ 11 * 11 < p ∧ p < 11 * (11 + 1)) :=
  ⟨⟨113, by norm_num, by norm_num, by norm_num⟩, ⟨127, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_12 : (∃ p : ℕ, p.Prime ∧ 12 * (12 - 1) < p ∧ p < 12 * 12) ∧ (∃ p : ℕ, p.Prime ∧ 12 * 12 < p ∧ p < 12 * (12 + 1)) :=
  ⟨⟨137, by norm_num, by norm_num, by norm_num⟩, ⟨149, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_13 : (∃ p : ℕ, p.Prime ∧ 13 * (13 - 1) < p ∧ p < 13 * 13) ∧ (∃ p : ℕ, p.Prime ∧ 13 * 13 < p ∧ p < 13 * (13 + 1)) :=
  ⟨⟨157, by norm_num, by norm_num, by norm_num⟩, ⟨173, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_14 : (∃ p : ℕ, p.Prime ∧ 14 * (14 - 1) < p ∧ p < 14 * 14) ∧ (∃ p : ℕ, p.Prime ∧ 14 * 14 < p ∧ p < 14 * (14 + 1)) :=
  ⟨⟨191, by norm_num, by norm_num, by norm_num⟩, ⟨197, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_15 : (∃ p : ℕ, p.Prime ∧ 15 * (15 - 1) < p ∧ p < 15 * 15) ∧ (∃ p : ℕ, p.Prime ∧ 15 * 15 < p ∧ p < 15 * (15 + 1)) :=
  ⟨⟨211, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_16 : (∃ p : ℕ, p.Prime ∧ 16 * (16 - 1) < p ∧ p < 16 * 16) ∧ (∃ p : ℕ, p.Prime ∧ 16 * 16 < p ∧ p < 16 * (16 + 1)) :=
  ⟨⟨241, by norm_num, by norm_num, by norm_num⟩, ⟨257, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_17 : (∃ p : ℕ, p.Prime ∧ 17 * (17 - 1) < p ∧ p < 17 * 17) ∧ (∃ p : ℕ, p.Prime ∧ 17 * 17 < p ∧ p < 17 * (17 + 1)) :=
  ⟨⟨277, by norm_num, by norm_num, by norm_num⟩, ⟨293, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_18 : (∃ p : ℕ, p.Prime ∧ 18 * (18 - 1) < p ∧ p < 18 * 18) ∧ (∃ p : ℕ, p.Prime ∧ 18 * 18 < p ∧ p < 18 * (18 + 1)) :=
  ⟨⟨307, by norm_num, by norm_num, by norm_num⟩, ⟨331, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_19 : (∃ p : ℕ, p.Prime ∧ 19 * (19 - 1) < p ∧ p < 19 * 19) ∧ (∃ p : ℕ, p.Prime ∧ 19 * 19 < p ∧ p < 19 * (19 + 1)) :=
  ⟨⟨347, by norm_num, by norm_num, by norm_num⟩, ⟨367, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_20 : (∃ p : ℕ, p.Prime ∧ 20 * (20 - 1) < p ∧ p < 20 * 20) ∧ (∃ p : ℕ, p.Prime ∧ 20 * 20 < p ∧ p < 20 * (20 + 1)) :=
  ⟨⟨383, by norm_num, by norm_num, by norm_num⟩, ⟨401, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_21 : (∃ p : ℕ, p.Prime ∧ 21 * (21 - 1) < p ∧ p < 21 * 21) ∧ (∃ p : ℕ, p.Prime ∧ 21 * 21 < p ∧ p < 21 * (21 + 1)) :=
  ⟨⟨421, by norm_num, by norm_num, by norm_num⟩, ⟨443, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_22 : (∃ p : ℕ, p.Prime ∧ 22 * (22 - 1) < p ∧ p < 22 * 22) ∧ (∃ p : ℕ, p.Prime ∧ 22 * 22 < p ∧ p < 22 * (22 + 1)) :=
  ⟨⟨463, by norm_num, by norm_num, by norm_num⟩, ⟨487, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_23 : (∃ p : ℕ, p.Prime ∧ 23 * (23 - 1) < p ∧ p < 23 * 23) ∧ (∃ p : ℕ, p.Prime ∧ 23 * 23 < p ∧ p < 23 * (23 + 1)) :=
  ⟨⟨509, by norm_num, by norm_num, by norm_num⟩, ⟨541, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_24 : (∃ p : ℕ, p.Prime ∧ 24 * (24 - 1) < p ∧ p < 24 * 24) ∧ (∃ p : ℕ, p.Prime ∧ 24 * 24 < p ∧ p < 24 * (24 + 1)) :=
  ⟨⟨557, by norm_num, by norm_num, by norm_num⟩, ⟨577, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_25 : (∃ p : ℕ, p.Prime ∧ 25 * (25 - 1) < p ∧ p < 25 * 25) ∧ (∃ p : ℕ, p.Prime ∧ 25 * 25 < p ∧ p < 25 * (25 + 1)) :=
  ⟨⟨601, by norm_num, by norm_num, by norm_num⟩, ⟨631, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_26 : (∃ p : ℕ, p.Prime ∧ 26 * (26 - 1) < p ∧ p < 26 * 26) ∧ (∃ p : ℕ, p.Prime ∧ 26 * 26 < p ∧ p < 26 * (26 + 1)) :=
  ⟨⟨653, by norm_num, by norm_num, by norm_num⟩, ⟨677, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_27 : (∃ p : ℕ, p.Prime ∧ 27 * (27 - 1) < p ∧ p < 27 * 27) ∧ (∃ p : ℕ, p.Prime ∧ 27 * 27 < p ∧ p < 27 * (27 + 1)) :=
  ⟨⟨709, by norm_num, by norm_num, by norm_num⟩, ⟨733, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_28 : (∃ p : ℕ, p.Prime ∧ 28 * (28 - 1) < p ∧ p < 28 * 28) ∧ (∃ p : ℕ, p.Prime ∧ 28 * 28 < p ∧ p < 28 * (28 + 1)) :=
  ⟨⟨757, by norm_num, by norm_num, by norm_num⟩, ⟨787, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_29 : (∃ p : ℕ, p.Prime ∧ 29 * (29 - 1) < p ∧ p < 29 * 29) ∧ (∃ p : ℕ, p.Prime ∧ 29 * 29 < p ∧ p < 29 * (29 + 1)) :=
  ⟨⟨821, by norm_num, by norm_num, by norm_num⟩, ⟨853, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_30 : (∃ p : ℕ, p.Prime ∧ 30 * (30 - 1) < p ∧ p < 30 * 30) ∧ (∃ p : ℕ, p.Prime ∧ 30 * 30 < p ∧ p < 30 * (30 + 1)) :=
  ⟨⟨877, by norm_num, by norm_num, by norm_num⟩, ⟨907, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_31 : (∃ p : ℕ, p.Prime ∧ 31 * (31 - 1) < p ∧ p < 31 * 31) ∧ (∃ p : ℕ, p.Prime ∧ 31 * 31 < p ∧ p < 31 * (31 + 1)) :=
  ⟨⟨937, by norm_num, by norm_num, by norm_num⟩, ⟨967, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_32 : (∃ p : ℕ, p.Prime ∧ 32 * (32 - 1) < p ∧ p < 32 * 32) ∧ (∃ p : ℕ, p.Prime ∧ 32 * 32 < p ∧ p < 32 * (32 + 1)) :=
  ⟨⟨997, by norm_num, by norm_num, by norm_num⟩, ⟨1031, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_33 : (∃ p : ℕ, p.Prime ∧ 33 * (33 - 1) < p ∧ p < 33 * 33) ∧ (∃ p : ℕ, p.Prime ∧ 33 * 33 < p ∧ p < 33 * (33 + 1)) :=
  ⟨⟨1061, by norm_num, by norm_num, by norm_num⟩, ⟨1091, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_34 : (∃ p : ℕ, p.Prime ∧ 34 * (34 - 1) < p ∧ p < 34 * 34) ∧ (∃ p : ℕ, p.Prime ∧ 34 * 34 < p ∧ p < 34 * (34 + 1)) :=
  ⟨⟨1123, by norm_num, by norm_num, by norm_num⟩, ⟨1163, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_35 : (∃ p : ℕ, p.Prime ∧ 35 * (35 - 1) < p ∧ p < 35 * 35) ∧ (∃ p : ℕ, p.Prime ∧ 35 * 35 < p ∧ p < 35 * (35 + 1)) :=
  ⟨⟨1193, by norm_num, by norm_num, by norm_num⟩, ⟨1229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_36 : (∃ p : ℕ, p.Prime ∧ 36 * (36 - 1) < p ∧ p < 36 * 36) ∧ (∃ p : ℕ, p.Prime ∧ 36 * 36 < p ∧ p < 36 * (36 + 1)) :=
  ⟨⟨1277, by norm_num, by norm_num, by norm_num⟩, ⟨1297, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_37 : (∃ p : ℕ, p.Prime ∧ 37 * (37 - 1) < p ∧ p < 37 * 37) ∧ (∃ p : ℕ, p.Prime ∧ 37 * 37 < p ∧ p < 37 * (37 + 1)) :=
  ⟨⟨1361, by norm_num, by norm_num, by norm_num⟩, ⟨1373, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_38 : (∃ p : ℕ, p.Prime ∧ 38 * (38 - 1) < p ∧ p < 38 * 38) ∧ (∃ p : ℕ, p.Prime ∧ 38 * 38 < p ∧ p < 38 * (38 + 1)) :=
  ⟨⟨1409, by norm_num, by norm_num, by norm_num⟩, ⟨1447, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_39 : (∃ p : ℕ, p.Prime ∧ 39 * (39 - 1) < p ∧ p < 39 * 39) ∧ (∃ p : ℕ, p.Prime ∧ 39 * 39 < p ∧ p < 39 * (39 + 1)) :=
  ⟨⟨1483, by norm_num, by norm_num, by norm_num⟩, ⟨1523, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_40 : (∃ p : ℕ, p.Prime ∧ 40 * (40 - 1) < p ∧ p < 40 * 40) ∧ (∃ p : ℕ, p.Prime ∧ 40 * 40 < p ∧ p < 40 * (40 + 1)) :=
  ⟨⟨1567, by norm_num, by norm_num, by norm_num⟩, ⟨1601, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_41 : (∃ p : ℕ, p.Prime ∧ 41 * (41 - 1) < p ∧ p < 41 * 41) ∧ (∃ p : ℕ, p.Prime ∧ 41 * 41 < p ∧ p < 41 * (41 + 1)) :=
  ⟨⟨1657, by norm_num, by norm_num, by norm_num⟩, ⟨1693, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_42 : (∃ p : ℕ, p.Prime ∧ 42 * (42 - 1) < p ∧ p < 42 * 42) ∧ (∃ p : ℕ, p.Prime ∧ 42 * 42 < p ∧ p < 42 * (42 + 1)) :=
  ⟨⟨1723, by norm_num, by norm_num, by norm_num⟩, ⟨1777, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_43 : (∃ p : ℕ, p.Prime ∧ 43 * (43 - 1) < p ∧ p < 43 * 43) ∧ (∃ p : ℕ, p.Prime ∧ 43 * 43 < p ∧ p < 43 * (43 + 1)) :=
  ⟨⟨1811, by norm_num, by norm_num, by norm_num⟩, ⟨1861, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_44 : (∃ p : ℕ, p.Prime ∧ 44 * (44 - 1) < p ∧ p < 44 * 44) ∧ (∃ p : ℕ, p.Prime ∧ 44 * 44 < p ∧ p < 44 * (44 + 1)) :=
  ⟨⟨1901, by norm_num, by norm_num, by norm_num⟩, ⟨1949, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_45 : (∃ p : ℕ, p.Prime ∧ 45 * (45 - 1) < p ∧ p < 45 * 45) ∧ (∃ p : ℕ, p.Prime ∧ 45 * 45 < p ∧ p < 45 * (45 + 1)) :=
  ⟨⟨1987, by norm_num, by norm_num, by norm_num⟩, ⟨2027, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_46 : (∃ p : ℕ, p.Prime ∧ 46 * (46 - 1) < p ∧ p < 46 * 46) ∧ (∃ p : ℕ, p.Prime ∧ 46 * 46 < p ∧ p < 46 * (46 + 1)) :=
  ⟨⟨2081, by norm_num, by norm_num, by norm_num⟩, ⟨2129, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_47 : (∃ p : ℕ, p.Prime ∧ 47 * (47 - 1) < p ∧ p < 47 * 47) ∧ (∃ p : ℕ, p.Prime ∧ 47 * 47 < p ∧ p < 47 * (47 + 1)) :=
  ⟨⟨2179, by norm_num, by norm_num, by norm_num⟩, ⟨2213, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_48 : (∃ p : ℕ, p.Prime ∧ 48 * (48 - 1) < p ∧ p < 48 * 48) ∧ (∃ p : ℕ, p.Prime ∧ 48 * 48 < p ∧ p < 48 * (48 + 1)) :=
  ⟨⟨2267, by norm_num, by norm_num, by norm_num⟩, ⟨2309, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_49 : (∃ p : ℕ, p.Prime ∧ 49 * (49 - 1) < p ∧ p < 49 * 49) ∧ (∃ p : ℕ, p.Prime ∧ 49 * 49 < p ∧ p < 49 * (49 + 1)) :=
  ⟨⟨2357, by norm_num, by norm_num, by norm_num⟩, ⟨2411, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_50 : (∃ p : ℕ, p.Prime ∧ 50 * (50 - 1) < p ∧ p < 50 * 50) ∧ (∃ p : ℕ, p.Prime ∧ 50 * 50 < p ∧ p < 50 * (50 + 1)) :=
  ⟨⟨2459, by norm_num, by norm_num, by norm_num⟩, ⟨2503, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_51 : (∃ p : ℕ, p.Prime ∧ 51 * (51 - 1) < p ∧ p < 51 * 51) ∧ (∃ p : ℕ, p.Prime ∧ 51 * 51 < p ∧ p < 51 * (51 + 1)) :=
  ⟨⟨2551, by norm_num, by norm_num, by norm_num⟩, ⟨2609, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_52 : (∃ p : ℕ, p.Prime ∧ 52 * (52 - 1) < p ∧ p < 52 * 52) ∧ (∃ p : ℕ, p.Prime ∧ 52 * 52 < p ∧ p < 52 * (52 + 1)) :=
  ⟨⟨2657, by norm_num, by norm_num, by norm_num⟩, ⟨2707, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_53 : (∃ p : ℕ, p.Prime ∧ 53 * (53 - 1) < p ∧ p < 53 * 53) ∧ (∃ p : ℕ, p.Prime ∧ 53 * 53 < p ∧ p < 53 * (53 + 1)) :=
  ⟨⟨2767, by norm_num, by norm_num, by norm_num⟩, ⟨2819, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_54 : (∃ p : ℕ, p.Prime ∧ 54 * (54 - 1) < p ∧ p < 54 * 54) ∧ (∃ p : ℕ, p.Prime ∧ 54 * 54 < p ∧ p < 54 * (54 + 1)) :=
  ⟨⟨2879, by norm_num, by norm_num, by norm_num⟩, ⟨2917, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_55 : (∃ p : ℕ, p.Prime ∧ 55 * (55 - 1) < p ∧ p < 55 * 55) ∧ (∃ p : ℕ, p.Prime ∧ 55 * 55 < p ∧ p < 55 * (55 + 1)) :=
  ⟨⟨2971, by norm_num, by norm_num, by norm_num⟩, ⟨3037, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_56 : (∃ p : ℕ, p.Prime ∧ 56 * (56 - 1) < p ∧ p < 56 * 56) ∧ (∃ p : ℕ, p.Prime ∧ 56 * 56 < p ∧ p < 56 * (56 + 1)) :=
  ⟨⟨3083, by norm_num, by norm_num, by norm_num⟩, ⟨3137, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_57 : (∃ p : ℕ, p.Prime ∧ 57 * (57 - 1) < p ∧ p < 57 * 57) ∧ (∃ p : ℕ, p.Prime ∧ 57 * 57 < p ∧ p < 57 * (57 + 1)) :=
  ⟨⟨3203, by norm_num, by norm_num, by norm_num⟩, ⟨3251, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_58 : (∃ p : ℕ, p.Prime ∧ 58 * (58 - 1) < p ∧ p < 58 * 58) ∧ (∃ p : ℕ, p.Prime ∧ 58 * 58 < p ∧ p < 58 * (58 + 1)) :=
  ⟨⟨3307, by norm_num, by norm_num, by norm_num⟩, ⟨3371, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_59 : (∃ p : ℕ, p.Prime ∧ 59 * (59 - 1) < p ∧ p < 59 * 59) ∧ (∃ p : ℕ, p.Prime ∧ 59 * 59 < p ∧ p < 59 * (59 + 1)) :=
  ⟨⟨3433, by norm_num, by norm_num, by norm_num⟩, ⟨3491, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_60 : (∃ p : ℕ, p.Prime ∧ 60 * (60 - 1) < p ∧ p < 60 * 60) ∧ (∃ p : ℕ, p.Prime ∧ 60 * 60 < p ∧ p < 60 * (60 + 1)) :=
  ⟨⟨3541, by norm_num, by norm_num, by norm_num⟩, ⟨3607, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_61 : (∃ p : ℕ, p.Prime ∧ 61 * (61 - 1) < p ∧ p < 61 * 61) ∧ (∃ p : ℕ, p.Prime ∧ 61 * 61 < p ∧ p < 61 * (61 + 1)) :=
  ⟨⟨3671, by norm_num, by norm_num, by norm_num⟩, ⟨3727, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_62 : (∃ p : ℕ, p.Prime ∧ 62 * (62 - 1) < p ∧ p < 62 * 62) ∧ (∃ p : ℕ, p.Prime ∧ 62 * 62 < p ∧ p < 62 * (62 + 1)) :=
  ⟨⟨3793, by norm_num, by norm_num, by norm_num⟩, ⟨3847, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_63 : (∃ p : ℕ, p.Prime ∧ 63 * (63 - 1) < p ∧ p < 63 * 63) ∧ (∃ p : ℕ, p.Prime ∧ 63 * 63 < p ∧ p < 63 * (63 + 1)) :=
  ⟨⟨3907, by norm_num, by norm_num, by norm_num⟩, ⟨3989, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_64 : (∃ p : ℕ, p.Prime ∧ 64 * (64 - 1) < p ∧ p < 64 * 64) ∧ (∃ p : ℕ, p.Prime ∧ 64 * 64 < p ∧ p < 64 * (64 + 1)) :=
  ⟨⟨4049, by norm_num, by norm_num, by norm_num⟩, ⟨4099, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_65 : (∃ p : ℕ, p.Prime ∧ 65 * (65 - 1) < p ∧ p < 65 * 65) ∧ (∃ p : ℕ, p.Prime ∧ 65 * 65 < p ∧ p < 65 * (65 + 1)) :=
  ⟨⟨4177, by norm_num, by norm_num, by norm_num⟩, ⟨4229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_66 : (∃ p : ℕ, p.Prime ∧ 66 * (66 - 1) < p ∧ p < 66 * 66) ∧ (∃ p : ℕ, p.Prime ∧ 66 * 66 < p ∧ p < 66 * (66 + 1)) :=
  ⟨⟨4297, by norm_num, by norm_num, by norm_num⟩, ⟨4357, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_67 : (∃ p : ℕ, p.Prime ∧ 67 * (67 - 1) < p ∧ p < 67 * 67) ∧ (∃ p : ℕ, p.Prime ∧ 67 * 67 < p ∧ p < 67 * (67 + 1)) :=
  ⟨⟨4423, by norm_num, by norm_num, by norm_num⟩, ⟨4493, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_68 : (∃ p : ℕ, p.Prime ∧ 68 * (68 - 1) < p ∧ p < 68 * 68) ∧ (∃ p : ℕ, p.Prime ∧ 68 * 68 < p ∧ p < 68 * (68 + 1)) :=
  ⟨⟨4561, by norm_num, by norm_num, by norm_num⟩, ⟨4637, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_69 : (∃ p : ℕ, p.Prime ∧ 69 * (69 - 1) < p ∧ p < 69 * 69) ∧ (∃ p : ℕ, p.Prime ∧ 69 * 69 < p ∧ p < 69 * (69 + 1)) :=
  ⟨⟨4703, by norm_num, by norm_num, by norm_num⟩, ⟨4783, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_70 : (∃ p : ℕ, p.Prime ∧ 70 * (70 - 1) < p ∧ p < 70 * 70) ∧ (∃ p : ℕ, p.Prime ∧ 70 * 70 < p ∧ p < 70 * (70 + 1)) :=
  ⟨⟨4831, by norm_num, by norm_num, by norm_num⟩, ⟨4903, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_71 : (∃ p : ℕ, p.Prime ∧ 71 * (71 - 1) < p ∧ p < 71 * 71) ∧ (∃ p : ℕ, p.Prime ∧ 71 * 71 < p ∧ p < 71 * (71 + 1)) :=
  ⟨⟨4973, by norm_num, by norm_num, by norm_num⟩, ⟨5051, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_72 : (∃ p : ℕ, p.Prime ∧ 72 * (72 - 1) < p ∧ p < 72 * 72) ∧ (∃ p : ℕ, p.Prime ∧ 72 * 72 < p ∧ p < 72 * (72 + 1)) :=
  ⟨⟨5113, by norm_num, by norm_num, by norm_num⟩, ⟨5189, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_73 : (∃ p : ℕ, p.Prime ∧ 73 * (73 - 1) < p ∧ p < 73 * 73) ∧ (∃ p : ℕ, p.Prime ∧ 73 * 73 < p ∧ p < 73 * (73 + 1)) :=
  ⟨⟨5261, by norm_num, by norm_num, by norm_num⟩, ⟨5333, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_74 : (∃ p : ℕ, p.Prime ∧ 74 * (74 - 1) < p ∧ p < 74 * 74) ∧ (∃ p : ℕ, p.Prime ∧ 74 * 74 < p ∧ p < 74 * (74 + 1)) :=
  ⟨⟨5407, by norm_num, by norm_num, by norm_num⟩, ⟨5477, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_75 : (∃ p : ℕ, p.Prime ∧ 75 * (75 - 1) < p ∧ p < 75 * 75) ∧ (∃ p : ℕ, p.Prime ∧ 75 * 75 < p ∧ p < 75 * (75 + 1)) :=
  ⟨⟨5557, by norm_num, by norm_num, by norm_num⟩, ⟨5639, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_76 : (∃ p : ℕ, p.Prime ∧ 76 * (76 - 1) < p ∧ p < 76 * 76) ∧ (∃ p : ℕ, p.Prime ∧ 76 * 76 < p ∧ p < 76 * (76 + 1)) :=
  ⟨⟨5701, by norm_num, by norm_num, by norm_num⟩, ⟨5779, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_77 : (∃ p : ℕ, p.Prime ∧ 77 * (77 - 1) < p ∧ p < 77 * 77) ∧ (∃ p : ℕ, p.Prime ∧ 77 * 77 < p ∧ p < 77 * (77 + 1)) :=
  ⟨⟨5857, by norm_num, by norm_num, by norm_num⟩, ⟨5939, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_78 : (∃ p : ℕ, p.Prime ∧ 78 * (78 - 1) < p ∧ p < 78 * 78) ∧ (∃ p : ℕ, p.Prime ∧ 78 * 78 < p ∧ p < 78 * (78 + 1)) :=
  ⟨⟨6007, by norm_num, by norm_num, by norm_num⟩, ⟨6089, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_79 : (∃ p : ℕ, p.Prime ∧ 79 * (79 - 1) < p ∧ p < 79 * 79) ∧ (∃ p : ℕ, p.Prime ∧ 79 * 79 < p ∧ p < 79 * (79 + 1)) :=
  ⟨⟨6163, by norm_num, by norm_num, by norm_num⟩, ⟨6247, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_80 : (∃ p : ℕ, p.Prime ∧ 80 * (80 - 1) < p ∧ p < 80 * 80) ∧ (∃ p : ℕ, p.Prime ∧ 80 * 80 < p ∧ p < 80 * (80 + 1)) :=
  ⟨⟨6323, by norm_num, by norm_num, by norm_num⟩, ⟨6421, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_81 : (∃ p : ℕ, p.Prime ∧ 81 * (81 - 1) < p ∧ p < 81 * 81) ∧ (∃ p : ℕ, p.Prime ∧ 81 * 81 < p ∧ p < 81 * (81 + 1)) :=
  ⟨⟨6481, by norm_num, by norm_num, by norm_num⟩, ⟨6563, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_82 : (∃ p : ℕ, p.Prime ∧ 82 * (82 - 1) < p ∧ p < 82 * 82) ∧ (∃ p : ℕ, p.Prime ∧ 82 * 82 < p ∧ p < 82 * (82 + 1)) :=
  ⟨⟨6653, by norm_num, by norm_num, by norm_num⟩, ⟨6733, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_83 : (∃ p : ℕ, p.Prime ∧ 83 * (83 - 1) < p ∧ p < 83 * 83) ∧ (∃ p : ℕ, p.Prime ∧ 83 * 83 < p ∧ p < 83 * (83 + 1)) :=
  ⟨⟨6823, by norm_num, by norm_num, by norm_num⟩, ⟨6899, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_84 : (∃ p : ℕ, p.Prime ∧ 84 * (84 - 1) < p ∧ p < 84 * 84) ∧ (∃ p : ℕ, p.Prime ∧ 84 * 84 < p ∧ p < 84 * (84 + 1)) :=
  ⟨⟨6977, by norm_num, by norm_num, by norm_num⟩, ⟨7057, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_85 : (∃ p : ℕ, p.Prime ∧ 85 * (85 - 1) < p ∧ p < 85 * 85) ∧ (∃ p : ℕ, p.Prime ∧ 85 * 85 < p ∧ p < 85 * (85 + 1)) :=
  ⟨⟨7151, by norm_num, by norm_num, by norm_num⟩, ⟨7229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_86 : (∃ p : ℕ, p.Prime ∧ 86 * (86 - 1) < p ∧ p < 86 * 86) ∧ (∃ p : ℕ, p.Prime ∧ 86 * 86 < p ∧ p < 86 * (86 + 1)) :=
  ⟨⟨7321, by norm_num, by norm_num, by norm_num⟩, ⟨7411, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_87 : (∃ p : ℕ, p.Prime ∧ 87 * (87 - 1) < p ∧ p < 87 * 87) ∧ (∃ p : ℕ, p.Prime ∧ 87 * 87 < p ∧ p < 87 * (87 + 1)) :=
  ⟨⟨7487, by norm_num, by norm_num, by norm_num⟩, ⟨7573, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_88 : (∃ p : ℕ, p.Prime ∧ 88 * (88 - 1) < p ∧ p < 88 * 88) ∧ (∃ p : ℕ, p.Prime ∧ 88 * 88 < p ∧ p < 88 * (88 + 1)) :=
  ⟨⟨7669, by norm_num, by norm_num, by norm_num⟩, ⟨7753, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_89 : (∃ p : ℕ, p.Prime ∧ 89 * (89 - 1) < p ∧ p < 89 * 89) ∧ (∃ p : ℕ, p.Prime ∧ 89 * 89 < p ∧ p < 89 * (89 + 1)) :=
  ⟨⟨7841, by norm_num, by norm_num, by norm_num⟩, ⟨7927, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_90 : (∃ p : ℕ, p.Prime ∧ 90 * (90 - 1) < p ∧ p < 90 * 90) ∧ (∃ p : ℕ, p.Prime ∧ 90 * 90 < p ∧ p < 90 * (90 + 1)) :=
  ⟨⟨8011, by norm_num, by norm_num, by norm_num⟩, ⟨8101, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_91 : (∃ p : ℕ, p.Prime ∧ 91 * (91 - 1) < p ∧ p < 91 * 91) ∧ (∃ p : ℕ, p.Prime ∧ 91 * 91 < p ∧ p < 91 * (91 + 1)) :=
  ⟨⟨8191, by norm_num, by norm_num, by norm_num⟩, ⟨8287, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_92 : (∃ p : ℕ, p.Prime ∧ 92 * (92 - 1) < p ∧ p < 92 * 92) ∧ (∃ p : ℕ, p.Prime ∧ 92 * 92 < p ∧ p < 92 * (92 + 1)) :=
  ⟨⟨8377, by norm_num, by norm_num, by norm_num⟩, ⟨8467, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_93 : (∃ p : ℕ, p.Prime ∧ 93 * (93 - 1) < p ∧ p < 93 * 93) ∧ (∃ p : ℕ, p.Prime ∧ 93 * 93 < p ∧ p < 93 * (93 + 1)) :=
  ⟨⟨8563, by norm_num, by norm_num, by norm_num⟩, ⟨8663, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_94 : (∃ p : ℕ, p.Prime ∧ 94 * (94 - 1) < p ∧ p < 94 * 94) ∧ (∃ p : ℕ, p.Prime ∧ 94 * 94 < p ∧ p < 94 * (94 + 1)) :=
  ⟨⟨8747, by norm_num, by norm_num, by norm_num⟩, ⟨8837, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_95 : (∃ p : ℕ, p.Prime ∧ 95 * (95 - 1) < p ∧ p < 95 * 95) ∧ (∃ p : ℕ, p.Prime ∧ 95 * 95 < p ∧ p < 95 * (95 + 1)) :=
  ⟨⟨8933, by norm_num, by norm_num, by norm_num⟩, ⟨9029, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_96 : (∃ p : ℕ, p.Prime ∧ 96 * (96 - 1) < p ∧ p < 96 * 96) ∧ (∃ p : ℕ, p.Prime ∧ 96 * 96 < p ∧ p < 96 * (96 + 1)) :=
  ⟨⟨9127, by norm_num, by norm_num, by norm_num⟩, ⟨9221, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_97 : (∃ p : ℕ, p.Prime ∧ 97 * (97 - 1) < p ∧ p < 97 * 97) ∧ (∃ p : ℕ, p.Prime ∧ 97 * 97 < p ∧ p < 97 * (97 + 1)) :=
  ⟨⟨9319, by norm_num, by norm_num, by norm_num⟩, ⟨9413, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_98 : (∃ p : ℕ, p.Prime ∧ 98 * (98 - 1) < p ∧ p < 98 * 98) ∧ (∃ p : ℕ, p.Prime ∧ 98 * 98 < p ∧ p < 98 * (98 + 1)) :=
  ⟨⟨9511, by norm_num, by norm_num, by norm_num⟩, ⟨9613, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_99 : (∃ p : ℕ, p.Prime ∧ 99 * (99 - 1) < p ∧ p < 99 * 99) ∧ (∃ p : ℕ, p.Prime ∧ 99 * 99 < p ∧ p < 99 * (99 + 1)) :=
  ⟨⟨9719, by norm_num, by norm_num, by norm_num⟩, ⟨9803, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_100 : (∃ p : ℕ, p.Prime ∧ 100 * (100 - 1) < p ∧ p < 100 * 100) ∧ (∃ p : ℕ, p.Prime ∧ 100 * 100 < p ∧ p < 100 * (100 + 1)) :=
  ⟨⟨9901, by norm_num, by norm_num, by norm_num⟩, ⟨10007, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_101 : (∃ p : ℕ, p.Prime ∧ 101 * (101 - 1) < p ∧ p < 101 * 101) ∧ (∃ p : ℕ, p.Prime ∧ 101 * 101 < p ∧ p < 101 * (101 + 1)) :=
  ⟨⟨10103, by norm_num, by norm_num, by norm_num⟩, ⟨10211, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_102 : (∃ p : ℕ, p.Prime ∧ 102 * (102 - 1) < p ∧ p < 102 * 102) ∧ (∃ p : ℕ, p.Prime ∧ 102 * 102 < p ∧ p < 102 * (102 + 1)) :=
  ⟨⟨10303, by norm_num, by norm_num, by norm_num⟩, ⟨10427, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_103 : (∃ p : ℕ, p.Prime ∧ 103 * (103 - 1) < p ∧ p < 103 * 103) ∧ (∃ p : ℕ, p.Prime ∧ 103 * 103 < p ∧ p < 103 * (103 + 1)) :=
  ⟨⟨10513, by norm_num, by norm_num, by norm_num⟩, ⟨10613, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_104 : (∃ p : ℕ, p.Prime ∧ 104 * (104 - 1) < p ∧ p < 104 * 104) ∧ (∃ p : ℕ, p.Prime ∧ 104 * 104 < p ∧ p < 104 * (104 + 1)) :=
  ⟨⟨10723, by norm_num, by norm_num, by norm_num⟩, ⟨10831, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_105 : (∃ p : ℕ, p.Prime ∧ 105 * (105 - 1) < p ∧ p < 105 * 105) ∧ (∃ p : ℕ, p.Prime ∧ 105 * 105 < p ∧ p < 105 * (105 + 1)) :=
  ⟨⟨10937, by norm_num, by norm_num, by norm_num⟩, ⟨11027, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_106 : (∃ p : ℕ, p.Prime ∧ 106 * (106 - 1) < p ∧ p < 106 * 106) ∧ (∃ p : ℕ, p.Prime ∧ 106 * 106 < p ∧ p < 106 * (106 + 1)) :=
  ⟨⟨11131, by norm_num, by norm_num, by norm_num⟩, ⟨11239, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_107 : (∃ p : ℕ, p.Prime ∧ 107 * (107 - 1) < p ∧ p < 107 * 107) ∧ (∃ p : ℕ, p.Prime ∧ 107 * 107 < p ∧ p < 107 * (107 + 1)) :=
  ⟨⟨11351, by norm_num, by norm_num, by norm_num⟩, ⟨11467, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_108 : (∃ p : ℕ, p.Prime ∧ 108 * (108 - 1) < p ∧ p < 108 * 108) ∧ (∃ p : ℕ, p.Prime ∧ 108 * 108 < p ∧ p < 108 * (108 + 1)) :=
  ⟨⟨11579, by norm_num, by norm_num, by norm_num⟩, ⟨11677, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_109 : (∃ p : ℕ, p.Prime ∧ 109 * (109 - 1) < p ∧ p < 109 * 109) ∧ (∃ p : ℕ, p.Prime ∧ 109 * 109 < p ∧ p < 109 * (109 + 1)) :=
  ⟨⟨11777, by norm_num, by norm_num, by norm_num⟩, ⟨11887, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_110 : (∃ p : ℕ, p.Prime ∧ 110 * (110 - 1) < p ∧ p < 110 * 110) ∧ (∃ p : ℕ, p.Prime ∧ 110 * 110 < p ∧ p < 110 * (110 + 1)) :=
  ⟨⟨12007, by norm_num, by norm_num, by norm_num⟩, ⟨12101, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_111 : (∃ p : ℕ, p.Prime ∧ 111 * (111 - 1) < p ∧ p < 111 * 111) ∧ (∃ p : ℕ, p.Prime ∧ 111 * 111 < p ∧ p < 111 * (111 + 1)) :=
  ⟨⟨12211, by norm_num, by norm_num, by norm_num⟩, ⟨12323, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_112 : (∃ p : ℕ, p.Prime ∧ 112 * (112 - 1) < p ∧ p < 112 * 112) ∧ (∃ p : ℕ, p.Prime ∧ 112 * 112 < p ∧ p < 112 * (112 + 1)) :=
  ⟨⟨12433, by norm_num, by norm_num, by norm_num⟩, ⟨12547, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_113 : (∃ p : ℕ, p.Prime ∧ 113 * (113 - 1) < p ∧ p < 113 * 113) ∧ (∃ p : ℕ, p.Prime ∧ 113 * 113 < p ∧ p < 113 * (113 + 1)) :=
  ⟨⟨12659, by norm_num, by norm_num, by norm_num⟩, ⟨12781, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_114 : (∃ p : ℕ, p.Prime ∧ 114 * (114 - 1) < p ∧ p < 114 * 114) ∧ (∃ p : ℕ, p.Prime ∧ 114 * 114 < p ∧ p < 114 * (114 + 1)) :=
  ⟨⟨12889, by norm_num, by norm_num, by norm_num⟩, ⟨13001, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_115 : (∃ p : ℕ, p.Prime ∧ 115 * (115 - 1) < p ∧ p < 115 * 115) ∧ (∃ p : ℕ, p.Prime ∧ 115 * 115 < p ∧ p < 115 * (115 + 1)) :=
  ⟨⟨13121, by norm_num, by norm_num, by norm_num⟩, ⟨13229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_116 : (∃ p : ℕ, p.Prime ∧ 116 * (116 - 1) < p ∧ p < 116 * 116) ∧ (∃ p : ℕ, p.Prime ∧ 116 * 116 < p ∧ p < 116 * (116 + 1)) :=
  ⟨⟨13367, by norm_num, by norm_num, by norm_num⟩, ⟨13457, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_117 : (∃ p : ℕ, p.Prime ∧ 117 * (117 - 1) < p ∧ p < 117 * 117) ∧ (∃ p : ℕ, p.Prime ∧ 117 * 117 < p ∧ p < 117 * (117 + 1)) :=
  ⟨⟨13577, by norm_num, by norm_num, by norm_num⟩, ⟨13691, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_118 : (∃ p : ℕ, p.Prime ∧ 118 * (118 - 1) < p ∧ p < 118 * 118) ∧ (∃ p : ℕ, p.Prime ∧ 118 * 118 < p ∧ p < 118 * (118 + 1)) :=
  ⟨⟨13807, by norm_num, by norm_num, by norm_num⟩, ⟨13931, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_119 : (∃ p : ℕ, p.Prime ∧ 119 * (119 - 1) < p ∧ p < 119 * 119) ∧ (∃ p : ℕ, p.Prime ∧ 119 * 119 < p ∧ p < 119 * (119 + 1)) :=
  ⟨⟨14051, by norm_num, by norm_num, by norm_num⟩, ⟨14173, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_120 : (∃ p : ℕ, p.Prime ∧ 120 * (120 - 1) < p ∧ p < 120 * 120) ∧ (∃ p : ℕ, p.Prime ∧ 120 * 120 < p ∧ p < 120 * (120 + 1)) :=
  ⟨⟨14281, by norm_num, by norm_num, by norm_num⟩, ⟨14401, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_121 : (∃ p : ℕ, p.Prime ∧ 121 * (121 - 1) < p ∧ p < 121 * 121) ∧ (∃ p : ℕ, p.Prime ∧ 121 * 121 < p ∧ p < 121 * (121 + 1)) :=
  ⟨⟨14533, by norm_num, by norm_num, by norm_num⟩, ⟨14653, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_122 : (∃ p : ℕ, p.Prime ∧ 122 * (122 - 1) < p ∧ p < 122 * 122) ∧ (∃ p : ℕ, p.Prime ∧ 122 * 122 < p ∧ p < 122 * (122 + 1)) :=
  ⟨⟨14767, by norm_num, by norm_num, by norm_num⟩, ⟨14887, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_123 : (∃ p : ℕ, p.Prime ∧ 123 * (123 - 1) < p ∧ p < 123 * 123) ∧ (∃ p : ℕ, p.Prime ∧ 123 * 123 < p ∧ p < 123 * (123 + 1)) :=
  ⟨⟨15013, by norm_num, by norm_num, by norm_num⟩, ⟨15131, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_124 : (∃ p : ℕ, p.Prime ∧ 124 * (124 - 1) < p ∧ p < 124 * 124) ∧ (∃ p : ℕ, p.Prime ∧ 124 * 124 < p ∧ p < 124 * (124 + 1)) :=
  ⟨⟨15259, by norm_num, by norm_num, by norm_num⟩, ⟨15377, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_125 : (∃ p : ℕ, p.Prime ∧ 125 * (125 - 1) < p ∧ p < 125 * 125) ∧ (∃ p : ℕ, p.Prime ∧ 125 * 125 < p ∧ p < 125 * (125 + 1)) :=
  ⟨⟨15511, by norm_num, by norm_num, by norm_num⟩, ⟨15629, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_126 : (∃ p : ℕ, p.Prime ∧ 126 * (126 - 1) < p ∧ p < 126 * 126) ∧ (∃ p : ℕ, p.Prime ∧ 126 * 126 < p ∧ p < 126 * (126 + 1)) :=
  ⟨⟨15761, by norm_num, by norm_num, by norm_num⟩, ⟨15877, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_127 : (∃ p : ℕ, p.Prime ∧ 127 * (127 - 1) < p ∧ p < 127 * 127) ∧ (∃ p : ℕ, p.Prime ∧ 127 * 127 < p ∧ p < 127 * (127 + 1)) :=
  ⟨⟨16007, by norm_num, by norm_num, by norm_num⟩, ⟨16139, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_128 : (∃ p : ℕ, p.Prime ∧ 128 * (128 - 1) < p ∧ p < 128 * 128) ∧ (∃ p : ℕ, p.Prime ∧ 128 * 128 < p ∧ p < 128 * (128 + 1)) :=
  ⟨⟨16267, by norm_num, by norm_num, by norm_num⟩, ⟨16411, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_129 : (∃ p : ℕ, p.Prime ∧ 129 * (129 - 1) < p ∧ p < 129 * 129) ∧ (∃ p : ℕ, p.Prime ∧ 129 * 129 < p ∧ p < 129 * (129 + 1)) :=
  ⟨⟨16519, by norm_num, by norm_num, by norm_num⟩, ⟨16649, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_130 : (∃ p : ℕ, p.Prime ∧ 130 * (130 - 1) < p ∧ p < 130 * 130) ∧ (∃ p : ℕ, p.Prime ∧ 130 * 130 < p ∧ p < 130 * (130 + 1)) :=
  ⟨⟨16787, by norm_num, by norm_num, by norm_num⟩, ⟨16901, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_131 : (∃ p : ℕ, p.Prime ∧ 131 * (131 - 1) < p ∧ p < 131 * 131) ∧ (∃ p : ℕ, p.Prime ∧ 131 * 131 < p ∧ p < 131 * (131 + 1)) :=
  ⟨⟨17033, by norm_num, by norm_num, by norm_num⟩, ⟨17167, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_132 : (∃ p : ℕ, p.Prime ∧ 132 * (132 - 1) < p ∧ p < 132 * 132) ∧ (∃ p : ℕ, p.Prime ∧ 132 * 132 < p ∧ p < 132 * (132 + 1)) :=
  ⟨⟨17293, by norm_num, by norm_num, by norm_num⟩, ⟨17431, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_133 : (∃ p : ℕ, p.Prime ∧ 133 * (133 - 1) < p ∧ p < 133 * 133) ∧ (∃ p : ℕ, p.Prime ∧ 133 * 133 < p ∧ p < 133 * (133 + 1)) :=
  ⟨⟨17569, by norm_num, by norm_num, by norm_num⟩, ⟨17707, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_134 : (∃ p : ℕ, p.Prime ∧ 134 * (134 - 1) < p ∧ p < 134 * 134) ∧ (∃ p : ℕ, p.Prime ∧ 134 * 134 < p ∧ p < 134 * (134 + 1)) :=
  ⟨⟨17827, by norm_num, by norm_num, by norm_num⟩, ⟨17957, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_135 : (∃ p : ℕ, p.Prime ∧ 135 * (135 - 1) < p ∧ p < 135 * 135) ∧ (∃ p : ℕ, p.Prime ∧ 135 * 135 < p ∧ p < 135 * (135 + 1)) :=
  ⟨⟨18097, by norm_num, by norm_num, by norm_num⟩, ⟨18229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_136 : (∃ p : ℕ, p.Prime ∧ 136 * (136 - 1) < p ∧ p < 136 * 136) ∧ (∃ p : ℕ, p.Prime ∧ 136 * 136 < p ∧ p < 136 * (136 + 1)) :=
  ⟨⟨18367, by norm_num, by norm_num, by norm_num⟩, ⟨18503, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_137 : (∃ p : ℕ, p.Prime ∧ 137 * (137 - 1) < p ∧ p < 137 * 137) ∧ (∃ p : ℕ, p.Prime ∧ 137 * 137 < p ∧ p < 137 * (137 + 1)) :=
  ⟨⟨18637, by norm_num, by norm_num, by norm_num⟩, ⟨18773, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_138 : (∃ p : ℕ, p.Prime ∧ 138 * (138 - 1) < p ∧ p < 138 * 138) ∧ (∃ p : ℕ, p.Prime ∧ 138 * 138 < p ∧ p < 138 * (138 + 1)) :=
  ⟨⟨18911, by norm_num, by norm_num, by norm_num⟩, ⟨19051, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_139 : (∃ p : ℕ, p.Prime ∧ 139 * (139 - 1) < p ∧ p < 139 * 139) ∧ (∃ p : ℕ, p.Prime ∧ 139 * 139 < p ∧ p < 139 * (139 + 1)) :=
  ⟨⟨19183, by norm_num, by norm_num, by norm_num⟩, ⟨19333, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_140 : (∃ p : ℕ, p.Prime ∧ 140 * (140 - 1) < p ∧ p < 140 * 140) ∧ (∃ p : ℕ, p.Prime ∧ 140 * 140 < p ∧ p < 140 * (140 + 1)) :=
  ⟨⟨19463, by norm_num, by norm_num, by norm_num⟩, ⟨19603, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_141 : (∃ p : ℕ, p.Prime ∧ 141 * (141 - 1) < p ∧ p < 141 * 141) ∧ (∃ p : ℕ, p.Prime ∧ 141 * 141 < p ∧ p < 141 * (141 + 1)) :=
  ⟨⟨19751, by norm_num, by norm_num, by norm_num⟩, ⟨19889, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_142 : (∃ p : ℕ, p.Prime ∧ 142 * (142 - 1) < p ∧ p < 142 * 142) ∧ (∃ p : ℕ, p.Prime ∧ 142 * 142 < p ∧ p < 142 * (142 + 1)) :=
  ⟨⟨20023, by norm_num, by norm_num, by norm_num⟩, ⟨20173, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_143 : (∃ p : ℕ, p.Prime ∧ 143 * (143 - 1) < p ∧ p < 143 * 143) ∧ (∃ p : ℕ, p.Prime ∧ 143 * 143 < p ∧ p < 143 * (143 + 1)) :=
  ⟨⟨20323, by norm_num, by norm_num, by norm_num⟩, ⟨20477, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_144 : (∃ p : ℕ, p.Prime ∧ 144 * (144 - 1) < p ∧ p < 144 * 144) ∧ (∃ p : ℕ, p.Prime ∧ 144 * 144 < p ∧ p < 144 * (144 + 1)) :=
  ⟨⟨20593, by norm_num, by norm_num, by norm_num⟩, ⟨20743, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_145 : (∃ p : ℕ, p.Prime ∧ 145 * (145 - 1) < p ∧ p < 145 * 145) ∧ (∃ p : ℕ, p.Prime ∧ 145 * 145 < p ∧ p < 145 * (145 + 1)) :=
  ⟨⟨20887, by norm_num, by norm_num, by norm_num⟩, ⟨21031, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_146 : (∃ p : ℕ, p.Prime ∧ 146 * (146 - 1) < p ∧ p < 146 * 146) ∧ (∃ p : ℕ, p.Prime ∧ 146 * 146 < p ∧ p < 146 * (146 + 1)) :=
  ⟨⟨21179, by norm_num, by norm_num, by norm_num⟩, ⟨21317, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_147 : (∃ p : ℕ, p.Prime ∧ 147 * (147 - 1) < p ∧ p < 147 * 147) ∧ (∃ p : ℕ, p.Prime ∧ 147 * 147 < p ∧ p < 147 * (147 + 1)) :=
  ⟨⟨21467, by norm_num, by norm_num, by norm_num⟩, ⟨21611, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_148 : (∃ p : ℕ, p.Prime ∧ 148 * (148 - 1) < p ∧ p < 148 * 148) ∧ (∃ p : ℕ, p.Prime ∧ 148 * 148 < p ∧ p < 148 * (148 + 1)) :=
  ⟨⟨21757, by norm_num, by norm_num, by norm_num⟩, ⟨21911, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_149 : (∃ p : ℕ, p.Prime ∧ 149 * (149 - 1) < p ∧ p < 149 * 149) ∧ (∃ p : ℕ, p.Prime ∧ 149 * 149 < p ∧ p < 149 * (149 + 1)) :=
  ⟨⟨22063, by norm_num, by norm_num, by norm_num⟩, ⟨22229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_150 : (∃ p : ℕ, p.Prime ∧ 150 * (150 - 1) < p ∧ p < 150 * 150) ∧ (∃ p : ℕ, p.Prime ∧ 150 * 150 < p ∧ p < 150 * (150 + 1)) :=
  ⟨⟨22367, by norm_num, by norm_num, by norm_num⟩, ⟨22501, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_151 : (∃ p : ℕ, p.Prime ∧ 151 * (151 - 1) < p ∧ p < 151 * 151) ∧ (∃ p : ℕ, p.Prime ∧ 151 * 151 < p ∧ p < 151 * (151 + 1)) :=
  ⟨⟨22651, by norm_num, by norm_num, by norm_num⟩, ⟨22807, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_152 : (∃ p : ℕ, p.Prime ∧ 152 * (152 - 1) < p ∧ p < 152 * 152) ∧ (∃ p : ℕ, p.Prime ∧ 152 * 152 < p ∧ p < 152 * (152 + 1)) :=
  ⟨⟨22961, by norm_num, by norm_num, by norm_num⟩, ⟨23117, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_153 : (∃ p : ℕ, p.Prime ∧ 153 * (153 - 1) < p ∧ p < 153 * 153) ∧ (∃ p : ℕ, p.Prime ∧ 153 * 153 < p ∧ p < 153 * (153 + 1)) :=
  ⟨⟨23269, by norm_num, by norm_num, by norm_num⟩, ⟨23417, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_154 : (∃ p : ℕ, p.Prime ∧ 154 * (154 - 1) < p ∧ p < 154 * 154) ∧ (∃ p : ℕ, p.Prime ∧ 154 * 154 < p ∧ p < 154 * (154 + 1)) :=
  ⟨⟨23563, by norm_num, by norm_num, by norm_num⟩, ⟨23719, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_155 : (∃ p : ℕ, p.Prime ∧ 155 * (155 - 1) < p ∧ p < 155 * 155) ∧ (∃ p : ℕ, p.Prime ∧ 155 * 155 < p ∧ p < 155 * (155 + 1)) :=
  ⟨⟨23873, by norm_num, by norm_num, by norm_num⟩, ⟨24029, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_156 : (∃ p : ℕ, p.Prime ∧ 156 * (156 - 1) < p ∧ p < 156 * 156) ∧ (∃ p : ℕ, p.Prime ∧ 156 * 156 < p ∧ p < 156 * (156 + 1)) :=
  ⟨⟨24181, by norm_num, by norm_num, by norm_num⟩, ⟨24337, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_157 : (∃ p : ℕ, p.Prime ∧ 157 * (157 - 1) < p ∧ p < 157 * 157) ∧ (∃ p : ℕ, p.Prime ∧ 157 * 157 < p ∧ p < 157 * (157 + 1)) :=
  ⟨⟨24499, by norm_num, by norm_num, by norm_num⟩, ⟨24659, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_158 : (∃ p : ℕ, p.Prime ∧ 158 * (158 - 1) < p ∧ p < 158 * 158) ∧ (∃ p : ℕ, p.Prime ∧ 158 * 158 < p ∧ p < 158 * (158 + 1)) :=
  ⟨⟨24809, by norm_num, by norm_num, by norm_num⟩, ⟨24967, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_159 : (∃ p : ℕ, p.Prime ∧ 159 * (159 - 1) < p ∧ p < 159 * 159) ∧ (∃ p : ℕ, p.Prime ∧ 159 * 159 < p ∧ p < 159 * (159 + 1)) :=
  ⟨⟨25127, by norm_num, by norm_num, by norm_num⟩, ⟨25301, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_160 : (∃ p : ℕ, p.Prime ∧ 160 * (160 - 1) < p ∧ p < 160 * 160) ∧ (∃ p : ℕ, p.Prime ∧ 160 * 160 < p ∧ p < 160 * (160 + 1)) :=
  ⟨⟨25447, by norm_num, by norm_num, by norm_num⟩, ⟨25601, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_161 : (∃ p : ℕ, p.Prime ∧ 161 * (161 - 1) < p ∧ p < 161 * 161) ∧ (∃ p : ℕ, p.Prime ∧ 161 * 161 < p ∧ p < 161 * (161 + 1)) :=
  ⟨⟨25763, by norm_num, by norm_num, by norm_num⟩, ⟨25931, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_162 : (∃ p : ℕ, p.Prime ∧ 162 * (162 - 1) < p ∧ p < 162 * 162) ∧ (∃ p : ℕ, p.Prime ∧ 162 * 162 < p ∧ p < 162 * (162 + 1)) :=
  ⟨⟨26083, by norm_num, by norm_num, by norm_num⟩, ⟨26249, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_163 : (∃ p : ℕ, p.Prime ∧ 163 * (163 - 1) < p ∧ p < 163 * 163) ∧ (∃ p : ℕ, p.Prime ∧ 163 * 163 < p ∧ p < 163 * (163 + 1)) :=
  ⟨⟨26407, by norm_num, by norm_num, by norm_num⟩, ⟨26573, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_164 : (∃ p : ℕ, p.Prime ∧ 164 * (164 - 1) < p ∧ p < 164 * 164) ∧ (∃ p : ℕ, p.Prime ∧ 164 * 164 < p ∧ p < 164 * (164 + 1)) :=
  ⟨⟨26737, by norm_num, by norm_num, by norm_num⟩, ⟨26903, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_165 : (∃ p : ℕ, p.Prime ∧ 165 * (165 - 1) < p ∧ p < 165 * 165) ∧ (∃ p : ℕ, p.Prime ∧ 165 * 165 < p ∧ p < 165 * (165 + 1)) :=
  ⟨⟨27061, by norm_num, by norm_num, by norm_num⟩, ⟨27239, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_166 : (∃ p : ℕ, p.Prime ∧ 166 * (166 - 1) < p ∧ p < 166 * 166) ∧ (∃ p : ℕ, p.Prime ∧ 166 * 166 < p ∧ p < 166 * (166 + 1)) :=
  ⟨⟨27397, by norm_num, by norm_num, by norm_num⟩, ⟨27581, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_167 : (∃ p : ℕ, p.Prime ∧ 167 * (167 - 1) < p ∧ p < 167 * 167) ∧ (∃ p : ℕ, p.Prime ∧ 167 * 167 < p ∧ p < 167 * (167 + 1)) :=
  ⟨⟨27733, by norm_num, by norm_num, by norm_num⟩, ⟨27893, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_168 : (∃ p : ℕ, p.Prime ∧ 168 * (168 - 1) < p ∧ p < 168 * 168) ∧ (∃ p : ℕ, p.Prime ∧ 168 * 168 < p ∧ p < 168 * (168 + 1)) :=
  ⟨⟨28057, by norm_num, by norm_num, by norm_num⟩, ⟨28229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_169 : (∃ p : ℕ, p.Prime ∧ 169 * (169 - 1) < p ∧ p < 169 * 169) ∧ (∃ p : ℕ, p.Prime ∧ 169 * 169 < p ∧ p < 169 * (169 + 1)) :=
  ⟨⟨28393, by norm_num, by norm_num, by norm_num⟩, ⟨28571, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_170 : (∃ p : ℕ, p.Prime ∧ 170 * (170 - 1) < p ∧ p < 170 * 170) ∧ (∃ p : ℕ, p.Prime ∧ 170 * 170 < p ∧ p < 170 * (170 + 1)) :=
  ⟨⟨28751, by norm_num, by norm_num, by norm_num⟩, ⟨28901, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_171 : (∃ p : ℕ, p.Prime ∧ 171 * (171 - 1) < p ∧ p < 171 * 171) ∧ (∃ p : ℕ, p.Prime ∧ 171 * 171 < p ∧ p < 171 * (171 + 1)) :=
  ⟨⟨29077, by norm_num, by norm_num, by norm_num⟩, ⟨29243, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_172 : (∃ p : ℕ, p.Prime ∧ 172 * (172 - 1) < p ∧ p < 172 * 172) ∧ (∃ p : ℕ, p.Prime ∧ 172 * 172 < p ∧ p < 172 * (172 + 1)) :=
  ⟨⟨29423, by norm_num, by norm_num, by norm_num⟩, ⟨29587, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_173 : (∃ p : ℕ, p.Prime ∧ 173 * (173 - 1) < p ∧ p < 173 * 173) ∧ (∃ p : ℕ, p.Prime ∧ 173 * 173 < p ∧ p < 173 * (173 + 1)) :=
  ⟨⟨29759, by norm_num, by norm_num, by norm_num⟩, ⟨29947, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_174 : (∃ p : ℕ, p.Prime ∧ 174 * (174 - 1) < p ∧ p < 174 * 174) ∧ (∃ p : ℕ, p.Prime ∧ 174 * 174 < p ∧ p < 174 * (174 + 1)) :=
  ⟨⟨30103, by norm_num, by norm_num, by norm_num⟩, ⟨30293, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_175 : (∃ p : ℕ, p.Prime ∧ 175 * (175 - 1) < p ∧ p < 175 * 175) ∧ (∃ p : ℕ, p.Prime ∧ 175 * 175 < p ∧ p < 175 * (175 + 1)) :=
  ⟨⟨30467, by norm_num, by norm_num, by norm_num⟩, ⟨30631, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_176 : (∃ p : ℕ, p.Prime ∧ 176 * (176 - 1) < p ∧ p < 176 * 176) ∧ (∃ p : ℕ, p.Prime ∧ 176 * 176 < p ∧ p < 176 * (176 + 1)) :=
  ⟨⟨30803, by norm_num, by norm_num, by norm_num⟩, ⟨30977, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_177 : (∃ p : ℕ, p.Prime ∧ 177 * (177 - 1) < p ∧ p < 177 * 177) ∧ (∃ p : ℕ, p.Prime ∧ 177 * 177 < p ∧ p < 177 * (177 + 1)) :=
  ⟨⟨31153, by norm_num, by norm_num, by norm_num⟩, ⟨31333, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_178 : (∃ p : ℕ, p.Prime ∧ 178 * (178 - 1) < p ∧ p < 178 * 178) ∧ (∃ p : ℕ, p.Prime ∧ 178 * 178 < p ∧ p < 178 * (178 + 1)) :=
  ⟨⟨31511, by norm_num, by norm_num, by norm_num⟩, ⟨31687, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_179 : (∃ p : ℕ, p.Prime ∧ 179 * (179 - 1) < p ∧ p < 179 * 179) ∧ (∃ p : ℕ, p.Prime ∧ 179 * 179 < p ∧ p < 179 * (179 + 1)) :=
  ⟨⟨31873, by norm_num, by norm_num, by norm_num⟩, ⟨32051, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_180 : (∃ p : ℕ, p.Prime ∧ 180 * (180 - 1) < p ∧ p < 180 * 180) ∧ (∃ p : ℕ, p.Prime ∧ 180 * 180 < p ∧ p < 180 * (180 + 1)) :=
  ⟨⟨32233, by norm_num, by norm_num, by norm_num⟩, ⟨32401, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_181 : (∃ p : ℕ, p.Prime ∧ 181 * (181 - 1) < p ∧ p < 181 * 181) ∧ (∃ p : ℕ, p.Prime ∧ 181 * 181 < p ∧ p < 181 * (181 + 1)) :=
  ⟨⟨32587, by norm_num, by norm_num, by norm_num⟩, ⟨32771, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_182 : (∃ p : ℕ, p.Prime ∧ 182 * (182 - 1) < p ∧ p < 182 * 182) ∧ (∃ p : ℕ, p.Prime ∧ 182 * 182 < p ∧ p < 182 * (182 + 1)) :=
  ⟨⟨32957, by norm_num, by norm_num, by norm_num⟩, ⟨33149, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_183 : (∃ p : ℕ, p.Prime ∧ 183 * (183 - 1) < p ∧ p < 183 * 183) ∧ (∃ p : ℕ, p.Prime ∧ 183 * 183 < p ∧ p < 183 * (183 + 1)) :=
  ⟨⟨33311, by norm_num, by norm_num, by norm_num⟩, ⟨33493, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_184 : (∃ p : ℕ, p.Prime ∧ 184 * (184 - 1) < p ∧ p < 184 * 184) ∧ (∃ p : ℕ, p.Prime ∧ 184 * 184 < p ∧ p < 184 * (184 + 1)) :=
  ⟨⟨33679, by norm_num, by norm_num, by norm_num⟩, ⟨33857, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_185 : (∃ p : ℕ, p.Prime ∧ 185 * (185 - 1) < p ∧ p < 185 * 185) ∧ (∃ p : ℕ, p.Prime ∧ 185 * 185 < p ∧ p < 185 * (185 + 1)) :=
  ⟨⟨34057, by norm_num, by norm_num, by norm_num⟩, ⟨34231, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_186 : (∃ p : ℕ, p.Prime ∧ 186 * (186 - 1) < p ∧ p < 186 * 186) ∧ (∃ p : ℕ, p.Prime ∧ 186 * 186 < p ∧ p < 186 * (186 + 1)) :=
  ⟨⟨34421, by norm_num, by norm_num, by norm_num⟩, ⟨34603, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_187 : (∃ p : ℕ, p.Prime ∧ 187 * (187 - 1) < p ∧ p < 187 * 187) ∧ (∃ p : ℕ, p.Prime ∧ 187 * 187 < p ∧ p < 187 * (187 + 1)) :=
  ⟨⟨34807, by norm_num, by norm_num, by norm_num⟩, ⟨34981, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_188 : (∃ p : ℕ, p.Prime ∧ 188 * (188 - 1) < p ∧ p < 188 * 188) ∧ (∃ p : ℕ, p.Prime ∧ 188 * 188 < p ∧ p < 188 * (188 + 1)) :=
  ⟨⟨35159, by norm_num, by norm_num, by norm_num⟩, ⟨35353, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_189 : (∃ p : ℕ, p.Prime ∧ 189 * (189 - 1) < p ∧ p < 189 * 189) ∧ (∃ p : ℕ, p.Prime ∧ 189 * 189 < p ∧ p < 189 * (189 + 1)) :=
  ⟨⟨35533, by norm_num, by norm_num, by norm_num⟩, ⟨35729, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_190 : (∃ p : ℕ, p.Prime ∧ 190 * (190 - 1) < p ∧ p < 190 * 190) ∧ (∃ p : ℕ, p.Prime ∧ 190 * 190 < p ∧ p < 190 * (190 + 1)) :=
  ⟨⟨35911, by norm_num, by norm_num, by norm_num⟩, ⟨36107, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_191 : (∃ p : ℕ, p.Prime ∧ 191 * (191 - 1) < p ∧ p < 191 * 191) ∧ (∃ p : ℕ, p.Prime ∧ 191 * 191 < p ∧ p < 191 * (191 + 1)) :=
  ⟨⟨36293, by norm_num, by norm_num, by norm_num⟩, ⟨36493, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_192 : (∃ p : ℕ, p.Prime ∧ 192 * (192 - 1) < p ∧ p < 192 * 192) ∧ (∃ p : ℕ, p.Prime ∧ 192 * 192 < p ∧ p < 192 * (192 + 1)) :=
  ⟨⟨36677, by norm_num, by norm_num, by norm_num⟩, ⟨36871, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_193 : (∃ p : ℕ, p.Prime ∧ 193 * (193 - 1) < p ∧ p < 193 * 193) ∧ (∃ p : ℕ, p.Prime ∧ 193 * 193 < p ∧ p < 193 * (193 + 1)) :=
  ⟨⟨37057, by norm_num, by norm_num, by norm_num⟩, ⟨37253, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_194 : (∃ p : ℕ, p.Prime ∧ 194 * (194 - 1) < p ∧ p < 194 * 194) ∧ (∃ p : ℕ, p.Prime ∧ 194 * 194 < p ∧ p < 194 * (194 + 1)) :=
  ⟨⟨37447, by norm_num, by norm_num, by norm_num⟩, ⟨37643, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_195 : (∃ p : ℕ, p.Prime ∧ 195 * (195 - 1) < p ∧ p < 195 * 195) ∧ (∃ p : ℕ, p.Prime ∧ 195 * 195 < p ∧ p < 195 * (195 + 1)) :=
  ⟨⟨37831, by norm_num, by norm_num, by norm_num⟩, ⟨38039, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_196 : (∃ p : ℕ, p.Prime ∧ 196 * (196 - 1) < p ∧ p < 196 * 196) ∧ (∃ p : ℕ, p.Prime ∧ 196 * 196 < p ∧ p < 196 * (196 + 1)) :=
  ⟨⟨38231, by norm_num, by norm_num, by norm_num⟩, ⟨38431, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_197 : (∃ p : ℕ, p.Prime ∧ 197 * (197 - 1) < p ∧ p < 197 * 197) ∧ (∃ p : ℕ, p.Prime ∧ 197 * 197 < p ∧ p < 197 * (197 + 1)) :=
  ⟨⟨38629, by norm_num, by norm_num, by norm_num⟩, ⟨38821, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_198 : (∃ p : ℕ, p.Prime ∧ 198 * (198 - 1) < p ∧ p < 198 * 198) ∧ (∃ p : ℕ, p.Prime ∧ 198 * 198 < p ∧ p < 198 * (198 + 1)) :=
  ⟨⟨39019, by norm_num, by norm_num, by norm_num⟩, ⟨39209, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_199 : (∃ p : ℕ, p.Prime ∧ 199 * (199 - 1) < p ∧ p < 199 * 199) ∧ (∃ p : ℕ, p.Prime ∧ 199 * 199 < p ∧ p < 199 * (199 + 1)) :=
  ⟨⟨39409, by norm_num, by norm_num, by norm_num⟩, ⟨39607, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_200 : (∃ p : ℕ, p.Prime ∧ 200 * (200 - 1) < p ∧ p < 200 * 200) ∧ (∃ p : ℕ, p.Prime ∧ 200 * 200 < p ∧ p < 200 * (200 + 1)) :=
  ⟨⟨39821, by norm_num, by norm_num, by norm_num⟩, ⟨40009, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_7_26 (k : ℕ) (hlo : 7 ≤ k) (hhi : k ≤ 26) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
private theorem exists_block_27_46 (k : ℕ) (hlo : 27 ≤ k) (hhi : k ≤ 46) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
private theorem exists_block_47_66 (k : ℕ) (hlo : 47 ≤ k) (hhi : k ≤ 66) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
private theorem exists_block_67_86 (k : ℕ) (hlo : 67 ≤ k) (hhi : k ≤ 86) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
private theorem exists_block_87_106 (k : ℕ) (hlo : 87 ≤ k) (hhi : k ≤ 106) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
private theorem exists_block_107_126 (k : ℕ) (hlo : 107 ≤ k) (hhi : k ≤ 126) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
private theorem exists_block_127_146 (k : ℕ) (hlo : 127 ≤ k) (hhi : k ≤ 146) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
private theorem exists_block_147_166 (k : ℕ) (hlo : 147 ≤ k) (hhi : k ≤ 166) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
private theorem exists_block_167_186 (k : ℕ) (hlo : 167 ≤ k) (hhi : k ≤ 186) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
private theorem exists_block_187_200 (k : ℕ) (hlo : 187 ≤ k) (hhi : k ≤ 200) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  interval_cases k
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200

private theorem exists_of_range (k : ℕ) (hn : 6 < k) (hN : k ≤ 200) :
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1)) := by
  rcases Nat.lt_or_ge k 27 with h27 | h27
  · exact exists_block_7_26 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h27)
  rcases Nat.lt_or_ge k 47 with h47 | h47
  · exact exists_block_27_46 k h27 (Nat.lt_succ_iff.mp h47)
  rcases Nat.lt_or_ge k 67 with h67 | h67
  · exact exists_block_47_66 k h47 (Nat.lt_succ_iff.mp h67)
  rcases Nat.lt_or_ge k 87 with h87 | h87
  · exact exists_block_67_86 k h67 (Nat.lt_succ_iff.mp h87)
  rcases Nat.lt_or_ge k 107 with h107 | h107
  · exact exists_block_87_106 k h87 (Nat.lt_succ_iff.mp h107)
  rcases Nat.lt_or_ge k 127 with h127 | h127
  · exact exists_block_107_126 k h107 (Nat.lt_succ_iff.mp h127)
  rcases Nat.lt_or_ge k 147 with h147 | h147
  · exact exists_block_127_146 k h127 (Nat.lt_succ_iff.mp h147)
  rcases Nat.lt_or_ge k 167 with h167 | h167
  · exact exists_block_147_166 k h147 (Nat.lt_succ_iff.mp h167)
  rcases Nat.lt_or_ge k 187 with h187 | h187
  · exact exists_block_167_186 k h167 (Nat.lt_succ_iff.mp h187)
  exact exists_block_187_200 k h187 hN

def H1 : Prop :=
  ∀ k : ℕ, 6 < k → k ≤ 200 → (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1))

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1))

theorem H1_holds : H1 := by
  intro k hk hN
  exact exists_of_range k hk hN

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 200 k with h | h
  · exact h2 k h
  · exact h1 k (by omega) h

end OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1
