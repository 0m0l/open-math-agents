import OMAReductions.R_oeis_a007917_R1
import Mathlib

/-
  Every m with 2 ≤ m ≤ 151 has a prime strictly between m^2 and m(m+1).
  The leftover is every m > 151.
-/

namespace OMA.R_oeis_a007917_R1_H2_R1

private theorem exists_2 : ∃ r ∈ Finset.Ioo (2 ^ 2) (2 * (2 + 1)), r.Prime :=
  ⟨5, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3 : ∃ r ∈ Finset.Ioo (3 ^ 2) (3 * (3 + 1)), r.Prime :=
  ⟨11, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_4 : ∃ r ∈ Finset.Ioo (4 ^ 2) (4 * (4 + 1)), r.Prime :=
  ⟨17, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_5 : ∃ r ∈ Finset.Ioo (5 ^ 2) (5 * (5 + 1)), r.Prime :=
  ⟨29, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_6 : ∃ r ∈ Finset.Ioo (6 ^ 2) (6 * (6 + 1)), r.Prime :=
  ⟨37, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_7 : ∃ r ∈ Finset.Ioo (7 ^ 2) (7 * (7 + 1)), r.Prime :=
  ⟨53, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_8 : ∃ r ∈ Finset.Ioo (8 ^ 2) (8 * (8 + 1)), r.Prime :=
  ⟨67, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_9 : ∃ r ∈ Finset.Ioo (9 ^ 2) (9 * (9 + 1)), r.Prime :=
  ⟨83, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_10 : ∃ r ∈ Finset.Ioo (10 ^ 2) (10 * (10 + 1)), r.Prime :=
  ⟨101, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_11 : ∃ r ∈ Finset.Ioo (11 ^ 2) (11 * (11 + 1)), r.Prime :=
  ⟨127, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_12 : ∃ r ∈ Finset.Ioo (12 ^ 2) (12 * (12 + 1)), r.Prime :=
  ⟨149, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_13 : ∃ r ∈ Finset.Ioo (13 ^ 2) (13 * (13 + 1)), r.Prime :=
  ⟨173, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_14 : ∃ r ∈ Finset.Ioo (14 ^ 2) (14 * (14 + 1)), r.Prime :=
  ⟨197, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_15 : ∃ r ∈ Finset.Ioo (15 ^ 2) (15 * (15 + 1)), r.Prime :=
  ⟨227, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_16 : ∃ r ∈ Finset.Ioo (16 ^ 2) (16 * (16 + 1)), r.Prime :=
  ⟨257, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_17 : ∃ r ∈ Finset.Ioo (17 ^ 2) (17 * (17 + 1)), r.Prime :=
  ⟨293, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_18 : ∃ r ∈ Finset.Ioo (18 ^ 2) (18 * (18 + 1)), r.Prime :=
  ⟨331, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_19 : ∃ r ∈ Finset.Ioo (19 ^ 2) (19 * (19 + 1)), r.Prime :=
  ⟨367, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_20 : ∃ r ∈ Finset.Ioo (20 ^ 2) (20 * (20 + 1)), r.Prime :=
  ⟨401, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_21 : ∃ r ∈ Finset.Ioo (21 ^ 2) (21 * (21 + 1)), r.Prime :=
  ⟨443, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_22 : ∃ r ∈ Finset.Ioo (22 ^ 2) (22 * (22 + 1)), r.Prime :=
  ⟨487, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_23 : ∃ r ∈ Finset.Ioo (23 ^ 2) (23 * (23 + 1)), r.Prime :=
  ⟨541, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_24 : ∃ r ∈ Finset.Ioo (24 ^ 2) (24 * (24 + 1)), r.Prime :=
  ⟨577, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_25 : ∃ r ∈ Finset.Ioo (25 ^ 2) (25 * (25 + 1)), r.Prime :=
  ⟨631, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_26 : ∃ r ∈ Finset.Ioo (26 ^ 2) (26 * (26 + 1)), r.Prime :=
  ⟨677, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_27 : ∃ r ∈ Finset.Ioo (27 ^ 2) (27 * (27 + 1)), r.Prime :=
  ⟨733, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_28 : ∃ r ∈ Finset.Ioo (28 ^ 2) (28 * (28 + 1)), r.Prime :=
  ⟨787, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_29 : ∃ r ∈ Finset.Ioo (29 ^ 2) (29 * (29 + 1)), r.Prime :=
  ⟨853, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_30 : ∃ r ∈ Finset.Ioo (30 ^ 2) (30 * (30 + 1)), r.Prime :=
  ⟨907, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_31 : ∃ r ∈ Finset.Ioo (31 ^ 2) (31 * (31 + 1)), r.Prime :=
  ⟨967, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_32 : ∃ r ∈ Finset.Ioo (32 ^ 2) (32 * (32 + 1)), r.Prime :=
  ⟨1031, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_33 : ∃ r ∈ Finset.Ioo (33 ^ 2) (33 * (33 + 1)), r.Prime :=
  ⟨1091, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_34 : ∃ r ∈ Finset.Ioo (34 ^ 2) (34 * (34 + 1)), r.Prime :=
  ⟨1163, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_35 : ∃ r ∈ Finset.Ioo (35 ^ 2) (35 * (35 + 1)), r.Prime :=
  ⟨1229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_36 : ∃ r ∈ Finset.Ioo (36 ^ 2) (36 * (36 + 1)), r.Prime :=
  ⟨1297, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_37 : ∃ r ∈ Finset.Ioo (37 ^ 2) (37 * (37 + 1)), r.Prime :=
  ⟨1373, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_38 : ∃ r ∈ Finset.Ioo (38 ^ 2) (38 * (38 + 1)), r.Prime :=
  ⟨1447, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_39 : ∃ r ∈ Finset.Ioo (39 ^ 2) (39 * (39 + 1)), r.Prime :=
  ⟨1523, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_40 : ∃ r ∈ Finset.Ioo (40 ^ 2) (40 * (40 + 1)), r.Prime :=
  ⟨1601, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_41 : ∃ r ∈ Finset.Ioo (41 ^ 2) (41 * (41 + 1)), r.Prime :=
  ⟨1693, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_42 : ∃ r ∈ Finset.Ioo (42 ^ 2) (42 * (42 + 1)), r.Prime :=
  ⟨1777, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_43 : ∃ r ∈ Finset.Ioo (43 ^ 2) (43 * (43 + 1)), r.Prime :=
  ⟨1861, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_44 : ∃ r ∈ Finset.Ioo (44 ^ 2) (44 * (44 + 1)), r.Prime :=
  ⟨1949, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_45 : ∃ r ∈ Finset.Ioo (45 ^ 2) (45 * (45 + 1)), r.Prime :=
  ⟨2027, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_46 : ∃ r ∈ Finset.Ioo (46 ^ 2) (46 * (46 + 1)), r.Prime :=
  ⟨2129, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_47 : ∃ r ∈ Finset.Ioo (47 ^ 2) (47 * (47 + 1)), r.Prime :=
  ⟨2213, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_48 : ∃ r ∈ Finset.Ioo (48 ^ 2) (48 * (48 + 1)), r.Prime :=
  ⟨2309, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_49 : ∃ r ∈ Finset.Ioo (49 ^ 2) (49 * (49 + 1)), r.Prime :=
  ⟨2411, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_50 : ∃ r ∈ Finset.Ioo (50 ^ 2) (50 * (50 + 1)), r.Prime :=
  ⟨2503, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_51 : ∃ r ∈ Finset.Ioo (51 ^ 2) (51 * (51 + 1)), r.Prime :=
  ⟨2609, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_52 : ∃ r ∈ Finset.Ioo (52 ^ 2) (52 * (52 + 1)), r.Prime :=
  ⟨2707, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_53 : ∃ r ∈ Finset.Ioo (53 ^ 2) (53 * (53 + 1)), r.Prime :=
  ⟨2819, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_54 : ∃ r ∈ Finset.Ioo (54 ^ 2) (54 * (54 + 1)), r.Prime :=
  ⟨2917, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_55 : ∃ r ∈ Finset.Ioo (55 ^ 2) (55 * (55 + 1)), r.Prime :=
  ⟨3037, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_56 : ∃ r ∈ Finset.Ioo (56 ^ 2) (56 * (56 + 1)), r.Prime :=
  ⟨3137, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_57 : ∃ r ∈ Finset.Ioo (57 ^ 2) (57 * (57 + 1)), r.Prime :=
  ⟨3251, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_58 : ∃ r ∈ Finset.Ioo (58 ^ 2) (58 * (58 + 1)), r.Prime :=
  ⟨3371, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_59 : ∃ r ∈ Finset.Ioo (59 ^ 2) (59 * (59 + 1)), r.Prime :=
  ⟨3491, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_60 : ∃ r ∈ Finset.Ioo (60 ^ 2) (60 * (60 + 1)), r.Prime :=
  ⟨3607, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_61 : ∃ r ∈ Finset.Ioo (61 ^ 2) (61 * (61 + 1)), r.Prime :=
  ⟨3727, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_62 : ∃ r ∈ Finset.Ioo (62 ^ 2) (62 * (62 + 1)), r.Prime :=
  ⟨3847, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_63 : ∃ r ∈ Finset.Ioo (63 ^ 2) (63 * (63 + 1)), r.Prime :=
  ⟨3989, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_64 : ∃ r ∈ Finset.Ioo (64 ^ 2) (64 * (64 + 1)), r.Prime :=
  ⟨4099, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_65 : ∃ r ∈ Finset.Ioo (65 ^ 2) (65 * (65 + 1)), r.Prime :=
  ⟨4229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_66 : ∃ r ∈ Finset.Ioo (66 ^ 2) (66 * (66 + 1)), r.Prime :=
  ⟨4357, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_67 : ∃ r ∈ Finset.Ioo (67 ^ 2) (67 * (67 + 1)), r.Prime :=
  ⟨4493, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_68 : ∃ r ∈ Finset.Ioo (68 ^ 2) (68 * (68 + 1)), r.Prime :=
  ⟨4637, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_69 : ∃ r ∈ Finset.Ioo (69 ^ 2) (69 * (69 + 1)), r.Prime :=
  ⟨4783, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_70 : ∃ r ∈ Finset.Ioo (70 ^ 2) (70 * (70 + 1)), r.Prime :=
  ⟨4903, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_71 : ∃ r ∈ Finset.Ioo (71 ^ 2) (71 * (71 + 1)), r.Prime :=
  ⟨5051, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_72 : ∃ r ∈ Finset.Ioo (72 ^ 2) (72 * (72 + 1)), r.Prime :=
  ⟨5189, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_73 : ∃ r ∈ Finset.Ioo (73 ^ 2) (73 * (73 + 1)), r.Prime :=
  ⟨5333, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_74 : ∃ r ∈ Finset.Ioo (74 ^ 2) (74 * (74 + 1)), r.Prime :=
  ⟨5477, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_75 : ∃ r ∈ Finset.Ioo (75 ^ 2) (75 * (75 + 1)), r.Prime :=
  ⟨5639, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_76 : ∃ r ∈ Finset.Ioo (76 ^ 2) (76 * (76 + 1)), r.Prime :=
  ⟨5779, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_77 : ∃ r ∈ Finset.Ioo (77 ^ 2) (77 * (77 + 1)), r.Prime :=
  ⟨5939, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_78 : ∃ r ∈ Finset.Ioo (78 ^ 2) (78 * (78 + 1)), r.Prime :=
  ⟨6089, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_79 : ∃ r ∈ Finset.Ioo (79 ^ 2) (79 * (79 + 1)), r.Prime :=
  ⟨6247, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_80 : ∃ r ∈ Finset.Ioo (80 ^ 2) (80 * (80 + 1)), r.Prime :=
  ⟨6421, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_81 : ∃ r ∈ Finset.Ioo (81 ^ 2) (81 * (81 + 1)), r.Prime :=
  ⟨6563, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_82 : ∃ r ∈ Finset.Ioo (82 ^ 2) (82 * (82 + 1)), r.Prime :=
  ⟨6733, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_83 : ∃ r ∈ Finset.Ioo (83 ^ 2) (83 * (83 + 1)), r.Prime :=
  ⟨6899, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_84 : ∃ r ∈ Finset.Ioo (84 ^ 2) (84 * (84 + 1)), r.Prime :=
  ⟨7057, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_85 : ∃ r ∈ Finset.Ioo (85 ^ 2) (85 * (85 + 1)), r.Prime :=
  ⟨7229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_86 : ∃ r ∈ Finset.Ioo (86 ^ 2) (86 * (86 + 1)), r.Prime :=
  ⟨7411, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_87 : ∃ r ∈ Finset.Ioo (87 ^ 2) (87 * (87 + 1)), r.Prime :=
  ⟨7573, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_88 : ∃ r ∈ Finset.Ioo (88 ^ 2) (88 * (88 + 1)), r.Prime :=
  ⟨7753, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_89 : ∃ r ∈ Finset.Ioo (89 ^ 2) (89 * (89 + 1)), r.Prime :=
  ⟨7927, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_90 : ∃ r ∈ Finset.Ioo (90 ^ 2) (90 * (90 + 1)), r.Prime :=
  ⟨8101, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_91 : ∃ r ∈ Finset.Ioo (91 ^ 2) (91 * (91 + 1)), r.Prime :=
  ⟨8287, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_92 : ∃ r ∈ Finset.Ioo (92 ^ 2) (92 * (92 + 1)), r.Prime :=
  ⟨8467, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_93 : ∃ r ∈ Finset.Ioo (93 ^ 2) (93 * (93 + 1)), r.Prime :=
  ⟨8663, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_94 : ∃ r ∈ Finset.Ioo (94 ^ 2) (94 * (94 + 1)), r.Prime :=
  ⟨8837, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_95 : ∃ r ∈ Finset.Ioo (95 ^ 2) (95 * (95 + 1)), r.Prime :=
  ⟨9029, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_96 : ∃ r ∈ Finset.Ioo (96 ^ 2) (96 * (96 + 1)), r.Prime :=
  ⟨9221, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_97 : ∃ r ∈ Finset.Ioo (97 ^ 2) (97 * (97 + 1)), r.Prime :=
  ⟨9413, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_98 : ∃ r ∈ Finset.Ioo (98 ^ 2) (98 * (98 + 1)), r.Prime :=
  ⟨9613, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_99 : ∃ r ∈ Finset.Ioo (99 ^ 2) (99 * (99 + 1)), r.Prime :=
  ⟨9803, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_100 : ∃ r ∈ Finset.Ioo (100 ^ 2) (100 * (100 + 1)), r.Prime :=
  ⟨10007, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_101 : ∃ r ∈ Finset.Ioo (101 ^ 2) (101 * (101 + 1)), r.Prime :=
  ⟨10211, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_102 : ∃ r ∈ Finset.Ioo (102 ^ 2) (102 * (102 + 1)), r.Prime :=
  ⟨10427, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_103 : ∃ r ∈ Finset.Ioo (103 ^ 2) (103 * (103 + 1)), r.Prime :=
  ⟨10613, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_104 : ∃ r ∈ Finset.Ioo (104 ^ 2) (104 * (104 + 1)), r.Prime :=
  ⟨10831, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_105 : ∃ r ∈ Finset.Ioo (105 ^ 2) (105 * (105 + 1)), r.Prime :=
  ⟨11027, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_106 : ∃ r ∈ Finset.Ioo (106 ^ 2) (106 * (106 + 1)), r.Prime :=
  ⟨11239, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_107 : ∃ r ∈ Finset.Ioo (107 ^ 2) (107 * (107 + 1)), r.Prime :=
  ⟨11467, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_108 : ∃ r ∈ Finset.Ioo (108 ^ 2) (108 * (108 + 1)), r.Prime :=
  ⟨11677, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_109 : ∃ r ∈ Finset.Ioo (109 ^ 2) (109 * (109 + 1)), r.Prime :=
  ⟨11887, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_110 : ∃ r ∈ Finset.Ioo (110 ^ 2) (110 * (110 + 1)), r.Prime :=
  ⟨12101, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_111 : ∃ r ∈ Finset.Ioo (111 ^ 2) (111 * (111 + 1)), r.Prime :=
  ⟨12323, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_112 : ∃ r ∈ Finset.Ioo (112 ^ 2) (112 * (112 + 1)), r.Prime :=
  ⟨12547, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_113 : ∃ r ∈ Finset.Ioo (113 ^ 2) (113 * (113 + 1)), r.Prime :=
  ⟨12781, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_114 : ∃ r ∈ Finset.Ioo (114 ^ 2) (114 * (114 + 1)), r.Prime :=
  ⟨13001, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_115 : ∃ r ∈ Finset.Ioo (115 ^ 2) (115 * (115 + 1)), r.Prime :=
  ⟨13229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_116 : ∃ r ∈ Finset.Ioo (116 ^ 2) (116 * (116 + 1)), r.Prime :=
  ⟨13457, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_117 : ∃ r ∈ Finset.Ioo (117 ^ 2) (117 * (117 + 1)), r.Prime :=
  ⟨13691, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_118 : ∃ r ∈ Finset.Ioo (118 ^ 2) (118 * (118 + 1)), r.Prime :=
  ⟨13931, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_119 : ∃ r ∈ Finset.Ioo (119 ^ 2) (119 * (119 + 1)), r.Prime :=
  ⟨14173, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_120 : ∃ r ∈ Finset.Ioo (120 ^ 2) (120 * (120 + 1)), r.Prime :=
  ⟨14401, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_121 : ∃ r ∈ Finset.Ioo (121 ^ 2) (121 * (121 + 1)), r.Prime :=
  ⟨14653, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_122 : ∃ r ∈ Finset.Ioo (122 ^ 2) (122 * (122 + 1)), r.Prime :=
  ⟨14887, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_123 : ∃ r ∈ Finset.Ioo (123 ^ 2) (123 * (123 + 1)), r.Prime :=
  ⟨15131, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_124 : ∃ r ∈ Finset.Ioo (124 ^ 2) (124 * (124 + 1)), r.Prime :=
  ⟨15377, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_125 : ∃ r ∈ Finset.Ioo (125 ^ 2) (125 * (125 + 1)), r.Prime :=
  ⟨15629, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_126 : ∃ r ∈ Finset.Ioo (126 ^ 2) (126 * (126 + 1)), r.Prime :=
  ⟨15877, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_127 : ∃ r ∈ Finset.Ioo (127 ^ 2) (127 * (127 + 1)), r.Prime :=
  ⟨16139, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_128 : ∃ r ∈ Finset.Ioo (128 ^ 2) (128 * (128 + 1)), r.Prime :=
  ⟨16411, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_129 : ∃ r ∈ Finset.Ioo (129 ^ 2) (129 * (129 + 1)), r.Prime :=
  ⟨16649, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_130 : ∃ r ∈ Finset.Ioo (130 ^ 2) (130 * (130 + 1)), r.Prime :=
  ⟨16901, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_131 : ∃ r ∈ Finset.Ioo (131 ^ 2) (131 * (131 + 1)), r.Prime :=
  ⟨17167, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_132 : ∃ r ∈ Finset.Ioo (132 ^ 2) (132 * (132 + 1)), r.Prime :=
  ⟨17431, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_133 : ∃ r ∈ Finset.Ioo (133 ^ 2) (133 * (133 + 1)), r.Prime :=
  ⟨17707, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_134 : ∃ r ∈ Finset.Ioo (134 ^ 2) (134 * (134 + 1)), r.Prime :=
  ⟨17957, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_135 : ∃ r ∈ Finset.Ioo (135 ^ 2) (135 * (135 + 1)), r.Prime :=
  ⟨18229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_136 : ∃ r ∈ Finset.Ioo (136 ^ 2) (136 * (136 + 1)), r.Prime :=
  ⟨18503, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_137 : ∃ r ∈ Finset.Ioo (137 ^ 2) (137 * (137 + 1)), r.Prime :=
  ⟨18773, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_138 : ∃ r ∈ Finset.Ioo (138 ^ 2) (138 * (138 + 1)), r.Prime :=
  ⟨19051, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_139 : ∃ r ∈ Finset.Ioo (139 ^ 2) (139 * (139 + 1)), r.Prime :=
  ⟨19333, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_140 : ∃ r ∈ Finset.Ioo (140 ^ 2) (140 * (140 + 1)), r.Prime :=
  ⟨19603, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_141 : ∃ r ∈ Finset.Ioo (141 ^ 2) (141 * (141 + 1)), r.Prime :=
  ⟨19889, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_142 : ∃ r ∈ Finset.Ioo (142 ^ 2) (142 * (142 + 1)), r.Prime :=
  ⟨20173, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_143 : ∃ r ∈ Finset.Ioo (143 ^ 2) (143 * (143 + 1)), r.Prime :=
  ⟨20477, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_144 : ∃ r ∈ Finset.Ioo (144 ^ 2) (144 * (144 + 1)), r.Prime :=
  ⟨20743, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_145 : ∃ r ∈ Finset.Ioo (145 ^ 2) (145 * (145 + 1)), r.Prime :=
  ⟨21031, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_146 : ∃ r ∈ Finset.Ioo (146 ^ 2) (146 * (146 + 1)), r.Prime :=
  ⟨21317, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_147 : ∃ r ∈ Finset.Ioo (147 ^ 2) (147 * (147 + 1)), r.Prime :=
  ⟨21611, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_148 : ∃ r ∈ Finset.Ioo (148 ^ 2) (148 * (148 + 1)), r.Prime :=
  ⟨21911, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_149 : ∃ r ∈ Finset.Ioo (149 ^ 2) (149 * (149 + 1)), r.Prime :=
  ⟨22229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_150 : ∃ r ∈ Finset.Ioo (150 ^ 2) (150 * (150 + 1)), r.Prime :=
  ⟨22501, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_151 : ∃ r ∈ Finset.Ioo (151 ^ 2) (151 * (151 + 1)), r.Prime :=
  ⟨22807, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_block_2_21 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 21) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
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
private theorem exists_block_22_41 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 41) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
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
private theorem exists_block_42_61 (m : ℕ) (hlo : 42 ≤ m) (hhi : m ≤ 61) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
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
private theorem exists_block_62_81 (m : ℕ) (hlo : 62 ≤ m) (hhi : m ≤ 81) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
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
private theorem exists_block_82_101 (m : ℕ) (hlo : 82 ≤ m) (hhi : m ≤ 101) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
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
private theorem exists_block_102_121 (m : ℕ) (hlo : 102 ≤ m) (hhi : m ≤ 121) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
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
private theorem exists_block_122_141 (m : ℕ) (hlo : 122 ≤ m) (hhi : m ≤ 141) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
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
private theorem exists_block_142_151 (m : ℕ) (hlo : 142 ≤ m) (hhi : m ≤ 151) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151

private theorem exists_of_range (m : ℕ) (hn : 1 < m) (hN : m ≤ 151) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  rcases Nat.lt_or_ge m 22 with h22 | h22
  · exact exists_block_2_21 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22)
  rcases Nat.lt_or_ge m 42 with h42 | h42
  · exact exists_block_22_41 m h22 (Nat.lt_succ_iff.mp h42)
  rcases Nat.lt_or_ge m 62 with h62 | h62
  · exact exists_block_42_61 m h42 (Nat.lt_succ_iff.mp h62)
  rcases Nat.lt_or_ge m 82 with h82 | h82
  · exact exists_block_62_81 m h62 (Nat.lt_succ_iff.mp h82)
  rcases Nat.lt_or_ge m 102 with h102 | h102
  · exact exists_block_82_101 m h82 (Nat.lt_succ_iff.mp h102)
  rcases Nat.lt_or_ge m 122 with h122 | h122
  · exact exists_block_102_121 m h102 (Nat.lt_succ_iff.mp h122)
  rcases Nat.lt_or_ge m 142 with h142 | h142
  · exact exists_block_122_141 m h122 (Nat.lt_succ_iff.mp h142)
  exact exists_block_142_151 m h142 hN

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 151 → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

def H2 : Prop :=
  ∀ m : ℕ, 151 < m → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

theorem H1_holds : H1 := by
  intro m hm hM
  exact exists_of_range m hm hM

theorem main : H1 → H2 → OMA.R_oeis_a007917_R1.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 151 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a007917_R1_H2_R1
