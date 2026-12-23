import OMAReductions.R_oeis_a252477_R2
import Mathlib

/-
  Every n with 1 ≤ n ≤ 150 has a prime p in the open interval (n^2, (n+1)^2).
  The leftover is every n > 150.
-/

namespace OMA.R_oeis_a252477_R2_H1_R1

private theorem exists_1 : ∃ p ∈ Set.Ioo (1 ^ 2) ((1 + 1) ^ 2), Nat.Prime p :=
  ⟨2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_2 : ∃ p ∈ Set.Ioo (2 ^ 2) ((2 + 1) ^ 2), Nat.Prime p :=
  ⟨5, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3 : ∃ p ∈ Set.Ioo (3 ^ 2) ((3 + 1) ^ 2), Nat.Prime p :=
  ⟨11, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_4 : ∃ p ∈ Set.Ioo (4 ^ 2) ((4 + 1) ^ 2), Nat.Prime p :=
  ⟨17, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_5 : ∃ p ∈ Set.Ioo (5 ^ 2) ((5 + 1) ^ 2), Nat.Prime p :=
  ⟨29, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_6 : ∃ p ∈ Set.Ioo (6 ^ 2) ((6 + 1) ^ 2), Nat.Prime p :=
  ⟨37, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_7 : ∃ p ∈ Set.Ioo (7 ^ 2) ((7 + 1) ^ 2), Nat.Prime p :=
  ⟨53, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_8 : ∃ p ∈ Set.Ioo (8 ^ 2) ((8 + 1) ^ 2), Nat.Prime p :=
  ⟨67, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_9 : ∃ p ∈ Set.Ioo (9 ^ 2) ((9 + 1) ^ 2), Nat.Prime p :=
  ⟨83, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_10 : ∃ p ∈ Set.Ioo (10 ^ 2) ((10 + 1) ^ 2), Nat.Prime p :=
  ⟨101, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_11 : ∃ p ∈ Set.Ioo (11 ^ 2) ((11 + 1) ^ 2), Nat.Prime p :=
  ⟨127, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_12 : ∃ p ∈ Set.Ioo (12 ^ 2) ((12 + 1) ^ 2), Nat.Prime p :=
  ⟨149, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_13 : ∃ p ∈ Set.Ioo (13 ^ 2) ((13 + 1) ^ 2), Nat.Prime p :=
  ⟨173, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_14 : ∃ p ∈ Set.Ioo (14 ^ 2) ((14 + 1) ^ 2), Nat.Prime p :=
  ⟨197, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_15 : ∃ p ∈ Set.Ioo (15 ^ 2) ((15 + 1) ^ 2), Nat.Prime p :=
  ⟨227, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_16 : ∃ p ∈ Set.Ioo (16 ^ 2) ((16 + 1) ^ 2), Nat.Prime p :=
  ⟨257, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_17 : ∃ p ∈ Set.Ioo (17 ^ 2) ((17 + 1) ^ 2), Nat.Prime p :=
  ⟨293, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_18 : ∃ p ∈ Set.Ioo (18 ^ 2) ((18 + 1) ^ 2), Nat.Prime p :=
  ⟨331, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_19 : ∃ p ∈ Set.Ioo (19 ^ 2) ((19 + 1) ^ 2), Nat.Prime p :=
  ⟨367, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_20 : ∃ p ∈ Set.Ioo (20 ^ 2) ((20 + 1) ^ 2), Nat.Prime p :=
  ⟨401, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_21 : ∃ p ∈ Set.Ioo (21 ^ 2) ((21 + 1) ^ 2), Nat.Prime p :=
  ⟨443, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_22 : ∃ p ∈ Set.Ioo (22 ^ 2) ((22 + 1) ^ 2), Nat.Prime p :=
  ⟨487, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_23 : ∃ p ∈ Set.Ioo (23 ^ 2) ((23 + 1) ^ 2), Nat.Prime p :=
  ⟨541, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_24 : ∃ p ∈ Set.Ioo (24 ^ 2) ((24 + 1) ^ 2), Nat.Prime p :=
  ⟨577, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_25 : ∃ p ∈ Set.Ioo (25 ^ 2) ((25 + 1) ^ 2), Nat.Prime p :=
  ⟨631, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_26 : ∃ p ∈ Set.Ioo (26 ^ 2) ((26 + 1) ^ 2), Nat.Prime p :=
  ⟨677, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_27 : ∃ p ∈ Set.Ioo (27 ^ 2) ((27 + 1) ^ 2), Nat.Prime p :=
  ⟨733, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_28 : ∃ p ∈ Set.Ioo (28 ^ 2) ((28 + 1) ^ 2), Nat.Prime p :=
  ⟨787, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_29 : ∃ p ∈ Set.Ioo (29 ^ 2) ((29 + 1) ^ 2), Nat.Prime p :=
  ⟨853, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_30 : ∃ p ∈ Set.Ioo (30 ^ 2) ((30 + 1) ^ 2), Nat.Prime p :=
  ⟨907, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_31 : ∃ p ∈ Set.Ioo (31 ^ 2) ((31 + 1) ^ 2), Nat.Prime p :=
  ⟨967, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_32 : ∃ p ∈ Set.Ioo (32 ^ 2) ((32 + 1) ^ 2), Nat.Prime p :=
  ⟨1031, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_33 : ∃ p ∈ Set.Ioo (33 ^ 2) ((33 + 1) ^ 2), Nat.Prime p :=
  ⟨1091, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_34 : ∃ p ∈ Set.Ioo (34 ^ 2) ((34 + 1) ^ 2), Nat.Prime p :=
  ⟨1163, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_35 : ∃ p ∈ Set.Ioo (35 ^ 2) ((35 + 1) ^ 2), Nat.Prime p :=
  ⟨1229, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_36 : ∃ p ∈ Set.Ioo (36 ^ 2) ((36 + 1) ^ 2), Nat.Prime p :=
  ⟨1297, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_37 : ∃ p ∈ Set.Ioo (37 ^ 2) ((37 + 1) ^ 2), Nat.Prime p :=
  ⟨1373, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_38 : ∃ p ∈ Set.Ioo (38 ^ 2) ((38 + 1) ^ 2), Nat.Prime p :=
  ⟨1447, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_39 : ∃ p ∈ Set.Ioo (39 ^ 2) ((39 + 1) ^ 2), Nat.Prime p :=
  ⟨1523, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_40 : ∃ p ∈ Set.Ioo (40 ^ 2) ((40 + 1) ^ 2), Nat.Prime p :=
  ⟨1601, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_41 : ∃ p ∈ Set.Ioo (41 ^ 2) ((41 + 1) ^ 2), Nat.Prime p :=
  ⟨1693, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_42 : ∃ p ∈ Set.Ioo (42 ^ 2) ((42 + 1) ^ 2), Nat.Prime p :=
  ⟨1777, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_43 : ∃ p ∈ Set.Ioo (43 ^ 2) ((43 + 1) ^ 2), Nat.Prime p :=
  ⟨1861, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_44 : ∃ p ∈ Set.Ioo (44 ^ 2) ((44 + 1) ^ 2), Nat.Prime p :=
  ⟨1949, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_45 : ∃ p ∈ Set.Ioo (45 ^ 2) ((45 + 1) ^ 2), Nat.Prime p :=
  ⟨2027, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_46 : ∃ p ∈ Set.Ioo (46 ^ 2) ((46 + 1) ^ 2), Nat.Prime p :=
  ⟨2129, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_47 : ∃ p ∈ Set.Ioo (47 ^ 2) ((47 + 1) ^ 2), Nat.Prime p :=
  ⟨2213, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_48 : ∃ p ∈ Set.Ioo (48 ^ 2) ((48 + 1) ^ 2), Nat.Prime p :=
  ⟨2309, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_49 : ∃ p ∈ Set.Ioo (49 ^ 2) ((49 + 1) ^ 2), Nat.Prime p :=
  ⟨2411, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_50 : ∃ p ∈ Set.Ioo (50 ^ 2) ((50 + 1) ^ 2), Nat.Prime p :=
  ⟨2503, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_51 : ∃ p ∈ Set.Ioo (51 ^ 2) ((51 + 1) ^ 2), Nat.Prime p :=
  ⟨2609, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_52 : ∃ p ∈ Set.Ioo (52 ^ 2) ((52 + 1) ^ 2), Nat.Prime p :=
  ⟨2707, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_53 : ∃ p ∈ Set.Ioo (53 ^ 2) ((53 + 1) ^ 2), Nat.Prime p :=
  ⟨2819, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_54 : ∃ p ∈ Set.Ioo (54 ^ 2) ((54 + 1) ^ 2), Nat.Prime p :=
  ⟨2917, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_55 : ∃ p ∈ Set.Ioo (55 ^ 2) ((55 + 1) ^ 2), Nat.Prime p :=
  ⟨3037, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_56 : ∃ p ∈ Set.Ioo (56 ^ 2) ((56 + 1) ^ 2), Nat.Prime p :=
  ⟨3137, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_57 : ∃ p ∈ Set.Ioo (57 ^ 2) ((57 + 1) ^ 2), Nat.Prime p :=
  ⟨3251, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_58 : ∃ p ∈ Set.Ioo (58 ^ 2) ((58 + 1) ^ 2), Nat.Prime p :=
  ⟨3371, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_59 : ∃ p ∈ Set.Ioo (59 ^ 2) ((59 + 1) ^ 2), Nat.Prime p :=
  ⟨3491, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_60 : ∃ p ∈ Set.Ioo (60 ^ 2) ((60 + 1) ^ 2), Nat.Prime p :=
  ⟨3607, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_61 : ∃ p ∈ Set.Ioo (61 ^ 2) ((61 + 1) ^ 2), Nat.Prime p :=
  ⟨3727, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_62 : ∃ p ∈ Set.Ioo (62 ^ 2) ((62 + 1) ^ 2), Nat.Prime p :=
  ⟨3847, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_63 : ∃ p ∈ Set.Ioo (63 ^ 2) ((63 + 1) ^ 2), Nat.Prime p :=
  ⟨3989, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_64 : ∃ p ∈ Set.Ioo (64 ^ 2) ((64 + 1) ^ 2), Nat.Prime p :=
  ⟨4099, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_65 : ∃ p ∈ Set.Ioo (65 ^ 2) ((65 + 1) ^ 2), Nat.Prime p :=
  ⟨4229, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_66 : ∃ p ∈ Set.Ioo (66 ^ 2) ((66 + 1) ^ 2), Nat.Prime p :=
  ⟨4357, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_67 : ∃ p ∈ Set.Ioo (67 ^ 2) ((67 + 1) ^ 2), Nat.Prime p :=
  ⟨4493, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_68 : ∃ p ∈ Set.Ioo (68 ^ 2) ((68 + 1) ^ 2), Nat.Prime p :=
  ⟨4637, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_69 : ∃ p ∈ Set.Ioo (69 ^ 2) ((69 + 1) ^ 2), Nat.Prime p :=
  ⟨4783, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_70 : ∃ p ∈ Set.Ioo (70 ^ 2) ((70 + 1) ^ 2), Nat.Prime p :=
  ⟨4903, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_71 : ∃ p ∈ Set.Ioo (71 ^ 2) ((71 + 1) ^ 2), Nat.Prime p :=
  ⟨5051, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_72 : ∃ p ∈ Set.Ioo (72 ^ 2) ((72 + 1) ^ 2), Nat.Prime p :=
  ⟨5189, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_73 : ∃ p ∈ Set.Ioo (73 ^ 2) ((73 + 1) ^ 2), Nat.Prime p :=
  ⟨5333, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_74 : ∃ p ∈ Set.Ioo (74 ^ 2) ((74 + 1) ^ 2), Nat.Prime p :=
  ⟨5477, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_75 : ∃ p ∈ Set.Ioo (75 ^ 2) ((75 + 1) ^ 2), Nat.Prime p :=
  ⟨5639, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_76 : ∃ p ∈ Set.Ioo (76 ^ 2) ((76 + 1) ^ 2), Nat.Prime p :=
  ⟨5779, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_77 : ∃ p ∈ Set.Ioo (77 ^ 2) ((77 + 1) ^ 2), Nat.Prime p :=
  ⟨5939, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_78 : ∃ p ∈ Set.Ioo (78 ^ 2) ((78 + 1) ^ 2), Nat.Prime p :=
  ⟨6089, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_79 : ∃ p ∈ Set.Ioo (79 ^ 2) ((79 + 1) ^ 2), Nat.Prime p :=
  ⟨6247, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_80 : ∃ p ∈ Set.Ioo (80 ^ 2) ((80 + 1) ^ 2), Nat.Prime p :=
  ⟨6421, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_81 : ∃ p ∈ Set.Ioo (81 ^ 2) ((81 + 1) ^ 2), Nat.Prime p :=
  ⟨6563, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_82 : ∃ p ∈ Set.Ioo (82 ^ 2) ((82 + 1) ^ 2), Nat.Prime p :=
  ⟨6733, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_83 : ∃ p ∈ Set.Ioo (83 ^ 2) ((83 + 1) ^ 2), Nat.Prime p :=
  ⟨6899, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_84 : ∃ p ∈ Set.Ioo (84 ^ 2) ((84 + 1) ^ 2), Nat.Prime p :=
  ⟨7057, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_85 : ∃ p ∈ Set.Ioo (85 ^ 2) ((85 + 1) ^ 2), Nat.Prime p :=
  ⟨7229, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_86 : ∃ p ∈ Set.Ioo (86 ^ 2) ((86 + 1) ^ 2), Nat.Prime p :=
  ⟨7411, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_87 : ∃ p ∈ Set.Ioo (87 ^ 2) ((87 + 1) ^ 2), Nat.Prime p :=
  ⟨7573, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_88 : ∃ p ∈ Set.Ioo (88 ^ 2) ((88 + 1) ^ 2), Nat.Prime p :=
  ⟨7753, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_89 : ∃ p ∈ Set.Ioo (89 ^ 2) ((89 + 1) ^ 2), Nat.Prime p :=
  ⟨7927, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_90 : ∃ p ∈ Set.Ioo (90 ^ 2) ((90 + 1) ^ 2), Nat.Prime p :=
  ⟨8101, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_91 : ∃ p ∈ Set.Ioo (91 ^ 2) ((91 + 1) ^ 2), Nat.Prime p :=
  ⟨8287, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_92 : ∃ p ∈ Set.Ioo (92 ^ 2) ((92 + 1) ^ 2), Nat.Prime p :=
  ⟨8467, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_93 : ∃ p ∈ Set.Ioo (93 ^ 2) ((93 + 1) ^ 2), Nat.Prime p :=
  ⟨8663, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_94 : ∃ p ∈ Set.Ioo (94 ^ 2) ((94 + 1) ^ 2), Nat.Prime p :=
  ⟨8837, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_95 : ∃ p ∈ Set.Ioo (95 ^ 2) ((95 + 1) ^ 2), Nat.Prime p :=
  ⟨9029, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_96 : ∃ p ∈ Set.Ioo (96 ^ 2) ((96 + 1) ^ 2), Nat.Prime p :=
  ⟨9221, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_97 : ∃ p ∈ Set.Ioo (97 ^ 2) ((97 + 1) ^ 2), Nat.Prime p :=
  ⟨9413, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_98 : ∃ p ∈ Set.Ioo (98 ^ 2) ((98 + 1) ^ 2), Nat.Prime p :=
  ⟨9613, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_99 : ∃ p ∈ Set.Ioo (99 ^ 2) ((99 + 1) ^ 2), Nat.Prime p :=
  ⟨9803, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_100 : ∃ p ∈ Set.Ioo (100 ^ 2) ((100 + 1) ^ 2), Nat.Prime p :=
  ⟨10007, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_101 : ∃ p ∈ Set.Ioo (101 ^ 2) ((101 + 1) ^ 2), Nat.Prime p :=
  ⟨10211, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_102 : ∃ p ∈ Set.Ioo (102 ^ 2) ((102 + 1) ^ 2), Nat.Prime p :=
  ⟨10427, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_103 : ∃ p ∈ Set.Ioo (103 ^ 2) ((103 + 1) ^ 2), Nat.Prime p :=
  ⟨10613, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_104 : ∃ p ∈ Set.Ioo (104 ^ 2) ((104 + 1) ^ 2), Nat.Prime p :=
  ⟨10831, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_105 : ∃ p ∈ Set.Ioo (105 ^ 2) ((105 + 1) ^ 2), Nat.Prime p :=
  ⟨11027, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_106 : ∃ p ∈ Set.Ioo (106 ^ 2) ((106 + 1) ^ 2), Nat.Prime p :=
  ⟨11239, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_107 : ∃ p ∈ Set.Ioo (107 ^ 2) ((107 + 1) ^ 2), Nat.Prime p :=
  ⟨11467, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_108 : ∃ p ∈ Set.Ioo (108 ^ 2) ((108 + 1) ^ 2), Nat.Prime p :=
  ⟨11677, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_109 : ∃ p ∈ Set.Ioo (109 ^ 2) ((109 + 1) ^ 2), Nat.Prime p :=
  ⟨11887, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_110 : ∃ p ∈ Set.Ioo (110 ^ 2) ((110 + 1) ^ 2), Nat.Prime p :=
  ⟨12101, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_111 : ∃ p ∈ Set.Ioo (111 ^ 2) ((111 + 1) ^ 2), Nat.Prime p :=
  ⟨12323, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_112 : ∃ p ∈ Set.Ioo (112 ^ 2) ((112 + 1) ^ 2), Nat.Prime p :=
  ⟨12547, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_113 : ∃ p ∈ Set.Ioo (113 ^ 2) ((113 + 1) ^ 2), Nat.Prime p :=
  ⟨12781, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_114 : ∃ p ∈ Set.Ioo (114 ^ 2) ((114 + 1) ^ 2), Nat.Prime p :=
  ⟨13001, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_115 : ∃ p ∈ Set.Ioo (115 ^ 2) ((115 + 1) ^ 2), Nat.Prime p :=
  ⟨13229, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_116 : ∃ p ∈ Set.Ioo (116 ^ 2) ((116 + 1) ^ 2), Nat.Prime p :=
  ⟨13457, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_117 : ∃ p ∈ Set.Ioo (117 ^ 2) ((117 + 1) ^ 2), Nat.Prime p :=
  ⟨13691, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_118 : ∃ p ∈ Set.Ioo (118 ^ 2) ((118 + 1) ^ 2), Nat.Prime p :=
  ⟨13931, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_119 : ∃ p ∈ Set.Ioo (119 ^ 2) ((119 + 1) ^ 2), Nat.Prime p :=
  ⟨14173, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_120 : ∃ p ∈ Set.Ioo (120 ^ 2) ((120 + 1) ^ 2), Nat.Prime p :=
  ⟨14401, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_121 : ∃ p ∈ Set.Ioo (121 ^ 2) ((121 + 1) ^ 2), Nat.Prime p :=
  ⟨14653, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_122 : ∃ p ∈ Set.Ioo (122 ^ 2) ((122 + 1) ^ 2), Nat.Prime p :=
  ⟨14887, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_123 : ∃ p ∈ Set.Ioo (123 ^ 2) ((123 + 1) ^ 2), Nat.Prime p :=
  ⟨15131, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_124 : ∃ p ∈ Set.Ioo (124 ^ 2) ((124 + 1) ^ 2), Nat.Prime p :=
  ⟨15377, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_125 : ∃ p ∈ Set.Ioo (125 ^ 2) ((125 + 1) ^ 2), Nat.Prime p :=
  ⟨15629, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_126 : ∃ p ∈ Set.Ioo (126 ^ 2) ((126 + 1) ^ 2), Nat.Prime p :=
  ⟨15877, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_127 : ∃ p ∈ Set.Ioo (127 ^ 2) ((127 + 1) ^ 2), Nat.Prime p :=
  ⟨16139, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_128 : ∃ p ∈ Set.Ioo (128 ^ 2) ((128 + 1) ^ 2), Nat.Prime p :=
  ⟨16411, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_129 : ∃ p ∈ Set.Ioo (129 ^ 2) ((129 + 1) ^ 2), Nat.Prime p :=
  ⟨16649, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_130 : ∃ p ∈ Set.Ioo (130 ^ 2) ((130 + 1) ^ 2), Nat.Prime p :=
  ⟨16901, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_131 : ∃ p ∈ Set.Ioo (131 ^ 2) ((131 + 1) ^ 2), Nat.Prime p :=
  ⟨17167, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_132 : ∃ p ∈ Set.Ioo (132 ^ 2) ((132 + 1) ^ 2), Nat.Prime p :=
  ⟨17431, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_133 : ∃ p ∈ Set.Ioo (133 ^ 2) ((133 + 1) ^ 2), Nat.Prime p :=
  ⟨17707, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_134 : ∃ p ∈ Set.Ioo (134 ^ 2) ((134 + 1) ^ 2), Nat.Prime p :=
  ⟨17957, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_135 : ∃ p ∈ Set.Ioo (135 ^ 2) ((135 + 1) ^ 2), Nat.Prime p :=
  ⟨18229, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_136 : ∃ p ∈ Set.Ioo (136 ^ 2) ((136 + 1) ^ 2), Nat.Prime p :=
  ⟨18503, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_137 : ∃ p ∈ Set.Ioo (137 ^ 2) ((137 + 1) ^ 2), Nat.Prime p :=
  ⟨18773, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_138 : ∃ p ∈ Set.Ioo (138 ^ 2) ((138 + 1) ^ 2), Nat.Prime p :=
  ⟨19051, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_139 : ∃ p ∈ Set.Ioo (139 ^ 2) ((139 + 1) ^ 2), Nat.Prime p :=
  ⟨19333, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_140 : ∃ p ∈ Set.Ioo (140 ^ 2) ((140 + 1) ^ 2), Nat.Prime p :=
  ⟨19603, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_141 : ∃ p ∈ Set.Ioo (141 ^ 2) ((141 + 1) ^ 2), Nat.Prime p :=
  ⟨19889, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_142 : ∃ p ∈ Set.Ioo (142 ^ 2) ((142 + 1) ^ 2), Nat.Prime p :=
  ⟨20173, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_143 : ∃ p ∈ Set.Ioo (143 ^ 2) ((143 + 1) ^ 2), Nat.Prime p :=
  ⟨20477, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_144 : ∃ p ∈ Set.Ioo (144 ^ 2) ((144 + 1) ^ 2), Nat.Prime p :=
  ⟨20743, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_145 : ∃ p ∈ Set.Ioo (145 ^ 2) ((145 + 1) ^ 2), Nat.Prime p :=
  ⟨21031, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_146 : ∃ p ∈ Set.Ioo (146 ^ 2) ((146 + 1) ^ 2), Nat.Prime p :=
  ⟨21317, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_147 : ∃ p ∈ Set.Ioo (147 ^ 2) ((147 + 1) ^ 2), Nat.Prime p :=
  ⟨21611, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_148 : ∃ p ∈ Set.Ioo (148 ^ 2) ((148 + 1) ^ 2), Nat.Prime p :=
  ⟨21911, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_149 : ∃ p ∈ Set.Ioo (149 ^ 2) ((149 + 1) ^ 2), Nat.Prime p :=
  ⟨22229, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_150 : ∃ p ∈ Set.Ioo (150 ^ 2) ((150 + 1) ^ 2), Nat.Prime p :=
  ⟨22501, ⟨by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_1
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
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_21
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
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_41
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
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_61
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
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_81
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
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_101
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
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_121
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
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141)
  exact exists_block_141_150 n h141 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≥ 1 → n ≤ 150 → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a252477_R2.H1 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a252477_R2_H1_R1
