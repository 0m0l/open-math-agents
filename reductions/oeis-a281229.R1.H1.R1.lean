import OMAReductions.R_oeis_a281229_R1
import Mathlib

/-
  Every m with 1 ≤ m ≤ 150 has t ≤ m with (m - t)^2 + (m + 1 + t)^2 prime.
  The leftover is every m > 150.
-/

namespace OMA.R_oeis_a281229_R1_H1_R1

private theorem exists_1 : ∃ t ≤ 1, ((1-t)^2 + (1+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_2 : ∃ t ≤ 2, ((2-t)^2 + (2+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ t ≤ 3, ((3-t)^2 + (3+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ t ≤ 4, ((4-t)^2 + (4+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ t ≤ 5, ((5-t)^2 + (5+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ t ≤ 6, ((6-t)^2 + (6+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ t ≤ 7, ((7-t)^2 + (7+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ t ≤ 8, ((8-t)^2 + (8+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ t ≤ 9, ((9-t)^2 + (9+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ t ≤ 10, ((10-t)^2 + (10+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ t ≤ 11, ((11-t)^2 + (11+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ t ≤ 12, ((12-t)^2 + (12+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ t ≤ 13, ((13-t)^2 + (13+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ t ≤ 14, ((14-t)^2 + (14+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ t ≤ 15, ((15-t)^2 + (15+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ t ≤ 16, ((16-t)^2 + (16+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ t ≤ 17, ((17-t)^2 + (17+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ t ≤ 18, ((18-t)^2 + (18+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ t ≤ 19, ((19-t)^2 + (19+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ t ≤ 20, ((20-t)^2 + (20+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ t ≤ 21, ((21-t)^2 + (21+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ t ≤ 22, ((22-t)^2 + (22+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ t ≤ 23, ((23-t)^2 + (23+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ t ≤ 24, ((24-t)^2 + (24+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ t ≤ 25, ((25-t)^2 + (25+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ t ≤ 26, ((26-t)^2 + (26+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ t ≤ 27, ((27-t)^2 + (27+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ t ≤ 28, ((28-t)^2 + (28+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ t ≤ 29, ((29-t)^2 + (29+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ t ≤ 30, ((30-t)^2 + (30+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ t ≤ 31, ((31-t)^2 + (31+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ t ≤ 32, ((32-t)^2 + (32+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ t ≤ 33, ((33-t)^2 + (33+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ t ≤ 34, ((34-t)^2 + (34+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ t ≤ 35, ((35-t)^2 + (35+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ t ≤ 36, ((36-t)^2 + (36+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ t ≤ 37, ((37-t)^2 + (37+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ t ≤ 38, ((38-t)^2 + (38+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ t ≤ 39, ((39-t)^2 + (39+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ t ≤ 40, ((40-t)^2 + (40+1+t)^2).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ t ≤ 41, ((41-t)^2 + (41+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ t ≤ 42, ((42-t)^2 + (42+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ t ≤ 43, ((43-t)^2 + (43+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ t ≤ 44, ((44-t)^2 + (44+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ t ≤ 45, ((45-t)^2 + (45+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ t ≤ 46, ((46-t)^2 + (46+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ t ≤ 47, ((47-t)^2 + (47+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ t ≤ 48, ((48-t)^2 + (48+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ t ≤ 49, ((49-t)^2 + (49+1+t)^2).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ t ≤ 50, ((50-t)^2 + (50+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ t ≤ 51, ((51-t)^2 + (51+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ t ≤ 52, ((52-t)^2 + (52+1+t)^2).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ t ≤ 53, ((53-t)^2 + (53+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ t ≤ 54, ((54-t)^2 + (54+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ t ≤ 55, ((55-t)^2 + (55+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ t ≤ 56, ((56-t)^2 + (56+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ t ≤ 57, ((57-t)^2 + (57+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ t ≤ 58, ((58-t)^2 + (58+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ t ≤ 59, ((59-t)^2 + (59+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ t ≤ 60, ((60-t)^2 + (60+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ t ≤ 61, ((61-t)^2 + (61+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ t ≤ 62, ((62-t)^2 + (62+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ t ≤ 63, ((63-t)^2 + (63+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ t ≤ 64, ((64-t)^2 + (64+1+t)^2).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ t ≤ 65, ((65-t)^2 + (65+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ t ≤ 66, ((66-t)^2 + (66+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ t ≤ 67, ((67-t)^2 + (67+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ t ≤ 68, ((68-t)^2 + (68+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ t ≤ 69, ((69-t)^2 + (69+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ t ≤ 70, ((70-t)^2 + (70+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ t ≤ 71, ((71-t)^2 + (71+1+t)^2).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ t ≤ 72, ((72-t)^2 + (72+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ t ≤ 73, ((73-t)^2 + (73+1+t)^2).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ t ≤ 74, ((74-t)^2 + (74+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ t ≤ 75, ((75-t)^2 + (75+1+t)^2).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ t ≤ 76, ((76-t)^2 + (76+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ t ≤ 77, ((77-t)^2 + (77+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ t ≤ 78, ((78-t)^2 + (78+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ t ≤ 79, ((79-t)^2 + (79+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ t ≤ 80, ((80-t)^2 + (80+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ t ≤ 81, ((81-t)^2 + (81+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ t ≤ 82, ((82-t)^2 + (82+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ t ≤ 83, ((83-t)^2 + (83+1+t)^2).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ t ≤ 84, ((84-t)^2 + (84+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ t ≤ 85, ((85-t)^2 + (85+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ t ≤ 86, ((86-t)^2 + (86+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ t ≤ 87, ((87-t)^2 + (87+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ t ≤ 88, ((88-t)^2 + (88+1+t)^2).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ t ≤ 89, ((89-t)^2 + (89+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ t ≤ 90, ((90-t)^2 + (90+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ t ≤ 91, ((91-t)^2 + (91+1+t)^2).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ t ≤ 92, ((92-t)^2 + (92+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ t ≤ 93, ((93-t)^2 + (93+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ t ≤ 94, ((94-t)^2 + (94+1+t)^2).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ t ≤ 95, ((95-t)^2 + (95+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ t ≤ 96, ((96-t)^2 + (96+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ t ≤ 97, ((97-t)^2 + (97+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ t ≤ 98, ((98-t)^2 + (98+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ t ≤ 99, ((99-t)^2 + (99+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ t ≤ 100, ((100-t)^2 + (100+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ t ≤ 101, ((101-t)^2 + (101+1+t)^2).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ t ≤ 102, ((102-t)^2 + (102+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ t ≤ 103, ((103-t)^2 + (103+1+t)^2).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ t ≤ 104, ((104-t)^2 + (104+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ t ≤ 105, ((105-t)^2 + (105+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ t ≤ 106, ((106-t)^2 + (106+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ t ≤ 107, ((107-t)^2 + (107+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ t ≤ 108, ((108-t)^2 + (108+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ t ≤ 109, ((109-t)^2 + (109+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ t ≤ 110, ((110-t)^2 + (110+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ t ≤ 111, ((111-t)^2 + (111+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ t ≤ 112, ((112-t)^2 + (112+1+t)^2).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ t ≤ 113, ((113-t)^2 + (113+1+t)^2).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ t ≤ 114, ((114-t)^2 + (114+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ t ≤ 115, ((115-t)^2 + (115+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ t ≤ 116, ((116-t)^2 + (116+1+t)^2).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ t ≤ 117, ((117-t)^2 + (117+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ t ≤ 118, ((118-t)^2 + (118+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ t ≤ 119, ((119-t)^2 + (119+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ t ≤ 120, ((120-t)^2 + (120+1+t)^2).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ t ≤ 121, ((121-t)^2 + (121+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ t ≤ 122, ((122-t)^2 + (122+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ t ≤ 123, ((123-t)^2 + (123+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ t ≤ 124, ((124-t)^2 + (124+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ t ≤ 125, ((125-t)^2 + (125+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ t ≤ 126, ((126-t)^2 + (126+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ t ≤ 127, ((127-t)^2 + (127+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ t ≤ 128, ((128-t)^2 + (128+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ t ≤ 129, ((129-t)^2 + (129+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ t ≤ 130, ((130-t)^2 + (130+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ t ≤ 131, ((131-t)^2 + (131+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ t ≤ 132, ((132-t)^2 + (132+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ t ≤ 133, ((133-t)^2 + (133+1+t)^2).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ t ≤ 134, ((134-t)^2 + (134+1+t)^2).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ t ≤ 135, ((135-t)^2 + (135+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ t ≤ 136, ((136-t)^2 + (136+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ t ≤ 137, ((137-t)^2 + (137+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ t ≤ 138, ((138-t)^2 + (138+1+t)^2).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ t ≤ 139, ((139-t)^2 + (139+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ t ≤ 140, ((140-t)^2 + (140+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ t ≤ 141, ((141-t)^2 + (141+1+t)^2).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ t ≤ 142, ((142-t)^2 + (142+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ t ≤ 143, ((143-t)^2 + (143+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ t ≤ 144, ((144-t)^2 + (144+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ t ≤ 145, ((145-t)^2 + (145+1+t)^2).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ t ≤ 146, ((146-t)^2 + (146+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ t ≤ 147, ((147-t)^2 + (147+1+t)^2).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ t ≤ 148, ((148-t)^2 + (148+1+t)^2).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ t ≤ 149, ((149-t)^2 + (149+1+t)^2).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ t ≤ 150, ((150-t)^2 + (150+1+t)^2).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 20) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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
private theorem exists_block_21_40 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 40) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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
private theorem exists_block_41_60 (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 60) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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
private theorem exists_block_61_80 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 80) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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
private theorem exists_block_81_100 (m : ℕ) (hlo : 81 ≤ m) (hhi : m ≤ 100) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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
private theorem exists_block_101_120 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 120) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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
private theorem exists_block_121_140 (m : ℕ) (hlo : 121 ≤ m) (hhi : m ≤ 140) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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
private theorem exists_block_141_150 (m : ℕ) (hlo : 141 ≤ m) (hhi : m ≤ 150) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 0 < m) (hN : m ≤ 150) :
    ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime := by
  rcases Nat.lt_or_ge m 21 with h21 | h21
  · exact exists_block_1_20 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge m 41 with h41 | h41
  · exact exists_block_21_40 m h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge m 61 with h61 | h61
  · exact exists_block_41_60 m h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge m 81 with h81 | h81
  · exact exists_block_61_80 m h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge m 101 with h101 | h101
  · exact exists_block_81_100 m h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge m 121 with h121 | h121
  · exact exists_block_101_120 m h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge m 141 with h141 | h141
  · exact exists_block_121_140 m h121 (Nat.lt_succ_iff.mp h141)
  exact exists_block_141_150 m h141 hN

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 150 → ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a281229_R1.H1 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 150 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a281229_R1_H1_R1
