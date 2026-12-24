import OMAReductions.R_oeis_a085068_R2
import Mathlib

/-!
  Threshold split for H3 of oeis-a085068.R2 at s = 149.
  For every s ≤ 149 with s % 3 ≠ 1 (100 cases), we exhibit an explicit
  j with 3 ∣ (fun x => (4 * x + 2) / 3)^[j] (16 * s + 14).
  The leftover is every s > 149.
-/

namespace OMA.R_oeis_a085068_R2_H3_R1

private abbrev g (x : ℕ) : ℕ := (4 * x + 2) / 3

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : g^[m] a = b) (h2 : g^[n] b = c) :
    g^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem hit_0 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 0 + 14) := ⟨5, by change 3 ∣ g^[5] 14; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 14 = 47) (by decide : g^[1] 47 = 63))]; norm_num⟩
private theorem hit_2 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 2 + 14) := ⟨3, by change 3 ∣ g^[3] 46; rw [(by decide : g^[3] 46 = 111)]; norm_num⟩
private theorem hit_3 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 3 + 14) := ⟨2, by change 3 ∣ g^[2] 62; rw [(by decide : g^[2] 62 = 111)]; norm_num⟩
private theorem hit_5 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 5 + 14) := ⟨1, by change 3 ∣ g^[1] 94; rw [(by decide : g^[1] 94 = 126)]; norm_num⟩
private theorem hit_6 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 6 + 14) := ⟨1, by change 3 ∣ g^[1] 110; rw [(by decide : g^[1] 110 = 147)]; norm_num⟩
private theorem hit_8 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 8 + 14) := ⟨3, by change 3 ∣ g^[3] 142; rw [(by decide : g^[3] 142 = 339)]; norm_num⟩
private theorem hit_9 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 9 + 14) := ⟨2, by change 3 ∣ g^[2] 158; rw [(by decide : g^[2] 158 = 282)]; norm_num⟩
private theorem hit_11 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 11 + 14) := ⟨2, by change 3 ∣ g^[2] 190; rw [(by decide : g^[2] 190 = 339)]; norm_num⟩
private theorem hit_12 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 12 + 14) := ⟨4, by change 3 ∣ g^[4] 206; rw [(by decide : g^[4] 206 = 654)]; norm_num⟩
private theorem hit_14 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 14 + 14) := ⟨1, by change 3 ∣ g^[1] 238; rw [(by decide : g^[1] 238 = 318)]; norm_num⟩
private theorem hit_15 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 15 + 14) := ⟨1, by change 3 ∣ g^[1] 254; rw [(by decide : g^[1] 254 = 339)]; norm_num⟩
private theorem hit_17 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 17 + 14) := ⟨2, by change 3 ∣ g^[2] 286; rw [(by decide : g^[2] 286 = 510)]; norm_num⟩
private theorem hit_18 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 18 + 14) := ⟨5, by change 3 ∣ g^[5] 302; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 302 = 958) (by decide : g^[1] 958 = 1278))]; norm_num⟩
private theorem hit_20 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 20 + 14) := ⟨4, by change 3 ∣ g^[4] 334; rw [(by decide : g^[4] 334 = 1059)]; norm_num⟩
private theorem hit_21 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 21 + 14) := ⟨3, by change 3 ∣ g^[3] 350; rw [(by decide : g^[3] 350 = 831)]; norm_num⟩
private theorem hit_23 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 23 + 14) := ⟨1, by change 3 ∣ g^[1] 382; rw [(by decide : g^[1] 382 = 510)]; norm_num⟩
private theorem hit_24 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 24 + 14) := ⟨1, by change 3 ∣ g^[1] 398; rw [(by decide : g^[1] 398 = 531)]; norm_num⟩
private theorem hit_26 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 26 + 14) := ⟨5, by change 3 ∣ g^[5] 430; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 430 = 1363) (by decide : g^[1] 1363 = 1818))]; norm_num⟩
private theorem hit_27 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 27 + 14) := ⟨3, by change 3 ∣ g^[3] 446; rw [(by decide : g^[3] 446 = 1059)]; norm_num⟩
private theorem hit_29 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 29 + 14) := ⟨5, by change 3 ∣ g^[5] 478; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 478 = 1514) (by decide : g^[1] 1514 = 2019))]; norm_num⟩
private theorem hit_30 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 30 + 14) := ⟨2, by change 3 ∣ g^[2] 494; rw [(by decide : g^[2] 494 = 879)]; norm_num⟩
private theorem hit_32 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 32 + 14) := ⟨1, by change 3 ∣ g^[1] 526; rw [(by decide : g^[1] 526 = 702)]; norm_num⟩
private theorem hit_33 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 33 + 14) := ⟨1, by change 3 ∣ g^[1] 542; rw [(by decide : g^[1] 542 = 723)]; norm_num⟩
private theorem hit_35 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 35 + 14) := ⟨4, by change 3 ∣ g^[4] 574; rw [(by decide : g^[4] 574 = 1818)]; norm_num⟩
private theorem hit_36 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 36 + 14) := ⟨2, by change 3 ∣ g^[2] 590; rw [(by decide : g^[2] 590 = 1050)]; norm_num⟩
private theorem hit_38 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 38 + 14) := ⟨2, by change 3 ∣ g^[2] 622; rw [(by decide : g^[2] 622 = 1107)]; norm_num⟩
private theorem hit_39 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 39 + 14) := ⟨4, by change 3 ∣ g^[4] 638; rw [(by decide : g^[4] 638 = 2019)]; norm_num⟩
private theorem hit_41 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 41 + 14) := ⟨1, by change 3 ∣ g^[1] 670; rw [(by decide : g^[1] 670 = 894)]; norm_num⟩
private theorem hit_42 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 42 + 14) := ⟨1, by change 3 ∣ g^[1] 686; rw [(by decide : g^[1] 686 = 915)]; norm_num⟩
private theorem hit_44 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 44 + 14) := ⟨2, by change 3 ∣ g^[2] 718; rw [(by decide : g^[2] 718 = 1278)]; norm_num⟩
private theorem hit_45 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 45 + 14) := ⟨6, by change 3 ∣ g^[6] 734; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 734 = 2323) (by decide : g^[2] 2323 = 4131))]; norm_num⟩
private theorem hit_47 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 47 + 14) := ⟨3, by change 3 ∣ g^[3] 766; rw [(by decide : g^[3] 766 = 1818)]; norm_num⟩
private theorem hit_48 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 48 + 14) := ⟨11, by change 3 ∣ g^[11] 782; rw [(iter_trans (k := 11) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 782 = 2474) (by decide : g^[4] 2474 = 7822)) (by decide : g^[3] 7822 = 18543))]; norm_num⟩
private theorem hit_50 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 50 + 14) := ⟨1, by change 3 ∣ g^[1] 814; rw [(by decide : g^[1] 814 = 1086)]; norm_num⟩
private theorem hit_51 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 51 + 14) := ⟨1, by change 3 ∣ g^[1] 830; rw [(by decide : g^[1] 830 = 1107)]; norm_num⟩
private theorem hit_53 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 53 + 14) := ⟨3, by change 3 ∣ g^[3] 862; rw [(by decide : g^[3] 862 = 2046)]; norm_num⟩
private theorem hit_54 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 54 + 14) := ⟨4, by change 3 ∣ g^[4] 878; rw [(by decide : g^[4] 878 = 2778)]; norm_num⟩
private theorem hit_56 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 56 + 14) := ⟨8, by change 3 ∣ g^[8] 910; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 910 = 2879) (by decide : g^[4] 2879 = 9102))]; norm_num⟩
private theorem hit_57 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 57 + 14) := ⟨2, by change 3 ∣ g^[2] 926; rw [(by decide : g^[2] 926 = 1647)]; norm_num⟩
private theorem hit_59 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 59 + 14) := ⟨1, by change 3 ∣ g^[1] 958; rw [(by decide : g^[1] 958 = 1278)]; norm_num⟩
private theorem hit_60 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 60 + 14) := ⟨1, by change 3 ∣ g^[1] 974; rw [(by decide : g^[1] 974 = 1299)]; norm_num⟩
private theorem hit_62 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 62 + 14) := ⟨4, by change 3 ∣ g^[4] 1006; rw [(by decide : g^[4] 1006 = 3183)]; norm_num⟩
private theorem hit_63 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 63 + 14) := ⟨2, by change 3 ∣ g^[2] 1022; rw [(by decide : g^[2] 1022 = 1818)]; norm_num⟩
private theorem hit_65 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 65 + 14) := ⟨2, by change 3 ∣ g^[2] 1054; rw [(by decide : g^[2] 1054 = 1875)]; norm_num⟩
private theorem hit_66 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 66 + 14) := ⟨3, by change 3 ∣ g^[3] 1070; rw [(by decide : g^[3] 1070 = 2538)]; norm_num⟩
private theorem hit_68 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 68 + 14) := ⟨1, by change 3 ∣ g^[1] 1102; rw [(by decide : g^[1] 1102 = 1470)]; norm_num⟩
private theorem hit_69 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 69 + 14) := ⟨1, by change 3 ∣ g^[1] 1118; rw [(by decide : g^[1] 1118 = 1491)]; norm_num⟩
private theorem hit_71 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 71 + 14) := ⟨2, by change 3 ∣ g^[2] 1150; rw [(by decide : g^[2] 1150 = 2046)]; norm_num⟩
private theorem hit_72 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 72 + 14) := ⟨3, by change 3 ∣ g^[3] 1166; rw [(by decide : g^[3] 1166 = 2766)]; norm_num⟩
private theorem hit_74 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 74 + 14) := ⟨8, by change 3 ∣ g^[8] 1198; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 1198 = 3790) (by decide : g^[4] 3790 = 11982))]; norm_num⟩
private theorem hit_75 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 75 + 14) := ⟨7, by change 3 ∣ g^[7] 1214; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1214 = 3839) (by decide : g^[3] 3839 = 9102))]; norm_num⟩
private theorem hit_77 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 77 + 14) := ⟨1, by change 3 ∣ g^[1] 1246; rw [(by decide : g^[1] 1246 = 1662)]; norm_num⟩
private theorem hit_78 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 78 + 14) := ⟨1, by change 3 ∣ g^[1] 1262; rw [(by decide : g^[1] 1262 = 1683)]; norm_num⟩
private theorem hit_80 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 80 + 14) := ⟨8, by change 3 ∣ g^[8] 1294; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 1294 = 4094) (by decide : g^[4] 4094 = 12942))]; norm_num⟩
private theorem hit_81 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 81 + 14) := ⟨4, by change 3 ∣ g^[4] 1310; rw [(by decide : g^[4] 1310 = 4143)]; norm_num⟩
private theorem hit_83 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 83 + 14) := ⟨3, by change 3 ∣ g^[3] 1342; rw [(by decide : g^[3] 1342 = 3183)]; norm_num⟩
private theorem hit_84 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 84 + 14) := ⟨2, by change 3 ∣ g^[2] 1358; rw [(by decide : g^[2] 1358 = 2415)]; norm_num⟩
private theorem hit_86 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 86 + 14) := ⟨1, by change 3 ∣ g^[1] 1390; rw [(by decide : g^[1] 1390 = 1854)]; norm_num⟩
private theorem hit_87 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 87 + 14) := ⟨1, by change 3 ∣ g^[1] 1406; rw [(by decide : g^[1] 1406 = 1875)]; norm_num⟩
private theorem hit_89 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 89 + 14) := ⟨3, by change 3 ∣ g^[3] 1438; rw [(by decide : g^[3] 1438 = 3411)]; norm_num⟩
private theorem hit_90 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 90 + 14) := ⟨2, by change 3 ∣ g^[2] 1454; rw [(by decide : g^[2] 1454 = 2586)]; norm_num⟩
private theorem hit_92 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 92 + 14) := ⟨2, by change 3 ∣ g^[2] 1486; rw [(by decide : g^[2] 1486 = 2643)]; norm_num⟩
private theorem hit_93 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 93 + 14) := ⟨7, by change 3 ∣ g^[7] 1502; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1502 = 4750) (by decide : g^[3] 4750 = 11262))]; norm_num⟩
private theorem hit_95 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 95 + 14) := ⟨1, by change 3 ∣ g^[1] 1534; rw [(by decide : g^[1] 1534 = 2046)]; norm_num⟩
private theorem hit_96 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 96 + 14) := ⟨1, by change 3 ∣ g^[1] 1550; rw [(by decide : g^[1] 1550 = 2067)]; norm_num⟩
private theorem hit_98 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 98 + 14) := ⟨2, by change 3 ∣ g^[2] 1582; rw [(by decide : g^[2] 1582 = 2814)]; norm_num⟩
private theorem hit_99 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 99 + 14) := ⟨7, by change 3 ∣ g^[7] 1598; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1598 = 5054) (by decide : g^[3] 5054 = 11982))]; norm_num⟩
private theorem hit_101 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 101 + 14) := ⟨7, by change 3 ∣ g^[7] 1630; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1630 = 5155) (by decide : g^[3] 5155 = 12222))]; norm_num⟩
private theorem hit_102 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 102 + 14) := ⟨3, by change 3 ∣ g^[3] 1646; rw [(by decide : g^[3] 1646 = 3903)]; norm_num⟩
private theorem hit_104 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 104 + 14) := ⟨1, by change 3 ∣ g^[1] 1678; rw [(by decide : g^[1] 1678 = 2238)]; norm_num⟩
private theorem hit_105 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 105 + 14) := ⟨1, by change 3 ∣ g^[1] 1694; rw [(by decide : g^[1] 1694 = 2259)]; norm_num⟩
private theorem hit_107 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 107 + 14) := ⟨7, by change 3 ∣ g^[7] 1726; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1726 = 5459) (by decide : g^[3] 5459 = 12942))]; norm_num⟩
private theorem hit_108 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 108 + 14) := ⟨3, by change 3 ∣ g^[3] 1742; rw [(by decide : g^[3] 1742 = 4131)]; norm_num⟩
private theorem hit_110 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 110 + 14) := ⟨4, by change 3 ∣ g^[4] 1774; rw [(by decide : g^[4] 1774 = 5610)]; norm_num⟩
private theorem hit_111 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 111 + 14) := ⟨2, by change 3 ∣ g^[2] 1790; rw [(by decide : g^[2] 1790 = 3183)]; norm_num⟩
private theorem hit_113 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 113 + 14) := ⟨1, by change 3 ∣ g^[1] 1822; rw [(by decide : g^[1] 1822 = 2430)]; norm_num⟩
private theorem hit_114 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 114 + 14) := ⟨1, by change 3 ∣ g^[1] 1838; rw [(by decide : g^[1] 1838 = 2451)]; norm_num⟩
private theorem hit_116 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 116 + 14) := ⟨6, by change 3 ∣ g^[6] 1870; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1870 = 5914) (by decide : g^[2] 5914 = 10515))]; norm_num⟩
private theorem hit_117 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 117 + 14) := ⟨2, by change 3 ∣ g^[2] 1886; rw [(by decide : g^[2] 1886 = 3354)]; norm_num⟩
private theorem hit_119 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 119 + 14) := ⟨2, by change 3 ∣ g^[2] 1918; rw [(by decide : g^[2] 1918 = 3411)]; norm_num⟩
private theorem hit_120 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 120 + 14) := ⟨5, by change 3 ∣ g^[5] 1934; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 1934 = 6115) (by decide : g^[1] 6115 = 8154))]; norm_num⟩
private theorem hit_122 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 122 + 14) := ⟨1, by change 3 ∣ g^[1] 1966; rw [(by decide : g^[1] 1966 = 2622)]; norm_num⟩
private theorem hit_123 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 123 + 14) := ⟨1, by change 3 ∣ g^[1] 1982; rw [(by decide : g^[1] 1982 = 2643)]; norm_num⟩
private theorem hit_125 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 125 + 14) := ⟨2, by change 3 ∣ g^[2] 2014; rw [(by decide : g^[2] 2014 = 3582)]; norm_num⟩
private theorem hit_126 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 126 + 14) := ⟨5, by change 3 ∣ g^[5] 2030; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 2030 = 6419) (by decide : g^[1] 6419 = 8559))]; norm_num⟩
private theorem hit_128 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 128 + 14) := ⟨3, by change 3 ∣ g^[3] 2062; rw [(by decide : g^[3] 2062 = 4890)]; norm_num⟩
private theorem hit_129 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 129 + 14) := ⟨4, by change 3 ∣ g^[4] 2078; rw [(by decide : g^[4] 2078 = 6570)]; norm_num⟩
private theorem hit_131 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 131 + 14) := ⟨1, by change 3 ∣ g^[1] 2110; rw [(by decide : g^[1] 2110 = 2814)]; norm_num⟩
private theorem hit_132 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 132 + 14) := ⟨1, by change 3 ∣ g^[1] 2126; rw [(by decide : g^[1] 2126 = 2835)]; norm_num⟩
private theorem hit_134 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 134 + 14) := ⟨3, by change 3 ∣ g^[3] 2158; rw [(by decide : g^[3] 2158 = 5118)]; norm_num⟩
private theorem hit_135 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 135 + 14) := ⟨6, by change 3 ∣ g^[6] 2174; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 2174 = 6874) (by decide : g^[2] 6874 = 12222))]; norm_num⟩
private theorem hit_137 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 137 + 14) := ⟨4, by change 3 ∣ g^[4] 2206; rw [(by decide : g^[4] 2206 = 6975)]; norm_num⟩
private theorem hit_138 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 138 + 14) := ⟨2, by change 3 ∣ g^[2] 2222; rw [(by decide : g^[2] 2222 = 3951)]; norm_num⟩
private theorem hit_140 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 140 + 14) := ⟨1, by change 3 ∣ g^[1] 2254; rw [(by decide : g^[1] 2254 = 3006)]; norm_num⟩
private theorem hit_141 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 141 + 14) := ⟨1, by change 3 ∣ g^[1] 2270; rw [(by decide : g^[1] 2270 = 3027)]; norm_num⟩
private theorem hit_143 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 143 + 14) := ⟨6, by change 3 ∣ g^[6] 2302; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 2302 = 7279) (by decide : g^[2] 7279 = 12942))]; norm_num⟩
private theorem hit_144 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 144 + 14) := ⟨2, by change 3 ∣ g^[2] 2318; rw [(by decide : g^[2] 2318 = 4122)]; norm_num⟩
private theorem hit_146 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 146 + 14) := ⟨2, by change 3 ∣ g^[2] 2350; rw [(by decide : g^[2] 2350 = 4179)]; norm_num⟩
private theorem hit_147 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 147 + 14) := ⟨3, by change 3 ∣ g^[3] 2366; rw [(by decide : g^[3] 2366 = 5610)]; norm_num⟩
private theorem hit_149 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 149 + 14) := ⟨1, by change 3 ∣ g^[1] 2398; rw [(by decide : g^[1] 2398 = 3198)]; norm_num⟩

private theorem hit_block_0_24 (s : ℕ) (hlo : 0 ≤ s) (hhi : s ≤ 24) (hmod : s % 3 ≠ 1) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 14) := by
  interval_cases s
  · exact hit_0
  · omega
  · exact hit_2
  · exact hit_3
  · omega
  · exact hit_5
  · exact hit_6
  · omega
  · exact hit_8
  · exact hit_9
  · omega
  · exact hit_11
  · exact hit_12
  · omega
  · exact hit_14
  · exact hit_15
  · omega
  · exact hit_17
  · exact hit_18
  · omega
  · exact hit_20
  · exact hit_21
  · omega
  · exact hit_23
  · exact hit_24
private theorem hit_block_25_49 (s : ℕ) (hlo : 25 ≤ s) (hhi : s ≤ 49) (hmod : s % 3 ≠ 1) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 14) := by
  interval_cases s
  · omega
  · exact hit_26
  · exact hit_27
  · omega
  · exact hit_29
  · exact hit_30
  · omega
  · exact hit_32
  · exact hit_33
  · omega
  · exact hit_35
  · exact hit_36
  · omega
  · exact hit_38
  · exact hit_39
  · omega
  · exact hit_41
  · exact hit_42
  · omega
  · exact hit_44
  · exact hit_45
  · omega
  · exact hit_47
  · exact hit_48
  · omega
private theorem hit_block_50_74 (s : ℕ) (hlo : 50 ≤ s) (hhi : s ≤ 74) (hmod : s % 3 ≠ 1) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 14) := by
  interval_cases s
  · exact hit_50
  · exact hit_51
  · omega
  · exact hit_53
  · exact hit_54
  · omega
  · exact hit_56
  · exact hit_57
  · omega
  · exact hit_59
  · exact hit_60
  · omega
  · exact hit_62
  · exact hit_63
  · omega
  · exact hit_65
  · exact hit_66
  · omega
  · exact hit_68
  · exact hit_69
  · omega
  · exact hit_71
  · exact hit_72
  · omega
  · exact hit_74
private theorem hit_block_75_99 (s : ℕ) (hlo : 75 ≤ s) (hhi : s ≤ 99) (hmod : s % 3 ≠ 1) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 14) := by
  interval_cases s
  · exact hit_75
  · omega
  · exact hit_77
  · exact hit_78
  · omega
  · exact hit_80
  · exact hit_81
  · omega
  · exact hit_83
  · exact hit_84
  · omega
  · exact hit_86
  · exact hit_87
  · omega
  · exact hit_89
  · exact hit_90
  · omega
  · exact hit_92
  · exact hit_93
  · omega
  · exact hit_95
  · exact hit_96
  · omega
  · exact hit_98
  · exact hit_99
private theorem hit_block_100_124 (s : ℕ) (hlo : 100 ≤ s) (hhi : s ≤ 124) (hmod : s % 3 ≠ 1) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 14) := by
  interval_cases s
  · omega
  · exact hit_101
  · exact hit_102
  · omega
  · exact hit_104
  · exact hit_105
  · omega
  · exact hit_107
  · exact hit_108
  · omega
  · exact hit_110
  · exact hit_111
  · omega
  · exact hit_113
  · exact hit_114
  · omega
  · exact hit_116
  · exact hit_117
  · omega
  · exact hit_119
  · exact hit_120
  · omega
  · exact hit_122
  · exact hit_123
  · omega
private theorem hit_block_125_149 (s : ℕ) (hlo : 125 ≤ s) (hhi : s ≤ 149) (hmod : s % 3 ≠ 1) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 14) := by
  interval_cases s
  · exact hit_125
  · exact hit_126
  · omega
  · exact hit_128
  · exact hit_129
  · omega
  · exact hit_131
  · exact hit_132
  · omega
  · exact hit_134
  · exact hit_135
  · omega
  · exact hit_137
  · exact hit_138
  · omega
  · exact hit_140
  · exact hit_141
  · omega
  · exact hit_143
  · exact hit_144
  · omega
  · exact hit_146
  · exact hit_147
  · omega
  · exact hit_149

private theorem hit_of_le (s : ℕ) (hs : s ≤ 149) (hmod : s % 3 ≠ 1) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 14) := by
  rcases Nat.lt_or_ge s 25 with h25 | h25
  · exact hit_block_0_24 s (Nat.zero_le s) (Nat.lt_succ_iff.mp h25) hmod
  rcases Nat.lt_or_ge s 50 with h50 | h50
  · exact hit_block_25_49 s h25 (Nat.lt_succ_iff.mp h50) hmod
  rcases Nat.lt_or_ge s 75 with h75 | h75
  · exact hit_block_50_74 s h50 (Nat.lt_succ_iff.mp h75) hmod
  rcases Nat.lt_or_ge s 100 with h100 | h100
  · exact hit_block_75_99 s h75 (Nat.lt_succ_iff.mp h100) hmod
  rcases Nat.lt_or_ge s 125 with h125 | h125
  · exact hit_block_100_124 s h100 (Nat.lt_succ_iff.mp h125) hmod
  exact hit_block_125_149 s h125 hs hmod

def H1 : Prop := ∀ s : ℕ, s ≤ 149 → s % 3 ≠ 1 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 14)

def H2 : Prop := ∀ s : ℕ, 149 < s → s % 3 ≠ 1 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 14)

theorem H1_holds : H1 := by
  intro s hs hmod
  exact hit_of_le s hs hmod

theorem main : H1 → H2 → OMA.R_oeis_a085068_R2.H3 := by
  intro h1 h2 s hmod
  rcases Nat.lt_or_ge 149 s with h | h
  · exact h2 s h hmod
  · exact h1 s h hmod

end OMA.R_oeis_a085068_R2_H3_R1
