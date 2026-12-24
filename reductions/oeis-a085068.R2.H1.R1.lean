import OMAReductions.R_oeis_a085068_R2
import Mathlib

/-!
  Threshold split for H1 of oeis-a085068.R2 at s = 149.
  For every s ≤ 149 with s % 3 ≠ 0 (100 cases), we exhibit an explicit
  j with 3 ∣ (fun x => (4 * x + 2) / 3)^[j] (16 * s + 3).
  The leftover is every s > 149.
-/

namespace OMA.R_oeis_a085068_R2_H1_R1

private abbrev g (x : ℕ) : ℕ := (4 * x + 2) / 3

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : g^[m] a = b) (h2 : g^[n] b = c) :
    g^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem hit_1 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 1 + 3) := ⟨4, by change 3 ∣ g^[4] 19; rw [(by decide : g^[4] 19 = 63)]; norm_num⟩
private theorem hit_2 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 2 + 3) := ⟨2, by change 3 ∣ g^[2] 35; rw [(by decide : g^[2] 35 = 63)]; norm_num⟩
private theorem hit_4 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 4 + 3) := ⟨1, by change 3 ∣ g^[1] 67; rw [(by decide : g^[1] 67 = 90)]; norm_num⟩
private theorem hit_5 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 5 + 3) := ⟨1, by change 3 ∣ g^[1] 83; rw [(by decide : g^[1] 83 = 111)]; norm_num⟩
private theorem hit_7 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 7 + 3) := ⟨6, by change 3 ∣ g^[6] 115; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 115 = 367) (by decide : g^[2] 367 = 654))]; norm_num⟩
private theorem hit_8 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 8 + 3) := ⟨2, by change 3 ∣ g^[2] 131; rw [(by decide : g^[2] 131 = 234)]; norm_num⟩
private theorem hit_10 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 10 + 3) := ⟨2, by change 3 ∣ g^[2] 163; rw [(by decide : g^[2] 163 = 291)]; norm_num⟩
private theorem hit_11 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 11 + 3) := ⟨3, by change 3 ∣ g^[3] 179; rw [(by decide : g^[3] 179 = 426)]; norm_num⟩
private theorem hit_13 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 13 + 3) := ⟨1, by change 3 ∣ g^[1] 211; rw [(by decide : g^[1] 211 = 282)]; norm_num⟩
private theorem hit_14 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 14 + 3) := ⟨1, by change 3 ∣ g^[1] 227; rw [(by decide : g^[1] 227 = 303)]; norm_num⟩
private theorem hit_16 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 16 + 3) := ⟨2, by change 3 ∣ g^[2] 259; rw [(by decide : g^[2] 259 = 462)]; norm_num⟩
private theorem hit_17 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 17 + 3) := ⟨3, by change 3 ∣ g^[3] 275; rw [(by decide : g^[3] 275 = 654)]; norm_num⟩
private theorem hit_19 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 19 + 3) := ⟨5, by change 3 ∣ g^[5] 307; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 307 = 974) (by decide : g^[1] 974 = 1299))]; norm_num⟩
private theorem hit_20 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 20 + 3) := ⟨4, by change 3 ∣ g^[4] 323; rw [(by decide : g^[4] 323 = 1023)]; norm_num⟩
private theorem hit_22 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 22 + 3) := ⟨1, by change 3 ∣ g^[1] 355; rw [(by decide : g^[1] 355 = 474)]; norm_num⟩
private theorem hit_23 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 23 + 3) := ⟨1, by change 3 ∣ g^[1] 371; rw [(by decide : g^[1] 371 = 495)]; norm_num⟩
private theorem hit_25 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 25 + 3) := ⟨4, by change 3 ∣ g^[4] 403; rw [(by decide : g^[4] 403 = 1278)]; norm_num⟩
private theorem hit_26 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 26 + 3) := ⟨5, by change 3 ∣ g^[5] 419; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 419 = 1327) (by decide : g^[1] 1327 = 1770))]; norm_num⟩
private theorem hit_28 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 28 + 3) := ⟨3, by change 3 ∣ g^[3] 451; rw [(by decide : g^[3] 451 = 1071)]; norm_num⟩
private theorem hit_29 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 29 + 3) := ⟨2, by change 3 ∣ g^[2] 467; rw [(by decide : g^[2] 467 = 831)]; norm_num⟩
private theorem hit_31 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 31 + 3) := ⟨1, by change 3 ∣ g^[1] 499; rw [(by decide : g^[1] 499 = 666)]; norm_num⟩
private theorem hit_32 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 32 + 3) := ⟨1, by change 3 ∣ g^[1] 515; rw [(by decide : g^[1] 515 = 687)]; norm_num⟩
private theorem hit_34 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 34 + 3) := ⟨3, by change 3 ∣ g^[3] 547; rw [(by decide : g^[3] 547 = 1299)]; norm_num⟩
private theorem hit_35 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 35 + 3) := ⟨2, by change 3 ∣ g^[2] 563; rw [(by decide : g^[2] 563 = 1002)]; norm_num⟩
private theorem hit_37 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 37 + 3) := ⟨2, by change 3 ∣ g^[2] 595; rw [(by decide : g^[2] 595 = 1059)]; norm_num⟩
private theorem hit_38 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 38 + 3) := ⟨9, by change 3 ∣ g^[9] 611; rw [(iter_trans (k := 9) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 611 = 1934) (by decide : g^[4] 1934 = 6115)) (by decide : g^[1] 6115 = 8154))]; norm_num⟩
private theorem hit_40 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 40 + 3) := ⟨1, by change 3 ∣ g^[1] 643; rw [(by decide : g^[1] 643 = 858)]; norm_num⟩
private theorem hit_41 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 41 + 3) := ⟨1, by change 3 ∣ g^[1] 659; rw [(by decide : g^[1] 659 = 879)]; norm_num⟩
private theorem hit_43 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 43 + 3) := ⟨2, by change 3 ∣ g^[2] 691; rw [(by decide : g^[2] 691 = 1230)]; norm_num⟩
private theorem hit_44 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 44 + 3) := ⟨4, by change 3 ∣ g^[4] 707; rw [(by decide : g^[4] 707 = 2238)]; norm_num⟩
private theorem hit_46 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 46 + 3) := ⟨8, by change 3 ∣ g^[8] 739; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 739 = 2339) (by decide : g^[4] 2339 = 7395))]; norm_num⟩
private theorem hit_47 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 47 + 3) := ⟨3, by change 3 ∣ g^[3] 755; rw [(by decide : g^[3] 755 = 1791)]; norm_num⟩
private theorem hit_49 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 49 + 3) := ⟨1, by change 3 ∣ g^[1] 787; rw [(by decide : g^[1] 787 = 1050)]; norm_num⟩
private theorem hit_50 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 50 + 3) := ⟨1, by change 3 ∣ g^[1] 803; rw [(by decide : g^[1] 803 = 1071)]; norm_num⟩
private theorem hit_52 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 52 + 3) := ⟨4, by change 3 ∣ g^[4] 835; rw [(by decide : g^[4] 835 = 2643)]; norm_num⟩
private theorem hit_53 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 53 + 3) := ⟨3, by change 3 ∣ g^[3] 851; rw [(by decide : g^[3] 851 = 2019)]; norm_num⟩
private theorem hit_55 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 55 + 3) := ⟨5, by change 3 ∣ g^[5] 883; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 883 = 2794) (by decide : g^[1] 2794 = 3726))]; norm_num⟩
private theorem hit_56 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 56 + 3) := ⟨2, by change 3 ∣ g^[2] 899; rw [(by decide : g^[2] 899 = 1599)]; norm_num⟩
private theorem hit_58 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 58 + 3) := ⟨1, by change 3 ∣ g^[1] 931; rw [(by decide : g^[1] 931 = 1242)]; norm_num⟩
private theorem hit_59 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 59 + 3) := ⟨1, by change 3 ∣ g^[1] 947; rw [(by decide : g^[1] 947 = 1263)]; norm_num⟩
private theorem hit_61 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 61 + 3) := ⟨5, by change 3 ∣ g^[5] 979; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 979 = 3098) (by decide : g^[1] 3098 = 4131))]; norm_num⟩
private theorem hit_62 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 62 + 3) := ⟨2, by change 3 ∣ g^[2] 995; rw [(by decide : g^[2] 995 = 1770)]; norm_num⟩
private theorem hit_64 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 64 + 3) := ⟨2, by change 3 ∣ g^[2] 1027; rw [(by decide : g^[2] 1027 = 1827)]; norm_num⟩
private theorem hit_65 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 65 + 3) := ⟨10, by change 3 ∣ g^[10] 1043; rw [(iter_trans (k := 10) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 1043 = 3299) (by decide : g^[4] 3299 = 10430)) (by decide : g^[2] 10430 = 18543))]; norm_num⟩
private theorem hit_67 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 67 + 3) := ⟨1, by change 3 ∣ g^[1] 1075; rw [(by decide : g^[1] 1075 = 1434)]; norm_num⟩
private theorem hit_68 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 68 + 3) := ⟨1, by change 3 ∣ g^[1] 1091; rw [(by decide : g^[1] 1091 = 1455)]; norm_num⟩
private theorem hit_70 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 70 + 3) := ⟨2, by change 3 ∣ g^[2] 1123; rw [(by decide : g^[2] 1123 = 1998)]; norm_num⟩
private theorem hit_71 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 71 + 3) := ⟨4, by change 3 ∣ g^[4] 1139; rw [(by decide : g^[4] 1139 = 3603)]; norm_num⟩
private theorem hit_73 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 73 + 3) := ⟨3, by change 3 ∣ g^[3] 1171; rw [(by decide : g^[3] 1171 = 2778)]; norm_num⟩
private theorem hit_74 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 74 + 3) := ⟨6, by change 3 ∣ g^[6] 1187; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1187 = 3754) (by decide : g^[2] 3754 = 6675))]; norm_num⟩
private theorem hit_76 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 76 + 3) := ⟨1, by change 3 ∣ g^[1] 1219; rw [(by decide : g^[1] 1219 = 1626)]; norm_num⟩
private theorem hit_77 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 77 + 3) := ⟨1, by change 3 ∣ g^[1] 1235; rw [(by decide : g^[1] 1235 = 1647)]; norm_num⟩
private theorem hit_79 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 79 + 3) := ⟨3, by change 3 ∣ g^[3] 1267; rw [(by decide : g^[3] 1267 = 3006)]; norm_num⟩
private theorem hit_80 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 80 + 3) := ⟨6, by change 3 ∣ g^[6] 1283; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1283 = 4058) (by decide : g^[2] 4058 = 7215))]; norm_num⟩
private theorem hit_82 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 82 + 3) := ⟨6, by change 3 ∣ g^[6] 1315; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1315 = 4159) (by decide : g^[2] 4159 = 7395))]; norm_num⟩
private theorem hit_83 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 83 + 3) := ⟨2, by change 3 ∣ g^[2] 1331; rw [(by decide : g^[2] 1331 = 2367)]; norm_num⟩
private theorem hit_85 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 85 + 3) := ⟨1, by change 3 ∣ g^[1] 1363; rw [(by decide : g^[1] 1363 = 1818)]; norm_num⟩
private theorem hit_86 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 86 + 3) := ⟨1, by change 3 ∣ g^[1] 1379; rw [(by decide : g^[1] 1379 = 1839)]; norm_num⟩
private theorem hit_88 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 88 + 3) := ⟨6, by change 3 ∣ g^[6] 1411; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1411 = 4463) (by decide : g^[2] 4463 = 7935))]; norm_num⟩
private theorem hit_89 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 89 + 3) := ⟨2, by change 3 ∣ g^[2] 1427; rw [(by decide : g^[2] 1427 = 2538)]; norm_num⟩
private theorem hit_91 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 91 + 3) := ⟨2, by change 3 ∣ g^[2] 1459; rw [(by decide : g^[2] 1459 = 2595)]; norm_num⟩
private theorem hit_92 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 92 + 3) := ⟨3, by change 3 ∣ g^[3] 1475; rw [(by decide : g^[3] 1475 = 3498)]; norm_num⟩
private theorem hit_94 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 94 + 3) := ⟨1, by change 3 ∣ g^[1] 1507; rw [(by decide : g^[1] 1507 = 2010)]; norm_num⟩
private theorem hit_95 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 95 + 3) := ⟨1, by change 3 ∣ g^[1] 1523; rw [(by decide : g^[1] 1523 = 2031)]; norm_num⟩
private theorem hit_97 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 97 + 3) := ⟨2, by change 3 ∣ g^[2] 1555; rw [(by decide : g^[2] 1555 = 2766)]; norm_num⟩
private theorem hit_98 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 98 + 3) := ⟨3, by change 3 ∣ g^[3] 1571; rw [(by decide : g^[3] 1571 = 3726)]; norm_num⟩
private theorem hit_100 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 100 + 3) := ⟨4, by change 3 ∣ g^[4] 1603; rw [(by decide : g^[4] 1603 = 5070)]; norm_num⟩
private theorem hit_101 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 101 + 3) := ⟨6, by change 3 ∣ g^[6] 1619; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1619 = 5119) (by decide : g^[2] 5119 = 9102))]; norm_num⟩
private theorem hit_103 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 103 + 3) := ⟨1, by change 3 ∣ g^[1] 1651; rw [(by decide : g^[1] 1651 = 2202)]; norm_num⟩
private theorem hit_104 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 104 + 3) := ⟨1, by change 3 ∣ g^[1] 1667; rw [(by decide : g^[1] 1667 = 2223)]; norm_num⟩
private theorem hit_106 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 106 + 3) := ⟨6, by change 3 ∣ g^[6] 1699; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1699 = 5374) (by decide : g^[2] 5374 = 9555))]; norm_num⟩
private theorem hit_107 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 107 + 3) := ⟨6, by change 3 ∣ g^[6] 1715; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1715 = 5423) (by decide : g^[2] 5423 = 9642))]; norm_num⟩
private theorem hit_109 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 109 + 3) := ⟨3, by change 3 ∣ g^[3] 1747; rw [(by decide : g^[3] 1747 = 4143)]; norm_num⟩
private theorem hit_110 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 110 + 3) := ⟨2, by change 3 ∣ g^[2] 1763; rw [(by decide : g^[2] 1763 = 3135)]; norm_num⟩
private theorem hit_112 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 112 + 3) := ⟨1, by change 3 ∣ g^[1] 1795; rw [(by decide : g^[1] 1795 = 2394)]; norm_num⟩
private theorem hit_113 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 113 + 3) := ⟨1, by change 3 ∣ g^[1] 1811; rw [(by decide : g^[1] 1811 = 2415)]; norm_num⟩
private theorem hit_115 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 115 + 3) := ⟨3, by change 3 ∣ g^[3] 1843; rw [(by decide : g^[3] 1843 = 4371)]; norm_num⟩
private theorem hit_116 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 116 + 3) := ⟨2, by change 3 ∣ g^[2] 1859; rw [(by decide : g^[2] 1859 = 3306)]; norm_num⟩
private theorem hit_118 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 118 + 3) := ⟨2, by change 3 ∣ g^[2] 1891; rw [(by decide : g^[2] 1891 = 3363)]; norm_num⟩
private theorem hit_119 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 119 + 3) := ⟨4, by change 3 ∣ g^[4] 1907; rw [(by decide : g^[4] 1907 = 6030)]; norm_num⟩
private theorem hit_121 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 121 + 3) := ⟨1, by change 3 ∣ g^[1] 1939; rw [(by decide : g^[1] 1939 = 2586)]; norm_num⟩
private theorem hit_122 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 122 + 3) := ⟨1, by change 3 ∣ g^[1] 1955; rw [(by decide : g^[1] 1955 = 2607)]; norm_num⟩
private theorem hit_124 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 124 + 3) := ⟨2, by change 3 ∣ g^[2] 1987; rw [(by decide : g^[2] 1987 = 3534)]; norm_num⟩
private theorem hit_125 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 125 + 3) := ⟨6, by change 3 ∣ g^[6] 2003; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 2003 = 6334) (by decide : g^[2] 6334 = 11262))]; norm_num⟩
private theorem hit_127 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 127 + 3) := ⟨4, by change 3 ∣ g^[4] 2035; rw [(by decide : g^[4] 2035 = 6435)]; norm_num⟩
private theorem hit_128 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 128 + 3) := ⟨3, by change 3 ∣ g^[3] 2051; rw [(by decide : g^[3] 2051 = 4863)]; norm_num⟩
private theorem hit_130 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 130 + 3) := ⟨1, by change 3 ∣ g^[1] 2083; rw [(by decide : g^[1] 2083 = 2778)]; norm_num⟩
private theorem hit_131 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 131 + 3) := ⟨1, by change 3 ∣ g^[1] 2099; rw [(by decide : g^[1] 2099 = 2799)]; norm_num⟩
private theorem hit_133 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 133 + 3) := ⟨6, by change 3 ∣ g^[6] 2131; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 2131 = 6739) (by decide : g^[2] 6739 = 11982))]; norm_num⟩
private theorem hit_134 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 134 + 3) := ⟨3, by change 3 ∣ g^[3] 2147; rw [(by decide : g^[3] 2147 = 5091)]; norm_num⟩
private theorem hit_136 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 136 + 3) := ⟨12, by change 3 ∣ g^[12] 2179; rw [(iter_trans (k := 12) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 2179 = 6890) (by decide : g^[4] 6890 = 21779)) (by decide : g^[4] 21779 = 68835))]; norm_num⟩
private theorem hit_137 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 137 + 3) := ⟨2, by change 3 ∣ g^[2] 2195; rw [(by decide : g^[2] 2195 = 3903)]; norm_num⟩
private theorem hit_139 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 139 + 3) := ⟨1, by change 3 ∣ g^[1] 2227; rw [(by decide : g^[1] 2227 = 2970)]; norm_num⟩
private theorem hit_140 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 140 + 3) := ⟨1, by change 3 ∣ g^[1] 2243; rw [(by decide : g^[1] 2243 = 2991)]; norm_num⟩
private theorem hit_142 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 142 + 3) := ⟨4, by change 3 ∣ g^[4] 2275; rw [(by decide : g^[4] 2275 = 7194)]; norm_num⟩
private theorem hit_143 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 143 + 3) := ⟨2, by change 3 ∣ g^[2] 2291; rw [(by decide : g^[2] 2291 = 4074)]; norm_num⟩
private theorem hit_145 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 145 + 3) := ⟨2, by change 3 ∣ g^[2] 2323; rw [(by decide : g^[2] 2323 = 4131)]; norm_num⟩
private theorem hit_146 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 146 + 3) := ⟨4, by change 3 ∣ g^[4] 2339; rw [(by decide : g^[4] 2339 = 7395)]; norm_num⟩
private theorem hit_148 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 148 + 3) := ⟨1, by change 3 ∣ g^[1] 2371; rw [(by decide : g^[1] 2371 = 3162)]; norm_num⟩
private theorem hit_149 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 149 + 3) := ⟨1, by change 3 ∣ g^[1] 2387; rw [(by decide : g^[1] 2387 = 3183)]; norm_num⟩

private theorem hit_block_0_24 (s : ℕ) (hlo : 0 ≤ s) (hhi : s ≤ 24) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 3) := by
  interval_cases s
  · omega
  · exact hit_1
  · exact hit_2
  · omega
  · exact hit_4
  · exact hit_5
  · omega
  · exact hit_7
  · exact hit_8
  · omega
  · exact hit_10
  · exact hit_11
  · omega
  · exact hit_13
  · exact hit_14
  · omega
  · exact hit_16
  · exact hit_17
  · omega
  · exact hit_19
  · exact hit_20
  · omega
  · exact hit_22
  · exact hit_23
  · omega
private theorem hit_block_25_49 (s : ℕ) (hlo : 25 ≤ s) (hhi : s ≤ 49) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 3) := by
  interval_cases s
  · exact hit_25
  · exact hit_26
  · omega
  · exact hit_28
  · exact hit_29
  · omega
  · exact hit_31
  · exact hit_32
  · omega
  · exact hit_34
  · exact hit_35
  · omega
  · exact hit_37
  · exact hit_38
  · omega
  · exact hit_40
  · exact hit_41
  · omega
  · exact hit_43
  · exact hit_44
  · omega
  · exact hit_46
  · exact hit_47
  · omega
  · exact hit_49
private theorem hit_block_50_74 (s : ℕ) (hlo : 50 ≤ s) (hhi : s ≤ 74) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 3) := by
  interval_cases s
  · exact hit_50
  · omega
  · exact hit_52
  · exact hit_53
  · omega
  · exact hit_55
  · exact hit_56
  · omega
  · exact hit_58
  · exact hit_59
  · omega
  · exact hit_61
  · exact hit_62
  · omega
  · exact hit_64
  · exact hit_65
  · omega
  · exact hit_67
  · exact hit_68
  · omega
  · exact hit_70
  · exact hit_71
  · omega
  · exact hit_73
  · exact hit_74
private theorem hit_block_75_99 (s : ℕ) (hlo : 75 ≤ s) (hhi : s ≤ 99) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 3) := by
  interval_cases s
  · omega
  · exact hit_76
  · exact hit_77
  · omega
  · exact hit_79
  · exact hit_80
  · omega
  · exact hit_82
  · exact hit_83
  · omega
  · exact hit_85
  · exact hit_86
  · omega
  · exact hit_88
  · exact hit_89
  · omega
  · exact hit_91
  · exact hit_92
  · omega
  · exact hit_94
  · exact hit_95
  · omega
  · exact hit_97
  · exact hit_98
  · omega
private theorem hit_block_100_124 (s : ℕ) (hlo : 100 ≤ s) (hhi : s ≤ 124) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 3) := by
  interval_cases s
  · exact hit_100
  · exact hit_101
  · omega
  · exact hit_103
  · exact hit_104
  · omega
  · exact hit_106
  · exact hit_107
  · omega
  · exact hit_109
  · exact hit_110
  · omega
  · exact hit_112
  · exact hit_113
  · omega
  · exact hit_115
  · exact hit_116
  · omega
  · exact hit_118
  · exact hit_119
  · omega
  · exact hit_121
  · exact hit_122
  · omega
  · exact hit_124
private theorem hit_block_125_149 (s : ℕ) (hlo : 125 ≤ s) (hhi : s ≤ 149) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 3) := by
  interval_cases s
  · exact hit_125
  · omega
  · exact hit_127
  · exact hit_128
  · omega
  · exact hit_130
  · exact hit_131
  · omega
  · exact hit_133
  · exact hit_134
  · omega
  · exact hit_136
  · exact hit_137
  · omega
  · exact hit_139
  · exact hit_140
  · omega
  · exact hit_142
  · exact hit_143
  · omega
  · exact hit_145
  · exact hit_146
  · omega
  · exact hit_148
  · exact hit_149

private theorem hit_of_le (s : ℕ) (hs : s ≤ 149) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 3) := by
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

def H1 : Prop := ∀ s : ℕ, s ≤ 149 → s % 3 ≠ 0 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 3)

def H2 : Prop := ∀ s : ℕ, 149 < s → s % 3 ≠ 0 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 3)

theorem H1_holds : H1 := by
  intro s hs hmod
  exact hit_of_le s hs hmod

theorem main : H1 → H2 → OMA.R_oeis_a085068_R2.H1 := by
  intro h1 h2 s hmod
  rcases Nat.lt_or_ge 149 s with h | h
  · exact h2 s h hmod
  · exact h1 s h hmod

end OMA.R_oeis_a085068_R2_H1_R1
