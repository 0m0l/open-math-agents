import OMAReductions.R_oeis_a085068_R2
import Mathlib

/-!
  Threshold split for H2 of oeis-a085068.R2 at s = 149.
  For every s ≤ 149 with s % 3 ≠ 2 (100 cases), we exhibit an explicit
  j with 3 ∣ (fun x => (4 * x + 2) / 3)^[j] (16 * s + 10).
  The leftover is every s > 149.
-/

namespace OMA.R_oeis_a085068_R2_H2_R1

private abbrev g (x : ℕ) : ℕ := (4 * x + 2) / 3

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : g^[m] a = b) (h2 : g^[n] b = c) :
    g^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem hit_0 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 0 + 10) := ⟨6, by change 3 ∣ g^[6] 10; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 10 = 35) (by decide : g^[2] 35 = 63))]; norm_num⟩
private theorem hit_1 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 1 + 10) := ⟨3, by change 3 ∣ g^[3] 26; rw [(by decide : g^[3] 26 = 63)]; norm_num⟩
private theorem hit_3 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 3 + 10) := ⟨1, by change 3 ∣ g^[1] 58; rw [(by decide : g^[1] 58 = 78)]; norm_num⟩
private theorem hit_4 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 4 + 10) := ⟨1, by change 3 ∣ g^[1] 74; rw [(by decide : g^[1] 74 = 99)]; norm_num⟩
private theorem hit_6 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 6 + 10) := ⟨4, by change 3 ∣ g^[4] 106; rw [(by decide : g^[4] 106 = 339)]; norm_num⟩
private theorem hit_7 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 7 + 10) := ⟨3, by change 3 ∣ g^[3] 122; rw [(by decide : g^[3] 122 = 291)]; norm_num⟩
private theorem hit_9 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 9 + 10) := ⟨5, by change 3 ∣ g^[5] 154; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 154 = 490) (by decide : g^[1] 490 = 654))]; norm_num⟩
private theorem hit_10 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 10 + 10) := ⟨2, by change 3 ∣ g^[2] 170; rw [(by decide : g^[2] 170 = 303)]; norm_num⟩
private theorem hit_12 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 12 + 10) := ⟨1, by change 3 ∣ g^[1] 202; rw [(by decide : g^[1] 202 = 270)]; norm_num⟩
private theorem hit_13 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 13 + 10) := ⟨1, by change 3 ∣ g^[1] 218; rw [(by decide : g^[1] 218 = 291)]; norm_num⟩
private theorem hit_15 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 15 + 10) := ⟨5, by change 3 ∣ g^[5] 250; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 250 = 794) (by decide : g^[1] 794 = 1059))]; norm_num⟩
private theorem hit_16 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 16 + 10) := ⟨2, by change 3 ∣ g^[2] 266; rw [(by decide : g^[2] 266 = 474)]; norm_num⟩
private theorem hit_18 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 18 + 10) := ⟨2, by change 3 ∣ g^[2] 298; rw [(by decide : g^[2] 298 = 531)]; norm_num⟩
private theorem hit_19 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 19 + 10) := ⟨6, by change 3 ∣ g^[6] 314; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 314 = 995) (by decide : g^[2] 995 = 1770))]; norm_num⟩
private theorem hit_21 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 21 + 10) := ⟨1, by change 3 ∣ g^[1] 346; rw [(by decide : g^[1] 346 = 462)]; norm_num⟩
private theorem hit_22 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 22 + 10) := ⟨1, by change 3 ∣ g^[1] 362; rw [(by decide : g^[1] 362 = 483)]; norm_num⟩
private theorem hit_24 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 24 + 10) := ⟨2, by change 3 ∣ g^[2] 394; rw [(by decide : g^[2] 394 = 702)]; norm_num⟩
private theorem hit_25 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 25 + 10) := ⟨4, by change 3 ∣ g^[4] 410; rw [(by decide : g^[4] 410 = 1299)]; norm_num⟩
private theorem hit_27 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 27 + 10) := ⟨3, by change 3 ∣ g^[3] 442; rw [(by decide : g^[3] 442 = 1050)]; norm_num⟩
private theorem hit_28 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 28 + 10) := ⟨10, by change 3 ∣ g^[10] 458; rw [(iter_trans (k := 10) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 458 = 1450) (by decide : g^[4] 1450 = 4586)) (by decide : g^[2] 4586 = 8154))]; norm_num⟩
private theorem hit_30 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 30 + 10) := ⟨1, by change 3 ∣ g^[1] 490; rw [(by decide : g^[1] 490 = 654)]; norm_num⟩
private theorem hit_31 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 31 + 10) := ⟨1, by change 3 ∣ g^[1] 506; rw [(by decide : g^[1] 506 = 675)]; norm_num⟩
private theorem hit_33 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 33 + 10) := ⟨3, by change 3 ∣ g^[3] 538; rw [(by decide : g^[3] 538 = 1278)]; norm_num⟩
private theorem hit_34 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 34 + 10) := ⟨9, by change 3 ∣ g^[9] 554; rw [(iter_trans (k := 9) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 554 = 1754) (by decide : g^[4] 1754 = 5546)) (by decide : g^[1] 5546 = 7395))]; norm_num⟩
private theorem hit_36 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 36 + 10) := ⟨12, by change 3 ∣ g^[12] 586; rw [(iter_trans (k := 12) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 586 = 1855) (by decide : g^[4] 1855 = 5866)) (by decide : g^[4] 5866 = 18543))]; norm_num⟩
private theorem hit_37 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 37 + 10) := ⟨2, by change 3 ∣ g^[2] 602; rw [(by decide : g^[2] 602 = 1071)]; norm_num⟩
private theorem hit_39 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 39 + 10) := ⟨1, by change 3 ∣ g^[1] 634; rw [(by decide : g^[1] 634 = 846)]; norm_num⟩
private theorem hit_40 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 40 + 10) := ⟨1, by change 3 ∣ g^[1] 650; rw [(by decide : g^[1] 650 = 867)]; norm_num⟩
private theorem hit_42 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 42 + 10) := ⟨9, by change 3 ∣ g^[9] 682; rw [(iter_trans (k := 9) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 682 = 2159) (by decide : g^[4] 2159 = 6826)) (by decide : g^[1] 6826 = 9102))]; norm_num⟩
private theorem hit_43 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 43 + 10) := ⟨2, by change 3 ∣ g^[2] 698; rw [(by decide : g^[2] 698 = 1242)]; norm_num⟩
private theorem hit_45 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 45 + 10) := ⟨2, by change 3 ∣ g^[2] 730; rw [(by decide : g^[2] 730 = 1299)]; norm_num⟩
private theorem hit_46 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 46 + 10) := ⟨3, by change 3 ∣ g^[3] 746; rw [(by decide : g^[3] 746 = 1770)]; norm_num⟩
private theorem hit_48 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 48 + 10) := ⟨1, by change 3 ∣ g^[1] 778; rw [(by decide : g^[1] 778 = 1038)]; norm_num⟩
private theorem hit_49 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 49 + 10) := ⟨1, by change 3 ∣ g^[1] 794; rw [(by decide : g^[1] 794 = 1059)]; norm_num⟩
private theorem hit_51 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 51 + 10) := ⟨2, by change 3 ∣ g^[2] 826; rw [(by decide : g^[2] 826 = 1470)]; norm_num⟩
private theorem hit_52 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 52 + 10) := ⟨3, by change 3 ∣ g^[3] 842; rw [(by decide : g^[3] 842 = 1998)]; norm_num⟩
private theorem hit_54 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 54 + 10) := ⟨4, by change 3 ∣ g^[4] 874; rw [(by decide : g^[4] 874 = 2766)]; norm_num⟩
private theorem hit_55 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 55 + 10) := ⟨7, by change 3 ∣ g^[7] 890; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 890 = 2815) (by decide : g^[3] 2815 = 6675))]; norm_num⟩
private theorem hit_57 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 57 + 10) := ⟨1, by change 3 ∣ g^[1] 922; rw [(by decide : g^[1] 922 = 1230)]; norm_num⟩
private theorem hit_58 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 58 + 10) := ⟨1, by change 3 ∣ g^[1] 938; rw [(by decide : g^[1] 938 = 1251)]; norm_num⟩
private theorem hit_60 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 60 + 10) := ⟨9, by change 3 ∣ g^[9] 970; rw [(iter_trans (k := 9) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 970 = 3070) (by decide : g^[4] 3070 = 9706)) (by decide : g^[1] 9706 = 12942))]; norm_num⟩
private theorem hit_61 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 61 + 10) := ⟨7, by change 3 ∣ g^[7] 986; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 986 = 3119) (by decide : g^[3] 3119 = 7395))]; norm_num⟩
private theorem hit_63 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 63 + 10) := ⟨3, by change 3 ∣ g^[3] 1018; rw [(by decide : g^[3] 1018 = 2415)]; norm_num⟩
private theorem hit_64 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 64 + 10) := ⟨2, by change 3 ∣ g^[2] 1034; rw [(by decide : g^[2] 1034 = 1839)]; norm_num⟩
private theorem hit_66 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 66 + 10) := ⟨1, by change 3 ∣ g^[1] 1066; rw [(by decide : g^[1] 1066 = 1422)]; norm_num⟩
private theorem hit_67 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 67 + 10) := ⟨1, by change 3 ∣ g^[1] 1082; rw [(by decide : g^[1] 1082 = 1443)]; norm_num⟩
private theorem hit_69 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 69 + 10) := ⟨3, by change 3 ∣ g^[3] 1114; rw [(by decide : g^[3] 1114 = 2643)]; norm_num⟩
private theorem hit_70 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 70 + 10) := ⟨2, by change 3 ∣ g^[2] 1130; rw [(by decide : g^[2] 1130 = 2010)]; norm_num⟩
private theorem hit_72 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 72 + 10) := ⟨2, by change 3 ∣ g^[2] 1162; rw [(by decide : g^[2] 1162 = 2067)]; norm_num⟩
private theorem hit_73 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 73 + 10) := ⟨4, by change 3 ∣ g^[4] 1178; rw [(by decide : g^[4] 1178 = 3726)]; norm_num⟩
private theorem hit_75 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 75 + 10) := ⟨1, by change 3 ∣ g^[1] 1210; rw [(by decide : g^[1] 1210 = 1614)]; norm_num⟩
private theorem hit_76 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 76 + 10) := ⟨1, by change 3 ∣ g^[1] 1226; rw [(by decide : g^[1] 1226 = 1635)]; norm_num⟩
private theorem hit_78 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 78 + 10) := ⟨2, by change 3 ∣ g^[2] 1258; rw [(by decide : g^[2] 1258 = 2238)]; norm_num⟩
private theorem hit_79 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 79 + 10) := ⟨7, by change 3 ∣ g^[7] 1274; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1274 = 4030) (by decide : g^[3] 4030 = 9555))]; norm_num⟩
private theorem hit_81 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 81 + 10) := ⟨4, by change 3 ∣ g^[4] 1306; rw [(by decide : g^[4] 1306 = 4131)]; norm_num⟩
private theorem hit_82 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 82 + 10) := ⟨3, by change 3 ∣ g^[3] 1322; rw [(by decide : g^[3] 1322 = 3135)]; norm_num⟩
private theorem hit_84 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 84 + 10) := ⟨1, by change 3 ∣ g^[1] 1354; rw [(by decide : g^[1] 1354 = 1806)]; norm_num⟩
private theorem hit_85 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 85 + 10) := ⟨1, by change 3 ∣ g^[1] 1370; rw [(by decide : g^[1] 1370 = 1827)]; norm_num⟩
private theorem hit_87 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 87 + 10) := ⟨7, by change 3 ∣ g^[7] 1402; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1402 = 4435) (by decide : g^[3] 4435 = 10515))]; norm_num⟩
private theorem hit_88 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 88 + 10) := ⟨3, by change 3 ∣ g^[3] 1418; rw [(by decide : g^[3] 1418 = 3363)]; norm_num⟩
private theorem hit_90 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 90 + 10) := ⟨6, by change 3 ∣ g^[6] 1450; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1450 = 4586) (by decide : g^[2] 4586 = 8154))]; norm_num⟩
private theorem hit_91 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 91 + 10) := ⟨2, by change 3 ∣ g^[2] 1466; rw [(by decide : g^[2] 1466 = 2607)]; norm_num⟩
private theorem hit_93 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 93 + 10) := ⟨1, by change 3 ∣ g^[1] 1498; rw [(by decide : g^[1] 1498 = 1998)]; norm_num⟩
private theorem hit_94 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 94 + 10) := ⟨1, by change 3 ∣ g^[1] 1514; rw [(by decide : g^[1] 1514 = 2019)]; norm_num⟩
private theorem hit_96 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 96 + 10) := ⟨4, by change 3 ∣ g^[4] 1546; rw [(by decide : g^[4] 1546 = 4890)]; norm_num⟩
private theorem hit_97 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 97 + 10) := ⟨2, by change 3 ∣ g^[2] 1562; rw [(by decide : g^[2] 1562 = 2778)]; norm_num⟩
private theorem hit_99 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 99 + 10) := ⟨2, by change 3 ∣ g^[2] 1594; rw [(by decide : g^[2] 1594 = 2835)]; norm_num⟩
private theorem hit_100 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 100 + 10) := ⟨4, by change 3 ∣ g^[4] 1610; rw [(by decide : g^[4] 1610 = 5091)]; norm_num⟩
private theorem hit_102 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 102 + 10) := ⟨1, by change 3 ∣ g^[1] 1642; rw [(by decide : g^[1] 1642 = 2190)]; norm_num⟩
private theorem hit_103 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 103 + 10) := ⟨1, by change 3 ∣ g^[1] 1658; rw [(by decide : g^[1] 1658 = 2211)]; norm_num⟩
private theorem hit_105 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 105 + 10) := ⟨2, by change 3 ∣ g^[2] 1690; rw [(by decide : g^[2] 1690 = 3006)]; norm_num⟩
private theorem hit_106 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 106 + 10) := ⟨5, by change 3 ∣ g^[5] 1706; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 1706 = 5395) (by decide : g^[1] 5395 = 7194))]; norm_num⟩
private theorem hit_108 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 108 + 10) := ⟨3, by change 3 ∣ g^[3] 1738; rw [(by decide : g^[3] 1738 = 4122)]; norm_num⟩
private theorem hit_109 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 109 + 10) := ⟨5, by change 3 ∣ g^[5] 1754; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 1754 = 5546) (by decide : g^[1] 5546 = 7395))]; norm_num⟩
private theorem hit_111 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 111 + 10) := ⟨1, by change 3 ∣ g^[1] 1786; rw [(by decide : g^[1] 1786 = 2382)]; norm_num⟩
private theorem hit_112 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 112 + 10) := ⟨1, by change 3 ∣ g^[1] 1802; rw [(by decide : g^[1] 1802 = 2403)]; norm_num⟩
private theorem hit_114 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 114 + 10) := ⟨3, by change 3 ∣ g^[3] 1834; rw [(by decide : g^[3] 1834 = 4350)]; norm_num⟩
private theorem hit_115 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 115 + 10) := ⟨4, by change 3 ∣ g^[4] 1850; rw [(by decide : g^[4] 1850 = 5850)]; norm_num⟩
private theorem hit_117 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 117 + 10) := ⟨5, by change 3 ∣ g^[5] 1882; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 1882 = 5951) (by decide : g^[1] 5951 = 7935))]; norm_num⟩
private theorem hit_118 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 118 + 10) := ⟨2, by change 3 ∣ g^[2] 1898; rw [(by decide : g^[2] 1898 = 3375)]; norm_num⟩
private theorem hit_120 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 120 + 10) := ⟨1, by change 3 ∣ g^[1] 1930; rw [(by decide : g^[1] 1930 = 2574)]; norm_num⟩
private theorem hit_121 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 121 + 10) := ⟨1, by change 3 ∣ g^[1] 1946; rw [(by decide : g^[1] 1946 = 2595)]; norm_num⟩
private theorem hit_123 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 123 + 10) := ⟨4, by change 3 ∣ g^[4] 1978; rw [(by decide : g^[4] 1978 = 6255)]; norm_num⟩
private theorem hit_124 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 124 + 10) := ⟨2, by change 3 ∣ g^[2] 1994; rw [(by decide : g^[2] 1994 = 3546)]; norm_num⟩
private theorem hit_126 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 126 + 10) := ⟨2, by change 3 ∣ g^[2] 2026; rw [(by decide : g^[2] 2026 = 3603)]; norm_num⟩
private theorem hit_127 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 127 + 10) := ⟨3, by change 3 ∣ g^[3] 2042; rw [(by decide : g^[3] 2042 = 4842)]; norm_num⟩
private theorem hit_129 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 129 + 10) := ⟨1, by change 3 ∣ g^[1] 2074; rw [(by decide : g^[1] 2074 = 2766)]; norm_num⟩
private theorem hit_130 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 130 + 10) := ⟨1, by change 3 ∣ g^[1] 2090; rw [(by decide : g^[1] 2090 = 2787)]; norm_num⟩
private theorem hit_132 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 132 + 10) := ⟨2, by change 3 ∣ g^[2] 2122; rw [(by decide : g^[2] 2122 = 3774)]; norm_num⟩
private theorem hit_133 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 133 + 10) := ⟨3, by change 3 ∣ g^[3] 2138; rw [(by decide : g^[3] 2138 = 5070)]; norm_num⟩
private theorem hit_135 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 135 + 10) := ⟨5, by change 3 ∣ g^[5] 2170; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 2170 = 6862) (by decide : g^[1] 6862 = 9150))]; norm_num⟩
private theorem hit_136 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 136 + 10) := ⟨7, by change 3 ∣ g^[7] 2186; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 2186 = 6911) (by decide : g^[3] 6911 = 16383))]; norm_num⟩
private theorem hit_138 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 138 + 10) := ⟨1, by change 3 ∣ g^[1] 2218; rw [(by decide : g^[1] 2218 = 2958)]; norm_num⟩
private theorem hit_139 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 139 + 10) := ⟨1, by change 3 ∣ g^[1] 2234; rw [(by decide : g^[1] 2234 = 2979)]; norm_num⟩
private theorem hit_141 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 141 + 10) := ⟨5, by change 3 ∣ g^[5] 2266; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 2266 = 7166) (by decide : g^[1] 7166 = 9555))]; norm_num⟩
private theorem hit_142 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 142 + 10) := ⟨4, by change 3 ∣ g^[4] 2282; rw [(by decide : g^[4] 2282 = 7215)]; norm_num⟩
private theorem hit_144 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 144 + 10) := ⟨3, by change 3 ∣ g^[3] 2314; rw [(by decide : g^[3] 2314 = 5487)]; norm_num⟩
private theorem hit_145 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 145 + 10) := ⟨2, by change 3 ∣ g^[2] 2330; rw [(by decide : g^[2] 2330 = 4143)]; norm_num⟩
private theorem hit_147 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 147 + 10) := ⟨1, by change 3 ∣ g^[1] 2362; rw [(by decide : g^[1] 2362 = 3150)]; norm_num⟩
private theorem hit_148 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 148 + 10) := ⟨1, by change 3 ∣ g^[1] 2378; rw [(by decide : g^[1] 2378 = 3171)]; norm_num⟩

private theorem hit_block_0_24 (s : ℕ) (hlo : 0 ≤ s) (hhi : s ≤ 24) (hmod : s % 3 ≠ 2) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 10) := by
  interval_cases s
  · exact hit_0
  · exact hit_1
  · omega
  · exact hit_3
  · exact hit_4
  · omega
  · exact hit_6
  · exact hit_7
  · omega
  · exact hit_9
  · exact hit_10
  · omega
  · exact hit_12
  · exact hit_13
  · omega
  · exact hit_15
  · exact hit_16
  · omega
  · exact hit_18
  · exact hit_19
  · omega
  · exact hit_21
  · exact hit_22
  · omega
  · exact hit_24
private theorem hit_block_25_49 (s : ℕ) (hlo : 25 ≤ s) (hhi : s ≤ 49) (hmod : s % 3 ≠ 2) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 10) := by
  interval_cases s
  · exact hit_25
  · omega
  · exact hit_27
  · exact hit_28
  · omega
  · exact hit_30
  · exact hit_31
  · omega
  · exact hit_33
  · exact hit_34
  · omega
  · exact hit_36
  · exact hit_37
  · omega
  · exact hit_39
  · exact hit_40
  · omega
  · exact hit_42
  · exact hit_43
  · omega
  · exact hit_45
  · exact hit_46
  · omega
  · exact hit_48
  · exact hit_49
private theorem hit_block_50_74 (s : ℕ) (hlo : 50 ≤ s) (hhi : s ≤ 74) (hmod : s % 3 ≠ 2) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 10) := by
  interval_cases s
  · omega
  · exact hit_51
  · exact hit_52
  · omega
  · exact hit_54
  · exact hit_55
  · omega
  · exact hit_57
  · exact hit_58
  · omega
  · exact hit_60
  · exact hit_61
  · omega
  · exact hit_63
  · exact hit_64
  · omega
  · exact hit_66
  · exact hit_67
  · omega
  · exact hit_69
  · exact hit_70
  · omega
  · exact hit_72
  · exact hit_73
  · omega
private theorem hit_block_75_99 (s : ℕ) (hlo : 75 ≤ s) (hhi : s ≤ 99) (hmod : s % 3 ≠ 2) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 10) := by
  interval_cases s
  · exact hit_75
  · exact hit_76
  · omega
  · exact hit_78
  · exact hit_79
  · omega
  · exact hit_81
  · exact hit_82
  · omega
  · exact hit_84
  · exact hit_85
  · omega
  · exact hit_87
  · exact hit_88
  · omega
  · exact hit_90
  · exact hit_91
  · omega
  · exact hit_93
  · exact hit_94
  · omega
  · exact hit_96
  · exact hit_97
  · omega
  · exact hit_99
private theorem hit_block_100_124 (s : ℕ) (hlo : 100 ≤ s) (hhi : s ≤ 124) (hmod : s % 3 ≠ 2) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 10) := by
  interval_cases s
  · exact hit_100
  · omega
  · exact hit_102
  · exact hit_103
  · omega
  · exact hit_105
  · exact hit_106
  · omega
  · exact hit_108
  · exact hit_109
  · omega
  · exact hit_111
  · exact hit_112
  · omega
  · exact hit_114
  · exact hit_115
  · omega
  · exact hit_117
  · exact hit_118
  · omega
  · exact hit_120
  · exact hit_121
  · omega
  · exact hit_123
  · exact hit_124
private theorem hit_block_125_149 (s : ℕ) (hlo : 125 ≤ s) (hhi : s ≤ 149) (hmod : s % 3 ≠ 2) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 10) := by
  interval_cases s
  · omega
  · exact hit_126
  · exact hit_127
  · omega
  · exact hit_129
  · exact hit_130
  · omega
  · exact hit_132
  · exact hit_133
  · omega
  · exact hit_135
  · exact hit_136
  · omega
  · exact hit_138
  · exact hit_139
  · omega
  · exact hit_141
  · exact hit_142
  · omega
  · exact hit_144
  · exact hit_145
  · omega
  · exact hit_147
  · exact hit_148
  · omega

private theorem hit_of_le (s : ℕ) (hs : s ≤ 149) (hmod : s % 3 ≠ 2) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 10) := by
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

def H1 : Prop := ∀ s : ℕ, s ≤ 149 → s % 3 ≠ 2 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 10)

def H2 : Prop := ∀ s : ℕ, 149 < s → s % 3 ≠ 2 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 10)

theorem H1_holds : H1 := by
  intro s hs hmod
  exact hit_of_le s hs hmod

theorem main : H1 → H2 → OMA.R_oeis_a085068_R2.H2 := by
  intro h1 h2 s hmod
  rcases Nat.lt_or_ge 149 s with h | h
  · exact h2 s h hmod
  · exact h1 s h hmod

end OMA.R_oeis_a085068_R2_H2_R1
