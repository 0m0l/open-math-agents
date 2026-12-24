import OMAReductions.R_oeis_a085068_R2
import Mathlib

/-!
  Threshold split for H4 of oeis-a085068.R2 at s = 149.
  For every s ≤ 149 with s % 3 ≠ 0 (100 cases), we exhibit an explicit
  j with 3 ∣ (fun x => (4 * x + 2) / 3)^[j] (16 * s + 15).
  The leftover is every s > 149.
-/

namespace OMA.R_oeis_a085068_R2_H4_R1

private abbrev g (x : ℕ) : ℕ := (4 * x + 2) / 3

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : g^[m] a = b) (h2 : g^[n] b = c) :
    g^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem hit_1 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 1 + 15) := ⟨1, by change 3 ∣ g^[1] 31; rw [(by decide : g^[1] 31 = 42)]; norm_num⟩
private theorem hit_2 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 2 + 15) := ⟨1, by change 3 ∣ g^[1] 47; rw [(by decide : g^[1] 47 = 63)]; norm_num⟩
private theorem hit_4 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 4 + 15) := ⟨5, by change 3 ∣ g^[5] 79; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 79 = 254) (by decide : g^[1] 254 = 339))]; norm_num⟩
private theorem hit_5 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 5 + 15) := ⟨4, by change 3 ∣ g^[4] 95; rw [(by decide : g^[4] 95 = 303)]; norm_num⟩
private theorem hit_7 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 7 + 15) := ⟨3, by change 3 ∣ g^[3] 127; rw [(by decide : g^[3] 127 = 303)]; norm_num⟩
private theorem hit_8 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 8 + 15) := ⟨2, by change 3 ∣ g^[2] 143; rw [(by decide : g^[2] 143 = 255)]; norm_num⟩
private theorem hit_10 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 10 + 15) := ⟨1, by change 3 ∣ g^[1] 175; rw [(by decide : g^[1] 175 = 234)]; norm_num⟩
private theorem hit_11 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 11 + 15) := ⟨1, by change 3 ∣ g^[1] 191; rw [(by decide : g^[1] 191 = 255)]; norm_num⟩
private theorem hit_13 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 13 + 15) := ⟨3, by change 3 ∣ g^[3] 223; rw [(by decide : g^[3] 223 = 531)]; norm_num⟩
private theorem hit_14 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 14 + 15) := ⟨2, by change 3 ∣ g^[2] 239; rw [(by decide : g^[2] 239 = 426)]; norm_num⟩
private theorem hit_16 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 16 + 15) := ⟨2, by change 3 ∣ g^[2] 271; rw [(by decide : g^[2] 271 = 483)]; norm_num⟩
private theorem hit_17 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 17 + 15) := ⟨12, by change 3 ∣ g^[12] 287; rw [(iter_trans (k := 12) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 287 = 910) (by decide : g^[4] 910 = 2879)) (by decide : g^[4] 2879 = 9102))]; norm_num⟩
private theorem hit_19 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 19 + 15) := ⟨1, by change 3 ∣ g^[1] 319; rw [(by decide : g^[1] 319 = 426)]; norm_num⟩
private theorem hit_20 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 20 + 15) := ⟨1, by change 3 ∣ g^[1] 335; rw [(by decide : g^[1] 335 = 447)]; norm_num⟩
private theorem hit_22 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 22 + 15) := ⟨2, by change 3 ∣ g^[2] 367; rw [(by decide : g^[2] 367 = 654)]; norm_num⟩
private theorem hit_23 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 23 + 15) := ⟨11, by change 3 ∣ g^[11] 383; rw [(iter_trans (k := 11) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 383 = 1214) (by decide : g^[4] 1214 = 3839)) (by decide : g^[3] 3839 = 9102))]; norm_num⟩
private theorem hit_25 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 25 + 15) := ⟨10, by change 3 ∣ g^[10] 415; rw [(iter_trans (k := 10) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 415 = 1315) (by decide : g^[4] 1315 = 4159)) (by decide : g^[2] 4159 = 7395))]; norm_num⟩
private theorem hit_26 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 26 + 15) := ⟨3, by change 3 ∣ g^[3] 431; rw [(by decide : g^[3] 431 = 1023)]; norm_num⟩
private theorem hit_28 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 28 + 15) := ⟨1, by change 3 ∣ g^[1] 463; rw [(by decide : g^[1] 463 = 618)]; norm_num⟩
private theorem hit_29 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 29 + 15) := ⟨1, by change 3 ∣ g^[1] 479; rw [(by decide : g^[1] 479 = 639)]; norm_num⟩
private theorem hit_31 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 31 + 15) := ⟨10, by change 3 ∣ g^[10] 511; rw [(iter_trans (k := 10) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 511 = 1619) (by decide : g^[4] 1619 = 5119)) (by decide : g^[2] 5119 = 9102))]; norm_num⟩
private theorem hit_32 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 32 + 15) := ⟨3, by change 3 ∣ g^[3] 527; rw [(by decide : g^[3] 527 = 1251)]; norm_num⟩
private theorem hit_34 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 34 + 15) := ⟨4, by change 3 ∣ g^[4] 559; rw [(by decide : g^[4] 559 = 1770)]; norm_num⟩
private theorem hit_35 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 35 + 15) := ⟨2, by change 3 ∣ g^[2] 575; rw [(by decide : g^[2] 575 = 1023)]; norm_num⟩
private theorem hit_37 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 37 + 15) := ⟨1, by change 3 ∣ g^[1] 607; rw [(by decide : g^[1] 607 = 810)]; norm_num⟩
private theorem hit_38 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 38 + 15) := ⟨1, by change 3 ∣ g^[1] 623; rw [(by decide : g^[1] 623 = 831)]; norm_num⟩
private theorem hit_40 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 40 + 15) := ⟨5, by change 3 ∣ g^[5] 655; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 655 = 2074) (by decide : g^[1] 2074 = 2766))]; norm_num⟩
private theorem hit_41 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 41 + 15) := ⟨2, by change 3 ∣ g^[2] 671; rw [(by decide : g^[2] 671 = 1194)]; norm_num⟩
private theorem hit_43 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 43 + 15) := ⟨2, by change 3 ∣ g^[2] 703; rw [(by decide : g^[2] 703 = 1251)]; norm_num⟩
private theorem hit_44 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 44 + 15) := ⟨8, by change 3 ∣ g^[8] 719; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 719 = 2275) (by decide : g^[4] 2275 = 7194))]; norm_num⟩
private theorem hit_46 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 46 + 15) := ⟨1, by change 3 ∣ g^[1] 751; rw [(by decide : g^[1] 751 = 1002)]; norm_num⟩
private theorem hit_47 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 47 + 15) := ⟨1, by change 3 ∣ g^[1] 767; rw [(by decide : g^[1] 767 = 1023)]; norm_num⟩
private theorem hit_49 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 49 + 15) := ⟨2, by change 3 ∣ g^[2] 799; rw [(by decide : g^[2] 799 = 1422)]; norm_num⟩
private theorem hit_50 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 50 + 15) := ⟨8, by change 3 ∣ g^[8] 815; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 815 = 2579) (by decide : g^[4] 2579 = 8154))]; norm_num⟩
private theorem hit_52 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 52 + 15) := ⟨3, by change 3 ∣ g^[3] 847; rw [(by decide : g^[3] 847 = 2010)]; norm_num⟩
private theorem hit_53 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 53 + 15) := ⟨4, by change 3 ∣ g^[4] 863; rw [(by decide : g^[4] 863 = 2730)]; norm_num⟩
private theorem hit_55 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 55 + 15) := ⟨1, by change 3 ∣ g^[1] 895; rw [(by decide : g^[1] 895 = 1194)]; norm_num⟩
private theorem hit_56 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 56 + 15) := ⟨1, by change 3 ∣ g^[1] 911; rw [(by decide : g^[1] 911 = 1215)]; norm_num⟩
private theorem hit_58 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 58 + 15) := ⟨3, by change 3 ∣ g^[3] 943; rw [(by decide : g^[3] 943 = 2238)]; norm_num⟩
private theorem hit_59 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 59 + 15) := ⟨7, by change 3 ∣ g^[7] 959; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 959 = 3034) (by decide : g^[3] 3034 = 7194))]; norm_num⟩
private theorem hit_61 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 61 + 15) := ⟨4, by change 3 ∣ g^[4] 991; rw [(by decide : g^[4] 991 = 3135)]; norm_num⟩
private theorem hit_62 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 62 + 15) := ⟨2, by change 3 ∣ g^[2] 1007; rw [(by decide : g^[2] 1007 = 1791)]; norm_num⟩
private theorem hit_64 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 64 + 15) := ⟨1, by change 3 ∣ g^[1] 1039; rw [(by decide : g^[1] 1039 = 1386)]; norm_num⟩
private theorem hit_65 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 65 + 15) := ⟨1, by change 3 ∣ g^[1] 1055; rw [(by decide : g^[1] 1055 = 1407)]; norm_num⟩
private theorem hit_67 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 67 + 15) := ⟨7, by change 3 ∣ g^[7] 1087; rw [(iter_trans (k := 7) rfl (by decide : g^[4] 1087 = 3439) (by decide : g^[3] 3439 = 8154))]; norm_num⟩
private theorem hit_68 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 68 + 15) := ⟨2, by change 3 ∣ g^[2] 1103; rw [(by decide : g^[2] 1103 = 1962)]; norm_num⟩
private theorem hit_70 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 70 + 15) := ⟨2, by change 3 ∣ g^[2] 1135; rw [(by decide : g^[2] 1135 = 2019)]; norm_num⟩
private theorem hit_71 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 71 + 15) := ⟨3, by change 3 ∣ g^[3] 1151; rw [(by decide : g^[3] 1151 = 2730)]; norm_num⟩
private theorem hit_73 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 73 + 15) := ⟨1, by change 3 ∣ g^[1] 1183; rw [(by decide : g^[1] 1183 = 1578)]; norm_num⟩
private theorem hit_74 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 74 + 15) := ⟨1, by change 3 ∣ g^[1] 1199; rw [(by decide : g^[1] 1199 = 1599)]; norm_num⟩
private theorem hit_76 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 76 + 15) := ⟨2, by change 3 ∣ g^[2] 1231; rw [(by decide : g^[2] 1231 = 2190)]; norm_num⟩
private theorem hit_77 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 77 + 15) := ⟨3, by change 3 ∣ g^[3] 1247; rw [(by decide : g^[3] 1247 = 2958)]; norm_num⟩
private theorem hit_79 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 79 + 15) := ⟨6, by change 3 ∣ g^[6] 1279; rw [(iter_trans (k := 6) rfl (by decide : g^[4] 1279 = 4046) (by decide : g^[2] 4046 = 7194))]; norm_num⟩
private theorem hit_80 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 80 + 15) := ⟨4, by change 3 ∣ g^[4] 1295; rw [(by decide : g^[4] 1295 = 4095)]; norm_num⟩
private theorem hit_82 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 82 + 15) := ⟨1, by change 3 ∣ g^[1] 1327; rw [(by decide : g^[1] 1327 = 1770)]; norm_num⟩
private theorem hit_83 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 83 + 15) := ⟨1, by change 3 ∣ g^[1] 1343; rw [(by decide : g^[1] 1343 = 1791)]; norm_num⟩
private theorem hit_85 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 85 + 15) := ⟨4, by change 3 ∣ g^[4] 1375; rw [(by decide : g^[4] 1375 = 4350)]; norm_num⟩
private theorem hit_86 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 86 + 15) := ⟨9, by change 3 ∣ g^[9] 1391; rw [(iter_trans (k := 9) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 1391 = 4399) (by decide : g^[4] 4399 = 13907)) (by decide : g^[1] 13907 = 18543))]; norm_num⟩
private theorem hit_88 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 88 + 15) := ⟨3, by change 3 ∣ g^[3] 1423; rw [(by decide : g^[3] 1423 = 3375)]; norm_num⟩
private theorem hit_89 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 89 + 15) := ⟨2, by change 3 ∣ g^[2] 1439; rw [(by decide : g^[2] 1439 = 2559)]; norm_num⟩
private theorem hit_91 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 91 + 15) := ⟨1, by change 3 ∣ g^[1] 1471; rw [(by decide : g^[1] 1471 = 1962)]; norm_num⟩
private theorem hit_92 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 92 + 15) := ⟨1, by change 3 ∣ g^[1] 1487; rw [(by decide : g^[1] 1487 = 1983)]; norm_num⟩
private theorem hit_94 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 94 + 15) := ⟨3, by change 3 ∣ g^[3] 1519; rw [(by decide : g^[3] 1519 = 3603)]; norm_num⟩
private theorem hit_95 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 95 + 15) := ⟨2, by change 3 ∣ g^[2] 1535; rw [(by decide : g^[2] 1535 = 2730)]; norm_num⟩
private theorem hit_97 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 97 + 15) := ⟨2, by change 3 ∣ g^[2] 1567; rw [(by decide : g^[2] 1567 = 2787)]; norm_num⟩
private theorem hit_98 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 98 + 15) := ⟨5, by change 3 ∣ g^[5] 1583; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 1583 = 5006) (by decide : g^[1] 5006 = 6675))]; norm_num⟩
private theorem hit_100 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 100 + 15) := ⟨1, by change 3 ∣ g^[1] 1615; rw [(by decide : g^[1] 1615 = 2154)]; norm_num⟩
private theorem hit_101 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 101 + 15) := ⟨1, by change 3 ∣ g^[1] 1631; rw [(by decide : g^[1] 1631 = 2175)]; norm_num⟩
private theorem hit_103 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 103 + 15) := ⟨2, by change 3 ∣ g^[2] 1663; rw [(by decide : g^[2] 1663 = 2958)]; norm_num⟩
private theorem hit_104 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 104 + 15) := ⟨4, by change 3 ∣ g^[4] 1679; rw [(by decide : g^[4] 1679 = 5310)]; norm_num⟩
private theorem hit_106 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 106 + 15) := ⟨5, by change 3 ∣ g^[5] 1711; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 1711 = 5411) (by decide : g^[1] 5411 = 7215))]; norm_num⟩
private theorem hit_107 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 107 + 15) := ⟨3, by change 3 ∣ g^[3] 1727; rw [(by decide : g^[3] 1727 = 4095)]; norm_num⟩
private theorem hit_109 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 109 + 15) := ⟨1, by change 3 ∣ g^[1] 1759; rw [(by decide : g^[1] 1759 = 2346)]; norm_num⟩
private theorem hit_110 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 110 + 15) := ⟨1, by change 3 ∣ g^[1] 1775; rw [(by decide : g^[1] 1775 = 2367)]; norm_num⟩
private theorem hit_112 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 112 + 15) := ⟨4, by change 3 ∣ g^[4] 1807; rw [(by decide : g^[4] 1807 = 5715)]; norm_num⟩
private theorem hit_113 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 113 + 15) := ⟨3, by change 3 ∣ g^[3] 1823; rw [(by decide : g^[3] 1823 = 4323)]; norm_num⟩
private theorem hit_115 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 115 + 15) := ⟨8, by change 3 ∣ g^[8] 1855; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 1855 = 5866) (by decide : g^[4] 5866 = 18543))]; norm_num⟩
private theorem hit_116 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 116 + 15) := ⟨2, by change 3 ∣ g^[2] 1871; rw [(by decide : g^[2] 1871 = 3327)]; norm_num⟩
private theorem hit_118 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 118 + 15) := ⟨1, by change 3 ∣ g^[1] 1903; rw [(by decide : g^[1] 1903 = 2538)]; norm_num⟩
private theorem hit_119 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 119 + 15) := ⟨1, by change 3 ∣ g^[1] 1919; rw [(by decide : g^[1] 1919 = 2559)]; norm_num⟩
private theorem hit_121 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 121 + 15) := ⟨8, by change 3 ∣ g^[8] 1951; rw [(iter_trans (k := 8) rfl (by decide : g^[4] 1951 = 6170) (by decide : g^[4] 6170 = 19503))]; norm_num⟩
private theorem hit_122 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 122 + 15) := ⟨2, by change 3 ∣ g^[2] 1967; rw [(by decide : g^[2] 1967 = 3498)]; norm_num⟩
private theorem hit_124 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 124 + 15) := ⟨2, by change 3 ∣ g^[2] 1999; rw [(by decide : g^[2] 1999 = 3555)]; norm_num⟩
private theorem hit_125 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 125 + 15) := ⟨10, by change 3 ∣ g^[10] 2015; rw [(iter_trans (k := 10) rfl (iter_trans (k := 8) rfl (by decide : g^[4] 2015 = 6371) (by decide : g^[4] 6371 = 20138)) (by decide : g^[2] 20138 = 35802))]; norm_num⟩
private theorem hit_127 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 127 + 15) := ⟨1, by change 3 ∣ g^[1] 2047; rw [(by decide : g^[1] 2047 = 2730)]; norm_num⟩
private theorem hit_128 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 128 + 15) := ⟨1, by change 3 ∣ g^[1] 2063; rw [(by decide : g^[1] 2063 = 2751)]; norm_num⟩
private theorem hit_130 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 130 + 15) := ⟨2, by change 3 ∣ g^[2] 2095; rw [(by decide : g^[2] 2095 = 3726)]; norm_num⟩
private theorem hit_131 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 131 + 15) := ⟨4, by change 3 ∣ g^[4] 2111; rw [(by decide : g^[4] 2111 = 6675)]; norm_num⟩
private theorem hit_133 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 133 + 15) := ⟨3, by change 3 ∣ g^[3] 2143; rw [(by decide : g^[3] 2143 = 5082)]; norm_num⟩
private theorem hit_134 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 134 + 15) := ⟨5, by change 3 ∣ g^[5] 2159; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 2159 = 6826) (by decide : g^[1] 6826 = 9102))]; norm_num⟩
private theorem hit_136 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 136 + 15) := ⟨1, by change 3 ∣ g^[1] 2191; rw [(by decide : g^[1] 2191 = 2922)]; norm_num⟩
private theorem hit_137 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 137 + 15) := ⟨1, by change 3 ∣ g^[1] 2207; rw [(by decide : g^[1] 2207 = 2943)]; norm_num⟩
private theorem hit_139 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 139 + 15) := ⟨3, by change 3 ∣ g^[3] 2239; rw [(by decide : g^[3] 2239 = 5310)]; norm_num⟩
private theorem hit_140 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 140 + 15) := ⟨5, by change 3 ∣ g^[5] 2255; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 2255 = 7130) (by decide : g^[1] 7130 = 9507))]; norm_num⟩
private theorem hit_142 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 142 + 15) := ⟨5, by change 3 ∣ g^[5] 2287; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 2287 = 7231) (by decide : g^[1] 7231 = 9642))]; norm_num⟩
private theorem hit_143 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 143 + 15) := ⟨2, by change 3 ∣ g^[2] 2303; rw [(by decide : g^[2] 2303 = 4095)]; norm_num⟩
private theorem hit_145 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 145 + 15) := ⟨1, by change 3 ∣ g^[1] 2335; rw [(by decide : g^[1] 2335 = 3114)]; norm_num⟩
private theorem hit_146 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 146 + 15) := ⟨1, by change 3 ∣ g^[1] 2351; rw [(by decide : g^[1] 2351 = 3135)]; norm_num⟩
private theorem hit_148 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 148 + 15) := ⟨5, by change 3 ∣ g^[5] 2383; rw [(iter_trans (k := 5) rfl (by decide : g^[4] 2383 = 7535) (by decide : g^[1] 7535 = 10047))]; norm_num⟩
private theorem hit_149 : ∃ j : ℕ, 3 ∣ g^[j] (16 * 149 + 15) := ⟨2, by change 3 ∣ g^[2] 2399; rw [(by decide : g^[2] 2399 = 4266)]; norm_num⟩

private theorem hit_block_0_24 (s : ℕ) (hlo : 0 ≤ s) (hhi : s ≤ 24) (hmod : s % 3 ≠ 0) :
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 15) := by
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
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 15) := by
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
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 15) := by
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
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 15) := by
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
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 15) := by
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
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 15) := by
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
    ∃ j : ℕ, 3 ∣ g^[j] (16 * s + 15) := by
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

def H1 : Prop := ∀ s : ℕ, s ≤ 149 → s % 3 ≠ 0 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 15)

def H2 : Prop := ∀ s : ℕ, 149 < s → s % 3 ≠ 0 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 15)

theorem H1_holds : H1 := by
  intro s hs hmod
  exact hit_of_le s hs hmod

theorem main : H1 → H2 → OMA.R_oeis_a085068_R2.H4 := by
  intro h1 h2 s hmod
  rcases Nat.lt_or_ge 149 s with h | h
  · exact h2 s h hmod
  · exact h1 s h hmod

end OMA.R_oeis_a085068_R2_H4_R1
