import OMAReductions.R_oeis_a257497_R1

open OMA.S_oeis_a257497

private def pent (z : ℤ) : ℤ := z * (3 * z - 1) / 2

private theorem abs_le_pent (z : ℤ) : |z| ≤ pent z := by
  unfold pent
  apply (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2)).2
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
    by_cases hz : z = 0
    · simp [hz]
    · have hp : 1 ≤ z := by omega
      nlinarith [mul_nonneg h (show 0 ≤ z - 1 by omega)]
  · rw [abs_of_neg h]
    nlinarith [sq_nonneg z]

private theorem representationsFinite (n : ℕ) :
    {t : ℕ × ℤ | P n t.1 t.2}.Finite := by
  apply ((Set.finite_Icc (a := (0 : ℕ)) (b := n)).prod
    (Set.finite_Icc (a := -(n : ℤ)) (b := (n : ℤ)))).subset
  rintro ⟨m, z⟩ ⟨_, _, he⟩
  change (m : ℤ) + pent z = n at he
  have hp := abs_le_pent z
  have hn := abs_nonneg z
  have hm : (m : ℤ) ≤ n := by omega
  have hz : |z| ≤ (n : ℤ) := by omega
  exact ⟨⟨Nat.zero_le _, by exact_mod_cast hm⟩, abs_le.mp hz⟩

private def twinValues : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 8
  | 7 => 11
  | 8 => 12
  | 9 => 15
  | 10 => 16
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 25
  | 15 => 26
  | 16 => 30
  | 17 => 31
  | 18 => 34
  | 19 => 38
  | 20 => 46
  | 21 => 48
  | 22 => 51
  | 23 => 58
  | 24 => 63
  | 25 => 66
  | 26 => 68
  | 27 => 71
  | 28 => 73
  | 29 => 90
  | 30 => 91
  | 31 => 92
  | 32 => 95
  | 33 => 98
  | 34 => 113
  | 35 => 114
  | 36 => 116
  | 37 => 118
  | 38 => 121
  | 39 => 128
  | 40 => 136
  | 41 => 142
  | 42 => 143
  | 43 => 144
  | 44 => 146
  | 45 => 158
  | 46 => 161
  | 47 => 164
  | 48 => 165
  | 49 => 178
  | 50 => 180
  | 51 => 185
  | 52 => 188
  | 53 => 191
  | 54 => 198
  | 55 => 208
  | 56 => 214
  | 57 => 216
  | 58 => 222
  | 59 => 225
  | 60 => 231
  | 61 => 232
  | 62 => 234
  | 63 => 236
  | 64 => 238
  | 65 => 248
  | 66 => 252
  | 67 => 256
  | 68 => 260
  | 69 => 264
  | 70 => 283
  | 71 => 288
  | 72 => 295
  | 73 => 298
  | 74 => 301
  | 75 => 303
  | 76 => 310
  | 77 => 311
  | 78 => 330
  | 79 => 333
  | 80 => 346
  | 81 => 352
  | 82 => 361
  | 83 => 362
  | 84 => 366
  | 85 => 370
  | 86 => 373
  | 87 => 374
  | 88 => 376
  | 89 => 384
  | 90 => 385
  | 91 => 392
  | 92 => 393
  | 93 => 395
  | 94 => 398
  | 95 => 408
  | 96 => 418
  | 97 => 424
  | 98 => 428
  | 99 => 435
  | 100 => 436
  | 101 => 444
  | 102 => 446
  | 103 => 450
  | 104 => 454
  | 105 => 458
  | 106 => 462
  | 107 => 468
  | 108 => 470
  | 109 => 471
  | 110 => 473
  | 111 => 474
  | 112 => 482
  | 113 => 491
  | 114 => 498
  | 115 => 502
  | 116 => 505
  | 117 => 515
  | 118 => 516
  | 119 => 524
  | 120 => 532
  | 121 => 533
  | 122 => 548
  | 123 => 552
  | 124 => 556
  | 125 => 558
  | 126 => 566
  | 127 => 581
  | 128 => 586
  | 129 => 602
  | 130 => 604
  | 131 => 608
  | 132 => 611
  | 133 => 613
  | 134 => 626
  | 135 => 628
  | 136 => 638
  | 137 => 650
  | 138 => 652
  | 139 => 653
  | 140 => 676
  | 141 => 681
  | 142 => 688
  | 143 => 696
  | 144 => 700
  | 145 => 706
  | 146 => 716
  | 147 => 728
  | 148 => 730
  | 149 => 740
  | 150 => 743
  | 151 => 744
  | 152 => 751
  | 153 => 753
  | 154 => 754
  | 155 => 758
  | 156 => 763
  | 157 => 772
  | 158 => 773
  | 159 => 792
  | 160 => 801
  | 161 => 812
  | 162 => 814
  | 163 => 816
  | 164 => 828
  | 165 => 832
  | 166 => 838
  | 167 => 840
  | 168 => 843
  | 169 => 862
  | 170 => 875
  | 171 => 883
  | 172 => 890
  | 173 => 898
  | 174 => 913
  | 175 => 914
  | 176 => 921
  | 177 => 932
  | 178 => 936
  | 179 => 948
  | 180 => 955
  | 181 => 958
  | 182 => 980
  | 183 => 982
  | 184 => 984
  | 185 => 996
  | 186 => 1000
  | 187 => 1001
  | 188 => 1004
  | 189 => 1026
  | 190 => 1031
  | 191 => 1038
  | 192 => 1046
  | 193 => 1048
  | 194 => 1051
  | 195 => 1070
  | 196 => 1075
  | 197 => 1080
  | 198 => 1085
  | 199 => 1095
  | 200 => 1103
  | 201 => 1112
  | 202 => 1115
  | 203 => 1118
  | 204 => 1121
  | 205 => 1126
  | 206 => 1141
  | 207 => 1158
  | 208 => 1162
  | 209 => 1166
  | 210 => 1170
  | 211 => 1190
  | 212 => 1206
  | 213 => 1210
  | 214 => 1215
  | 215 => 1228
  | 216 => 1230
  | 217 => 1235
  | 218 => 1240
  | 219 => 1241
  | 220 => 1261
  | 221 => 1283
  | 222 => 1300
  | 223 => 1302
  | 224 => 1314
  | 225 => 1345
  | 226 => 1360
  | 227 => 1375
  | 228 => 1393
  | 229 => 1401
  | 230 => 1424
  | 231 => 1435
  | 232 => 1444
  | 233 => 1445
  | 234 => 1468
  | 235 => 1482
  | 236 => 1520
  | 237 => 1523
  | 238 => 1524
  | 239 => 1528
  | 240 => 1542
  | 241 => 1544
  | 242 => 1548
  | 243 => 1583
  | 244 => 1625
  | 245 => 1652
  | 246 => 1698
  | 247 => 1703
  | 248 => 1706
  | 249 => 1784
  | 250 => 1803
  | 251 => 1818
  | 252 => 1854
  | 253 => 1932
  | 254 => 1943
  | 255 => 1982
  | 256 => 1991
  | 257 => 2006
  | 258 => 2034
  | 259 => 2171
  | 260 => 2204
  | 261 => 2218
  | 262 => 2322
  | 263 => 2334
  | 264 => 2462
  | 265 => 2474
  | _ => 0

private theorem twin_0 : T (twinValues 0) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 5; norm_num
  · change Nat.Prime 7; norm_num

private theorem twin_1 : T (twinValues 1) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 11; norm_num
  · change Nat.Prime 13; norm_num

private theorem twin_2 : T (twinValues 2) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 17; norm_num
  · change Nat.Prime 19; norm_num

private theorem twin_3 : T (twinValues 3) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 29; norm_num
  · change Nat.Prime 31; norm_num

private theorem twin_4 : T (twinValues 4) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 41; norm_num
  · change Nat.Prime 43; norm_num

private theorem twin_5 : T (twinValues 5) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 59; norm_num
  · change Nat.Prime 61; norm_num

private theorem twin_6 : T (twinValues 6) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 71; norm_num
  · change Nat.Prime 73; norm_num

private theorem twin_7 : T (twinValues 7) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 101; norm_num
  · change Nat.Prime 103; norm_num

private theorem twin_8 : T (twinValues 8) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 107; norm_num
  · change Nat.Prime 109; norm_num

private theorem twin_9 : T (twinValues 9) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 137; norm_num
  · change Nat.Prime 139; norm_num

private theorem twin_10 : T (twinValues 10) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 149; norm_num
  · change Nat.Prime 151; norm_num

private theorem twin_11 : T (twinValues 11) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 179; norm_num
  · change Nat.Prime 181; norm_num

private theorem twin_12 : T (twinValues 12) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 191; norm_num
  · change Nat.Prime 193; norm_num

private theorem twin_13 : T (twinValues 13) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 197; norm_num
  · change Nat.Prime 199; norm_num

private theorem twin_14 : T (twinValues 14) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 227; norm_num
  · change Nat.Prime 229; norm_num

private theorem twin_15 : T (twinValues 15) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 239; norm_num
  · change Nat.Prime 241; norm_num

private theorem twin_16 : T (twinValues 16) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 269; norm_num
  · change Nat.Prime 271; norm_num

private theorem twin_17 : T (twinValues 17) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 281; norm_num
  · change Nat.Prime 283; norm_num

private theorem twin_18 : T (twinValues 18) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 311; norm_num
  · change Nat.Prime 313; norm_num

private theorem twin_19 : T (twinValues 19) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 347; norm_num
  · change Nat.Prime 349; norm_num

private theorem twin_20 : T (twinValues 20) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 419; norm_num
  · change Nat.Prime 421; norm_num

private theorem twin_21 : T (twinValues 21) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 431; norm_num
  · change Nat.Prime 433; norm_num

private theorem twin_22 : T (twinValues 22) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 461; norm_num
  · change Nat.Prime 463; norm_num

private theorem twin_23 : T (twinValues 23) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 521; norm_num
  · change Nat.Prime 523; norm_num

private theorem twin_24 : T (twinValues 24) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 569; norm_num
  · change Nat.Prime 571; norm_num

private theorem twin_25 : T (twinValues 25) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 599; norm_num
  · change Nat.Prime 601; norm_num

private theorem twin_26 : T (twinValues 26) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 617; norm_num
  · change Nat.Prime 619; norm_num

private theorem twin_27 : T (twinValues 27) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 641; norm_num
  · change Nat.Prime 643; norm_num

private theorem twin_28 : T (twinValues 28) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 659; norm_num
  · change Nat.Prime 661; norm_num

private theorem twin_29 : T (twinValues 29) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 809; norm_num
  · change Nat.Prime 811; norm_num

private theorem twin_30 : T (twinValues 30) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 821; norm_num
  · change Nat.Prime 823; norm_num

private theorem twin_31 : T (twinValues 31) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 827; norm_num
  · change Nat.Prime 829; norm_num

private theorem twin_32 : T (twinValues 32) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 857; norm_num
  · change Nat.Prime 859; norm_num

private theorem twin_33 : T (twinValues 33) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 881; norm_num
  · change Nat.Prime 883; norm_num

private theorem twin_34 : T (twinValues 34) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 1019; norm_num
  · change Nat.Prime 1021; norm_num

private theorem twin_35 : T (twinValues 35) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1031; norm_num
  · change Nat.Prime 1033; norm_num

private theorem twin_36 : T (twinValues 36) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1049; norm_num
  · change Nat.Prime 1051; norm_num

private theorem twin_37 : T (twinValues 37) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 1061; norm_num
  · change Nat.Prime 1063; norm_num

private theorem twin_38 : T (twinValues 38) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 1091; norm_num
  · change Nat.Prime 1093; norm_num

private theorem twin_39 : T (twinValues 39) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 1151; norm_num
  · change Nat.Prime 1153; norm_num

private theorem twin_40 : T (twinValues 40) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1229; norm_num
  · change Nat.Prime 1231; norm_num

private theorem twin_41 : T (twinValues 41) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 1277; norm_num
  · change Nat.Prime 1279; norm_num

private theorem twin_42 : T (twinValues 42) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 1289; norm_num
  · change Nat.Prime 1291; norm_num

private theorem twin_43 : T (twinValues 43) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1301; norm_num
  · change Nat.Prime 1303; norm_num

private theorem twin_44 : T (twinValues 44) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1319; norm_num
  · change Nat.Prime 1321; norm_num

private theorem twin_45 : T (twinValues 45) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1427; norm_num
  · change Nat.Prime 1429; norm_num

private theorem twin_46 : T (twinValues 46) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 1451; norm_num
  · change Nat.Prime 1453; norm_num

private theorem twin_47 : T (twinValues 47) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1481; norm_num
  · change Nat.Prime 1483; norm_num

private theorem twin_48 : T (twinValues 48) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 1487; norm_num
  · change Nat.Prime 1489; norm_num

private theorem twin_49 : T (twinValues 49) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1607; norm_num
  · change Nat.Prime 1609; norm_num

private theorem twin_50 : T (twinValues 50) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 1619; norm_num
  · change Nat.Prime 1621; norm_num

private theorem twin_51 : T (twinValues 51) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 1667; norm_num
  · change Nat.Prime 1669; norm_num

private theorem twin_52 : T (twinValues 52) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1697; norm_num
  · change Nat.Prime 1699; norm_num

private theorem twin_53 : T (twinValues 53) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 1721; norm_num
  · change Nat.Prime 1723; norm_num

private theorem twin_54 : T (twinValues 54) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1787; norm_num
  · change Nat.Prime 1789; norm_num

private theorem twin_55 : T (twinValues 55) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 1871; norm_num
  · change Nat.Prime 1873; norm_num

private theorem twin_56 : T (twinValues 56) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1931; norm_num
  · change Nat.Prime 1933; norm_num

private theorem twin_57 : T (twinValues 57) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 1949; norm_num
  · change Nat.Prime 1951; norm_num

private theorem twin_58 : T (twinValues 58) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 1997; norm_num
  · change Nat.Prime 1999; norm_num

private theorem twin_59 : T (twinValues 59) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2027; norm_num
  · change Nat.Prime 2029; norm_num

private theorem twin_60 : T (twinValues 60) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2081; norm_num
  · change Nat.Prime 2083; norm_num

private theorem twin_61 : T (twinValues 61) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 2087; norm_num
  · change Nat.Prime 2089; norm_num

private theorem twin_62 : T (twinValues 62) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 2111; norm_num
  · change Nat.Prime 2113; norm_num

private theorem twin_63 : T (twinValues 63) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 2129; norm_num
  · change Nat.Prime 2131; norm_num

private theorem twin_64 : T (twinValues 64) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 2141; norm_num
  · change Nat.Prime 2143; norm_num

private theorem twin_65 : T (twinValues 65) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 2237; norm_num
  · change Nat.Prime 2239; norm_num

private theorem twin_66 : T (twinValues 66) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 2267; norm_num
  · change Nat.Prime 2269; norm_num

private theorem twin_67 : T (twinValues 67) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 2309; norm_num
  · change Nat.Prime 2311; norm_num

private theorem twin_68 : T (twinValues 68) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 2339; norm_num
  · change Nat.Prime 2341; norm_num

private theorem twin_69 : T (twinValues 69) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 2381; norm_num
  · change Nat.Prime 2383; norm_num

private theorem twin_70 : T (twinValues 70) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2549; norm_num
  · change Nat.Prime 2551; norm_num

private theorem twin_71 : T (twinValues 71) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 2591; norm_num
  · change Nat.Prime 2593; norm_num

private theorem twin_72 : T (twinValues 72) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2657; norm_num
  · change Nat.Prime 2659; norm_num

private theorem twin_73 : T (twinValues 73) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 2687; norm_num
  · change Nat.Prime 2689; norm_num

private theorem twin_74 : T (twinValues 74) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2711; norm_num
  · change Nat.Prime 2713; norm_num

private theorem twin_75 : T (twinValues 75) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2729; norm_num
  · change Nat.Prime 2731; norm_num

private theorem twin_76 : T (twinValues 76) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 2789; norm_num
  · change Nat.Prime 2791; norm_num

private theorem twin_77 : T (twinValues 77) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2801; norm_num
  · change Nat.Prime 2803; norm_num

private theorem twin_78 : T (twinValues 78) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 2969; norm_num
  · change Nat.Prime 2971; norm_num

private theorem twin_79 : T (twinValues 79) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 2999; norm_num
  · change Nat.Prime 3001; norm_num

private theorem twin_80 : T (twinValues 80) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3119; norm_num
  · change Nat.Prime 3121; norm_num

private theorem twin_81 : T (twinValues 81) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 3167; norm_num
  · change Nat.Prime 3169; norm_num

private theorem twin_82 : T (twinValues 82) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 3251; norm_num
  · change Nat.Prime 3253; norm_num

private theorem twin_83 : T (twinValues 83) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 3257; norm_num
  · change Nat.Prime 3259; norm_num

private theorem twin_84 : T (twinValues 84) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3299; norm_num
  · change Nat.Prime 3301; norm_num

private theorem twin_85 : T (twinValues 85) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 3329; norm_num
  · change Nat.Prime 3331; norm_num

private theorem twin_86 : T (twinValues 86) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 3359; norm_num
  · change Nat.Prime 3361; norm_num

private theorem twin_87 : T (twinValues 87) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3371; norm_num
  · change Nat.Prime 3373; norm_num

private theorem twin_88 : T (twinValues 88) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3389; norm_num
  · change Nat.Prime 3391; norm_num

private theorem twin_89 : T (twinValues 89) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3461; norm_num
  · change Nat.Prime 3463; norm_num

private theorem twin_90 : T (twinValues 90) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 3467; norm_num
  · change Nat.Prime 3469; norm_num

private theorem twin_91 : T (twinValues 91) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 3527; norm_num
  · change Nat.Prime 3529; norm_num

private theorem twin_92 : T (twinValues 92) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 3539; norm_num
  · change Nat.Prime 3541; norm_num

private theorem twin_93 : T (twinValues 93) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 3557; norm_num
  · change Nat.Prime 3559; norm_num

private theorem twin_94 : T (twinValues 94) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 3581; norm_num
  · change Nat.Prime 3583; norm_num

private theorem twin_95 : T (twinValues 95) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 3671; norm_num
  · change Nat.Prime 3673; norm_num

private theorem twin_96 : T (twinValues 96) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3767; norm_num
  · change Nat.Prime 3769; norm_num

private theorem twin_97 : T (twinValues 97) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3821; norm_num
  · change Nat.Prime 3823; norm_num

private theorem twin_98 : T (twinValues 98) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 3851; norm_num
  · change Nat.Prime 3853; norm_num

private theorem twin_99 : T (twinValues 99) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 3917; norm_num
  · change Nat.Prime 3919; norm_num

private theorem twin_100 : T (twinValues 100) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 3929; norm_num
  · change Nat.Prime 3931; norm_num

private theorem twin_101 : T (twinValues 101) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4001; norm_num
  · change Nat.Prime 4003; norm_num

private theorem twin_102 : T (twinValues 102) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4019; norm_num
  · change Nat.Prime 4021; norm_num

private theorem twin_103 : T (twinValues 103) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4049; norm_num
  · change Nat.Prime 4051; norm_num

private theorem twin_104 : T (twinValues 104) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4091; norm_num
  · change Nat.Prime 4093; norm_num

private theorem twin_105 : T (twinValues 105) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4127; norm_num
  · change Nat.Prime 4129; norm_num

private theorem twin_106 : T (twinValues 106) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4157; norm_num
  · change Nat.Prime 4159; norm_num

private theorem twin_107 : T (twinValues 107) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4217; norm_num
  · change Nat.Prime 4219; norm_num

private theorem twin_108 : T (twinValues 108) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4229; norm_num
  · change Nat.Prime 4231; norm_num

private theorem twin_109 : T (twinValues 109) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 4241; norm_num
  · change Nat.Prime 4243; norm_num

private theorem twin_110 : T (twinValues 110) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 4259; norm_num
  · change Nat.Prime 4261; norm_num

private theorem twin_111 : T (twinValues 111) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4271; norm_num
  · change Nat.Prime 4273; norm_num

private theorem twin_112 : T (twinValues 112) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4337; norm_num
  · change Nat.Prime 4339; norm_num

private theorem twin_113 : T (twinValues 113) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 4421; norm_num
  · change Nat.Prime 4423; norm_num

private theorem twin_114 : T (twinValues 114) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4481; norm_num
  · change Nat.Prime 4483; norm_num

private theorem twin_115 : T (twinValues 115) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4517; norm_num
  · change Nat.Prime 4519; norm_num

private theorem twin_116 : T (twinValues 116) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 4547; norm_num
  · change Nat.Prime 4549; norm_num

private theorem twin_117 : T (twinValues 117) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 4637; norm_num
  · change Nat.Prime 4639; norm_num

private theorem twin_118 : T (twinValues 118) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4649; norm_num
  · change Nat.Prime 4651; norm_num

private theorem twin_119 : T (twinValues 119) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 4721; norm_num
  · change Nat.Prime 4723; norm_num

private theorem twin_120 : T (twinValues 120) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4787; norm_num
  · change Nat.Prime 4789; norm_num

private theorem twin_121 : T (twinValues 121) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 4799; norm_num
  · change Nat.Prime 4801; norm_num

private theorem twin_122 : T (twinValues 122) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4931; norm_num
  · change Nat.Prime 4933; norm_num

private theorem twin_123 : T (twinValues 123) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 4967; norm_num
  · change Nat.Prime 4969; norm_num

private theorem twin_124 : T (twinValues 124) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 5009; norm_num
  · change Nat.Prime 5011; norm_num

private theorem twin_125 : T (twinValues 125) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 5021; norm_num
  · change Nat.Prime 5023; norm_num

private theorem twin_126 : T (twinValues 126) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 5099; norm_num
  · change Nat.Prime 5101; norm_num

private theorem twin_127 : T (twinValues 127) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 5231; norm_num
  · change Nat.Prime 5233; norm_num

private theorem twin_128 : T (twinValues 128) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 5279; norm_num
  · change Nat.Prime 5281; norm_num

private theorem twin_129 : T (twinValues 129) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 5417; norm_num
  · change Nat.Prime 5419; norm_num

private theorem twin_130 : T (twinValues 130) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 5441; norm_num
  · change Nat.Prime 5443; norm_num

private theorem twin_131 : T (twinValues 131) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 5477; norm_num
  · change Nat.Prime 5479; norm_num

private theorem twin_132 : T (twinValues 132) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 5501; norm_num
  · change Nat.Prime 5503; norm_num

private theorem twin_133 : T (twinValues 133) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 5519; norm_num
  · change Nat.Prime 5521; norm_num

private theorem twin_134 : T (twinValues 134) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 5639; norm_num
  · change Nat.Prime 5641; norm_num

private theorem twin_135 : T (twinValues 135) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 5651; norm_num
  · change Nat.Prime 5653; norm_num

private theorem twin_136 : T (twinValues 136) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 5741; norm_num
  · change Nat.Prime 5743; norm_num

private theorem twin_137 : T (twinValues 137) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 5849; norm_num
  · change Nat.Prime 5851; norm_num

private theorem twin_138 : T (twinValues 138) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 5867; norm_num
  · change Nat.Prime 5869; norm_num

private theorem twin_139 : T (twinValues 139) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 5879; norm_num
  · change Nat.Prime 5881; norm_num

private theorem twin_140 : T (twinValues 140) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6089; norm_num
  · change Nat.Prime 6091; norm_num

private theorem twin_141 : T (twinValues 141) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 6131; norm_num
  · change Nat.Prime 6133; norm_num

private theorem twin_142 : T (twinValues 142) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6197; norm_num
  · change Nat.Prime 6199; norm_num

private theorem twin_143 : T (twinValues 143) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6269; norm_num
  · change Nat.Prime 6271; norm_num

private theorem twin_144 : T (twinValues 144) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 6299; norm_num
  · change Nat.Prime 6301; norm_num

private theorem twin_145 : T (twinValues 145) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6359; norm_num
  · change Nat.Prime 6361; norm_num

private theorem twin_146 : T (twinValues 146) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6449; norm_num
  · change Nat.Prime 6451; norm_num

private theorem twin_147 : T (twinValues 147) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 6551; norm_num
  · change Nat.Prime 6553; norm_num

private theorem twin_148 : T (twinValues 148) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 6569; norm_num
  · change Nat.Prime 6571; norm_num

private theorem twin_149 : T (twinValues 149) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 6659; norm_num
  · change Nat.Prime 6661; norm_num

private theorem twin_150 : T (twinValues 150) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 6689; norm_num
  · change Nat.Prime 6691; norm_num

private theorem twin_151 : T (twinValues 151) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6701; norm_num
  · change Nat.Prime 6703; norm_num

private theorem twin_152 : T (twinValues 152) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 6761; norm_num
  · change Nat.Prime 6763; norm_num

private theorem twin_153 : T (twinValues 153) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 6779; norm_num
  · change Nat.Prime 6781; norm_num

private theorem twin_154 : T (twinValues 154) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6791; norm_num
  · change Nat.Prime 6793; norm_num

private theorem twin_155 : T (twinValues 155) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 6827; norm_num
  · change Nat.Prime 6829; norm_num

private theorem twin_156 : T (twinValues 156) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 6869; norm_num
  · change Nat.Prime 6871; norm_num

private theorem twin_157 : T (twinValues 157) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 6947; norm_num
  · change Nat.Prime 6949; norm_num

private theorem twin_158 : T (twinValues 158) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 6959; norm_num
  · change Nat.Prime 6961; norm_num

private theorem twin_159 : T (twinValues 159) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 7127; norm_num
  · change Nat.Prime 7129; norm_num

private theorem twin_160 : T (twinValues 160) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 7211; norm_num
  · change Nat.Prime 7213; norm_num

private theorem twin_161 : T (twinValues 161) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 7307; norm_num
  · change Nat.Prime 7309; norm_num

private theorem twin_162 : T (twinValues 162) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 7331; norm_num
  · change Nat.Prime 7333; norm_num

private theorem twin_163 : T (twinValues 163) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 7349; norm_num
  · change Nat.Prime 7351; norm_num

private theorem twin_164 : T (twinValues 164) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 7457; norm_num
  · change Nat.Prime 7459; norm_num

private theorem twin_165 : T (twinValues 165) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 7487; norm_num
  · change Nat.Prime 7489; norm_num

private theorem twin_166 : T (twinValues 166) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 7547; norm_num
  · change Nat.Prime 7549; norm_num

private theorem twin_167 : T (twinValues 167) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 7559; norm_num
  · change Nat.Prime 7561; norm_num

private theorem twin_168 : T (twinValues 168) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 7589; norm_num
  · change Nat.Prime 7591; norm_num

private theorem twin_169 : T (twinValues 169) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 7757; norm_num
  · change Nat.Prime 7759; norm_num

private theorem twin_170 : T (twinValues 170) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 7877; norm_num
  · change Nat.Prime 7879; norm_num

private theorem twin_171 : T (twinValues 171) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 7949; norm_num
  · change Nat.Prime 7951; norm_num

private theorem twin_172 : T (twinValues 172) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 8009; norm_num
  · change Nat.Prime 8011; norm_num

private theorem twin_173 : T (twinValues 173) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 8087; norm_num
  · change Nat.Prime 8089; norm_num

private theorem twin_174 : T (twinValues 174) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 8219; norm_num
  · change Nat.Prime 8221; norm_num

private theorem twin_175 : T (twinValues 175) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 8231; norm_num
  · change Nat.Prime 8233; norm_num

private theorem twin_176 : T (twinValues 176) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 8291; norm_num
  · change Nat.Prime 8293; norm_num

private theorem twin_177 : T (twinValues 177) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 8387; norm_num
  · change Nat.Prime 8389; norm_num

private theorem twin_178 : T (twinValues 178) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 8429; norm_num
  · change Nat.Prime 8431; norm_num

private theorem twin_179 : T (twinValues 179) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 8537; norm_num
  · change Nat.Prime 8539; norm_num

private theorem twin_180 : T (twinValues 180) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 8597; norm_num
  · change Nat.Prime 8599; norm_num

private theorem twin_181 : T (twinValues 181) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 8627; norm_num
  · change Nat.Prime 8629; norm_num

private theorem twin_182 : T (twinValues 182) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 8819; norm_num
  · change Nat.Prime 8821; norm_num

private theorem twin_183 : T (twinValues 183) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 8837; norm_num
  · change Nat.Prime 8839; norm_num

private theorem twin_184 : T (twinValues 184) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 8861; norm_num
  · change Nat.Prime 8863; norm_num

private theorem twin_185 : T (twinValues 185) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 8969; norm_num
  · change Nat.Prime 8971; norm_num

private theorem twin_186 : T (twinValues 186) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 8999; norm_num
  · change Nat.Prime 9001; norm_num

private theorem twin_187 : T (twinValues 187) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 9011; norm_num
  · change Nat.Prime 9013; norm_num

private theorem twin_188 : T (twinValues 188) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 9041; norm_num
  · change Nat.Prime 9043; norm_num

private theorem twin_189 : T (twinValues 189) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 9239; norm_num
  · change Nat.Prime 9241; norm_num

private theorem twin_190 : T (twinValues 190) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 9281; norm_num
  · change Nat.Prime 9283; norm_num

private theorem twin_191 : T (twinValues 191) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 9341; norm_num
  · change Nat.Prime 9343; norm_num

private theorem twin_192 : T (twinValues 192) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 9419; norm_num
  · change Nat.Prime 9421; norm_num

private theorem twin_193 : T (twinValues 193) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 9431; norm_num
  · change Nat.Prime 9433; norm_num

private theorem twin_194 : T (twinValues 194) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 9461; norm_num
  · change Nat.Prime 9463; norm_num

private theorem twin_195 : T (twinValues 195) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 9629; norm_num
  · change Nat.Prime 9631; norm_num

private theorem twin_196 : T (twinValues 196) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 9677; norm_num
  · change Nat.Prime 9679; norm_num

private theorem twin_197 : T (twinValues 197) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 9719; norm_num
  · change Nat.Prime 9721; norm_num

private theorem twin_198 : T (twinValues 198) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 9767; norm_num
  · change Nat.Prime 9769; norm_num

private theorem twin_199 : T (twinValues 199) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 9857; norm_num
  · change Nat.Prime 9859; norm_num

private theorem twin_200 : T (twinValues 200) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 9929; norm_num
  · change Nat.Prime 9931; norm_num

private theorem twin_201 : T (twinValues 201) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 10007; norm_num
  · change Nat.Prime 10009; norm_num

private theorem twin_202 : T (twinValues 202) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 10037; norm_num
  · change Nat.Prime 10039; norm_num

private theorem twin_203 : T (twinValues 203) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 10067; norm_num
  · change Nat.Prime 10069; norm_num

private theorem twin_204 : T (twinValues 204) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 10091; norm_num
  · change Nat.Prime 10093; norm_num

private theorem twin_205 : T (twinValues 205) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 10139; norm_num
  · change Nat.Prime 10141; norm_num

private theorem twin_206 : T (twinValues 206) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 10271; norm_num
  · change Nat.Prime 10273; norm_num

private theorem twin_207 : T (twinValues 207) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 10427; norm_num
  · change Nat.Prime 10429; norm_num

private theorem twin_208 : T (twinValues 208) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 10457; norm_num
  · change Nat.Prime 10459; norm_num

private theorem twin_209 : T (twinValues 209) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 10499; norm_num
  · change Nat.Prime 10501; norm_num

private theorem twin_210 : T (twinValues 210) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 10529; norm_num
  · change Nat.Prime 10531; norm_num

private theorem twin_211 : T (twinValues 211) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 10709; norm_num
  · change Nat.Prime 10711; norm_num

private theorem twin_212 : T (twinValues 212) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 10859; norm_num
  · change Nat.Prime 10861; norm_num

private theorem twin_213 : T (twinValues 213) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 10889; norm_num
  · change Nat.Prime 10891; norm_num

private theorem twin_214 : T (twinValues 214) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 10937; norm_num
  · change Nat.Prime 10939; norm_num

private theorem twin_215 : T (twinValues 215) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 11057; norm_num
  · change Nat.Prime 11059; norm_num

private theorem twin_216 : T (twinValues 216) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 11069; norm_num
  · change Nat.Prime 11071; norm_num

private theorem twin_217 : T (twinValues 217) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 11117; norm_num
  · change Nat.Prime 11119; norm_num

private theorem twin_218 : T (twinValues 218) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 11159; norm_num
  · change Nat.Prime 11161; norm_num

private theorem twin_219 : T (twinValues 219) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 11171; norm_num
  · change Nat.Prime 11173; norm_num

private theorem twin_220 : T (twinValues 220) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 11351; norm_num
  · change Nat.Prime 11353; norm_num

private theorem twin_221 : T (twinValues 221) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 11549; norm_num
  · change Nat.Prime 11551; norm_num

private theorem twin_222 : T (twinValues 222) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 11699; norm_num
  · change Nat.Prime 11701; norm_num

private theorem twin_223 : T (twinValues 223) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 11717; norm_num
  · change Nat.Prime 11719; norm_num

private theorem twin_224 : T (twinValues 224) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 11831; norm_num
  · change Nat.Prime 11833; norm_num

private theorem twin_225 : T (twinValues 225) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 12107; norm_num
  · change Nat.Prime 12109; norm_num

private theorem twin_226 : T (twinValues 226) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 12239; norm_num
  · change Nat.Prime 12241; norm_num

private theorem twin_227 : T (twinValues 227) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 12377; norm_num
  · change Nat.Prime 12379; norm_num

private theorem twin_228 : T (twinValues 228) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 12539; norm_num
  · change Nat.Prime 12541; norm_num

private theorem twin_229 : T (twinValues 229) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 12611; norm_num
  · change Nat.Prime 12613; norm_num

private theorem twin_230 : T (twinValues 230) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 12821; norm_num
  · change Nat.Prime 12823; norm_num

private theorem twin_231 : T (twinValues 231) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 12917; norm_num
  · change Nat.Prime 12919; norm_num

private theorem twin_232 : T (twinValues 232) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 13001; norm_num
  · change Nat.Prime 13003; norm_num

private theorem twin_233 : T (twinValues 233) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 13007; norm_num
  · change Nat.Prime 13009; norm_num

private theorem twin_234 : T (twinValues 234) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 13217; norm_num
  · change Nat.Prime 13219; norm_num

private theorem twin_235 : T (twinValues 235) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 13337; norm_num
  · change Nat.Prime 13339; norm_num

private theorem twin_236 : T (twinValues 236) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 13679; norm_num
  · change Nat.Prime 13681; norm_num

private theorem twin_237 : T (twinValues 237) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 13709; norm_num
  · change Nat.Prime 13711; norm_num

private theorem twin_238 : T (twinValues 238) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 13721; norm_num
  · change Nat.Prime 13723; norm_num

private theorem twin_239 : T (twinValues 239) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 13757; norm_num
  · change Nat.Prime 13759; norm_num

private theorem twin_240 : T (twinValues 240) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 13877; norm_num
  · change Nat.Prime 13879; norm_num

private theorem twin_241 : T (twinValues 241) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 13901; norm_num
  · change Nat.Prime 13903; norm_num

private theorem twin_242 : T (twinValues 242) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 13931; norm_num
  · change Nat.Prime 13933; norm_num

private theorem twin_243 : T (twinValues 243) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 14249; norm_num
  · change Nat.Prime 14251; norm_num

private theorem twin_244 : T (twinValues 244) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 14627; norm_num
  · change Nat.Prime 14629; norm_num

private theorem twin_245 : T (twinValues 245) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 14867; norm_num
  · change Nat.Prime 14869; norm_num

private theorem twin_246 : T (twinValues 246) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 15287; norm_num
  · change Nat.Prime 15289; norm_num

private theorem twin_247 : T (twinValues 247) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 15329; norm_num
  · change Nat.Prime 15331; norm_num

private theorem twin_248 : T (twinValues 248) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 15359; norm_num
  · change Nat.Prime 15361; norm_num

private theorem twin_249 : T (twinValues 249) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 16061; norm_num
  · change Nat.Prime 16063; norm_num

private theorem twin_250 : T (twinValues 250) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 16229; norm_num
  · change Nat.Prime 16231; norm_num

private theorem twin_251 : T (twinValues 251) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 16361; norm_num
  · change Nat.Prime 16363; norm_num

private theorem twin_252 : T (twinValues 252) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 16691; norm_num
  · change Nat.Prime 16693; norm_num

private theorem twin_253 : T (twinValues 253) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 17387; norm_num
  · change Nat.Prime 17389; norm_num

private theorem twin_254 : T (twinValues 254) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 17489; norm_num
  · change Nat.Prime 17491; norm_num

private theorem twin_255 : T (twinValues 255) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 17837; norm_num
  · change Nat.Prime 17839; norm_num

private theorem twin_256 : T (twinValues 256) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 17921; norm_num
  · change Nat.Prime 17923; norm_num

private theorem twin_257 : T (twinValues 257) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 18059; norm_num
  · change Nat.Prime 18061; norm_num

private theorem twin_258 : T (twinValues 258) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 18311; norm_num
  · change Nat.Prime 18313; norm_num

private theorem twin_259 : T (twinValues 259) := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change Nat.Prime 19541; norm_num
  · change Nat.Prime 19543; norm_num

private theorem twin_260 : T (twinValues 260) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 19841; norm_num
  · change Nat.Prime 19843; norm_num

private theorem twin_261 : T (twinValues 261) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 19961; norm_num
  · change Nat.Prime 19963; norm_num

private theorem twin_262 : T (twinValues 262) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 20897; norm_num
  · change Nat.Prime 20899; norm_num

private theorem twin_263 : T (twinValues 263) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 21011; norm_num
  · change Nat.Prime 21013; norm_num

private theorem twin_264 : T (twinValues 264) := by
  refine ⟨0, by decide, ?_, ?_⟩
  · change Nat.Prime 22157; norm_num
  · change Nat.Prime 22159; norm_num

private theorem twin_265 : T (twinValues 265) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · change Nat.Prime 22271; norm_num
  · change Nat.Prime 22273; norm_num

private theorem twinsCorrect (i : ℕ) (hi : i < 266) : T (twinValues i) := by
  interval_cases i
  · exact twin_0
  · exact twin_1
  · exact twin_2
  · exact twin_3
  · exact twin_4
  · exact twin_5
  · exact twin_6
  · exact twin_7
  · exact twin_8
  · exact twin_9
  · exact twin_10
  · exact twin_11
  · exact twin_12
  · exact twin_13
  · exact twin_14
  · exact twin_15
  · exact twin_16
  · exact twin_17
  · exact twin_18
  · exact twin_19
  · exact twin_20
  · exact twin_21
  · exact twin_22
  · exact twin_23
  · exact twin_24
  · exact twin_25
  · exact twin_26
  · exact twin_27
  · exact twin_28
  · exact twin_29
  · exact twin_30
  · exact twin_31
  · exact twin_32
  · exact twin_33
  · exact twin_34
  · exact twin_35
  · exact twin_36
  · exact twin_37
  · exact twin_38
  · exact twin_39
  · exact twin_40
  · exact twin_41
  · exact twin_42
  · exact twin_43
  · exact twin_44
  · exact twin_45
  · exact twin_46
  · exact twin_47
  · exact twin_48
  · exact twin_49
  · exact twin_50
  · exact twin_51
  · exact twin_52
  · exact twin_53
  · exact twin_54
  · exact twin_55
  · exact twin_56
  · exact twin_57
  · exact twin_58
  · exact twin_59
  · exact twin_60
  · exact twin_61
  · exact twin_62
  · exact twin_63
  · exact twin_64
  · exact twin_65
  · exact twin_66
  · exact twin_67
  · exact twin_68
  · exact twin_69
  · exact twin_70
  · exact twin_71
  · exact twin_72
  · exact twin_73
  · exact twin_74
  · exact twin_75
  · exact twin_76
  · exact twin_77
  · exact twin_78
  · exact twin_79
  · exact twin_80
  · exact twin_81
  · exact twin_82
  · exact twin_83
  · exact twin_84
  · exact twin_85
  · exact twin_86
  · exact twin_87
  · exact twin_88
  · exact twin_89
  · exact twin_90
  · exact twin_91
  · exact twin_92
  · exact twin_93
  · exact twin_94
  · exact twin_95
  · exact twin_96
  · exact twin_97
  · exact twin_98
  · exact twin_99
  · exact twin_100
  · exact twin_101
  · exact twin_102
  · exact twin_103
  · exact twin_104
  · exact twin_105
  · exact twin_106
  · exact twin_107
  · exact twin_108
  · exact twin_109
  · exact twin_110
  · exact twin_111
  · exact twin_112
  · exact twin_113
  · exact twin_114
  · exact twin_115
  · exact twin_116
  · exact twin_117
  · exact twin_118
  · exact twin_119
  · exact twin_120
  · exact twin_121
  · exact twin_122
  · exact twin_123
  · exact twin_124
  · exact twin_125
  · exact twin_126
  · exact twin_127
  · exact twin_128
  · exact twin_129
  · exact twin_130
  · exact twin_131
  · exact twin_132
  · exact twin_133
  · exact twin_134
  · exact twin_135
  · exact twin_136
  · exact twin_137
  · exact twin_138
  · exact twin_139
  · exact twin_140
  · exact twin_141
  · exact twin_142
  · exact twin_143
  · exact twin_144
  · exact twin_145
  · exact twin_146
  · exact twin_147
  · exact twin_148
  · exact twin_149
  · exact twin_150
  · exact twin_151
  · exact twin_152
  · exact twin_153
  · exact twin_154
  · exact twin_155
  · exact twin_156
  · exact twin_157
  · exact twin_158
  · exact twin_159
  · exact twin_160
  · exact twin_161
  · exact twin_162
  · exact twin_163
  · exact twin_164
  · exact twin_165
  · exact twin_166
  · exact twin_167
  · exact twin_168
  · exact twin_169
  · exact twin_170
  · exact twin_171
  · exact twin_172
  · exact twin_173
  · exact twin_174
  · exact twin_175
  · exact twin_176
  · exact twin_177
  · exact twin_178
  · exact twin_179
  · exact twin_180
  · exact twin_181
  · exact twin_182
  · exact twin_183
  · exact twin_184
  · exact twin_185
  · exact twin_186
  · exact twin_187
  · exact twin_188
  · exact twin_189
  · exact twin_190
  · exact twin_191
  · exact twin_192
  · exact twin_193
  · exact twin_194
  · exact twin_195
  · exact twin_196
  · exact twin_197
  · exact twin_198
  · exact twin_199
  · exact twin_200
  · exact twin_201
  · exact twin_202
  · exact twin_203
  · exact twin_204
  · exact twin_205
  · exact twin_206
  · exact twin_207
  · exact twin_208
  · exact twin_209
  · exact twin_210
  · exact twin_211
  · exact twin_212
  · exact twin_213
  · exact twin_214
  · exact twin_215
  · exact twin_216
  · exact twin_217
  · exact twin_218
  · exact twin_219
  · exact twin_220
  · exact twin_221
  · exact twin_222
  · exact twin_223
  · exact twin_224
  · exact twin_225
  · exact twin_226
  · exact twin_227
  · exact twin_228
  · exact twin_229
  · exact twin_230
  · exact twin_231
  · exact twin_232
  · exact twin_233
  · exact twin_234
  · exact twin_235
  · exact twin_236
  · exact twin_237
  · exact twin_238
  · exact twin_239
  · exact twin_240
  · exact twin_241
  · exact twin_242
  · exact twin_243
  · exact twin_244
  · exact twin_245
  · exact twin_246
  · exact twin_247
  · exact twin_248
  · exact twin_249
  · exact twin_250
  · exact twin_251
  · exact twin_252
  · exact twin_253
  · exact twin_254
  · exact twin_255
  · exact twin_256
  · exact twin_257
  · exact twin_258
  · exact twin_259
  · exact twin_260
  · exact twin_261
  · exact twin_262
  · exact twin_263
  · exact twin_264
  · exact twin_265

private def term (code : ℕ) : ℕ := twinValues (code / 128)

private def valid (n code : ℕ) : Bool :=
  let z : ℤ := (↑(code % 128) : ℤ) - 50
  decide (code / 128 < 266 ∧ z ≠ 0 ∧ (term code : ℤ) + pent z = n)

private theorem valid_rep {n code : ℕ} (h : valid n code = true) :
    P n (term code) ((↑(code % 128) : ℤ) - 50) := by
  let z : ℤ := (↑(code % 128) : ℤ) - 50
  change decide (code / 128 < 266 ∧ z ≠ 0 ∧ (term code : ℤ) + pent z = n) = true at h
  obtain ⟨hi, hz, he⟩ := of_decide_eq_true h
  exact ⟨twinsCorrect _ hi, hz, he⟩

private def exceptions : Finset ℕ := {1, 54, 84, 87, 109, 174, 252, 344, 1234, 1439, 2924}

private def parameter (code : ℕ) : ℤ := (↑(code % 128) : ℤ) - 50

private def validRow (n row : ℕ) : Bool :=
  let x := row % 65536
  let y := row / 65536
  valid n x &&
    (if n ∈ exceptions then true else
      valid n y && decide (parameter x ≠ parameter y))

private theorem rowResult {n row : ℕ} (h : validRow n row = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptions) := by
  let x := row % 65536
  let y := row / 65536
  change (valid n x &&
    (if n ∈ exceptions then true else
      valid n y && decide (parameter x ≠ parameter y))) = true at h
  obtain ⟨hx, hrest⟩ := Bool.and_eq_true_iff.mp h
  have hp := valid_rep hx
  have hf := representationsFinite n
  refine ⟨(Set.ncard_pos hf).mpr ⟨(term x, parameter x), hp⟩, fun ha => ?_⟩
  by_contra hn
  rw [if_neg hn] at hrest
  obtain ⟨hy, hne⟩ := Bool.and_eq_true_iff.mp hrest
  have hdistinct : parameter x ≠ parameter y := of_decide_eq_true hne
  have hncard : 1 < a n := (Set.one_lt_ncard hf).mpr
    ⟨(term x, parameter x), hp, (term y, parameter y), valid_rep hy, fun h => hdistinct (congrArg Prod.snd h)⟩
  omega

private def rows : ℕ → List ℕ
  | 0 => [51, 11730993, 20119729, 28508465, 28377140, 36765876, 20185136, 28573872, 36962608, 53543344, 45351472, 62062645, 45088949, 70320437, 28639279, 37028015, 70517039, 45416879, 70255151, 78906165, 87294639, 78643254, 53412022, 70582582, 95682998, 37093422, 70189230, 45482286, 112198062, 53871150]
  | 1 => [129238319, 95748782, 104137654, 70648622, 95354935, 103743671, 61735223, 70123959, 154403383, 120520749, 45547693, 86901037, 53936557, 112591405, 162531375, 62325421, 103679031, 112067373, 179505455, 162858167, 61669432, 70058168, 146145592, 440, 78447160, 104269101, 45613100, 171245740, 54001964, 95224236]
  | 2 => [103612972, 112001976, 70779564, 204671406, 120390444, 128779448, 213058872, 171312044, 154600492, 137166905, 95944889, 78381369, 86770105, 153944633, 221252661, 121111225, 95158315, 54067371, 111935787, 196477355, 62456363, 120325177, 128713387, 2990, 79233835, 170722617, 2092, 145490859, 163054635, 221644217]
  | 3 => [153880121, 78315578, 86704314, 221118778, 121176506, 129565242, 171443627, 103482042, 179832491, 54132778, 146342058, 120258858, 62521770, 70910506, 246352556, 212665002, 137036986, 87687978, 3000, 280301615, 153813930, 96076842, 237831738, 204998330, 162202794, 171509034, 121241659, 129630395, 221774139, 95027643]
  | 4 => [103416379, 138020522, 146408123, 279842360, 120193851, 128581673, 263651497, 62587177, 70975913, 136970793, 254609578, 79364777, 205063483, 153748265, 271387563, 297143481, 96142249, 104530985, 288229051, 204147386, 230229161, 121308457, 188352443, 347148974, 220921916, 94961852, 103350588, 111739324, 262931004, 237702074]
  | 5 => [120128188, 271321001, 288162620, 330174893, 163250216, 62652584, 71041320, 195690920, 363790888, 153683132, 87818920, 338563001, 171639592, 288885161, 180028860, 104596392, 112985128, 220859195, 314052523, 121373864, 129762600, 271256105, 304877098, 2729, 138151336, 103284797, 111673533, 321651005, 154927549, 120062525]
  | 6 => [372705192, 247071421, 213584316, 195625789, 221972520, 305727656, 62717991, 71106727, 153616679, 238748071, 79495719, 212403517, 162005671, 355994921, 271188775, 188483005, 229180989, 113050535, 237569063, 406263084, 170395453, 129828007, 178783527, 414062509, 329978170, 187172925, 146605479, 205260327, 263915175, 154992702]
  | 7 => [213647550, 119996734, 128385470, 163381822, 380375227, 230425278, 254347303, 145163070, 473175211, 355144634, 153551806, 71172134, 220725414, 180158758, 79561126, 87949862, 489950013, 237503142, 472848568, 96338726, 297469502, 498075326, 170328998, 196936742, 178718526, 255592382, 263980198, 187106598, 287902781, 272369726]
  | 8 => [397084862, 213714342, 280757798, 155059878, 245894055, 371855144, 119930943, 128319679, 238879039, 203882943, 481755711, 2086, 145097407, 472716201, 220660543, 171837734, 422254650, 180224959, 297534527, 161873957, 188612773, 79626533, 88015269, 397017637, 439031850, 247268005, 255657407, 104792869, 296224447, 363399846]
  | 9 => [272434085, 121570341, 187041727, 523047101, 381355173, 213779749, 245827647, 222169279, 489426855, 195429797, 155125285, 270993061, 329780798, 473503401, 163514149, 481888165, 347865152, 212205760, 289210688, 136643008, 145031744, 490279485, 171901632, 314378533, 180290368, 607330733, 346559293, 161809344, 363332672, 287772350]
  | 10 => [255721508, 79691940, 88080676, 331153828, 197067300, 389810725, 96469668, 178587200, 113247012, 406588479, 430508837, 121635748, 130024484, 438898598, 329715007, 388498596, 138413348, 195365056, 396891453, 279318079, 155190692, 373098020, 203753124, 455676350, 423365056, 212141860, 623773604, 314445093, 556471463, 354877505]
  | 11 => [136577217, 144965953, 171966913, 381485633, 180357412, 296092353, 389877439, 188744513, 264178084, 398267046, 406651841, 272565313, 438833958, 8506, 79757347, 88146083, 170131747, 388432291, 178520611, 205522369, 104923811, 186910401, 213910307, 415045054, 222299969, 130089891, 506004515, 279252416, 473697188, 138478755]
  | 12 => [146867491, 649600937, 463999551, 203688257, 314508707, 363202083, 212076195, 322898369, 472386852, 498861859, 389941155, 430378404, 565907749, 296029732, 331286563, 144900162, 247464130, 180420930, 153289154, 379978306, 321194817, 272630466, 339675555, 465371970, 455545024, 505943974, 405144514, 197198914, 522720447, 423499071]
  | 13 => [170067138, 88211490, 178454690, 766574882, 431882658, 96600610, 557581890, 113377954, 724439204, 289407778, 230754114, 346359746, 195232674, 363136034, 381620928, 371525698, 146932898, 203621666, 582753575, 438700354, 398396579, 406783394, 220399138, 163710626, 331354532, 674827683, 304351010, 237176738, 514265764, 455478977]
  | 14 => [388304705, 172099618, 339740834, 396692162, 272695363, 153223363, 188875075, 281084355, 329515587, 356518306, 364905155, 490609087, 373293891, 799935426, 440340131, 253952963, 262341699, 413469218, 556207170, 178390211, 507381059, 214040609, 186777761, 222429473, 96666017, 105054753, 230819523, 314639009, 766250562, 121832225]
  | 15 => [323028931, 682235968, 505807777, 514196513, 203556931, 522586307, 834012321, 211944737, 295897411, 539364642, 473895459, 388236705, 163776033, 599590561, 396627490, 321064642, 255985441, 264374177, 683351359, 574496934, 272763459, 348194849, 180553889, 364974274, 598153792, 188942625, 624754756, 448790724, 413401412, 161546692]
  | 16 => [337838660, 488967842, 197329604, 749342626, 457179972, 581310884, 346230818, 169935812, 289539140, 279055009, 371395779, 306316484, 186713412, 398529218, 406913056, 230883488, 96731424, 105120160, 113508896, 732498849, 473957024, 740886340, 130286368, 943068098, 287444001, 295830432, 138675232, 211880132, 463738787, 220267680]
  | 17 => [155452704, 499127362, 320998817, 934097593, 163841440, 256050720, 264439456, 440472770, 515904834, 272828192, 448858016, 675092034, 281217604, 791224997, 180619296, 497289376, 866857402, 337775428, 732432672, 591337891, 875244584, 245432389, 161480901, 262209861, 197394885, 362938949, 390205473, 289604293, 539234755, 205783877]
  | 18 => [306383392, 708650047, 178258885, 474022981, 616500548, 323160864, 574620869, 230950213, 698818724, 379719236, 583008287, 96796831, 105185567, 113574303, 287375903, 396497313, 121963167, 203425733, 472056607, 723980961, 339938464, 138740639, 147129375, 524360258, 926556836, 155518111, 247727391, 256118304, 365105092, 329320901]
  | 19 => [373491103, 272893471, 807929503, 681974594, 599789764, 505612063, 430049183, 337709637, 765927203, 438438597, 530778143, 557910175, 381881157, 465704097, 245369119, 362876704, 909840288, 624956961, 398657951, 197460038, 298057926, 482476358, 278921670, 583074374, 314838085, 606339782, 555944479, 214238022, 614730399, 379653445]
  | 20 => [499254214, 186582086, 388042181, 826090916, 239404230, 396428614, 507648033, 480383264, 295701407, 96862238, 105250974, 113639710, 312476062, 203358750, 774244166, 130417310, 497159327, 599851806, 348392735, 356780102, 147194782, 228525086, 329256773, 236915014, 608240798, 522323230, 429985861, 530713030, 1034631080, 281347486]
  | 21 => [337643038, 566363806, 465771169, 732243876, 381945630, 172361630, 866587808, 354421446, 474158496, 455149598, 189139102, 407113503, 614666143, 555878686, 757403973, 298127391, 673455427, 197527966, 700453023, 463540933, 1069088839, 572653767, 205914439, 851313095, 415498823, 214305310, 423887559, 222694046, 396362567, 404755397]
  | 22 => [231082782, 432276423, 239469639, 488706335, 440668575, 849740999, 304022855, 340069278, 942084767, 1118583464, 608306631, 105316381, 113705117, 348455197, 356843933, 122094109, 558041031, 220070557, 633475999, 247857949, 228460615, 264636615, 236848029, 816120861, 273025351, 641866400, 337577117, 281412893, 583207367, 547428037]
  | 23 => [673389636, 700515741, 345966109, 354354845, 631379359, 708908997, 172427037, 564201373, 490998471, 717295262, 876547870, 189204509, 289802397, 734073286, 809504798, 306579741, 1034430883, 314970270, 379521991, 415566237, 480252742, 423958303, 599990212, 750849095, 396296264, 404685000, 214368584, 169673160, 222757448, 440732317]
  | 24 => [740491976, 656543175, 186450760, 295571015, 589373636, 303956936, 513803336, 633541278, 522197151, 194839752, 320734536, 1044190406, 538973510, 933565894, 203228616, 373687880, 113770524, 211615900, 438239516, 122159516, 130548252, 446631751, 228393628, 1161439394, 138937116, 273090760, 858005792, 382075804, 155714588, 1152003010]
  | 25 => [564139846, 345900188, 164103452, 398857630, 572528710, 1111234078, 499451292, 667092508, 463406748, 750920516, 759302728, 245171996, 180881308, 289869725, 471798215, 524618568, 270338076, 379455644, 776082119, 424022173, 387844380, 608441159, 488573896, 792860574, 404621724, 748821919, 757213379, 440798280, 1010766791, 633610437]
  | 26 => [449187016, 505348169, 169607369, 558170441, 177996233, 231211593, 530519111, 186385097, 849551391, 312279881, 857942595, 893461061, 320668617, 356975689, 365366172, 622863045, 373753033, 438175049, 734208159, 329059356, 742595230, 985662921, 211551817, 474351305, 219938843, 256376987, 122224923, 130613659, 382140955, 273157660]
  | 27 => [572457627, 390531145, 147391259, 1094587549, 398923037, 155779995, 767755291, 463345181, 1010841507, 164168859, 507905307, 859971270, 792930372, 524688414, 656410011, 480118299, 245106331, 253495881, 298323868, 180946715, 306710427, 488509468, 315099977, 765535007, 278661147, 323487899, 782309405, 692330694, 440863003, 790694857]
  | 28 => [673193502, 513678023, 331876763, 901914398, 985730121, 566632350, 717498528, 538840265, 614406983, 287051081, 295438875, 421331018, 177930442, 583401802, 239665610, 186319434, 429724872, 320602826, 466032072, 438109002, 639571528, 647962910, 194708426, 1092944970, 474420124, 815866270, 482804938, 203097418, 767830944, 572398365]
  | 29 => [740297883, 248055242, 219874890, 264832714, 868429636, 228261914, 122290330, 130679066, 345768346, 281608730, 656348572, 139068058, 370936010, 664732442, 608575303, 471664970, 533136282, 480052250, 1086332999, 782240202, 625345690, 866190618, 589174984, 700783901, 290000539, 253429146, 261817882, 172623514, 935534791, 270207690]
  | 30 => [396101402, 404490138, 278596426, 891362973, 725951518, 449316890, 566691994, 614342557, 1101282498, 197789978, 622731847, 834939167, 631118664, 1118046618, 412879946, 933309637, 706681116, 286985418, 815796635, 547163466, 647893531, 429656602, 312151498, 348719770, 239730763, 320536779, 186253643, 373883339, 474481227, 832581445]
  | 31 => [482869963, 1044521501, 328926027, 591858586, 748624668, 580715467, 491258955, 1227243969, 600247322, 382272715, 337315147, 248122522, 390664010, 264899866, 463209931, 399050315, 228198091, 918820123, 362483226, 122355737, 130744473, 625410329, 479986073, 633799193, 589105227, 147522201, 983643424, 992019225, 488376651, 597498057]
  | 32 => [642188185, 424215577, 379259339, 1295920070, 290063513, 244974873, 432607002, 306843546, 513546139, 315229593, 172688921, 698222233, 323619531, 751177882, 538707737, 189466521, 1036204064, 1075983173, 824124104, 332007449, 658966681, 767960605, 412814283, 667355417, 547100955, 832515102, 1111634463, 206244249, 555487514, 429592986]
  | 33 => [1061358795, 985928218, 437980491, 348787354, 756946250, 231410201, 572265242, 239798937, 1505251495, 975189445, 186187852, 656212172, 454754636, 328860108, 664601164, 1069758405, 499712716, 790498201, 882836300, 608704202, 1078147872, 337249228, 202966092, 818290377, 1237323467, 211354828, 264963404, 345640217, 471536922, 362418251]
  | 34 => [228132300, 370804300, 236521164, 726083741, 642261916, 650643276, 130809880, 807272600, 1036255512, 415891864, 139199000, 424282316, 689767064, 558438042, 155976472, 759635483, 432674586, 290128792, 164365336, 395972249, 306908953, 261686424, 315295000, 877014599, 659034137, 583603019, 172754328, 278464024, 181143192, 1101077322]
  | 35 => [1128480288, 189531928, 332072856, 849221786, 1294221985, 748493082, 555419672, 902170776, 801573836, 865999818, 340461848, 1428640678, 927338777, 295242828, 572197272, 474616345, 348851404, 357241497, 365628748, 664544201, 374018841, 891162060, 1185024536, 454692428, 818350744, 1067460936, 608771530, 328796952, 1086599495, 617152589]
  | 36 => [709361869, 1220673869, 382403021, 463077965, 633932696, 337183437, 1405039175, 533332813, 681318347, 407571480, 248251341, 256640077, 265030808, 1159796121, 219677901, 273417549, 1084240711, 488246680, 698093772, 236455373, 496633421, 1321273037, 614144203, 1237459274, 424347469, 622528461, 505020439, 379125911, 885457175, 139264407]
  | 37 => [147653143, 575283098, 441123479, 290195789, 298582807, 583670475, 306974360, 164430743, 261620759, 1271024034, 910634140, 270009495, 457901335, 927408282, 935792792, 874318413, 1153697175, 181208599, 332138135, 773593369, 1220741965, 563742487, 466290583, 891103433, 592058777, 1095049754, 340527127, 197986455, 818420811, 580522264]
  | 38 => [295176471, 952579613, 303565901, 701044044, 311953815, 933039309, 491460172, 320343373, 1329740103, 617225675, 672861645, 1588144841, 239929879, 1487288349, 328731287, 734600779, 681254603, 463014679, 525014732, 1463763909, 815538123, 390856782, 337117390, 471400782, 194445774, 407634510, 759769499, 1050542798, 877139096, 202834766]
  | 39 => [362286925, 488181709, 211223502, 614073422, 273485079, 1078345502, 558564558, 228001102, 630855884, 793316887, 504961356, 513344974, 857474638, 521733838, 575346328, 530127308, 647628622, 387450830, 583735884, 756744214, 395837590, 139329814, 147718550, 298648086, 1210070172, 156107414, 765136535, 253166358, 457969559, 781912526]
  | 40 => [323814294, 269943830, 1036463899, 1008543946, 278332566, 563676438, 907811096, 332204622, 664411084, 181274006, 932972054, 429393558, 600509262, 701112985, 437782294, 340592534, 835263692, 709499544, 1413625884, 198051862, 295110806, 672797901, 357372439, 365758742, 311888974, 499914317, 1530873375, 214829462, 1539256475, 986189134]
  | 41 => [1296317256, 868818508, 516689358, 20385, 328666702, 650840598, 689577932, 382536342, 966533196, 885600667, 390925078, 974924314, 479728663, 768219085, 605624397, 1277176474, 784990287, 194379983, 345440591, 353829327, 362218063, 496504526, 202769103, 1352732622, 659227471, 935922838, 567021646, 219546575, 513279055, 424480974]
  | 42 => [521670038, 1111950543, 236324175, 1120352329, 432871063, 1447183942, 890963407, 387384911, 773457615, 1016868938, 449648535, 404162383, 899352527, 1084043034, 546836814, 298713109, 139395221, 147783957, 555221397, 244711957, 253102415, 261489301, 563614542, 592184085, 269879759, 1176381771, 420938645, 278266901, 1033642956, 1212552142]
  | 43 => [580387989, 429327637, 1042025039, 807017549, 437717711, 483198357, 986252821, 189728405, 734733516, 1134375066, 743114517, 491587477, 958075158, 349049238, 357436367, 303433749, 966461589, 374215318, 1302277323, 206506261, 508367638, 650911437, 1478626511, 525142421, 462884175, 706289613, 1086860747, 328601039, 1882472776, 382602831]
  | 44 => [991632407, 605555221, 479663950, 731450005, 927605912, 399381526, 407767829, 622338253, 1000021271, 874128792, 1514284876, 496440470, 801838358, 362154901, 756613200, 370540752, 248447312, 256836048, 202703440, 575477966, 521601744, 273616021, 529990480, 583863573, 538382543, 907674576, 227869776, 790173334, 818613781, 441320656]
  | 45 => [387319120, 1430540319, 684464846, 969545622, 404096464, 1470170704, 655886032, 941240217, 1690247447, 290391888, 298780624, 1321609548, 563548751, 1388662046, 139460628, 147849364, 253034772, 261423508, 156238356, 466491670, 269812372, 1405437981, 164627220, 726405269, 429265871, 474874772, 743179284, 483269142, 877340824, 1514341524]
  | 46 => [173016340, 1338396318, 340724432, 1011490126, 751568276, 189793812, 500041364, 689445654, 349114645, 294979348, 365889428, 991564309, 374279120, 516821653, 597100564, 525207700, 714609429, 462818384, 793512212, 723001422, 731385040, 1243423767, 223349140, 471208853, 613881551, 479595984, 1083914315, 391056976, 1016737740, 630661326]
  | 47 => [399444500, 407835669, 667749012, 1313284430, 1212685718, 952830740, 1765746199, 567153813, 764941589, 773330325, 916004374, 513152533, 924388244, 932781846, 416222928, 256901201, 265289937, 202637649, 827064785, 273678929, 1125846164, 432997073, 282070292, 378864465, 798497359, 835456404, 387253201, 236192849, 29487, 664213397]
  | 48 => [404030673, 555091281, 1218200603, 1916292765, 592321359, 563480017, 860620369, 290457297, 1003164112, 600711702, 307234641, 966330321, 672600784, 580262037, 466554516, 252971089, 147914771, 1019936915, 680984851, 156303763, 429195795, 1075458456, 278135443, 437586385, 634258195, 1279802137, 1243355797, 689374099, 491717651, 1789216585]
  | 49 => [848827472, 173081747, 588645651, 454363857, 936128205, 1866293571, 189859219, 286524947, 294913683, 1092234007, 374346260, 1008273171, 311691155, 462752721, 605429839, 1184568084, 1109002259, 613812371, 890768465, 1145707541, 622201107, 479530193, 382735252, 1413942609, 550439315, 1570772816, 907546065, 810360085, 399511121, 638982224]
  | 50 => [496309268, 1033449111, 567216659, 1134178509, 790039187, 1041840716, 504698004, 353635091, 941102484, 1237917461, 583996948, 1246306197, 1422334160, 684597269, 424676243, 843910865, 994840401, 949489617, 1966633513, 202571858, 273744082, 1254687058, 210960850, 282133074, 806817043, 387187410, 1355301067, 227738450, 966268820, 403967507]
  | 51 => [815203282, 563414098, 1011620688, 1020015693, 600769746, 571802962, 1690526625, 885861454, 1974210897, 298911186, 1447495250, 307300050, 466622612, 1948914385, 420742994, 751699922, 324079251, 625938195, 475008915, 429131858, 483395794, 269680658, 437518482, 156369170, 278069650, 445907474, 642719056, 164758162, 1008214805, 500171538]
  | 52 => [1108947991, 944575569, 454296466, 596968466, 1377580183, 508562002, 516949138, 181536018, 525342033, 366022931, 294849362, 374408594, 303236626, 613746322, 756421267, 1209680665, 622135058, 198313874, 630529044, 810428367, 932650132, 764807186, 206702738, 1856247505, 781587347, 215091474, 487855953, 789974354, 1604270103, 399575442]
  | 53 => [407965138, 1254770970, 336793170, 1545490633, 986522192, 994909716, 835591828, 798362130, 521409683, 353569426, 529798547, 1629439257, 370346770, 1003296977, 1095514391, 655694161, 1688232517, 806758735, 701441941, 248646546, 433131346, 869142482, 709828756, 815143505, 273812498, 1251619918, 449904723, 210895059, 1259995475, 219283923]
  | 54 => [395510355, 672471059, 227672787, 894311249, 236061523, 1176056342, 1276789580, 680854483, 580125779, 902702160, 999763151, 760153299, 290587987, 466686418, 927864979, 626004562, 420677075, 315754067, 768542419, 776936529, 1229656914, 244451155, 252839891, 873861010, 642783763, 714417872, 269617235, 332531923, 1327115029, 278003729]
  | 55 => [156434577, 739574033, 596902289, 1170997777, 454232531, 340918929, 1430855249, 517014289, 1858223511, 605298513, 756351889, 349307921, 357698131, 542184914, 181601425, 294782225, 1419459150, 303172435, 1271606805, 311559569, 471008785, 940967569, 479400722, 789913809, 198379281, 647235473, 1150827214, 558962386, 1159208211, 206768145]
  | 56 => [391252113, 567352723, 844041427, 399640849, 408030547, 1003364945, 1791240400, 231934353, 1196170899, 584126035, 852434707, 1369061782, 860823443, 806687890, 538121490, 361892369, 869214672, 370281105, 1623678024, 815077714, 709888785, 1690722631, 1285113368, 1293496597, 546511314, 1129134870, 1221332691, 257100689, 554897363, 1028527762]
  | 57 => [672406226, 840241235, 387058705, 999695313, 902762707, 395447441, 403832916, 219218132, 751829332, 760218068, 227607124, 1008087829, 235995860, 2034050257, 1696465748, 865413396, 697574737, 466748372, 634455124, 412225875, 705958355, 420611284, 307430740, 882187346, 714347219, 642850002, 429000148, 324208212, 731121364, 437390993]
  | 58 => [739512081, 261162836, 445777876, 1263285653, 332599313, 1041643029, 915736660, 277940436, 924134548, 756292370, 156499984, 517079184, 340984080, 525468048, 164889104, 659627986, 764674704, 622010450, 349373200, 462558547, 1187845587, 986645392, 173278224, 1087246737, 1405815508, 303105168, 638780688, 311495508, 1916954055, 1104032208]
  | 59 => [319882640, 559023632, 798230160, 957685010, 382929876, 567412496, 496109456, 391320465, 1011823312, 575802452, 399706128, 408094864, 504499412, 584195730, 223611152, 521278481, 693184275, 529665492, 815008144, 538054228, 1830763157, 709956753, 823399697, 1091966353, 1028593875, 718345745, 424872464, 1721581974, 726731408, 735125650]
  | 60 => [1108750868, 433261328, 672342866, 2024087826, 911219283, 1570453200, 1209470676, 378605396, 265554832, 1246571729, 760289041, 571609172, 1217871695, 395381776, 403771604, 1125524114, 944770192, 689120466, 697502992, 1254948949, 626131157, 227541333, 634520021, 235930197, 1427708883, 953156309, 890514067, 412156757, 2007257676, 420548948]
  | 61 => [299107285, 1041564757, 483594836, 1049964497, 315884757, 915670357, 1243036112, 437326676, 932453715, 596772309, 244319829, 252708565, 1167462288, 1414279249, 332662613, 269486037, 940844050, 508762897, 517148816, 613550165, 525535445, 1322069651, 533926996, 827394389, 542310415, 949223567, 1066729743, 164954511, 349438479, 1120867668]
  | 62 => [366215823, 844178962, 374604559, 470880528, 550703504, 173343631, 303039503, 1020267221, 559092368, 852558991, 190121231, 487658256, 1129259475, 2025944482, 382993807, 869336591, 575866511, 391384021, 1318523792, 877725455, 399771535, 512825428, 1028656213, 886120209, 663881743, 215287951, 1037046800, 537988437, 999557391, 1209412306]
  | 63 => [1045433813, 1246638483, 240454031, 735188240, 416552336, 911289426, 424941072, 672276625, 1162819409, 936452947, 848497167, 554768852, 856885903, 751970450, 601037396, 563153679, 1540043667, 944839380, 1548424848, 571543253, 873664341, 386928597, 689048463, 697442961, 395317333, 1070602256, 1033124049, 282397711, 1352086803, 1242965459]
  | 64 => [1041501327, 1481386642, 1049890063, 1620719953, 722607060, 227475542, 642973910, 235864406, 412090838, 923992662, 475273488, 1536754390, 483660117, 299172694, 1330530127, 428872277, 756155350, 315950166, 492050960, 1741248280, 324338902, 445646166, 1204765136, 819080594, 605097615, 252642774, 261031510, 332728022, 517217040, 668143631]
  | 65 => [525600598, 1175783382, 533991567, 1578717134, 835854420, 341117014, 1184172246, 2066037841, 965942160, 638650710, 1129326225, 349503502, 357892238, 165019918, 470811022, 374669838, 1083448464, 286196366, 559157647, 806486798, 1615532559, 982714966, 311362446, 181797902, 1503152591, 495981327, 190186638, 383059214, 1679436243, 823273233]
  | 66 => [584324949, 504366478, 328140302, 198575758, 521148501, 1939828765, 529532686, 840042382, 537922646, 911354707, 735253519, 215353358, 743639182, 936512854, 1771790795, 672205070, 344919510, 416617743, 361696854, 425003406, 752031247, 760424593, 1142169872, 1360415125, 601102805, 1242903570, 1070670224, 441780750, 1033055699, 777194126]
  | 67 => [571480789, 697377876, 378473230, 1749693714, 617882256, 386862806, 1158942550, 458559446, 1259673487, 403639182, 1469517910, 970077714, 915548945, 730927318, 802360334, 932326417, 1276454484, 466947214, 1883786389, 1095830798, 1578649552, 1897750348, 412028302, 588258389, 235798615, 483721431, 1112605015, 1066598871, 290849367, 428806614]
  | 68 => [819135191, 492114518, 437191511, 1003623126, 781262293, 445580247, 324404311, 1318399761, 1326785680, 668206295, 508888407, 517279374, 453971726, 332795790, 1503069655, 534054487, 269354711, 798040149, 1355759763, 277743447, 638584791, 646976598, 676600719, 1548567633, 1100154967, 1732970711, 982660051, 550835414, 357960023, 1116935638]
  | 69 => [877862031, 374734861, 165085325, 814809357, 286130573, 294519309, 1343560975, 302908045, 894642644, 311296781, 655362647, 1816816154, 181863309, 383124493, 903033233, 504302423, 391513229, 919799053, 1297096463, 399905678, 529471574, 1368720781, 198641165, 848365197, 1242842131, 1674326801, 672139021, 207030157, 2032089171, 1024603025]
  | 70 => [752094423, 760481805, 223807629, 416683150, 1251218702, 232196365, 1150492943, 370019927, 1158884820, 777259405, 563026390, 785656080, 1691101584, 1196497494, 609559055, 1402293268, 705698518, 617941517, 970138255, 378407565, 714089813, 1087519315, 386796301, 722475862, 730861271, 395186007, 403574743, 1309950418, 2091088580, 274140045]
  | 71 => [1112680149, 986920977, 995299543, 1998461910, 747637773, 1347431696, 1448038036, 588188813, 1934124184, 411962637, 949039316, 483793166, 596577677, 1540238864, 827592205, 1129459344, 428736600, 290914520, 299303256, 437125592, 307692120, 965816788, 316080856, 1238450322, 974193496, 621744983, 1209212502, 517342168, 797967448, 525736718]
  | 72 => [1473196756, 244122840, 252511576, 542510989, 982590991, 676669071, 269288920, 1481573976, 806356696, 462295181, 877925463, 685049688, 1045628888, 999366870, 886321296, 1863982094, 349636696, 358025432, 823137751, 1297171346, 374802776, 701833686, 1062419601, 1305550094, 165150732, 294453388, 495845644, 302842252, 1313931788, 584454797]
  | 73 => [936641164, 1691181847, 173540108, 735387278, 848300760, 391578508, 856687628, 529402712, 945035223, 328008844, 672072972, 1150434705, 1393836115, 1158819029, 198706572, 1041303052, 680461964, 953422861, 881861462, 207095564, 1293092748, 1494560213, 416746712, 554570893, 223873036, 361564300, 1771579791, 369954264, 898631948, 433524312]
  | 74 => [705635414, 915415566, 441911692, 923804886, 932194959, 579738327, 1347495254, 802499343, 730801622, 1121130125, 739183116, 1640905428, 386730636, 2043107989, 2048816712, 395119372, 403508952, 810880856, 747573208, 1192373519, 1628847060, 948965464, 467078028, 2133078229, 588124376, 2116184269, 1565470095, 772738060, 957357143, 596514957]
  | 75 => [483855500, 1083250957, 789515532, 1381056785, 1146302933, 659950988, 492247437, 1100025356, 2026383318, 437064024, 1108414936, 1821900889, 307757273, 852820313, 316146137, 509018713, 990912215, 324535001, 1037311831, 453837657, 1280450519, 676734478, 542573529, 877986905, 332926604, 1125191436, 260834521, 685114713, 1469329551, 462229516]
  | 76 => [2168420508, 894764505, 277612121, 1016071897, 1607422483, 1477712909, 559351641, 479004633, 1385370840, 831460696, 567743960, 655231065, 374868185, 936713485, 663626327, 718670169, 1402150285, 1070862604, 584520076, 735447513, 302776331, 743833739, 311165195, 512557451, 383255051, 520950540, 1041236619, 391645785, 873399051, 537725657]
  | 77 => [760616920, 408421259, 190383115, 1603610766, 1531989522, 1448150155, 890176779, 769008471, 1087647318, 546114521, 336332171, 970262027, 601294475, 697180429, 416812121, 915343115, 344721291, 353111257, 932124044, 609684825, 369887243, 433588363, 618073561, 1364340694, 240716043, 626467469, 1074804751, 634854104, 1464928651, 1473336723]
  | 78 => [1880649293, 1821860815, 1129584268, 1003827286, 643242840, 651630348, 755894795, 1737904722, 395053707, 819337228, 1922654741, 249105163, 957288281, 764284889, 588061656, 1653950609, 781062233, 1490113362, 1099959179, 596447449, 836115544, 1108357718, 483924108, 1116736523, 660019468, 1360152849, 604834955, 1028990935, 492309771, 613226892]
  | 79 => [1297300239, 500698507, 621615628, 1506872843, 630002009, 445387225, 1800291088, 509088345, 999235288, 316211290, 525861082, 638386522, 324600282, 886440538, 1939415128, 814613210, 1007626455, 894829402, 1322468368, 823006169, 243991514, 252380250, 462163851, 1267807702, 551027930, 269157722, 831400407, 839783513, 470552715, 936773082]
  | 80 => [478938714, 655165146, 1024401880, 1167070425, 358156122, 366544858, 576199948, 727127641, 1339239383, 495716442, 584583386, 1511207822, 1205091983, 285935962, 1519587723, 873340428, 512496139, 671943130, 520884875, 383320074, 529268874, 319488266, 391709066, 680329738, 1892510870, 173671050, 769071193, 182059786, 1356010379, 785851224]
  | 81 => [190448522, 906888202, 688726156, 1473390989, 601359498, 932054282, 554439691, 705498074, 1536378640, 416875914, 562824714, 425264778, 344656986, 940446987, 361432842, 215615370, 433657355, 626527578, 1389568652, 442042378, 232392842, 1590778066, 450432602, 2101807370, 1909281619, 1498557581, 755836504, 651692426, 819402379, 957225817]
  | 82 => [1578322900, 1351685899, 1099903319, 965619085, 772609931, 403376650, 974007949, 587991690, 2026599756, 467209946, 257559306, 1163202522, 1171596172, 1624325462, 1305743450, 1733303385, 982394712, 282725258, 852957323, 668476428, 861346059, 1385250390, 613157898, 1054219609, 2076783575, 428543114, 1833901529, 629935370, 878123531, 1330917389]
  | 83 => [1250954634, 1062607499, 291114506, 517542362, 1015948812, 525931098, 1750086999, 534319834, 685251339, 822943833, 324665435, 1276117211, 903283035, 1284506075, 911671899, 1657878231, 831324891, 693638106, 462095195, 551095946, 1666256650, 260703195, 710411355, 1032724825, 470487050, 341443803, 478872923, 567873674, 2217509540, 1049504600]
  | 84 => [735577563, 349832795, 358221531, 1326454234, 1775260945, 374998875, 1637025755, 1087782670, 1683050708, 1096168589, 671877211, 504039643, 512430346, 890048906, 520816987, 1183781386, 680271755, 383390346, 537594331, 898444888, 391779082, 785907721, 915210377, 400163081, 408551817, 688652809, 697043547, 327811721, 545983195, 601424649]
  | 85 => [995568140, 1129712475, 554369929, 940377097, 802695820, 1578243082, 562758793, 416941321, 730598363, 618207578, 738992651, 344589705, 352978441, 207292041, 579541466, 1091442186, 215680777, 442107785, 747375963, 957164812, 819469018, 232458249, 651757705, 965545563, 1116615000, 1154877705, 973942156, 458888842, 1376798166, 780929417]
  | 86 => [2152077066, 1485910488, 844640012, 587929482, 1242503178, 1934514449, 1037515405, 467274249, 1393566603, 1133382281, 853020379, 660148059, 266013449, 1410341978, 1250895833, 484053083, 1532179416, 1259280522, 613093595, 420088713, 1062679640, 621485402, 1628581900, 1007494539, 428477449, 1838435343, 1448363734, 436866185, 894972044, 2040007945]
  | 87 => [509221514, 646651610, 822873481, 525996379, 299568649, 1071063002, 911741531, 542776074, 1746080475, 928526732, 936915468, 1205211995, 1683106137, 1032661465, 1939210332, 1213595868, 1317994844, 462029276, 333120092, 1465138829, 655033052, 559550089, 252248924, 470421385, 864824153, 478807004, 269026396, 953691225, 1096233996, 277415132]
  | 88 => [1443890524, 1230380298, 881595611, 584717659, 366675420, 752420444, 375064284, 1381319383, 1452292568, 1192101724, 503973852, 978853514, 898377867, 769203978, 285804636, 294193372, 2160537305, 537530889, 383453532, 794366601, 1733444439, 688592731, 319359452, 1687312144, 1469061083, 1255544923, 705363976, 545915016, 1263927560, 327745928]
  | 89 => [173801992, 1477452042, 182190728, 1082993419, 609878792, 562695004, 1280715787, 336135048, 417006600, 811147786, 626661723, 1423246472, 198968584, 579474569, 747312393, 433788297, 965477768, 207357448, 442173064, 827926106, 651824348, 450561800, 224135048, 2107256331, 1401896280, 780864988, 836306952, 240912520, 789257051, 982259337]
  | 90 => [990644488, 1666402958, 587863817, 2076997710, 1054345608, 853088137, 2085361673, 861479818, 797645787, 1141712730, 1939162711, 1674785753, 668600840, 1997957138, 249301640, 878251868, 484118492, 613026568, 2140942347, 411635804, 1582572810, 1150097673, 492507356, 1158493529, 814418824, 676994523, 1347819913, 1875984344, 1691562251, 436800520]
  | 91 => [1205282442, 685383259, 445189256, 1473597070, 526060808, 936980875, 839589851, 291245448, 542839260, 453578248, 693768796, 1372989914, 1049367260, 1964324953, 1443836555, 710546268, 1552954123, 1599358477, 1087906011, 654973833, 1057764235, 1490354269, 333185245, 735707485, 873136605, 470352477, 568004232, 252183261, 881528712, 962134877]
  | 92 => [576394332, 1687228424, 889914333, 487130205, 584781960, 1066149898, 349963485, 358352221, 898307548, 1993307088, 906696284, 680134109, 503907933, 512296669, 931868378, 1359879945, 987301725, 529074141, 1750289367, 537465096, 688525704, 696911965, 302516445, 2127176539, 1146622600, 391907677, 1485783180, 802820872, 601561052, 408685021]
  | 93 => [1729190159, 1649686667, 1099705098, 730472713, 327680007, 609943687, 1155006727, 173867399, 618332679, 1171786461, 1431700103, 626729481, 190644999, 747251163, 755636572, 579404679, 1322714119, 1331114330, 1440093320, 199033991, 361235719, 764028635, 442242568, 2060336601, 207422855, 450627079, 990578311, 789187805, 2110550609, 224200455]
  | 94 => [1574242183, 2177331154, 459017693, 1418605274, 240977927, 861538439, 1792233431, 797579016, 1691617543, 869933961, 660281224, 1700009992, 467405191, 878323675, 1196967052, 1662013527, 1158423561, 886714378, 1465261148, 1473651849, 484182535, 895094493, 257755783, 814354397, 629741704, 1591020295, 419958877, 903491850, 1364671755, 500961501]
  | 95 => [1373058778, 638130568, 646515591, 1678784474, 831134216, 839523932, 1040916188, 445123591, 1049304924, 1787909774, 534514823, 945432923, 542903559, 1087976074, 453513565, 299699591, 1057696347, 308088327, 2194105744, 864686813, 953821915, 1712334601, 551293789, 873081691, 663296904, 2182961038, 744169820, 962213002, 2026924116, 1813058525]
  | 96 => [568073224, 889847902, 478675166, 1351418206, 243728862, 252117598, 1074466695, 341639902, 584850696, 268895070, 1217148554, 1729109384, 277283806, 350028894, 987370845, 786109917, 1423377630, 375194974, 794500744, 1289241689, 1225531144, 940180958, 529008222, 696846046, 1091248136, 1628396374, 1775503198, 285673438, 802886023, 1314395869]
  | 97 => [948572679, 713623646, 310839518, 1163477643, 722018440, 319228254, 1510873181, 956967945, 811278600, 610011614, 1926392080, 1557543306, 562566023, 33734, 973746395, 626786310, 570949766, 173932806, 828047750, 182321670, 579343367, 425525894, 1456933726, 763953926, 772351580, 836445916, 344392582, 352781318, 1141577095, 442305502]
  | 98 => [369558662, 1527645446, 1188633309, 1536048010, 853216350, 1062864262, 861603334, 215877254, 1993430999, 459083102, 869992198, 1007290246, 377949662, 2010203531, 596119134, 386336774, 1317800070, 1205413852, 886773639, 403114246, 1364738010, 1213801480, 1373123931, 1607862662, 1959928968, 814292061, 1687115991, 621288669, 2225092059, 822683016]
  | 99 => [911943772, 249432582, 411504478, 266209926, 937105671, 1712274954, 274598662, 839460488, 1804620504, 428282078, 1813014159, 1183531226, 509417991, 517802886, 1460491096, 526195335, 1406675420, 856235997, 1191906310, 1238966365, 1113205340, 864619654, 1121590023, 2199719174, 719065438, 873009630, 654839174, 727454302, 735841798, 551359198]
  | _ => []

private def checkedBlock (k : ℕ) : Bool :=
  (List.range 30).all fun i => validRow (30 * k + 1 + i) ((rows k).getD i 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_0 : checkedBlock 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_1 : checkedBlock 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_2 : checkedBlock 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_3 : checkedBlock 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_4 : checkedBlock 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_5 : checkedBlock 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_6 : checkedBlock 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_7 : checkedBlock 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_8 : checkedBlock 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_9 : checkedBlock 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_10 : checkedBlock 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_11 : checkedBlock 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_12 : checkedBlock 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_13 : checkedBlock 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_14 : checkedBlock 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_15 : checkedBlock 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_16 : checkedBlock 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_17 : checkedBlock 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_18 : checkedBlock 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_19 : checkedBlock 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_20 : checkedBlock 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_21 : checkedBlock 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_22 : checkedBlock 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_23 : checkedBlock 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_24 : checkedBlock 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_25 : checkedBlock 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_26 : checkedBlock 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_27 : checkedBlock 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_28 : checkedBlock 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_29 : checkedBlock 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_30 : checkedBlock 30 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_31 : checkedBlock 31 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_32 : checkedBlock 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_33 : checkedBlock 33 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_34 : checkedBlock 34 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_35 : checkedBlock 35 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_36 : checkedBlock 36 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_37 : checkedBlock 37 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_38 : checkedBlock 38 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_39 : checkedBlock 39 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_40 : checkedBlock 40 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_41 : checkedBlock 41 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_42 : checkedBlock 42 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_43 : checkedBlock 43 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_44 : checkedBlock 44 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_45 : checkedBlock 45 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_46 : checkedBlock 46 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_47 : checkedBlock 47 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_48 : checkedBlock 48 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_49 : checkedBlock 49 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_50 : checkedBlock 50 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_51 : checkedBlock 51 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_52 : checkedBlock 52 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_53 : checkedBlock 53 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_54 : checkedBlock 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_55 : checkedBlock 55 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_56 : checkedBlock 56 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_57 : checkedBlock 57 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_58 : checkedBlock 58 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_59 : checkedBlock 59 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_60 : checkedBlock 60 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_61 : checkedBlock 61 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_62 : checkedBlock 62 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_63 : checkedBlock 63 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_64 : checkedBlock 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_65 : checkedBlock 65 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_66 : checkedBlock 66 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_67 : checkedBlock 67 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_68 : checkedBlock 68 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_69 : checkedBlock 69 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_70 : checkedBlock 70 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_71 : checkedBlock 71 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_72 : checkedBlock 72 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_73 : checkedBlock 73 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_74 : checkedBlock 74 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_75 : checkedBlock 75 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_76 : checkedBlock 76 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_77 : checkedBlock 77 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_78 : checkedBlock 78 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_79 : checkedBlock 79 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_80 : checkedBlock 80 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_81 : checkedBlock 81 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_82 : checkedBlock 82 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_83 : checkedBlock 83 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_84 : checkedBlock 84 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_85 : checkedBlock 85 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_86 : checkedBlock 86 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_87 : checkedBlock 87 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_88 : checkedBlock 88 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_89 : checkedBlock 89 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_90 : checkedBlock 90 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_91 : checkedBlock 91 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_92 : checkedBlock 92 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_93 : checkedBlock 93 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_94 : checkedBlock 94 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_95 : checkedBlock 95 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_96 : checkedBlock 96 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_97 : checkedBlock 97 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_98 : checkedBlock 98 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_99 : checkedBlock 99 = true := by decide +kernel

private theorem blocks (k : ℕ) (hk : k < 100) : checkedBlock k = true := by
  interval_cases k
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39
  · exact chunk_40
  · exact chunk_41
  · exact chunk_42
  · exact chunk_43
  · exact chunk_44
  · exact chunk_45
  · exact chunk_46
  · exact chunk_47
  · exact chunk_48
  · exact chunk_49
  · exact chunk_50
  · exact chunk_51
  · exact chunk_52
  · exact chunk_53
  · exact chunk_54
  · exact chunk_55
  · exact chunk_56
  · exact chunk_57
  · exact chunk_58
  · exact chunk_59
  · exact chunk_60
  · exact chunk_61
  · exact chunk_62
  · exact chunk_63
  · exact chunk_64
  · exact chunk_65
  · exact chunk_66
  · exact chunk_67
  · exact chunk_68
  · exact chunk_69
  · exact chunk_70
  · exact chunk_71
  · exact chunk_72
  · exact chunk_73
  · exact chunk_74
  · exact chunk_75
  · exact chunk_76
  · exact chunk_77
  · exact chunk_78
  · exact chunk_79
  · exact chunk_80
  · exact chunk_81
  · exact chunk_82
  · exact chunk_83
  · exact chunk_84
  · exact chunk_85
  · exact chunk_86
  · exact chunk_87
  · exact chunk_88
  · exact chunk_89
  · exact chunk_90
  · exact chunk_91
  · exact chunk_92
  · exact chunk_93
  · exact chunk_94
  · exact chunk_95
  · exact chunk_96
  · exact chunk_97
  · exact chunk_98
  · exact chunk_99

theorem OMA.solution : OMA.R_oeis_a257497_R1.H1 := by
  intro n hn hb
  let k := (n - 1) / 30
  let i := (n - 1) % 30
  have hk : k < 100 := by dsimp [k]; omega
  have hi : i ∈ List.range 30 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 30 * k + 1 + i = n := by dsimp [k, i]; omega
  have hv := List.all_eq_true.mp (blocks k hk) i hi
  change validRow (30 * k + 1 + i) ((rows k).getD i 0) = true at hv
  rw [he] at hv
  obtain ⟨hp, hs⟩ := rowResult hv
  exact ⟨fun _ => hp, hs⟩
