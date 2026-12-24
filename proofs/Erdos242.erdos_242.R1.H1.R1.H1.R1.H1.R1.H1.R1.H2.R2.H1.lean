import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2


-- The two congruences mod 840 and 5 leave three possible residues.
private def candidate (n : ℕ) : ℕ :=
  840 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 121 else 361)

private abbrev Row (n : ℕ) : Prop :=
  let p := candidate n
  p.Prime → (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z

-- The low trit chooses a proper factor, an excluded divisor, or a
-- Type I witness. For Type I the next two base-200 digits give m and b.
private def entry (n t : ℕ) : Bool :=
  let p := candidate n
  let u := t / 3
  if t % 3 = 0 then decide (p = 1 ∨ (1 < u ∧ u < p ∧ p % u = 0))
  else if t % 3 = 1 then decide (u % 4 = 3 ∧ ((p+4) % u = 0 ∨ (4*p+1) % u = 0))
  else
    let m := u % 200
    let b := (u / 200) % 200
    let c := u / 40000
    let d := (m*p+1) / (4*b*c)
    decide (b < c ∧ 4*b*c*d = m*p+1 ∧ (b+c) % m = 0)

private theorem entry_sound (n t : ℕ) (h : entry n t = true) : Row n := by
  intro hp hP hQ
  unfold entry at h
  dsimp only at h
  split at h
  · rcases of_decide_eq_true h with h1 | ⟨hu,hl,hdiv⟩
    · exact (hp.ne_one h1).elim
    · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hdiv) with he | he
      · exact (hu.ne he.symm).elim
      · exact (hl.ne he).elim
  · split at h
    · obtain ⟨hd,ha|hb⟩ := of_decide_eq_true h
      · exact (hP _ (Nat.dvd_of_mod_eq_zero ha) hd).elim
      · exact (hQ _ (Nat.dvd_of_mod_eq_zero hb) hd).elim
    · obtain ⟨hbc,he,hm⟩ := of_decide_eq_true h
      exact OMA.Erdos242TypeIFive.of_typeI hp.two_le hbc he (Nat.dvd_of_mod_eq_zero hm)

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x :: xs => entry a x && checkRows (a + 1) xs

private theorem checked {n a : ℕ} (xs : List ℕ)
    (hs : checkRows a xs = true) (lo : a ≤ n) (hi : n < a + xs.length) : Row n := by
  induction xs generalizing a with
  | nil => simp at hi; omega
  | cons x xs ih =>
    rw [checkRows, Bool.and_eq_true] at hs
    rw [List.length_cons] at hi
    by_cases e : n = a
    · subst n
      exact entry_sound a x hs.1
    · exact ih hs.2 (by omega) (by omega)

private def data0 : List ℕ :=
  [3,33,57,87,93,94,123,58,39,3480647,57,129,4080623,177,183,2760611,87,34,213,39,33,34,
   51,237,33,4920623,219,70,1560623,267,93,34,130,130,33,7440623,51,303,159,201,183,87,57,327,
   51,509520695,3480611,39,2040611,213,111,248040635,130,33,34,2760611,339,33,39,57,159,3481295,393,39,34,141,
   9960611,33,249,417,310,94,382,51,7440791,363480647,366840635,123,66361535,70,447,111,453,34,129,141,33,51,
   178,177,33,142,34,250,16440671,51,58,39,58,57,33,4440659,39,69,151080707,130,159,2040611,70,291,
   213,1560623,123,69,411,537,57,543,393,33]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part0 (n : ℕ) (lo : 0 ≤ n) (hi : n ≤ 119) : Row n :=
  checked data0 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data120 : List ℕ :=
  [34,58,4080623,33,51,39,5640611,382,87,123,34,573,69,33,2760611,309,39,93,51,249,129,39,
   597,19680647,183,111,51,260880647,70,34,291,219,33,34,11040695,58,33,202,70,633,214,111,130,34,
   39,141,33,303,145080635,22560623,321,142,69,57,249,39,15720611,87,58,25080623,39,57,69,18360635,1560623,33,
   34,2040611,687,33,87,34,111,2760611,13560659,202,34,51,16680623,33,123,69,4080623,39,717,322,141,447,
   723,2040611,381,7080611,201,57,39,87,93,70,33,39,58,214,33,183,309,753,51,58,34,501,
   57,213,33,579,70,123,250,8520611,57,10440635]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part120 (n : ℕ) (lo : 120 ≤ n) (hi : n ≤ 239) : Row n :=
  checked data120 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data240 : List ℕ :=
  [51,69,39,94,94,219,70,1198440635,51,339,633,33,123,39,82680647,33,111,94,39,807,237,321,
   213,813,87,33,177,58,309,129,57,34,111,33360695,70,4080623,327,51,538,1356840635,9960611,39,843,93,
   33,34,687,57,33,2040611,34,51,39,669,573,57,267,39,33,51,501,1560623,87,111,34,3724259,
   141,717,417,93,69,849,597,10680647,34,579,19081271,33,34,489,39,33,142,93,771,731160635,58,57,
   51,454,13801319,33,3480611,9120623,267,310,39,250,17520623,69,303,453,51,382,57,418,933,141,12840611,58,
   33,87,57,70,33,70,159,634,123,39]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part240 (n : ℕ) (lo : 240 ≤ n) (hi : n ≤ 359) : Row n :=
  checked data240 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data360 : List ℕ :=
  [34,129,2040611,94,33,70,310,111,202,831,39,84720623,250,142,381,39,93,94,159,51,183,58,
   130,33,57,8160671,4560719,33,249,69,598,58,993,51,34,339,202,33,39,418,291,51,93,843,
   142680707,453,183,4920611,69,39,2760611,471,70,201,39,9120623,33,177,1560623,519,33,2037480647,537,249,159,83409839,
   303,417,543,94,33,633,219,528601319,70,1047,34,39,87,130,58,57,178,177,51,321,123,141,
   39,33,34,87,51,33,202,393,94,681,57,34,591,1077,1560623,33,219,1047960635,57,411,238,93,
   303,129,1458960623,202,18120659,213,39,69,111,471]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part360 (n : ℕ) (lo : 360 ≤ n) (hi : n ≤ 479) : Row n :=
  checked data360 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data480 : List ℕ :=
  [58,51,33,34,669,250,33,39,141,807,129,321,39,519,111,51,33,237,57,201,7440623,202,
   34,51,6360611,58,3480611,2040611,141,93,183,393,717,1137,699,33,34,69,723,33,58,34,70,57,
   754,87,39,69,489,33,4920611,39,51,309,4920623,453,213,159,87,2640671,1560623,1167,8520611,142,177,771,
   51,214,33,1041,70,5302201319,33,7440623,39,57,250,327,34,34,70,9120623,33,87,237,39,249,322,
   130,123,39,1285560635,57,4080623,921,1203,4440659,309,34,669,57,33,321,51,142,33,69,501,93,111,
   5640611,381,34,39,177,33,69,51,1227,18360635]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part480 (n : ℕ) (lo : 480 ≤ n) (hi : n ≤ 599) : Row n :=
  checked data480 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data600 : List ℕ :=
  [129,267,93,327,39,51,44760635,831,291,39,5640611,34,57,1560623,33,69,94,382,33,129,177,123,
   573,54600659,34,87,58,1257,33,57,212761415,70,39,1263,51,142,111,57,238,3007859,130,70,201,39,
   843,939,381,33,39,141,87,33,537,34,447,69,51,213,34,1483560635,543,33,502,322,1293,69,
   58,34,58,57,19680647,39,249,580680635,159,993,1137,34,687,10921295,33,93,39,219,33,51,57,39,
   213,1317,34,291,123,183,33,93,159,327,70,51,111,13080635,202,418,573,921,11040695,51,94,879,
   39,2040611,87,33,34,775440671,111,33,3480647,34]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part600 (n : ℕ) (lo : 600 ≤ n) (hi : n ≤ 719) : Row n :=
  checked data600 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data720 : List ℕ :=
  [1347,39,94,58,69,417,39,33,4920623,129,501,5640611,291,34,69,393,51,87,12480647,597,951,31800659,
   159,57,123,142,33,111,93,39,33,57,34,69,11640623,381,34,34,51,1383,33,10440635,418,10680611,
   250,39,321,70,1077,70,141,177,183,303,93,94,34,4080623,9960611,33,34,178,58,33,88080623,129,
   87,51,39,519,141,305400659,633,33,453,634,849,177,70,39,57,51,94,69,39,58,1389,130,
   57,51,1011,111,33,699,1263,123,33,598,34,1150,1437,214,69,34,87,142,33,39,94,3480611,
   267,178,34,159,879,250,70,58,39,58]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part720 (n : ℕ) (lo : 720 ≤ n) (hi : n ≤ 839) : Row n :=
  checked data720 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data840 : List ℕ :=
  [57,93,309,39,417,33,34,1041,393,33,123,34,51,12840611,58,159,34,57,111,33,51,1473,
   69,130,310,57,39,93,267,47760623,141,753,69,87,37680623,687,183,39,33,34,44040671,93,33,633,
   327,1149,87,4080623,670,51,1497,69,33,1299,579,70,58,57,177,291,31800659,159,219,51,393,39,
   4406040635,70,34,597,447,33,34,1347,57,33,39,70,1203,58,9120623,39,57,2040611,238,33,1527,339,
   502,183,327,69,42120635,2867280647,93,94,411,237,111,1401,51,69,214,294601319,33,34,303,30840731,33,26760623,
   471,58,2040611,58,51,39,9960611,1390,33,537]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part840 (n : ℕ) (lo : 840 ≤ n) (hi : n ≤ 959) : Row n :=
  checked data840 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data960 : List ℕ :=
  [39,94,51,598,490,7440623,591,4080623,58,111,1563,57,381,87,93,29280623,339,33,753,57,4762440635,33,
   291,39,310,9120623,70,129,453,4080623,123,33,159,58,39,597,83880707,34,87,39,69,1137,963120671,2040611,
   3480647,51,129,34,58,1119,33,57,519,51,33,22560623,201,489,682,33720611,267,34,39,291,33,58,
   4920623,93,57,69,34,2760611,303,39,1047,537,57,394,39,3191280647,1191,8880647,51,33,201,70,1623,33,
   939,111,382,591,141,93,411,70,51,33,142,183,87,39,309,34,51,58,807,93,57,69,
   51720611,10440635,39,339,70,177,33,39,142,69]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part960 (n : ℕ) (lo : 960 ≤ n) (hi : n ≤ 1079) : Row n :=
  checked data960 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1080 : List ℕ :=
  [33,1059,831,213,130,57,34,321,501,219,33,4080623,994,51,94,771,123,267,69,1371,39,447,
   201,23280647,202,382,34,51,127667483,33,34,39,183,33,213,51,39,310,322,250,93,219,58,33,
   1227,57,543,2040611,393,34,394,70,58,321,87,129,381,723,69,39,6360611,3007859,33,34,51,4920611,
   33,87,69,490,39,159,141,669,5640611,39,33,1707,51,2760611,93,238,34,1509,58,1713,51,69,
   142,1119,249,70,87,159,237,33,34,3480611,39,33,4920611,1689,57,70,123,34,34,94,2760611,33,
   291,111,813,141,39,51,58,4920611,1560623,57]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1080 (n : ℕ) (lo : 1080 ≤ n) (hi : n ≤ 1199) : Row n :=
  checked data1080 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1200 : List ℕ :=
  [831,36840623,3480611,543,58,34,12480647,57,33,51,1191,327,33,93,1149,382,5910840635,39,34,123,591,87,
   33,2166480671,321,574,178,574,39,717,1437,501,921,39,87,454,69,1560623,34,57,94,33,183,993,
   1011,33,51,453,669,303,130,34,177,93,5640611,33,39,327,202,87,51,417,70,8880647,57,1560623,
   339,39,51,70,382,111,39,291,33,237,69,573,33,933,94,70,1797,10440635,789,34,69,267,
   33,411,1803,851280647,50526683,141,34,39,57,51,1347,1671,57840623,129,111,201,34,69,39,33,87,1329,
   159,33,814,57,291,339,771,1497,34,51]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1200 (n : ℕ) (lo : 1200 ≤ n) (hi : n ≤ 1319) : Row n :=
  checked data1200 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1320 : List ℕ :=
  [417,33,130,130,4080623,810360635,2760611,213,177,31560635,6465240635,70,93,1047,39,303,597,879,70,17520623,33,34,
   123,1560623,33,39,87,411,51,238,39,327,58,57,33,69,7110635,447,426480647,123,34,1174680635,51,202,
   267,687,111,489,214,1857,51,309,37680647,33,69,58,2760611,33,57,303,21480611,50040635,111,1059,39,993,
   94,33,213,39,70,579,58,129,1101,87,33245435,4080623,238,51,70,202,267,1293,13560659,100200659,33,34,
   87,753,33,237,39,51,69,15720635,1563,34,201,249,33,51,1893,39,69,93,771,57,39,177,
   123,382,1461,87,141,57,1437,1560623,831,33]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1320 (n : ℕ) (lo : 1320 ≤ n) (hi : n ≤ 1439) : Row n :=
  checked data1320 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1440 : List ℕ :=
  [573,453,1041,33,63240635,237,201,70,4080623,1299,51,39,94,33,321,397680647,5640611,519,6360611,70,309,564840635,
   39,3480611,51,123,94,39,1923,159,1569,130,33,579,58,141,33,111,183,177,850,291,87,69,
   57,23640611,33,843,1119,58,39,159,57,69,1138,87,537,25325435,20040611,1329,502,39,34,129,183,33,
   39,43080647,130,33,789,250,69,2040611,543,51,633,381,93,33,87,393,129,51,57,34,70,219,
   70,39,142,519,93,2760611,238,1059,5640611,159,33,34,39,57,33,130,34,39,58,20760611,447,57,
   1383,1977,33,123,267,951,754,591,34,129]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1440 (n : ℕ) (lo : 1440 ≤ n) (hi : n ≤ 1559) : Row n :=
  checked data1440 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1560 : List ℕ :=
  [598,1983,69,58,291,178,51,65880635,39,87,538,33,537,2760611,51,33,1078,34,58,39,178,57,
   87,2760611,39,33,94,1293,111,501,1041,142,597,1560623,1509,58,418,70,57,1389,130,213,202,51,
   33,123,57,39,33,2640671,34,93,94,24240623,34,34,141,51,33,201,58,69,142,39,753,51,
   921,7080611,159,1317,4080623,69,129,249,393,111,141,33,57,579,1563,33,591,34,1707,849,39,201,
   237,144893483,69,33,58,130,51,57,87,39,1839,16440611,687,183,39,57,70,94,70,34,51,87,
   33,34,130,214,33,22920611,51,58,93,933]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1560 (n : ℕ) (lo : 1560 ≤ n) (hi : n ≤ 1679) : Row n :=
  checked data1560 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1680 : List ℕ :=
  [309,34,177,922,33,39,1371,183,129,718,69,951,58,1893,87,57,39,633,934,111,69,39,
   454,33,93,51,2073,33,1167,58,130,123,57,879,34,111,141,33,93,51,57,2760611,213,34,
   39,1641,537,51,123,321,250,753,501,34,381,39,33,417,5640611,2040611,33,717,34,87,1560623,70,
   111,34,15720611,237,33,339,57,213,6360611,2103,51,141,411,69,250,129,1714,39,453,202,34,10440635,
   573,33,51,93,291,33,39,321,814,57,51,39,129,87,130,33,8160671,2611320695,489,159]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1680 (n : ℕ) (lo : 1680 ≤ n) (hi : n ≤ 1787) : Row n :=
  checked data1680 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 0 ≤ n) (hi : n ≤ 1787) : Row n := by
  by_cases h0 : n ≤ 119
  · exact part0 n (by omega) h0
  by_cases h120 : n ≤ 239
  · exact part120 n (by omega) h120
  by_cases h240 : n ≤ 359
  · exact part240 n (by omega) h240
  by_cases h360 : n ≤ 479
  · exact part360 n (by omega) h360
  by_cases h480 : n ≤ 599
  · exact part480 n (by omega) h480
  by_cases h600 : n ≤ 719
  · exact part600 n (by omega) h600
  by_cases h720 : n ≤ 839
  · exact part720 n (by omega) h720
  by_cases h840 : n ≤ 959
  · exact part840 n (by omega) h840
  by_cases h960 : n ≤ 1079
  · exact part960 n (by omega) h960
  by_cases h1080 : n ≤ 1199
  · exact part1080 n (by omega) h1080
  by_cases h1200 : n ≤ 1319
  · exact part1200 n (by omega) h1200
  by_cases h1320 : n ≤ 1439
  · exact part1320 n (by omega) h1320
  by_cases h1440 : n ≤ 1559
  · exact part1440 n (by omega) h1440
  by_cases h1560 : n ≤ 1679
  · exact part1560 n (by omega) h1560
  exact part1680 n (by omega) hi

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro p hp h24 h840 h11 h13 hP hQ h5 h5b hn hlt
  clear h24 h11 h13 h5b hn
  have he : ∃ n ≤ 1787, candidate n = p := by
    have hr : p%840 = 1 ∨ p%840 = 121 ∨ p%840 = 361 := by omega
    rcases hr with h | h | h
    · refine ⟨3*(p/840), by omega, ?_⟩
      unfold candidate
      split_ifs <;> omega
    · refine ⟨3*(p/840)+1, by omega, ?_⟩
      unfold candidate
      split_ifs <;> omega
    · refine ⟨3*(p/840)+2, by omega, ?_⟩
      unfold candidate
      split_ifs <;> omega
  obtain ⟨n, hn, rfl⟩ := he
  exact interval n (Nat.zero_le _) hn hp hP hQ
