import OMAReductions.R_oeis_a066868_R2_H1_R1

-- Reduction oeis-a066868.R2.H1.R1.H2.R1 of step oeis-a066868.R2.H1.R1.H2
-- Credit: @k-karthik-pai

/- For every shift we find a surviving prefix of length at most 260 for the
entire primorial through 37. We check just 210 rows of nine indices.
Their pairwise differences of prefix sums are units at every prime from
11 through 37. Each of these eight primes can remove at most one index.

For larger primes the two remaining tasks are finding a second survivor
without imposing a color, and handling the exceptional case when the
first two survivors have the same color. Both are necessary. -/

namespace OMA.R_oeis_a066868_R2_H1_R1_H2_R1
open OMA.S_oeis_a066868 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351434
-- The enumeration via Nat.count and Nat.nth_count follows #250611 and #211780.
-- Here each gap is checked separately, with an explicit table of cumulative sums.
private theorem primeCriterion (m : ℕ) :
    (if 172 < m ∧ m < 29929 then decide (m.Coprime (Nat.factorial 172))
     else decide m.Prime) = true ↔ m.Prime := by
  split
  · rename_i h
    rw [decide_eq_true_eq]
    refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt h.1⟩
    have hm := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
    have := Nat.pow_le_pow_left (show 173 ≤ m.minFac by omega) 2
    omega
  · simp only [decide_eq_true_eq]

private theorem enumerate (test : ℕ → Bool) (ht : IsSafePrime = fun m => test m = true)
    (x s : ℕ → ℕ) (h0 : s 0 = 0)
    (scan : ∀ i : ℕ, i < 260 →
      let lo := if i = 0 then 0 else x i + 1
      let q := x (i+1)
      lo ≤ q ∧ test q = true ∧ s (i+1) = s i + q ∧
        ∀ t < q-lo, test (lo+t) = false) :
    ∀ k ≤ 260, ∑ i ∈ range k, Nat.nth IsSafePrime i = s k := by
  rw [ht]
  let P := fun m => test m = true
  let lo := fun i => if i = 0 then 0 else x i + 1
  have aux (k : ℕ) (hk : k ≤ 260) : Nat.count P (lo k) = k ∧
      ∑ i ∈ range k, Nat.nth P i = s k := by
    induction k with
    | zero => simp [lo, h0]
    | succ i ih =>
      obtain ⟨hc,hs⟩ := ih (by omega)
      obtain ⟨hle,hx,he,hgap⟩ := scan i hk
      change lo i ≤ x (i+1) at hle
      have hz : Nat.count (fun t => P (lo i + t)) (x (i+1) - lo i) = 0 := by
        apply Nat.count_iff_forall_not.mpr
        intro t ht' e
        have hfalse : test (lo i + t) = false := hgap t ht'
        exact Bool.false_ne_true (hfalse.symm.trans e)
      have cx : Nat.count P (x (i+1)) = i := by
        have h := Nat.count_add P (lo i) (x (i+1) - lo i)
        rw [Nat.add_sub_of_le hle, hz, hc, add_zero] at h
        exact h
      have hq : P (x (i+1)) := hx
      have nx : Nat.nth P i = x (i+1) := by
        have nx0 := Nat.nth_count hq
        rw [cx] at nx0
        exact nx0
      constructor
      · rw [show lo (i+1) = x (i+1)+1 by simp [lo], Nat.count_succ, if_pos hq, cx]
      · rw [Finset.sum_range_succ, hs, nx, he]
  exact fun k hk => (aux k hk).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem prefixTable :
    ∃ s : ℕ → ℕ, (∀ k ≤ 260, ∑ i ∈ range k, Nat.nth IsSafePrime i = s k) ∧
    ∀ a < 210, ∃ u : ℕ → ℕ, (∀ j < 9, 1 ≤ u j ∧ u j ≤ 260 ∧ (a + s (u j)).Coprime 210) ∧
      ∀ j < 9, ∀ i < j, (s (u j) - s (u i)).Coprime 35336848261 := by
  let primeTest := fun m : ℕ =>
    if 172 < m ∧ m < 29929 then decide (m.Coprime (Nat.factorial 172)) else decide m.Prime
  let test := fun q : ℕ => q % 2 == 1 && primeTest ((q-1)/2) && primeTest q
  have ht : IsSafePrime = fun m => test m = true := by
    funext q
    apply propext
    simp only [test, Bool.and_eq_true, beq_iff_eq, primeTest, primeCriterion]
    constructor
    · rintro ⟨hp,r,hr,rfl⟩
      exact ⟨⟨by omega, by rwa [show (2*r+1-1)/2=r by omega]⟩,hp⟩
    · rintro ⟨⟨ho,hr⟩,hq⟩
      exact ⟨hq,_,hr,by omega⟩
  let xs : Array ℕ := #[
      0, 5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587,
      719, 839, 863, 887, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1439, 1487, 1523, 1619, 1823,
      1907, 2027, 2039, 2063, 2099, 2207, 2447, 2459, 2579, 2819, 2879, 2903, 2963, 2999, 3023,
      3119, 3167, 3203, 3467, 3623, 3779, 3803, 3863, 3947, 4007, 4079, 4127, 4139, 4259, 4283,
      4547, 4679, 4703, 4787, 4799, 4919, 5087, 5099, 5387, 5399, 5483, 5507, 5639, 5807, 5879,
      5927, 5939, 6047, 6599, 6659, 6719, 6779, 6827, 6899, 6983, 7079, 7187, 7247, 7523, 7559,
      7607, 7643, 7703, 7727, 7823, 8039, 8147, 8423, 8543, 8699, 8747, 8783, 8819, 8963, 9467,
      9587, 9743, 9839, 9887, 10007, 10079, 10103, 10163, 10343, 10463, 10559, 10607, 10667, 10799,
      10883, 11003, 11279, 11423, 11483, 11699, 11807, 12107, 12203, 12227, 12263, 12347, 12527,
      12539, 12647, 12659, 12899, 12983, 13043, 13103, 13127, 13163, 13523, 13799, 13967, 14087,
      14159, 14207, 14243, 14303, 14387, 14423, 14699, 14867, 15083, 15287, 15299, 15383, 15647,
      15683, 15767, 15803, 16139, 16187, 16223, 16487, 16547, 17027, 17327, 17387, 17483, 17903,
      17939, 18059, 18119, 18443, 18587, 18743, 18839, 18947, 18959, 19079, 19259, 19379, 19583,
      20123, 20183, 20327, 20507, 20543, 20627, 20663, 21059, 21179, 21227, 21383, 21419, 21467,
      21563, 21599, 21767, 22343, 22643, 22739, 22787, 22943, 23039, 23099, 23159, 23399, 23567,
      23603, 23627, 23663, 23819, 23879, 24023, 24083, 24203, 24239, 24407, 24527, 24659, 25307,
      25343, 25583, 25643, 25799, 25847, 25919, 26003, 26099, 26459, 26627, 26903, 26927, 27107,
      27239, 27299, 27527, 27767, 27803, 27827, 28019, 28163, 28307, 28319, 28499, 28607, 28643,
      28979, 29123, 29243, 29339, 29399]
  let sums : Array ℕ := #[
      0, 5, 12, 23, 46, 93, 152, 235, 342, 509, 688, 915, 1178, 1525, 1884, 2267, 2734, 3213, 3716,
      4279, 4866, 5585, 6424, 7287, 8174, 9157, 10176, 11363, 12646, 13953, 15272, 16639, 18078,
      19565, 21088, 22707, 24530, 26437, 28464, 30503, 32566, 34665, 36872, 39319, 41778, 44357,
      47176, 50055, 52958, 55921, 58920, 61943, 65062, 68229, 71432, 74899, 78522, 82301, 86104,
      89967, 93914, 97921, 102000, 106127, 110266, 114525, 118808, 123355, 128034, 132737, 137524,
      142323, 147242, 152329, 157428, 162815, 168214, 173697, 179204, 184843, 190650, 196529,
      202456, 208395, 214442, 221041, 227700, 234419, 241198, 248025, 254924, 261907, 268986,
      276173, 283420, 290943, 298502, 306109, 313752, 321455, 329182, 337005, 345044, 353191,
      361614, 370157, 378856, 387603, 396386, 405205, 414168, 423635, 433222, 442965, 452804,
      462691, 472698, 482777, 492880, 503043, 513386, 523849, 534408, 545015, 555682, 566481,
      577364, 588367, 599646, 611069, 622552, 634251, 646058, 658165, 670368, 682595, 694858,
      707205, 719732, 732271, 744918, 757577, 770476, 783459, 796502, 809605, 822732, 835895,
      849418, 863217, 877184, 891271, 905430, 919637, 933880, 948183, 962570, 976993, 991692,
      1006559, 1021642, 1036929, 1052228, 1067611, 1083258, 1098941, 1114708, 1130511, 1146650,
      1162837, 1179060, 1195547, 1212094, 1229121, 1246448, 1263835, 1281318, 1299221, 1317160,
      1335219, 1353338, 1371781, 1390368, 1409111, 1427950, 1446897, 1465856, 1484935, 1504194,
      1523573, 1543156, 1563279, 1583462, 1603789, 1624296, 1644839, 1665466, 1686129, 1707188,
      1728367, 1749594, 1770977, 1792396, 1813863, 1835426, 1857025, 1878792, 1901135, 1923778,
      1946517, 1969304, 1992247, 2015286, 2038385, 2061544, 2084943, 2108510, 2132113, 2155740,
      2179403, 2203222, 2227101, 2251124, 2275207, 2299410, 2323649, 2348056, 2372583, 2397242,
      2422549, 2447892, 2473475, 2499118, 2524917, 2550764, 2576683, 2602686, 2628785, 2655244,
      2681871, 2708774, 2735701, 2762808, 2790047, 2817346, 2844873, 2872640, 2900443, 2928270,
      2956289, 2984452, 3012759, 3041078, 3069577, 3098184, 3126827, 3155806, 3184929, 3214172,
      3243511, 3272910]
  let x := fun i : ℕ => xs[i]!
  let s := fun i : ℕ => sums[i]!
  let gap := fun i : ℕ =>
    let lo := if i = 0 then 0 else x i + 1
    let q := x (i+1)
    decide (lo ≤ q ∧ test q = true ∧ s (i+1) = s i + q) &&
      ((List.range (q-lo)).all fun t => decide (test (lo+t) = false))
  have gaps : ∀ b : Fin 26, ((List.range 10).all fun t => gap (b.val*10+t)) = true := by
    intro b
    fin_cases b <;> decide +kernel
  refine ⟨s, enumerate test ht x s (by decide +kernel) ?_, ?_⟩
  · intro i hi
    have g := List.all_eq_true.mp (gaps ⟨i/10, by omega⟩) (i%10)
      (List.mem_range.mpr (Nat.mod_lt i (by decide)))
    change gap (i/10*10 + i%10) = true at g
    rw [show i/10*10 + i%10 = i by omega] at g
    simp only [gap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at g
    exact ⟨g.1.1,g.1.2.1,g.1.2.2,g.2⟩
  -- Nine 1-based indices packed into consecutive nine-bit fields in each row.
  · let rows : Array ℕ := #[
      1064057146570040699269635, 700221076737513910970370, 1187023539515885451756053,
      1106567652000221622184970, 1111593613908138124912135, 1145030013409457940210690,
      1225116753111682719164931, 1116566473522378175959042, 1044742575593143006922241,
      1220569683791484957521930, 1045426007254887652146693, 1088047446126801049364482,
      1055036257571173439384073, 1144993014373686442464260, 1006908305261307563345409,
      1220421387779017648642052, 1101928422283065349132805, 993544270986987660917768,
      1064500772671810636093955, 1059843164463034442719234, 1045665058250950068406787,
      955469576966780651331594, 1225319776723057465641483, 1144660503688602021043238,
      922311174818281512243715, 1097714116126198454036482, 837013899158072010744331,
      1154290460064296729059332, 1215099052145427523342859, 1134975854609190717766658,
      1064057146147687572976131, 1182661626125462028704776, 1215782122741153868812801,
      1211069540220236007487492, 1102149240878108694560261, 1135270820256431053219842,
      1168115376259294309927427, 1040878867071302382918664, 1044742575593143006922241,
      1163032810926391275557894, 1187411139707438081785367, 1088140256517231226135554,
      1064445179180005314021901, 719110254438616608548868, 1035943480221811604720131,
      671777243831097445848070, 1111650289814033365513741, 1201421604280907385027590,
      837383556165938639540737, 1059823240538282960363522, 1035833124579494089984515,
      1069121518629425707488260, 1187428828580138342691347, 1002989399279513578255374,
      1111483726425355095118343, 1144993014373686442464260, 1092833599656134588499457,
      1069287179038108952833028, 1159020984568361667798535, 1135363344323470428228610,
      922644514939906053392899, 1097714442572306968487938, 1215301604278644227975691,
      1021951785453538127124484, 1187430019295716357469701, 1220217861742928861338632,
      1036110690784949262128653, 1069287178542230014011394, 837013358726116726284811,
      1040694328984613734585350, 913125996689475949606405, 1230199173485524648213506,
      1205931164524288037115405, 1096568144869612198054926, 1215781365219691128423937,
      983730530234446995000324, 875143500008992713480709, 1220551311425110115640322,
      837383556165938639540737, 1173178917047616141794312, 1045665058250950068406787,
      1069121518629425707488260, 1225411252360667402104343, 1135364030350006689483802,
      1149706246249673087259139, 860819621565781752946692, 1149558164370262571878915,
      738001235199701978983430, 969868180756100580385293, 1145030304596145994743810,
      1168428970904286762635779, 1097491887124773300348930, 1092575561551389871313409,
      1125678478083089335064586, 1187430019292823965431301, 1135270172161946444375042,
      1205931201610406142699015, 1040879479209695182338050, 1006908305261307563345409,
      823114764980961689477126, 1159020985131727964614163, 1088140256517231226135554,
      913033761699714497780233, 1144956336841301808913412, 1035943480221811604720131,
      1220422003442448760070148, 1045038122282950130413073, 889264789652740817055752,
      1064500772671810636093955, 1059842335800703006547970, 1149687656377370384033289,
      1069121518629425707488260, 1215468528796138273511947, 1002989399279513578255374,
      1111502172257249160596995, 1144494230014789328841742, 1044741602252261224613377,
      1040916662619411781787652, 1073575667921782949297681, 1230032827540805942525954,
      1168060036027073179161091, 719110254438616608548868, 1187557955788107512840727,
      1068899400602535367022596, 1168485139521357880776203, 1135270172161946444375042,
      1149447126296125968755203, 1040878542813366162825218, 1186948526995475589761539,
      1163032810926391275557894, 1225133973466665109958163, 1003044849011145322298370,
      1206503446780562187245063, 1144992906140648022217732, 1092187710564939078043137,
      1220421387779017648642052, 1101928422283480081912325, 1201421604280907385027590,
      1111556466808144834346505, 1172828753451829909531664, 1045665058250950068406787,
      1069287504072313268621316, 1102076102561314294218259, 1145030556589783200052238,
      1111169409934351582642691, 1144844465101227196685316, 1092907168484374405187073,
      1163864320590395712482308, 1159020984568361667798535, 1106770493987524724136968,
      922644516631230616441347, 841892287678136310573058, 1092575561551389871313409,
      1021951785453538127124484, 1215801363668663506060805, 1135418395055100299067394,
      1149558275559209700698627, 1040620612725053935594510, 1044742575593143006922241,
      993304427070406457303046, 913180759615416568659461, 1191939218051554799009794,
      1178095714238653033361927, 1144993014373687793030148, 676379544524167253854723,
      671684144575175512822790, 1168577591808420772334097, 889264789652740817055752,
      1036202456338070605402627, 1059842335800703006547970, 1045665058250950068406787,
      1182420447035357573174282, 1215468528796138273511947, 1135086571455928076353562,
      1111502172257249160596995, 1097714116126198454036482, 1044742575593143006922241,
      1220311105537354890223620, 969868180756100580385293, 1134975854609190717766658,
      922273632670913629265417, 1040879479209695182338050, 1187558604309757217221129,
      1012230461525937046432772, 940979389316568622841349, 1201606071721230002035718,
      1149558275559209700698627, 1040878542813366162825218, 1007074362127925826553345,
      1021970198073722740940812, 1168577591812410535862801, 822966975137618932540424,
      912922432716925899119113, 1144992906140648022217732, 1092575561551389871313409,
      983730530234446995000324, 875143500008992713480709, 1220551311425110115640322,
      1064537232754738963163651, 1144845547942759765675010, 1149577371948897868188163,
      1078510767882039499164676, 1215468528796138273511947, 1192217003460601797719066,
      1111502172257249160596995, 946266058627769108009988, 1044741602252261224613377,
      1040916662619411781787652, 1073575667921782949297681, 1230031746606526629429250]
    let idx := fun a j : ℕ => (rows[a]! >>> (9*j)) % 512
    let row := fun a : ℕ => (List.range 9).all fun j =>
      decide (1 ≤ idx a j ∧ idx a j ≤ 260 ∧ (a+s (idx a j)).Coprime 210) &&
        ((List.range j).all fun i => decide ((s (idx a j) - s (idx a i)).Coprime 35336848261))
    have rowsOK : ∀ b : Fin 21, ((List.range 10).all fun t => row (b.val*10+t)) = true := by
      intro b
      fin_cases b <;> decide +kernel
    intro a ha
    have g := List.all_eq_true.mp (rowsOK ⟨a/10, by omega⟩) (a%10)
      (List.mem_range.mpr (Nat.mod_lt a (by decide)))
    change row (a/10*10 + a%10) = true at g
    rw [show a/10*10 + a%10 = a by omega] at g
    simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at g
    exact ⟨idx a, fun j hj => (g j hj).1, fun j hj => (g j hj).2⟩

/- A uniform finite bound for the sieve through 37, for every translation. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem sieve37 (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 260 ∧
      (n + ∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime (primorial 37) := by
  obtain ⟨s,hs,rows⟩ := prefixTable
  let a := n % 210
  obtain ⟨u,hu,hpair⟩ := rows a (Nat.mod_lt _ (by decide))
  have wheel (j : Fin 9) : (n + s (u j.val)).Coprime 210 := by
    have h := (hu j.val j.isLt).2.2
    change Nat.gcd _ 210 = 1 at h ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec 210 (n + s (u j.val))]
    rw [Nat.gcd_comm, Nat.gcd_rec 210 (a + s (u j.val))] at h
    simpa only [a, Nat.add_mod, Nat.mod_mod] using h
  let T := (range 38).filter fun q => q.Prime ∧ ¬ q ∣ 210
  have size : T.card < 9 := by decide +kernel
  have dvd : ∀ q ∈ T, q ∣ 35336848261 := by decide +kernel
  by_contra! fail
  have blocked (j : Fin 9) : ∃ q : ↥T, q.val ∣ n + s (u j.val) := by
    obtain ⟨lo,hi,_⟩ := hu j.val j.isLt
    have h := fail (u j.val) lo hi
    rw [hs _ hi] at h
    obtain ⟨q,hq,hx,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hle := hq.dvd_primorial_iff.mp hd
    have hn : ¬ q ∣ 210 := fun he =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hx,he⟩) (wheel j)
    exact ⟨⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hn⟩⟩,hx⟩
  choose f hf using blocked
  have clash (i j : Fin 9) (hij : i < j) (he : f i = f j) : False := by
    have di := hf i
    rw [he] at di
    have dd : (f j).val ∣ s (u j.val) - s (u i.val) := by
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub (hf j) di
    have hq := (mem_filter.mp (f j).property).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨(f j).val,hq,dd,dvd _ (f j).property⟩) (hpair j.val j.isLt i.val hij)
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using size)
  exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h he) (fun h => clash j i h he.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/278816
-- Adapt the CRT argument there to use the bounded sieve, then minimality of i.
theorem separate37 {p : ℕ} (hp : p.Prime) (hle : p ≤ 37) (a : ℕ) :
    let S := fun k => ∑ t ∈ range k, Nat.nth IsSafePrime t
    let hit := fun k => 1 ≤ k ∧ (a+S k).Coprime (primorial (p-1))
    ∀ i : ℕ, (∀ t : ℕ, hit t → i ≤ t) →
      ∃ j : ℕ, i < j ∧ j ≤ 260 ∧ hit j ∧ ¬ S i ≡ S j [MOD p] := by
  intro S hit i first
  have co : p.Coprime (primorial (p-1)) := hp.coprime_iff_not_dvd.mpr
    (fun d => by have := hp.dvd_primorial_iff.mp d; have hpos := hp.pos; omega)
  obtain ⟨n,hna,hni⟩ := Nat.chineseRemainder co.symm a (p - S i % p)
  have dz : p ∣ n + S i := by
    have H := hni.add (Nat.mod_modEq (S i) p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le] at H
    exact Nat.modEq_zero_iff_dvd.mp (H.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨j,hj,bound,hc⟩ := sieve37 n
  have hy : (n + S j).Coprime (primorial p) :=
    hc.of_dvd_right (primorial_dvd_primorial hle)
  have hitj : hit j := by
    refine ⟨hj,?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← (hna.add_right (S j)).gcd_eq]
    exact hy.of_dvd_right (primorial_dvd_primorial (Nat.sub_le p 1))
  have diff : ¬ S i ≡ S j [MOD p] := fun eq =>
    (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,((eq.add_left n).dvd_iff (dvd_refl p)).mp dz,hp.dvd_primorial⟩) hy
  exact ⟨j,lt_of_le_of_ne (first j hitj) (fun e => diff (by subst j; exact Nat.ModEq.refl _)),bound,hitj,diff⟩

/-- Existence of a second survivor, without any constraint on its residue. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 37 < p → ∀ a : ℕ, a < primorial (p-1) →
  let S := fun k => ∑ t ∈ range k, Nat.nth IsSafePrime t
  let hit := fun k => 1 ≤ k ∧ (a+S k).Coprime (primorial (p-1))
  ∀ i : ℕ, hit i → (∀ t : ℕ, hit t → i ≤ t) →
    ∃ j : ℕ, i < j ∧ hit j

/-- Only collisions of the first two survivors require a further witness. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 37 < p → ∀ a : ℕ, a < primorial (p-1) →
  let S := fun k => ∑ t ∈ range k, Nat.nth IsSafePrime t
  let hit := fun k => 1 ≤ k ∧ (a+S k).Coprime (primorial (p-1))
  ∀ i j : ℕ, hit i → (∀ t : ℕ, hit t → i ≤ t) → i < j → hit j →
    (∀ t, i < t → hit t → j ≤ t) → S i ≡ S j [MOD p] →
    ∃ k : ℕ, j < k ∧ hit k ∧ ¬ S j ≡ S k [MOD p]

theorem necessary (h : OMA.R_oeis_a066868_R2_H1_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro p hp hbig a ha S hit i hi first
    obtain ⟨j,hij,hj,_⟩ := h p hp (by omega) a ha i hi first
    exact ⟨j,hij,hj⟩
  · intro p hp hbig a ha S hit i j hi first _ _ second eq
    obtain ⟨k,hik,hk,diff⟩ := h p hp (by omega) a ha i hi first
    have hne : j ≠ k := fun e => diff (by subst k; exact eq)
    exact ⟨k,lt_of_le_of_ne (second k hik hk) hne,hk,fun e => diff (eq.trans e)⟩

theorem main : H1 → H2 → OMA.R_oeis_a066868_R2_H1_R1.H2 := by
  classical
  intro extend escape p hp _ a ha S hit i hi first
  by_cases small : p ≤ 37
  · obtain ⟨j,hij,_,hj,diff⟩ := separate37 hp small a i first
    exact ⟨j,hij,hj,diff⟩
  have big := Nat.lt_of_not_le small
  have ex : ∃ j, i < j ∧ hit j := extend p hp big a ha i hi first
  let j := Nat.find ex
  have hj : i < j ∧ hit j := Nat.find_spec ex
  by_cases eq : S i ≡ S j [MOD p]
  · obtain ⟨k,hjk,hk,diff⟩ := escape p hp big a ha i j hi first hj.1 hj.2
      (fun t ht h => Nat.find_min' ex ⟨ht,h⟩) eq
    exact ⟨k,hj.1.trans hjk,hk,fun e => diff (eq.symm.trans e)⟩
  · exact ⟨j,hj.1,hj.2,eq⟩

end OMA.R_oeis_a066868_R2_H1_R1_H2_R1
