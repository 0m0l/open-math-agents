import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib.Tactic

/- The proper divisors of 693 cover the interval up to 480 except for
2, 5, 6, 26, 59. For extra factors of 7 or 11 there are two small residue
representatives in every class, so we can avoid the gap at 59. For each
larger prime round the quotient down to a multiple of four. Deleting
the largest prime bounds the excess by the lifted interval.

Parity and the 13 factor in σ(9) leave just 2 and 6. In these cases σ(n)
is divisible by none of 7, 11 and 9. Using these restrictions, compute
lower bounds for the ordered primes for each possible exponent pattern.
With first prime 31 and next prime at least 53, raise the first four
prime lower bounds until size or deficiency excludes every further
choice. For 434 of 435 prefixes m, modular multipliers rule out
σ(m) ∣ 2mx+z for the remaining product x. In the last case the fifth
prime must have its square dividing one of 45 terms of an explicit
progression, which a finite check excludes. -/

namespace OMA.OddWeird693At31
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private def core (d e : ℕ) := 3^2*7^(d+1)*11^(e+1)
private def coef (d e : ℕ) := 13*geom 7 (d+1)*geom 11 (e+1)

private def accept (k a x : ℕ) : Bool :=
  x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 &&
  (k*geom x (a+1))%7 != 0 && (k*geom x (a+1))%11 != 0 && (k*geom x (a+1))%9 != 0

private def seek (k a x : ℕ) : ℕ → ℕ
  | 0 => x
  | f+1 => if accept k a x then x else seek k a (x+1) f

private def floorAt (k a x : ℕ) := seek k a x 40

private structure View where
  u : ℕ
  t : ℕ
  s : ℕ
  r : ℕ
  live : Bool

private def scanWith (F : ℕ → ℕ → ℕ → ℕ) (d e a b c h i j l z₁ z₂ z₃ z₄ : ℕ) : View :=
  let k := coef d e
  let u := F k a (max 31 z₁)
  let t := F k b (max 53 z₂)
  let s := F k c (max (t+1) z₃)
  let r := F k h (max (s+1) z₄)
  let p := F k i (r+1)
  let q := F k j (p+1)
  let w := F k l (q+1)
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)
  ⟨u,t,s,r,decide (n < 10^21 ∧ 2*n < g)⟩

private def scan := scanWith floorAt

private def mult (m : ℕ) :=
  if m < 91803860374149 then
    if m < 33340703982201 then
      if m < 4577100330033 then
        if m < 701266754727 then
          if m < 443131752987 then
            if m < 339877752291 then
              match m with
              | 6409474533 => 66985984
              | 6936280659 => 72417280
              | 7557440121 => 78807040
              | 305635354101 => 3205369856
              | 314064252117 => 3349299200
              | 333005684319 => 3488196608
              | _ => 0
            else
              match m with
              | 339877752291 => 3620864000
              | 360376014537 => 3771023360
              | 365760341793 => 105289877155
              | 370314565929 => 3940352000
              | 395822835639 => 22352441877
              | 406738949463 => 50108150581
              | 442604946861 => 4628369408
              | _ => 0
          else
            if m < 573891942393 then
              match m with
              | 443131752987 => 4707123200
              | 482241210759 => 5036754944
              | 482815193553 => 5122457600
              | 522498634119 => 5537792000
              | 529674772473 => 58971129563
              | 530305212591 => 135334519533
              | 546385753683 => 5793382400
              | _ => 0
            else
              match m with
              | 573891942393 => 97349463771
              | 595315821177 => 6304563200
              | 625285250667 => 105051192009
              | 644245888671 => 6815744000
              | 649639754379 => 6879641600
              | 653871475719 => 98050131237
              | 675453254553 => 7151206400
              | _ => 0
        else
          if m < 2198449764819 then
            if m < 775546418493 then
              match m with
              | 701266754727 => 7422771200
              | 707614336737 => 170757298019
              | 707816448801 => 7486668800
              | 735941605707 => 7782195200
              | 765993143223 => 8093696000
              | 770982784803 => 33198762401
              | _ => 0
            else
              match m with
              | 775546418493 => 133971968
              | 777437738847 => 157969411549
              | 839289959739 => 144834560
              | 839966158647 => 8860467200
              | 914450254641 => 157614080
              | 922585780809 => 247061823467
              | 1004396181327 => 324817764109
              | _ => 0
          else
            if m < 3712136488137 then
              match m with
              | 2198449764819 => 23453467648
              | 2379144266037 => 25355100160
              | 2592201961503 => 27592314880
              | 2847172646241 => 46249413603
              | 3101922270909 => 32961630208
              | 3379706354871 => 35870009344
              | 3657490438833 => 38778388480
              | _ => 0
            else
              match m with
              | 3712136488137 => 207616749675
              | 3824700275781 => 40568160256
              | 4017243596751 => 808940174733
              | 4167210748239 => 44147703808
              | 4376996754669 => 31691889327
              | 4509721220697 => 47727247360
              | 4547478280653 => 48174690304
              | _ => 0
      else
        if m < 13460880247353 then
          if m < 8251305337737 then
            if m < 5442064171929 then
              match m with
              | 4577100330033 => 470507073139
              | 4728172781871 => 50076322816
              | 4953300357159 => 142578900677
              | 4954715141607 => 52425398272
              | 5361952002561 => 56676106240
              | 5396879493621 => 342036811543
              | _ => 0
            else
              match m with
              | 5442064171929 => 907662434811
              | 5879763110529 => 62045421568
              | 6159505026213 => 64440516608
              | 6665765713299 => 69665423360
              | 6894926378109 => 72892518400
              | 7512382471671 => 79324211200
              | 8129838565233 => 85755904000
              | _ => 0
          else
            if m < 10599662939481 then
              match m with
              | 8251305337737 => 1454245247019
              | 8531010603423 => 269702318080
              | 8929494817551 => 241181563853
              | 9232189557129 => 291570073600
              | 9729151069869 => 1665111928687
              | 10058952801051 => 317296844800
              | 10393844241627 => 36446259200
              | _ => 0
            else
              match m with
              | 10599662939481 => 111482675200
              | 11048357994597 => 3810120225133
              | 11416189576869 => 1239172812800
              | 11642252736807 => 3126161650629
              | 11803179054051 => 123917281280
              | 12438534912111 => 1348511590400
              | 12860180163369 => 134851159040
              | _ => 0
        else
          if m < 25257505246281 then
            if m < 19395318946311 then
              match m with
              | 13460880247353 => 1457850368000
              | 13917181272687 => 145785036800
              | 14976132350949 => 160268492800
              | 16317278531631 => 174409830400
              | 17658424712313 => 188551168000
              | 17922256747857 => 5697306018579
              | _ => 0
            else
              match m with
              | 19395318946311 => 1073273838373
              | 21132213180309 => 3180518355767
              | 21687642396189 => 231418470400
              | 22995639104823 => 241015530496
              | 23023009435041 => 245116518400
              | 23629819327191 => 251837747200
              | 23849654737293 => 249321832448
              | _ => 0
          else
            if m < 28387594157769 then
              match m with
              | 25257505246281 => 7927231539691
              | 25287567740127 => 5161331952989
              | 25571996258193 => 272257024000
              | 25954063851177 => 4939484737739
              | 27519371387739 => 5142855896697
              | 27552126045213 => 8074726851231
              | 28087274578671 => 8876333851693
              | _ => 0
            else
              match m with
              | 28387594157769 => 301681868800
              | 28772131178637 => 300767068160
              | 29638200449781 => 315603558400
              | 29816684350299 => 4395948607097
              | 30602552899149 => 5897854556047
              | 31179816533943 => 566670502421
              | 32292367654239 => 343450931200
              | _ => 0
    else
      if m < 54935430620301 then
        if m < 43178944501539 then
          if m < 37129894642071 then
            if m < 35093325061179 then
              match m with
              | 33340703982201 => 353934131200
              | 33752178880497 => 358247219200
              | 33972038910117 => 10306158753159
              | 34078122479709 => 362584268800
              | 34156089786357 => 357035294720
              | 34946534858697 => 371298304000
              | _ => 0
            else
              match m with
              | 35093325061179 => 372388556800
              | 35468666112033 => 7210587280291
              | 36434471241861 => 386529894400
              | 36620117488647 => 9009907526949
              | 36764261286291 => 6285105876433
              | 36981877846221 => 6410739712
              | 37072065327759 => 1431846339917
              | _ => 0
          else
            if m < 40293687802599 then
              match m with
              | 37129894642071 => 394576998400
              | 38001774506157 => 6698598400
              | 38383898943159 => 8664433597717
              | 38545127526213 => 12604087141031
              | 39899530995093 => 5990613186871
              | 40018189724667 => 5617303680409
              | 40181666804433 => 426569728000
              | _ => 0
            else
              match m with
              | 40293687802599 => 6976393216
              | 40391951775021 => 4921170012143
              | 40782015426537 => 7286902065419
              | 41109411706209 => 435611238400
              | 41125208027211 => 7241728000
              | 41821263027621 => 1411334686343
              | 41996929991247 => 11027406183949
              | _ => 0
        else
          if m < 48878119430217 then
            if m < 44808062477409 then
              match m with
              | 43178944501539 => 1861883228577
              | 43605497758977 => 7542046720
              | 43711838222283 => 10510639292841
              | 43887252545829 => 466322022400
              | 44133961899951 => 13526184412653
              | 44257001356953 => 11632362651899
              | _ => 0
            else
              match m with
              | 44808062477409 => 7880704000
              | 45152960398623 => 156963759261
              | 45563203676529 => 482687795200
              | 47817454266351 => 507468083200
              | 47894563112319 => 9526226055037
              | 47933150790987 => 9682672489769
              | 48086256995469 => 3982386823887
              | _ => 0
          else
            if m < 52388755453881 then
              match m with
              | 48878119430217 => 517288345600
              | 49196509091037 => 448393767519
              | 49215412885023 => 3535723983261
              | 50044830267663 => 9599340626381
              | 50820296361219 => 537707622400
              | 51747655986873 => 548614144000
              | 52183628465661 => 1968320986623
              | _ => 0
            else
              match m with
              | 52388755453881 => 554540646400
              | 52520810423697 => 5264451170899
              | 53240057783451 => 4511289812153
              | 53555198570181 => 9256738816
              | 53618942111427 => 9414246400
              | 53685803308599 => 8095263374997
              | 54526456858797 => 16407727378799
              | _ => 0
      else
        if m < 71145885557439 then
          if m < 63222334728399 then
            if m < 59008083449931 then
              match m with
              | 54935430620301 => 583094886400
              | 56179872494361 => 594077286400
              | 56837589362631 => 8252832611813
              | 57541747793607 => 17245952051429
              | 58351186501839 => 10073509888
              | 58420638419913 => 10244915200
              | _ => 0
            else
              match m with
              | 59008083449931 => 12405973455913
              | 59717074223961 => 640543005440
              | 59855021422119 => 634544435200
              | 61705761592167 => 17019802421509
              | 61927522738389 => 1201575217527
              | 62694740133333 => 8923306025591
              | 63147174433497 => 10890280960
              | _ => 0
          else
            if m < 66112676195643 then
              match m with
              | 63222334728399 => 11075584000
              | 64090647469233 => 10579754050803
              | 64166930723511 => 8964064567573
              | 64595844103329 => 682511564800
              | 64625326899903 => 692478924800
              | 64774612223937 => 685993984000
              | 65742400578393 => 9376419741371
              | _ => 0
            else
              match m with
              | 66112676195643 => 11586764800
              | 67468462868961 => 713198387200
              | 67847732473059 => 20129603218017
              | 69358371918759 => 12413695945797
              | 69440925029553 => 3805404945651
              | 70412669607357 => 753580006400
              | 70949533687263 => 10789280946781
              | _ => 0
        else
          if m < 81729843800913 then
            if m < 77517158890941 then
              match m with
              | 71145885557439 => 13410236114877
              | 72033214362417 => 12609126400
              | 73188209273949 => 12624142336
              | 73830912747669 => 782695014400
              | 74104705118367 => 14642145722909
              | 75659515330707 => 2159920568529
              | 77338505962179 => 2210842206657
              | _ => 0
            else
              match m with
              | 77517158890941 => 12401996705983
              | 77953752529191 => 13631488000
              | 78606410279859 => 13759283200
              | 79118448561999 => 1710336931597
              | 79742377268631 => 13738037248
              | 80442636277311 => 851756339200
              | 80740947367773 => 25240649522911
              | _ => 0
          else
            if m < 85645790304921 then
              match m with
              | 81729843800913 => 14302412800
              | 83189269751049 => 877782630400
              | 84152098368261 => 14503370752
              | 84258337603671 => 900222602240
              | 84452975431209 => 891792179200
              | 84853277321967 => 14845542400
              | 85621334745177 => 27114440849339
              | _ => 0
            else
              match m with
              | 85645790304921 => 14973337600
              | 86296545263313 => 14851932160
              | 87054359806953 => 920817664000
              | 87377189617179 => 3408250291257
              | 88355026730817 => 13916793877059
              | 89048934290547 => 15564390400
              | 91688107177359 => 15783079936
              | _ => 0
  else
    if m < 266012421543099 then
      if m < 147925492262163 then
        if m < 114220949721417 then
          if m < 101066675516037 then
            if m < 95617083722391 then
              match m with
              | 91803860374149 => 979654008320
              | 92452078276173 => 16155443200
              | 92685170329983 => 16187392000
              | 92759825473623 => 8587186283061
              | 93288916961163 => 26491944728681
              | 94069966400487 => 4404333012869
              | _ => 0
            else
              match m with
              | 95617083722391 => 10561274806133
              | 96368024780181 => 212992000
              | 97807845860109 => 29325465529167
              | 99349383144627 => 1059085414400
              | 100050879230379 => 17465344000
              | 100470444927237 => 17561190400
              | 100833748279803 => 19407019551641
              | _ => 0
          else
            if m < 107724038476131 then
              match m with
              | 101066675516037 => 27451952767719
              | 101545725319731 => 27544086057713
              | 101635905196287 => 17720934400
              | 101801744460801 => 6258423577603
              | 103891348307439 => 1107966279680
              | 104832926456643 => 1122280120832
              | 105846846889707 => 441745408000
              | _ => 0
            else
              match m with
              | 107724038476131 => 1149286900736
              | 108374644041741 => 18652880896
              | 109121453617869 => 1546738294287
              | 109891949318613 => 34118168551031
              | 110918318591619 => 5446450679937
              | 111632879477889 => 594594730627
              | 113195051140941 => 1205728010240
              | _ => 0
        else
          if m < 127017896113647 then
            if m < 121629853759491 then
              match m with
              | 114220949721417 => 1221304837376
              | 115325668999233 => 480722944000
              | 116578069035813 => 1242472325120
              | 118893524091111 => 36746636298373
              | 119733019406847 => 15975296215549
              | 120842690430231 => 21043609600
              | _ => 0
            else
              match m with
              | 121629853759491 => 2367096133633
              | 122498753974443 => 1303489740800
              | 123524359011207 => 1315709957120
              | 123608972986191 => 1320329553920
              | 124328990597427 => 17958755403249
              | 125455797234999 => 8834136910741
              | 125644386738717 => 21874278400
              | _ => 0
          else
            if m < 138002851008099 then
              match m with
              | 127017896113647 => 1352102236160
              | 128432611687149 => 1367645876480
              | 131626828041093 => 33234618064871
              | 132728856702057 => 19500407991179
              | 134547811742421 => 33621015290743
              | 134586241907733 => 1431802012160
              | 135767232624177 => 10421956122739
              | _ => 0
            else
              match m with
              | 138002851008099 => 40028727945697
              | 139511459665809 => 40626425723987
              | 139934039599431 => 1488320512640
              | 144615022973883 => 17088752970841
              | 145648124804259 => 1547894067200
              | 146596869510399 => 21518943699197
              | 147824232915051 => 42864075257033
              | _ => 0
      else
        if m < 196610922050697 then
          if m < 165408735290337 then
            if m < 153698043494457 then
              match m with
              | 147925492262163 => 720957648721
              | 149000210530479 => 25899827200
              | 150361315277481 => 32644310031563
              | 151435467511713 => 20367027200
              | 151813496773323 => 1620507838976
              | 151994191274541 => 1615214022656
              | _ => 0
            else
              match m with
              | 153698043494457 => 484158671899
              | 154920748697253 => 26922188800
              | 156501189245709 => 13581027615567
              | 159713565308451 => 1694536663040
              | 159974169866973 => 6099608354911
              | 161161066045287 => 1716428420096
              | 163655968943313 => 9074326160531
              | _ => 0
          else
            if m < 179217031502817 then
              match m with
              | 165408735290337 => 1763493824768
              | 165605611388679 => 1757732907008
              | 174300214929687 => 17939015162869
              | 175423096322397 => 50183764371679
              | 177012974180889 => 34841094674043
              | 178311727356147 => 31810409808049
              | 179003973807351 => 1906479810560
              | _ => 0
            else
              match m with
              | 179217031502817 => 1900251791360
              | 181678446958239 => 18723552184349
              | 181894687918713 => 39149291777883
              | 187410313513269 => 1987955720192
              | 189895656390363 => 2012262287360
              | 191132627336343 => 44271683422581
              | 192864882316491 => 59887039422121
              | _ => 0
        else
          if m < 226046573579673 then
            if m < 208716790452093 then
              match m with
              | 196610922050697 => 5896417101099
              | 196844936240799 => 53534367152157
              | 198713159104383 => 2112527286272
              | 204193326663711 => 2163363577856
              | 206842158350289 => 22097775143827
              | 207467403148467 => 2210013917696
              | _ => 0
            else
              match m with
              | 208716790452093 => 3215722759551
              | 213742717721379 => 753981987200
              | 214217870294043 => 48738492486201
              | 214472840978781 => 48821912023263
              | 218258715737601 => 3018903356931
              | 220976339814153 => 2338771435520
              | 224277916171617 => 63569053512675
              | _ => 0
          else
            if m < 248280662784231 then
              match m with
              | 226046573579673 => 2405015145728
              | 232883856621801 => 820509809600
              | 233384927875407 => 2478423753728
              | 237804272370819 => 73149765549697
              | 238546857357963 => 2538996342272
              | 242711717500791 => 68580146747093
              | 244625744010879 => 2600016373760
              | _ => 0
            else
              match m with
              | 248280662784231 => 2448045598853
              | 252024995522223 => 887037632000
              | 255790465469847 => 27897333526400
              | 256340822420529 => 82936194373235
              | 257349829004037 => 24273907359079
              | 259909262494497 => 2763025431296
              | 264461328706113 => 2789733352640
              | _ => 0
    else
      if m < 458255330771931 then
        if m < 351495688463073 then
          if m < 307210767820803 then
            if m < 286197876270999 then
              match m with
              | 266012421543099 => 46906935296
              | 268687292602113 => 12892564777731
              | 276814339344081 => 30159279488000
              | 279296716965651 => 17384273000785
              | 281271667631031 => 2987054520320
              | 285474107985759 => 88180215858141
              | _ => 0
            else
              match m with
              | 286197876270999 => 3015927948800
              | 287876456190477 => 50710200320
              | 292748841193347 => 33737149451649
              | 293715575291061 => 3083565801472
              | 301603683165939 => 32820392384000
              | 301815746284437 => 3222025830400
              | 302252611510773 => 48628554245911
              | _ => 0
          else
            if m < 326622519951651 then
              match m with
              | 307210767820803 => 3265419961856
              | 308937733299657 => 22314727740779
              | 311827536832581 => 3282039238400
              | 313656437341863 => 55184629760
              | 318942425735703 => 3380021285888
              | 320018462630559 => 3355645136896
              | 322209171490437 => 1130972980800
              | _ => 0
            else
              match m with
              | 326622519951651 => 3483271168000
              | 328589551123911 => 1153148921600
              | 334722179864457 => 3553545252608
              | 336603798968283 => 83249704011001
              | 337851392527341 => 3644625920000
              | 342499097832507 => 50481152026329
              | 344507890195161 => 24508286767163
              | _ => 0
        else
          if m < 398362089696417 then
            if m < 367645672965879 then
              match m with
              | 351495688463073 => 62296999715683
              | 353901876882939 => 38453081347200
              | 355872297857769 => 3790618624000
              | 360909834841017 => 39207063334400
              | 362233591908111 => 3841670543360
              | 365898550675581 => 1281769378240
              | _ => 0
            else
              match m with
              | 367645672965879 => 18461975602261
              | 368106741111879 => 3966210560000
              | 373144066530543 => 3920706333440
              | 385594582275441 => 41846000289600
              | 390876130433943 => 79774991842421
              | 393230118558123 => 42666510099200
              | 397863125538417 => 12843688390579
              | _ => 0
          else
            if m < 425343353933421 then
              match m with
              | 398362089696417 => 4287795200000
              | 398665585064439 => 1394866676320
              | 404313961549113 => 28375942517531
              | 406800656308431 => 12905620382720
              | 417287287667943 => 45238919232000
              | 418019519567727 => 13485115904000
              | 420590509064649 => 45958732851200
              | _ => 0
            else
              match m with
              | 425343353933421 => 4452491370496
              | 431432619453297 => 1507963974400
              | 433492659168723 => 6841234124561
              | 437545246059999 => 70279260219997
              | 437878593431433 => 47425466994880
              | 443230565828589 => 14044351592960
              | 452377288299321 => 14578503680000
              | _ => 0
      else
        if m < 634024498739247 then
          if m < 548403920431983 then
            if m < 495920152479213 then
              match m with
              | 458255330771931 => 50013915161600
              | 463433803539399 => 4845358256128
              | 476728402423581 => 44649803522463
              | 479660475348747 => 15183082803200
              | 486827014926483 => 75257448432027
              | 492888687251499 => 15864842240000
              | _ => 0
            else
              match m with
              | 495920152479213 => 54069097472000
              | 509017456346553 => 10252053721499
              | 509298367839723 => 1822312960000
              | 518766027941007 => 5480874214400
              | 520391646808803 => 118279225831521
              | 526840194235509 => 213790589031389
              | 541369541735253 => 376340011921917
              | _ => 0
          else
            if m < 602345289654801 then
              match m with
              | 548403920431983 => 1930579788800
              | 559393289266581 => 61958640640000
              | 563163562984869 => 100686003031687
              | 569792194623729 => 72447049670707
              | 574019913122271 => 12981828979231
              | 578355773648499 => 6195864064000
              | 589107184271991 => 18634972328960
              | _ => 0
            else
              match m with
              | 602345289654801 => 65639712819200
              | 609488210693439 => 67425579520000
              | 613236810255993 => 6452810191360
              | 613596120864111 => 43081648102573
              | 620818361306451 => 105834663236753
              | 622763774049879 => 6563971281920
              | 630148828005081 => 6742557952000
              | _ => 0
        else
          if m < 805070302013439 then
            if m < 708942504758103 then
              match m with
              | 634024498739247 => 68938099276800
              | 641863051520229 => 20279234593280
              | 659583132120297 => 72892518400000
              | 671844527989173 => 10241356426711
              | 673555185035271 => 15597917471013
              | 694618918768467 => 21923496857600
              | 704997122161563 => 495773132674707
              | _ => 0
            else
              match m with
              | 708942504758103 => 7474698982400
              | 710228028100437 => 77223191552000
              | 734303554476723 => 7722319155200
              | 745300108171773 => 128881033216
              | 754068269332917 => 8045016678400
              | 762942091106349 => 639987371530149
              | 778674554406441 => 161664864926283
              | _ => 0
          else
            if m < 998407945866177 then
              match m with
              | 805070302013439 => 25413976540160
              | 806530133605581 => 203179218997263
              | 815144952850767 => 8587381836800
              | 831265263444231 => 609909810367671
              | 834286091751189 => 8820049039360
              | 848406604054779 => 66155652975257
              | 908998279072191 => 9598288660480
              | _ => 0
            else
              match m with
              | 998407945866177 => 215236257905859
              | 1032252283014183 => 32634181445632
              | 1126786316136327 => 12050776524800
              | 1137269152609821 => 11930386604032
              | 1237617757067769 => 204690510624987
              | 1371997104559389 => 14392110653440
              | 1646933007269781 => 17226790936576
              | _ => 0

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

private def impossible (d e a b c h i j u t s r : ℕ) : Prop :=
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  (blocks m g (mult m) 2 ∧ blocks m g (mult m) 6) ∨
    (m=8300794887 ∧ g=16076636160 ∧ r=79 ∧ i=1 ∧ j=1)

private instance (d e a b c h i j u t s r : ℕ) : Decidable (impossible d e a b c h i j u t s r) := by
  unfold impossible; dsimp only; infer_instance

private def sweep (get : ℕ → View) (proj : View → ℕ) (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let y := get lo
    !(y.live && decide (y.u ≤ 31)) || (ok (proj y) && sweep get proj ok (proj y+1) fuel)

private def check (d e a b c h i j l : ℕ) : Bool :=
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h i j u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 9
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 6
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 5
  sweep (fun z => f z 0 0 0) View.u level₁ 0 2

private def feasible (d e : ℕ) : Prop :=
  coef d e % 7 ≠ 0 ∧ coef d e % 11 ≠ 0 ∧ coef d e % 9 ≠ 0

private instance (d e : ℕ) : Decidable (feasible d e) := by unfold feasible; infer_instance

private def tails (d e : ℕ) : Prop :=
  ∀ a ∈ range 5, ∀ b ∈ range (5-a), ∀ c ∈ range (5-a-b), ∀ h ∈ range (5-a-b-c),
  ∀ i ∈ range (5-a-b-c-h), ∀ j ∈ range (5-a-b-c-h-i), ∀ l ∈ range (5-a-b-c-h-i-j),
    7^d*11^e*31^(a+b+c+h+i+j+l) ≤ 1235575 → check d e a b c h i j l = true

private instance (d e : ℕ) : Decidable (tails d e) := by unfold tails; infer_instance

set_option maxRecDepth 4096 in
private theorem certificate : ∀ d ∈ range 8, ∀ e ∈ range 7,
    7^d*11^e ≤ 1235575 → feasible d e → tails d e := by decide +kernel

private theorem seek_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) (fuel : ℕ) :
    seek k a x fuel ≤ p := by
  induction fuel generalizing x with
  | zero => exact low
  | succ fuel ih =>
    rw [seek]
    split
    · exact low
    · have : x ≠ p := by rintro rfl; contradiction
      exact ih (by omega)

private theorem floor_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) :
    floorAt k a x ≤ p := by
  unfold floorAt; exact seek_le low ok _

private theorem ratio {x y : ℕ} (le : x ≤ y) (a : ℕ) :
    geom y a * x^a ≤ y^a * geom x a := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom, geom, add_mul, mul_add]
    apply Nat.add_le_add_right
    rw [pow_succ,pow_succ, ← mul_assoc,mul_right_comm (y^a)]
    exact Nat.mul_le_mul ih le

private theorem pos_floor {k a p : ℕ} (p0 : 0 < p) : 0 < floorAt k a p := by
  unfold floorAt
  suffices ∀ f x, 0 < x → 0 < seek k a x f from this 40 p p0
  intro f
  induction f with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro x hx
    rw [seek]; split
    · exact hx
    · exact ih _ (by omega)

private def eligible (d e a b c h i j l u t s r : ℕ) : Prop :=
  ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scan d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r

private theorem compare_scan {d e a b c h i j l u t s r p q w : ℕ} {u₁ t₁ s₁ r₁ p₁ q₁ w₁ : ℕ}
    (hu : u₁ ≤ u) (ht : t₁ ≤ t) (hs : s₁ ≤ s) (hr : r₁ ≤ r) (hp : p₁ ≤ p) (hq : q₁ ≤ q) (hw : w₁ ≤ w)
    (u₀ : 0 < u₁) (t₀ : 0 < t₁) (s₀ : 0 < s₁) (r₀ : 0 < r₁) (p₀ : 0 < p₁) (q₀ : 0 < q₁) (w₀ : 0 < w₁)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) < 10^21 ∧ 2*(core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1)) < coef d e*geom u₁ (a+1)*geom t₁ (b+1)*geom s₁ (c+1)*geom r₁ (h+1)*geom p₁ (i+1)*geom q₁ (j+1)*geom w₁ (l+1) := by
  have p0 : 0 < core d e := by unfold core; positivity
  have less : core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) ≤ core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (core d e)) (Nat.pow_le_pow_left hu (a+1))) (Nat.pow_le_pow_left ht (b+1))) (Nat.pow_le_pow_left hs (c+1))) (Nat.pow_le_pow_left hr (h+1))) (Nat.pow_le_pow_left hp (i+1))) (Nat.pow_le_pow_left hq (j+1))) (Nat.pow_le_pow_left hw (l+1)))
  refine ⟨less.trans_lt small, ?_⟩
  have start : coef d e * core d e ≤ core d e * coef d e := le_of_eq (mul_comm ..)
  have y1 := mul_bound start (ratio hu (a+1))
  have y2 := mul_bound y1 (ratio ht (b+1))
  have y3 := mul_bound y2 (ratio hs (c+1))
  have y4 := mul_bound y3 (ratio hr (h+1))
  have y5 := mul_bound y4 (ratio hp (i+1))
  have y6 := mul_bound y5 (ratio hq (j+1))
  have y7 := mul_bound y6 (ratio hw (l+1))
  have final := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ab (by positivity)) y7
  rw [mul_assoc 2,mul_left_comm 2] at final
  exact Nat.lt_of_mul_lt_mul_left final

set_option maxHeartbeats 900000 in
private theorem valid_scan_with (F : ℕ → ℕ → ℕ → ℕ)
    (loF : ∀ {k a p x}, x ≤ p → accept k a p = true → F k a x ≤ p)
    (posF : ∀ {k a p}, 0 < p → 0 < F k a p)
    {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 53 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scanWith F d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r := by
  intro z₁ z₂ z₃ z₄ zu zt zs zr
  let k := coef d e
  let u₁ := F k a (max 31 z₁)
  have hu : u₁ ≤ u := loF (k:=k) (a:=a) (x:=(max 31 z₁)) (max_le ul zu) fu
  have u₀ : 0 < u₁ := posF (k:=k) (a:=a) (p:=(max 31 z₁)) (lt_of_lt_of_le (by decide : 0 < 31) (le_max_left _ _))
  let t₁ := F k b (max 53 z₂)
  have ht : t₁ ≤ t := loF (k:=k) (a:=b) (x:=(max 53 z₂)) (max_le tl zt) ft
  have t₀ : 0 < t₁ := posF (k:=k) (a:=b) (p:=(max 53 z₂)) (lt_of_lt_of_le (by decide : 0 < 53) (le_max_left _ _))
  let s₁ := F k c (max (t₁+1) z₃)
  have hs : s₁ ≤ s := loF (k:=k) (a:=c) (x:=(max (t₁+1) z₃)) (max_le (Nat.le_trans (Nat.succ_le_succ ht) ((Nat.le_succ _).trans ts)) zs) fs
  have s₀ : 0 < s₁ := posF (k:=k) (a:=c) (p:=(max (t₁+1) z₃)) (lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _))
  let r₁ := F k h (max (s₁+1) z₄)
  have hr : r₁ ≤ r := loF (k:=k) (a:=h) (x:=(max (s₁+1) z₄)) (max_le (Nat.le_trans (Nat.succ_le_succ hs) ((Nat.le_succ _).trans sr)) zr) fr
  have r₀ : 0 < r₁ := posF (k:=k) (a:=h) (p:=(max (s₁+1) z₄)) (lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _))
  let p₁ := F k i (r₁+1)
  have hp : p₁ ≤ p := loF (k:=k) (a:=i) (x:=(r₁+1)) (Nat.le_trans (Nat.succ_le_succ hr) ((Nat.le_succ _).trans rp)) fp
  have p₀ : 0 < p₁ := posF (k:=k) (a:=i) (p:=(r₁+1)) (Nat.succ_pos _)
  let q₁ := F k j (p₁+1)
  have hq : q₁ ≤ q := loF (k:=k) (a:=j) (x:=(p₁+1)) (Nat.le_trans (Nat.succ_le_succ hp) ((Nat.le_succ _).trans pq)) fq
  have q₀ : 0 < q₁ := posF (k:=k) (a:=j) (p:=(p₁+1)) (Nat.succ_pos _)
  let w₁ := F k l (q₁+1)
  have hw : w₁ ≤ w := loF (k:=k) (a:=l) (x:=(q₁+1)) (Nat.le_trans (Nat.succ_le_succ hq) ((Nat.le_succ _).trans qw)) fw
  have w₀ : 0 < w₁ := posF (k:=k) (a:=l) (p:=(q₁+1)) (Nat.succ_pos _)
  refine ⟨?_,hu,ht,hs,hr⟩
  exact decide_eq_true (compare_scan hu ht hs hr hp hq hw u₀ t₀ s₀ r₀ p₀ q₀ w₀ small ab)

set_option maxHeartbeats 900000 in
private theorem valid_scan {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 53 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) : eligible d e a b c h i j l u t s r := by
  exact valid_scan_with floorAt floor_le pos_floor ul tl ts sr rp pq qw
    fu ft fs fr fp fq fw small ab

private theorem hit {get : ℕ → View} {proj : View → ℕ} {ok : ℕ → Bool} {x lo fuel : ℕ}
    (h : ∀ z ≤ x, (get z).live = true ∧ (get z).u ≤ 31 ∧ proj (get z) ≤ x)
    (low : lo ≤ x) (certificate₁ : sweep get proj ok lo fuel = true) : ok x = true := by
  induction fuel generalizing lo with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨live,up,le⟩ := h lo low
    simp only [sweep,live,decide_eq_true up,Bool.and_self,Bool.not_true,Bool.false_or,
      Bool.and_eq_true] at certificate₁
    rcases le.eq_or_lt with e|lt
    · exact e ▸ certificate₁.1
    · exact ih lt certificate₁.2

private theorem narrow {d e a b c h i j l u t s r : ℕ}
    (ok : eligible d e a b c h i j l u t s r) (uu : u ≤ 31)
    (hc : check d e a b c h i j l = true) : impossible d e a b c h i j u t s r := by
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h i j u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 9
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 6
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 5
  change sweep (fun z => f z 0 0 0) View.u level₁ 0 2 = true at hc
  have cu := hit (x:=u) (fun z hz => by
    have hy := ok z 0 0 0 hz (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,hy.2.1.trans uu,hy.2.1⟩) (Nat.zero_le _) hc
  change sweep (fun z => f u z 0 0) View.t (level₂ u) 0 5 = true at cu
  have ct := hit (x:=t) (fun z hz => by
    have hy := ok u z 0 0 (le_refl _) hz (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,hy.2.1.trans uu,hy.2.2.1⟩) (Nat.zero_le _) cu
  change sweep (fun z => f u t z 0) View.s (level₃ u t) 0 6 = true at ct
  have cs := hit (x:=s) (fun z hz => by
    have hy := ok u t z 0 (le_refl _) (le_refl _) hz (Nat.zero_le _)
    exact ⟨hy.1,hy.2.1.trans uu,hy.2.2.2.1⟩) (Nat.zero_le _) ct
  change sweep (f u t s) View.r (last u t s) 0 9 = true at cs
  have cr := hit (x:=r) (fun z hz => by
    have hy := ok u t s z (le_refl _) (le_refl _) (le_refl _) hz
    exact ⟨hy.1,hy.2.1.trans uu,hy.2.2.2.2⟩) (Nat.zero_le _) cs
  exact of_decide_eq_true cr

private theorem reject {m s c z x : ℕ} (block : blocks m s c z)
    (pos : 0 < m) (lt : m*x < 10^21) (dv : s ∣ 2*(m*x)+z) : False := by
  have xu : x ≤ 10^21/m := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact lt.le)
  have hi := (Nat.add_le_add_right (Nat.mul_le_mul_left ((c*(2*m))%s) xu) ((c*z)%s)).trans_lt block.2
  have hm : s ∣ c*(2*(m*x)+z) := dvd_mul_of_dvd_right dv c
  rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
    Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt hi] at hm
  have := block.1
  omega

private def safe (y : ℕ) : Prop := y%7 ≠ 0 ∧ y%11 ≠ 0 ∧ y%9 ≠ 0

private theorem safe_of_dvd {x y : ℕ} (h : safe y) (d : x ∣ y) : safe x := by
  unfold safe at *
  simp only [ne_eq,← Nat.dvd_iff_mod_eq_zero] at *
  exact ⟨fun a => h.1 (a.trans d),fun a => h.2.1 (a.trans d),fun a => h.2.2 (a.trans d)⟩

private theorem accept_of {k a x : ℕ} (hp : x.Prime) (lo : 31 ≤ x)
    (h : safe (k*geom x (a+1))) : accept k a x = true := by
  have nd : ∀ p : ℕ, p.Prime → p < 31 → x%p ≠ 0 := by
    intro p hpl pl
    exact fun e => (pl.trans_le lo).ne ((Nat.prime_dvd_prime_iff_eq hpl hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e))
  unfold accept
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by decide) (by decide),nd 3 (by decide) (by decide)⟩,
    nd 5 (by decide) (by decide)⟩,nd 7 (by decide) (by decide)⟩,nd 11 (by decide) (by decide)⟩,
    nd 13 (by decide) (by decide)⟩,h.1⟩,h.2.1⟩,h.2.2⟩

private theorem checked {d e a b c h i j l : ℕ}
    (ht : 7^d*11^e*31^(a+b+c+h+i+j+l) ≤ 1235575) (ok : safe (coef d e)) :
    check d e a b c h i j l = true := by
  have hp : 0 < 7^d*11^e := by positivity
  have bk := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have d7 : d < 8 := by
    by_contra! hd
    exact (by decide : ¬7^8 ≤ 1235575) ((Nat.pow_le_pow_right (by decide : 0 < 7) hd).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans bk))
  have e6 : e < 7 := by
    by_contra! he
    exact (by decide : ¬11^7 ≤ 1235575) ((Nat.pow_le_pow_right (by decide : 0 < 11) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans bk))
  have al : a+b+c+h+i+j+l < 5 := by
    by_contra! ha
    exact (by decide : ¬31^5 ≤ 1235575) ((Nat.pow_le_pow_right (by decide : 0 < 31) ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans ht))
  exact certificate d (mem_range.mpr d7) e (mem_range.mpr e6) bk ok
    a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c (mem_range.mpr (by omega))
    h (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) ht

private theorem factor_size {d e a b c h i j l u t s r p q w : ℕ} :
    core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l)) := by
  unfold core; ring

private theorem bound_extra {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (ut : u+22 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 7^d*11^e*31^(a+b+c+h+i+j+l) ≤ 1235575 := by
  have lo : 693*31*53*55*57*59*61*63 ≤ 693*u*t*s*r*p*q*w :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 59 ≤ p)) (by omega : 61 ≤ q)) (by omega : 63 ≤ w))
  have he : 31^(a+b+c+h+i+j+l) ≤ u^a*t^b*s^c*r^h*p^i*q^j*w^l := by
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ul a) (Nat.pow_le_pow_left (by omega : 31 ≤ t) b)) (Nat.pow_le_pow_left (by omega : 31 ≤ s) c)) (Nat.pow_le_pow_left (by omega : 31 ≤ r) h)) (Nat.pow_le_pow_left (by omega : 31 ≤ p) i)) (Nat.pow_le_pow_left (by omega : 31 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 31 ≤ w) l))
  rw [factor_size] at small
  have := (Nat.mul_le_mul lo (Nat.mul_le_mul_left (7^d*11^e) he)).trans_lt small
  omega

set_option maxHeartbeats 800000 in
private theorem residual {p q w l z : ℕ} (rp : 81 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (tiny : z = 2 ∨ z = 6)
    (lt : 8300794887*(p^2*q^2*w^(l+1)) < 10^21)
    (dv : 16076636160 ∣ 2*(8300794887*(p^2*q^2*w^(l+1)))+z) : False := by
  let x := p^2*q^2*w^(l+1)
  change 8300794887*x < 10^21 at lt
  change 16076636160 ∣ 2*(8300794887*x)+z at dv
  have up : p < 166 := by
    by_contra! h
    have h₀ : 166 ≤ w^(l+1) := (by omega : 166 ≤ w).trans
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < w) (by omega : 1 ≤ l+1))
    exact lt.not_ge (le_trans (by decide : 10^21 ≤ 8300794887*(166^2*166^2*166))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left h 2) (Nat.pow_le_pow_left (by omega : 166 ≤ q) 2)) h₀)))
  have hdiv : 2679439360 ∣ x + 932924709 := by
    have g : 6 ∣ 2*(8300794887*x) := by
      exact ⟨2766931629*x,by ring⟩
    have hz : 6 ∣ z := (Nat.dvd_add_right g).mp ((by decide : 6 ∣ 16076636160).trans dv)
    have ez : z=6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ hz))
    obtain ⟨j,hj⟩ := dv
    have eb : x + 932924709 + 2679439360*(963387686*x) = 2679439360*(932924709*j) := by
      linarith only [hj,ez]
    refine ⟨932924709*j - 963387686*x, ?_⟩
    rw [Nat.mul_sub];exact (Nat.eq_sub_of_add_eq eb)
  obtain ⟨j,hj⟩ := hdiv
  have exc : ∀ i ∈ range 45, ∀ r ∈ Ico 81 166, ¬ r^2 ∣ 1746514651+2679439360*i := by decide +kernel
  have ha : p^2 ∣ x := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have eq : 1746514651+2679439360*(j-1)=x := by omega
  exact exc (j-1) (mem_range.mpr (by omega)) p (mem_Ico.mpr ⟨rp,up⟩) (eq.symm ▸ ha)

private theorem no_small {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 31) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+22 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) (tiny : z=2 ∨ z=6) : False := by
  have ds : safe (coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) := by
    have mul : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*(u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l))) := by
      rw [factor_size]; ring
    rw [eq,mul]
    unfold safe
    omega
  have fu := accept_of hu (by omega) (k:=coef d e) (a:=a)
    (safe_of_dvd ds ⟨geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have ft := accept_of ht (by omega) (k:=coef d e) (a:=b)
    (safe_of_dvd ds ⟨geom u (a+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fs := accept_of hs₀ (by omega) (k:=coef d e) (a:=c)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fr := accept_of hr (by omega) (k:=coef d e) (a:=h)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fp := accept_of hp (by omega) (k:=coef d e) (a:=i)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fq := accept_of hq (by omega) (k:=coef d e) (a:=j)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom w (l+1),by ring⟩)
  have fw := accept_of hw₀ (by omega) (k:=coef d e) (a:=l)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1),by ring⟩)
  have ck := checked (bound_extra ul ut ts sr rp pq qw small) (safe_of_dvd ds
    ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1), by ring⟩)
  have narrowest := narrow (valid_scan ul (by omega) ts sr rp pq qw
    fu ft fs fr fp fq fw small (by omega)) uu ck
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let y := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  have pos : 0 < m := by
    have := hu.pos; have := ht.pos; have := hs₀.pos; have := hr.pos
    unfold m core; positivity
  have lt : m*x < 10^21 := by
    unfold m x; simpa only [mul_assoc] using small
  have dv : y ∣ 2*(m*x)+z := by
    have ort : m*x = core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by unfold m x; ring
    rw [ort, ← eq]
    exact ⟨geom p (i+1)*geom q (j+1)*geom w (l+1),by unfold y; ring⟩
  rcases narrowest with hn | ⟨hm,hg,hr₁,rfl,rfl⟩
  · rcases tiny with rfl|rfl
    · exact reject hn.1 pos lt dv
    · exact reject hn.2 pos lt dv
  · change m = 8300794887 at hm
    change y = 16076636160 at hg
    rw [hm] at lt
    rw [hm,hg] at dv
    exact residual (by omega : 81 ≤ p) pq qw tiny lt dv

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 5 ∧ z ≠ 6 ∧ z ≠ 26 ∧ z ≠ 59

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 59 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 4*p+59 ≤ n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi hall
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz hall
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-60)/p
    let y := 4*(b/4)
    have yt : y ≤ b ∧ b ≤ y+3 ∧ allowed y := by
      have br : b%4 + y = b := Nat.mod_add_div b 4
      have by4 : y%4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)
      unfold allowed; omega
    have bh : b*p ≤ z-60 := Nat.div_mul_le_self _ _
    have bl : z-60 < b*p+p := Nat.lt_div_mul_add (a := z-60) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, show 3*p = p+p+p by ring] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (large (by omega))
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hp.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (hT hd)).1)
    refine ⟨T ∪ U.image (· * p),union_subset (hT.trans sub) ?_,?_⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul, eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def seed : List ℕ := [1,3,7,9,11,21,33,63,77,99,231]

private theorem first : Covers (693:ℕ).properDivisors 480 := by
  have cert : ∀ z ∈ range 481, allowed z → possible seed z = true := by decide +kernel
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) ok)
  exact ⟨T,hT.trans (by decide +kernel),eT⟩

private def reserve (p : ℕ) : List ℕ :=
  if p = 7 then [1,3,9,11,33,99] else [1,3,7,9,21,63]

private theorem shift {p : ℕ} (hp : p=7 ∨ p=11) :
    (reserve p).Nodup ∧ (∀ d ∈ reserve p, d ∣ 693 ∧ d < 693 ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 8, ∃ k ∈ range 8,
       j ≠ k ∧ possible (reserve p) (r+j*p) = true ∧ possible (reserve p) (r+k*p) = true) := by
  rcases hp with rfl|rfl <;> decide +kernel

private theorem repeat_base {A n p : ℕ} (hp : p=7 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) :
    Covers (A*p).properDivisors (n*p) := by
  intro z hi ok
  have pp : 0 < p := by omega
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  obtain ⟨nd,rsv,sh⟩ := shift hp
  let r := z%p
  obtain ⟨j,hj,k,hk,jk,cj,ck⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 43 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have jb := mem_range.mp hj
  have kb := mem_range.mp hk
  obtain ⟨v,vb,c,neq⟩ : ∃ v < 8, possible (reserve p) (r+v*p) = true ∧ z/p-v ≠ 59 := by
    by_cases h : z/p-j = 59
    · exact ⟨k,kb,ck,by omega⟩
    · exact ⟨j,jb,cj,h⟩
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (by unfold allowed y; omega)
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (rsv _ (List.mem_toFinset.mp (hT hd))).2.2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl,_⟩ := rsv d (List.mem_toFinset.mp (hT hd))
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem repeat_many {A n p : ℕ} (hp : p=7 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  have pp : 0 < p := by omega
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact repeat_base hp (dv.trans (dvd_mul_right ..)) (by positivity)
      (nl.trans (Nat.le_mul_of_pos_right _ (by positivity))) ih

private theorem core_cover (d e : ℕ) : Covers (core d e).properDivisors (480*7^d*11^e) := by
  rw [show core d e = 693*7^d*11^e by unfold core; ring]
  have h := repeat_many (Or.inl rfl) (dvd_refl 693) (by decide) (le_refl 480) first d
  exact repeat_many (Or.inr rfl) (dvd_mul_right ..) (by positivity)
     (Nat.le_mul_of_pos_right _ (by positivity)) h e

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 31 ≤ u) : (core d e).Coprime u := by
  exact coprime_step (by decide : Nat.Prime 11) hu (by omega)
    (coprime_step (by decide : Nat.Prime 7) hu (by omega)
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<u).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hu).mp h)) |>.pow_left 2) (d+1)) (e+1)

private theorem core_sum (d e : ℕ) : (∑ x ∈ (core d e).divisors, x) = coef d e := by
  unfold core coef
  rw [((Nat.Coprime.mul_left (by decide : Nat.Coprime (3^2) 11)
       ((by decide : Nat.Coprime 7 11).pow_left (d+1))).pow_right (e+1)).sum_divisors_mul,
    ((by decide : Nat.Coprime (3^2) 7).pow_right (d+1)).sum_divisors_mul,
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 7),
    show (∑ x ∈ (3^2:ℕ).divisors, x) = 13 by decide]

private theorem core_bound (d e : ℕ) : coef d e * (9*6*10) ≤ core d e * (13*7*11) := by
  have start : 13*9 ≤ 3^2*13 := by decide
  exact mul_bound (mul_bound start (geom_le (by decide : 7 ≤ 7) (by decide) (d+1)))
    (geom_le (by decide : 11 ≤ 11) (by decide) (e+1))

set_option maxHeartbeats 800000 in
private theorem limits {u t s r p q w : ℕ} (ul : 31 ≤ u)
    (ut : u+22 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21) :
    t ≤ 600 ∧ s ≤ 1000 ∧ r ≤ 2000 ∧ p ≤ 7000 ∧ q ≤ 80000 ∧ w ≤ 120000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*600*600*600*600*600*600)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 600 ≤ t)) (by omega : 600 ≤ s)) (by omega : 600 ≤ r)) (by omega : 600 ≤ p)) (by omega : 600 ≤ q)) (by omega : 600 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*53*1000*1000*1000*1000*1000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 53 ≤ t)) (by omega : 1000 ≤ s)) (by omega : 1000 ≤ r)) (by omega : 1000 ≤ p)) (by omega : 1000 ≤ q)) (by omega : 1000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*53*55*2000*2000*2000*2000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 2000 ≤ r)) (by omega : 2000 ≤ p)) (by omega : 2000 ≤ q)) (by omega : 2000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*53*55*57*7000*7000*7000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 7000 ≤ p)) (by omega : 7000 ≤ q)) (by omega : 7000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*53*55*57*59*80000*80000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 59 ≤ p)) (by omega : 80000 ≤ q)) (by omega : 80000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*53*55*57*59*61*120000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 59 ≤ p)) (by omega : 61 ≤ q)) (by omega : 120000000 ≤ w)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 900000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+22 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    Covers (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors
      (480*7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) := by
  obtain ⟨tu,su,ru,pu,qu,wu⟩ := limits ul ut ts sr rp pq qw hs
  have low : u ≤ 92 := by
    by_contra! huge
    have a₀ := core_bound d e
    have a1 := mul_bound a₀ (geom_le (by omega : 93 ≤ u) (by decide) (a+1))
    have a2 := mul_bound a1 (geom_le (by omega : 93 ≤ t) (by decide) (b+1))
    have a3 := mul_bound a2 (geom_le (by omega : 93 ≤ s) (by decide) (c+1))
    have a4 := mul_bound a3 (geom_le (by omega : 93 ≤ r) (by decide) (h+1))
    have a5 := mul_bound a4 (geom_le (by omega : 93 ≤ p) (by decide) (i+1))
    have a6 := mul_bound a5 (geom_le (by omega : 93 ≤ q) (by decide) (j+1))
    have a7 := mul_bound a6 (geom_le (by omega : 93 ≤ w) (by decide) (l+1))
    omega
  have h₀ := core_cover d e
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have lm₀ : 480 ≤ 480*7^d*11^e := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 7^d)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h1 := lift h₀ hu cu (by omega) (a+1)
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 31 ≤ u).trans (first_power (i:=a) hu))
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 ((by omega : 53 ≤ t).trans (first_power (i:=b) ht))
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 ((by omega : 55 ≤ s).trans (first_power (i:=c) hs₀))
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 ((by omega : 57 ≤ r).trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 59 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 61 ≤ q).trans (first_power (i:=j) hq))
  have h7 := lift h6 hw₀ cw (by omega) (l+1)
  exact h7

private theorem allow_of {n y z : ℕ} (eq : y = 2*n+z) (ev : 2 ∣ y) (n13 : ¬ 13 ∣ n)
    (ds : 13 ∣ y) (denied : z=2 ∨ z=6 → False) : allowed z := by
  refine ⟨fun h => denied (Or.inl h),by omega,fun h => denied (Or.inr h),?_,by omega⟩
  intro h
  rw [eq,h] at ds
  exact n13 ((by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (by decide : 13 ∣ 26)).mpr ds))

private theorem geom_single (u : ℕ) : geom u (0+1) = u+1 := by simp [geom,add_comm]

private theorem prev_odd {p y a : ℕ} (hp : p.Prime) (pl : 31 ≤ p)
    (h : ¬ 2 ∣ y*geom p (a+1)) : ¬2 ∣ y ∧ 31^2 ≤ p^(a+1) := by
  refine ⟨fun dv => h (dvd_mul_of_dvd_left dv _), ?_⟩
  have hn : a ≠ 0 := by
    rintro rfl
    apply h
    apply dvd_mul_of_dvd_right
    rw [geom_single]
    obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
    omega
  exact (Nat.pow_le_pow_left pl 2).trans (Nat.pow_le_pow_right hp.pos (by omega))

private theorem even_sigma {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+22 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 2 ∣ coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
  by_contra h7
  obtain ⟨h6,l6⟩ := prev_odd hw₀ (by omega) h7
  obtain ⟨h5,l5⟩ := prev_odd hq (by omega) h6
  obtain ⟨h4,l4⟩ := prev_odd hp (by omega) h5
  obtain ⟨h3,l3⟩ := prev_odd hr (by omega) h4
  obtain ⟨h2,l2⟩ := prev_odd hs₀ (by omega) h3
  obtain ⟨h1,l1⟩ := prev_odd ht (by omega) h2
  obtain ⟨_,l0⟩ := prev_odd hu (by omega) h1
  have base : 693 ≤ core d e := Nat.mul_le_mul
    (Nat.mul_le_mul_left (3^2) (first_power (i:=d) (by decide : Nat.Prime 7)))
    (first_power (i:=e) (by decide : Nat.Prime 11))
  exact small.not_ge (le_trans (by decide : 10^21 ≤ 693*31^2*31^2*31^2*31^2*31^2*31^2*31^2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base l0) l1) l2) l3) l4) l5) l6))

private theorem prime_cop {p : ℕ} (hp : p.Prime) (pl : 31 ≤ p) (e : ℕ) : Nat.Coprime 13 (p^e) := by
  apply Nat.Coprime.pow_right
  refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr ?_
  intro h
  exact (by omega : 13 < p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)

set_option maxHeartbeats 650000 in
private theorem permitted {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 31) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+22 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) : allowed z := by
  have ev := even_sigma hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw small
  have c0 : Nat.Coprime 13 (core d e) := Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (by decide : Nat.Coprime 13 (3^2))
      ((by decide : Nat.Coprime 13 7).pow_right (d+1)))
    ((by decide : Nat.Coprime 13 11).pow_right (e+1))
  have c1 := c0.mul_right (prime_cop hu (by omega) (a+1))
  have c2 := c1.mul_right (prime_cop ht (by omega) (b+1))
  have c3 := c2.mul_right (prime_cop hs₀ (by omega) (c+1))
  have c4 := c3.mul_right (prime_cop hr (by omega) (h+1))
  have c5 := c4.mul_right (prime_cop hp (by omega) (i+1))
  have c6 := c5.mul_right (prime_cop hq (by omega) (j+1))
  have c7 := c6.mul_right (prime_cop hw₀ (by omega) (l+1))
  have n13 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mp c7
  have dc : 13 ∣ coef d e := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have ds : 13 ∣ coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _) _) _) _) _)
  have denied := no_small uu hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw small eq
  exact allow_of eq ev n13 ds denied

set_option maxHeartbeats 900000 in
private theorem not_weird {d e a b c h i j l u t s r p q w : ℕ}
    (uu : u ≤ 31) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+22 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (hw : Nat.Weird (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)))
    (hd : ∀ x ∈ (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors, x.Deficient) : False := by
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  have u₀ := hu.pos
  have t₀ := ht.pos
  have s₀ := hs₀.pos
  have r₀ := hr.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have dv : 693*u*t*s*r*p*q*w ∣ n := by
    unfold n
    rw [factor_size]; exact dvd_mul_right ..
  have le := Nat.le_of_dvd hw.pos dv
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have fact : ∑ x ∈ n.divisors, x =
      coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    unfold n
    rw [(cw.pow_right (l+1)).sum_divisors_mul,
        (cq.pow_right (j+1)).sum_divisors_mul,
        (cp.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul,
        (cs.pow_right (c+1)).sum_divisors_mul,
        (ct.pow_right (b+1)).sum_divisors_mul,
        (cu.pow_right (a+1)).sum_divisors_mul,
        geom_eq hu, geom_eq ht, geom_eq hs₀, geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hw₀,core_sum]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have ab : 2*n < ∑ x ∈ n.divisors, x := by omega
  rw [fact] at ab
  have cov := scale hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw (le.trans_lt hs) ab
  have bound : z+1 ≤ 480*7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by
    have pos : 0 < core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) := by unfold core; positivity
    have ub := upper pos hw₀ cw hd excess
    unfold core at ub
    refine ub.trans ?_
    calc
      _ = (2*693)*(7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (480*w)*(7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ok := permitted uu hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hs (fact.symm.trans excess)
  obtain ⟨T,hT,eT⟩ := cov (z+1) bound ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeird693At31

open OMA.OddWeird693At31

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro _
  change closes [(3,2,true),(7,1,false),(11,1,false),(31,1,false)] 49 6
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨t,b⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨s,c⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₃
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨tl, _, ht, _, hb, ts, _, hs₀, _, hc, sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨d,_,rfl,hx₂⟩ := free_slot hx₁
  obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₄
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  have tl₁ : 53 ≤ t := by
    by_contra! hsmall
    have bad : ∀ k ∈ Finset.Ico 49 53, ¬ Nat.Prime k := by decide
    exact bad t (Finset.mem_Ico.mpr ⟨tl,hsmall⟩) ht
  exact not_weird (u:=31) le_rfl (by decide) le_rfl ht tl₁ hs₀ ts hr sr hp rp hq pq hw₀ qw (d:=d) (e:=e)
    (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) hs hw hd
