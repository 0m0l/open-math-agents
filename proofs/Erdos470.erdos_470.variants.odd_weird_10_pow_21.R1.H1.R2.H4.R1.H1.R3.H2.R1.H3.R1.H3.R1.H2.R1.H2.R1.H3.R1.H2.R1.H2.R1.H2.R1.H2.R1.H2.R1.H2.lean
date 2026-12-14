import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- The proper divisors of 693 cover the interval up to 480 except for
2, 5, 6, 26, 59. For extra factors of 7 or 11 there are two small residue
representatives in every class, so we can avoid the gap at 59. For each
larger prime round the quotient down to a multiple of four. Deleting
the largest prime bounds the excess by the lifted interval.

Parity and the 13 factor in σ(9) leave just 2 and 6. In these cases σ(n)
is divisible by none of 7, 11 and 9. Using these restrictions, compute
lower bounds for the ordered primes for each possible exponent pattern.
Fix 29, 31 and 37 and raise the next floor until either size or
deficiency prevents further choices. Modular multipliers rule out both
small excesses for 293 of 299 distinct prefix products. The other six
prefixes give seven possible (product, divisor sum) pairs for the final
three powers. Either there is no possible smallest prime, or a prime f
occurs once and f+1 fails to divide the divisor sum. -/

namespace OMA.OddWeird693At293137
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
  let u := F k a (max 29 z₁)
  let t := F k b (max 31 z₂)
  let s := F k c (max 37 z₃)
  let r := F k h (max (s+1) z₄)
  let p := F k i (r+1)
  let q := F k j (p+1)
  let w := F k l (q+1)
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)
  ⟨u,t,s,r,decide (s < 38 ∧ n < 10^21 ∧ 2*n < g)⟩

private def scan := scanWith floorAt

private def mult (m : ℕ) :=
  if m < 59613621591447 then
    if m < 9466437482271 then
      if m < 4605203574279 then
        if m < 1871554769469 then
          if m < 181159844481 then
            match m with
            | 40777677171 => 440600576
            | 44788596237 => 223588352
            | 48799515303 => 440600576
            | 104952382227 => 7294797137
            | 108963301293 => 3650141295
            | 133028815689 => 29753531627
            | 141050653821 => 7722763903
            | 153083411019 => 30127013417
            | 180491357970 => 29850689024
            | _ => 0
          else
            match m with
            | 181159844481 => 44135444611
            | 185170763547 => 31028728121
            | 193192601679 => 2203002880
            | 209236277943 => 6085873941
            | 221269035141 => 42814619879
            | 1123725824991 => 313389116509
            | 1442017609263 => 162936217600
            | 1476686702799 => 13438317568
            | 1810192318011 => 203670272000
            | _ => 0
        else
          if m < 3098803798629 then
            match m with
            | 1871554769469 => 20367027200
            | 1998106181379 => 22030028800
            | 2055642123843 => 134914624321
            | 2194641215613 => 11179417600
            | 2239729478217 => 20367027200
            | 2327001544791 => 456089169461
            | 2391176249847 => 22030028800
            | 2423816832591 => 611479851533
            | 2587711284081 => 29131126963
            | _ => 0
          else
            match m with
            | 3098803798629 => 346239462400
            | 3160166250087 => 979163480069
            | 3369840501951 => 279069147581
            | 3373851421017 => 546786307259
            | 3466978507377 => 386973516800
            | 3896515667583 => 432970812541
            | 4159991557953 => 1229599056451
            | 4203327924873 => 468441625600
            | 4571502633621 => 509175680000
            | _ => 0
      else
        if m < 6518411968761 then
          if m < 5339201763357 then
            match m with
            | 4605203574279 => 105500517157
            | 4632865085079 => 1339613469557
            | 4816952439453 => 274217931551
            | 4934098937691 => 881201152
            | 4946131694889 => 1471848785227
            | 5001039793827 => 18470182689
            | 5142666729123 => 471114921761
            | 5295081653631 => 1226941462397
            | 5307852051117 => 20367027200
            | _ => 0
          else
            match m with
            | 5339201763357 => 1045610667679
            | 5419420144677 => 27277778944
            | 5860114114239 => 651744870400
            | 5904741351663 => 53753270272
            | 5921476565697 => 1826787189699
            | 6105563920071 => 1558929035493
            | 6321876934527 => 2073158648189
            | 6390062558649 => 1112934209947
            | 6473738628819 => 287823672337
            | _ => 0
        else
          if m < 8331347386593 then
            match m with
            | 6518411968761 => 1021182018523
            | 6819230898711 => 1595297025269
            | 6911482037229 => 228910233007
            | 6964638240483 => 773947033600
            | 7026000691941 => 59306230983
            | 7332812949231 => 814681088000
            | 7501087139931 => 432852993913
            | 7885075012353 => 875782169600
            | 8314612172559 => 1454086944717
            | _ => 0
          else
            if m < 8844076540530 then
              match m with
              | 8331347386593 => 1724099586403
              | 8498699526933 => 1693611639991
              | 8535904258959 => 675796844109
              | 8621424429849 => 957250278400
              | 8682786881307 => 36690825529
              | _ => 0
            else
              match m with
              | 8844076540530 => 298506890240
              | 8866874235681 => 101835136000
              | 8876832379569 => 1538075206387
              | 9073367413803 => 1096766545801
              | 9269902448037 => 1972618960519
              | _ => 0
    else
      if m < 21839454314370 then
        if m < 11934996808581 then
          if m < 10830472682337 then
            match m with
            | 9466437482271 => 110150144000
            | 9541861201719 => 1059085414400
            | 9603223653177 => 1714592608539
            | 9725948556093 => 1079452441600
            | 10155485716299 => 1199736000297
            | 10252577619207 => 2421224366629
            | 10272632214537 => 2239714635435
            | 10339573070673 => 3310749070611
            | 10646385327963 => 40734054400
            | _ => 0
          else
            match m with
            | 10830472682337 => 1201654604800
            | 10842182721909 => 3089160098967
            | 11038717756143 => 139924325421
            | 11075922488169 => 194022732800
            | 11260009842543 => 1026221762221
            | 11471897015271 => 2741663602565
            | 11628184551291 => 3249686513433
            | 11750909454207 => 1303489740800
            | 11824857893079 => 209865011200
            | _ => 0
        else
          if m < 15362488509291 then
            match m with
            | 11934996808581 => 1323856768000
            | 12021392927313 => 4029542259731
            | 12180446614413 => 3779844206031
            | 12213917042481 => 452686173555
            | 12303171517329 => 1364590822400
            | 12414462995781 => 3926138525863
            | 12699238249467 => 2848805186969
            | 13184559456453 => 2306330212903
            | 13986743269653 => 154265276672
            | _ => 0
          else
            match m with
            | 15362488509291 => 78283871744
            | 15611165491383 => 2748283541269
            | 16096486698369 => 1387227379587
            | 16738233748929 => 154265276672
            | 17067129112341 => 3536418721975
            | 18113978988567 => 3718109730549
            | 18523092733299 => 3360319954737
            | 18643420305279 => 847331937661
            | 20007132787719 => 3037579283749
            | _ => 0
      else
        if m < 42115318679511 then
          if m < 34446441425319 then
            match m with
            | 21839454314370 => 3641784060928
            | 21920341182201 => 6816084251099
            | 22405662389187 => 6498645200577
            | 22890983596173 => 556841133775
            | 23376304803159 => 268766351360
            | 23616959947119 => 7338926578861
            | 25943293005399 => 4417888463925
            | 29119940905671 => 5529331664101
            | 34294026500811 => 370560260096
            | _ => 0
          else
            match m with
            | 34446441425319 => 10175129518661
            | 34622921864223 => 5578132401053
            | 35998667103861 => 3065714937239
            | 37374412343499 => 4423591933097
            | 37667209435317 => 5905931735255
            | 38184617994831 => 2107280192013
            | 39187347761331 => 11455614976
            | 41040392369823 => 370560260096
            | 41818510668627 => 8803872684689
            | _ => 0
        else
          if m < 50750827428609 then
            match m with
            | 42115318679511 => 3691297075125
            | 43041840983757 => 5813297152
            | 44152865565039 => 11289255530669
            | 44253138541689 => 5201906748763
            | 44413575304329 => 2372690634027
            | 44702545887153 => 5056114502400
            | 45628883781327 => 7615636482189
            | 46896334206183 => 423857754112
            | 48380374260603 => 8189996261657
            | _ => 0
          else
            if m < 55824640047099 then
              match m with
              | 50750827428609 => 458224599040
              | 51575140450449 => 15958260292947
              | 52495577222319 => 9418634944237
              | 54275088314601 => 1773968069120
              | 55062565424559 => 2338085415917
              | _ => 0
            else
              match m with
              | 55824640047099 => 603622789120
              | 56115961858341 => 6320143128000
              | 56729586372921 => 6425797081600
              | 57906307042353 => 8727361742451
              | 58018197853539 => 210671437600
              | _ => 0
  else
    if m < 260052617049687 then
      if m < 116225070261993 then
        if m < 89865310160241 then
          if m < 70658862853887 then
            match m with
            | 59613621591447 => 900222602240
            | 61315588248453 => 306316042240
            | 63724905839133 => 7162828878400
            | 64952154868293 => 1773968069120
            | 66168800318313 => 595691978752
            | 66806536449807 => 603622789120
            | 67774827635361 => 621194329600
            | 69431613824727 => 210671437600
            | 70290688145139 => 38871998476859
            | _ => 0
          else
            match m with
            | 70658862853887 => 8146810880000
            | 71399038780377 => 5397445272891
            | 72297484651161 => 3763494812923
            | 72357648437151 => 671915878400
            | 75138321810321 => 8426857504000
            | 81586773208017 => 733159358464
            | 84891770518401 => 26046792510851
            | 88264953452907 => 22256830071241
            | 88699423582539 => 10183513600000
            | _ => 0
        else
          if m < 100726464068307 then
            match m with
            | 89865310160241 => 29634966224563
            | 91638136387413 => 15899616733687
            | 91644821252523 => 60264693455107
            | 91706183703981 => 1018351360000
            | 94261277456577 => 31250974655939
            | 96062917757499 => 10744243317600
            | 97004746097721 => 870626738176
            | 97965153752697 => 10954914755200
            | 100542376713933 => 12939797743631
            | _ => 0
          else
            match m with
            | 100726464068307 => 30330503821329
            | 100859239320147 => 904993583104
            | 104713732542573 => 939360428032
            | 106801346762649 => 34307881802747
            | 107476333728687 => 12008271943200
            | 109746744432633 => 1018351360000
            | 112998954359907 => 23509743404363
            | 114023075694759 => 36768744379717
            | 114164840937609 => 12841410649600
            | _ => 0
      else
        if m < 154848146254263 then
          if m < 139691620744137 then
            match m with
            | 116225070261993 => 25117137761291
            | 118767024796959 => 11002360796317
            | 120791985695073 => 13482972006400
            | 121896509821317 => 9766564818919
            | 130303165671063 => 14536329194400
            | 132573576375009 => 34625144973667
            | 134353087467291 => 43034398604051
            | 135970824823911 => 40240930995717
            | 138188863067409 => 45333881500627
            | _ => 0
          else
            match m with
            | 139691620744137 => 99636940035193
            | 141716581642251 => 15800357820000
            | 143618817637449 => 16011029257600
            | 143679811268763 => 25646482047161
            | 145030154020983 => 91953407165767
            | 149325525623043 => 16643043570400
            | 151733736753291 => 1639915343872
            | 151841386132821 => 17311973120000
            | 154664058899889 => 50647620323827
            | _ => 0
        else
          if m < 205963068318777 then
            match m with
            | 154848146254263 => 30387636136981
            | 155032233608637 => 17275057883200
            | 163500251909841 => 18340507993600
            | 165122184595599 => 5476758526797
            | 169881946861473 => 19348675840000
            | 174484130720823 => 19715403735040
            | 178679091038679 => 1639474743296
            | 190929267711567 => 7164728797709
            | 201056008507893 => 1003911700480
            | _ => 0
          else
            if m < 226458127105749 then
              match m with
              | 205963068318777 => 23422081280000
              | 211362964047081 => 32595271242763
              | 219033270479331 => 24644254668800
              | 224003629047429 => 25458784000000
              | 225654975139671 => 27433472861493
              | _ => 0
            else
              match m with
              | 226458127105749 => 2464425466880
              | 241770847946859 => 44060057600
              | 243025988999409 => 57653396745267
              | 248732696985003 => 50174937468681
              | 259459001027919 => 16664823917837
              | _ => 0
    else
      if m < 1385778922501743 then
        if m < 454665084078051 then
          if m < 325497123758961 then
            match m with
            | 260052617049687 => 2348401070080
            | 265551587089173 => 1363888947200
            | 271007266864257 => 2464425466880
            | 281567186919711 => 69701957517469
            | 288679652884161 => 32271554598400
            | 289332326231487 => 2687663513600
            | 293281836743511 => 69630912856373
            | 312979183661529 => 54758111931707
            | 313113065373801 => 41489521438603
            | _ => 0
          else
            match m with
            | 325497123758961 => 36365327065600
            | 329589920896929 => 69008142837027
            | 334142314036839 => 109397636278277
            | 374955259634109 => 41895232936960
            | 379925618202207 => 4213174164160
            | 382380116260527 => 8711605276909
            | 385437957971913 => 114322459921899
            | 407750700736071 => 54460264450661
            | 417295351140129 => 2138028680320
            | _ => 0
        else
          if m < 768227211028431 then
            match m with
            | 454665084078051 => 4213174164160
            | 492034817015973 => 58474389547911
            | 494612039977209 => 57048043187200
            | 506503539060057 => 4705090938496
            | 620895965077773 => 71310053984000
            | 641943285927867 => 7131005398400
            | 685350420212997 => 260670315776
            | 705085248478149 => 175449417713447
            | 752761936955259 => 132280458752
            | _ => 0
          else
            if m < 1079900517816351 then
              match m with
              | 768227211028431 => 7131005398400
              | 798161529863313 => 84821176388947
              | 820173453697521 => 260670315776
              | 831369173578713 => 191043310294331
              | 945053418817431 => 303970809638005
              | _ => 0
            else
              match m with
              | 1079900517816351 => 9869012301824
              | 1155855292169193 => 97270226255499
              | 1212736809390183 => 137192295219200
              | 1241893517053959 => 11302087932928
              | 1296373830727437 => 146795857719680
              | _ => 0
      else
        if m < 1965470001425469 then
          if m < 1680407298539739 then
            match m with
            | 1385778922501743 => 4236341657600
            | 1419095921389839 => 12927661500416
            | 1495679073063021 => 1394803325351781
            | 1522371739447251 => 171490369024000
            | 1538380654412679 => 75888258811557
            | 1573977561123429 => 17149036902400
            | 1598829353963919 => 181493443492400
            | 1627362893891889 => 183494822149600
            | 1645158004814709 => 138030596326807
            | _ => 0
          else
            match m with
            | 1680407298539739 => 18528013004800
            | 1682527737752631 => 18349482214960
            | 1692395935628013 => 308530553344
            | 1739594817608571 => 5295427072000
            | 1758617177560551 => 199400515688400
            | 1798564133459709 => 529542707200
            | 1888983111809871 => 393440660145933
            | 1920180040305219 => 572780748800
            | 1957008299169231 => 252478730052493
            | _ => 0
        else
          if m < 2527181882072001 then
            match m with
            | 1965470001425469 => 54106026108160
            | 1974122107081047 => 223222618112000
            | 2021584096131831 => 18410495068160
            | 2049107022762723 => 217400250763361
            | 2101019656696191 => 6425478846800
            | 2190424748470497 => 252805725120000
            | 2236248484544151 => 20282166315008
            | 2285422352293311 => 671180359077565
            | 2478153283357059 => 279028272640000
            | _ => 0
          else
            if m < 3097239056116821 then
              match m with
              | 2527181882072001 => 356262755704003
              | 2562158479403061 => 27902827264000
              | 2572283283893631 => 687333318098813
              | 2749682131058709 => 316007156400000
              | 2779749732273129 => 321289854080000
              | _ => 0
            else
              match m with
              | 3097239056116821 => 2592266559233021
              | 3185416898861967 => 360089040896000
              | 3185665114818879 => 133702283539517
              | 3310841749642119 => 372993780270800
              | 3320966554132689 => 31059716480000
              | _ => 0

private def exceptional (m g : ℕ) : Prop :=
  (m=52810434369 ∧ g=105744138240) ∨
  (m=68854110633 ∧ g=137467379712) ∨
  (m=84897786897 ∧ g=169190621184) ∨
  (m=100941463161 ∧ g=200913862656) ∨
  (m=129017896623 ∧ g=256429535232) ∨
  (m=189181682613 ∧ g=375391690752)

private instance (m g : ℕ) : Decidable (exceptional m g) := by
  unfold exceptional; infer_instance

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

private def impossible (d e a b c h u t s r : ℕ) : Prop :=
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  (blocks m g (mult m) 2 ∧ blocks m g (mult m) 6) ∨ exceptional m g

private instance (d e a b c h u t s r : ℕ) : Decidable (impossible d e a b c h u t s r) := by
  unfold impossible; dsimp only; infer_instance

private def sweep (get : ℕ → View) (proj : View → ℕ) (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let y := get lo
    !(y.live && decide (y.u ≤ 29 ∧ y.t ≤ 31)) || (ok (proj y) && sweep get proj ok (proj y+1) fuel)

private def check (d e a b c h i j l : ℕ) : Bool :=
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 44
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  sweep (fun z => f z 0 0 0) View.u level₁ 0 2

private def feasible (d e : ℕ) : Prop :=
  coef d e % 7 ≠ 0 ∧ coef d e % 11 ≠ 0 ∧ coef d e % 9 ≠ 0

private instance (d e : ℕ) : Decidable (feasible d e) := by unfold feasible; infer_instance

private def tails (d e : ℕ) : Prop :=
  ∀ a ∈ range 5, ∀ b ∈ range (5-a), ∀ c ∈ range (5-a-b), ∀ h ∈ range (5-a-b-c),
  ∀ i ∈ range (5-a-b-c-h), ∀ j ∈ range (5-a-b-c-h-i), ∀ l ∈ range (5-a-b-c-h-i-j),
    7^d*11^e*29^(a+b+c+h+i+j+l) ≤ 14020900 → check d e a b c h i j l = true

private instance (d e : ℕ) : Decidable (tails d e) := by unfold tails; infer_instance

set_option maxRecDepth 4096 in
private theorem certificate : ∀ d ∈ range 9, ∀ e ∈ range 7,
    7^d*11^e ≤ 14020900 → feasible d e → tails d e := by decide +kernel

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

set_option maxHeartbeats 1050000 in
private theorem valid_scan_with (F : ℕ → ℕ → ℕ → ℕ)
    (loF : ∀ {k a p x}, x ≤ p → accept k a p = true → F k a x ≤ p)
    (posF : ∀ {k a p}, 0 < p → 0 < F k a p)
    {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 29 ≤ u) (tl : 31 ≤ t) (scut : s < 38) (ts : 37 ≤ s) (sr : s+2 ≤ r)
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
  let u₁ := F k a (max 29 z₁)
  have hu : u₁ ≤ u := loF (k:=k) (a:=a) (x:=(max 29 z₁)) (max_le ul zu) fu
  have u₀ : 0 < u₁ := posF (k:=k) (a:=a) (p:=(max 29 z₁)) (lt_of_lt_of_le (by decide : 0 < 29) (le_max_left _ _))
  let t₁ := F k b (max 31 z₂)
  have ht : t₁ ≤ t := loF (k:=k) (a:=b) (x:=(max 31 z₂)) (max_le tl zt) ft
  have t₀ : 0 < t₁ := posF (k:=k) (a:=b) (p:=(max 31 z₂)) (lt_of_lt_of_le (by decide : 0 < 31) (le_max_left _ _))
  let s₁ := F k c (max 37 z₃)
  have hs : s₁ ≤ s := loF (k:=k) (a:=c) (x:=(max 37 z₃)) (max_le ts zs) fs
  have s₀ : 0 < s₁ := posF (k:=k) (a:=c) (p:=(max 37 z₃)) (lt_of_lt_of_le (by decide : 0 < 37) (le_max_left _ _))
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
  exact decide_eq_true ⟨hs.trans_lt scut, compare_scan hu ht hs hr hp hq hw u₀ t₀ s₀ r₀ p₀ q₀ w₀ small ab⟩

set_option maxHeartbeats 1050000 in
private theorem valid_scan {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 29 ≤ u) (tl : 31 ≤ t) (scut : s < 38) (ts : 37 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) : eligible d e a b c h i j l u t s r := by
  exact valid_scan_with floorAt floor_le pos_floor ul tl scut ts sr rp pq qw
    fu ft fs fr fp fq fw small ab

private theorem hit {get : ℕ → View} {proj : View → ℕ} {ok : ℕ → Bool} {x lo fuel : ℕ}
    (h : ∀ z ≤ x, (get z).live = true ∧ ((get z).u ≤ 29 ∧ (get z).t ≤ 31) ∧ proj (get z) ≤ x)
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
    (ok : eligible d e a b c h i j l u t s r) (uu : u ≤ 29) (tu : t ≤ 31)
    (hc : check d e a b c h i j l = true) : impossible d e a b c h u t s r := by
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 44
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  change sweep (fun z => f z 0 0 0) View.u level₁ 0 2 = true at hc
  have cu := hit (x:=u) (fun z hz => by
    have hy := ok z 0 0 0 hz (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.1⟩) (Nat.zero_le _) hc
  change sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2 = true at cu
  have ct := hit (x:=t) (fun z hz => by
    have hy := ok u z 0 0 (le_refl _) hz (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.1⟩) (Nat.zero_le _) cu
  change sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2 = true at ct
  have cs := hit (x:=s) (fun z hz => by
    have hy := ok u t z 0 (le_refl _) (le_refl _) hz (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.1⟩) (Nat.zero_le _) ct
  change sweep (f u t s) View.r (last u t s) 0 44 = true at cs
  have cr := hit (x:=r) (fun z hz => by
    have hy := ok u t s z (le_refl _) (le_refl _) (le_refl _) hz
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.2⟩) (Nat.zero_le _) cs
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

private theorem accept_of {k a x : ℕ} (hp : x.Prime) (lo : 29 ≤ x)
    (h : safe (k*geom x (a+1))) : accept k a x = true := by
  have nd : ∀ p : ℕ, p.Prime → p < 29 → x%p ≠ 0 := by
    intro p hpl pl
    exact fun e => (pl.trans_le lo).ne ((Nat.prime_dvd_prime_iff_eq hpl hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e))
  unfold accept
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by decide) (by decide),nd 3 (by decide) (by decide)⟩,
    nd 5 (by decide) (by decide)⟩,nd 7 (by decide) (by decide)⟩,nd 11 (by decide) (by decide)⟩,
    nd 13 (by decide) (by decide)⟩,h.1⟩,h.2.1⟩,h.2.2⟩

private theorem checked {d e a b c h i j l : ℕ}
    (ht : 7^d*11^e*29^(a+b+c+h+i+j+l) ≤ 14020900) (ok : safe (coef d e)) :
    check d e a b c h i j l = true := by
  have hp : 0 < 7^d*11^e := by positivity
  have bk := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have d7 : d < 9 := by
    by_contra! hd
    exact (by decide : ¬7^9 ≤ 14020900) ((Nat.pow_le_pow_right (by decide : 0 < 7) hd).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans bk))
  have e6 : e < 7 := by
    by_contra! he
    exact (by decide : ¬11^7 ≤ 14020900) ((Nat.pow_le_pow_right (by decide : 0 < 11) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans bk))
  have al : a+b+c+h+i+j+l < 5 := by
    by_contra! ha
    exact (by decide : ¬29^5 ≤ 14020900) ((Nat.pow_le_pow_right (by decide : 0 < 29) ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans ht))
  exact certificate d (mem_range.mpr d7) e (mem_range.mpr e6) bk ok
    a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c (mem_range.mpr (by omega))
    h (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) ht

private theorem factor_size {d e a b c h i j l u t s r p q w : ℕ} :
    core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l)) := by
  unfold core; ring

private theorem bound_extra {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 29 ≤ u) (ut : u+2 ≤ t) (ts : t+6 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 7^d*11^e*29^(a+b+c+h+i+j+l) ≤ 14020900 := by
  have lo : 693*29*31*37*39*41*43*45 ≤ 693*u*t*s*r*p*q*w :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 31 ≤ t)) (by omega : 37 ≤ s)) (by omega : 39 ≤ r)) (by omega : 41 ≤ p)) (by omega : 43 ≤ q)) (by omega : 45 ≤ w))
  have he : 29^(a+b+c+h+i+j+l) ≤ u^a*t^b*s^c*r^h*p^i*q^j*w^l := by
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ul a) (Nat.pow_le_pow_left (by omega : 29 ≤ t) b)) (Nat.pow_le_pow_left (by omega : 29 ≤ s) c)) (Nat.pow_le_pow_left (by omega : 29 ≤ r) h)) (Nat.pow_le_pow_left (by omega : 29 ≤ p) i)) (Nat.pow_le_pow_left (by omega : 29 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 29 ≤ w) l))
  rw [factor_size] at small
  have := (Nat.mul_le_mul lo (Nat.mul_le_mul_left (7^d*11^e) he)).trans_lt small
  omega

set_option maxHeartbeats 800000 in
private theorem prime_power_test {f p i x y : ℕ} (eq : f = p) (dx : p^(i+1) ∣ x)
    (dy : geom p (i+1) ∣ y) (ns : ¬ f^2 ∣ x) : f+1 ∣ y := by
  subst f
  cases i with
  | zero => simpa [geom,add_comm] using dy
  | succ j => exact False.elim (ns ((pow_dvd_pow p (by omega : 2 ≤ j+1+1)).trans dx))

private def blocked (x y : ℕ) : Prop :=
  (∃ f ∈ ({3,113,139,503} : Finset ℕ), f.Prime ∧ f ∣ x ∧ ¬ f^2 ∣ x ∧ ¬ f+1 ∣ y) ∨
  (∀ p ∈ Ico 39 2700, ¬ p ∣ x)

private instance (x y : ℕ) : Decidable (blocked x y) := by
  unfold blocked; infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem leftover {m g x y z : ℕ} (special : exceptional m g)
    (tiny : z = 2 ∨ z = 6) (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) : blocked x y := by
  rcases special with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(52810434369*x) := ⟨17603478123*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 105744138240) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 17503377987 + 17624023040*(17482973710*x) = 17624023040*(17503377987*y) := by
      linarith only [eq,ez]
    have dv : 17624023040 ∣ x + 17503377987 := by
      refine ⟨17503377987*y - 17482973710*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    have sol : x = 120645053 ∨ x = 17744668093 := by
      obtain ⟨j,hj⟩ := dv
      clear eb eq
      omega
    rcases sol with hx|hx
    · have hy : y = 120504413 := by linarith only [eq,ez,hx]
      rw [hx,hy]; decide +kernel
    · have hy : y = 17723982536 := by linarith only [eq,ez,hx]
      rw [hx,hy]; decide +kernel
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(68854110633*x) := ⟨22951370211*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 137467379712) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 9301241803 + 22911229952*(9317537491*x) = 22911229952*(9301241803*y) := by
      linarith only [eq,ez]
    have dv : 22911229952 ∣ x + 9301241803 := by
      refine ⟨9301241803*y - 9317537491*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    have sol : x = 13609988149 := by
      obtain ⟨j,hj⟩ := dv
      clear eb eq
      omega
    have hx := sol
    · have hy : y = 13633832720 := by linarith only [eq,ez,hx]
      rw [hx,hy]; decide +kernel
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(84897786897*x) := ⟨28299262299*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 169190621184) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 18492624595 + 28198436864*(18558746236*x) = 28198436864*(18492624595*y) := by
      linarith only [eq,ez]
    have dv : 28198436864 ∣ x + 18492624595 := by
      refine ⟨18492624595*y - 18558746236*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    have sol : x = 9705812269 := by
      obtain ⟨j,hj⟩ := dv
      clear eb eq
      omega
    have hx := sol
    · have hy : y = 9740516063 := by linarith only [eq,ez,hx]
      rw [hx,hy]; decide +kernel
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(100941463161*x) := ⟨33647154387*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 200913862656) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 25999426395 + 33485643776*(26124828889*x) = 33485643776*(25999426395*y) := by
      linarith only [eq,ez]
    have dv : 33485643776 ∣ x + 25999426395 := by
      refine ⟨25999426395*y - 26124828889*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    have sol : x = 7486217381 := by
      obtain ⟨j,hj⟩ := dv
      clear eb eq
      omega
    have hx := sol
    · have hy : y = 7522325498 := by linarith only [eq,ez,hx]
      rw [hx,hy]; decide +kernel
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(129017896623*x) := ⟨43005965541*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 256429535232) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 38677809389 + 42738255872*(38920084684*x) = 42738255872*(38677809389*y) := by
      linarith only [eq,ez]
    have dv : 42738255872 ∣ x + 38677809389 := by
      refine ⟨38677809389*y - 38920084684*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    have sol : x = 4060446483 := by
      obtain ⟨j,hj⟩ := dv
      clear eb eq
      omega
    have hx := sol
    · have hy : y = 4085880857 := by linarith only [eq,ez,hx]
      rw [hx,hy]; decide +kernel
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(189181682613*x) := ⟨63060560871*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 375391690752) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 57533978583 + 62565281792*(57989428876*x) = 62565281792*(57533978583*y) := by
      linarith only [eq,ez]
    have dv : 62565281792 ∣ x + 57533978583 := by
      refine ⟨57533978583*y - 57989428876*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    have sol : x = 5031303209 := by
      obtain ⟨j,hj⟩ := dv
      clear eb eq
      omega
    have hx := sol
    · have hy : y = 5071131995 := by linarith only [eq,ez,hx]
      rw [hx,hy]; decide +kernel

private theorem residual {m g p q w i j l z : ℕ} (rp : 39 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hp : p.Prime) (hq : q.Prime) (hw : w.Prime) (tiny : z = 2 ∨ z = 6)
    (special : exceptional m g)
    (lt : m*(p^(i+1)*q^(j+1)*w^(l+1)) < 10^21)
    (eq : g*(geom p (i+1)*geom q (j+1)*geom w (l+1)) = 2*(m*(p^(i+1)*q^(j+1)*w^(l+1)))+z) : False := by
  have mm : 52810434369 ≤ m := by unfold exceptional at special; omega
  rcases leftover special tiny lt eq with ⟨f,_,hf,hd,ns,ny⟩|no
  · apply ny
    rcases hf.dvd_mul.mp hd with h|h
    · rcases hf.dvd_mul.mp h with h|h
      · exact prime_power_test ((Nat.prime_dvd_prime_iff_eq hf hp).mp (hf.dvd_of_dvd_pow h))
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ns
      · exact prime_power_test ((Nat.prime_dvd_prime_iff_eq hf hq).mp (hf.dvd_of_dvd_pow h))
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) ns
    · exact prime_power_test ((Nat.prime_dvd_prime_iff_eq hf hw).mp (hf.dvd_of_dvd_pow h))
        (dvd_mul_left _ _) (dvd_mul_left _ _) ns
  · have lim : p < 2700 := by
      by_contra! big
      have one {a b : ℕ} (ha : 2700 ≤ a) : 2700 ≤ a^(b+1) :=
        ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) (by omega : 1 ≤ b+1))
      exact lt.not_ge (le_trans (by decide : 10^21 ≤ 52810434369*(2700*2700*2700))
        (Nat.mul_le_mul mm (Nat.mul_le_mul (Nat.mul_le_mul (one big) (one (by omega))) (one (by omega)))))
    exact no p (mem_Ico.mpr ⟨rp,lim⟩) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self _ (Nat.succ_ne_zero i)) _) _)

private theorem no_small {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 29) (tu : t ≤ 31) (scut : s < 38) (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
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
  have narrowest := narrow (valid_scan ul (by omega) scut (by omega) sr rp pq qw
    fu ft fs fr fp fq fw small (by omega)) uu tu ck
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let y := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  have pos : 0 < m := by
    have := hu.pos; have := ht.pos; have := hs₀.pos; have := hr.pos
    unfold m core; positivity
  have lt : m*x < 10^21 := by
    unfold m x; simpa only [mul_assoc] using small
  let v := geom p (i+1)*geom q (j+1)*geom w (l+1)
  have prod : y*v = 2*(m*x)+z := by
    have ort : m*x = core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by unfold m x; ring
    rw [ort, ← eq]
    unfold y v; ring
  rcases narrowest with hn|ex
  · have dv : y ∣ 2*(m*x)+z := ⟨v,prod.symm⟩
    rcases tiny with rfl|rfl
    · exact reject hn.1 pos lt dv
    · exact reject hn.2 pos lt dv
  · exact residual (by omega : 39 ≤ p) pq qw hp hq hw₀ tiny ex lt prod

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

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 29 ≤ u) : (core d e).Coprime u := by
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
private theorem limits {u t s r p q w : ℕ} (ul : 29 ≤ u)
    (ut : u+2 ≤ t) (ts : t+6 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21) :
    t ≤ 610 ∧ s ≤ 1100 ∧ r ≤ 2600 ∧ p ≤ 10500 ∧ q ≤ 165000 ∧ w ≤ 660000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*610*610*610*610*610*610)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 610 ≤ t)) (by omega : 610 ≤ s)) (by omega : 610 ≤ r)) (by omega : 610 ≤ p)) (by omega : 610 ≤ q)) (by omega : 610 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*31*1100*1100*1100*1100*1100)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 31 ≤ t)) (by omega : 1100 ≤ s)) (by omega : 1100 ≤ r)) (by omega : 1100 ≤ p)) (by omega : 1100 ≤ q)) (by omega : 1100 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*31*37*2600*2600*2600*2600)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 31 ≤ t)) (by omega : 37 ≤ s)) (by omega : 2600 ≤ r)) (by omega : 2600 ≤ p)) (by omega : 2600 ≤ q)) (by omega : 2600 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*31*37*39*10500*10500*10500)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 31 ≤ t)) (by omega : 37 ≤ s)) (by omega : 39 ≤ r)) (by omega : 10500 ≤ p)) (by omega : 10500 ≤ q)) (by omega : 10500 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*31*37*39*41*165000*165000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 31 ≤ t)) (by omega : 37 ≤ s)) (by omega : 39 ≤ r)) (by omega : 41 ≤ p)) (by omega : 165000 ≤ q)) (by omega : 165000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*31*37*39*41*43*660000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 31 ≤ t)) (by omega : 37 ≤ s)) (by omega : 39 ≤ r)) (by omega : 41 ≤ p)) (by omega : 43 ≤ q)) (by omega : 660000000 ≤ w)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 1050000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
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
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 29 ≤ u).trans (first_power (i:=a) hu))
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 ((by omega : 31 ≤ t).trans (first_power (i:=b) ht))
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 ((by omega : 37 ≤ s).trans (first_power (i:=c) hs₀))
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 ((by omega : 39 ≤ r).trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 41 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 43 ≤ q).trans (first_power (i:=j) hq))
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

private theorem prev_odd {p y a : ℕ} (hp : p.Prime) (pl : 29 ≤ p)
    (h : ¬ 2 ∣ y*geom p (a+1)) : ¬2 ∣ y ∧ 29^2 ≤ p^(a+1) := by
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
    (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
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
  exact small.not_ge (le_trans (by decide : 10^21 ≤ 693*29^2*29^2*29^2*29^2*29^2*29^2*29^2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base l0) l1) l2) l3) l4) l5) l6))

private theorem prime_cop {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) (e : ℕ) : Nat.Coprime 13 (p^e) := by
  apply Nat.Coprime.pow_right
  refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr ?_
  intro h
  exact (by omega : 13 < p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)

set_option maxHeartbeats 650000 in
private theorem permitted {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 29) (tu : t ≤ 31) (scut : s < 38) (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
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
  have denied := no_small uu tu scut hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw small eq
  exact allow_of eq ev n13 ds denied

set_option maxHeartbeats 900000 in
private theorem not_weird {d e a b c h i j l u t s r p q w : ℕ}
    (uu : u ≤ 29) (tu : t ≤ 31) (scut : s < 38) (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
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
  have ok := permitted uu tu scut hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hs (fact.symm.trans excess)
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

end OMA.OddWeird693At293137

open OMA.OddWeird693At293137

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  change closes [(3,2,true),(7,1,false),(11,1,false),(29,1,false),(31,1,false),(37,1,false)] 39 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨d,_,rfl,hx₂⟩ := free_slot hx₁
  obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain ⟨b,_,rfl,hx₅⟩ := free_slot hx₄
  obtain ⟨c,_,rfl,hx₆⟩ := free_slot hx₅
  obtain rfl := List.forall₂_nil_left_iff.mp hx₆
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
  exact not_weird (u:=29) (t:=31) (s:=37) le_rfl le_rfl (by decide) (by decide) le_rfl (by decide) le_rfl
    (by decide) le_rfl hr sr hp rp hq pq hw₀ qw (d:=d) (e:=e) (a:=a) (b:=b) (c:=c) (h:=h)
    (i:=i) (j:=j) (l:=l) hs hw hd
