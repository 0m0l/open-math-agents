import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Tactic

/- The proper divisors of 693 cover the interval up to 480 except for
2, 5, 6, 26, 59. For extra factors of 7 or 11 there are two small residue
representatives in every class, so we can avoid the gap at 59. For each
larger prime round the quotient down to a multiple of four. Deleting
the largest prime bounds the excess by the lifted interval.

Parity and the 13 factor in σ(9) leave just 2 and 6. In these cases σ(n)
is divisible by none of 7, 11 and 9. Using these restrictions, compute
lower bounds for the ordered primes for each possible exponent pattern.
With first prime fixed at 37, start the next prime at 53. Increase
the first four lower bounds until size or deficiency excludes the rest.
Each of 251 distinct surviving prefixes m requires σ(m) ∣ 2mx+z for
the remaining product x. Multiplication by σ(m)/gcd(σ(m),2m) or a
modular inverse excludes both excesses. This works for all powers of 7. -/

namespace OMA.OddWeird693At37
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
  let u := F k a (max 37 z₁)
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
  if m < 111344836373001 then
    if m < 36525627653823 then
      if m < 4794774615477 then
        if m < 684967802211 then
          if m < 485462617101 then
            match m with
            | 7650017991 => 66646528
            | 364790583927 => 10732833749
            | 374850881559 => 3332326400
            | 397458397413 => 3470519936
            | 405660543057 => 108559106579
            | 436552666011 => 3806376704
            | 441988352883 => 3920384000
            | _ => 0
          else
            match m with
            | 485462617101 => 4299776000
            | 528270420447 => 72095714653
            | 528899189049 => 171133669147
            | 575578219293 => 5011230848
            | 576263295531 => 5096499200
            | 623627402013 => 162040995231
            | 632944931157 => 5589708800
            | 652137835041 => 142466878883
            | _ => 0
        else
          if m < 2839623801399 then
            match m with
            | 684967802211 => 28766952673
            | 710538238179 => 6272614400
            | 746308202409 => 6576128000
            | 925652176911 => 133293056
            | 1001733177753 => 5331722240
            | 1091440626507 => 156815360
            | 1198795442229 => 10491453440
            | 2623956170913 => 23334615616
            | _ => 0
          else
            match m with
            | 2839623801399 => 32503308437
            | 3093918470181 => 27452488960
            | 3398238319707 => 30109181440
            | 3702294323343 => 4087152717
            | 4033843068717 => 35688235648
            | 4365391814091 => 1063271393193
            | 4430614518099 => 39141935872
            | 4564964845287 => 1300498921093
            | _ => 0
      else
        if m < 21391080634539 then
          if m < 10657784137077 then
            match m with
            | 4794774615477 => 477318341079
            | 8229428257743 => 2510024609421
            | 8966391982317 => 78922230400
            | 9703355706891 => 2170713702633
            | 9848332177299 => 86559865600
            | 10182173946021 => 268335583360
            | 10472874629679 => 91305743360
            | _ => 0
          else
            match m with
            | 10657784137077 => 3240901030039
            | 11019064955283 => 10644984661147
            | 11612212567263 => 101835136000
            | 12005846891577 => 315688921600
            | 13186749864519 => 346239462400
            | 17874738612423 => 144705989861
            | 19475461473237 => 173525996800
            | 21076184334051 => 460991200353
            | _ => 0
        else
          if m < 30181935689829 then
            match m with
            | 21391080634539 => 190318835200
            | 23149251645597 => 1733058752799
            | 25222318957143 => 223904512000
            | 25885250601903 => 185761912301
            | 27446407963821 => 5485321095535
            | 27479075777307 => 7045277321529
            | 28203332745357 => 250561542400
            | 30146054648787 => 1533996618385
            | _ => 0
          else
            match m with
            | 30181935689829 => 4211738100807
            | 30521414888811 => 8822533948873
            | 30977431048179 => 274809433600
            | 32884795602351 => 291075865600
            | 33523521271317 => 7984201771959
            | 33881967220563 => 8058536808081
            | 35374626343287 => 10476114976469
            | 35587655514873 => 2540319118811
            | _ => 0
    else
      if m < 63996801874929 then
        if m < 48675308734899 then
          if m < 43707882163869 then
            match m with
            | 36525627653823 => 323305216000
            | 37214619734061 => 7491939024623
            | 38542503329253 => 341710470400
            | 39793743462627 => 12176981089889
            | 40673888120943 => 7662070395821
            | 41710380315219 => 7353597429137
            | 42333569230491 => 374779225600
            | _ => 0
          else
            match m with
            | 43707882163869 => 8727824729887
            | 44139660655167 => 235995355648
            | 44316325863117 => 392577452800
            | 45356956668639 => 6664652800
            | 45813040674093 => 3378319525871
            | 47622020865111 => 420296780800
            | 47958763605291 => 13773317815433
            | 48092466086973 => 6941039872
            | _ => 0
        else
          if m < 54381888259083 then
            match m with
            | 48675308734899 => 430568819200
            | 49084925709897 => 266586112000
            | 49915701032967 => 440916736000
            | 52045271518779 => 277641594880
            | 52381559490183 => 8888477483941
            | 52676019041877 => 12827184264439
            | 52822872587331 => 464377957888
            | 53480590698843 => 7840768000
            | _ => 0
          else
            match m with
            | 54381888259083 => 10112232145641
            | 57072445414677 => 504896454400
            | 57393274478463 => 506551552000
            | 58740976669221 => 524572672000
            | 61763331339171 => 13277531740193
            | 62528514573987 => 776244743969
            | 62686128570219 => 553757401600
            | 63920720874087 => 340763697664
            | _ => 0
      else
        if m < 84040928241039 then
          if m < 75458915643573 then
            match m with
            | 63996801874929 => 346561945600
            | 65568094611327 => 15544381073789
            | 67838413110237 => 5748730375519
            | 69644964534453 => 10022461696
            | 69727858759251 => 10192998400
            | 71275217622147 => 637297010480
            | 71439864278013 => 631328838400
            | 73913494881303 => 651479296000
            | _ => 0
          else
            match m with
            | 75458915643573 => 407719936000
            | 76495288914891 => 670535017984
            | 76586336669997 => 681944473600
            | 77133454686981 => 16062232713063
            | 77311633944699 => 17658451663897
            | 78466736174211 => 692425177600
            | 78908678039961 => 426537779200
            | 82881104067531 => 11375526131113
            | _ => 0
        else
          if m < 100566402946317 then
            match m with
            | 84040928241039 => 749761188800
            | 85975126819659 => 12545228800
            | 90303292491489 => 802287616000
            | 92307249051633 => 822318723200
            | 93041575599357 => 501809152000
            | 93820554204993 => 506513612800
            | 94431696670773 => 839316275200
            | 97548523246251 => 526507571200
            | _ => 0
          else
            match m with
            | 100566402946317 => 24719025177999
            | 101276492287509 => 546501529600
            | 102193205986179 => 21666866768257
            | 102222394880067 => 14897459200
            | 106284211895169 => 15485516800
            | 109572349478823 => 974689545440
            | 110346028910271 => 16073574400
            | 110624235555141 => 595898368000
            | _ => 0
  else
    if m < 317498696680473 then
      if m < 162044761519179 then
        if m < 133239243247803 then
          if m < 121307370718149 then
            match m with
            | 111344836373001 => 987430912000
            | 112277056671549 => 996688076800
            | 115019900544087 => 7840768000
            | 116738396671743 => 1036031027200
            | 118578296011329 => 33770916899907
            | 119415565533033 => 642942976000
            | 120349957624281 => 1069014340160
            | _ => 0
          else
            match m with
            | 121307370718149 => 652351897600
            | 121505307904827 => 14373944099289
            | 123999351205653 => 9830888818871
            | 125123170286961 => 30573642435123
            | 126333333384489 => 524572672000
            | 128573852374737 => 1143462811712
            | 130241734963263 => 34932611749181
            | 132386380254513 => 1172574208000
            | _ => 0
        else
          if m < 147432299464989 then
            match m with
            | 133239243247803 => 10555642387801
            | 135103770716607 => 1199617902080
            | 136328230312659 => 1215115792592
            | 139141566268551 => 21179250166693
            | 141905173915197 => 1257663929600
            | 144231598255437 => 774667878400
            | 145171115777457 => 1283660185600
            | 146208190227561 => 36763978019723
            | _ => 0
          else
            match m with
            | 147432299464989 => 42842781389727
            | 147533290338357 => 47463242440279
            | 148392666196929 => 1315709957120
            | 149737564441773 => 1332707643488
            | 151602005038869 => 1345250366720
            | 153290536529823 => 19119279973421
            | 160589323692567 => 14319380261109
            | 160635191954391 => 1424546258720
            | _ => 0
      else
        if m < 217100111386851 then
          if m < 190625868271377 then
            match m with
            | 162044761519179 => 34741509281577
            | 166513677665643 => 1475435886080
            | 173838084443793 => 5319579596371
            | 174970457157573 => 1547894067200
            | 176435374769577 => 1562405574080
            | 176556232700001 => 1567891345280
            | 181196754213321 => 14402505911243
            | 181412421843807 => 28988893893341
            | _ => 0
          else
            match m with
            | 190625868271377 => 35558376482259
            | 192353530441149 => 31118682307775
            | 197423329217499 => 1754557200656
            | 197658310367133 => 1748825476736
            | 211273549828803 => 67636864541889
            | 213649904221677 => 57300240675759
            | 213904198890459 => 41099742993657
            | 216842017337253 => 1924353058784
            | _ => 0
        else
          if m < 255679393576761 then
            match m with
            | 217100111386851 => 1918066651904
            | 223683277419063 => 28444674738837
            | 230193569216457 => 2038258748864
            | 234664648899219 => 76768156379857
            | 234943956158373 => 21825404993671
            | 237173770543941 => 27075011888807
            | 247622384403009 => 56852951821859
            | 249113588604111 => 52099558728333
            | _ => 0
          else
            match m with
            | 255679393576761 => 2263944775040
            | 269797523304771 => 2392827568976
            | 278556204238389 => 55941041579095
            | 284717216846601 => 70778761831915
            | 291972662206533 => 45975677619751
            | 296334984613437 => 2624391527264
            | 305955175147083 => 20094440815273
            | 310214281041819 => 2749023613232
            | _ => 0
    else
      if m < 588286497687273 then
        if m < 439353207133533 then
          if m < 368732133293139 then
            match m with
            | 317498696680473 => 46669231232
            | 320691284718651 => 46789267392473
            | 335711345237037 => 51258520154479
            | 340727161144293 => 3015058156448
            | 343594479969279 => 1866769249280
            | 349409907230769 => 3087519443840
            | 366670916431281 => 33646988916755
            | _ => 0
          else
            match m with
            | 368732133293139 => 83886569868177
            | 374364134891901 => 54904977920
            | 399507117902739 => 3535537421936
            | 401752921349241 => 3547127242880
            | 403241984629407 => 110068814169629
            | 411186836684547 => 3673320135680
            | 432343319374197 => 127262579876119
            | 438802899991533 => 3877686204704
            | _ => 0
        else
          if m < 513170856854271 then
            match m with
            | 439353207133533 => 3946111520000
            | 474868891771659 => 7672017336297
            | 475464429637659 => 30711224092217
            | 482568276687651 => 4327993280000
            | 485536267206837 => 6117678436253
            | 498926523355029 => 13416779168000
            | 499398309396063 => 88618073930461
            | 501995123722323 => 54575995260800
            | _ => 0
          else
            match m with
            | 513170856854271 => 4565287168000
            | 522231422716773 => 81538406173511
            | 529017126956703 => 13973180892320
            | 539934182808867 => 197799853720203
            | 546949910921337 => 1605176331200
            | 568998415795887 => 5091756800000
            | 572497986706569 => 265549452262329
            | 581051598460641 => 15325424204480
            | _ => 0
      else
        if m < 740976753817377 then
          if m < 667662958156887 then
            match m with
            | 588286497687273 => 15784446080000
            | 591904698120351 => 64207053248000
            | 607872245486121 => 67083895840000
            | 619172355929589 => 110697169743127
            | 621112610707281 => 5457599526080
            | 628809264087543 => 265449981208007
            | 646150743361431 => 17311973120000
            | 654546614709141 => 71069468475200
            | _ => 0
          else
            match m with
            | 667662958156887 => 73575885760000
            | 672162962272263 => 209192398527781
            | 680074554873483 => 31424345220841
            | 685120541468517 => 18029910828800
            | 703127929614957 => 643408549705253
            | 718928248942827 => 77947158972800
            | 723202205591943 => 67754902662821
            | 732356660386197 => 6420705324800
            | _ => 0
        else
          if m < 900016966623159 then
            match m with
            | 740976753817377 => 6508538129600
            | 743298698059533 => 5387376326031
            | 766094609878983 => 20176468201760
            | 801878952761271 => 132270595087893
            | 829061290143009 => 616676341649889
            | 841448178063801 => 22129029640640
            | 846157183098381 => 216517042680463
            | 847691517410199 => 91702539968000
            | _ => 0
          else
            match m with
            | 900016966623159 => 8004248012800
            | 995760819186903 => 45974381551541
            | 1084933429860357 => 9549648684160
            | 1191648193453179 => 10473808234240
            | 1344873990227229 => 165246933192607
            | 1357385762792367 => 184534671727597
            | 1477156677790563 => 120973760026081
            | 1637544931248303 => 337027813932781
            | _ => 0

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

private def impossible (d e a b c h u t s r : ℕ) : Prop :=
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  blocks m g (mult m) 2 ∧ blocks m g (mult m) 6

private instance (d e a b c h u t s r : ℕ) : Decidable (impossible d e a b c h u t s r) := by
  unfold impossible; dsimp only; infer_instance

private def sweep (get : ℕ → View) (proj : View → ℕ) (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let y := get lo
    !(y.live && decide (y.u ≤ 37)) || (ok (proj y) && sweep get proj ok (proj y+1) fuel)

private def check (d e a b c h i j l : ℕ) : Bool :=
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 8
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 5
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 4
  sweep (fun z => f z 0 0 0) View.u level₁ 0 2

private def feasible (d e : ℕ) : Prop :=
  coef d e % 7 ≠ 0 ∧ coef d e % 11 ≠ 0 ∧ coef d e % 9 ≠ 0

private instance (d e : ℕ) : Decidable (feasible d e) := by unfold feasible; infer_instance

private def tails (d e : ℕ) : Prop :=
  ∀ a ∈ range 4, ∀ b ∈ range (4-a), ∀ c ∈ range (4-a-b), ∀ h ∈ range (4-a-b-c),
  ∀ i ∈ range (4-a-b-c-h), ∀ j ∈ range (4-a-b-c-h-i), ∀ l ∈ range (4-a-b-c-h-i-j),
    7^d*11^e*37^(a+b+c+h+i+j+l) ≤ 1035211 → check d e a b c h i j l = true

private instance (d e : ℕ) : Decidable (tails d e) := by unfold tails; infer_instance

set_option maxRecDepth 4096 in
private theorem certificate : ∀ d ∈ range 8, ∀ e ∈ range 7,
    7^d*11^e ≤ 1035211 → feasible d e → tails d e := by decide +kernel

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
    (ul : 37 ≤ u) (tl : 53 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r)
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
  let u₁ := F k a (max 37 z₁)
  have hu : u₁ ≤ u := loF (k:=k) (a:=a) (x:=(max 37 z₁)) (max_le ul zu) fu
  have u₀ : 0 < u₁ := posF (k:=k) (a:=a) (p:=(max 37 z₁)) (lt_of_lt_of_le (by decide : 0 < 37) (le_max_left _ _))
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
    (ul : 37 ≤ u) (tl : 53 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r)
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
    (h : ∀ z ≤ x, (get z).live = true ∧ (get z).u ≤ 37 ∧ proj (get z) ≤ x)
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
    (ok : eligible d e a b c h i j l u t s r) (uu : u ≤ 37)
    (hc : check d e a b c h i j l = true) : impossible d e a b c h u t s r := by
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 8
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 5
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 4
  change sweep (fun z => f z 0 0 0) View.u level₁ 0 2 = true at hc
  have cu := hit (x:=u) (fun z hz => by
    have hy := ok z 0 0 0 hz (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,hy.2.1.trans uu,hy.2.1⟩) (Nat.zero_le _) hc
  change sweep (fun z => f u z 0 0) View.t (level₂ u) 0 4 = true at cu
  have ct := hit (x:=t) (fun z hz => by
    have hy := ok u z 0 0 (le_refl _) hz (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,hy.2.1.trans uu,hy.2.2.1⟩) (Nat.zero_le _) cu
  change sweep (fun z => f u t z 0) View.s (level₃ u t) 0 5 = true at ct
  have cs := hit (x:=s) (fun z hz => by
    have hy := ok u t z 0 (le_refl _) (le_refl _) hz (Nat.zero_le _)
    exact ⟨hy.1,hy.2.1.trans uu,hy.2.2.2.1⟩) (Nat.zero_le _) ct
  change sweep (f u t s) View.r (last u t s) 0 8 = true at cs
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

private theorem accept_of {k a x : ℕ} (hp : x.Prime) (lo : 37 ≤ x)
    (h : safe (k*geom x (a+1))) : accept k a x = true := by
  have nd : ∀ p : ℕ, p.Prime → p < 37 → x%p ≠ 0 := by
    intro p hpl pl
    exact fun e => (pl.trans_le lo).ne ((Nat.prime_dvd_prime_iff_eq hpl hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e))
  unfold accept
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by decide) (by decide),nd 3 (by decide) (by decide)⟩,
    nd 5 (by decide) (by decide)⟩,nd 7 (by decide) (by decide)⟩,nd 11 (by decide) (by decide)⟩,
    nd 13 (by decide) (by decide)⟩,h.1⟩,h.2.1⟩,h.2.2⟩

private theorem checked {d e a b c h i j l : ℕ}
    (ht : 7^d*11^e*37^(a+b+c+h+i+j+l) ≤ 1035211) (ok : safe (coef d e)) :
    check d e a b c h i j l = true := by
  have hp : 0 < 7^d*11^e := by positivity
  have bk := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have d7 : d < 8 := by
    by_contra! hd
    exact (by decide : ¬7^8 ≤ 1035211) ((Nat.pow_le_pow_right (by decide : 0 < 7) hd).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans bk))
  have e6 : e < 7 := by
    by_contra! he
    exact (by decide : ¬11^7 ≤ 1035211) ((Nat.pow_le_pow_right (by decide : 0 < 11) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans bk))
  have al : a+b+c+h+i+j+l < 4 := by
    by_contra! ha
    exact (by decide : ¬37^4 ≤ 1035211) ((Nat.pow_le_pow_right (by decide : 0 < 37) ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans ht))
  exact certificate d (mem_range.mpr d7) e (mem_range.mpr e6) bk ok
    a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c (mem_range.mpr (by omega))
    h (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) ht

private theorem factor_size {d e a b c h i j l u t s r p q w : ℕ} :
    core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l)) := by
  unfold core; ring

private theorem bound_extra {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 37 ≤ u) (ut : u+16 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 7^d*11^e*37^(a+b+c+h+i+j+l) ≤ 1035211 := by
  have lo : 693*37*53*55*57*59*61*63 ≤ 693*u*t*s*r*p*q*w :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 37 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 59 ≤ p)) (by omega : 61 ≤ q)) (by omega : 63 ≤ w))
  have he : 37^(a+b+c+h+i+j+l) ≤ u^a*t^b*s^c*r^h*p^i*q^j*w^l := by
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ul a) (Nat.pow_le_pow_left (by omega : 37 ≤ t) b)) (Nat.pow_le_pow_left (by omega : 37 ≤ s) c)) (Nat.pow_le_pow_left (by omega : 37 ≤ r) h)) (Nat.pow_le_pow_left (by omega : 37 ≤ p) i)) (Nat.pow_le_pow_left (by omega : 37 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 37 ≤ w) l))
  rw [factor_size] at small
  have := (Nat.mul_le_mul lo (Nat.mul_le_mul_left (7^d*11^e) he)).trans_lt small
  omega

set_option maxHeartbeats 800000 in
private theorem no_small {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 37) (hu : u.Prime) (ul : 37 ≤ u) (ht : t.Prime) (ut : u+16 ≤ t)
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
  rcases tiny with rfl|rfl
  · exact reject narrowest.1 pos lt dv
  · exact reject narrowest.2 pos lt dv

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

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 37 ≤ u) : (core d e).Coprime u := by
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
private theorem limits {u t s r p q w : ℕ} (ul : 37 ≤ u)
    (ut : u+16 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21) :
    t ≤ 600 ∧ s ≤ 1000 ∧ r ≤ 2000 ∧ p ≤ 7000 ∧ q ≤ 80000 ∧ w ≤ 120000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*37*600*600*600*600*600*600)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 37 ≤ u)) (by omega : 600 ≤ t)) (by omega : 600 ≤ s)) (by omega : 600 ≤ r)) (by omega : 600 ≤ p)) (by omega : 600 ≤ q)) (by omega : 600 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*37*53*1000*1000*1000*1000*1000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 37 ≤ u)) (by omega : 53 ≤ t)) (by omega : 1000 ≤ s)) (by omega : 1000 ≤ r)) (by omega : 1000 ≤ p)) (by omega : 1000 ≤ q)) (by omega : 1000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*37*53*55*2000*2000*2000*2000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 37 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 2000 ≤ r)) (by omega : 2000 ≤ p)) (by omega : 2000 ≤ q)) (by omega : 2000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*37*53*55*57*7000*7000*7000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 37 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 7000 ≤ p)) (by omega : 7000 ≤ q)) (by omega : 7000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*37*53*55*57*59*80000*80000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 37 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 59 ≤ p)) (by omega : 80000 ≤ q)) (by omega : 80000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*37*53*55*57*59*61*120000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 37 ≤ u)) (by omega : 53 ≤ t)) (by omega : 55 ≤ s)) (by omega : 57 ≤ r)) (by omega : 59 ≤ p)) (by omega : 61 ≤ q)) (by omega : 120000000 ≤ w)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 900000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 37 ≤ u) (ht : t.Prime) (ut : u+16 ≤ t)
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
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 37 ≤ u).trans (first_power (i:=a) hu))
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

private theorem prev_odd {p y a : ℕ} (hp : p.Prime) (pl : 37 ≤ p)
    (h : ¬ 2 ∣ y*geom p (a+1)) : ¬2 ∣ y ∧ 37^2 ≤ p^(a+1) := by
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
    (hu : u.Prime) (ul : 37 ≤ u) (ht : t.Prime) (ut : u+16 ≤ t)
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
  exact small.not_ge (le_trans (by decide : 10^21 ≤ 693*37^2*37^2*37^2*37^2*37^2*37^2*37^2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base l0) l1) l2) l3) l4) l5) l6))

private theorem prime_cop {p : ℕ} (hp : p.Prime) (pl : 37 ≤ p) (e : ℕ) : Nat.Coprime 13 (p^e) := by
  apply Nat.Coprime.pow_right
  refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr ?_
  intro h
  exact (by omega : 13 < p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)

set_option maxHeartbeats 650000 in
private theorem permitted {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 37) (hu : u.Prime) (ul : 37 ≤ u) (ht : t.Prime) (ut : u+16 ≤ t)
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
    (uu : u ≤ 37) (hu : u.Prime) (ul : 37 ≤ u) (ht : t.Prime) (ut : u+16 ≤ t)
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

end OMA.OddWeird693At37

open OMA.OddWeird693At37

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro _
  change closes [(3,2,true),(7,1,false),(11,1,false),(37,1,false)] 49 6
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
  exact not_weird (u:=37) le_rfl (by decide) le_rfl ht tl₁ hs₀ ts hr sr hp rp hq pq hw₀ qw (d:=d) (e:=e)
    (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) hs hw hd
