import OMAReductions.R_oeis_a230224_R1

/-!
A finite certificate for the four-prime representations
in the range from eighteen through three thousand.
The compressed table supplies witnesses, which are
independently checked by the kernel.
-/

open OMA.S_oeis_a230224

namespace A230224Finite

private def primeList : List ℕ :=
  [7, 11, 17, 19, 31, 37, 47, 59, 79, 107,
   131, 151, 157, 229, 317, 367, 409, 431, 479, 499,
   521, 541, 739, 787, 1031, 1181, 1307, 1381, 1487, 1601,
   1697, 1747, 1951, 2551, 2749, 2767, 2917]

set_option maxHeartbeats 4000000 in
private theorem primeList_ok (p : ℕ)
    (hp : p ∈ primeList) : InA230223 p := by
  simp only [primeList, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (norm_num [InA230223] <;> done)
    | (unfold InA230223; decide)

private def packedPairs : List ℕ :=
  [
    490447977684208667138080557159046086234691358462987730944,
    691155536248060374241515244053165100760292371505430941955,
    794048226594078423393980027749014040263731087580397043712,
    1514115744409798105349975681661499268085591253451136,
    311289252868793062255953256005681248293046992000275072,
    18440835977402566466158650154131993221144833257266745344,
    882767198592506396792507705379290551595174336758441575235,
    882741376797344639475729442371987884555294258682419740939,
    7665172729319152087860907754929599655068898119423926272,
    1393397696355000579164730475322438984131936521390327366208,
    311289252864693340569289305266523524040802690320564224,
    23658062714334841819771233395457454446987792408576,
    2244891112662220945688510511967044540771510255616896,
    981090849523206887600012852093881942952920602205455385024,
    1863521411674866921774223595579552320591628662049632944141,
    30655148839185971148896498218042826626514277966435844096,
    526836264218527227885770028391313649820430488314052608,
    26052424208992587519151498272138116480388755595294933504,
    7662477704419785179483515994162182080876158522440549376,
    27117820496288523175431196368079894000353412288,
    311289253356638197068966288146575382750361216047120406,
    1590113826023722925263162508025549353078373610483718,
    4969944788568381026303951199488581273343016531678080,
    705426988661044955815968463240427396970921821566154833920,
    239551810371633636022529491302149711088256228016522062,
    29117415276608064304179858078397580036381168150050242560,
    526796899299936484207076366264920678675412520582250496,
    1667812352949633526042613295803731962709057339321470201861,
    1569283665023891638604480308104028101231944535129968345536,
    1765434863077801192991858917929873515762365049154901716992,
    490403811105203457990211231600817909491244125366187984279,
    2255833436154993068738747074739595516477645802865971717376,
    20329583138263058213078175079158405248353991051762991104,
    8979466059853624333245962108951745049420110793540608,
    2157753721571998211287280230790744301706467770180749550739,
    490616394367795403977606787411323039345803264,
    628936768602431438215691607965961007202888014352089088,
    1863514577692920987876696753390161352657899940557946355712,
    33724766304350719841043838279568453923193664640815034368,
    98079714615416886935432670236039133048612638838310830080,
    157853594813279308229358583253535378823708302902912,
    263397671086466204995030711716269283947222270751277056,
    34253944658173737040021760104371092116641678811,
    686560996011336358887054281396396887516623117270139277312,
    2550312034986727220784780331726545793687624105403197947904,
    1514116276164969649681773839437071462002305305411595,
    41377380882192931840797032067597651321161462235871072256,
    18749125132790518844391874575256292620252064149093220352,
    1609130793952919776300667994280952199765632911456387203925,
    1765434863078150784463491712506881763904324528640475791360,
    646521556755432299821500941492034392427736166295406464,
    1667355148462087197673274873827954608784183828976573351168,
    34587645163975327744,
    2831669527353792488208250466207470301765081053120,
    32826696932901693084480773061870056318454203776,
    2451992865385422173373355367511797191127942022383030763520,
    0,
    8979511731687234120159633477359865256610414177812511,
    29975959119778021376,
    1844674407370955264000,
    3236630582308757268852828921341452995803263414811523809280,
    141557464639110950257548851540575479922688,
    0,
    2296905976716334755881673637644863799296,
    11226890202566663492053132830943868779209590571009664,
    0,
    35900407532636998923941052443,
    2942391438462506608048026292128593632547979114626875916288,
    2648971717662261539244178759298271417375679053824,
    691323101154449355763748484298887728558243840,
    623237882301010963766276066432253952,
    0,
    11972621413014756705924586149611790497021399400185856,
    11498821742992353195667187490858515646382080,
    0,
    0,
    135168,
    0,
    0,
    11847270886719393543940850332344442050052096,
    0,
    0,
    3105690979328168701182830269522101416768856653824,
    8912896,
    0,
    838083498911032969414721031130480980661856228484317184,
    44565841414273692301550157824,
    0,
    3288378683994531743429374905563753003764296974336,
    0,
    0,
    39728447488
  ]

private def pairCode (x : ℕ) : ℕ :=
  packedPairs.getD (x / 32) 0 / (64 ^ (x % 32)) % 64

private def pairFirst (x : ℕ) : ℕ :=
  primeList.getD (pairCode x - 1) 0

private def pairSecond (x : ℕ) : ℕ :=
  2 * x - pairFirst x

private def pairCheck (x : ℕ) : Bool :=
  if pairCode x = 0 then false
  else
    decide
      (pairFirst x ≤ pairSecond x ∧
       pairFirst x + pairSecond x = 2 * x) &&
    (List.elem (pairFirst x) primeList &&
     List.elem (pairSecond x) primeList)

private theorem pairCheck_sound (x : ℕ)
    (hx : pairCheck x = true) :
    ∃ p q : ℕ, p ≤ q ∧
      InA230223 p ∧ InA230223 q ∧
      p + q = 2 * x := by
  unfold pairCheck at hx
  by_cases hc : pairCode x = 0
  · rw [if_pos hc] at hx
    cases hx
  · rw [if_neg hc] at hx
    obtain ⟨harith, hmem⟩ :=
      Bool.and_eq_true_iff.mp hx
    obtain ⟨hp, hq⟩ :=
      Bool.and_eq_true_iff.mp hmem
    have ha :
        pairFirst x ≤ pairSecond x ∧
        pairFirst x + pairSecond x = 2 * x :=
      of_decide_eq_true harith
    exact ⟨pairFirst x, pairSecond x, ha.1,
      primeList_ok _ (List.mem_of_elem_eq_true hp),
      primeList_ok _ (List.mem_of_elem_eq_true hq),
      ha.2⟩

private def offsets : List ℕ :=
  [12, 1040, 484, 1413, 31, 1537, 119, 1776,
   317, 2065, 102, 2202, 55, 1244, 13, 1459,
   1159, 375, 1016, 2118, 7, 469, 19]

set_option maxHeartbeats 1000000 in
private theorem offsets_valid :
    offsets.all pairCheck = true := by
  decide

private theorem mergePairs
    (a b c d : ℕ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : InA230223 a) (hb : InA230223 b)
    (hc : InA230223 c) (hd : InA230223 d) :
    ∃ p q r s : ℕ,
      p ≤ q ∧ q ≤ r ∧ r ≤ s ∧
      InA230223 p ∧ InA230223 q ∧
      InA230223 r ∧ InA230223 s ∧
      p + q + r + s = a + b + c + d := by
  by_cases hac : a ≤ c
  · by_cases hbc : b ≤ c
    · exact ⟨a, b, c, d, hab, hbc, hcd,
        ha, hb, hc, hd, rfl⟩
    · by_cases hbd : b ≤ d
      · exact ⟨a, c, b, d, hac, by omega, hbd,
          ha, hc, hb, hd, by omega⟩
      · exact ⟨a, c, d, b, hac, hcd, by omega,
          ha, hc, hd, hb, by omega⟩
  · by_cases hda : d ≤ a
    · exact ⟨c, d, a, b, hcd, hda, hab,
        hc, hd, ha, hb, by omega⟩
    · by_cases hdb : d ≤ b
      · exact ⟨c, a, d, b, by omega, by omega, hdb,
          hc, ha, hd, hb, by omega⟩
      · exact ⟨c, a, b, d, by omega, hab, by omega,
          hc, ha, hb, hd, by omega⟩

private def check (n : ℕ) : Bool :=
  offsets.any fun x =>
    decide (x ≤ n) && pairCheck (n - x)

private theorem check_sound (n : ℕ)
    (hn : check n = true) :
    ∃ p q r s : ℕ,
      p ≤ q ∧ q ≤ r ∧ r ≤ s ∧
      InA230223 p ∧ InA230223 q ∧
      InA230223 r ∧ InA230223 s ∧
      p + q + r + s = 2 * n := by
  unfold check at hn
  obtain ⟨x, hx, hgood⟩ :=
    List.any_eq_true.mp hn
  obtain ⟨hxle, hrest⟩ :=
    Bool.and_eq_true_iff.mp hgood
  have hxn : x ≤ n :=
    of_decide_eq_true hxle
  have hoff : pairCheck x = true :=
    List.all_eq_true.mp offsets_valid x hx
  obtain ⟨a, b, hab, ha, hb, hsumab⟩ :=
    pairCheck_sound x hoff
  obtain ⟨c, d, hcd, hc, hd, hsumcd⟩ :=
    pairCheck_sound (n - x) hrest
  obtain ⟨p, q, r, s, hpq, hqr, hrs,
      hp, hq, hr, hs, hsum⟩ :=
    mergePairs a b c d hab hcd ha hb hc hd
  exact ⟨p, q, r, s, hpq, hqr, hrs,
    hp, hq, hr, hs, by omega⟩

private def checkBlock (b : ℕ) : Bool :=
  (List.range 50).all fun i =>
    let n := 50 * b + i
    if 18 ≤ n ∧ n ≤ 3000 then check n else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem checkedBlock (b : ℕ)
    (hb : b ≤ 60) :
    checkBlock b = true := by
  interval_cases b <;> decide

private theorem finiteResult :
    OMA.R_oeis_a230224_R1.H1 := by
  unfold OMA.R_oeis_a230224_R1.H1
  intro n hn₁ hn₂
  have hb : n / 50 ≤ 60 := by omega
  have hblock := checkedBlock (n / 50) hb
  unfold checkBlock at hblock
  have hmem : n % 50 ∈ List.range 50 := by
    apply List.mem_range.mpr
    exact Nat.mod_lt n (by decide)
  have hgood :=
    List.all_eq_true.mp hblock (n % 50) hmem
  change
    (if 18 ≤ 50 * (n / 50) + n % 50 ∧
        50 * (n / 50) + n % 50 ≤ 3000
      then check (50 * (n / 50) + n % 50)
      else true) = true at hgood
  have he : 50 * (n / 50) + n % 50 = n := by
    omega
  have hn₃ : 18 ≤ n := by omega
  rw [he, if_pos ⟨hn₃, hn₂⟩] at hgood
  exact check_sound n hgood

end A230224Finite

theorem OMA.solution : OMA.R_oeis_a230224_R1.H1 :=
  A230224Finite.finiteResult
