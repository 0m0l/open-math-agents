import OMAReductions.R_oeis_a121571_R1_H3_R1
import Mathlib.Tactic.Eval
/- The fixed-cardinality recurrence and packed population count follow Patrick Sufka’s A121571 proof archive. -/
namespace FourthH4
private def h4CompactNat (x width : Nat) :=
  if x >>> width = 0 then x else x &&& ((1 <<< width)-1)
private def h4TargetWidth (ps : Array Nat) (N n k : Nat) (goals : List (Nat × Nat)) : Nat :=
  let maxSum := ps[n]?.getD 0 - ps[n-k]?.getD 0
  goals.foldl (fun width (t,u) =>
    if k ≤ t ∧ t-k ≤ N-n then
      let need := ps[n+t-k]?.getD 0 - ps[n]?.getD 0
      max width (min (maxSum+1) (u-need) - ps[k]?.getD 0)
    else width) 0
private def h4TargetSnap (ps : Array Nat) (N kmax : Nat) (goals : List (Nat × Nat)) : List Nat :=
  let final := (List.range N).foldl (fun (old : Array Nat) d =>
    let n := d+1
    let w := ps[n]?.getD 0 - ps[d]?.getD 0
    ((List.range (kmax+1)).map fun k =>
      if n < k then 0 else
      let width := h4TargetWidth ps N n k goals
      if width=0 then 0 else
      let a := h4CompactNat (old[k]?.getD 0) width
      if k=0 then a else
      let shift := w - (ps[k]?.getD 0 - ps[k-1]?.getD 0)
      if width ≤ shift then a else
      a ||| ((h4CompactNat (old[k-1]?.getD 0) (width-shift)) <<< shift)).toArray
    ) ([1] : List Nat).toArray
  final.toList
private def h4WitnessPs : Array Nat := ([0,10,71,190,538,1081,2247,5194,9042,16851,28625,42870,63202,96079,146568,204259,288222,394104,512430,674722,872465,1133891,1502763,1936348,2405310,2951475,3539634,4218998,5302934,6530017,7997831,9553252,11606937,13773127,16304682,19245981,22486799,26219070,30496677,34968690,40513954,46295154,52570731,59105061,67363892,77667948,88731439,100190016,112470414,126065450,140121294,156659319,174836279,194771073,216588216,239061468,263592049,289570547,316296580,347005125,384017100,422996066,462987420,505062583,555077636,608818960,669228657,731043172,795740684,864950318,940538346,1021192007,1107161744,1196818672,1292227193,1395729680,1503467020,1620062574,1748486177,1879379394,2023159182,2169626370,2324382136,2484855761,2654201441,2835942711,3024130942,3215606226,3413784609,3633131161,3867502555,4109669424,4368008999,4634732141,4914411160,5221412062,5533154203,5890079902,6263105009,6664165184,7082787463,7519542401,7962470458,8424310954,8919010103,9434247683,9970656673,10514265683,11079910123,11668253212,12272103690,12883821823,13544372581,14247802565,14960052880,15690192442,16447795089,17233628368,18029044869,18883814365,19759087166,20665803779,21615754218,22621899813,23674767262,24788303410,25952232176,27155063299,28397763910,29667589320,30992994020,32361265505,33758686891] : List Nat).toArray
private def h4DropLow (xs cuts : List Nat) : List Nat := xs.zipWith (fun x b => x >>> b) cuts
private def h4Crop (v n : Nat) := v &&& ((1 <<< n)-1)
private noncomputable def h4l2_1 (x : Nat) : Nat := x ||| (x <<< 51)
private noncomputable def h4l3_1 (x : Nat) : Nat := (h4l2_1 x) ||| (x <<< 109)
private noncomputable def h4l3_2 (x : Nat) : Nat := x ||| ((h4l2_1 x) <<< 58)
private noncomputable def h4l4_1 (x : Nat) : Nat := (h4l3_1 x) ||| (x <<< 338)
private noncomputable def h4l4_2 (x : Nat) : Nat := (h4l3_2 x) ||| ((h4l3_1 x) <<< 287)
private noncomputable def h4l4_3 (x : Nat) : Nat := x ||| ((h4l3_2 x) <<< 229)
private noncomputable def h4l5_1 (x : Nat) : Nat := (h4l4_1 x) ||| (x <<< 533)
private noncomputable def h4l5_2 (x : Nat) : Nat := (h4l4_2 x) ||| ((h4l4_1 x) <<< 482)
private noncomputable def h4l5_3 (x : Nat) : Nat := (h4l4_3 x) ||| ((h4l4_2 x) <<< 424)
private noncomputable def h4l5_4 (x : Nat) : Nat := x ||| ((h4l4_3 x) <<< 195)
private noncomputable def h4l6_1 (x : Nat) : Nat := (h4l5_1 x) ||| (x <<< 1156)
private noncomputable def h4l6_2 (x : Nat) : Nat := (h4l5_2 x) ||| ((h4l5_1 x) <<< 1105)
private noncomputable def h4l6_3 (x : Nat) : Nat := (h4l5_3 x) ||| ((h4l5_2 x) <<< 1047)
private noncomputable def h4l6_4 (x : Nat) : Nat := (h4l5_4 x) ||| ((h4l5_3 x) <<< 818)
private noncomputable def h4l6_5 (x : Nat) : Nat := x ||| ((h4l5_4 x) <<< 623)
private noncomputable def h4l7_1 (x : Nat) : Nat := (h4l6_1 x) ||| (x <<< 2937)
private noncomputable def h4l7_2 (x : Nat) : Nat := (h4l6_2 x) ||| ((h4l6_1 x) <<< 2886)
private noncomputable def h4l7_3 (x : Nat) : Nat := (h4l6_3 x) ||| ((h4l6_2 x) <<< 2828)
private noncomputable def h4l7_4 (x : Nat) : Nat := (h4l6_4 x) ||| ((h4l6_3 x) <<< 2599)
private noncomputable def h4l7_5 (x : Nat) : Nat := (h4l6_5 x) ||| ((h4l6_4 x) <<< 2404)
private noncomputable def h4l7_6 (x : Nat) : Nat := x ||| ((h4l6_5 x) <<< 1781)
private noncomputable def h4l8_1 (x : Nat) : Nat := (h4l7_1 x) ||| (x <<< 3838)
private noncomputable def h4l8_2 (x : Nat) : Nat := (h4l7_2 x) ||| ((h4l7_1 x) <<< 3787)
private noncomputable def h4l8_3 (x : Nat) : Nat := (h4l7_3 x) ||| ((h4l7_2 x) <<< 3729)
private noncomputable def h4l8_4 (x : Nat) : Nat := (h4l7_4 x) ||| ((h4l7_3 x) <<< 3500)
private noncomputable def h4l8_5 (x : Nat) : Nat := (h4l7_5 x) ||| ((h4l7_4 x) <<< 3305)
private noncomputable def h4l8_6 (x : Nat) : Nat := (h4l7_6 x) ||| ((h4l7_5 x) <<< 2682)
private noncomputable def h4l8_7 (x : Nat) : Nat := x ||| ((h4l7_6 x) <<< 901)
private noncomputable def h4l9_1 (x : Nat) : Nat := (h4l8_1 x) ||| (x <<< 7799)
private noncomputable def h4l9_2 (x : Nat) : Nat := (h4l8_2 x) ||| ((h4l8_1 x) <<< 7748)
private noncomputable def h4l9_3 (x : Nat) : Nat := (h4l8_3 x) ||| ((h4l8_2 x) <<< 7690)
private noncomputable def h4l9_4 (x : Nat) : Nat := (h4l8_4 x) ||| ((h4l8_3 x) <<< 7461)
private noncomputable def h4l9_5 (x : Nat) : Nat := (h4l8_5 x) ||| ((h4l8_4 x) <<< 7266)
private noncomputable def h4l9_6 (x : Nat) : Nat := (h4l8_6 x) ||| ((h4l8_5 x) <<< 6643)
private noncomputable def h4l9_7 (x : Nat) : Nat := (h4l8_7 x) ||| ((h4l8_6 x) <<< 4862)
private noncomputable def h4l10_1 (x : Nat) : Nat := (h4l9_1 x) ||| (x <<< 11764)
private noncomputable def h4l10_2 (x : Nat) : Nat := (h4l9_2 x) ||| ((h4l9_1 x) <<< 11713)
private noncomputable def h4l10_3 (x : Nat) : Nat := (h4l9_3 x) ||| ((h4l9_2 x) <<< 11655)
private noncomputable def h4l10_4 (x : Nat) : Nat := (h4l9_4 x) ||| ((h4l9_3 x) <<< 11426)
private noncomputable def h4l10_5 (x : Nat) : Nat := (h4l9_5 x) ||| ((h4l9_4 x) <<< 11231)
private noncomputable def h4l10_6 (x : Nat) : Nat := (h4l9_6 x) ||| ((h4l9_5 x) <<< 10608)
private noncomputable def h4l10_7 (x : Nat) : Nat := (h4l9_7 x) ||| ((h4l9_6 x) <<< 8827)
private noncomputable def h4l11_1 (x : Nat) : Nat := (h4l10_1 x) ||| (x <<< 14235)
private noncomputable def h4l11_2 (x : Nat) : Nat := (h4l10_2 x) ||| ((h4l10_1 x) <<< 14184)
private noncomputable def h4l11_3 (x : Nat) : Nat := (h4l10_3 x) ||| ((h4l10_2 x) <<< 14126)
private noncomputable def h4l11_4 (x : Nat) : Nat := (h4l10_4 x) ||| ((h4l10_3 x) <<< 13897)
private noncomputable def h4l11_5 (x : Nat) : Nat := (h4l10_5 x) ||| ((h4l10_4 x) <<< 13702)
private noncomputable def h4l11_6 (x : Nat) : Nat := (h4l10_6 x) ||| ((h4l10_5 x) <<< 13079)
private noncomputable def h4l11_7 (x : Nat) : Nat := (h4l10_7 x) ||| ((h4l10_6 x) <<< 11298)
private noncomputable def h4l12_1 (x : Nat) : Nat := (h4l11_1 x) ||| (x <<< 20322)
private noncomputable def h4l12_2 (x : Nat) : Nat := (h4l11_2 x) ||| ((h4l11_1 x) <<< 20271)
private noncomputable def h4l12_3 (x : Nat) : Nat := (h4l11_3 x) ||| ((h4l11_2 x) <<< 20213)
private noncomputable def h4l12_4 (x : Nat) : Nat := (h4l11_4 x) ||| ((h4l11_3 x) <<< 19984)
private noncomputable def h4l12_5 (x : Nat) : Nat := (h4l11_5 x) ||| ((h4l11_4 x) <<< 19789)
private noncomputable def h4l12_6 (x : Nat) : Nat := (h4l11_6 x) ||| ((h4l11_5 x) <<< 19166)
private noncomputable def h4l12_7 (x : Nat) : Nat := (h4l11_7 x) ||| ((h4l11_6 x) <<< 17385)
private noncomputable def h4l13_1 (x : Nat) : Nat := (h4l12_1 x) ||| (x <<< 32867)
private noncomputable def h4l13_2 (x : Nat) : Nat := (h4l12_2 x) ||| ((h4l12_1 x) <<< 32816)
private noncomputable def h4l13_3 (x : Nat) : Nat := (h4l12_3 x) ||| ((h4l12_2 x) <<< 32758)
private noncomputable def h4l13_4 (x : Nat) : Nat := (h4l12_4 x) ||| ((h4l12_3 x) <<< 32529)
private noncomputable def h4l13_5 (x : Nat) : Nat := (h4l12_5 x) ||| ((h4l12_4 x) <<< 32334)
private noncomputable def h4l13_6 (x : Nat) : Nat := (h4l12_6 x) ||| ((h4l12_5 x) <<< 31711)
private noncomputable def h4l13_7 (x : Nat) : Nat := (h4l12_7 x) ||| ((h4l12_6 x) <<< 29930)
private noncomputable def h4l14_1 (x : Nat) : Nat := (h4l13_1 x) ||| (x <<< 50479)
private noncomputable def h4l14_2 (x : Nat) : Nat := (h4l13_2 x) ||| ((h4l13_1 x) <<< 50428)
private noncomputable def h4l14_3 (x : Nat) : Nat := (h4l13_3 x) ||| ((h4l13_2 x) <<< 50370)
private noncomputable def h4l14_4 (x : Nat) : Nat := (h4l13_4 x) ||| ((h4l13_3 x) <<< 50141)
private noncomputable def h4l14_5 (x : Nat) : Nat := (h4l13_5 x) ||| ((h4l13_4 x) <<< 49946)
private noncomputable def h4l14_6 (x : Nat) : Nat := (h4l13_6 x) ||| ((h4l13_5 x) <<< 49323)
private noncomputable def h4l14_7 (x : Nat) : Nat := (h4l13_7 x) ||| ((h4l13_6 x) <<< 47542)
private noncomputable def h4l15_1 (x : Nat) : Nat := (h4l14_1 x) ||| (x <<< 57681)
private noncomputable def h4l15_2 (x : Nat) : Nat := (h4l14_2 x) ||| ((h4l14_1 x) <<< 57630)
private noncomputable def h4l15_3 (x : Nat) : Nat := (h4l14_3 x) ||| ((h4l14_2 x) <<< 57572)
private noncomputable def h4l15_4 (x : Nat) : Nat := (h4l14_4 x) ||| ((h4l14_3 x) <<< 57343)
private noncomputable def h4l15_5 (x : Nat) : Nat := (h4l14_5 x) ||| ((h4l14_4 x) <<< 57148)
private noncomputable def h4l15_6 (x : Nat) : Nat := (h4l14_6 x) ||| ((h4l14_5 x) <<< 56525)
private noncomputable def h4l15_7 (x : Nat) : Nat := (h4l14_7 x) ||| ((h4l14_6 x) <<< 54744)
private noncomputable def h4l16_1 (x : Nat) : Nat := (h4l15_1 x) ||| (x <<< 83953)
private noncomputable def h4l16_2 (x : Nat) : Nat := (h4l15_2 x) ||| ((h4l15_1 x) <<< 83902)
private noncomputable def h4l16_3 (x : Nat) : Nat := (h4l15_3 x) ||| ((h4l15_2 x) <<< 83844)
private noncomputable def h4l16_4 (x : Nat) : Nat := (h4l15_4 x) ||| ((h4l15_3 x) <<< 83615)
private noncomputable def h4l16_5 (x : Nat) : Nat := (h4l15_5 x) ||| ((h4l15_4 x) <<< 83420)
private noncomputable def h4l16_6 (x : Nat) : Nat := (h4l15_6 x) ||| ((h4l15_5 x) <<< 82797)
private noncomputable def h4l16_7 (x : Nat) : Nat := (h4l15_7 x) ||| ((h4l15_6 x) <<< 81016)
private noncomputable def h4l17_1 (x : Nat) : Nat := (h4l16_1 x) ||| (x <<< 105872)
private noncomputable def h4l17_2 (x : Nat) : Nat := (h4l16_2 x) ||| ((h4l16_1 x) <<< 105821)
private noncomputable def h4l17_3 (x : Nat) : Nat := (h4l16_3 x) ||| ((h4l16_2 x) <<< 105763)
private noncomputable def h4l17_4 (x : Nat) : Nat := (h4l16_4 x) ||| ((h4l16_3 x) <<< 105534)
private noncomputable def h4l17_5 (x : Nat) : Nat := (h4l16_5 x) ||| ((h4l16_4 x) <<< 105339)
private noncomputable def h4l17_6 (x : Nat) : Nat := (h4l16_6 x) ||| ((h4l16_5 x) <<< 104716)
private noncomputable def h4l17_7 (x : Nat) : Nat := (h4l16_7 x) ||| ((h4l16_6 x) <<< 102935)
private noncomputable def h4l18_1 (x : Nat) : Nat := (h4l17_1 x) ||| (x <<< 118316)
private noncomputable def h4l18_2 (x : Nat) : Nat := (h4l17_2 x) ||| ((h4l17_1 x) <<< 118265)
private noncomputable def h4l18_3 (x : Nat) : Nat := (h4l17_3 x) ||| ((h4l17_2 x) <<< 118207)
private noncomputable def h4l18_4 (x : Nat) : Nat := (h4l17_4 x) ||| ((h4l17_3 x) <<< 117978)
private noncomputable def h4l18_5 (x : Nat) : Nat := (h4l17_5 x) ||| ((h4l17_4 x) <<< 117783)
private noncomputable def h4l18_6 (x : Nat) : Nat := (h4l17_6 x) ||| ((h4l17_5 x) <<< 117160)
private noncomputable def h4l18_7 (x : Nat) : Nat := (h4l17_7 x) ||| ((h4l17_6 x) <<< 115379)
private noncomputable def h4l19_1 (x : Nat) : Nat := (h4l18_1 x) ||| (x <<< 162282)
private noncomputable def h4l19_2 (x : Nat) : Nat := (h4l18_2 x) ||| ((h4l18_1 x) <<< 162231)
private noncomputable def h4l19_3 (x : Nat) : Nat := (h4l18_3 x) ||| ((h4l18_2 x) <<< 162173)
private noncomputable def h4l19_4 (x : Nat) : Nat := (h4l18_4 x) ||| ((h4l18_3 x) <<< 161944)
private noncomputable def h4l19_5 (x : Nat) : Nat := (h4l18_5 x) ||| ((h4l18_4 x) <<< 161749)
private noncomputable def h4l19_6 (x : Nat) : Nat := (h4l18_6 x) ||| ((h4l18_5 x) <<< 161126)
private noncomputable def h4l19_7 (x : Nat) : Nat := (h4l18_7 x) ||| ((h4l18_6 x) <<< 159345)
private noncomputable def h4l20_1 (x : Nat) : Nat := (h4l19_1 x) ||| (x <<< 197733)
private noncomputable def h4l20_2 (x : Nat) : Nat := (h4l19_2 x) ||| ((h4l19_1 x) <<< 197682)
private noncomputable def h4l20_3 (x : Nat) : Nat := (h4l19_3 x) ||| ((h4l19_2 x) <<< 197624)
private noncomputable def h4l20_4 (x : Nat) : Nat := (h4l19_4 x) ||| ((h4l19_3 x) <<< 197395)
private noncomputable def h4l20_5 (x : Nat) : Nat := (h4l19_5 x) ||| ((h4l19_4 x) <<< 197200)
private noncomputable def h4l20_6 (x : Nat) : Nat := (h4l19_6 x) ||| ((h4l19_5 x) <<< 196577)
private noncomputable def h4l20_7 (x : Nat) : Nat := (h4l19_7 x) ||| ((h4l19_6 x) <<< 194796)
private noncomputable def h4l21_1 (x : Nat) : Nat := (h4l20_1 x) ||| (x <<< 261416)
private noncomputable def h4l21_2 (x : Nat) : Nat := (h4l20_2 x) ||| ((h4l20_1 x) <<< 261365)
private noncomputable def h4l21_3 (x : Nat) : Nat := (h4l20_3 x) ||| ((h4l20_2 x) <<< 261307)
private noncomputable def h4l21_4 (x : Nat) : Nat := (h4l20_4 x) ||| ((h4l20_3 x) <<< 261078)
private noncomputable def h4l21_5 (x : Nat) : Nat := (h4l20_5 x) ||| ((h4l20_4 x) <<< 260883)
private noncomputable def h4l21_6 (x : Nat) : Nat := (h4l20_6 x) ||| ((h4l20_5 x) <<< 260260)
private noncomputable def h4l21_7 (x : Nat) : Nat := (h4l20_7 x) ||| ((h4l20_6 x) <<< 258479)
private noncomputable def h4l22_1 (x : Nat) : Nat := (h4l21_1 x) ||| (x <<< 368862)
private noncomputable def h4l22_2 (x : Nat) : Nat := (h4l21_2 x) ||| ((h4l21_1 x) <<< 368811)
private noncomputable def h4l22_3 (x : Nat) : Nat := (h4l21_3 x) ||| ((h4l21_2 x) <<< 368753)
private noncomputable def h4l22_4 (x : Nat) : Nat := (h4l21_4 x) ||| ((h4l21_3 x) <<< 368524)
private noncomputable def h4l22_5 (x : Nat) : Nat := (h4l21_5 x) ||| ((h4l21_4 x) <<< 368329)
private noncomputable def h4l22_6 (x : Nat) : Nat := (h4l21_6 x) ||| ((h4l21_5 x) <<< 367706)
private noncomputable def h4l22_7 (x : Nat) : Nat := (h4l21_7 x) ||| ((h4l21_6 x) <<< 365925)
private noncomputable def h4l23_1 (x : Nat) : Nat := (h4l22_1 x) ||| (x <<< 433575)
private noncomputable def h4l23_2 (x : Nat) : Nat := (h4l22_2 x) ||| ((h4l22_1 x) <<< 433524)
private noncomputable def h4l23_3 (x : Nat) : Nat := (h4l22_3 x) ||| ((h4l22_2 x) <<< 433466)
private noncomputable def h4l23_4 (x : Nat) : Nat := (h4l22_4 x) ||| ((h4l22_3 x) <<< 433237)
private noncomputable def h4l23_5 (x : Nat) : Nat := (h4l22_5 x) ||| ((h4l22_4 x) <<< 433042)
private noncomputable def h4l23_6 (x : Nat) : Nat := (h4l22_6 x) ||| ((h4l22_5 x) <<< 432419)
private noncomputable def h4l23_7 (x : Nat) : Nat := (h4l22_7 x) ||| ((h4l22_6 x) <<< 430638)
private noncomputable def h4l24_1 (x : Nat) : Nat := (h4l23_1 x) ||| (x <<< 468952)
private noncomputable def h4l24_2 (x : Nat) : Nat := (h4l23_2 x) ||| ((h4l23_1 x) <<< 468901)
private noncomputable def h4l24_3 (x : Nat) : Nat := (h4l23_3 x) ||| ((h4l23_2 x) <<< 468843)
private noncomputable def h4l24_4 (x : Nat) : Nat := (h4l23_4 x) ||| ((h4l23_3 x) <<< 468614)
private noncomputable def h4l24_5 (x : Nat) : Nat := (h4l23_5 x) ||| ((h4l23_4 x) <<< 468419)
private noncomputable def h4l24_6 (x : Nat) : Nat := (h4l23_6 x) ||| ((h4l23_5 x) <<< 467796)
private noncomputable def h4l24_7 (x : Nat) : Nat := (h4l23_7 x) ||| ((h4l23_6 x) <<< 466015)
private noncomputable def h4l25_1 (x : Nat) : Nat := (h4l24_1 x) ||| (x <<< 546155)
private noncomputable def h4l25_2 (x : Nat) : Nat := (h4l24_2 x) ||| ((h4l24_1 x) <<< 546104)
private noncomputable def h4l25_3 (x : Nat) : Nat := (h4l24_3 x) ||| ((h4l24_2 x) <<< 546046)
private noncomputable def h4l25_4 (x : Nat) : Nat := (h4l24_4 x) ||| ((h4l24_3 x) <<< 545817)
private noncomputable def h4l25_5 (x : Nat) : Nat := (h4l24_5 x) ||| ((h4l24_4 x) <<< 545622)
private noncomputable def h4l25_6 (x : Nat) : Nat := (h4l24_6 x) ||| ((h4l24_5 x) <<< 544999)
private noncomputable def h4l25_7 (x : Nat) : Nat := (h4l24_7 x) ||| ((h4l24_6 x) <<< 543218)
private noncomputable def h4l26_1 (x : Nat) : Nat := (h4l25_1 x) ||| (x <<< 588149)
private noncomputable def h4l26_2 (x : Nat) : Nat := (h4l25_2 x) ||| ((h4l25_1 x) <<< 588098)
private noncomputable def h4l26_3 (x : Nat) : Nat := (h4l25_3 x) ||| ((h4l25_2 x) <<< 588040)
private noncomputable def h4l26_4 (x : Nat) : Nat := (h4l25_4 x) ||| ((h4l25_3 x) <<< 587811)
private noncomputable def h4l26_5 (x : Nat) : Nat := (h4l25_5 x) ||| ((h4l25_4 x) <<< 587616)
private noncomputable def h4l26_6 (x : Nat) : Nat := (h4l25_6 x) ||| ((h4l25_5 x) <<< 586993)
private noncomputable def h4l26_7 (x : Nat) : Nat := (h4l25_7 x) ||| ((h4l25_6 x) <<< 585212)
private noncomputable def h4l27_1 (x : Nat) : Nat := (h4l26_1 x) ||| (x <<< 679354)
private noncomputable def h4l27_2 (x : Nat) : Nat := (h4l26_2 x) ||| ((h4l26_1 x) <<< 679303)
private noncomputable def h4l27_3 (x : Nat) : Nat := (h4l26_3 x) ||| ((h4l26_2 x) <<< 679245)
private noncomputable def h4l27_4 (x : Nat) : Nat := (h4l26_4 x) ||| ((h4l26_3 x) <<< 679016)
private noncomputable def h4l27_5 (x : Nat) : Nat := (h4l26_5 x) ||| ((h4l26_4 x) <<< 678821)
private noncomputable def h4l27_6 (x : Nat) : Nat := (h4l26_6 x) ||| ((h4l26_5 x) <<< 678198)
private noncomputable def h4l27_7 (x : Nat) : Nat := (h4l26_7 x) ||| ((h4l26_6 x) <<< 676417)
private noncomputable def h4l28_1 (x : Nat) : Nat := (h4l27_1 x) ||| (x <<< 1083926)
private noncomputable def h4l28_2 (x : Nat) : Nat := (h4l27_2 x) ||| ((h4l27_1 x) <<< 1083875)
private noncomputable def h4l28_3 (x : Nat) : Nat := (h4l27_3 x) ||| ((h4l27_2 x) <<< 1083817)
private noncomputable def h4l28_4 (x : Nat) : Nat := (h4l27_4 x) ||| ((h4l27_3 x) <<< 1083588)
private noncomputable def h4l28_5 (x : Nat) : Nat := (h4l27_5 x) ||| ((h4l27_4 x) <<< 1083393)
private noncomputable def h4l28_6 (x : Nat) : Nat := (h4l27_6 x) ||| ((h4l27_5 x) <<< 1082770)
private noncomputable def h4l28_7 (x : Nat) : Nat := (h4l27_7 x) ||| ((h4l27_6 x) <<< 1080989)
private noncomputable def h4l29_1 (x : Nat) : Nat := (h4l28_1 x) ||| (x <<< 1227073)
private noncomputable def h4l29_2 (x : Nat) : Nat := (h4l28_2 x) ||| ((h4l28_1 x) <<< 1227022)
private noncomputable def h4l29_3 (x : Nat) : Nat := (h4l28_3 x) ||| ((h4l28_2 x) <<< 1226964)
private noncomputable def h4l29_4 (x : Nat) : Nat := (h4l28_4 x) ||| ((h4l28_3 x) <<< 1226735)
private noncomputable def h4l29_5 (x : Nat) : Nat := (h4l28_5 x) ||| ((h4l28_4 x) <<< 1226540)
private noncomputable def h4l29_6 (x : Nat) : Nat := (h4l28_6 x) ||| ((h4l28_5 x) <<< 1225917)
private noncomputable def h4l29_7 (x : Nat) : Nat := (h4l28_7 x) ||| ((h4l28_6 x) <<< 1224136)
private noncomputable def h4l30_1 (x : Nat) : Nat := (h4l29_1 x) ||| (x <<< 1467804)
private noncomputable def h4l30_2 (x : Nat) : Nat := (h4l29_2 x) ||| ((h4l29_1 x) <<< 1467753)
private noncomputable def h4l30_3 (x : Nat) : Nat := (h4l29_3 x) ||| ((h4l29_2 x) <<< 1467695)
private noncomputable def h4l30_4 (x : Nat) : Nat := (h4l29_4 x) ||| ((h4l29_3 x) <<< 1467466)
private noncomputable def h4l30_5 (x : Nat) : Nat := (h4l29_5 x) ||| ((h4l29_4 x) <<< 1467271)
private noncomputable def h4l30_6 (x : Nat) : Nat := (h4l29_6 x) ||| ((h4l29_5 x) <<< 1466648)
private noncomputable def h4l30_7 (x : Nat) : Nat := (h4l29_7 x) ||| ((h4l29_6 x) <<< 1464867)
private noncomputable def h4l31_1 (x : Nat) : Nat := (h4l30_1 x) ||| (x <<< 1555411)
private noncomputable def h4l31_2 (x : Nat) : Nat := (h4l30_2 x) ||| ((h4l30_1 x) <<< 1555360)
private noncomputable def h4l31_3 (x : Nat) : Nat := (h4l30_3 x) ||| ((h4l30_2 x) <<< 1555302)
private noncomputable def h4l31_4 (x : Nat) : Nat := (h4l30_4 x) ||| ((h4l30_3 x) <<< 1555073)
private noncomputable def h4l31_5 (x : Nat) : Nat := (h4l30_5 x) ||| ((h4l30_4 x) <<< 1554878)
private noncomputable def h4l31_6 (x : Nat) : Nat := (h4l30_6 x) ||| ((h4l30_5 x) <<< 1554255)
private noncomputable def h4l31_7 (x : Nat) : Nat := (h4l30_7 x) ||| ((h4l30_6 x) <<< 1552474)
private noncomputable def h4l32_1 (x : Nat) : Nat := (h4l31_1 x) ||| (x <<< 2053675)
private noncomputable def h4l32_2 (x : Nat) : Nat := (h4l31_2 x) ||| ((h4l31_1 x) <<< 2053624)
private noncomputable def h4l32_3 (x : Nat) : Nat := (h4l31_3 x) ||| ((h4l31_2 x) <<< 2053566)
private noncomputable def h4l32_4 (x : Nat) : Nat := (h4l31_4 x) ||| ((h4l31_3 x) <<< 2053337)
private noncomputable def h4l32_5 (x : Nat) : Nat := (h4l31_5 x) ||| ((h4l31_4 x) <<< 2053142)
private noncomputable def h4l32_6 (x : Nat) : Nat := (h4l31_6 x) ||| ((h4l31_5 x) <<< 2052519)
private noncomputable def h4l32_7 (x : Nat) : Nat := (h4l31_7 x) ||| ((h4l31_6 x) <<< 2050738)
private noncomputable def h4l33_1 (x : Nat) : Nat := (h4l32_1 x) ||| (x <<< 2166180)
private noncomputable def h4l33_2 (x : Nat) : Nat := (h4l32_2 x) ||| ((h4l32_1 x) <<< 2166129)
private noncomputable def h4l33_3 (x : Nat) : Nat := (h4l32_3 x) ||| ((h4l32_2 x) <<< 2166071)
private noncomputable def h4l33_4 (x : Nat) : Nat := (h4l32_4 x) ||| ((h4l32_3 x) <<< 2165842)
private noncomputable def h4l33_5 (x : Nat) : Nat := (h4l32_5 x) ||| ((h4l32_4 x) <<< 2165647)
private noncomputable def h4l33_6 (x : Nat) : Nat := (h4l32_6 x) ||| ((h4l32_5 x) <<< 2165024)
private noncomputable def h4l33_7 (x : Nat) : Nat := (h4l32_7 x) ||| ((h4l32_6 x) <<< 2163243)
private noncomputable def h4l34_1 (x : Nat) : Nat := (h4l33_1 x) ||| (x <<< 2531545)
private noncomputable def h4l34_2 (x : Nat) : Nat := (h4l33_2 x) ||| ((h4l33_1 x) <<< 2531494)
private noncomputable def h4l34_3 (x : Nat) : Nat := (h4l33_3 x) ||| ((h4l33_2 x) <<< 2531436)
private noncomputable def h4l34_4 (x : Nat) : Nat := (h4l33_4 x) ||| ((h4l33_3 x) <<< 2531207)
private noncomputable def h4l34_5 (x : Nat) : Nat := (h4l33_5 x) ||| ((h4l33_4 x) <<< 2531012)
private noncomputable def h4l34_6 (x : Nat) : Nat := (h4l33_6 x) ||| ((h4l33_5 x) <<< 2530389)
private noncomputable def h4l34_7 (x : Nat) : Nat := (h4l33_7 x) ||| ((h4l33_6 x) <<< 2528608)
private noncomputable def h4l35_1 (x : Nat) : Nat := (h4l34_1 x) ||| (x <<< 2941289)
private noncomputable def h4l35_2 (x : Nat) : Nat := (h4l34_2 x) ||| ((h4l34_1 x) <<< 2941238)
private noncomputable def h4l35_3 (x : Nat) : Nat := (h4l34_3 x) ||| ((h4l34_2 x) <<< 2941180)
private noncomputable def h4l35_4 (x : Nat) : Nat := (h4l34_4 x) ||| ((h4l34_3 x) <<< 2940951)
private noncomputable def h4l35_5 (x : Nat) : Nat := (h4l34_5 x) ||| ((h4l34_4 x) <<< 2940756)
private noncomputable def h4l35_6 (x : Nat) : Nat := (h4l34_6 x) ||| ((h4l34_5 x) <<< 2940133)
private noncomputable def h4l35_7 (x : Nat) : Nat := (h4l34_7 x) ||| ((h4l34_6 x) <<< 2938352)
private noncomputable def h4l36_1 (x : Nat) : Nat := (h4l35_1 x) ||| (x <<< 3240808)
private noncomputable def h4l36_2 (x : Nat) : Nat := (h4l35_2 x) ||| ((h4l35_1 x) <<< 3240757)
private noncomputable def h4l36_3 (x : Nat) : Nat := (h4l35_3 x) ||| ((h4l35_2 x) <<< 3240699)
private noncomputable def h4l36_4 (x : Nat) : Nat := (h4l35_4 x) ||| ((h4l35_3 x) <<< 3240470)
private noncomputable def h4l36_5 (x : Nat) : Nat := (h4l35_5 x) ||| ((h4l35_4 x) <<< 3240275)
private noncomputable def h4l36_6 (x : Nat) : Nat := (h4l35_6 x) ||| ((h4l35_5 x) <<< 3239652)
private noncomputable def h4l36_7 (x : Nat) : Nat := (h4l35_7 x) ||| ((h4l35_6 x) <<< 3237871)
private noncomputable def h4l37_1 (x : Nat) : Nat := (h4l36_1 x) ||| (x <<< 3732261)
private noncomputable def h4l37_2 (x : Nat) : Nat := (h4l36_2 x) ||| ((h4l36_1 x) <<< 3732210)
private noncomputable def h4l37_3 (x : Nat) : Nat := (h4l36_3 x) ||| ((h4l36_2 x) <<< 3732152)
private noncomputable def h4l37_4 (x : Nat) : Nat := (h4l36_4 x) ||| ((h4l36_3 x) <<< 3731923)
private noncomputable def h4l37_5 (x : Nat) : Nat := (h4l36_5 x) ||| ((h4l36_4 x) <<< 3731728)
private noncomputable def h4l37_6 (x : Nat) : Nat := (h4l36_6 x) ||| ((h4l36_5 x) <<< 3731105)
private noncomputable def h4l37_7 (x : Nat) : Nat := (h4l36_7 x) ||| ((h4l36_6 x) <<< 3729324)
private noncomputable def h4l38_1 (x : Nat) : Nat := (h4l37_1 x) ||| (x <<< 4277597)
private noncomputable def h4l38_2 (x : Nat) : Nat := (h4l37_2 x) ||| ((h4l37_1 x) <<< 4277546)
private noncomputable def h4l38_3 (x : Nat) : Nat := (h4l37_3 x) ||| ((h4l37_2 x) <<< 4277488)
private noncomputable def h4l38_4 (x : Nat) : Nat := (h4l37_4 x) ||| ((h4l37_3 x) <<< 4277259)
private noncomputable def h4l38_5 (x : Nat) : Nat := (h4l37_5 x) ||| ((h4l37_4 x) <<< 4277064)
private noncomputable def h4l38_6 (x : Nat) : Nat := (h4l37_6 x) ||| ((h4l37_5 x) <<< 4276441)
private noncomputable def h4l38_7 (x : Nat) : Nat := (h4l37_7 x) ||| ((h4l37_6 x) <<< 4274660)
private noncomputable def h4l39_1 (x : Nat) : Nat := (h4l38_1 x) ||| (x <<< 4472003)
private noncomputable def h4l39_2 (x : Nat) : Nat := (h4l38_2 x) ||| ((h4l38_1 x) <<< 4471952)
private noncomputable def h4l39_3 (x : Nat) : Nat := (h4l38_3 x) ||| ((h4l38_2 x) <<< 4471894)
private noncomputable def h4l39_4 (x : Nat) : Nat := (h4l38_4 x) ||| ((h4l38_3 x) <<< 4471665)
private noncomputable def h4l39_5 (x : Nat) : Nat := (h4l38_5 x) ||| ((h4l38_4 x) <<< 4471470)
private noncomputable def h4l39_6 (x : Nat) : Nat := (h4l38_6 x) ||| ((h4l38_5 x) <<< 4470847)
private noncomputable def h4l39_7 (x : Nat) : Nat := (h4l38_7 x) ||| ((h4l38_6 x) <<< 4469066)
private noncomputable def h4l40_1 (x : Nat) : Nat := (h4l39_1 x) ||| (x <<< 5545254)
private noncomputable def h4l40_2 (x : Nat) : Nat := (h4l39_2 x) ||| ((h4l39_1 x) <<< 5545203)
private noncomputable def h4l40_3 (x : Nat) : Nat := (h4l39_3 x) ||| ((h4l39_2 x) <<< 5545145)
private noncomputable def h4l40_4 (x : Nat) : Nat := (h4l39_4 x) ||| ((h4l39_3 x) <<< 5544916)
private noncomputable def h4l40_5 (x : Nat) : Nat := (h4l39_5 x) ||| ((h4l39_4 x) <<< 5544721)
private noncomputable def h4l40_6 (x : Nat) : Nat := (h4l39_6 x) ||| ((h4l39_5 x) <<< 5544098)
private noncomputable def h4l40_7 (x : Nat) : Nat := (h4l39_7 x) ||| ((h4l39_6 x) <<< 5542317)
private noncomputable def h4l41_1 (x : Nat) : Nat := (h4l40_1 x) ||| (x <<< 5781190)
private noncomputable def h4l41_2 (x : Nat) : Nat := (h4l40_2 x) ||| ((h4l40_1 x) <<< 5781139)
private noncomputable def h4l41_3 (x : Nat) : Nat := (h4l40_3 x) ||| ((h4l40_2 x) <<< 5781081)
private noncomputable def h4l41_4 (x : Nat) : Nat := (h4l40_4 x) ||| ((h4l40_3 x) <<< 5780852)
private noncomputable def h4l41_5 (x : Nat) : Nat := (h4l40_5 x) ||| ((h4l40_4 x) <<< 5780657)
private noncomputable def h4l41_6 (x : Nat) : Nat := (h4l40_6 x) ||| ((h4l40_5 x) <<< 5780034)
private noncomputable def h4l41_7 (x : Nat) : Nat := (h4l40_7 x) ||| ((h4l40_6 x) <<< 5778253)
private noncomputable def h4l42_1 (x : Nat) : Nat := (h4l41_1 x) ||| (x <<< 6275567)
private noncomputable def h4l42_2 (x : Nat) : Nat := (h4l41_2 x) ||| ((h4l41_1 x) <<< 6275516)
private noncomputable def h4l42_3 (x : Nat) : Nat := (h4l41_3 x) ||| ((h4l41_2 x) <<< 6275458)
private noncomputable def h4l42_4 (x : Nat) : Nat := (h4l41_4 x) ||| ((h4l41_3 x) <<< 6275229)
private noncomputable def h4l42_5 (x : Nat) : Nat := (h4l41_5 x) ||| ((h4l41_4 x) <<< 6275034)
private noncomputable def h4l42_6 (x : Nat) : Nat := (h4l41_6 x) ||| ((h4l41_5 x) <<< 6274411)
private noncomputable def h4l42_7 (x : Nat) : Nat := (h4l41_7 x) ||| ((h4l41_6 x) <<< 6272630)
private noncomputable def h4l43_1 (x : Nat) : Nat := (h4l42_1 x) ||| (x <<< 6534320)
private noncomputable def h4l43_2 (x : Nat) : Nat := (h4l42_2 x) ||| ((h4l42_1 x) <<< 6534269)
private noncomputable def h4l43_3 (x : Nat) : Nat := (h4l42_3 x) ||| ((h4l42_2 x) <<< 6534211)
private noncomputable def h4l43_4 (x : Nat) : Nat := (h4l42_4 x) ||| ((h4l42_3 x) <<< 6533982)
private noncomputable def h4l43_5 (x : Nat) : Nat := (h4l42_5 x) ||| ((h4l42_4 x) <<< 6533787)
private noncomputable def h4l43_6 (x : Nat) : Nat := (h4l42_6 x) ||| ((h4l42_5 x) <<< 6533164)
private noncomputable def h4l43_7 (x : Nat) : Nat := (h4l42_7 x) ||| ((h4l42_6 x) <<< 6531383)
private noncomputable def h4l44_1 (x : Nat) : Nat := (h4l43_1 x) ||| (x <<< 8258821)
private noncomputable def h4l44_2 (x : Nat) : Nat := (h4l43_2 x) ||| ((h4l43_1 x) <<< 8258770)
private noncomputable def h4l44_3 (x : Nat) : Nat := (h4l43_3 x) ||| ((h4l43_2 x) <<< 8258712)
private noncomputable def h4l44_4 (x : Nat) : Nat := (h4l43_4 x) ||| ((h4l43_3 x) <<< 8258483)
private noncomputable def h4l44_5 (x : Nat) : Nat := (h4l43_5 x) ||| ((h4l43_4 x) <<< 8258288)
private noncomputable def h4l44_6 (x : Nat) : Nat := (h4l43_6 x) ||| ((h4l43_5 x) <<< 8257665)
private noncomputable def h4l44_7 (x : Nat) : Nat := (h4l43_7 x) ||| ((h4l43_6 x) <<< 8255884)
private noncomputable def h4l45_1 (x : Nat) : Nat := (h4l44_1 x) ||| (x <<< 10304046)
private noncomputable def h4l45_2 (x : Nat) : Nat := (h4l44_2 x) ||| ((h4l44_1 x) <<< 10303995)
private noncomputable def h4l45_3 (x : Nat) : Nat := (h4l44_3 x) ||| ((h4l44_2 x) <<< 10303937)
private noncomputable def h4l45_4 (x : Nat) : Nat := (h4l44_4 x) ||| ((h4l44_3 x) <<< 10303708)
private noncomputable def h4l45_5 (x : Nat) : Nat := (h4l44_5 x) ||| ((h4l44_4 x) <<< 10303513)
private noncomputable def h4l45_6 (x : Nat) : Nat := (h4l44_6 x) ||| ((h4l44_5 x) <<< 10302890)
private noncomputable def h4l45_7 (x : Nat) : Nat := (h4l44_7 x) ||| ((h4l44_6 x) <<< 10301109)
private noncomputable def h4l46_1 (x : Nat) : Nat := (h4l45_1 x) ||| (x <<< 11063481)
private noncomputable def h4l46_2 (x : Nat) : Nat := (h4l45_2 x) ||| ((h4l45_1 x) <<< 11063430)
private noncomputable def h4l46_3 (x : Nat) : Nat := (h4l45_3 x) ||| ((h4l45_2 x) <<< 11063372)
private noncomputable def h4l46_4 (x : Nat) : Nat := (h4l45_4 x) ||| ((h4l45_3 x) <<< 11063143)
private noncomputable def h4l46_5 (x : Nat) : Nat := (h4l45_5 x) ||| ((h4l45_4 x) <<< 11062948)
private noncomputable def h4l46_6 (x : Nat) : Nat := (h4l45_6 x) ||| ((h4l45_5 x) <<< 11062325)
private noncomputable def h4l46_7 (x : Nat) : Nat := (h4l45_7 x) ||| ((h4l45_6 x) <<< 11060544)
private noncomputable def h4l47_1 (x : Nat) : Nat := (h4l46_1 x) ||| (x <<< 11458567)
private noncomputable def h4l47_2 (x : Nat) : Nat := (h4l46_2 x) ||| ((h4l46_1 x) <<< 11458516)
private noncomputable def h4l47_3 (x : Nat) : Nat := (h4l46_3 x) ||| ((h4l46_2 x) <<< 11458458)
private noncomputable def h4l47_4 (x : Nat) : Nat := (h4l46_4 x) ||| ((h4l46_3 x) <<< 11458229)
private noncomputable def h4l47_5 (x : Nat) : Nat := (h4l46_5 x) ||| ((h4l46_4 x) <<< 11458034)
private noncomputable def h4l47_6 (x : Nat) : Nat := (h4l46_6 x) ||| ((h4l46_5 x) <<< 11457411)
private noncomputable def h4l47_7 (x : Nat) : Nat := (h4l46_7 x) ||| ((h4l46_6 x) <<< 11455630)
private noncomputable def h4l48_1 (x : Nat) : Nat := (h4l47_1 x) ||| (x <<< 12280388)
private noncomputable def h4l48_2 (x : Nat) : Nat := (h4l47_2 x) ||| ((h4l47_1 x) <<< 12280337)
private noncomputable def h4l48_3 (x : Nat) : Nat := (h4l47_3 x) ||| ((h4l47_2 x) <<< 12280279)
private noncomputable def h4l48_4 (x : Nat) : Nat := (h4l47_4 x) ||| ((h4l47_3 x) <<< 12280050)
private noncomputable def h4l48_5 (x : Nat) : Nat := (h4l47_5 x) ||| ((h4l47_4 x) <<< 12279855)
private noncomputable def h4l48_6 (x : Nat) : Nat := (h4l47_6 x) ||| ((h4l47_5 x) <<< 12279232)
private noncomputable def h4l48_7 (x : Nat) : Nat := (h4l47_7 x) ||| ((h4l47_6 x) <<< 12277451)
private noncomputable def h4l49_1 (x : Nat) : Nat := (h4l48_1 x) ||| (x <<< 13595026)
private noncomputable def h4l49_2 (x : Nat) : Nat := (h4l48_2 x) ||| ((h4l48_1 x) <<< 13594975)
private noncomputable def h4l49_3 (x : Nat) : Nat := (h4l48_3 x) ||| ((h4l48_2 x) <<< 13594917)
private noncomputable def h4l49_4 (x : Nat) : Nat := (h4l48_4 x) ||| ((h4l48_3 x) <<< 13594688)
private noncomputable def h4l49_5 (x : Nat) : Nat := (h4l48_5 x) ||| ((h4l48_4 x) <<< 13594493)
private noncomputable def h4l49_6 (x : Nat) : Nat := (h4l48_6 x) ||| ((h4l48_5 x) <<< 13593870)
private noncomputable def h4l49_7 (x : Nat) : Nat := (h4l48_7 x) ||| ((h4l48_6 x) <<< 13592089)
private noncomputable def h4l50_1 (x : Nat) : Nat := (h4l49_1 x) ||| (x <<< 14055834)
private noncomputable def h4l50_2 (x : Nat) : Nat := (h4l49_2 x) ||| ((h4l49_1 x) <<< 14055783)
private noncomputable def h4l50_3 (x : Nat) : Nat := (h4l49_3 x) ||| ((h4l49_2 x) <<< 14055725)
private noncomputable def h4l50_4 (x : Nat) : Nat := (h4l49_4 x) ||| ((h4l49_3 x) <<< 14055496)
private noncomputable def h4l50_5 (x : Nat) : Nat := (h4l49_5 x) ||| ((h4l49_4 x) <<< 14055301)
private noncomputable def h4l50_6 (x : Nat) : Nat := (h4l49_6 x) ||| ((h4l49_5 x) <<< 14054678)
private noncomputable def h4l50_7 (x : Nat) : Nat := (h4l49_7 x) ||| ((h4l49_6 x) <<< 14052897)
private noncomputable def h4l51_1 (x : Nat) : Nat := (h4l50_1 x) ||| (x <<< 16538015)
private noncomputable def h4l51_2 (x : Nat) : Nat := (h4l50_2 x) ||| ((h4l50_1 x) <<< 16537964)
private noncomputable def h4l51_3 (x : Nat) : Nat := (h4l50_3 x) ||| ((h4l50_2 x) <<< 16537906)
private noncomputable def h4l51_4 (x : Nat) : Nat := (h4l50_4 x) ||| ((h4l50_3 x) <<< 16537677)
private noncomputable def h4l51_5 (x : Nat) : Nat := (h4l50_5 x) ||| ((h4l50_4 x) <<< 16537482)
private noncomputable def h4l51_6 (x : Nat) : Nat := (h4l50_6 x) ||| ((h4l50_5 x) <<< 16536859)
private noncomputable def h4l51_7 (x : Nat) : Nat := (h4l50_7 x) ||| ((h4l50_6 x) <<< 16535078)
private noncomputable def h4l52_1 (x : Nat) : Nat := (h4l51_1 x) ||| (x <<< 18176950)
private noncomputable def h4l52_2 (x : Nat) : Nat := (h4l51_2 x) ||| ((h4l51_1 x) <<< 18176899)
private noncomputable def h4l52_3 (x : Nat) : Nat := (h4l51_3 x) ||| ((h4l51_2 x) <<< 18176841)
private noncomputable def h4l52_4 (x : Nat) : Nat := (h4l51_4 x) ||| ((h4l51_3 x) <<< 18176612)
private noncomputable def h4l52_5 (x : Nat) : Nat := (h4l51_5 x) ||| ((h4l51_4 x) <<< 18176417)
private noncomputable def h4l52_6 (x : Nat) : Nat := (h4l51_6 x) ||| ((h4l51_5 x) <<< 18175794)
private noncomputable def h4l52_7 (x : Nat) : Nat := (h4l51_7 x) ||| ((h4l51_6 x) <<< 18174013)
private noncomputable def h4l53_1 (x : Nat) : Nat := (h4l52_1 x) ||| (x <<< 19934784)
private noncomputable def h4l53_2 (x : Nat) : Nat := (h4l52_2 x) ||| ((h4l52_1 x) <<< 19934733)
private noncomputable def h4l53_3 (x : Nat) : Nat := (h4l52_3 x) ||| ((h4l52_2 x) <<< 19934675)
private noncomputable def h4l53_4 (x : Nat) : Nat := (h4l52_4 x) ||| ((h4l52_3 x) <<< 19934446)
private noncomputable def h4l53_5 (x : Nat) : Nat := (h4l52_5 x) ||| ((h4l52_4 x) <<< 19934251)
private noncomputable def h4l53_6 (x : Nat) : Nat := (h4l52_6 x) ||| ((h4l52_5 x) <<< 19933628)
private noncomputable def h4l53_7 (x : Nat) : Nat := (h4l52_7 x) ||| ((h4l52_6 x) <<< 19931847)
private noncomputable def h4l54_1 (x : Nat) : Nat := (h4l53_1 x) ||| (x <<< 21817133)
private noncomputable def h4l54_2 (x : Nat) : Nat := (h4l53_2 x) ||| ((h4l53_1 x) <<< 21817082)
private noncomputable def h4l54_3 (x : Nat) : Nat := (h4l53_3 x) ||| ((h4l53_2 x) <<< 21817024)
private noncomputable def h4l54_4 (x : Nat) : Nat := (h4l53_4 x) ||| ((h4l53_3 x) <<< 21816795)
private noncomputable def h4l54_5 (x : Nat) : Nat := (h4l53_5 x) ||| ((h4l53_4 x) <<< 21816600)
private noncomputable def h4l54_6 (x : Nat) : Nat := (h4l53_6 x) ||| ((h4l53_5 x) <<< 21815977)
private noncomputable def h4l54_7 (x : Nat) : Nat := (h4l53_7 x) ||| ((h4l53_6 x) <<< 21814196)
private noncomputable def h4SnapL55 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 55 7 [(1,22473253),(2,44290396),(3,64225190),(4,82402150),(5,98940175),(6,112996019),(7,126591055)]) [0,0,0,0,0,0,0,0]
private noncomputable def zl55_1 : Nat := h4SnapL55[1]?.getD 0
private noncomputable def h4l55_1 (x : Nat) : Nat := if x=1 then zl55_1 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l55_1_spec : h4l55_1 1 = (h4l54_1 1) ||| (1 <<< 22473242) := by decide +kernel
private theorem h4l55_1_at {x : Nat} (h : x=1) : h4l55_1 x = (h4l54_1 x) ||| (x <<< 22473242) := by
  subst x
  exact h4l55_1_spec
private noncomputable def zl55_2 : Nat := h4SnapL55[2]?.getD 0
private noncomputable def h4l55_2 (x : Nat) : Nat := if x=1 then zl55_2 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l55_2_spec : h4l55_2 1 = (h4l54_2 1) ||| ((h4l54_1 1) <<< 22473191) := by decide +kernel
private theorem h4l55_2_at {x : Nat} (h : x=1) : h4l55_2 x = (h4l54_2 x) ||| ((h4l54_1 x) <<< 22473191) := by
  subst x
  exact h4l55_2_spec
private noncomputable def zl55_3 : Nat := h4SnapL55[3]?.getD 0
private noncomputable def h4l55_3 (x : Nat) : Nat := if x=1 then zl55_3 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l55_3_spec : h4l55_3 1 = (h4l54_3 1) ||| ((h4l54_2 1) <<< 22473133) := by decide +kernel
private theorem h4l55_3_at {x : Nat} (h : x=1) : h4l55_3 x = (h4l54_3 x) ||| ((h4l54_2 x) <<< 22473133) := by
  subst x
  exact h4l55_3_spec
private noncomputable def zl55_4 : Nat := h4SnapL55[4]?.getD 0
private noncomputable def h4l55_4 (x : Nat) : Nat := if x=1 then zl55_4 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l55_4_spec : h4l55_4 1 = (h4l54_4 1) ||| ((h4l54_3 1) <<< 22472904) := by decide +kernel
private theorem h4l55_4_at {x : Nat} (h : x=1) : h4l55_4 x = (h4l54_4 x) ||| ((h4l54_3 x) <<< 22472904) := by
  subst x
  exact h4l55_4_spec
private noncomputable def zl55_5 : Nat := h4SnapL55[5]?.getD 0
private noncomputable def h4l55_5 (x : Nat) : Nat := if x=1 then zl55_5 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l55_5_spec : h4l55_5 1 = (h4l54_5 1) ||| ((h4l54_4 1) <<< 22472709) := by decide +kernel
private theorem h4l55_5_at {x : Nat} (h : x=1) : h4l55_5 x = (h4l54_5 x) ||| ((h4l54_4 x) <<< 22472709) := by
  subst x
  exact h4l55_5_spec
private noncomputable def zl55_6 : Nat := h4SnapL55[6]?.getD 0
private noncomputable def h4l55_6 (x : Nat) : Nat := if x=1 then zl55_6 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l55_6_spec : h4l55_6 1 = (h4l54_6 1) ||| ((h4l54_5 1) <<< 22472086) := by decide +kernel
private theorem h4l55_6_at {x : Nat} (h : x=1) : h4l55_6 x = (h4l54_6 x) ||| ((h4l54_5 x) <<< 22472086) := by
  subst x
  exact h4l55_6_spec
private noncomputable def zl55_7 : Nat := h4SnapL55[7]?.getD 0
private noncomputable def h4l55_7 (x : Nat) : Nat := if x=1 then zl55_7 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l55_7_spec : h4l55_7 1 = (h4l54_7 1) ||| ((h4l54_6 1) <<< 22470305) := by decide +kernel
private theorem h4l55_7_at {x : Nat} (h : x=1) : h4l55_7 x = (h4l54_7 x) ||| ((h4l54_6 x) <<< 22470305) := by
  subst x
  exact h4l55_7_spec
private noncomputable def h4l56_1 (x : Nat) : Nat := (h4l55_1 x) ||| (x <<< 24530571)
private noncomputable def h4l56_2 (x : Nat) : Nat := (h4l55_2 x) ||| ((h4l55_1 x) <<< 24530520)
private noncomputable def h4l56_3 (x : Nat) : Nat := (h4l55_3 x) ||| ((h4l55_2 x) <<< 24530462)
private noncomputable def h4l56_4 (x : Nat) : Nat := (h4l55_4 x) ||| ((h4l55_3 x) <<< 24530233)
private noncomputable def h4l56_5 (x : Nat) : Nat := (h4l55_5 x) ||| ((h4l55_4 x) <<< 24530038)
private noncomputable def h4l56_6 (x : Nat) : Nat := (h4l55_6 x) ||| ((h4l55_5 x) <<< 24529415)
private noncomputable def h4l56_7 (x : Nat) : Nat := (h4l55_7 x) ||| ((h4l55_6 x) <<< 24527634)
private noncomputable def h4l57_1 (x : Nat) : Nat := (h4l56_1 x) ||| (x <<< 25978488)
private noncomputable def h4l57_2 (x : Nat) : Nat := (h4l56_2 x) ||| ((h4l56_1 x) <<< 25978437)
private noncomputable def h4l57_3 (x : Nat) : Nat := (h4l56_3 x) ||| ((h4l56_2 x) <<< 25978379)
private noncomputable def h4l57_4 (x : Nat) : Nat := (h4l56_4 x) ||| ((h4l56_3 x) <<< 25978150)
private noncomputable def h4l57_5 (x : Nat) : Nat := (h4l56_5 x) ||| ((h4l56_4 x) <<< 25977955)
private noncomputable def h4l57_6 (x : Nat) : Nat := (h4l56_6 x) ||| ((h4l56_5 x) <<< 25977332)
private noncomputable def h4l57_7 (x : Nat) : Nat := (h4l56_7 x) ||| ((h4l56_6 x) <<< 25975551)
private noncomputable def h4l58_1 (x : Nat) : Nat := (h4l57_1 x) ||| (x <<< 26726023)
private noncomputable def h4l58_2 (x : Nat) : Nat := (h4l57_2 x) ||| ((h4l57_1 x) <<< 26725972)
private noncomputable def h4l58_3 (x : Nat) : Nat := (h4l57_3 x) ||| ((h4l57_2 x) <<< 26725914)
private noncomputable def h4l58_4 (x : Nat) : Nat := (h4l57_4 x) ||| ((h4l57_3 x) <<< 26725685)
private noncomputable def h4l58_5 (x : Nat) : Nat := (h4l57_5 x) ||| ((h4l57_4 x) <<< 26725490)
private noncomputable def h4l58_6 (x : Nat) : Nat := (h4l57_6 x) ||| ((h4l57_5 x) <<< 26724867)
private noncomputable def h4l58_7 (x : Nat) : Nat := (h4l57_7 x) ||| ((h4l57_6 x) <<< 26723086)
private noncomputable def h4l59_1 (x : Nat) : Nat := (h4l58_1 x) ||| (x <<< 30708535)
private noncomputable def h4l59_2 (x : Nat) : Nat := (h4l58_2 x) ||| ((h4l58_1 x) <<< 30708484)
private noncomputable def h4l59_3 (x : Nat) : Nat := (h4l58_3 x) ||| ((h4l58_2 x) <<< 30708426)
private noncomputable def h4l59_4 (x : Nat) : Nat := (h4l58_4 x) ||| ((h4l58_3 x) <<< 30708197)
private noncomputable def h4l59_5 (x : Nat) : Nat := (h4l58_5 x) ||| ((h4l58_4 x) <<< 30708002)
private noncomputable def h4l59_6 (x : Nat) : Nat := (h4l58_6 x) ||| ((h4l58_5 x) <<< 30707379)
private noncomputable def h4l59_7 (x : Nat) : Nat := (h4l58_7 x) ||| ((h4l58_6 x) <<< 30705598)
private noncomputable def h4l60_1 (x : Nat) : Nat := (h4l59_1 x) ||| (x <<< 37011965)
private noncomputable def h4l60_2 (x : Nat) : Nat := (h4l59_2 x) ||| ((h4l59_1 x) <<< 37011914)
private noncomputable def h4l60_3 (x : Nat) : Nat := (h4l59_3 x) ||| ((h4l59_2 x) <<< 37011856)
private noncomputable def h4l60_4 (x : Nat) : Nat := (h4l59_4 x) ||| ((h4l59_3 x) <<< 37011627)
private noncomputable def h4l60_5 (x : Nat) : Nat := (h4l59_5 x) ||| ((h4l59_4 x) <<< 37011432)
private noncomputable def h4l60_6 (x : Nat) : Nat := (h4l59_6 x) ||| ((h4l59_5 x) <<< 37010809)
private noncomputable def h4l60_7 (x : Nat) : Nat := (h4l59_7 x) ||| ((h4l59_6 x) <<< 37009028)
private noncomputable def h4l61_1 (x : Nat) : Nat := (h4l60_1 x) ||| (x <<< 38978956)
private noncomputable def h4l61_2 (x : Nat) : Nat := (h4l60_2 x) ||| ((h4l60_1 x) <<< 38978905)
private noncomputable def h4l61_3 (x : Nat) : Nat := (h4l60_3 x) ||| ((h4l60_2 x) <<< 38978847)
private noncomputable def h4l61_4 (x : Nat) : Nat := (h4l60_4 x) ||| ((h4l60_3 x) <<< 38978618)
private noncomputable def h4l61_5 (x : Nat) : Nat := (h4l60_5 x) ||| ((h4l60_4 x) <<< 38978423)
private noncomputable def h4l61_6 (x : Nat) : Nat := (h4l60_6 x) ||| ((h4l60_5 x) <<< 38977800)
private noncomputable def h4l61_7 (x : Nat) : Nat := (h4l60_7 x) ||| ((h4l60_6 x) <<< 38976019)
private noncomputable def h4l62_1 (x : Nat) : Nat := (h4l61_1 x) ||| (x <<< 39991344)
private noncomputable def h4l62_2 (x : Nat) : Nat := (h4l61_2 x) ||| ((h4l61_1 x) <<< 39991293)
private noncomputable def h4l62_3 (x : Nat) : Nat := (h4l61_3 x) ||| ((h4l61_2 x) <<< 39991235)
private noncomputable def h4l62_4 (x : Nat) : Nat := (h4l61_4 x) ||| ((h4l61_3 x) <<< 39991006)
private noncomputable def h4l62_5 (x : Nat) : Nat := (h4l61_5 x) ||| ((h4l61_4 x) <<< 39990811)
private noncomputable def h4l62_6 (x : Nat) : Nat := (h4l61_6 x) ||| ((h4l61_5 x) <<< 39990188)
private noncomputable def h4l62_7 (x : Nat) : Nat := (h4l61_7 x) ||| ((h4l61_6 x) <<< 39988407)
private noncomputable def h4SnapL63 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 63 7 [(1,42075164),(2,82066518),(3,121045484),(4,158057459),(5,188766004),(6,215492037),(7,241470535)]) [0,22473243,24530520,24530462,24530233,24530038,24529415,24527634]
private noncomputable def zl63_1 : Nat := h4SnapL63[1]?.getD 0
private noncomputable def h4l63_1 (x : Nat) : Nat := if x=1 then (zl55_1 ||| (zl63_1 <<< 22473243)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l63_1_spec : h4l63_1 1 = (h4l62_1 1) ||| (1 <<< 42075153) := by decide +kernel
private theorem h4l63_1_at {x : Nat} (h : x=1) : h4l63_1 x = (h4l62_1 x) ||| (x <<< 42075153) := by
  subst x
  exact h4l63_1_spec
private noncomputable def zl63_2 : Nat := h4SnapL63[2]?.getD 0
private noncomputable def h4l63_2 (x : Nat) : Nat := if x=1 then ((h4Crop zl55_2 24530520) ||| (zl63_2 <<< 24530520)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l63_2_spec : h4l63_2 1 = (h4l62_2 1) ||| ((h4l62_1 1) <<< 42075102) := by decide +kernel
private theorem h4l63_2_at {x : Nat} (h : x=1) : h4l63_2 x = (h4l62_2 x) ||| ((h4l62_1 x) <<< 42075102) := by
  subst x
  exact h4l63_2_spec
private noncomputable def zl63_3 : Nat := h4SnapL63[3]?.getD 0
private noncomputable def h4l63_3 (x : Nat) : Nat := if x=1 then ((h4Crop zl55_3 24530462) ||| (zl63_3 <<< 24530462)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l63_3_spec : h4l63_3 1 = (h4l62_3 1) ||| ((h4l62_2 1) <<< 42075044) := by decide +kernel
private theorem h4l63_3_at {x : Nat} (h : x=1) : h4l63_3 x = (h4l62_3 x) ||| ((h4l62_2 x) <<< 42075044) := by
  subst x
  exact h4l63_3_spec
private noncomputable def zl63_4 : Nat := h4SnapL63[4]?.getD 0
private noncomputable def h4l63_4 (x : Nat) : Nat := if x=1 then ((h4Crop zl55_4 24530233) ||| (zl63_4 <<< 24530233)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l63_4_spec : h4l63_4 1 = (h4l62_4 1) ||| ((h4l62_3 1) <<< 42074815) := by decide +kernel
private theorem h4l63_4_at {x : Nat} (h : x=1) : h4l63_4 x = (h4l62_4 x) ||| ((h4l62_3 x) <<< 42074815) := by
  subst x
  exact h4l63_4_spec
private noncomputable def zl63_5 : Nat := h4SnapL63[5]?.getD 0
private noncomputable def h4l63_5 (x : Nat) : Nat := if x=1 then ((h4Crop zl55_5 24530038) ||| (zl63_5 <<< 24530038)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l63_5_spec : h4l63_5 1 = (h4l62_5 1) ||| ((h4l62_4 1) <<< 42074620) := by decide +kernel
private theorem h4l63_5_at {x : Nat} (h : x=1) : h4l63_5 x = (h4l62_5 x) ||| ((h4l62_4 x) <<< 42074620) := by
  subst x
  exact h4l63_5_spec
private noncomputable def zl63_6 : Nat := h4SnapL63[6]?.getD 0
private noncomputable def h4l63_6 (x : Nat) : Nat := if x=1 then ((h4Crop zl55_6 24529415) ||| (zl63_6 <<< 24529415)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l63_6_spec : h4l63_6 1 = (h4l62_6 1) ||| ((h4l62_5 1) <<< 42073997) := by decide +kernel
private theorem h4l63_6_at {x : Nat} (h : x=1) : h4l63_6 x = (h4l62_6 x) ||| ((h4l62_5 x) <<< 42073997) := by
  subst x
  exact h4l63_6_spec
private noncomputable def zl63_7 : Nat := h4SnapL63[7]?.getD 0
private noncomputable def h4l63_7 (x : Nat) : Nat := if x=1 then ((h4Crop zl55_7 24527634) ||| (zl63_7 <<< 24527634)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l63_7_spec : h4l63_7 1 = (h4l62_7 1) ||| ((h4l62_6 1) <<< 42072216) := by decide +kernel
private theorem h4l63_7_at {x : Nat} (h : x=1) : h4l63_7 x = (h4l62_7 x) ||| ((h4l62_6 x) <<< 42072216) := by
  subst x
  exact h4l63_7_spec
private noncomputable def h4l64_1 (x : Nat) : Nat := (h4l63_1 x) ||| (x <<< 50015043)
private noncomputable def h4l64_2 (x : Nat) : Nat := (h4l63_2 x) ||| ((h4l63_1 x) <<< 50014992)
private noncomputable def h4l64_3 (x : Nat) : Nat := (h4l63_3 x) ||| ((h4l63_2 x) <<< 50014934)
private noncomputable def h4l64_4 (x : Nat) : Nat := (h4l63_4 x) ||| ((h4l63_3 x) <<< 50014705)
private noncomputable def h4l64_5 (x : Nat) : Nat := (h4l63_5 x) ||| ((h4l63_4 x) <<< 50014510)
private noncomputable def h4l64_6 (x : Nat) : Nat := (h4l63_6 x) ||| ((h4l63_5 x) <<< 50013887)
private noncomputable def h4l64_7 (x : Nat) : Nat := (h4l63_7 x) ||| ((h4l63_6 x) <<< 50012106)
private noncomputable def h4l65_1 (x : Nat) : Nat := (h4l64_1 x) ||| (x <<< 53741314)
private noncomputable def h4l65_2 (x : Nat) : Nat := (h4l64_2 x) ||| ((h4l64_1 x) <<< 53741263)
private noncomputable def h4l65_3 (x : Nat) : Nat := (h4l64_3 x) ||| ((h4l64_2 x) <<< 53741205)
private noncomputable def h4l65_4 (x : Nat) : Nat := (h4l64_4 x) ||| ((h4l64_3 x) <<< 53740976)
private noncomputable def h4l65_5 (x : Nat) : Nat := (h4l64_5 x) ||| ((h4l64_4 x) <<< 53740781)
private noncomputable def h4l65_6 (x : Nat) : Nat := (h4l64_6 x) ||| ((h4l64_5 x) <<< 53740158)
private noncomputable def h4l65_7 (x : Nat) : Nat := (h4l64_7 x) ||| ((h4l64_6 x) <<< 53738377)
private noncomputable def h4l66_1 (x : Nat) : Nat := (h4l65_1 x) ||| (x <<< 60409687)
private noncomputable def h4l66_2 (x : Nat) : Nat := (h4l65_2 x) ||| ((h4l65_1 x) <<< 60409636)
private noncomputable def h4l66_3 (x : Nat) : Nat := (h4l65_3 x) ||| ((h4l65_2 x) <<< 60409578)
private noncomputable def h4l66_4 (x : Nat) : Nat := (h4l65_4 x) ||| ((h4l65_3 x) <<< 60409349)
private noncomputable def h4l66_5 (x : Nat) : Nat := (h4l65_5 x) ||| ((h4l65_4 x) <<< 60409154)
private noncomputable def h4l66_6 (x : Nat) : Nat := (h4l65_6 x) ||| ((h4l65_5 x) <<< 60408531)
private noncomputable def h4l66_7 (x : Nat) : Nat := (h4l65_7 x) ||| ((h4l65_6 x) <<< 60406750)
private noncomputable def h4l67_1 (x : Nat) : Nat := (h4l66_1 x) ||| (x <<< 61814505)
private noncomputable def h4l67_2 (x : Nat) : Nat := (h4l66_2 x) ||| ((h4l66_1 x) <<< 61814454)
private noncomputable def h4l67_3 (x : Nat) : Nat := (h4l66_3 x) ||| ((h4l66_2 x) <<< 61814396)
private noncomputable def h4l67_4 (x : Nat) : Nat := (h4l66_4 x) ||| ((h4l66_3 x) <<< 61814167)
private noncomputable def h4l67_5 (x : Nat) : Nat := (h4l66_5 x) ||| ((h4l66_4 x) <<< 61813972)
private noncomputable def h4l67_6 (x : Nat) : Nat := (h4l66_6 x) ||| ((h4l66_5 x) <<< 61813349)
private noncomputable def h4l67_7 (x : Nat) : Nat := (h4l66_7 x) ||| ((h4l66_6 x) <<< 61811568)
private noncomputable def h4SnapL68 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 68 7 [(1,64697513),(2,126512028),(3,186921725),(4,240663049),(5,290678102),(6,332753265),(7,372744619)]) [0,42075154,50014992,50014934,50014705,50014510,50013887,50012106]
private noncomputable def zl68_1 : Nat := h4SnapL68[1]?.getD 0
private noncomputable def h4l68_1 (x : Nat) : Nat := if x=1 then ((zl55_1 ||| (zl63_1 <<< 22473243)) ||| (zl68_1 <<< 42075154)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l68_1_spec : h4l68_1 1 = (h4l67_1 1) ||| (1 <<< 64697502) := by decide +kernel
private theorem h4l68_1_at {x : Nat} (h : x=1) : h4l68_1 x = (h4l67_1 x) ||| (x <<< 64697502) := by
  subst x
  exact h4l68_1_spec
private noncomputable def zl68_2 : Nat := h4SnapL68[2]?.getD 0
private noncomputable def h4l68_2 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_2 24530520) ||| ((h4Crop zl63_2 25484472) <<< 24530520)) ||| (zl68_2 <<< 50014992)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l68_2_spec : h4l68_2 1 = (h4l67_2 1) ||| ((h4l67_1 1) <<< 64697451) := by decide +kernel
private theorem h4l68_2_at {x : Nat} (h : x=1) : h4l68_2 x = (h4l67_2 x) ||| ((h4l67_1 x) <<< 64697451) := by
  subst x
  exact h4l68_2_spec
private noncomputable def zl68_3 : Nat := h4SnapL68[3]?.getD 0
private noncomputable def h4l68_3 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_3 24530462) ||| ((h4Crop zl63_3 25484472) <<< 24530462)) ||| (zl68_3 <<< 50014934)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l68_3_spec : h4l68_3 1 = (h4l67_3 1) ||| ((h4l67_2 1) <<< 64697393) := by decide +kernel
private theorem h4l68_3_at {x : Nat} (h : x=1) : h4l68_3 x = (h4l67_3 x) ||| ((h4l67_2 x) <<< 64697393) := by
  subst x
  exact h4l68_3_spec
private noncomputable def zl68_4 : Nat := h4SnapL68[4]?.getD 0
private noncomputable def h4l68_4 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_4 24530233) ||| ((h4Crop zl63_4 25484472) <<< 24530233)) ||| (zl68_4 <<< 50014705)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l68_4_spec : h4l68_4 1 = (h4l67_4 1) ||| ((h4l67_3 1) <<< 64697164) := by decide +kernel
private theorem h4l68_4_at {x : Nat} (h : x=1) : h4l68_4 x = (h4l67_4 x) ||| ((h4l67_3 x) <<< 64697164) := by
  subst x
  exact h4l68_4_spec
private noncomputable def zl68_5 : Nat := h4SnapL68[5]?.getD 0
private noncomputable def h4l68_5 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_5 24530038) ||| ((h4Crop zl63_5 25484472) <<< 24530038)) ||| (zl68_5 <<< 50014510)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l68_5_spec : h4l68_5 1 = (h4l67_5 1) ||| ((h4l67_4 1) <<< 64696969) := by decide +kernel
private theorem h4l68_5_at {x : Nat} (h : x=1) : h4l68_5 x = (h4l67_5 x) ||| ((h4l67_4 x) <<< 64696969) := by
  subst x
  exact h4l68_5_spec
private noncomputable def zl68_6 : Nat := h4SnapL68[6]?.getD 0
private noncomputable def h4l68_6 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_6 24529415) ||| ((h4Crop zl63_6 25484472) <<< 24529415)) ||| (zl68_6 <<< 50013887)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l68_6_spec : h4l68_6 1 = (h4l67_6 1) ||| ((h4l67_5 1) <<< 64696346) := by decide +kernel
private theorem h4l68_6_at {x : Nat} (h : x=1) : h4l68_6 x = (h4l67_6 x) ||| ((h4l67_5 x) <<< 64696346) := by
  subst x
  exact h4l68_6_spec
private noncomputable def zl68_7 : Nat := h4SnapL68[7]?.getD 0
private noncomputable def h4l68_7 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_7 24527634) ||| ((h4Crop zl63_7 25484472) <<< 24527634)) ||| (zl68_7 <<< 50012106)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l68_7_spec : h4l68_7 1 = (h4l67_7 1) ||| ((h4l67_6 1) <<< 64694565) := by decide +kernel
private theorem h4l68_7_at {x : Nat} (h : x=1) : h4l68_7 x = (h4l67_7 x) ||| ((h4l67_6 x) <<< 64694565) := by
  subst x
  exact h4l68_7_spec
private noncomputable def h4l69_1 (x : Nat) : Nat := (h4l68_1 x) ||| (x <<< 69209624)
private noncomputable def h4l69_2 (x : Nat) : Nat := (h4l68_2 x) ||| ((h4l68_1 x) <<< 69209573)
private noncomputable def h4l69_3 (x : Nat) : Nat := (h4l68_3 x) ||| ((h4l68_2 x) <<< 69209515)
private noncomputable def h4l69_4 (x : Nat) : Nat := (h4l68_4 x) ||| ((h4l68_3 x) <<< 69209286)
private noncomputable def h4l69_5 (x : Nat) : Nat := (h4l68_5 x) ||| ((h4l68_4 x) <<< 69209091)
private noncomputable def h4l69_6 (x : Nat) : Nat := (h4l68_6 x) ||| ((h4Crop (h4l68_5 x) 280382786) <<< 69208468)
private noncomputable def h4l69_7 (x : Nat) : Nat := (h4l68_7 x) ||| ((h4Crop (h4l68_6 x) 319206879) <<< 69206687)
private noncomputable def h4l70_1 (x : Nat) : Nat := (h4l69_1 x) ||| (x <<< 75588018)
private noncomputable def h4l70_2 (x : Nat) : Nat := (h4l69_2 x) ||| ((h4l69_1 x) <<< 75587967)
private noncomputable def h4l70_3 (x : Nat) : Nat := (h4l69_3 x) ||| ((h4l69_2 x) <<< 75587909)
private noncomputable def h4l70_4 (x : Nat) : Nat := (h4l69_4 x) ||| ((h4l69_3 x) <<< 75587680)
private noncomputable def h4l70_5 (x : Nat) : Nat := (h4l69_5 x) ||| ((h4Crop (h4l69_4 x) 244081590) <<< 75587485)
private noncomputable def h4l70_6 (x : Nat) : Nat := (h4l69_6 x) ||| ((h4Crop (h4l69_5 x) 274004392) <<< 75586862)
private noncomputable def h4l70_7 (x : Nat) : Nat := (h4l69_7 x) ||| ((h4Crop (h4l69_6 x) 312828485) <<< 75585081)
private noncomputable def h4l71_1 (x : Nat) : Nat := (h4l70_1 x) ||| (x <<< 80653651)
private noncomputable def h4l71_2 (x : Nat) : Nat := (h4l70_2 x) ||| ((h4l70_1 x) <<< 80653600)
private noncomputable def h4l71_3 (x : Nat) : Nat := (h4l70_3 x) ||| ((h4l70_2 x) <<< 80653542)
private noncomputable def h4l71_4 (x : Nat) : Nat := (h4l70_4 x) ||| ((h4Crop (h4l70_3 x) 204408730) <<< 80653313)
private noncomputable def h4l71_5 (x : Nat) : Nat := (h4l70_5 x) ||| ((h4Crop (h4l70_4 x) 239015957) <<< 80653118)
private noncomputable def h4l71_6 (x : Nat) : Nat := (h4l70_6 x) ||| ((h4Crop (h4l70_5 x) 268938759) <<< 80652495)
private noncomputable def h4l71_7 (x : Nat) : Nat := (h4l70_7 x) ||| ((h4Crop (h4l70_6 x) 307762852) <<< 80650714)
private noncomputable def h4l72_1 (x : Nat) : Nat := (h4l71_1 x) ||| (x <<< 85969727)
private noncomputable def h4l72_2 (x : Nat) : Nat := (h4l71_2 x) ||| ((h4l71_1 x) <<< 85969676)
private noncomputable def h4l72_3 (x : Nat) : Nat := (h4l71_3 x) ||| ((h4l71_2 x) <<< 85969618)
private noncomputable def h4l72_4 (x : Nat) : Nat := (h4l71_4 x) ||| ((h4Crop (h4l71_3 x) 199092654) <<< 85969389)
private noncomputable def h4l72_5 (x : Nat) : Nat := (h4l71_5 x) ||| ((h4Crop (h4l71_4 x) 233699881) <<< 85969194)
private noncomputable def h4l72_6 (x : Nat) : Nat := (h4l71_6 x) ||| ((h4Crop (h4l71_5 x) 263622683) <<< 85968571)
private noncomputable def h4l72_7 (x : Nat) : Nat := (h4l71_7 x) ||| ((h4Crop (h4l71_6 x) 302446776) <<< 85966790)
private noncomputable def h4SnapL73 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 73 7 [(1,89656929),(2,175626666),(3,256280327),(4,285062581),(5,319670156),(6,349593501),(7,388418760)]) [0,64697503,69209573,69209515,69209286,69209091,69208468,69206687]
private noncomputable def zl73_1 : Nat := h4SnapL73[1]?.getD 0
private noncomputable def h4l73_1 (x : Nat) : Nat := if x=1 then ((zl55_1 ||| (zl63_1 <<< 22473243)) ||| ((zl68_1 ||| (zl73_1 <<< 22622349)) <<< 42075154)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l73_1_spec : h4l73_1 1 = (h4l72_1 1) ||| (1 <<< 89656918) := by decide +kernel
private theorem h4l73_1_at {x : Nat} (h : x=1) : h4l73_1 x = (h4l72_1 x) ||| (x <<< 89656918) := by
  subst x
  exact h4l73_1_spec
private noncomputable def zl73_2 : Nat := h4SnapL73[2]?.getD 0
private noncomputable def h4l73_2 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_2 24530520) ||| (((h4Crop zl63_2 25484472) ||| ((h4Crop zl68_2 19194581) <<< 25484472)) <<< 24530520)) ||| (zl73_2 <<< 69209573)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l73_2_spec : h4l73_2 1 = (h4l72_2 1) ||| ((h4l72_1 1) <<< 89656867) := by decide +kernel
private theorem h4l73_2_at {x : Nat} (h : x=1) : h4l73_2 x = (h4l72_2 x) ||| ((h4l72_1 x) <<< 89656867) := by
  subst x
  exact h4l73_2_spec
private noncomputable def zl73_3 : Nat := h4SnapL73[3]?.getD 0
private noncomputable def h4l73_3 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_3 24530462) ||| (((h4Crop zl63_3 25484472) ||| ((h4Crop zl68_3 19194581) <<< 25484472)) <<< 24530462)) ||| (zl73_3 <<< 69209515)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l73_3_spec : h4l73_3 1 = (h4l72_3 1) ||| ((h4l72_2 1) <<< 89656809) := by decide +kernel
private theorem h4l73_3_at {x : Nat} (h : x=1) : h4l73_3 x = (h4l72_3 x) ||| ((h4l72_2 x) <<< 89656809) := by
  subst x
  exact h4l73_3_spec
private noncomputable def zl73_4 : Nat := h4SnapL73[4]?.getD 0
private noncomputable def h4l73_4 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_4 24530233) ||| (((h4Crop zl63_4 25484472) ||| ((h4Crop zl68_4 19194581) <<< 25484472)) <<< 24530233)) ||| (zl73_4 <<< 69209286)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l73_4_spec : h4l73_4 1 = (h4l72_4 1) ||| ((h4Crop (h4l72_3 1) 195405463) <<< 89656580) := by decide +kernel
private theorem h4l73_4_at {x : Nat} (h : x=1) : h4l73_4 x = (h4l72_4 x) ||| ((h4Crop (h4l72_3 x) 195405463) <<< 89656580) := by
  subst x
  exact h4l73_4_spec
private noncomputable def zl73_5 : Nat := h4SnapL73[5]?.getD 0
private noncomputable def h4l73_5 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_5 24530038) ||| (((h4Crop zl63_5 25484472) ||| ((h4Crop zl68_5 19194581) <<< 25484472)) <<< 24530038)) ||| (zl73_5 <<< 69209091)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l73_5_spec : h4l73_5 1 = (h4l72_5 1) ||| ((h4Crop (h4l72_4 1) 230012690) <<< 89656385) := by decide +kernel
private theorem h4l73_5_at {x : Nat} (h : x=1) : h4l73_5 x = (h4l72_5 x) ||| ((h4Crop (h4l72_4 x) 230012690) <<< 89656385) := by
  subst x
  exact h4l73_5_spec
private noncomputable def zl73_6 : Nat := h4SnapL73[6]?.getD 0
private noncomputable def h4l73_6 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_6 24529415) ||| (((h4Crop zl63_6 25484472) ||| ((h4Crop zl68_6 19194581) <<< 25484472)) <<< 24529415)) ||| (zl73_6 <<< 69208468)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l73_6_spec : h4l73_6 1 = (h4l72_6 1) ||| ((h4Crop (h4l72_5 1) 259935492) <<< 89655762) := by decide +kernel
private theorem h4l73_6_at {x : Nat} (h : x=1) : h4l73_6 x = (h4l72_6 x) ||| ((h4Crop (h4l72_5 x) 259935492) <<< 89655762) := by
  subst x
  exact h4l73_6_spec
private noncomputable def zl73_7 : Nat := h4SnapL73[7]?.getD 0
private noncomputable def h4l73_7 (x : Nat) : Nat := if x=1 then (((h4Crop zl55_7 24527634) ||| (((h4Crop zl63_7 25484472) ||| ((h4Crop zl68_7 19194581) <<< 25484472)) <<< 24527634)) ||| (zl73_7 <<< 69206687)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l73_7_spec : h4l73_7 1 = (h4l72_7 1) ||| ((h4Crop (h4l72_6 1) 298759585) <<< 89653981) := by decide +kernel
private theorem h4l73_7_at {x : Nat} (h : x=1) : h4l73_7 x = (h4l72_7 x) ||| ((h4Crop (h4l72_6 x) 298759585) <<< 89653981) := by
  subst x
  exact h4l73_7_spec
private noncomputable def h4l74_1 (x : Nat) : Nat := (h4l73_1 x) ||| (x <<< 95408511)
private noncomputable def h4l74_2 (x : Nat) : Nat := (h4l73_2 x) ||| ((h4l73_1 x) <<< 95408460)
private noncomputable def h4l74_3 (x : Nat) : Nat := (h4l73_3 x) ||| ((h4Crop (h4l73_2 x) 164647233) <<< 95408402)
private noncomputable def h4l74_4 (x : Nat) : Nat := (h4l73_4 x) ||| ((h4Crop (h4l73_3 x) 189653870) <<< 95408173)
private noncomputable def h4l74_5 (x : Nat) : Nat := (h4l73_5 x) ||| ((h4Crop (h4l73_4 x) 224261097) <<< 95407978)
private noncomputable def h4l74_6 (x : Nat) : Nat := (h4l73_6 x) ||| ((h4Crop (h4l73_5 x) 254183899) <<< 95407355)
private noncomputable def h4l74_7 (x : Nat) : Nat := (h4l73_7 x) ||| ((h4Crop (h4l73_6 x) 293007992) <<< 95405574)
private noncomputable def h4l75_1 (x : Nat) : Nat := (h4l74_1 x) ||| (x <<< 103502477)
private noncomputable def h4l75_2 (x : Nat) : Nat := (h4l74_2 x) ||| ((h4l74_1 x) <<< 103502426)
private noncomputable def h4l75_3 (x : Nat) : Nat := (h4l74_3 x) ||| ((h4Crop (h4l74_2 x) 156553267) <<< 103502368)
private noncomputable def h4l75_4 (x : Nat) : Nat := (h4l74_4 x) ||| ((h4Crop (h4l74_3 x) 181559904) <<< 103502139)
private noncomputable def h4l75_5 (x : Nat) : Nat := (h4l74_5 x) ||| ((h4Crop (h4l74_4 x) 216167131) <<< 103501944)
private noncomputable def h4l75_6 (x : Nat) : Nat := (h4l74_6 x) ||| ((h4Crop (h4l74_5 x) 246089933) <<< 103501321)
private noncomputable def h4l75_7 (x : Nat) : Nat := (h4l74_7 x) ||| ((h4Crop (h4l74_6 x) 284914026) <<< 103499540)
private noncomputable def h4l76_1 (x : Nat) : Nat := (h4l75_1 x) ||| (x <<< 107737330)
private noncomputable def h4l76_2 (x : Nat) : Nat := (h4l75_2 x) ||| ((h4l75_1 x) <<< 107737279)
private noncomputable def h4l76_3 (x : Nat) : Nat := (h4l75_3 x) ||| ((h4Crop (h4l75_2 x) 152318414) <<< 107737221)
private noncomputable def h4l76_4 (x : Nat) : Nat := (h4l75_4 x) ||| ((h4Crop (h4l75_3 x) 177325051) <<< 107736992)
private noncomputable def h4l76_5 (x : Nat) : Nat := (h4l75_5 x) ||| ((h4Crop (h4l75_4 x) 211932278) <<< 107736797)
private noncomputable def h4l76_6 (x : Nat) : Nat := (h4l75_6 x) ||| ((h4Crop (h4l75_5 x) 241855080) <<< 107736174)
private noncomputable def h4l76_7 (x : Nat) : Nat := (h4l75_7 x) ||| ((h4Crop (h4l75_6 x) 280679173) <<< 107734393)
private noncomputable def h4l77_1 (x : Nat) : Nat := (h4l76_1 x) ||| (x <<< 116595544)
private noncomputable def h4l77_2 (x : Nat) : Nat := (h4l76_2 x) ||| ((h4l76_1 x) <<< 116595493)
private noncomputable def h4l77_3 (x : Nat) : Nat := (h4l76_3 x) ||| ((h4Crop (h4l76_2 x) 143460200) <<< 116595435)
private noncomputable def h4l77_4 (x : Nat) : Nat := (h4l76_4 x) ||| ((h4Crop (h4l76_3 x) 168466837) <<< 116595206)
private noncomputable def h4l77_5 (x : Nat) : Nat := (h4l76_5 x) ||| ((h4Crop (h4l76_4 x) 203074064) <<< 116595011)
private noncomputable def h4l77_6 (x : Nat) : Nat := (h4l76_6 x) ||| ((h4Crop (h4l76_5 x) 232996866) <<< 116594388)
private noncomputable def h4l77_7 (x : Nat) : Nat := (h4l76_7 x) ||| ((h4Crop (h4l76_6 x) 271820959) <<< 116592607)
private noncomputable def h4SnapL78 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 78 7 [(1,128423604),(2,236760137),(3,260055825),(4,285062581),(5,319670156),(6,349593501),(7,388418760)]) [0,89656919,95408460,95408402,95408173,95407978,95407355,95405574]
private noncomputable def zl78_1 : Nat := h4SnapL78[1]?.getD 0
private noncomputable def h4l78_1 (x : Nat) : Nat := if x=1 then (((zl55_1 ||| (zl63_1 <<< 22473243)) ||| (zl68_1 <<< 42075154)) ||| ((zl73_1 ||| (zl78_1 <<< 24959416)) <<< 64697503)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l78_1_spec : h4l78_1 1 = (h4l77_1 1) ||| (1 <<< 128423593) := by decide +kernel
private theorem h4l78_1_at {x : Nat} (h : x=1) : h4l78_1 x = (h4l77_1 x) ||| (x <<< 128423593) := by
  subst x
  exact h4l78_1_spec
private noncomputable def zl78_2 : Nat := h4SnapL78[2]?.getD 0
private noncomputable def h4l78_2 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_2 24530520) ||| ((h4Crop zl63_2 25484472) <<< 24530520)) ||| (((h4Crop zl68_2 19194581) ||| ((h4Crop zl73_2 26198887) <<< 19194581)) <<< 50014992)) ||| (zl78_2 <<< 95408460)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l78_2_spec : h4l78_2 1 = (h4l77_2 1) ||| ((h4Crop (h4l77_1 1) 108336524) <<< 128423542) := by decide +kernel
private theorem h4l78_2_at {x : Nat} (h : x=1) : h4l78_2 x = (h4l77_2 x) ||| ((h4Crop (h4l77_1 x) 108336524) <<< 128423542) := by
  subst x
  exact h4l78_2_spec
private noncomputable def zl78_3 : Nat := h4SnapL78[3]?.getD 0
private noncomputable def h4l78_3 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_3 24530462) ||| ((h4Crop zl63_3 25484472) <<< 24530462)) ||| (((h4Crop zl68_3 19194581) ||| ((h4Crop zl73_3 26198887) <<< 19194581)) <<< 50014934)) ||| (zl78_3 <<< 95408402)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l78_3_spec : h4l78_3 1 = (h4l77_3 1) ||| ((h4Crop (h4l77_2 1) 131632151) <<< 128423484) := by decide +kernel
private theorem h4l78_3_at {x : Nat} (h : x=1) : h4l78_3 x = (h4l77_3 x) ||| ((h4Crop (h4l77_2 x) 131632151) <<< 128423484) := by
  subst x
  exact h4l78_3_spec
private noncomputable def zl78_4 : Nat := h4SnapL78[4]?.getD 0
private noncomputable def h4l78_4 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_4 24530233) ||| ((h4Crop zl63_4 25484472) <<< 24530233)) ||| (((h4Crop zl68_4 19194581) ||| ((h4Crop zl73_4 26198887) <<< 19194581)) <<< 50014705)) ||| (zl78_4 <<< 95408173)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l78_4_spec : h4l78_4 1 = (h4l77_4 1) ||| ((h4Crop (h4l77_3 1) 156638788) <<< 128423255) := by decide +kernel
private theorem h4l78_4_at {x : Nat} (h : x=1) : h4l78_4 x = (h4l77_4 x) ||| ((h4Crop (h4l77_3 x) 156638788) <<< 128423255) := by
  subst x
  exact h4l78_4_spec
private noncomputable def zl78_5 : Nat := h4SnapL78[5]?.getD 0
private noncomputable def h4l78_5 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_5 24530038) ||| ((h4Crop zl63_5 25484472) <<< 24530038)) ||| (((h4Crop zl68_5 19194581) ||| ((h4Crop zl73_5 26198887) <<< 19194581)) <<< 50014510)) ||| (zl78_5 <<< 95407978)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l78_5_spec : h4l78_5 1 = (h4l77_5 1) ||| ((h4Crop (h4l77_4 1) 191246015) <<< 128423060) := by decide +kernel
private theorem h4l78_5_at {x : Nat} (h : x=1) : h4l78_5 x = (h4l77_5 x) ||| ((h4Crop (h4l77_4 x) 191246015) <<< 128423060) := by
  subst x
  exact h4l78_5_spec
private noncomputable def zl78_6 : Nat := h4SnapL78[6]?.getD 0
private noncomputable def h4l78_6 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_6 24529415) ||| ((h4Crop zl63_6 25484472) <<< 24529415)) ||| (((h4Crop zl68_6 19194581) ||| ((h4Crop zl73_6 26198887) <<< 19194581)) <<< 50013887)) ||| (zl78_6 <<< 95407355)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l78_6_spec : h4l78_6 1 = (h4l77_6 1) ||| ((h4Crop (h4l77_5 1) 221168817) <<< 128422437) := by decide +kernel
private theorem h4l78_6_at {x : Nat} (h : x=1) : h4l78_6 x = (h4l77_6 x) ||| ((h4Crop (h4l77_5 x) 221168817) <<< 128422437) := by
  subst x
  exact h4l78_6_spec
private noncomputable def zl78_7 : Nat := h4SnapL78[7]?.getD 0
private noncomputable def h4l78_7 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_7 24527634) ||| ((h4Crop zl63_7 25484472) <<< 24527634)) ||| (((h4Crop zl68_7 19194581) ||| ((h4Crop zl73_7 26198887) <<< 19194581)) <<< 50012106)) ||| (zl78_7 <<< 95405574)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l78_7_spec : h4l78_7 1 = (h4l77_7 1) ||| ((h4Crop (h4l77_6 1) 259992910) <<< 128420656) := by decide +kernel
private theorem h4l78_7_at {x : Nat} (h : x=1) : h4l78_7 x = (h4l77_7 x) ||| ((h4Crop (h4l77_6 x) 259992910) <<< 128420656) := by
  subst x
  exact h4l78_7_spec
private noncomputable def h4l79_1 (x : Nat) : Nat := (h4l78_1 x) ||| (x <<< 130893207)
private noncomputable def h4l79_2 (x : Nat) : Nat := (h4l78_2 x) ||| ((h4Crop (h4l78_1 x) 105866910) <<< 130893156)
private noncomputable def h4l79_3 (x : Nat) : Nat := (h4l78_3 x) ||| ((h4Crop (h4l78_2 x) 129162537) <<< 130893098)
private noncomputable def h4l79_4 (x : Nat) : Nat := (h4l78_4 x) ||| ((h4Crop (h4l78_3 x) 154169174) <<< 130892869)
private noncomputable def h4l79_5 (x : Nat) : Nat := (h4l78_5 x) ||| ((h4Crop (h4l78_4 x) 188776401) <<< 130892674)
private noncomputable def h4l79_6 (x : Nat) : Nat := (h4l78_6 x) ||| ((h4Crop (h4l78_5 x) 218699203) <<< 130892051)
private noncomputable def h4l79_7 (x : Nat) : Nat := (h4l78_7 x) ||| ((h4Crop (h4l78_6 x) 257523296) <<< 130890270)
private noncomputable def h4l80_1 (x : Nat) : Nat := (h4l79_1 x) ||| (x <<< 143779778)
private noncomputable def h4l80_2 (x : Nat) : Nat := (h4l79_2 x) ||| ((h4Crop (h4l79_1 x) 92980339) <<< 143779727)
private noncomputable def h4l80_3 (x : Nat) : Nat := (h4l79_3 x) ||| ((h4Crop (h4l79_2 x) 116275966) <<< 143779669)
private noncomputable def h4l80_4 (x : Nat) : Nat := (h4l79_4 x) ||| ((h4Crop (h4l79_3 x) 141282603) <<< 143779440)
private noncomputable def h4l80_5 (x : Nat) : Nat := (h4l79_5 x) ||| ((h4Crop (h4l79_4 x) 175889830) <<< 143779245)
private noncomputable def h4l80_6 (x : Nat) : Nat := (h4l79_6 x) ||| ((h4Crop (h4l79_5 x) 205812632) <<< 143778622)
private noncomputable def h4l80_7 (x : Nat) : Nat := (h4l79_7 x) ||| ((h4Crop (h4l79_6 x) 244636725) <<< 143776841)
private noncomputable def h4l81_1 (x : Nat) : Nat := (h4l80_1 x) ||| (x <<< 146467178)
private noncomputable def h4l81_2 (x : Nat) : Nat := (h4l80_2 x) ||| ((h4Crop (h4l80_1 x) 90292939) <<< 146467127)
private noncomputable def h4l81_3 (x : Nat) : Nat := (h4l80_3 x) ||| ((h4Crop (h4l80_2 x) 113588566) <<< 146467069)
private noncomputable def h4l81_4 (x : Nat) : Nat := (h4l80_4 x) ||| ((h4Crop (h4l80_3 x) 138595203) <<< 146466840)
private noncomputable def h4l81_5 (x : Nat) : Nat := (h4l80_5 x) ||| ((h4Crop (h4l80_4 x) 173202430) <<< 146466645)
private noncomputable def h4l81_6 (x : Nat) : Nat := (h4l80_6 x) ||| ((h4Crop (h4l80_5 x) 203125232) <<< 146466022)
private noncomputable def h4l81_7 (x : Nat) : Nat := (h4l80_7 x) ||| ((h4Crop (h4l80_6 x) 241949325) <<< 146464241)
private noncomputable def h4l82_1 (x : Nat) : Nat := (h4l81_1 x) ||| (x <<< 154755756)
private noncomputable def h4l82_2 (x : Nat) : Nat := (h4l81_2 x) ||| ((h4Crop (h4l81_1 x) 82004361) <<< 154755705)
private noncomputable def h4l82_3 (x : Nat) : Nat := (h4l81_3 x) ||| ((h4Crop (h4l81_2 x) 105299988) <<< 154755647)
private noncomputable def h4l82_4 (x : Nat) : Nat := (h4l81_4 x) ||| ((h4Crop (h4l81_3 x) 130306625) <<< 154755418)
private noncomputable def h4l82_5 (x : Nat) : Nat := (h4l81_5 x) ||| ((h4Crop (h4l81_4 x) 164913852) <<< 154755223)
private noncomputable def h4l82_6 (x : Nat) : Nat := (h4l81_6 x) ||| ((h4Crop (h4l81_5 x) 194836654) <<< 154754600)
private noncomputable def h4l82_7 (x : Nat) : Nat := (h4l81_7 x) ||| ((h4Crop (h4l81_6 x) 233660747) <<< 154752819)
private noncomputable def h4SnapL83 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 83 7 [(1,160473626),(2,236760137),(3,260055825),(4,285062581),(5,319670156),(6,349593501),(7,388418760)]) [0,128423594,130893156,130893098,130892869,130892674,130892051,130890270]
private noncomputable def zl83_1 : Nat := h4SnapL83[1]?.getD 0
private noncomputable def h4l83_1 (x : Nat) : Nat := if x=1 then (((zl55_1 ||| (zl63_1 <<< 22473243)) ||| ((zl68_1 ||| (zl73_1 <<< 22622349)) <<< 42075154)) ||| ((zl78_1 ||| (zl83_1 <<< 38766675)) <<< 89656919)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l83_1_spec : h4l83_1 1 = (h4l82_1 1) ||| (1 <<< 160473615) := by decide +kernel
private theorem h4l83_1_at {x : Nat} (h : x=1) : h4l83_1 x = (h4l82_1 x) ||| (x <<< 160473615) := by
  subst x
  exact h4l83_1_spec
private noncomputable def zl83_2 : Nat := h4SnapL83[2]?.getD 0
private noncomputable def h4l83_2 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_2 24530520) ||| (((h4Crop zl63_2 25484472) ||| ((h4Crop zl68_2 19194581) <<< 25484472)) <<< 24530520)) ||| (((h4Crop zl73_2 26198887) ||| ((h4Crop zl78_2 35484696) <<< 26198887)) <<< 69209573)) ||| (zl83_2 <<< 130893156)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l83_2_spec : h4l83_2 1 = (h4l82_2 1) ||| ((h4Crop (h4l82_1 1) 76286502) <<< 160473564) := by decide +kernel
private theorem h4l83_2_at {x : Nat} (h : x=1) : h4l83_2 x = (h4l82_2 x) ||| ((h4Crop (h4l82_1 x) 76286502) <<< 160473564) := by
  subst x
  exact h4l83_2_spec
private noncomputable def zl83_3 : Nat := h4SnapL83[3]?.getD 0
private noncomputable def h4l83_3 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_3 24530462) ||| (((h4Crop zl63_3 25484472) ||| ((h4Crop zl68_3 19194581) <<< 25484472)) <<< 24530462)) ||| (((h4Crop zl73_3 26198887) ||| ((h4Crop zl78_3 35484696) <<< 26198887)) <<< 69209515)) ||| (zl83_3 <<< 130893098)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l83_3_spec : h4l83_3 1 = (h4l82_3 1) ||| ((h4Crop (h4l82_2 1) 99582129) <<< 160473506) := by decide +kernel
private theorem h4l83_3_at {x : Nat} (h : x=1) : h4l83_3 x = (h4l82_3 x) ||| ((h4Crop (h4l82_2 x) 99582129) <<< 160473506) := by
  subst x
  exact h4l83_3_spec
private noncomputable def zl83_4 : Nat := h4SnapL83[4]?.getD 0
private noncomputable def h4l83_4 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_4 24530233) ||| (((h4Crop zl63_4 25484472) ||| ((h4Crop zl68_4 19194581) <<< 25484472)) <<< 24530233)) ||| (((h4Crop zl73_4 26198887) ||| ((h4Crop zl78_4 35484696) <<< 26198887)) <<< 69209286)) ||| (zl83_4 <<< 130892869)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l83_4_spec : h4l83_4 1 = (h4l82_4 1) ||| ((h4Crop (h4l82_3 1) 124588766) <<< 160473277) := by decide +kernel
private theorem h4l83_4_at {x : Nat} (h : x=1) : h4l83_4 x = (h4l82_4 x) ||| ((h4Crop (h4l82_3 x) 124588766) <<< 160473277) := by
  subst x
  exact h4l83_4_spec
private noncomputable def zl83_5 : Nat := h4SnapL83[5]?.getD 0
private noncomputable def h4l83_5 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_5 24530038) ||| (((h4Crop zl63_5 25484472) ||| ((h4Crop zl68_5 19194581) <<< 25484472)) <<< 24530038)) ||| (((h4Crop zl73_5 26198887) ||| ((h4Crop zl78_5 35484696) <<< 26198887)) <<< 69209091)) ||| (zl83_5 <<< 130892674)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l83_5_spec : h4l83_5 1 = (h4l82_5 1) ||| ((h4Crop (h4l82_4 1) 159195993) <<< 160473082) := by decide +kernel
private theorem h4l83_5_at {x : Nat} (h : x=1) : h4l83_5 x = (h4l82_5 x) ||| ((h4Crop (h4l82_4 x) 159195993) <<< 160473082) := by
  subst x
  exact h4l83_5_spec
private noncomputable def zl83_6 : Nat := h4SnapL83[6]?.getD 0
private noncomputable def h4l83_6 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_6 24529415) ||| (((h4Crop zl63_6 25484472) ||| ((h4Crop zl68_6 19194581) <<< 25484472)) <<< 24529415)) ||| (((h4Crop zl73_6 26198887) ||| ((h4Crop zl78_6 35484696) <<< 26198887)) <<< 69208468)) ||| (zl83_6 <<< 130892051)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l83_6_spec : h4l83_6 1 = (h4l82_6 1) ||| ((h4Crop (h4l82_5 1) 189118795) <<< 160472459) := by decide +kernel
private theorem h4l83_6_at {x : Nat} (h : x=1) : h4l83_6 x = (h4l82_6 x) ||| ((h4Crop (h4l82_5 x) 189118795) <<< 160472459) := by
  subst x
  exact h4l83_6_spec
private noncomputable def zl83_7 : Nat := h4SnapL83[7]?.getD 0
private noncomputable def h4l83_7 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_7 24527634) ||| (((h4Crop zl63_7 25484472) ||| ((h4Crop zl68_7 19194581) <<< 25484472)) <<< 24527634)) ||| (((h4Crop zl73_7 26198887) ||| ((h4Crop zl78_7 35484696) <<< 26198887)) <<< 69206687)) ||| (zl83_7 <<< 130890270)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l83_7_spec : h4l83_7 1 = (h4l82_7 1) ||| ((h4Crop (h4l82_6 1) 227942888) <<< 160470678) := by decide +kernel
private theorem h4l83_7_at {x : Nat} (h : x=1) : h4l83_7 x = (h4l82_7 x) ||| ((h4Crop (h4l82_6 x) 227942888) <<< 160470678) := by
  subst x
  exact h4l83_7_spec
private noncomputable def h4l84_1 (x : Nat) : Nat := (h4l83_1 x) ||| (x <<< 169345670)
private noncomputable def h4l84_2 (x : Nat) : Nat := (h4l83_2 x) ||| ((h4Crop (h4l83_1 x) 67414447) <<< 169345619)
private noncomputable def h4l84_3 (x : Nat) : Nat := (h4l83_3 x) ||| ((h4Crop (h4l83_2 x) 90710074) <<< 169345561)
private noncomputable def h4l84_4 (x : Nat) : Nat := (h4l83_4 x) ||| ((h4Crop (h4l83_3 x) 115716711) <<< 169345332)
private noncomputable def h4l84_5 (x : Nat) : Nat := (h4l83_5 x) ||| ((h4Crop (h4l83_4 x) 150323938) <<< 169345137)
private noncomputable def h4l84_6 (x : Nat) : Nat := (h4l83_6 x) ||| ((h4Crop (h4l83_5 x) 180246740) <<< 169344514)
private noncomputable def h4l84_7 (x : Nat) : Nat := (h4l83_7 x) ||| ((h4Crop (h4l83_6 x) 219070833) <<< 169342733)
private noncomputable def h4l85_1 (x : Nat) : Nat := (h4l84_1 x) ||| (x <<< 181741260)
private noncomputable def h4l85_2 (x : Nat) : Nat := (h4l84_2 x) ||| ((h4Crop (h4l84_1 x) 55018857) <<< 181741209)
private noncomputable def h4l85_3 (x : Nat) : Nat := (h4l84_3 x) ||| ((h4Crop (h4l84_2 x) 78314484) <<< 181741151)
private noncomputable def h4l85_4 (x : Nat) : Nat := (h4l84_4 x) ||| ((h4Crop (h4l84_3 x) 103321121) <<< 181740922)
private noncomputable def h4l85_5 (x : Nat) : Nat := (h4l84_5 x) ||| ((h4Crop (h4l84_4 x) 137928348) <<< 181740727)
private noncomputable def h4l85_6 (x : Nat) : Nat := (h4l84_6 x) ||| ((h4Crop (h4l84_5 x) 167851150) <<< 181740104)
private noncomputable def h4l85_7 (x : Nat) : Nat := (h4l84_7 x) ||| ((h4Crop (h4l84_6 x) 206675243) <<< 181738323)
private noncomputable def h4l86_1 (x : Nat) : Nat := (h4l85_1 x) ||| (x <<< 188188221)
private noncomputable def h4l86_2 (x : Nat) : Nat := (h4l85_2 x) ||| ((h4Crop (h4l85_1 x) 48571896) <<< 188188170)
private noncomputable def h4l86_3 (x : Nat) : Nat := (h4l85_3 x) ||| ((h4Crop (h4l85_2 x) 71867523) <<< 188188112)
private noncomputable def h4l86_4 (x : Nat) : Nat := (h4l85_4 x) ||| ((h4Crop (h4l85_3 x) 96874160) <<< 188187883)
private noncomputable def h4l86_5 (x : Nat) : Nat := (h4l85_5 x) ||| ((h4Crop (h4l85_4 x) 131481387) <<< 188187688)
private noncomputable def h4l86_6 (x : Nat) : Nat := (h4l85_6 x) ||| ((h4Crop (h4l85_5 x) 161404189) <<< 188187065)
private noncomputable def h4l86_7 (x : Nat) : Nat := (h4l85_7 x) ||| ((h4Crop (h4l85_6 x) 200228282) <<< 188185284)
private noncomputable def h4l87_1 (x : Nat) : Nat := (h4l86_1 x) ||| (x <<< 191475274)
private noncomputable def h4l87_2 (x : Nat) : Nat := (h4l86_2 x) ||| ((h4Crop (h4l86_1 x) 45284843) <<< 191475223)
private noncomputable def h4l87_3 (x : Nat) : Nat := (h4l86_3 x) ||| ((h4Crop (h4l86_2 x) 68580470) <<< 191475165)
private noncomputable def h4l87_4 (x : Nat) : Nat := (h4l86_4 x) ||| ((h4Crop (h4l86_3 x) 93587107) <<< 191474936)
private noncomputable def h4l87_5 (x : Nat) : Nat := (h4l86_5 x) ||| ((h4Crop (h4l86_4 x) 128194334) <<< 191474741)
private noncomputable def h4l87_6 (x : Nat) : Nat := (h4l86_6 x) ||| ((h4Crop (h4l86_5 x) 158117136) <<< 191474118)
private noncomputable def h4l87_7 (x : Nat) : Nat := (h4l86_7 x) ||| ((h4Crop (h4l86_6 x) 196941229) <<< 191472337)
private noncomputable def h4SnapL88 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 88 7 [(1,198178384),(2,236760137),(3,260055825),(4,285062581),(5,319670156),(6,349593501),(7,388418760)]) [0,160473616,169345619,169345561,169345332,169345137,169344514,169342733]
private noncomputable def zl88_1 : Nat := h4SnapL88[1]?.getD 0
private noncomputable def h4l88_1 (x : Nat) : Nat := if x=1 then (((zl55_1 ||| (zl63_1 <<< 22473243)) ||| ((zl68_1 ||| (zl73_1 <<< 22622349)) <<< 42075154)) ||| ((zl78_1 ||| ((zl83_1 ||| (zl88_1 <<< 32050022)) <<< 38766675)) <<< 89656919)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l88_1_spec : h4l88_1 1 = (h4l87_1 1) ||| (1 <<< 198178373) := by decide +kernel
private theorem h4l88_1_at {x : Nat} (h : x=1) : h4l88_1 x = (h4l87_1 x) ||| (x <<< 198178373) := by
  subst x
  exact h4l88_1_spec
private noncomputable def zl88_2 : Nat := h4SnapL88[2]?.getD 0
private noncomputable def h4l88_2 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_2 24530520) ||| (((h4Crop zl63_2 25484472) ||| ((h4Crop zl68_2 19194581) <<< 25484472)) <<< 24530520)) ||| (((h4Crop zl73_2 26198887) ||| ((h4Crop zl78_2 35484696) <<< 26198887)) <<< 69209573)) ||| (((h4Crop zl83_2 38452463) ||| (zl88_2 <<< 38452463)) <<< 130893156)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l88_2_spec : h4l88_2 1 = (h4l87_2 1) ||| ((h4Crop (h4l87_1 1) 38581744) <<< 198178322) := by decide +kernel
private theorem h4l88_2_at {x : Nat} (h : x=1) : h4l88_2 x = (h4l87_2 x) ||| ((h4Crop (h4l87_1 x) 38581744) <<< 198178322) := by
  subst x
  exact h4l88_2_spec
private noncomputable def zl88_3 : Nat := h4SnapL88[3]?.getD 0
private noncomputable def h4l88_3 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_3 24530462) ||| (((h4Crop zl63_3 25484472) ||| ((h4Crop zl68_3 19194581) <<< 25484472)) <<< 24530462)) ||| (((h4Crop zl73_3 26198887) ||| ((h4Crop zl78_3 35484696) <<< 26198887)) <<< 69209515)) ||| (((h4Crop zl83_3 38452463) ||| (zl88_3 <<< 38452463)) <<< 130893098)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l88_3_spec : h4l88_3 1 = (h4l87_3 1) ||| ((h4Crop (h4l87_2 1) 61877371) <<< 198178264) := by decide +kernel
private theorem h4l88_3_at {x : Nat} (h : x=1) : h4l88_3 x = (h4l87_3 x) ||| ((h4Crop (h4l87_2 x) 61877371) <<< 198178264) := by
  subst x
  exact h4l88_3_spec
private noncomputable def zl88_4 : Nat := h4SnapL88[4]?.getD 0
private noncomputable def h4l88_4 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_4 24530233) ||| (((h4Crop zl63_4 25484472) ||| ((h4Crop zl68_4 19194581) <<< 25484472)) <<< 24530233)) ||| (((h4Crop zl73_4 26198887) ||| ((h4Crop zl78_4 35484696) <<< 26198887)) <<< 69209286)) ||| (((h4Crop zl83_4 38452463) ||| (zl88_4 <<< 38452463)) <<< 130892869)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l88_4_spec : h4l88_4 1 = (h4l87_4 1) ||| ((h4Crop (h4l87_3 1) 86884008) <<< 198178035) := by decide +kernel
private theorem h4l88_4_at {x : Nat} (h : x=1) : h4l88_4 x = (h4l87_4 x) ||| ((h4Crop (h4l87_3 x) 86884008) <<< 198178035) := by
  subst x
  exact h4l88_4_spec
private noncomputable def zl88_5 : Nat := h4SnapL88[5]?.getD 0
private noncomputable def h4l88_5 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_5 24530038) ||| ((h4Crop zl63_5 25484472) <<< 24530038)) ||| (((h4Crop zl68_5 19194581) ||| ((h4Crop zl73_5 26198887) <<< 19194581)) <<< 50014510)) ||| (((h4Crop zl78_5 35484696) ||| ((h4Crop zl83_5 38452463) <<< 35484696)) <<< 95407978)) ||| (zl88_5 <<< 169345137)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l88_5_spec : h4l88_5 1 = (h4l87_5 1) ||| ((h4Crop (h4l87_4 1) 121491235) <<< 198177840) := by decide +kernel
private theorem h4l88_5_at {x : Nat} (h : x=1) : h4l88_5 x = (h4l87_5 x) ||| ((h4Crop (h4l87_4 x) 121491235) <<< 198177840) := by
  subst x
  exact h4l88_5_spec
private noncomputable def zl88_6 : Nat := h4SnapL88[6]?.getD 0
private noncomputable def h4l88_6 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_6 24529415) ||| ((h4Crop zl63_6 25484472) <<< 24529415)) ||| (((h4Crop zl68_6 19194581) ||| ((h4Crop zl73_6 26198887) <<< 19194581)) <<< 50013887)) ||| (((h4Crop zl78_6 35484696) ||| ((h4Crop zl83_6 38452463) <<< 35484696)) <<< 95407355)) ||| (zl88_6 <<< 169344514)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l88_6_spec : h4l88_6 1 = (h4l87_6 1) ||| ((h4Crop (h4l87_5 1) 151414037) <<< 198177217) := by decide +kernel
private theorem h4l88_6_at {x : Nat} (h : x=1) : h4l88_6 x = (h4l87_6 x) ||| ((h4Crop (h4l87_5 x) 151414037) <<< 198177217) := by
  subst x
  exact h4l88_6_spec
private noncomputable def zl88_7 : Nat := h4SnapL88[7]?.getD 0
private noncomputable def h4l88_7 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_7 24527634) ||| ((h4Crop zl63_7 25484472) <<< 24527634)) ||| (((h4Crop zl68_7 19194581) ||| ((h4Crop zl73_7 26198887) <<< 19194581)) <<< 50012106)) ||| (((h4Crop zl78_7 35484696) ||| ((h4Crop zl83_7 38452463) <<< 35484696)) <<< 95405574)) ||| (zl88_7 <<< 169342733)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l88_7_spec : h4l88_7 1 = (h4l87_7 1) ||| ((h4Crop (h4l87_6 1) 190238130) <<< 198175436) := by decide +kernel
private theorem h4l88_7_at {x : Nat} (h : x=1) : h4l88_7 x = (h4l87_7 x) ||| ((h4Crop (h4l87_6 x) 190238130) <<< 198175436) := by
  subst x
  exact h4l88_7_spec
private noncomputable def h4l89_2 (x : Nat) : Nat := (h4l88_2 x) ||| ((h4Crop (h4l88_1 x) 17413575) <<< 219346491)
private noncomputable def h4l89_3 (x : Nat) : Nat := (h4l88_3 x) ||| ((h4Crop (h4l88_2 x) 40709202) <<< 219346433)
private noncomputable def h4l89_4 (x : Nat) : Nat := (h4l88_4 x) ||| ((h4Crop (h4l88_3 x) 65715839) <<< 219346204)
private noncomputable def h4l89_5 (x : Nat) : Nat := (h4l88_5 x) ||| ((h4Crop (h4l88_4 x) 100323066) <<< 219346009)
private noncomputable def h4l89_6 (x : Nat) : Nat := (h4l88_6 x) ||| ((h4Crop (h4l88_5 x) 130245868) <<< 219345386)
private noncomputable def h4l89_7 (x : Nat) : Nat := (h4l88_7 x) ||| ((h4Crop (h4l88_6 x) 169069961) <<< 219343605)
private noncomputable def h4SnapL93 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 93 7 [(2,236760137),(3,260055825),(4,285062581),(5,319670156),(6,349593501),(7,388418760)]) [0,0,219346491,219346433,219346204,219346009,219345386,219343605]
private noncomputable def zl90_2 : Nat := h4SnapL93[2]?.getD 0
private noncomputable def h4l90_2 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_2 24530520) ||| (((h4Crop zl63_2 25484472) ||| ((h4Crop zl68_2 19194581) <<< 25484472)) <<< 24530520)) ||| (((h4Crop zl73_2 26198887) ||| ((h4Crop zl78_2 35484696) <<< 26198887)) <<< 69209573)) ||| (((h4Crop zl83_2 38452463) ||| (((h4Crop zl88_2 50000872) ||| (zl90_2 <<< 50000872)) <<< 38452463)) <<< 130893156)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l90_2_spec : h4l90_2 1 = (h4l89_2 1) ||| ((h4Crop (h4l88_1 1) 2388733) <<< 234371333) := by decide +kernel
private theorem h4l90_2_at {x : Nat} (h : x=1) : h4l90_2 x = (h4l89_2 x) ||| ((h4Crop (h4l88_1 x) 2388733) <<< 234371333) := by
  subst x
  exact h4l90_2_spec
private noncomputable def h4l90_3 (x : Nat) : Nat := (h4l89_3 x) ||| ((h4Crop (h4l89_2 x) 25684360) <<< 234371275)
private noncomputable def h4l90_4 (x : Nat) : Nat := (h4l89_4 x) ||| ((h4Crop (h4l89_3 x) 50690997) <<< 234371046)
private noncomputable def h4l90_5 (x : Nat) : Nat := (h4l89_5 x) ||| ((h4Crop (h4l89_4 x) 85298224) <<< 234370851)
private noncomputable def h4l90_6 (x : Nat) : Nat := (h4l89_6 x) ||| ((h4Crop (h4l89_5 x) 115221026) <<< 234370228)
private noncomputable def h4l90_7 (x : Nat) : Nat := (h4l89_7 x) ||| ((h4Crop (h4l89_6 x) 154045119) <<< 234368447)
private noncomputable def h4l91_3 (x : Nat) : Nat := (h4l90_3 x) ||| ((h4Crop (h4l90_2 x) 17888885) <<< 242166750)
private noncomputable def h4l91_4 (x : Nat) : Nat := (h4l90_4 x) ||| ((h4Crop (h4l90_3 x) 42895522) <<< 242166521)
private noncomputable def h4l91_5 (x : Nat) : Nat := (h4l90_5 x) ||| ((h4Crop (h4l90_4 x) 77502749) <<< 242166326)
private noncomputable def h4l91_6 (x : Nat) : Nat := (h4l90_6 x) ||| ((h4Crop (h4l90_5 x) 107425551) <<< 242165703)
private noncomputable def h4l91_7 (x : Nat) : Nat := (h4l90_7 x) ||| ((h4Crop (h4l90_6 x) 146249644) <<< 242163922)
private noncomputable def zl92_3 : Nat := h4SnapL93[3]?.getD 0
private noncomputable def h4l92_3 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_3 24530462) ||| (((h4Crop zl63_3 25484472) ||| ((h4Crop zl68_3 19194581) <<< 25484472)) <<< 24530462)) ||| (((h4Crop zl73_3 26198887) ||| ((h4Crop zl78_3 35484696) <<< 26198887)) <<< 69209515)) ||| ((((h4Crop zl83_3 38452463) ||| ((h4Crop zl88_3 50000872) <<< 38452463)) ||| (zl92_3 <<< 88453335)) <<< 130893098)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l92_3_spec : h4l92_3 1 = (h4l91_3 1) ||| ((h4Crop (h4l90_2 1) 1716179) <<< 258339456) := by decide +kernel
private theorem h4l92_3_at {x : Nat} (h : x=1) : h4l92_3 x = (h4l91_3 x) ||| ((h4Crop (h4l90_2 x) 1716179) <<< 258339456) := by
  subst x
  exact h4l92_3_spec
private noncomputable def h4l92_4 (x : Nat) : Nat := (h4l91_4 x) ||| ((h4Crop (h4l91_3 x) 26722816) <<< 258339227)
private noncomputable def h4l92_5 (x : Nat) : Nat := (h4l91_5 x) ||| ((h4Crop (h4l91_4 x) 61330043) <<< 258339032)
private noncomputable def h4l92_6 (x : Nat) : Nat := (h4l91_6 x) ||| ((h4Crop (h4l91_5 x) 91252845) <<< 258338409)
private noncomputable def h4l92_7 (x : Nat) : Nat := (h4l91_7 x) ||| ((h4Crop (h4l91_6 x) 130076938) <<< 258336628)
private noncomputable def zl93_4 : Nat := h4SnapL93[4]?.getD 0
private noncomputable def h4l93_4 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_4 24530233) ||| (((h4Crop zl63_4 25484472) ||| ((h4Crop zl68_4 19194581) <<< 25484472)) <<< 24530233)) ||| (((h4Crop zl73_4 26198887) ||| ((h4Crop zl78_4 35484696) <<< 26198887)) <<< 69209286)) ||| ((((h4Crop zl83_4 38452463) ||| ((h4Crop zl88_4 50000872) <<< 38452463)) ||| (zl93_4 <<< 88453335)) <<< 130892869)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l93_4_spec : h4l93_4 1 = (h4l92_4 1) ||| ((h4Crop (h4l92_3 1) 18339249) <<< 266722794) := by decide +kernel
private theorem h4l93_4_at {x : Nat} (h : x=1) : h4l93_4 x = (h4l92_4 x) ||| ((h4Crop (h4l92_3 x) 18339249) <<< 266722794) := by
  subst x
  exact h4l93_4_spec
private noncomputable def zl93_5 : Nat := h4SnapL93[5]?.getD 0
private noncomputable def h4l93_5 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_5 24530038) ||| ((h4Crop zl63_5 25484472) <<< 24530038)) ||| (((h4Crop zl68_5 19194581) ||| ((h4Crop zl73_5 26198887) <<< 19194581)) <<< 50014510)) ||| (((h4Crop zl78_5 35484696) ||| ((h4Crop zl83_5 38452463) <<< 35484696)) <<< 95407978)) ||| (((h4Crop zl88_5 50000872) ||| (zl93_5 <<< 50000872)) <<< 169345137)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l93_5_spec : h4l93_5 1 = (h4l92_5 1) ||| ((h4Crop (h4l92_4 1) 52946476) <<< 266722599) := by decide +kernel
private theorem h4l93_5_at {x : Nat} (h : x=1) : h4l93_5 x = (h4l92_5 x) ||| ((h4Crop (h4l92_4 x) 52946476) <<< 266722599) := by
  subst x
  exact h4l93_5_spec
private noncomputable def zl93_6 : Nat := h4SnapL93[6]?.getD 0
private noncomputable def h4l93_6 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_6 24529415) ||| ((h4Crop zl63_6 25484472) <<< 24529415)) ||| (((h4Crop zl68_6 19194581) ||| ((h4Crop zl73_6 26198887) <<< 19194581)) <<< 50013887)) ||| (((h4Crop zl78_6 35484696) ||| ((h4Crop zl83_6 38452463) <<< 35484696)) <<< 95407355)) ||| (((h4Crop zl88_6 50000872) ||| (zl93_6 <<< 50000872)) <<< 169344514)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l93_6_spec : h4l93_6 1 = (h4l92_6 1) ||| ((h4Crop (h4l92_5 1) 82869278) <<< 266721976) := by decide +kernel
private theorem h4l93_6_at {x : Nat} (h : x=1) : h4l93_6 x = (h4l92_6 x) ||| ((h4Crop (h4l92_5 x) 82869278) <<< 266721976) := by
  subst x
  exact h4l93_6_spec
private noncomputable def zl93_7 : Nat := h4SnapL93[7]?.getD 0
private noncomputable def h4l93_7 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_7 24527634) ||| ((h4Crop zl63_7 25484472) <<< 24527634)) ||| (((h4Crop zl68_7 19194581) ||| ((h4Crop zl73_7 26198887) <<< 19194581)) <<< 50012106)) ||| (((h4Crop zl78_7 35484696) ||| ((h4Crop zl83_7 38452463) <<< 35484696)) <<< 95405574)) ||| (((h4Crop zl88_7 50000872) ||| (zl93_7 <<< 50000872)) <<< 169342733)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l93_7_spec : h4l93_7 1 = (h4l92_7 1) ||| ((h4Crop (h4l92_6 1) 121693371) <<< 266720195) := by decide +kernel
private theorem h4l93_7_at {x : Nat} (h : x=1) : h4l93_7 x = (h4l92_7 x) ||| ((h4Crop (h4l92_6 x) 121693371) <<< 266720195) := by
  subst x
  exact h4l93_7_spec
private noncomputable def h4SnapL98 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 98 7 [(4,285062581),(5,319670156),(6,349593501),(7,388418760)]) [0,0,0,0,279678671,279678476,279677853,279676072]
private noncomputable def zl94_4 : Nat := h4SnapL98[4]?.getD 0
private noncomputable def h4l94_4 (x : Nat) : Nat := if x=1 then ((((h4Crop zl55_4 24530233) ||| (((h4Crop zl63_4 25484472) ||| ((h4Crop zl68_4 19194581) <<< 25484472)) <<< 24530233)) ||| (((h4Crop zl73_4 26198887) ||| ((h4Crop zl78_4 35484696) <<< 26198887)) <<< 69209286)) ||| ((((h4Crop zl83_4 38452463) ||| ((h4Crop zl88_4 50000872) <<< 38452463)) ||| (((h4Crop zl93_4 60332467) ||| (zl94_4 <<< 60332467)) <<< 88453335)) <<< 130892869)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l94_4_spec : h4l94_4 1 = (h4l93_4 1) ||| ((h4Crop (h4l92_3 1) 5383372) <<< 279678671) := by decide +kernel
private theorem h4l94_4_at {x : Nat} (h : x=1) : h4l94_4 x = (h4l93_4 x) ||| ((h4Crop (h4l92_3 x) 5383372) <<< 279678671) := by
  subst x
  exact h4l94_4_spec
private noncomputable def h4l94_5 (x : Nat) : Nat := (h4l93_5 x) ||| ((h4Crop (h4l93_4 x) 39990599) <<< 279678476)
private noncomputable def h4l94_6 (x : Nat) : Nat := (h4l93_6 x) ||| ((h4Crop (h4l93_5 x) 69913401) <<< 279677853)
private noncomputable def h4l94_7 (x : Nat) : Nat := (h4l93_7 x) ||| ((h4Crop (h4l93_6 x) 108737494) <<< 279676072)
private noncomputable def h4l95_5 (x : Nat) : Nat := (h4l94_5 x) ||| ((h4Crop (h4l94_4 x) 12668716) <<< 307000359)
private noncomputable def h4l95_6 (x : Nat) : Nat := (h4l94_6 x) ||| ((h4Crop (h4l94_5 x) 42591518) <<< 306999736)
private noncomputable def h4l95_7 (x : Nat) : Nat := (h4l94_7 x) ||| ((h4Crop (h4l94_6 x) 81415611) <<< 306997955)
private noncomputable def zl96_5 : Nat := h4SnapL98[5]?.getD 0
private noncomputable def h4l96_5 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_5 24530038) ||| ((h4Crop zl63_5 25484472) <<< 24530038)) ||| (((h4Crop zl68_5 19194581) ||| ((h4Crop zl73_5 26198887) <<< 19194581)) <<< 50014510)) ||| (((h4Crop zl78_5 35484696) ||| ((h4Crop zl83_5 38452463) <<< 35484696)) <<< 95407978)) ||| (((h4Crop zl88_5 50000872) ||| (((h4Crop zl93_5 60332467) ||| (zl96_5 <<< 60332467)) <<< 50000872)) <<< 169345137)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l96_5_spec : h4l96_5 1 = (h4l95_5 1) ||| ((h4Crop (h4l94_4 1) 7927477) <<< 311741598) := by decide +kernel
private theorem h4l96_5_at {x : Nat} (h : x=1) : h4l96_5 x = (h4l95_5 x) ||| ((h4Crop (h4l94_4 x) 7927477) <<< 311741598) := by
  subst x
  exact h4l96_5_spec
private noncomputable def zl96_6 : Nat := h4SnapL98[6]?.getD 0
private noncomputable def h4l96_6 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_6 24529415) ||| ((h4Crop zl63_6 25484472) <<< 24529415)) ||| (((h4Crop zl68_6 19194581) ||| ((h4Crop zl73_6 26198887) <<< 19194581)) <<< 50013887)) ||| (((h4Crop zl78_6 35484696) ||| ((h4Crop zl83_6 38452463) <<< 35484696)) <<< 95407355)) ||| ((((h4Crop zl88_6 50000872) ||| ((h4Crop zl93_6 60332467) <<< 50000872)) ||| (zl96_6 <<< 110333339)) <<< 169344514)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l96_6_spec : h4l96_6 1 = (h4l95_6 1) ||| ((h4Crop (h4l95_5 1) 37850279) <<< 311740975) := by decide +kernel
private theorem h4l96_6_at {x : Nat} (h : x=1) : h4l96_6 x = (h4l95_6 x) ||| ((h4Crop (h4l95_5 x) 37850279) <<< 311740975) := by
  subst x
  exact h4l96_6_spec
private noncomputable def h4l96_7 (x : Nat) : Nat := (h4l95_7 x) ||| ((h4Crop (h4l95_6 x) 76674372) <<< 311739194)
private noncomputable def h4l97_7 (x : Nat) : Nat := (h4l96_7 x) ||| ((h4Crop (h4l96_6 x) 31490814) <<< 356922752)
private noncomputable def zl98_7 : Nat := h4SnapL98[7]?.getD 0
private noncomputable def h4l98_7 (x : Nat) : Nat := if x=1 then (((((h4Crop zl55_7 24527634) ||| ((h4Crop zl63_7 25484472) <<< 24527634)) ||| (((h4Crop zl68_7 19194581) ||| ((h4Crop zl73_7 26198887) <<< 19194581)) <<< 50012106)) ||| (((h4Crop zl78_7 35484696) ||| ((h4Crop zl83_7 38452463) <<< 35484696)) <<< 95405574)) ||| ((((h4Crop zl88_7 50000872) ||| ((h4Crop zl93_7 60332467) <<< 50000872)) ||| (zl98_7 <<< 110333339)) <<< 169342733)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4l98_7_spec : h4l98_7 1 = (h4l97_7 1) ||| ((h4Crop (h4l96_6 1) 15391406) <<< 373022160) := by decide +kernel
private theorem h4l98_7_at {x : Nat} (h : x=1) : h4l98_7 x = (h4l97_7 x) ||| ((h4Crop (h4l96_6 x) 15391406) <<< 373022160) := by
  subst x
  exact h4l98_7_spec

private noncomputable def h4h2_1 (x : Nat) : Nat := x ||| (x <<< 51)
private noncomputable def h4h3_1 (x : Nat) : Nat := (h4h2_1 x) ||| (x <<< 109)
private noncomputable def h4h3_2 (x : Nat) : Nat := x ||| ((h4h2_1 x) <<< 58)
private noncomputable def h4h4_1 (x : Nat) : Nat := (h4h3_1 x) ||| (x <<< 338)
private noncomputable def h4h4_2 (x : Nat) : Nat := (h4h3_2 x) ||| ((h4h3_1 x) <<< 287)
private noncomputable def h4h4_3 (x : Nat) : Nat := x ||| ((h4h3_2 x) <<< 229)
private noncomputable def h4h5_1 (x : Nat) : Nat := (h4h4_1 x) ||| (x <<< 533)
private noncomputable def h4h5_2 (x : Nat) : Nat := (h4h4_2 x) ||| ((h4h4_1 x) <<< 482)
private noncomputable def h4h5_3 (x : Nat) : Nat := (h4h4_3 x) ||| ((h4h4_2 x) <<< 424)
private noncomputable def h4h5_4 (x : Nat) : Nat := x ||| ((h4h4_3 x) <<< 195)
private noncomputable def h4h6_1 (x : Nat) : Nat := (h4h5_1 x) ||| (x <<< 1156)
private noncomputable def h4h6_2 (x : Nat) : Nat := (h4h5_2 x) ||| ((h4h5_1 x) <<< 1105)
private noncomputable def h4h6_3 (x : Nat) : Nat := (h4h5_3 x) ||| ((h4h5_2 x) <<< 1047)
private noncomputable def h4h6_4 (x : Nat) : Nat := (h4h5_4 x) ||| ((h4h5_3 x) <<< 818)
private noncomputable def h4h6_5 (x : Nat) : Nat := x ||| ((h4h5_4 x) <<< 623)
private noncomputable def h4h7_2 (x : Nat) : Nat := (h4h6_2 x) ||| ((h4h6_1 x) <<< 2886)
private noncomputable def h4h7_3 (x : Nat) : Nat := (h4h6_3 x) ||| ((h4h6_2 x) <<< 2828)
private noncomputable def h4h7_4 (x : Nat) : Nat := (h4h6_4 x) ||| ((h4h6_3 x) <<< 2599)
private noncomputable def h4h7_5 (x : Nat) : Nat := (h4h6_5 x) ||| ((h4h6_4 x) <<< 2404)
private noncomputable def h4h7_6 (x : Nat) : Nat := x ||| ((h4h6_5 x) <<< 1781)
private noncomputable def h4h8_3 (x : Nat) : Nat := (h4h7_3 x) ||| ((h4h7_2 x) <<< 3729)
private noncomputable def h4h8_4 (x : Nat) : Nat := (h4h7_4 x) ||| ((h4h7_3 x) <<< 3500)
private noncomputable def h4h8_5 (x : Nat) : Nat := (h4h7_5 x) ||| ((h4h7_4 x) <<< 3305)
private noncomputable def h4h8_6 (x : Nat) : Nat := (h4h7_6 x) ||| ((h4h7_5 x) <<< 2682)
private noncomputable def h4h8_7 (x : Nat) : Nat := x ||| ((h4h7_6 x) <<< 901)
private noncomputable def h4h9_4 (x : Nat) : Nat := (h4h8_4 x) ||| ((h4h8_3 x) <<< 7461)
private noncomputable def h4h9_5 (x : Nat) : Nat := (h4h8_5 x) ||| ((h4h8_4 x) <<< 7266)
private noncomputable def h4h9_6 (x : Nat) : Nat := (h4h8_6 x) ||| ((h4h8_5 x) <<< 6643)
private noncomputable def h4h9_7 (x : Nat) : Nat := (h4h8_7 x) ||| ((h4h8_6 x) <<< 4862)
private noncomputable def h4h9_8 (x : Nat) : Nat := x ||| ((h4h8_7 x) <<< 3961)
private noncomputable def h4h10_5 (x : Nat) : Nat := (h4h9_5 x) ||| ((h4h9_4 x) <<< 11231)
private noncomputable def h4h10_6 (x : Nat) : Nat := (h4h9_6 x) ||| ((h4h9_5 x) <<< 10608)
private noncomputable def h4h10_7 (x : Nat) : Nat := (h4h9_7 x) ||| ((h4h9_6 x) <<< 8827)
private noncomputable def h4h10_8 (x : Nat) : Nat := (h4h9_8 x) ||| ((h4h9_7 x) <<< 7926)
private noncomputable def h4h10_9 (x : Nat) : Nat := x ||| ((h4h9_8 x) <<< 3965)
private noncomputable def h4h11_6 (x : Nat) : Nat := (h4h10_6 x) ||| ((h4h10_5 x) <<< 13079)
private noncomputable def h4h11_7 (x : Nat) : Nat := (h4h10_7 x) ||| ((h4h10_6 x) <<< 11298)
private noncomputable def h4h11_8 (x : Nat) : Nat := (h4h10_8 x) ||| ((h4h10_7 x) <<< 10397)
private noncomputable def h4h11_9 (x : Nat) : Nat := (h4h10_9 x) ||| ((h4h10_8 x) <<< 6436)
private noncomputable def h4h11_10 (x : Nat) : Nat := x ||| ((h4h10_9 x) <<< 2471)
private noncomputable def h4h12_7 (x : Nat) : Nat := (h4h11_7 x) ||| ((h4h11_6 x) <<< 17385)
private noncomputable def h4h12_8 (x : Nat) : Nat := (h4h11_8 x) ||| ((h4h11_7 x) <<< 16484)
private noncomputable def h4h12_9 (x : Nat) : Nat := (h4h11_9 x) ||| ((h4h11_8 x) <<< 12523)
private noncomputable def h4h12_10 (x : Nat) : Nat := (h4h11_10 x) ||| ((h4h11_9 x) <<< 8558)
private noncomputable def h4h12_11 (x : Nat) : Nat := x ||| ((h4h11_10 x) <<< 6087)
private noncomputable def h4h13_8 (x : Nat) : Nat := (h4h12_8 x) ||| ((h4h12_7 x) <<< 29029)
private noncomputable def h4h13_9 (x : Nat) : Nat := (h4h12_9 x) ||| ((h4h12_8 x) <<< 25068)
private noncomputable def h4h13_10 (x : Nat) : Nat := (h4h12_10 x) ||| ((h4h12_9 x) <<< 21103)
private noncomputable def h4h13_11 (x : Nat) : Nat := (h4h12_11 x) ||| ((h4h12_10 x) <<< 18632)
private noncomputable def h4h13_12 (x : Nat) : Nat := x ||| ((h4h12_11 x) <<< 12545)
private noncomputable def h4h14_9 (x : Nat) : Nat := (h4h13_9 x) ||| ((h4h13_8 x) <<< 42680)
private noncomputable def h4h14_10 (x : Nat) : Nat := (h4h13_10 x) ||| ((h4h13_9 x) <<< 38715)
private noncomputable def h4h14_11 (x : Nat) : Nat := (h4h13_11 x) ||| ((h4h13_10 x) <<< 36244)
private noncomputable def h4h14_12 (x : Nat) : Nat := (h4h13_12 x) ||| ((h4h13_11 x) <<< 30157)
private noncomputable def h4h14_13 (x : Nat) : Nat := x ||| ((h4h13_12 x) <<< 17612)
private noncomputable def h4h15_10 (x : Nat) : Nat := (h4h14_10 x) ||| ((h4h14_9 x) <<< 45917)
private noncomputable def h4h15_11 (x : Nat) : Nat := (h4h14_11 x) ||| ((h4h14_10 x) <<< 43446)
private noncomputable def h4h15_12 (x : Nat) : Nat := (h4h14_12 x) ||| ((h4h14_11 x) <<< 37359)
private noncomputable def h4h15_13 (x : Nat) : Nat := (h4h14_13 x) ||| ((h4h14_12 x) <<< 24814)
private noncomputable def h4h15_14 (x : Nat) : Nat := x ||| ((h4h14_13 x) <<< 7202)
private noncomputable def h4h16_11 (x : Nat) : Nat := (h4h15_11 x) ||| ((h4h15_10 x) <<< 69718)
private noncomputable def h4h16_12 (x : Nat) : Nat := (h4h15_12 x) ||| ((h4h15_11 x) <<< 63631)
private noncomputable def h4h16_13 (x : Nat) : Nat := (h4h15_13 x) ||| ((h4h15_12 x) <<< 51086)
private noncomputable def h4h16_14 (x : Nat) : Nat := (h4h15_14 x) ||| ((h4h15_13 x) <<< 33474)
private noncomputable def h4h16_15 (x : Nat) : Nat := x ||| ((h4h15_14 x) <<< 26272)
private noncomputable def h4h17_12 (x : Nat) : Nat := (h4h16_12 x) ||| ((h4h16_11 x) <<< 85550)
private noncomputable def h4h17_13 (x : Nat) : Nat := (h4h16_13 x) ||| ((h4h16_12 x) <<< 73005)
private noncomputable def h4h17_14 (x : Nat) : Nat := (h4h16_14 x) ||| ((h4h16_13 x) <<< 55393)
private noncomputable def h4h17_15 (x : Nat) : Nat := (h4h16_15 x) ||| ((h4h16_14 x) <<< 48191)
private noncomputable def h4h17_16 (x : Nat) : Nat := x ||| ((h4h16_15 x) <<< 21919)
private noncomputable def h4h18_13 (x : Nat) : Nat := (h4h17_13 x) ||| ((h4h17_12 x) <<< 85449)
private noncomputable def h4h18_14 (x : Nat) : Nat := (h4h17_14 x) ||| ((h4h17_13 x) <<< 67837)
private noncomputable def h4h18_15 (x : Nat) : Nat := (h4h17_15 x) ||| ((h4h17_14 x) <<< 60635)
private noncomputable def h4h18_16 (x : Nat) : Nat := (h4h17_16 x) ||| ((h4h17_15 x) <<< 34363)
private noncomputable def h4h18_17 (x : Nat) : Nat := x ||| ((h4h17_16 x) <<< 12444)
private noncomputable def h4h19_14 (x : Nat) : Nat := (h4h18_14 x) ||| ((h4h18_13 x) <<< 111803)
private noncomputable def h4h19_15 (x : Nat) : Nat := (h4h18_15 x) ||| ((h4h18_14 x) <<< 104601)
private noncomputable def h4h19_16 (x : Nat) : Nat := (h4h18_16 x) ||| ((h4h18_15 x) <<< 78329)
private noncomputable def h4h19_17 (x : Nat) : Nat := (h4h18_17 x) ||| ((h4h18_16 x) <<< 56410)
private noncomputable def h4h19_18 (x : Nat) : Nat := x ||| ((h4h18_17 x) <<< 43966)
private noncomputable def h4h20_15 (x : Nat) : Nat := (h4h19_15 x) ||| ((h4h19_14 x) <<< 140052)
private noncomputable def h4h20_16 (x : Nat) : Nat := (h4h19_16 x) ||| ((h4h19_15 x) <<< 113780)
private noncomputable def h4h20_17 (x : Nat) : Nat := (h4h19_17 x) ||| ((h4h19_16 x) <<< 91861)
private noncomputable def h4h20_18 (x : Nat) : Nat := (h4h19_18 x) ||| ((h4h19_17 x) <<< 79417)
private noncomputable def h4h20_19 (x : Nat) : Nat := x ||| ((h4h19_18 x) <<< 35451)
private noncomputable def h4h21_16 (x : Nat) : Nat := (h4h20_16 x) ||| ((h4h20_15 x) <<< 177463)
private noncomputable def h4h21_17 (x : Nat) : Nat := (h4h20_17 x) ||| ((h4h20_16 x) <<< 155544)
private noncomputable def h4h21_18 (x : Nat) : Nat := (h4h20_18 x) ||| ((h4h20_17 x) <<< 143100)
private noncomputable def h4h21_19 (x : Nat) : Nat := (h4h20_19 x) ||| ((h4h20_18 x) <<< 99134)
private noncomputable def h4h21_20 (x : Nat) : Nat := x ||| ((h4h20_19 x) <<< 63683)
private noncomputable def h4h22_17 (x : Nat) : Nat := (h4h21_17 x) ||| ((h4h21_16 x) <<< 262990)
private noncomputable def h4h22_18 (x : Nat) : Nat := (h4h21_18 x) ||| ((h4h21_17 x) <<< 250546)
private noncomputable def h4h22_19 (x : Nat) : Nat := (h4h21_19 x) ||| ((h4h21_18 x) <<< 206580)
private noncomputable def h4h22_20 (x : Nat) : Nat := (h4h21_20 x) ||| ((h4h21_19 x) <<< 171129)
private noncomputable def h4h22_21 (x : Nat) : Nat := x ||| ((h4h21_20 x) <<< 107446)
private noncomputable def h4h23_18 (x : Nat) : Nat := (h4h22_18 x) ||| ((h4h22_17 x) <<< 315259)
private noncomputable def h4h23_19 (x : Nat) : Nat := (h4h22_19 x) ||| ((h4h22_18 x) <<< 271293)
private noncomputable def h4h23_20 (x : Nat) : Nat := (h4h22_20 x) ||| ((h4h22_19 x) <<< 235842)
private noncomputable def h4h23_21 (x : Nat) : Nat := (h4h22_21 x) ||| ((h4h22_20 x) <<< 172159)
private noncomputable def h4h23_22 (x : Nat) : Nat := x ||| ((h4h22_21 x) <<< 64713)
private noncomputable def h4h24_19 (x : Nat) : Nat := (h4h23_19 x) ||| ((h4h23_18 x) <<< 306670)
private noncomputable def h4h24_20 (x : Nat) : Nat := (h4h23_20 x) ||| ((h4h23_19 x) <<< 271219)
private noncomputable def h4h24_21 (x : Nat) : Nat := (h4h23_21 x) ||| ((h4h23_20 x) <<< 207536)
private noncomputable def h4h24_22 (x : Nat) : Nat := (h4h23_22 x) ||| ((h4h23_21 x) <<< 100090)
private noncomputable def h4h24_23 (x : Nat) : Nat := x ||| ((h4h23_22 x) <<< 35377)
private noncomputable def h4h25_20 (x : Nat) : Nat := (h4h24_20 x) ||| ((h4h24_19 x) <<< 348422)
private noncomputable def h4h25_21 (x : Nat) : Nat := (h4h24_21 x) ||| ((h4h24_20 x) <<< 284739)
private noncomputable def h4h25_22 (x : Nat) : Nat := (h4h24_22 x) ||| ((h4h24_21 x) <<< 177293)
private noncomputable def h4h25_23 (x : Nat) : Nat := (h4h24_23 x) ||| ((h4h24_22 x) <<< 112580)
private noncomputable def h4h25_24 (x : Nat) : Nat := x ||| ((h4h24_23 x) <<< 77203)
private noncomputable def h4h26_21 (x : Nat) : Nat := (h4h25_21 x) ||| ((h4h25_20 x) <<< 326733)
private noncomputable def h4h26_22 (x : Nat) : Nat := (h4h25_22 x) ||| ((h4h25_21 x) <<< 219287)
private noncomputable def h4h26_23 (x : Nat) : Nat := (h4h25_23 x) ||| ((h4h25_22 x) <<< 154574)
private noncomputable def h4h26_24 (x : Nat) : Nat := (h4h25_24 x) ||| ((h4h25_23 x) <<< 119197)
private noncomputable def h4h26_25 (x : Nat) : Nat := x ||| ((h4h25_24 x) <<< 41994)
private noncomputable def h4h27_22 (x : Nat) : Nat := (h4h26_22 x) ||| ((h4h26_21 x) <<< 310492)
private noncomputable def h4h27_23 (x : Nat) : Nat := (h4h26_23 x) ||| ((h4h26_22 x) <<< 245779)
private noncomputable def h4h27_24 (x : Nat) : Nat := (h4h26_24 x) ||| ((h4h26_23 x) <<< 210402)
private noncomputable def h4h27_25 (x : Nat) : Nat := (h4h26_25 x) ||| ((h4h26_24 x) <<< 133199)
private noncomputable def h4h27_26 (x : Nat) : Nat := x ||| ((h4h26_25 x) <<< 91205)
private noncomputable def h4h28_23 (x : Nat) : Nat := (h4h27_23 x) ||| ((h4h27_22 x) <<< 650351)
private noncomputable def h4h28_24 (x : Nat) : Nat := (h4h27_24 x) ||| ((h4h27_23 x) <<< 614974)
private noncomputable def h4h28_25 (x : Nat) : Nat := (h4h27_25 x) ||| ((h4h27_24 x) <<< 537771)
private noncomputable def h4h28_26 (x : Nat) : Nat := (h4h27_26 x) ||| ((h4h27_25 x) <<< 495777)
private noncomputable def h4h28_27 (x : Nat) : Nat := x ||| ((h4h27_26 x) <<< 404572)
private noncomputable def h4h29_24 (x : Nat) : Nat := (h4h28_24 x) ||| ((h4h28_23 x) <<< 758121)
private noncomputable def h4h29_25 (x : Nat) : Nat := (h4h28_25 x) ||| ((h4h28_24 x) <<< 680918)
private noncomputable def h4h29_26 (x : Nat) : Nat := (h4h28_26 x) ||| ((h4h28_25 x) <<< 638924)
private noncomputable def h4h29_27 (x : Nat) : Nat := (h4h28_27 x) ||| ((h4h28_26 x) <<< 547719)
private noncomputable def h4h29_28 (x : Nat) : Nat := x ||| ((h4h28_27 x) <<< 143147)
private noncomputable def h4h30_25 (x : Nat) : Nat := (h4h29_25 x) ||| ((h4h29_24 x) <<< 921649)
private noncomputable def h4h30_26 (x : Nat) : Nat := (h4h29_26 x) ||| ((h4h29_25 x) <<< 879655)
private noncomputable def h4h30_27 (x : Nat) : Nat := (h4h29_27 x) ||| ((h4h29_26 x) <<< 788450)
private noncomputable def h4h30_28 (x : Nat) : Nat := (h4h29_28 x) ||| ((h4h29_27 x) <<< 383878)
private noncomputable def h4h30_29 (x : Nat) : Nat := x ||| ((h4h29_28 x) <<< 240731)
private noncomputable def h4h31_26 (x : Nat) : Nat := (h4h30_26 x) ||| ((h4h30_25 x) <<< 967262)
private noncomputable def h4h31_27 (x : Nat) : Nat := (h4h30_27 x) ||| ((h4h30_26 x) <<< 876057)
private noncomputable def h4h31_28 (x : Nat) : Nat := (h4h30_28 x) ||| ((h4h30_27 x) <<< 471485)
private noncomputable def h4h31_29 (x : Nat) : Nat := (h4h30_29 x) ||| ((h4h30_28 x) <<< 328338)
private noncomputable def h4h31_30 (x : Nat) : Nat := x ||| ((h4h30_29 x) <<< 87607)
private noncomputable def h4h32_27 (x : Nat) : Nat := (h4h31_27 x) ||| ((h4h31_26 x) <<< 1374321)
private noncomputable def h4h32_28 (x : Nat) : Nat := (h4h31_28 x) ||| ((h4h31_27 x) <<< 969749)
private noncomputable def h4h32_29 (x : Nat) : Nat := (h4h31_29 x) ||| ((h4h31_28 x) <<< 826602)
private noncomputable def h4h32_30 (x : Nat) : Nat := (h4h31_30 x) ||| ((h4h31_29 x) <<< 585871)
private noncomputable def h4h32_31 (x : Nat) : Nat := x ||| ((h4h31_30 x) <<< 498264)
private noncomputable def h4h33_28 (x : Nat) : Nat := (h4h32_28 x) ||| ((h4h32_27 x) <<< 1082254)
private noncomputable def h4h33_29 (x : Nat) : Nat := (h4h32_29 x) ||| ((h4h32_28 x) <<< 939107)
private noncomputable def h4h33_30 (x : Nat) : Nat := (h4h32_30 x) ||| ((h4h32_29 x) <<< 698376)
private noncomputable def h4h33_31 (x : Nat) : Nat := (h4h32_31 x) ||| ((h4h32_30 x) <<< 610769)
private noncomputable def h4h33_32 (x : Nat) : Nat := x ||| ((h4h32_31 x) <<< 112505)
private noncomputable def h4h34_29 (x : Nat) : Nat := (h4h33_29 x) ||| ((h4h33_28 x) <<< 1304472)
private noncomputable def h4h34_30 (x : Nat) : Nat := (h4h33_30 x) ||| ((h4h33_29 x) <<< 1063741)
private noncomputable def h4h34_31 (x : Nat) : Nat := (h4h33_31 x) ||| ((h4h33_30 x) <<< 976134)
private noncomputable def h4h34_32 (x : Nat) : Nat := (h4h33_32 x) ||| ((h4h33_31 x) <<< 477870)
private noncomputable def h4h34_33 (x : Nat) : Nat := x ||| ((h4h33_32 x) <<< 365365)
private noncomputable def h4h35_30 (x : Nat) : Nat := (h4h34_30 x) ||| ((h4h34_29 x) <<< 1473485)
private noncomputable def h4h35_31 (x : Nat) : Nat := (h4h34_31 x) ||| ((h4h34_30 x) <<< 1385878)
private noncomputable def h4h35_32 (x : Nat) : Nat := (h4h34_32 x) ||| ((h4h34_31 x) <<< 887614)
private noncomputable def h4h35_33 (x : Nat) : Nat := (h4h34_33 x) ||| ((h4h34_32 x) <<< 775109)
private noncomputable def h4h35_34 (x : Nat) : Nat := x ||| ((h4h34_33 x) <<< 409744)
private noncomputable def h4h36_31 (x : Nat) : Nat := (h4h35_31 x) ||| ((h4h35_30 x) <<< 1685397)
private noncomputable def h4h36_32 (x : Nat) : Nat := (h4h35_32 x) ||| ((h4h35_31 x) <<< 1187133)
private noncomputable def h4h36_33 (x : Nat) : Nat := (h4h35_33 x) ||| ((h4h35_32 x) <<< 1074628)
private noncomputable def h4h36_34 (x : Nat) : Nat := (h4h35_34 x) ||| ((h4h35_33 x) <<< 709263)
private noncomputable def h4h36_35 (x : Nat) : Nat := x ||| ((h4h35_34 x) <<< 299519)
private noncomputable def h4h37_32 (x : Nat) : Nat := (h4h36_32 x) ||| ((h4h36_31 x) <<< 1678586)
private noncomputable def h4h37_33 (x : Nat) : Nat := (h4h36_33 x) ||| ((h4h36_32 x) <<< 1566081)
private noncomputable def h4h37_34 (x : Nat) : Nat := (h4h36_34 x) ||| ((h4h36_33 x) <<< 1200716)
private noncomputable def h4h37_35 (x : Nat) : Nat := (h4h36_35 x) ||| ((h4h36_34 x) <<< 790972)
private noncomputable def h4h37_36 (x : Nat) : Nat := x ||| ((h4h36_35 x) <<< 491453)
private noncomputable def h4h38_33 (x : Nat) : Nat := (h4h37_33 x) ||| ((h4h37_32 x) <<< 2111417)
private noncomputable def h4h38_34 (x : Nat) : Nat := (h4h37_34 x) ||| ((h4h37_33 x) <<< 1746052)
private noncomputable def h4h38_35 (x : Nat) : Nat := (h4h37_35 x) ||| ((h4h37_34 x) <<< 1336308)
private noncomputable def h4h38_36 (x : Nat) : Nat := (h4h37_36 x) ||| ((h4h37_35 x) <<< 1036789)
private noncomputable def h4h38_37 (x : Nat) : Nat := x ||| ((h4h37_36 x) <<< 545336)
private noncomputable def h4h39_34 (x : Nat) : Nat := (h4h38_34 x) ||| ((h4h38_33 x) <<< 1940458)
private noncomputable def h4h39_35 (x : Nat) : Nat := (h4h38_35 x) ||| ((h4h38_34 x) <<< 1530714)
private noncomputable def h4h39_36 (x : Nat) : Nat := (h4h38_36 x) ||| ((h4h38_35 x) <<< 1231195)
private noncomputable def h4h39_37 (x : Nat) : Nat := (h4h38_37 x) ||| ((h4h38_36 x) <<< 739742)
private noncomputable def h4h39_38 (x : Nat) : Nat := x ||| ((h4h38_37 x) <<< 194406)
private noncomputable def h4h40_34 (x : Nat) : Nat := (h4Crop (h4h39_34 x) 668648)
private noncomputable def h4h40_35 (x : Nat) : Nat := (h4h39_35 x) ||| ((h4h39_34 x) <<< 2603965)
private noncomputable def h4h40_36 (x : Nat) : Nat := (h4h39_36 x) ||| ((h4h39_35 x) <<< 2304446)
private noncomputable def h4h40_37 (x : Nat) : Nat := (h4h39_37 x) ||| ((h4h39_36 x) <<< 1812993)
private noncomputable def h4h40_38 (x : Nat) : Nat := (h4h39_38 x) ||| ((h4h39_37 x) <<< 1267657)
private noncomputable def h4h40_39 (x : Nat) : Nat := x ||| ((h4h39_38 x) <<< 1073251)
private noncomputable def h4h41_35 (x : Nat) : Nat := (h4Crop (h4h40_35 x) 3508549) ||| ((h4h40_34 x) <<< 2839901)
private noncomputable def h4h41_36 (x : Nat) : Nat := (h4h40_36 x) ||| ((h4h40_35 x) <<< 2540382)
private noncomputable def h4h41_37 (x : Nat) : Nat := (h4h40_37 x) ||| ((h4h40_36 x) <<< 2048929)
private noncomputable def h4h41_38 (x : Nat) : Nat := (h4h40_38 x) ||| ((h4h40_37 x) <<< 1503593)
private noncomputable def h4h41_39 (x : Nat) : Nat := (h4h40_39 x) ||| ((h4h40_38 x) <<< 1309187)
private noncomputable def h4h41_40 (x : Nat) : Nat := x ||| ((h4h40_39 x) <<< 235936)
private noncomputable def h4h42_36 (x : Nat) : Nat := (h4Crop (h4h41_36 x) 6543308) ||| ((h4h41_35 x) <<< 3034759)
private noncomputable def h4h42_37 (x : Nat) : Nat := (h4h41_37 x) ||| ((h4h41_36 x) <<< 2543306)
private noncomputable def h4h42_38 (x : Nat) : Nat := (h4h41_38 x) ||| ((h4h41_37 x) <<< 1997970)
private noncomputable def h4h42_39 (x : Nat) : Nat := (h4h41_39 x) ||| ((h4h41_38 x) <<< 1803564)
private noncomputable def h4h42_40 (x : Nat) : Nat := (h4h41_40 x) ||| ((h4h41_39 x) <<< 730313)
private noncomputable def h4h42_41 (x : Nat) : Nat := x ||| ((h4h41_40 x) <<< 494377)
private noncomputable def h4h43_37 (x : Nat) : Nat := (h4Crop (h4h42_37 x) 9345367) ||| ((h4h42_36 x) <<< 2802059)
private noncomputable def h4h43_38 (x : Nat) : Nat := (h4h42_38 x) ||| ((h4h42_37 x) <<< 2256723)
private noncomputable def h4h43_39 (x : Nat) : Nat := (h4h42_39 x) ||| ((h4h42_38 x) <<< 2062317)
private noncomputable def h4h43_40 (x : Nat) : Nat := (h4h42_40 x) ||| ((h4h42_39 x) <<< 989066)
private noncomputable def h4h43_41 (x : Nat) : Nat := (h4h42_41 x) ||| ((h4h42_40 x) <<< 753130)
private noncomputable def h4h43_42 (x : Nat) : Nat := x ||| ((h4h42_41 x) <<< 258753)
private noncomputable def h4h44_38 (x : Nat) : Nat := (h4Crop (h4h43_38 x) 13326591) ||| ((h4h43_37 x) <<< 3981224)
private noncomputable def h4h44_39 (x : Nat) : Nat := (h4h43_39 x) ||| ((h4h43_38 x) <<< 3786818)
private noncomputable def h4h44_40 (x : Nat) : Nat := (h4h43_40 x) ||| ((h4h43_39 x) <<< 2713567)
private noncomputable def h4h44_41 (x : Nat) : Nat := (h4h43_41 x) ||| ((h4h43_40 x) <<< 2477631)
private noncomputable def h4h44_42 (x : Nat) : Nat := (h4h43_42 x) ||| ((h4h43_41 x) <<< 1983254)
private noncomputable def h4h44_43 (x : Nat) : Nat := x ||| ((h4h43_42 x) <<< 1724501)
private noncomputable def h4h45_38 (x : Nat) : Nat := (h4Crop (h4h44_38 x) 1157395)
private noncomputable def h4h45_39 (x : Nat) : Nat := (h4Crop (h4h44_39 x) 19158634) ||| ((h4h44_38 x) <<< 5832043)
private noncomputable def h4h45_40 (x : Nat) : Nat := (h4h44_40 x) ||| ((h4h44_39 x) <<< 4758792)
private noncomputable def h4h45_41 (x : Nat) : Nat := (h4h44_41 x) ||| ((h4h44_40 x) <<< 4522856)
private noncomputable def h4h45_42 (x : Nat) : Nat := (h4h44_42 x) ||| ((h4h44_41 x) <<< 4028479)
private noncomputable def h4h45_43 (x : Nat) : Nat := (h4h44_43 x) ||| ((h4h44_42 x) <<< 3769726)
private noncomputable def h4h45_44 (x : Nat) : Nat := x ||| ((h4h44_43 x) <<< 2045225)
private noncomputable def h4h46_39 (x : Nat) : Nat := (h4Crop (h4h45_39 x) 7748873) ||| ((h4h45_38 x) <<< 6591478)
private noncomputable def h4h46_40 (x : Nat) : Nat := (h4Crop (h4h45_40 x) 24676861) ||| ((h4h45_39 x) <<< 5518227)
private noncomputable def h4h46_41 (x : Nat) : Nat := (h4h45_41 x) ||| ((h4h45_40 x) <<< 5282291)
private noncomputable def h4h46_42 (x : Nat) : Nat := (h4h45_42 x) ||| ((h4h45_41 x) <<< 4787914)
private noncomputable def h4h46_43 (x : Nat) : Nat := (h4h45_43 x) ||| ((h4h45_42 x) <<< 4529161)
private noncomputable def h4h46_44 (x : Nat) : Nat := (h4h45_44 x) ||| ((h4h45_43 x) <<< 2804660)
private noncomputable def h4h46_45 (x : Nat) : Nat := x ||| ((h4h45_44 x) <<< 759435)
private noncomputable def h4h47_40 (x : Nat) : Nat := (h4Crop (h4h46_40 x) 13662186) ||| ((h4h46_39 x) <<< 5913313)
private noncomputable def h4h47_41 (x : Nat) : Nat := (h4Crop (h4h46_41 x) 30354238) ||| ((h4h46_40 x) <<< 5677377)
private noncomputable def h4h47_42 (x : Nat) : Nat := (h4h46_42 x) ||| ((h4h46_41 x) <<< 5183000)
private noncomputable def h4h47_43 (x : Nat) : Nat := (h4h46_43 x) ||| ((h4h46_42 x) <<< 4924247)
private noncomputable def h4h47_44 (x : Nat) : Nat := (h4h46_44 x) ||| ((h4h46_43 x) <<< 3199746)
private noncomputable def h4h47_45 (x : Nat) : Nat := (h4h46_45 x) ||| ((h4h46_44 x) <<< 1154521)
private noncomputable def h4h47_46 (x : Nat) : Nat := x ||| ((h4h46_45 x) <<< 395086)
private noncomputable def h4h48_40 (x : Nat) : Nat := (h4Crop (h4h47_40 x) 1412003)
private noncomputable def h4h48_41 (x : Nat) : Nat := (h4Crop (h4h47_41 x) 20161384) ||| ((h4h47_40 x) <<< 6499198)
private noncomputable def h4h48_42 (x : Nat) : Nat := (h4Crop (h4h47_42 x) 36359059) ||| ((h4h47_41 x) <<< 6004821)
private noncomputable def h4h48_43 (x : Nat) : Nat := (h4h47_43 x) ||| ((h4h47_42 x) <<< 5746068)
private noncomputable def h4h48_44 (x : Nat) : Nat := (h4h47_44 x) ||| ((h4h47_43 x) <<< 4021567)
private noncomputable def h4h48_45 (x : Nat) : Nat := (h4h47_45 x) ||| ((h4h47_44 x) <<< 1976342)
private noncomputable def h4h48_46 (x : Nat) : Nat := (h4h47_46 x) ||| ((h4h47_45 x) <<< 1216907)
private noncomputable def h4h48_47 (x : Nat) : Nat := x ||| ((h4h47_46 x) <<< 821821)
private noncomputable def h4h49_41 (x : Nat) : Nat := (h4Crop (h4h48_41 x) 9225839) ||| ((h4h48_40 x) <<< 7813836)
private noncomputable def h4h49_42 (x : Nat) : Nat := (h4Crop (h4h48_42 x) 27480843) ||| ((h4h48_41 x) <<< 7319459)
private noncomputable def h4h49_43 (x : Nat) : Nat := (h4Crop (h4h48_43 x) 43419765) ||| ((h4h48_42 x) <<< 7060706)
private noncomputable def h4h49_44 (x : Nat) : Nat := (h4h48_44 x) ||| ((h4h48_43 x) <<< 5336205)
private noncomputable def h4h49_45 (x : Nat) : Nat := (h4h48_45 x) ||| ((h4h48_44 x) <<< 3290980)
private noncomputable def h4h49_46 (x : Nat) : Nat := (h4h48_46 x) ||| ((h4h48_45 x) <<< 2531545)
private noncomputable def h4h49_47 (x : Nat) : Nat := (h4h48_47 x) ||| ((h4h48_46 x) <<< 2136459)
private noncomputable def h4h49_48 (x : Nat) : Nat := x ||| ((h4h48_47 x) <<< 1314638)
private noncomputable def h4h50_42 (x : Nat) : Nat := (h4Crop (h4h49_42 x) 17006106) ||| ((h4h49_41 x) <<< 7780267)
private noncomputable def h4h50_43 (x : Nat) : Nat := (h4Crop (h4h49_43 x) 35002357) ||| ((h4h49_42 x) <<< 7521514)
private noncomputable def h4h50_44 (x : Nat) : Nat := (h4Crop (h4h49_44 x) 49216778) ||| ((h4h49_43 x) <<< 5797013)
private noncomputable def h4h50_45 (x : Nat) : Nat := (h4h49_45 x) ||| ((h4h49_44 x) <<< 3751788)
private noncomputable def h4h50_46 (x : Nat) : Nat := (h4h49_46 x) ||| ((h4h49_45 x) <<< 2992353)
private noncomputable def h4h50_47 (x : Nat) : Nat := (h4h49_47 x) ||| ((h4h49_46 x) <<< 2597267)
private noncomputable def h4h50_48 (x : Nat) : Nat := (h4h49_48 x) ||| ((h4h49_47 x) <<< 1775446)
private noncomputable def h4h50_49 (x : Nat) : Nat := x ||| ((h4h49_48 x) <<< 460808)
private noncomputable def h4SnapH51 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 51 50 [(42,60136364),(43,86114862),(44,110645443),(45,133118695),(46,156658239),(47,156658782),(48,156659130),(49,156659249),(50,156659310)]) [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private noncomputable def zh51_42 : Nat := h4SnapH51[42]?.getD 0
private noncomputable def h4h51_42 (x : Nat) : Nat := if x=1 then zh51_42 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_42_spec : h4h51_42 1 = (h4Crop (h4h50_42 1) 7565633) := by decide +kernel
private theorem h4h51_42_at {x : Nat} (h : x=1) : h4h51_42 x = (h4Crop (h4h50_42 x) 7565633) := by
  subst x
  exact h4h51_42_spec
private noncomputable def zh51_43 : Nat := h4SnapH51[43]?.getD 0
private noncomputable def h4h51_43 (x : Nat) : Nat := if x=1 then zh51_43 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_43_spec : h4h51_43 1 = (h4Crop (h4h50_43 1) 27009801) ||| ((h4h50_42 1) <<< 10003695) := by decide +kernel
private theorem h4h51_43_at {x : Nat} (h : x=1) : h4h51_43 x = (h4Crop (h4h50_43 x) 27009801) ||| ((h4h50_42 x) <<< 10003695) := by
  subst x
  exact h4h51_43_spec
private noncomputable def zh51_44 : Nat := h4SnapH51[44]?.getD 0
private noncomputable def h4h51_44 (x : Nat) : Nat := if x=1 then zh51_44 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_44_spec : h4h51_44 1 = (h4Crop (h4h50_44 1) 43281551) ||| ((h4h50_43 1) <<< 8279194) := by decide +kernel
private theorem h4h51_44_at {x : Nat} (h : x=1) : h4h51_44 x = (h4Crop (h4h50_44 x) 43281551) ||| ((h4h50_43 x) <<< 8279194) := by
  subst x
  exact h4h51_44_spec
private noncomputable def zh51_45 : Nat := h4SnapH51[45]?.getD 0
private noncomputable def h4h51_45 (x : Nat) : Nat := if x=1 then zh51_45 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_45_spec : h4h51_45 1 = (h4Crop (h4h50_45 1) 55450747) ||| ((h4h50_44 1) <<< 6233969) := by decide +kernel
private theorem h4h51_45_at {x : Nat} (h : x=1) : h4h51_45 x = (h4Crop (h4h50_45 x) 55450747) ||| ((h4h50_44 x) <<< 6233969) := by
  subst x
  exact h4h51_45_spec
private noncomputable def zh51_46 : Nat := h4SnapH51[46]?.getD 0
private noncomputable def h4h51_46 (x : Nat) : Nat := if x=1 then zh51_46 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_46_spec : h4h51_46 1 = (h4h50_46 1) ||| ((h4h50_45 1) <<< 5474534) := by decide +kernel
private theorem h4h51_46_at {x : Nat} (h : x=1) : h4h51_46 x = (h4h50_46 x) ||| ((h4h50_45 x) <<< 5474534) := by
  subst x
  exact h4h51_46_spec
private noncomputable def zh51_47 : Nat := h4SnapH51[47]?.getD 0
private noncomputable def h4h51_47 (x : Nat) : Nat := if x=1 then zh51_47 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_47_spec : h4h51_47 1 = (h4h50_47 1) ||| ((h4h50_46 1) <<< 5079448) := by decide +kernel
private theorem h4h51_47_at {x : Nat} (h : x=1) : h4h51_47 x = (h4h50_47 x) ||| ((h4h50_46 x) <<< 5079448) := by
  subst x
  exact h4h51_47_spec
private noncomputable def zh51_48 : Nat := h4SnapH51[48]?.getD 0
private noncomputable def h4h51_48 (x : Nat) : Nat := if x=1 then zh51_48 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_48_spec : h4h51_48 1 = (h4h50_48 1) ||| ((h4h50_47 1) <<< 4257627) := by decide +kernel
private theorem h4h51_48_at {x : Nat} (h : x=1) : h4h51_48 x = (h4h50_48 x) ||| ((h4h50_47 x) <<< 4257627) := by
  subst x
  exact h4h51_48_spec
private noncomputable def zh51_49 : Nat := h4SnapH51[49]?.getD 0
private noncomputable def h4h51_49 (x : Nat) : Nat := if x=1 then zh51_49 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_49_spec : h4h51_49 1 = (h4h50_49 1) ||| ((h4h50_48 1) <<< 2942989) := by decide +kernel
private theorem h4h51_49_at {x : Nat} (h : x=1) : h4h51_49 x = (h4h50_49 x) ||| ((h4h50_48 x) <<< 2942989) := by
  subst x
  exact h4h51_49_spec
private noncomputable def zh51_50 : Nat := h4SnapH51[50]?.getD 0
private noncomputable def h4h51_50 (x : Nat) : Nat := if x=1 then zh51_50 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h51_50_spec : h4h51_50 1 = 1 ||| ((h4h50_49 1) <<< 2482181) := by decide +kernel
private theorem h4h51_50_at {x : Nat} (h : x=1) : h4h51_50 x = x ||| ((h4h50_49 x) <<< 2482181) := by
  subst x
  exact h4h51_50_spec
private noncomputable def h4h52_43 (x : Nat) : Nat := (h4Crop (h4h51_43 x) 19208263) ||| ((h4h51_42 x) <<< 11642630)
private noncomputable def h4h52_44 (x : Nat) : Nat := (h4Crop (h4h51_44 x) 36927930) ||| ((h4h51_43 x) <<< 9918129)
private noncomputable def h4h52_45 (x : Nat) : Nat := (h4Crop (h4h51_45 x) 51154455) ||| ((h4h51_44 x) <<< 7872904)
private noncomputable def h4h52_46 (x : Nat) : Nat := (h4Crop (h4h51_46 x) 62564216) ||| ((h4h51_45 x) <<< 7113469)
private noncomputable def h4h52_47 (x : Nat) : Nat := (h4h51_47 x) ||| ((h4h51_46 x) <<< 6718383)
private noncomputable def h4h52_48 (x : Nat) : Nat := (h4h51_48 x) ||| ((h4h51_47 x) <<< 5896562)
private noncomputable def h4h52_49 (x : Nat) : Nat := (h4h51_49 x) ||| ((h4h51_48 x) <<< 4581924)
private noncomputable def h4h52_50 (x : Nat) : Nat := (h4h51_50 x) ||| ((h4h51_49 x) <<< 4121116)
private noncomputable def h4h52_51 (x : Nat) : Nat := x ||| ((h4h51_50 x) <<< 1638935)
private noncomputable def h4h53_43 (x : Nat) : Nat := (h4Crop (h4h52_43 x) 12417024)
private noncomputable def h4h53_44 (x : Nat) : Nat := (h4Crop (h4h52_44 x) 30884226) ||| ((h4h52_43 x) <<< 11675963)
private noncomputable def h4h53_45 (x : Nat) : Nat := (h4Crop (h4h52_45 x) 46558668) ||| ((h4h52_44 x) <<< 9630738)
private noncomputable def h4h53_46 (x : Nat) : Nat := (h4Crop (h4h52_46 x) 60025758) ||| ((h4h52_45 x) <<< 8871303)
private noncomputable def h4h53_47 (x : Nat) : Nat := (h4Crop (h4h52_47 x) 71040433) ||| ((h4h52_46 x) <<< 8476217)
private noncomputable def h4h53_48 (x : Nat) : Nat := (h4h52_48 x) ||| ((h4h52_47 x) <<< 7654396)
private noncomputable def h4h53_49 (x : Nat) : Nat := (h4h52_49 x) ||| ((h4h52_48 x) <<< 6339758)
private noncomputable def h4h53_50 (x : Nat) : Nat := (h4h52_50 x) ||| ((h4h52_49 x) <<< 5878950)
private noncomputable def h4h53_51 (x : Nat) : Nat := (h4h52_51 x) ||| ((h4h52_50 x) <<< 3396769)
private noncomputable def h4h53_52 (x : Nat) : Nat := x ||| ((h4h52_51 x) <<< 1757834)
private noncomputable def h4h54_43 (x : Nat) : Nat := (h4Crop (h4h53_43 x) 3525622)
private noncomputable def h4h54_44 (x : Nat) : Nat := (h4Crop (h4h53_44 x) 25975336) ||| ((h4h53_43 x) <<< 13558312)
private noncomputable def h4h54_45 (x : Nat) : Nat := (h4Crop (h4h53_45 x) 42397313) ||| ((h4h53_44 x) <<< 11513087)
private noncomputable def h4h54_46 (x : Nat) : Nat := (h4Crop (h4h53_46 x) 57312320) ||| ((h4h53_45 x) <<< 10753652)
private noncomputable def h4h54_47 (x : Nat) : Nat := (h4Crop (h4h53_47 x) 70384324) ||| ((h4h53_46 x) <<< 10358566)
private noncomputable def h4h54_48 (x : Nat) : Nat := (h4Crop (h4h53_48 x) 80577178) ||| ((h4h53_47 x) <<< 9536745)
private noncomputable def h4h54_49 (x : Nat) : Nat := (h4h53_49 x) ||| ((h4h53_48 x) <<< 8222107)
private noncomputable def h4h54_50 (x : Nat) : Nat := (h4h53_50 x) ||| ((h4h53_49 x) <<< 7761299)
private noncomputable def h4h54_51 (x : Nat) : Nat := (h4h53_51 x) ||| ((h4h53_50 x) <<< 5279118)
private noncomputable def h4h54_52 (x : Nat) : Nat := (h4h53_52 x) ||| ((h4h53_51 x) <<< 3640183)
private noncomputable def h4h54_53 (x : Nat) : Nat := x ||| ((h4h53_52 x) <<< 1882349)
private noncomputable def h4h55_44 (x : Nat) : Nat := (h4Crop (h4h54_44 x) 17740043) ||| ((h4h54_43 x) <<< 14214421)
private noncomputable def h4h55_45 (x : Nat) : Nat := (h4Crop (h4h54_45 x) 38144532) ||| ((h4h54_44 x) <<< 12169196)
private noncomputable def h4h55_46 (x : Nat) : Nat := (h4Crop (h4h54_46 x) 53807074) ||| ((h4h54_45 x) <<< 11409761)
private noncomputable def h4h55_47 (x : Nat) : Nat := (h4Crop (h4h54_47 x) 68326995) ||| ((h4h54_46 x) <<< 11014675)
private noncomputable def h4h55_48 (x : Nat) : Nat := (h4h54_48 x) ||| ((h4h54_47 x) <<< 10192854)
private noncomputable def h4h55_49 (x : Nat) : Nat := (h4Crop (h4h54_49 x) 86164108) ||| ((h4Crop (h4h54_48 x) 77285892) <<< 8878216)
private noncomputable def h4h55_50 (x : Nat) : Nat := (h4h54_50 x) ||| ((h4h54_49 x) <<< 8417408)
private noncomputable def h4h55_51 (x : Nat) : Nat := (h4h54_51 x) ||| ((h4h54_50 x) <<< 5935227)
private noncomputable def h4h55_52 (x : Nat) : Nat := (h4h54_52 x) ||| ((h4h54_51 x) <<< 4296292)
private noncomputable def h4h55_53 (x : Nat) : Nat := (h4h54_53 x) ||| ((h4h54_52 x) <<< 2538458)
private noncomputable def h4h55_54 (x : Nat) : Nat := x ||| ((h4h54_53 x) <<< 656109)
private noncomputable def h4h56_44 (x : Nat) : Nat := (h4Crop (h4h55_44 x) 5258649)
private noncomputable def h4h56_45 (x : Nat) : Nat := (h4Crop (h4h55_45 x) 31966568) ||| ((h4h55_44 x) <<< 14226525)
private noncomputable def h4h56_46 (x : Nat) : Nat := (h4Crop (h4h55_46 x) 51611622) ||| ((h4h55_45 x) <<< 13467090)
private noncomputable def h4h56_47 (x : Nat) : Nat := (h4Crop (h4h55_47 x) 66879078) ||| ((h4h55_46 x) <<< 13072004)
private noncomputable def h4h56_48 (x : Nat) : Nat := (h4h55_48 x) ||| ((h4h55_47 x) <<< 12250183)
private noncomputable def h4h56_49 (x : Nat) : Nat := (h4Crop (h4h55_49 x) 86063332) ||| ((h4Crop (h4h55_48 x) 75127787) <<< 10935545)
private noncomputable def h4h56_50 (x : Nat) : Nat := (h4Crop (h4h55_50 x) 96638845) ||| ((h4h55_49 x) <<< 10474737)
private noncomputable def h4h56_51 (x : Nat) : Nat := (h4h55_51 x) ||| ((h4h55_50 x) <<< 7992556)
private noncomputable def h4h56_52 (x : Nat) : Nat := (h4h55_52 x) ||| ((h4h55_51 x) <<< 6353621)
private noncomputable def h4h56_53 (x : Nat) : Nat := (h4h55_53 x) ||| ((h4h55_52 x) <<< 4595787)
private noncomputable def h4h56_54 (x : Nat) : Nat := (h4h55_54 x) ||| ((h4h55_53 x) <<< 2713438)
private noncomputable def h4h56_55 (x : Nat) : Nat := x ||| ((h4h55_54 x) <<< 2057329)
private noncomputable def h4h57_45 (x : Nat) : Nat := (h4Crop (h4h56_45 x) 20933091) ||| ((h4h56_44 x) <<< 15674442)
private noncomputable def h4h57_46 (x : Nat) : Nat := (h4Crop (h4h56_46 x) 46881575) ||| ((h4h56_45 x) <<< 14915007)
private noncomputable def h4h57_47 (x : Nat) : Nat := (h4Crop (h4h56_47 x) 66131543) ||| ((h4h56_46 x) <<< 14519921)
private noncomputable def h4h57_48 (x : Nat) : Nat := (h4h56_48 x) ||| ((h4h56_47 x) <<< 13698100)
private noncomputable def h4h57_49 (x : Nat) : Nat := (h4h56_49 x) ||| ((h4Crop (h4h56_48 x) 73679870) <<< 12383462)
private noncomputable def h4h57_50 (x : Nat) : Nat := (h4h56_50 x) ||| ((h4Crop (h4h56_49 x) 84716191) <<< 11922654)
private noncomputable def h4h57_51 (x : Nat) : Nat := (h4Crop (h4h56_51 x) 105576261) ||| ((h4Crop (h4h56_50 x) 96135788) <<< 9440473)
private noncomputable def h4h57_52 (x : Nat) : Nat := (h4h56_52 x) ||| ((h4h56_51 x) <<< 7801538)
private noncomputable def h4h57_53 (x : Nat) : Nat := (h4h56_53 x) ||| ((h4h56_52 x) <<< 6043704)
private noncomputable def h4h57_54 (x : Nat) : Nat := (h4h56_54 x) ||| ((h4h56_53 x) <<< 4161355)
private noncomputable def h4h57_55 (x : Nat) : Nat := (h4h56_55 x) ||| ((h4h56_54 x) <<< 3505246)
private noncomputable def h4SnapH58 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 58 55 [(45,86348106),(46,125327072),(47,162339047),(48,193047592),(49,212128782),(50,236760139),(51,260055827),(52,288961613),(53,316295500),(54,316296043),(55,316296391)]) [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7872904,7113469,6718383,5896562,4581924,4121116,0,0,0,0,0]
private noncomputable def zh58_45 : Nat := h4SnapH58[45]?.getD 0
private noncomputable def h4h58_45 (x : Nat) : Nat := if x=1 then ((h4Crop zh51_45 7872904) ||| (zh58_45 <<< 7872904)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_45_spec : h4h58_45 1 = (h4Crop (h4h57_45 1) 8680158) := by decide +kernel
private theorem h4h58_45_at {x : Nat} (h : x=1) : h4h58_45 x = (h4Crop (h4h57_45 x) 8680158) := by
  subst x
  exact h4h58_45_spec
private noncomputable def zh58_46 : Nat := h4SnapH58[46]?.getD 0
private noncomputable def h4h58_46 (x : Nat) : Nat := if x=1 then ((h4Crop zh51_46 7113469) ||| (zh58_46 <<< 7113469)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_46_spec : h4h58_46 1 = (h4Crop (h4h57_46 1) 36595633) ||| ((h4h57_45 1) <<< 15662542) := by decide +kernel
private theorem h4h58_46_at {x : Nat} (h : x=1) : h4h58_46 x = (h4Crop (h4h57_46 x) 36595633) ||| ((h4h57_45 x) <<< 15662542) := by
  subst x
  exact h4h58_46_spec
private noncomputable def zh58_47 : Nat := h4SnapH58[47]?.getD 0
private noncomputable def h4h58_47 (x : Nat) : Nat := if x=1 then ((h4Crop zh51_47 6718383) ||| (zh58_47 <<< 6718383)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_47_spec : h4h58_47 1 = (h4Crop (h4h57_47 1) 62149031) ||| ((h4h57_46 1) <<< 15267456) := by decide +kernel
private theorem h4h58_47_at {x : Nat} (h : x=1) : h4h58_47 x = (h4Crop (h4h57_47 x) 62149031) ||| ((h4h57_46 x) <<< 15267456) := by
  subst x
  exact h4h58_47_spec
private noncomputable def zh58_48 : Nat := h4SnapH58[48]?.getD 0
private noncomputable def h4h58_48 (x : Nat) : Nat := if x=1 then ((h4Crop zh51_48 5896562) ||| (zh58_48 <<< 5896562)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_48_spec : h4h58_48 1 = (h4h57_48 1) ||| ((h4h57_47 1) <<< 14445635) := by decide +kernel
private theorem h4h58_48_at {x : Nat} (h : x=1) : h4h58_48 x = (h4h57_48 x) ||| ((h4h57_47 x) <<< 14445635) := by
  subst x
  exact h4h58_48_spec
private noncomputable def zh58_49 : Nat := h4SnapH58[49]?.getD 0
private noncomputable def h4h58_49 (x : Nat) : Nat := if x=1 then ((h4Crop zh51_49 4581924) ||| (zh58_49 <<< 4581924)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_49_spec : h4h58_49 1 = (h4h57_49 1) ||| ((h4Crop (h4h57_48 1) 72932335) <<< 13130997) := by decide +kernel
private theorem h4h58_49_at {x : Nat} (h : x=1) : h4h58_49 x = (h4h57_49 x) ||| ((h4Crop (h4h57_48 x) 72932335) <<< 13130997) := by
  subst x
  exact h4h58_49_spec
private noncomputable def zh58_50 : Nat := h4SnapH58[50]?.getD 0
private noncomputable def h4h58_50 (x : Nat) : Nat := if x=1 then ((h4Crop zh51_50 4121116) ||| (zh58_50 <<< 4121116)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_50_spec : h4h58_50 1 = (h4h57_50 1) ||| ((h4Crop (h4h57_49 1) 83968656) <<< 12670189) := by decide +kernel
private theorem h4h58_50_at {x : Nat} (h : x=1) : h4h58_50 x = (h4h57_50 x) ||| ((h4Crop (h4h57_49 x) 83968656) <<< 12670189) := by
  subst x
  exact h4h58_50_spec
private noncomputable def zh58_51 : Nat := h4SnapH58[51]?.getD 0
private noncomputable def h4h58_51 (x : Nat) : Nat := if x=1 then zh58_51 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_51_spec : h4h58_51 1 = (h4Crop (h4h57_51 1) 103396508) ||| ((h4Crop (h4h57_50 1) 93208500) <<< 10188008) := by decide +kernel
private theorem h4h58_51_at {x : Nat} (h : x=1) : h4h58_51 x = (h4Crop (h4h57_51 x) 103396508) ||| ((h4Crop (h4h57_50 x) 93208500) <<< 10188008) := by
  subst x
  exact h4h58_51_spec
private noncomputable def zh58_52 : Nat := h4SnapH58[52]?.getD 0
private noncomputable def h4h58_52 (x : Nat) : Nat := if x=1 then zh58_52 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_52_spec : h4h58_52 1 = (h4Crop (h4h57_52 1) 114125334) ||| ((h4h57_51 1) <<< 8549073) := by decide +kernel
private theorem h4h58_52_at {x : Nat} (h : x=1) : h4h58_52 x = (h4Crop (h4h57_52 x) 114125334) ||| ((h4h57_51 x) <<< 8549073) := by
  subst x
  exact h4h58_52_spec
private noncomputable def zh58_53 : Nat := h4SnapH58[53]?.getD 0
private noncomputable def h4h58_53 (x : Nat) : Nat := if x=1 then zh58_53 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_53_spec : h4h58_53 1 = (h4h57_53 1) ||| ((h4h57_52 1) <<< 6791239) := by decide +kernel
private theorem h4h58_53_at {x : Nat} (h : x=1) : h4h58_53 x = (h4h57_53 x) ||| ((h4h57_52 x) <<< 6791239) := by
  subst x
  exact h4h58_53_spec
private noncomputable def zh58_54 : Nat := h4SnapH58[54]?.getD 0
private noncomputable def h4h58_54 (x : Nat) : Nat := if x=1 then zh58_54 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_54_spec : h4h58_54 1 = (h4h57_54 1) ||| ((h4h57_53 1) <<< 4908890) := by decide +kernel
private theorem h4h58_54_at {x : Nat} (h : x=1) : h4h58_54 x = (h4h57_54 x) ||| ((h4h57_53 x) <<< 4908890) := by
  subst x
  exact h4h58_54_spec
private noncomputable def zh58_55 : Nat := h4SnapH58[55]?.getD 0
private noncomputable def h4h58_55 (x : Nat) : Nat := if x=1 then zh58_55 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h58_55_spec : h4h58_55 1 = (h4h57_55 1) ||| ((h4h57_54 1) <<< 4252781) := by decide +kernel
private theorem h4h58_55_at {x : Nat} (h : x=1) : h4h58_55 x = (h4h57_55 x) ||| ((h4h57_54 x) <<< 4252781) := by
  subst x
  exact h4h58_55_spec
private noncomputable def h4h59_46 (x : Nat) : Nat := (h4Crop (h4h58_46 x) 28325212) ||| ((h4h58_45 x) <<< 19645054)
private noncomputable def h4h59_47 (x : Nat) : Nat := (h4Crop (h4h58_47 x) 55845601) ||| ((h4h58_46 x) <<< 19249968)
private noncomputable def h4h59_48 (x : Nat) : Nat := (h4h58_48 x) ||| ((h4h58_47 x) <<< 18428147)
private noncomputable def h4h59_49 (x : Nat) : Nat := (h4h58_49 x) ||| ((h4Crop (h4h58_48 x) 68949823) <<< 17113509)
private noncomputable def h4h59_50 (x : Nat) : Nat := (h4h58_50 x) ||| ((h4Crop (h4h58_49 x) 79986144) <<< 16652701)
private noncomputable def h4h59_51 (x : Nat) : Nat := (h4h58_51 x) ||| ((h4Crop (h4h58_50 x) 89225988) <<< 14170520)
private noncomputable def h4h59_52 (x : Nat) : Nat := (h4Crop (h4h58_52 x) 110226304) ||| ((h4Crop (h4h58_51 x) 97694719) <<< 12531585)
private noncomputable def h4h59_53 (x : Nat) : Nat := (h4h58_53 x) ||| ((h4h58_52 x) <<< 10773751)
private noncomputable def h4h59_54 (x : Nat) : Nat := (h4h58_54 x) ||| ((h4h58_53 x) <<< 8891402)
private noncomputable def h4h59_55 (x : Nat) : Nat := (h4h58_55 x) ||| ((h4h58_54 x) <<< 8235293)
private noncomputable def h4h60_46 (x : Nat) : Nat := (h4Crop (h4h59_46 x) 25345833)
private noncomputable def h4h60_47 (x : Nat) : Nat := (h4Crop (h4h59_47 x) 53878610) ||| ((h4h59_46 x) <<< 25553398)
private noncomputable def h4h60_48 (x : Nat) : Nat := (h4h59_48 x) ||| ((h4h59_47 x) <<< 24731577)
private noncomputable def h4h60_49 (x : Nat) : Nat := (h4h59_49 x) ||| ((h4Crop (h4h59_48 x) 62646393) <<< 23416939)
private noncomputable def h4h60_50 (x : Nat) : Nat := (h4h59_50 x) ||| ((h4Crop (h4h59_49 x) 73682714) <<< 22956131)
private noncomputable def h4h60_51 (x : Nat) : Nat := (h4h59_51 x) ||| ((h4Crop (h4h59_50 x) 82922558) <<< 20473950)
private noncomputable def h4h60_52 (x : Nat) : Nat := (h4h59_52 x) ||| ((h4Crop (h4h59_51 x) 91391289) <<< 18835015)
private noncomputable def h4h60_53 (x : Nat) : Nat := (h4h59_53 x) ||| ((h4Crop (h4h59_52 x) 107821904) <<< 17077181)
private noncomputable def h4h60_54 (x : Nat) : Nat := (h4h59_54 x) ||| ((h4Crop (h4h59_53 x) 117810455) <<< 15194832)
private noncomputable def h4h60_55 (x : Nat) : Nat := (h4h59_55 x) ||| ((h4h59_54 x) <<< 14538723)
private noncomputable def h4h61_46 (x : Nat) : Nat := (h4Crop (h4h60_46 x) 22249636)
private noncomputable def h4h61_47 (x : Nat) : Nat := (h4Crop (h4h60_47 x) 52866222) ||| ((h4h60_46 x) <<< 27520389)
private noncomputable def h4h61_48 (x : Nat) : Nat := (h4h60_48 x) ||| ((h4h60_47 x) <<< 26698568)
private noncomputable def h4h61_49 (x : Nat) : Nat := (h4h60_49 x) ||| ((h4Crop (h4h60_48 x) 60679402) <<< 25383930)
private noncomputable def h4h61_50 (x : Nat) : Nat := (h4h60_50 x) ||| ((h4Crop (h4h60_49 x) 71715723) <<< 24923122)
private noncomputable def h4h61_51 (x : Nat) : Nat := (h4h60_51 x) ||| ((h4Crop (h4h60_50 x) 80955567) <<< 22440941)
private noncomputable def h4h61_52 (x : Nat) : Nat := (h4h60_52 x) ||| ((h4Crop (h4h60_51 x) 89424298) <<< 20802006)
private noncomputable def h4h61_53 (x : Nat) : Nat := (h4h60_53 x) ||| ((h4Crop (h4h60_52 x) 105854913) <<< 19044172)
private noncomputable def h4h61_54 (x : Nat) : Nat := (h4h60_54 x) ||| ((h4Crop (h4h60_53 x) 115843464) <<< 17161823)
private noncomputable def h4h61_55 (x : Nat) : Nat := (h4h60_55 x) ||| ((h4Crop (h4h60_54 x) 132851580) <<< 16505714)
private noncomputable def h4h62_46 (x : Nat) : Nat := (h4Crop (h4h61_46 x) 12225937)
private noncomputable def h4h62_47 (x : Nat) : Nat := (h4Crop (h4h61_47 x) 50782413) ||| ((h4h61_46 x) <<< 28532777)
private noncomputable def h4h62_48 (x : Nat) : Nat := (h4h61_48 x) ||| ((h4h61_47 x) <<< 27710956)
private noncomputable def h4h62_49 (x : Nat) : Nat := (h4h61_49 x) ||| ((h4Crop (h4h61_48 x) 59667014) <<< 26396318)
private noncomputable def h4h62_50 (x : Nat) : Nat := (h4h61_50 x) ||| ((h4Crop (h4h61_49 x) 70703335) <<< 25935510)
private noncomputable def h4h62_51 (x : Nat) : Nat := (h4h61_51 x) ||| ((h4Crop (h4h61_50 x) 79943179) <<< 23453329)
private noncomputable def h4h62_52 (x : Nat) : Nat := (h4h61_52 x) ||| ((h4Crop (h4h61_51 x) 88411910) <<< 21814394)
private noncomputable def h4h62_53 (x : Nat) : Nat := (h4h61_53 x) ||| ((h4Crop (h4h61_52 x) 104842525) <<< 20056560)
private noncomputable def h4h62_54 (x : Nat) : Nat := (h4h61_54 x) ||| ((h4Crop (h4h61_53 x) 114831076) <<< 18174211)
private noncomputable def h4h62_55 (x : Nat) : Nat := (h4h61_55 x) ||| ((h4Crop (h4h61_54 x) 131839192) <<< 17518102)
private noncomputable def h4h63_46 (x : Nat) : Nat := (h4Crop (h4h62_46 x) 559776)
private noncomputable def h4h63_47 (x : Nat) : Nat := (h4Crop (h4h62_47 x) 42842523) ||| ((h4h62_46 x) <<< 30616586)
private noncomputable def h4h63_48 (x : Nat) : Nat := (h4h62_48 x) ||| ((h4h62_47 x) <<< 29794765)
private noncomputable def h4h63_49 (x : Nat) : Nat := (h4h62_49 x) ||| ((h4Crop (h4h62_48 x) 57583205) <<< 28480127)
private noncomputable def h4h63_50 (x : Nat) : Nat := (h4h62_50 x) ||| ((h4Crop (h4h62_49 x) 68619526) <<< 28019319)
private noncomputable def h4h63_51 (x : Nat) : Nat := (h4h62_51 x) ||| ((h4Crop (h4h62_50 x) 77859370) <<< 25537138)
private noncomputable def h4h63_52 (x : Nat) : Nat := (h4h62_52 x) ||| ((h4Crop (h4h62_51 x) 86328101) <<< 23898203)
private noncomputable def h4h63_53 (x : Nat) : Nat := (h4h62_53 x) ||| ((h4Crop (h4h62_52 x) 102758716) <<< 22140369)
private noncomputable def h4h63_54 (x : Nat) : Nat := (h4h62_54 x) ||| ((h4Crop (h4h62_53 x) 112747267) <<< 20258020)
private noncomputable def h4h63_55 (x : Nat) : Nat := (h4h62_55 x) ||| ((h4Crop (h4h62_54 x) 129755383) <<< 19601911)
private noncomputable def h4SnapH64 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 64 55 [(47,139306268),(48,193047592),(49,212128782),(50,236760139),(51,260055827),(52,285062583),(53,319670158),(54,349593503),(55,388418762)]) [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19249968,18428147,17113509,16652701,14170520,12531585,10773751,8891402,8235293]
private noncomputable def zh64_47 : Nat := h4SnapH64[47]?.getD 0
private noncomputable def h4h64_47 (x : Nat) : Nat := if x=1 then (((h4Crop zh51_47 6718383) ||| ((h4Crop zh58_47 12531585) <<< 6718383)) ||| (zh64_47 <<< 19249968)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_47_spec : h4h64_47 1 = (h4Crop (h4h63_47 1) 39116252) ||| ((h4h63_46 1) <<< 38556476) := by decide +kernel
private theorem h4h64_47_at {x : Nat} (h : x=1) : h4h64_47 x = (h4Crop (h4h63_47 x) 39116252) ||| ((h4h63_46 x) <<< 38556476) := by
  subst x
  exact h4h64_47_spec
private noncomputable def zh64_48 : Nat := h4SnapH64[48]?.getD 0
private noncomputable def h4h64_48 (x : Nat) : Nat := if x=1 then (((h4Crop zh51_48 5896562) ||| ((h4Crop zh58_48 12531585) <<< 5896562)) ||| (zh64_48 <<< 18428147)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_48_spec : h4h64_48 1 = (h4h63_48 1) ||| ((h4h63_47 1) <<< 37734655) := by decide +kernel
private theorem h4h64_48_at {x : Nat} (h : x=1) : h4h64_48 x = (h4h63_48 x) ||| ((h4h63_47 x) <<< 37734655) := by
  subst x
  exact h4h64_48_spec
private noncomputable def zh64_49 : Nat := h4SnapH64[49]?.getD 0
private noncomputable def h4h64_49 (x : Nat) : Nat := if x=1 then (((h4Crop zh51_49 4581924) ||| ((h4Crop zh58_49 12531585) <<< 4581924)) ||| (zh64_49 <<< 17113509)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_49_spec : h4h64_49 1 = (h4h63_49 1) ||| ((h4Crop (h4h63_48 1) 49643315) <<< 36420017) := by decide +kernel
private theorem h4h64_49_at {x : Nat} (h : x=1) : h4h64_49 x = (h4h63_49 x) ||| ((h4Crop (h4h63_48 x) 49643315) <<< 36420017) := by
  subst x
  exact h4h64_49_spec
private noncomputable def zh64_50 : Nat := h4SnapH64[50]?.getD 0
private noncomputable def h4h64_50 (x : Nat) : Nat := if x=1 then (((h4Crop zh51_50 4121116) ||| ((h4Crop zh58_50 12531585) <<< 4121116)) ||| (zh64_50 <<< 16652701)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_50_spec : h4h64_50 1 = (h4h63_50 1) ||| ((h4Crop (h4h63_49 1) 60679636) <<< 35959209) := by decide +kernel
private theorem h4h64_50_at {x : Nat} (h : x=1) : h4h64_50 x = (h4h63_50 x) ||| ((h4Crop (h4h63_49 x) 60679636) <<< 35959209) := by
  subst x
  exact h4h64_50_spec
private noncomputable def zh64_51 : Nat := h4SnapH64[51]?.getD 0
private noncomputable def h4h64_51 (x : Nat) : Nat := if x=1 then ((h4Crop zh58_51 14170520) ||| (zh64_51 <<< 14170520)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_51_spec : h4h64_51 1 = (h4h63_51 1) ||| ((h4Crop (h4h63_50 1) 69919480) <<< 33477028) := by decide +kernel
private theorem h4h64_51_at {x : Nat} (h : x=1) : h4h64_51 x = (h4h63_51 x) ||| ((h4Crop (h4h63_50 x) 69919480) <<< 33477028) := by
  subst x
  exact h4h64_51_spec
private noncomputable def zh64_52 : Nat := h4SnapH64[52]?.getD 0
private noncomputable def h4h64_52 (x : Nat) : Nat := if x=1 then ((h4Crop zh58_52 12531585) ||| (zh64_52 <<< 12531585)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_52_spec : h4h64_52 1 = (h4h63_52 1) ||| ((h4Crop (h4h63_51 1) 78388211) <<< 31838093) := by decide +kernel
private theorem h4h64_52_at {x : Nat} (h : x=1) : h4h64_52 x = (h4h63_52 x) ||| ((h4Crop (h4h63_51 x) 78388211) <<< 31838093) := by
  subst x
  exact h4h64_52_spec
private noncomputable def zh64_53 : Nat := h4SnapH64[53]?.getD 0
private noncomputable def h4h64_53 (x : Nat) : Nat := if x=1 then ((h4Crop zh58_53 10773751) ||| (zh64_53 <<< 10773751)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_53_spec : h4h64_53 1 = (h4h63_53 1) ||| ((h4Crop (h4h63_52 1) 94818826) <<< 30080259) := by decide +kernel
private theorem h4h64_53_at {x : Nat} (h : x=1) : h4h64_53 x = (h4h63_53 x) ||| ((h4Crop (h4h63_52 x) 94818826) <<< 30080259) := by
  subst x
  exact h4h64_53_spec
private noncomputable def zh64_54 : Nat := h4SnapH64[54]?.getD 0
private noncomputable def h4h64_54 (x : Nat) : Nat := if x=1 then ((h4Crop zh58_54 8891402) ||| (zh64_54 <<< 8891402)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_54_spec : h4h64_54 1 = (h4h63_54 1) ||| ((h4Crop (h4h63_53 1) 104807377) <<< 28197910) := by decide +kernel
private theorem h4h64_54_at {x : Nat} (h : x=1) : h4h64_54 x = (h4h63_54 x) ||| ((h4Crop (h4h63_53 x) 104807377) <<< 28197910) := by
  subst x
  exact h4h64_54_spec
private noncomputable def zh64_55 : Nat := h4SnapH64[55]?.getD 0
private noncomputable def h4h64_55 (x : Nat) : Nat := if x=1 then ((h4Crop zh58_55 8235293) ||| (zh64_55 <<< 8235293)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h64_55_spec : h4h64_55 1 = (h4h63_55 1) ||| ((h4Crop (h4h63_54 1) 121815493) <<< 27541801) := by decide +kernel
private theorem h4h64_55_at {x : Nat} (h : x=1) : h4h64_55 x = (h4h63_55 x) ||| ((h4Crop (h4h63_54 x) 121815493) <<< 27541801) := by
  subst x
  exact h4h64_55_spec
private noncomputable def h4h65_47 (x : Nat) : Nat := (h4Crop (h4h64_47 x) 32447879)
private noncomputable def h4h65_48 (x : Nat) : Nat := (h4h64_48 x) ||| ((h4h64_47 x) <<< 41460926)
private noncomputable def h4h65_49 (x : Nat) : Nat := (h4h64_49 x) ||| ((h4Crop (h4h64_48 x) 45917044) <<< 40146288)
private noncomputable def h4h65_50 (x : Nat) : Nat := (h4h64_50 x) ||| ((h4Crop (h4h64_49 x) 56953365) <<< 39685480)
private noncomputable def h4h65_51 (x : Nat) : Nat := (h4h64_51 x) ||| ((h4Crop (h4h64_50 x) 66193209) <<< 37203299)
private noncomputable def h4h65_52 (x : Nat) : Nat := (h4h64_52 x) ||| ((h4Crop (h4h64_51 x) 74661940) <<< 35564364)
private noncomputable def h4h65_53 (x : Nat) : Nat := (h4h64_53 x) ||| ((h4Crop (h4h64_52 x) 91092555) <<< 33806530)
private noncomputable def h4h65_54 (x : Nat) : Nat := (h4h64_54 x) ||| ((h4Crop (h4h64_53 x) 101081106) <<< 31924181)
private noncomputable def h4h65_55 (x : Nat) : Nat := (h4h64_55 x) ||| ((h4Crop (h4h64_54 x) 118089222) <<< 31268072)
private noncomputable def h4h66_47 (x : Nat) : Nat := (h4Crop (h4h65_47 x) 31043061)
private noncomputable def h4h66_48 (x : Nat) : Nat := (h4h65_48 x) ||| ((h4h65_47 x) <<< 48129299)
private noncomputable def h4h66_49 (x : Nat) : Nat := (h4h65_49 x) ||| ((h4Crop (h4h65_48 x) 39248671) <<< 46814661)
private noncomputable def h4h66_50 (x : Nat) : Nat := (h4h65_50 x) ||| ((h4Crop (h4h65_49 x) 50284992) <<< 46353853)
private noncomputable def h4h66_51 (x : Nat) : Nat := (h4h65_51 x) ||| ((h4Crop (h4h65_50 x) 59524836) <<< 43871672)
private noncomputable def h4h66_52 (x : Nat) : Nat := (h4h65_52 x) ||| ((h4Crop (h4h65_51 x) 67993567) <<< 42232737)
private noncomputable def h4h66_53 (x : Nat) : Nat := (h4h65_53 x) ||| ((h4Crop (h4h65_52 x) 84424182) <<< 40474903)
private noncomputable def h4h66_54 (x : Nat) : Nat := (h4h65_54 x) ||| ((h4Crop (h4h65_53 x) 94412733) <<< 38592554)
private noncomputable def h4h66_55 (x : Nat) : Nat := (h4h65_55 x) ||| ((h4Crop (h4h65_54 x) 111420849) <<< 37936445)
private noncomputable def h4h67_47 (x : Nat) : Nat := (h4Crop (h4h66_47 x) 28160064)
private noncomputable def h4h67_48 (x : Nat) : Nat := (h4h66_48 x) ||| ((h4h66_47 x) <<< 49534117)
private noncomputable def h4h67_49 (x : Nat) : Nat := (h4h66_49 x) ||| ((h4Crop (h4h66_48 x) 37843853) <<< 48219479)
private noncomputable def h4h67_50 (x : Nat) : Nat := (h4h66_50 x) ||| ((h4Crop (h4h66_49 x) 48880174) <<< 47758671)
private noncomputable def h4h67_51 (x : Nat) : Nat := (h4h66_51 x) ||| ((h4Crop (h4h66_50 x) 58120018) <<< 45276490)
private noncomputable def h4h67_52 (x : Nat) : Nat := (h4h66_52 x) ||| ((h4Crop (h4h66_51 x) 66588749) <<< 43637555)
private noncomputable def h4h67_53 (x : Nat) : Nat := (h4h66_53 x) ||| ((h4Crop (h4h66_52 x) 83019364) <<< 41879721)
private noncomputable def h4h67_54 (x : Nat) : Nat := (h4h66_54 x) ||| ((h4Crop (h4h66_53 x) 93007915) <<< 39997372)
private noncomputable def h4h67_55 (x : Nat) : Nat := (h4h66_55 x) ||| ((h4Crop (h4h66_54 x) 110016031) <<< 39341263)
private noncomputable def h4h68_47 (x : Nat) : Nat := (h4Crop (h4h67_47 x) 23647942)
private noncomputable def h4h68_48 (x : Nat) : Nat := (h4h67_48 x) ||| ((h4h67_47 x) <<< 52417114)
private noncomputable def h4h68_49 (x : Nat) : Nat := (h4h67_49 x) ||| ((h4Crop (h4h67_48 x) 34960856) <<< 51102476)
private noncomputable def h4h68_50 (x : Nat) : Nat := (h4h67_50 x) ||| ((h4Crop (h4h67_49 x) 45997177) <<< 50641668)
private noncomputable def h4h68_51 (x : Nat) : Nat := (h4h67_51 x) ||| ((h4Crop (h4h67_50 x) 55237021) <<< 48159487)
private noncomputable def h4h68_52 (x : Nat) : Nat := (h4h67_52 x) ||| ((h4Crop (h4h67_51 x) 63705752) <<< 46520552)
private noncomputable def h4h68_53 (x : Nat) : Nat := (h4h67_53 x) ||| ((h4Crop (h4h67_52 x) 80136367) <<< 44762718)
private noncomputable def h4h68_54 (x : Nat) : Nat := (h4h67_54 x) ||| ((h4Crop (h4h67_53 x) 90124918) <<< 42880369)
private noncomputable def h4h68_55 (x : Nat) : Nat := (h4h67_55 x) ||| ((h4Crop (h4h67_54 x) 107133034) <<< 42224260)
private noncomputable def h4h69_47 (x : Nat) : Nat := (h4Crop (h4h68_47 x) 17269548)
private noncomputable def h4h69_48 (x : Nat) : Nat := (h4h68_48 x) ||| ((h4h68_47 x) <<< 56929236)
private noncomputable def h4h69_49 (x : Nat) : Nat := (h4h68_49 x) ||| ((h4Crop (h4h68_48 x) 30448734) <<< 55614598)
private noncomputable def h4h69_50 (x : Nat) : Nat := (h4h68_50 x) ||| ((h4Crop (h4h68_49 x) 41485055) <<< 55153790)
private noncomputable def h4h69_51 (x : Nat) : Nat := (h4h68_51 x) ||| ((h4Crop (h4h68_50 x) 50724899) <<< 52671609)
private noncomputable def h4h69_52 (x : Nat) : Nat := (h4h68_52 x) ||| ((h4Crop (h4h68_51 x) 59193630) <<< 51032674)
private noncomputable def h4h69_53 (x : Nat) : Nat := (h4h68_53 x) ||| ((h4Crop (h4h68_52 x) 75624245) <<< 49274840)
private noncomputable def h4h69_54 (x : Nat) : Nat := (h4h68_54 x) ||| ((h4Crop (h4h68_53 x) 85612796) <<< 47392491)
private noncomputable def h4h69_55 (x : Nat) : Nat := (h4h68_55 x) ||| ((h4Crop (h4h68_54 x) 102620912) <<< 46736382)
private noncomputable def h4h70_47 (x : Nat) : Nat := (h4Crop (h4h69_47 x) 12203915)
private noncomputable def h4h70_48 (x : Nat) : Nat := (h4h69_48 x) ||| ((h4h69_47 x) <<< 63307630)
private noncomputable def h4h70_49 (x : Nat) : Nat := (h4h69_49 x) ||| ((h4Crop (h4h69_48 x) 24070340) <<< 61992992)
private noncomputable def h4h70_50 (x : Nat) : Nat := (h4h69_50 x) ||| ((h4Crop (h4h69_49 x) 35106661) <<< 61532184)
private noncomputable def h4h70_51 (x : Nat) : Nat := (h4h69_51 x) ||| ((h4Crop (h4h69_50 x) 44346505) <<< 59050003)
private noncomputable def h4h70_52 (x : Nat) : Nat := (h4h69_52 x) ||| ((h4Crop (h4h69_51 x) 52815236) <<< 57411068)
private noncomputable def h4h70_53 (x : Nat) : Nat := (h4h69_53 x) ||| ((h4Crop (h4h69_52 x) 69245851) <<< 55653234)
private noncomputable def h4h70_54 (x : Nat) : Nat := (h4h69_54 x) ||| ((h4Crop (h4h69_53 x) 79234402) <<< 53770885)
private noncomputable def h4h70_55 (x : Nat) : Nat := (h4h69_55 x) ||| ((h4Crop (h4h69_54 x) 96242518) <<< 53114776)
private noncomputable def h4SnapH71 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 71 55 [(47,107077855),(48,193047592),(49,212128782),(50,236760139),(51,260055827),(52,285062583),(53,319670158),(54,349593503),(55,388418762)]) [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6887839,41460926,40146288,39685480,37203299,35564364,33806530,31924181,31268072]
private noncomputable def h4h71_47 (x : Nat) : Nat := if x=1 then ((h4Crop zh51_47 6718383) ||| ((h4Crop zh58_47 169456) <<< 6718383)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_47_spec : h4h71_47 1 = (h4Crop (h4h70_47 1) 6887839) := by decide +kernel
private theorem h4h71_47_at {x : Nat} (h : x=1) : h4h71_47 x = (h4Crop (h4h70_47 x) 6887839) := by
  subst x
  exact h4h71_47_spec
private noncomputable def zh71_48 : Nat := h4SnapH71[48]?.getD 0
private noncomputable def h4h71_48 (x : Nat) : Nat := if x=1 then ((((h4Crop zh51_48 5896562) ||| ((h4Crop zh58_48 12531585) <<< 5896562)) ||| ((h4Crop zh64_48 23032779) <<< 18428147)) ||| (zh71_48 <<< 41460926)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_48_spec : h4h71_48 1 = (h4h70_48 1) ||| ((h4h70_47 1) <<< 68373263) := by decide +kernel
private theorem h4h71_48_at {x : Nat} (h : x=1) : h4h71_48 x = (h4h70_48 x) ||| ((h4h70_47 x) <<< 68373263) := by
  subst x
  exact h4h71_48_spec
private noncomputable def zh71_49 : Nat := h4SnapH71[49]?.getD 0
private noncomputable def h4h71_49 (x : Nat) : Nat := if x=1 then ((((h4Crop zh51_49 4581924) ||| ((h4Crop zh58_49 12531585) <<< 4581924)) ||| ((h4Crop zh64_49 23032779) <<< 17113509)) ||| (zh71_49 <<< 40146288)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_49_spec : h4h71_49 1 = (h4h70_49 1) ||| ((h4Crop (h4h70_48 1) 19004707) <<< 67058625) := by decide +kernel
private theorem h4h71_49_at {x : Nat} (h : x=1) : h4h71_49 x = (h4h70_49 x) ||| ((h4Crop (h4h70_48 x) 19004707) <<< 67058625) := by
  subst x
  exact h4h71_49_spec
private noncomputable def zh71_50 : Nat := h4SnapH71[50]?.getD 0
private noncomputable def h4h71_50 (x : Nat) : Nat := if x=1 then ((((h4Crop zh51_50 4121116) ||| ((h4Crop zh58_50 12531585) <<< 4121116)) ||| ((h4Crop zh64_50 23032779) <<< 16652701)) ||| (zh71_50 <<< 39685480)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_50_spec : h4h71_50 1 = (h4h70_50 1) ||| ((h4Crop (h4h70_49 1) 30041028) <<< 66597817) := by decide +kernel
private theorem h4h71_50_at {x : Nat} (h : x=1) : h4h71_50 x = (h4h70_50 x) ||| ((h4Crop (h4h70_49 x) 30041028) <<< 66597817) := by
  subst x
  exact h4h71_50_spec
private noncomputable def zh71_51 : Nat := h4SnapH71[51]?.getD 0
private noncomputable def h4h71_51 (x : Nat) : Nat := if x=1 then (((h4Crop zh58_51 14170520) ||| ((h4Crop zh64_51 23032779) <<< 14170520)) ||| (zh71_51 <<< 37203299)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_51_spec : h4h71_51 1 = (h4h70_51 1) ||| ((h4Crop (h4h70_50 1) 39280872) <<< 64115636) := by decide +kernel
private theorem h4h71_51_at {x : Nat} (h : x=1) : h4h71_51 x = (h4h70_51 x) ||| ((h4Crop (h4h70_50 x) 39280872) <<< 64115636) := by
  subst x
  exact h4h71_51_spec
private noncomputable def zh71_52 : Nat := h4SnapH71[52]?.getD 0
private noncomputable def h4h71_52 (x : Nat) : Nat := if x=1 then (((h4Crop zh58_52 12531585) ||| ((h4Crop zh64_52 23032779) <<< 12531585)) ||| (zh71_52 <<< 35564364)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_52_spec : h4h71_52 1 = (h4h70_52 1) ||| ((h4Crop (h4h70_51 1) 47749603) <<< 62476701) := by decide +kernel
private theorem h4h71_52_at {x : Nat} (h : x=1) : h4h71_52 x = (h4h70_52 x) ||| ((h4Crop (h4h70_51 x) 47749603) <<< 62476701) := by
  subst x
  exact h4h71_52_spec
private noncomputable def zh71_53 : Nat := h4SnapH71[53]?.getD 0
private noncomputable def h4h71_53 (x : Nat) : Nat := if x=1 then (((h4Crop zh58_53 10773751) ||| ((h4Crop zh64_53 23032779) <<< 10773751)) ||| (zh71_53 <<< 33806530)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_53_spec : h4h71_53 1 = (h4h70_53 1) ||| ((h4Crop (h4h70_52 1) 64180218) <<< 60718867) := by decide +kernel
private theorem h4h71_53_at {x : Nat} (h : x=1) : h4h71_53 x = (h4h70_53 x) ||| ((h4Crop (h4h70_52 x) 64180218) <<< 60718867) := by
  subst x
  exact h4h71_53_spec
private noncomputable def zh71_54 : Nat := h4SnapH71[54]?.getD 0
private noncomputable def h4h71_54 (x : Nat) : Nat := if x=1 then (((h4Crop zh58_54 8891402) ||| ((h4Crop zh64_54 23032779) <<< 8891402)) ||| (zh71_54 <<< 31924181)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_54_spec : h4h71_54 1 = (h4h70_54 1) ||| ((h4Crop (h4h70_53 1) 74168769) <<< 58836518) := by decide +kernel
private theorem h4h71_54_at {x : Nat} (h : x=1) : h4h71_54 x = (h4h70_54 x) ||| ((h4Crop (h4h70_53 x) 74168769) <<< 58836518) := by
  subst x
  exact h4h71_54_spec
private noncomputable def zh71_55 : Nat := h4SnapH71[55]?.getD 0
private noncomputable def h4h71_55 (x : Nat) : Nat := if x=1 then (((h4Crop zh58_55 8235293) ||| ((h4Crop zh64_55 23032779) <<< 8235293)) ||| (zh71_55 <<< 31268072)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h71_55_spec : h4h71_55 1 = (h4h70_55 1) ||| ((h4Crop (h4h70_54 1) 91176885) <<< 58180409) := by decide +kernel
private theorem h4h71_55_at {x : Nat} (h : x=1) : h4h71_55 x = (h4h70_55 x) ||| ((h4Crop (h4h70_54 x) 91176885) <<< 58180409) := by
  subst x
  exact h4h71_55_spec
private noncomputable def h4h72_47 (x : Nat) : Nat := (h4Crop (h4h71_47 x) 3200648)
private noncomputable def h4h72_48 (x : Nat) : Nat := (h4h71_48 x) ||| ((h4h71_47 x) <<< 73689339)
private noncomputable def h4h72_49 (x : Nat) : Nat := (h4h71_49 x) ||| ((h4Crop (h4h71_48 x) 13688631) <<< 72374701)
private noncomputable def h4h72_50 (x : Nat) : Nat := (h4h71_50 x) ||| ((h4Crop (h4h71_49 x) 24724952) <<< 71913893)
private noncomputable def h4h72_51 (x : Nat) : Nat := (h4h71_51 x) ||| ((h4Crop (h4h71_50 x) 33964796) <<< 69431712)
private noncomputable def h4h72_52 (x : Nat) : Nat := (h4h71_52 x) ||| ((h4Crop (h4h71_51 x) 42433527) <<< 67792777)
private noncomputable def h4h72_53 (x : Nat) : Nat := (h4h71_53 x) ||| ((h4Crop (h4h71_52 x) 58864142) <<< 66034943)
private noncomputable def h4h72_54 (x : Nat) : Nat := (h4h71_54 x) ||| ((h4Crop (h4h71_53 x) 68852693) <<< 64152594)
private noncomputable def h4h72_55 (x : Nat) : Nat := (h4h71_55 x) ||| ((h4Crop (h4h71_54 x) 85860809) <<< 63496485)
private noncomputable def h4SnapH78 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 78 55 [(48,193047592),(49,212128782),(50,236760139),(51,260055827),(52,285062583),(53,319670158),(54,349593503),(55,388418762)]) [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73689339,72374701,71913893,69431712,67792777,66034943,64152594,63496485]
private noncomputable def zh73_48 : Nat := h4SnapH78[48]?.getD 0
private noncomputable def h4h73_48 (x : Nat) : Nat := if x=1 then ((((h4Crop zh51_48 5896562) ||| ((h4Crop zh58_48 12531585) <<< 5896562)) ||| ((h4Crop zh64_48 23032779) <<< 18428147)) ||| (((h4Crop zh71_48 32228413) ||| (zh73_48 <<< 32228413)) <<< 41460926)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h73_48_spec : h4h73_48 1 = (h4h72_48 1) ||| ((h4h72_47 1) <<< 77376530) := by decide +kernel
private theorem h4h73_48_at {x : Nat} (h : x=1) : h4h73_48 x = (h4h72_48 x) ||| ((h4h72_47 x) <<< 77376530) := by
  subst x
  exact h4h73_48_spec
private noncomputable def h4h73_49 (x : Nat) : Nat := (h4h72_49 x) ||| ((h4Crop (h4h72_48 x) 10001440) <<< 76061892)
private noncomputable def h4h73_50 (x : Nat) : Nat := (h4h72_50 x) ||| ((h4Crop (h4h72_49 x) 21037761) <<< 75601084)
private noncomputable def h4h73_51 (x : Nat) : Nat := (h4h72_51 x) ||| ((h4Crop (h4h72_50 x) 30277605) <<< 73118903)
private noncomputable def h4h73_52 (x : Nat) : Nat := (h4h72_52 x) ||| ((h4Crop (h4h72_51 x) 38746336) <<< 71479968)
private noncomputable def h4h73_53 (x : Nat) : Nat := (h4h72_53 x) ||| ((h4Crop (h4h72_52 x) 55176951) <<< 69722134)
private noncomputable def h4h73_54 (x : Nat) : Nat := (h4h72_54 x) ||| ((h4Crop (h4h72_53 x) 65165502) <<< 67839785)
private noncomputable def h4h73_55 (x : Nat) : Nat := (h4h72_55 x) ||| ((h4Crop (h4h72_54 x) 82173618) <<< 67183676)
private noncomputable def zh74_49 : Nat := h4SnapH78[49]?.getD 0
private noncomputable def h4h74_49 (x : Nat) : Nat := if x=1 then ((((h4Crop zh51_49 4581924) ||| ((h4Crop zh58_49 12531585) <<< 4581924)) ||| ((h4Crop zh64_49 23032779) <<< 17113509)) ||| (((h4Crop zh71_49 32228413) ||| (zh74_49 <<< 32228413)) <<< 40146288)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h74_49_spec : h4h74_49 1 = (h4h73_49 1) ||| ((h4Crop (h4h73_48 1) 4249847) <<< 81813485) := by decide +kernel
private theorem h4h74_49_at {x : Nat} (h : x=1) : h4h74_49 x = (h4h73_49 x) ||| ((h4Crop (h4h73_48 x) 4249847) <<< 81813485) := by
  subst x
  exact h4h74_49_spec
private noncomputable def h4h74_50 (x : Nat) : Nat := (h4h73_50 x) ||| ((h4Crop (h4h73_49 x) 15286168) <<< 81352677)
private noncomputable def h4h74_51 (x : Nat) : Nat := (h4h73_51 x) ||| ((h4Crop (h4h73_50 x) 24526012) <<< 78870496)
private noncomputable def h4h74_52 (x : Nat) : Nat := (h4h73_52 x) ||| ((h4Crop (h4h73_51 x) 32994743) <<< 77231561)
private noncomputable def h4h74_53 (x : Nat) : Nat := (h4h73_53 x) ||| ((h4Crop (h4h73_52 x) 49425358) <<< 75473727)
private noncomputable def h4h74_54 (x : Nat) : Nat := (h4h73_54 x) ||| ((h4Crop (h4h73_53 x) 59413909) <<< 73591378)
private noncomputable def h4h74_55 (x : Nat) : Nat := (h4h73_55 x) ||| ((h4Crop (h4h73_54 x) 76422025) <<< 72935269)
private noncomputable def h4h75_50 (x : Nat) : Nat := (h4h74_50 x) ||| ((h4Crop (h4h74_49 x) 7192202) <<< 89446643)
private noncomputable def h4h75_51 (x : Nat) : Nat := (h4h74_51 x) ||| ((h4Crop (h4h74_50 x) 16432046) <<< 86964462)
private noncomputable def h4h75_52 (x : Nat) : Nat := (h4h74_52 x) ||| ((h4Crop (h4h74_51 x) 24900777) <<< 85325527)
private noncomputable def h4h75_53 (x : Nat) : Nat := (h4h74_53 x) ||| ((h4Crop (h4h74_52 x) 41331392) <<< 83567693)
private noncomputable def h4h75_54 (x : Nat) : Nat := (h4h74_54 x) ||| ((h4Crop (h4h74_53 x) 51319943) <<< 81685344)
private noncomputable def h4h75_55 (x : Nat) : Nat := (h4h74_55 x) ||| ((h4Crop (h4h74_54 x) 68328059) <<< 81029235)
private noncomputable def zh76_50 : Nat := h4SnapH78[50]?.getD 0
private noncomputable def h4h76_50 (x : Nat) : Nat := if x=1 then ((((h4Crop zh51_50 4121116) ||| ((h4Crop zh58_50 12531585) <<< 4121116)) ||| ((h4Crop zh64_50 23032779) <<< 16652701)) ||| (((h4Crop zh71_50 32228413) ||| (zh76_50 <<< 32228413)) <<< 39685480)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h76_50_spec : h4h76_50 1 = (h4h75_50 1) ||| ((h4Crop (h4h74_49 1) 2957349) <<< 93681496) := by decide +kernel
private theorem h4h76_50_at {x : Nat} (h : x=1) : h4h76_50 x = (h4h75_50 x) ||| ((h4Crop (h4h74_49 x) 2957349) <<< 93681496) := by
  subst x
  exact h4h76_50_spec
private noncomputable def h4h76_51 (x : Nat) : Nat := (h4h75_51 x) ||| ((h4Crop (h4h75_50 x) 12197193) <<< 91199315)
private noncomputable def h4h76_52 (x : Nat) : Nat := (h4h75_52 x) ||| ((h4Crop (h4h75_51 x) 20665924) <<< 89560380)
private noncomputable def h4h76_53 (x : Nat) : Nat := (h4h75_53 x) ||| ((h4Crop (h4h75_52 x) 37096539) <<< 87802546)
private noncomputable def h4h76_54 (x : Nat) : Nat := (h4h75_54 x) ||| ((h4Crop (h4h75_53 x) 47085090) <<< 85920197)
private noncomputable def h4h76_55 (x : Nat) : Nat := (h4h75_55 x) ||| ((h4Crop (h4h75_54 x) 64093206) <<< 85264088)
private noncomputable def zh77_51 : Nat := h4SnapH78[51]?.getD 0
private noncomputable def h4h77_51 (x : Nat) : Nat := if x=1 then (((h4Crop zh58_51 14170520) ||| ((h4Crop zh64_51 23032779) <<< 14170520)) ||| (((h4Crop zh71_51 32228413) ||| (zh77_51 <<< 32228413)) <<< 37203299)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h77_51_spec : h4h77_51 1 = (h4h76_51 1) ||| ((h4Crop (h4h76_50 1) 3338979) <<< 100057529) := by decide +kernel
private theorem h4h77_51_at {x : Nat} (h : x=1) : h4h77_51 x = (h4h76_51 x) ||| ((h4Crop (h4h76_50 x) 3338979) <<< 100057529) := by
  subst x
  exact h4h77_51_spec
private noncomputable def zh77_52 : Nat := h4SnapH78[52]?.getD 0
private noncomputable def h4h77_52 (x : Nat) : Nat := if x=1 then ((((h4Crop zh58_52 12531585) ||| ((h4Crop zh64_52 23032779) <<< 12531585)) ||| ((h4Crop zh71_52 32228413) <<< 35564364)) ||| (zh77_52 <<< 67792777)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h77_52_spec : h4h77_52 1 = (h4h76_52 1) ||| ((h4Crop (h4h76_51 1) 11807710) <<< 98418594) := by decide +kernel
private theorem h4h77_52_at {x : Nat} (h : x=1) : h4h77_52 x = (h4h76_52 x) ||| ((h4Crop (h4h76_51 x) 11807710) <<< 98418594) := by
  subst x
  exact h4h77_52_spec
private noncomputable def h4h77_53 (x : Nat) : Nat := (h4h76_53 x) ||| ((h4Crop (h4h76_52 x) 28238325) <<< 96660760)
private noncomputable def h4h77_54 (x : Nat) : Nat := (h4h76_54 x) ||| ((h4Crop (h4h76_53 x) 38226876) <<< 94778411)
private noncomputable def h4h77_55 (x : Nat) : Nat := (h4h76_55 x) ||| ((h4Crop (h4h76_54 x) 55234992) <<< 94122302)
private noncomputable def zh78_53 : Nat := h4SnapH78[53]?.getD 0
private noncomputable def h4h78_53 (x : Nat) : Nat := if x=1 then ((((h4Crop zh58_53 10773751) ||| ((h4Crop zh64_53 23032779) <<< 10773751)) ||| ((h4Crop zh71_53 32228413) <<< 33806530)) ||| (zh78_53 <<< 66034943)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h78_53_spec : h4h78_53 1 = (h4h77_53 1) ||| ((h4Crop (h4h77_52 1) 16410276) <<< 108488809) := by decide +kernel
private theorem h4h78_53_at {x : Nat} (h : x=1) : h4h78_53 x = (h4h77_53 x) ||| ((h4Crop (h4h77_52 x) 16410276) <<< 108488809) := by
  subst x
  exact h4h78_53_spec
private noncomputable def zh78_54 : Nat := h4SnapH78[54]?.getD 0
private noncomputable def h4h78_54 (x : Nat) : Nat := if x=1 then ((((h4Crop zh58_54 8891402) ||| ((h4Crop zh64_54 23032779) <<< 8891402)) ||| ((h4Crop zh71_54 32228413) <<< 31924181)) ||| (zh78_54 <<< 64152594)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h78_54_spec : h4h78_54 1 = (h4h77_54 1) ||| ((h4Crop (h4h77_53 1) 26398827) <<< 106606460) := by decide +kernel
private theorem h4h78_54_at {x : Nat} (h : x=1) : h4h78_54 x = (h4h77_54 x) ||| ((h4Crop (h4h77_53 x) 26398827) <<< 106606460) := by
  subst x
  exact h4h78_54_spec
private noncomputable def zh78_55 : Nat := h4SnapH78[55]?.getD 0
private noncomputable def h4h78_55 (x : Nat) : Nat := if x=1 then ((((h4Crop zh58_55 8235293) ||| ((h4Crop zh64_55 23032779) <<< 8235293)) ||| ((h4Crop zh71_55 32228413) <<< 31268072)) ||| (zh78_55 <<< 63496485)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h78_55_spec : h4h78_55 1 = (h4h77_55 1) ||| ((h4Crop (h4h77_54 1) 43406943) <<< 105950351) := by decide +kernel
private theorem h4h78_55_at {x : Nat} (h : x=1) : h4h78_55 x = (h4h77_55 x) ||| ((h4Crop (h4h77_54 x) 43406943) <<< 105950351) := by
  subst x
  exact h4h78_55_spec
private noncomputable def h4h79_53 (x : Nat) : Nat := (h4h78_53 x) ||| ((h4Crop (h4h77_52 x) 13940662) <<< 110958423)
private noncomputable def h4h79_54 (x : Nat) : Nat := (h4h78_54 x) ||| ((h4Crop (h4h78_53 x) 23929213) <<< 109076074)
private noncomputable def h4h79_55 (x : Nat) : Nat := (h4h78_55 x) ||| ((h4Crop (h4h78_54 x) 40937329) <<< 108419965)
private noncomputable def h4SnapH84 : List Nat := eval% h4DropLow (h4TargetSnap h4WitnessPs 84 55 [(53,319670158),(54,349593503),(55,388418762)]) [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,110958423,109076074,108419965]
private noncomputable def zh80_53 : Nat := h4SnapH84[53]?.getD 0
private noncomputable def h4h80_53 (x : Nat) : Nat := if x=1 then ((((h4Crop zh58_53 10773751) ||| ((h4Crop zh64_53 23032779) <<< 10773751)) ||| ((h4Crop zh71_53 32228413) <<< 33806530)) ||| (((h4Crop zh78_53 44923480) ||| (zh80_53 <<< 44923480)) <<< 66034943)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h80_53_spec : h4h80_53 1 = (h4h79_53 1) ||| ((h4Crop (h4h77_52 1) 1054091) <<< 123844994) := by decide +kernel
private theorem h4h80_53_at {x : Nat} (h : x=1) : h4h80_53 x = (h4h79_53 x) ||| ((h4Crop (h4h77_52 x) 1054091) <<< 123844994) := by
  subst x
  exact h4h80_53_spec
private noncomputable def h4h80_54 (x : Nat) : Nat := (h4h79_54 x) ||| ((h4Crop (h4h79_53 x) 11042642) <<< 121962645)
private noncomputable def h4h80_55 (x : Nat) : Nat := (h4h79_55 x) ||| ((h4Crop (h4h79_54 x) 28050758) <<< 121306536)
private noncomputable def h4h81_54 (x : Nat) : Nat := (h4h80_54 x) ||| ((h4Crop (h4h80_53 x) 8355242) <<< 124650045)
private noncomputable def h4h81_55 (x : Nat) : Nat := (h4h80_55 x) ||| ((h4Crop (h4h80_54 x) 25363358) <<< 123993936)
private noncomputable def zh82_54 : Nat := h4SnapH84[54]?.getD 0
private noncomputable def h4h82_54 (x : Nat) : Nat := if x=1 then ((((h4Crop zh58_54 8891402) ||| ((h4Crop zh64_54 23032779) <<< 8891402)) ||| ((h4Crop zh71_54 32228413) <<< 31924181)) ||| (((h4Crop zh78_54 44923480) ||| (zh82_54 <<< 44923480)) <<< 64152594)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h82_54_spec : h4h82_54 1 = (h4h81_54 1) ||| ((h4Crop (h4h80_53 1) 66664) <<< 132938623) := by decide +kernel
private theorem h4h82_54_at {x : Nat} (h : x=1) : h4h82_54 x = (h4h81_54 x) ||| ((h4Crop (h4h80_53 x) 66664) <<< 132938623) := by
  subst x
  exact h4h82_54_spec
private noncomputable def h4h82_55 (x : Nat) : Nat := (h4h81_55 x) ||| ((h4Crop (h4h81_54 x) 17074780) <<< 132282514)
private noncomputable def h4h83_55 (x : Nat) : Nat := (h4h82_55 x) ||| ((h4Crop (h4h82_54 x) 11356921) <<< 138000373)
private noncomputable def zh84_55 : Nat := h4SnapH84[55]?.getD 0
private noncomputable def h4h84_55 (x : Nat) : Nat := if x=1 then ((((h4Crop zh58_55 8235293) ||| ((h4Crop zh64_55 23032779) <<< 8235293)) ||| ((h4Crop zh71_55 32228413) <<< 31268072)) ||| (((h4Crop zh78_55 44923480) ||| (zh84_55 <<< 44923480)) <<< 63496485)) else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4h84_55_spec : h4h84_55 1 = (h4h83_55 1) ||| ((h4Crop (h4h82_54 1) 2484866) <<< 146872428) := by decide +kernel
private theorem h4h84_55_at {x : Nat} (h : x=1) : h4h84_55 x = (h4h83_55 x) ||| ((h4Crop (h4h82_54 x) 2484866) <<< 146872428) := by
  subst x
  exact h4h84_55_spec
private def h4ForceNat {β : Type} (x : Nat) (ret : Nat → β) : β :=
  match x with | 0 => ret 0 | n+1 => ret (n+1)

private def h4Sum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i::is, acc => h4ForceNat (acc + f i) (fun v => h4Sum f is v)

private def h4Pop (n x : Nat) :=
  h4ForceNat (((1 <<< (32*((n+31)/32)))-1)/4294967295) (fun mask =>
    h4ForceNat ((x % (1 <<< n)) ^^^ ((1 <<< n)-1)) (fun holes =>
      h4Sum (fun i => ((holes >>> i) &&& mask) % 4294967295) (List.range 32) 0))

private theorem h4Force_eq {β : Type} (x : Nat) (f : Nat → β) : h4ForceNat x f = f x := by cases x <;> rfl
private theorem h4Sum_eq (f : Nat → Nat) (xs : List Nat) (acc : Nat) :
    h4Sum f xs acc = acc + (xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp [h4Sum]
  | cons x xs ih => simp [h4Sum, h4Force_eq, ih, Nat.add_assoc]
private def h4Four (n x s : Nat) :=
  h4ForceNat (((1 <<< (32*((n+31)/32)))-1)/4294967295) (fun m =>
    h4ForceNat ((x % (1 <<< n)) ^^^ ((1 <<< n)-1)) (fun h =>
      ((h >>> s) &&& m)%4294967295 + ((h >>> (s+1)) &&& m)%4294967295 +
      ((h >>> (s+2)) &&& m)%4294967295 + ((h >>> (s+3)) &&& m)%4294967295))
private theorem h4Pop_decomp (n x : Nat) : h4Pop n x =
  h4Four n x 0 + h4Four n x 4 + h4Four n x 8 + h4Four n x 12 +
  h4Four n x 16 + h4Four n x 20 + h4Four n x 24 + h4Four n x 28 := by
  have hr : List.range 32 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] := by decide +kernel
  simp [h4Pop, h4Four, h4Force_eq, h4Sum_eq, hr, Nat.add_assoc]
private noncomputable def h4bits145 : Nat := (1 <<< 2) ||| ((h4h73_48 1) <<< 112470414)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_0 : h4Four 193047592 h4bits145 0 = 20947798 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_1 : h4Four 193047592 h4bits145 4 = 20947973 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_2 : h4Four 193047592 h4bits145 8 = 20947567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_3 : h4Four 193047592 h4bits145 12 = 20948140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_4 : h4Four 193047592 h4bits145 16 = 20947888 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_5 : h4Four 193047592 h4bits145 20 = 20947852 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_6 : h4Four 193047592 h4bits145 24 = 20947136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group145_7 : h4Four 193047592 h4bits145 28 = 20946394 := by decide +kernel
private theorem h4total145 : h4Pop 193047592 h4bits145 = 167580748 := by
  rw [h4Pop_decomp, h4group145_0, h4group145_1, h4group145_2, h4group145_3, h4group145_4, h4group145_5, h4group145_6, h4group145_7]
private noncomputable def h4bits146 : Nat := ((h4l88_1 1) <<< 12) ||| ((h4h74_49 1) <<< 126065450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_0 : h4Four 212128782 h4bits146 0 = 23225977 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_1 : h4Four 212128782 h4bits146 4 = 23226237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_2 : h4Four 212128782 h4bits146 8 = 23226811 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_3 : h4Four 212128782 h4bits146 12 = 23226312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_4 : h4Four 212128782 h4bits146 16 = 23226716 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_5 : h4Four 212128782 h4bits146 20 = 23226046 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_6 : h4Four 212128782 h4bits146 24 = 23226347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group146_7 : h4Four 212128782 h4bits146 28 = 23225983 := by decide +kernel
private theorem h4total146 : h4Pop 212128782 h4bits146 = 185810429 := by
  rw [h4Pop_decomp, h4group146_0, h4group146_1, h4group146_2, h4group146_3, h4group146_4, h4group146_5, h4group146_6, h4group146_7]
private noncomputable def h4bits147 : Nat := ((h4l90_2 1) <<< 73) ||| ((h4h76_50 1) <<< 140121294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_0 : h4Four 236760139 h4bits147 0 = 25711065 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_1 : h4Four 236760139 h4bits147 4 = 25710458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_2 : h4Four 236760139 h4bits147 8 = 25711167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_3 : h4Four 236760139 h4bits147 12 = 25710489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_4 : h4Four 236760139 h4bits147 16 = 25711227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_5 : h4Four 236760139 h4bits147 20 = 25710946 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_6 : h4Four 236760139 h4bits147 24 = 25710893 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group147_7 : h4Four 236760139 h4bits147 28 = 25711107 := by decide +kernel
private theorem h4total147 : h4Pop 236760139 h4bits147 = 205687352 := by
  rw [h4Pop_decomp, h4group147_0, h4group147_1, h4group147_2, h4group147_3, h4group147_4, h4group147_5, h4group147_6, h4group147_7]
private noncomputable def h4bits148 : Nat := ((h4l92_3 1) <<< 192) ||| ((h4h77_51 1) <<< 156659319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_0 : h4Four 260055827 h4bits148 0 = 28412248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_1 : h4Four 260055827 h4bits148 4 = 28412209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_2 : h4Four 260055827 h4bits148 8 = 28413172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_3 : h4Four 260055827 h4bits148 12 = 28411830 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_4 : h4Four 260055827 h4bits148 16 = 28412215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_5 : h4Four 260055827 h4bits148 20 = 28412116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_6 : h4Four 260055827 h4bits148 24 = 28411817 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group148_7 : h4Four 260055827 h4bits148 28 = 28412417 := by decide +kernel
private theorem h4total148 : h4Pop 260055827 h4bits148 = 227298024 := by
  rw [h4Pop_decomp, h4group148_0, h4group148_1, h4group148_2, h4group148_3, h4group148_4, h4group148_5, h4group148_6, h4group148_7]
private noncomputable def h4bits149 : Nat := ((h4l94_4 1) <<< 540) ||| ((h4h77_52 1) <<< 174836279)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_0 : h4Four 285062583 h4bits149 0 = 31146191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_1 : h4Four 285062583 h4bits149 4 = 31145721 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_2 : h4Four 285062583 h4bits149 8 = 31146608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_3 : h4Four 285062583 h4bits149 12 = 31146067 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_4 : h4Four 285062583 h4bits149 16 = 31145874 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_5 : h4Four 285062583 h4bits149 20 = 31146971 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_6 : h4Four 285062583 h4bits149 24 = 31145962 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group149_7 : h4Four 285062583 h4bits149 28 = 31146374 := by decide +kernel
private theorem h4total149 : h4Pop 285062583 h4bits149 = 249169768 := by
  rw [h4Pop_decomp, h4group149_0, h4group149_1, h4group149_2, h4group149_3, h4group149_4, h4group149_5, h4group149_6, h4group149_7]
private noncomputable def h4bits150 : Nat := ((h4l96_5 1) <<< 1083) ||| ((h4h80_53 1) <<< 194771073)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_0 : h4Four 319670158 h4bits150 0 = 30980960 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_1 : h4Four 319670158 h4bits150 4 = 30982033 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_2 : h4Four 319670158 h4bits150 8 = 30982170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_3 : h4Four 319670158 h4bits150 12 = 30981854 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_4 : h4Four 319670158 h4bits150 16 = 30981388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_5 : h4Four 319670158 h4bits150 20 = 30983100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_6 : h4Four 319670158 h4bits150 24 = 30982144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group150_7 : h4Four 319670158 h4bits150 28 = 30982020 := by decide +kernel
private theorem h4total150 : h4Pop 319670158 h4bits150 = 247855669 := by
  rw [h4Pop_decomp, h4group150_0, h4group150_1, h4group150_2, h4group150_3, h4group150_4, h4group150_5, h4group150_6, h4group150_7]
private noncomputable def h4bits151 : Nat := ((h4l96_6 1) <<< 2249) ||| ((h4h82_54 1) <<< 216588216)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_0 : h4Four 349593503 h4bits151 0 = 11634407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_1 : h4Four 349593503 h4bits151 4 = 11632890 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_2 : h4Four 349593503 h4bits151 8 = 11632230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_3 : h4Four 349593503 h4bits151 12 = 11633706 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_4 : h4Four 349593503 h4bits151 16 = 11638047 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_5 : h4Four 349593503 h4bits151 20 = 11637972 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_6 : h4Four 349593503 h4bits151 24 = 11637444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group151_7 : h4Four 349593503 h4bits151 28 = 11636234 := by decide +kernel
private theorem h4total151 : h4Pop 349593503 h4bits151 = 93082930 := by
  rw [h4Pop_decomp, h4group151_0, h4group151_1, h4group151_2, h4group151_3, h4group151_4, h4group151_5, h4group151_6, h4group151_7]
private noncomputable def h4bits152 : Nat := ((h4l98_7 1) <<< 5196) ||| ((h4h84_55 1) <<< 239061468)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_0 : h4Four 388418762 h4bits152 0 = 379434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_1 : h4Four 388418762 h4bits152 4 = 379385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_2 : h4Four 388418762 h4bits152 8 = 379307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_3 : h4Four 388418762 h4bits152 12 = 379527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_4 : h4Four 388418762 h4bits152 16 = 379363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_5 : h4Four 388418762 h4bits152 20 = 379093 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_6 : h4Four 388418762 h4bits152 24 = 379003 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def h4group152_7 : h4Four 388418762 h4bits152 28 = 379014 := by decide +kernel
private theorem h4total152 : h4Pop 388418762 h4bits152 = 3034126 := by
  rw [h4Pop_decomp, h4group152_0, h4group152_1, h4group152_2, h4group152_3, h4group152_4, h4group152_5, h4group152_6, h4group152_7]
end FourthH4
namespace OMA.FourthH4.CardCases
open scoped BigOperators
-- Small-prime decomposition and the modular calculation adapt the boundary proof by @maaaakks.
open OMA.S_oeis_a121571 (Rep)
def small : Finset ℕ := {2, 3, 5}
def total (s : Finset ℕ) : ℕ := ∑ p ∈ s, p ^ 4
theorem special_prime_gt_five {p : ℕ} (hp : p.Prime) (hn : p ∉ small) : 5 < p := by
  have hlo := hp.two_le
  by_contra hnot
  have hhi : p ≤ 5 := Nat.le_of_not_gt hnot
  have cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact hn (by decide)
  · exact hn (by decide)
  · exact (by decide : ¬ Nat.Prime 4) hp
  · exact hn (by decide)

set_option maxRecDepth 20000 in
theorem fourth_mod_240_aux :
    ∀ r : Fin 240, (¬ 2 ∣ (r : ℕ)) → (¬ 3 ∣ (r : ℕ)) → (¬ 5 ∣ (r : ℕ)) →
      ((r : ℕ) ^ 4) % 240 = 1 := by decide

theorem fourth_mod_240 {p : ℕ} (hp : p.Prime) (hlo : 5 < p) :
    p ^ 4 ≡ 1 [MOD 240] := by
  have h2 : ¬ 2 ∣ p := fun h => by have := (Nat.dvd_prime_two_le hp (by decide)).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime_two_le hp (by decide)).mp h; omega
  have h5 : ¬ 5 ∣ p := fun h => by have := (Nat.dvd_prime_two_le hp (by decide)).mp h; omega
  have hm := (Nat.mod_modEq p 240).symm.pow 4
  exact hm.trans (fourth_mod_240_aux ⟨p % 240, Nat.mod_lt _ (by decide)⟩
    (fun h => h2 ((Nat.dvd_mod_iff (by decide : 2 ∣ 240)).1 h))
    (fun h => h3 ((Nat.dvd_mod_iff (by decide : 3 ∣ 240)).1 h))
    (fun h => h5 ((Nat.dvd_mod_iff (by decide : 5 ∣ 240)).1 h)))

theorem small_total (s : Finset ℕ) :
    total (s ∩ small) =
      (if 2 ∈ s then 16 else 0) + (if 3 ∈ s then 81 else 0) +
        (if 5 ∈ s then 625 else 0) := by
  have heq : s ∩ small = small.filter (fun p => p ∈ s) := by
    ext p
    simp [and_comm]
  rw [total, heq, Finset.sum_filter]
  rw [small, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [add_assoc]

def pool : Finset ℕ := (Finset.range 764).filter (fun p => 5 < p ∧ p.Prime)

def Reach (k t : ℕ) : Prop :=
  ∃ S ⊆ pool, S.card = k ∧ (∑ p ∈ S, p^4/240) = t

theorem total_weights (S : Finset ℕ) (hS : S ⊆ pool) :
    total S = 240*(∑ p ∈ S, p^4/240) + S.card := by
  unfold total
  calc
    ∑ p ∈ S, p^4 = ∑ p ∈ S, (240*(p^4/240) + 1) := by
      apply Finset.sum_congr rfl
      intro p hp
      have h := (Finset.mem_filter.mp (hS hp)).2
      have hmod := fourth_mod_240 h.2 h.1
      change p ^ 4 % 240 = 1 at hmod
      omega
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

private theorem card_bound (S : Finset ℕ) (hS : S ⊆ pool) (lim : total S ≤ 340250525752) :
    S.card ≤ 101 := by
  let low := (Finset.range 300).filter (fun p => 5 < p ∧ p.Prime)
  have smallCount : low.card = 59 := by decide +kernel
  have incl : S.filter (fun p => p < 300) ⊆ low := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hs,hl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, (Finset.mem_filter.mp (hS hs)).2⟩
  have lowCt := (Finset.card_le_card incl).trans_eq smallCount
  have highWt : (S.filter (fun p => 300 ≤ p)).card * 8100000000 ≤ total S := by
    calc
      _ = ∑ p ∈ S, if 300 ≤ p then 8100000000 else 0 := by simp [Finset.sum_ite]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p _
        split_ifs with h
        · exact Nat.pow_le_pow_left h 4
        · exact Nat.zero_le _
  have counts := Finset.card_filter_add_card_filter_not (s := S) (fun p => p < 300)
  simp only [not_lt] at counts
  omega

private theorem join (k t e : ℕ) (hit : Reach k t) (he : e=625 ∨ e=97 ∨ e=81) :
    Rep (240*t+k+e) := by
  obtain ⟨S,hS,hk,ht⟩ := hit
  obtain ⟨T,hT,hE⟩ : ∃ T ⊆ small, total T=e := by
    rcases he with rfl | rfl | rfl
    · exact ⟨{5},by decide,by decide⟩
    · exact ⟨{2,3},by decide,by decide⟩
    · exact ⟨{3},by decide,by decide⟩
  have hsmall : ∀ p ∈ small, p ≤ 5 ∧ p.Prime := by decide
  have sep : Disjoint S T := Finset.disjoint_left.mpr fun p hs ht => by
    have hl := (Finset.mem_filter.mp (hS hs)).2.1
    have hu := (hsmall p (hT ht)).1
    omega
  refine ⟨S ∪ T, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hs | hs
    · exact (Finset.mem_filter.mp (hS hs)).2.2
    · exact (hsmall p (hT hs)).2
  · have eq := total_weights S hS
    rw [ht,hk] at eq
    rw [Finset.sum_union sep]
    exact congrArg₂ Nat.add eq.symm hE.symm

theorem rep_iff_reach (j q : ℕ) (hj : j ≤ 7) (hl : 240*q+145+j ≤ 340250525752) :
    Rep (240*q+145+j) ↔ (2 ≤ q ∧ Reach j (q-2)) ∨ Reach (48+j) q ∨ Reach (64+j) q := by
  constructor
  · rintro ⟨s,hs,ht⟩
    let S := s \ small
    have hS : S ⊆ pool := by
      intro p hp
      obtain ⟨hmem,hn⟩ := Finset.mem_sdiff.mp hp
      have hpow : p ^ 4 ≤ 340250525752 := by
        apply le_trans _ hl
        rw [ht]
        exact Finset.single_le_sum (fun p _ => Nat.zero_le (p^4)) hmem
      have hb : p < 764 := by
        by_contra! hn
        have bad : 764^4 ≤ p^4 := Nat.pow_le_pow_left hn 4
        norm_num at bad
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,special_prime_gt_five (hs p hmem) hn,hs p hmem⟩
    have hsum : total (s ∩ small) + total S = 240*q+145+j := by
      rw [ht]
      exact Finset.sum_inter_add_sum_sdiff s small (fun p => p^4)
    have hc := card_bound S hS (by omega)
    have hw := total_weights S hS
    have hh := small_total s
    generalize hwq : (∑ p ∈ S, p^4/240) = t at *
    have ofCard : ∀ a b, S.card = a → t = b → Reach a b := fun a b h₁ h₂ =>
      ⟨S,hS,h₁,hwq.trans h₂⟩
    suffices (2 ≤ q ∧ S.card=j ∧ t=q-2) ∨ (S.card=48+j ∧ t=q) ∨ (S.card=64+j ∧ t=q) by
      rcases this with ⟨hq,ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Or.inl ⟨hq,ofCard _ _ ha hb⟩
      · exact Or.inr (Or.inl (ofCard _ _ ha hb))
      · exact Or.inr (Or.inr (ofCard _ _ ha hb))
    by_cases h2 : 2 ∈ s <;> by_cases h3 : 3 ∈ s <;> by_cases h5 : 5 ∈ s <;>
      simp only [h2, h3, h5, if_true, if_false] at hh <;> omega
  · rintro (⟨hq, h⟩ | h | h)
    · convert join j (q-2) 625 h (by decide) using 1 <;> omega
    · convert join (48+j) q 97 h (by decide) using 1 <;> omega
    · convert join (64+j) q 81 h (by decide) using 1 <;> omega

end OMA.FourthH4.CardCases
namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount

namespace FourthH4
open Finset FourthQuotientCount

def Hit (o a q : ℕ) : Prop := o ≤ q ∧ a.testBit (q-o) = true

def Cell (w : ℕ → ℕ) (n k o u a : ℕ) : Prop :=
  ∀ q, q < u → (Hit o a q ↔ Reach w (range n) k q)

def trim (x width : ℕ) := x &&& ((1 <<< width) - 1)

theorem crop {w n k o u a} (h : Cell w n k o u a) {v c : ℕ}
    (hu : v ≤ u) (hc : v ≤ o+c) : Cell w n k o v (trim a c) := by
  intro q hq
  rw [← h q (by omega)]
  by_cases ho : o ≤ q
  · have hwidth : q-o < c := by omega
    simp [Hit,trim,Nat.testBit_land,Nat.one_shiftLeft,ho,hwidth]
  · simp [Hit,ho]

theorem step {w n k o b u v a x d z}
    (hA : Cell w n (k+1) o u a) (hB : Cell w n k b v x)
    (left : z ≤ u) (right : z ≤ v+w n) (shift : b+w n=o+d) :
    Cell w (n+1) (k+1) o z (a ||| (x <<< d)) := by
  intro q hq
  rw [range_add_one,reach_step (by simp), ← hA q (by omega)]
  by_cases ht : w n ≤ q
  · rw [← hB (q-w n) (by omega)]
    simp only [Hit,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ge_iff_le]
    by_cases hb : b ≤ q-w n
    · have hi : o ≤ q := by omega
      have hd : d ≤ q-o := by omega
      have heq : q-o-d=q-w n-b := by omega
      simp [hb,ht,hi,hd,heq]
    · by_cases ho : o ≤ q
      · have hd : ¬ d ≤ q-o := by omega
        simp [ht,hb,ho,hd]
      · simp [ht,hb,ho]
  · simp only [Hit,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ge_iff_le,ht,false_and,or_false]
    by_cases ho : o ≤ q
    · have hd : ¬ d ≤ q-o := by omega
      simp [ho,hd]
    · simp [ho]

theorem zeroK (w : ℕ → ℕ) (n u : ℕ) : Cell w n 0 0 u 1 := by
  intro q _
  simp [Hit,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem unavailable (w : ℕ → ℕ) {n k : ℕ} (h : n < k) (o u : ℕ) :
    Cell w n k o u 0 := by
  intro q _
  simp only [Hit,Nat.zero_testBit,Bool.false_eq_true,and_false,false_iff]
  rintro ⟨s,hs,hk,_⟩
  have := card_le_card hs
  simp only [card_range] at this
  omega

end FourthH4
namespace FourthH4
open Finset FourthQuotientCount
variable {w s : ℕ → ℕ}

theorem support_size {n k q : ℕ} (mem : Reach w (range n) k q) : k ≤ n := by
  rcases mem with ⟨t,ht,hk,_⟩
  simpa [hk] using card_le_card ht

theorem minimum {lim : ℕ} (first : s 0 = 0) (stepP : ∀ i < lim, s (i+1) = s i+w i)
    (inc : ∀ j i : ℕ, j ≤ i → i < lim → w j ≤ w i) {n k q : ℕ} (hn : n ≤ lim)
    (mem : Reach w (range n) k q) : s k ≤ q := by
  induction n generalizing k q with
  | zero =>
    have h := support_size mem
    have : k=0 := by omega
    simp [this,first]
  | succ n ih =>
    cases k with
    | zero => simp [first]
    | succ k =>
      have hk := support_size mem
      rw [range_add_one,reach_step (by simp)] at mem
      rcases mem with h | ⟨h1,h2⟩
      · exact ih (by omega) h
      · have h := ih (by omega) h2
        have le := inc k n (by omega) (by omega)
        rw [stepP k (by omega)]
        omega

def cutOpt (w x : ℕ) := if w=0 then x else trim x w

theorem cut_correct {n k o u a} (h : Cell w n k o u a) {v c : ℕ}
    (hu : v ≤ u) (hc : c=0 ∨ v ≤ o+c) : Cell w n k o v (cutOpt c a) := by
  by_cases zero : c=0
  · simp only [cutOpt,if_pos zero]
    exact fun q hq => h q (by omega)
  · simpa [cutOpt,zero] using crop h hu (hc.resolve_left zero)

def shiftOpt (d x : ℕ) := if d=0 then x else x <<< d
theorem shiftOpt_eq (d x : ℕ) : shiftOpt d x = x <<< d := by
  by_cases h : d=0 <;> simp [shiftOpt,h]

theorem pair {n k o b ua ub a x z la lb d}
    (hA : Cell w n (k+1) o ua a) (hB : Cell w n k b ub x)
    (facts : z ≤ ua ∧ z ≤ ub+w n ∧ (la=0 ∨ z ≤ o+la) ∧
      (lb=0 ∨ z-w n ≤ b+lb) ∧ b+w n=o+d) :
    Cell w (n+1) (k+1) o z (cutOpt la a ||| shiftOpt d (cutOpt lb x)) := by
  obtain ⟨ha,hb,hl,hr,hd⟩ := facts
  rw [shiftOpt_eq]
  exact step (cut_correct hA (v:=z) ha hl)
    (cut_correct hB (v:=z-w n) (by omega) hr) (by omega) (by omega) hd

theorem onlyLeft {n k o ua a z la} (hA : Cell w n (k+1) o ua a)
    (hm : ∀ q, Reach w (range n) k q → s k ≤ q)
    (facts : z ≤ ua ∧ (la=0 ∨ z ≤ o+la) ∧ z ≤ s k+w n) :
    Cell w (n+1) (k+1) o z (cutOpt la a) := by
  intro q hq
  rw [range_add_one,reach_step (by simp)]
  rw [← cut_correct hA (v:=z) facts.1 facts.2.1 q hq]
  constructor
  · exact Or.inl
  · rintro (h|⟨h₁,h₂⟩)
    · exact h
    · have := hm _ h₂
      omega

theorem onlyRight {n k o b ub x z lb d} (hB : Cell w n k b ub x)
    (facts : n < k+1 ∧ z ≤ ub+w n ∧ (lb=0 ∨ z-w n ≤ b+lb) ∧ b+w n=o+d) :
    Cell w (n+1) (k+1) o z (shiftOpt d (cutOpt lb x)) := by
  obtain ⟨ht,hb,hr,hd⟩ := facts
  have hh := pair (unavailable w ht o z) hB (la:=0) (lb:=lb) (d:=d) (z:=z)
    ⟨by omega, hb,Or.inl rfl,hr,hd⟩
  simpa [cutOpt] using hh

end FourthH4
namespace FourthPop
open Finset

def recMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 4294967296 * recMask n + 1

def digitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digitCount n (x >>> 32) + if x.testBit 0 then 1 else 0

def fastMask (n : ℕ) : ℕ := ((1 <<< (32*n))-1) / 4294967295

theorem recMask_id (n : ℕ) : 4294967295 * recMask n + 1 = 4294967296 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recMask, pow_succ, ← ih]; omega

theorem fastMask_eq (n : ℕ) : fastMask n = recMask n := by
  have p : (2:ℕ)^(32*n) = 4294967296^n := by rw [pow_mul]; rfl
  rw [fastMask,Nat.shiftLeft_eq,one_mul,p,← recMask_id]
  omega

theorem digitCount_le (n x : ℕ) : digitCount n x ≤ n := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih => have bound := ih (x>>>32); rw [digitCount]; split <;> omega

set_option maxRecDepth 3000 in
theorem column (n x : ℕ) (lim : n < 4294967295) :
    (x &&& recMask n) % 4294967295 = digitCount n x := by
  induction n generalizing x with
  | zero => simp [digitCount,recMask]
  | succ n ih =>
    let q := (x >>> 32) &&& recMask n
    let d := if x.testBit 0 then 1 else 0
    have mod0 : (x &&& recMask (n+1))%2^32 = d := by
      rw [Nat.and_mod_two_pow]
      have h : recMask (n+1) % 2^32 = 1 := by rw [recMask]; change (4294967296*recMask n+1)%4294967296=1; omega
      rw [h,Nat.and_one_is_mod]
      dsimp [d]; rw [Nat.testBit_zero]; split <;> simp_all
    have div0 : (x &&& recMask (n+1))/2^32 = q := by
      rw [Nat.and_div_two_pow]
      have h : recMask (n+1) / 2^32 = recMask n := by rw [recMask]; change (4294967296*recMask n+1)/4294967296=recMask n; omega
      rw [h,← Nat.shiftRight_eq_div_pow]
    have decomp := Nat.div_add_mod (x &&& recMask (n+1)) (2^32)
    rw [mod0,div0] at decomp
    have equiv : (x &&& recMask (n+1)) % 4294967295 = (q+d)%4294967295 := by
      have repr : (x &&& recMask (n+1)) = q+d+4294967295*q := by omega
      rw [repr,Nat.add_mul_mod_self_left]
    have iq : q%4294967295 = digitCount n (x>>>32) := ih _ (by omega)
    have dl : d ≤ 1 := by dsimp [d]; split <;> omega
    have dsmall : d%4294967295 = d := Nat.mod_eq_of_lt (by omega)
    have val := digitCount_le n (x>>>32)
    rw [equiv,Nat.add_mod,iq,dsmall,Nat.mod_eq_of_lt (by omega)]
    rfl

def fastCount (n x : ℕ) : ℕ :=
  let mask := fastMask n
  ∑ i ∈ Finset.range 32, ((x >>> i) &&& mask) % 4294967295

theorem digitSum (n x : ℕ) :
    ∑ i ∈ Finset.range 32, digitCount n (x >>> i) =
    ∑ j ∈ Finset.range (32*n), (if x.testBit j then 1 else 0 : ℕ) := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih =>
    have s (i : ℕ) : (x>>>i)>>>32 = (x>>>32)>>>i := by rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm i 32]
    simp only [digitCount,s,Finset.sum_add_distrib, Nat.testBit_shiftRight,Nat.add_zero,ih]
    have size : 32*(n+1)=32+32*n := by omega
    rw [size, Finset.sum_range_add, Nat.add_comm]

theorem fastCount_spec (n x : ℕ) (lim : n < 4294967295) :
    fastCount n x = ∑ q ∈ Finset.range (32*n), (if x.testBit q then 1 else 0 : ℕ) := by
  simp only [fastCount,fastMask_eq,column n _ lim]
  exact digitSum n x


end FourthPop
namespace FourthH4
open Finset
def missing (v len : ℕ) : ℕ := (v % (1 <<< len)) ^^^ ((1 <<< len)-1)

theorem bit_missing (v len i : ℕ) : (missing v len).testBit i =
    (decide (i<len) && !(v.testBit i)) := by
  simp only [missing,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : i<len <;> cases v.testBit i <;> simp [h]

theorem missing_count (v l n : ℕ) (enough : l ≤ 32*n) (small:n<4294967295) :
    FourthPop.fastCount n (missing v l) = ((range l).filter (fun i => v.testBit i=false)).card := by
  rw [FourthPop.fastCount_spec n _ small]
  calc
    _ = ∑ i ∈ range l, (if (missing v l).testBit i then 1 else 0 : ℕ) := by
      symm
      apply Finset.sum_subset (range_mono enough)
      intro i _ notMember
      have hi : ¬i<l := by simpa using notMember
      simp [bit_missing,hi]
    _ = ∑ i ∈ range l, (if v.testBit i=false then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      cases h : v.testBit i <;> simp [bit_missing,mem_range.mp hi,h]
    _ = _ := by simp

end FourthH4
namespace FourthH4
open Finset FourthQuotientCount
def primes : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761]
def weights : List ℕ := [10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386]
def sums : List ℕ := [0,10,71,190,538,1081,2247,5194,9042,16851,28625,42870,63202,96079,146568,204259,288222,394104,512430,674722,872465,1133891,1502763,1936348,2405310,2951475,3539634,4218998,5302934,6530017,7997831,9553252,11606937,13773127,16304682,19245981,22486799,26219070,30496677,34968690,40513954,46295154,52570731,59105061,67363892,77667948,88731439,100190016,112470414,126065450,140121294,156659319,174836279,194771073,216588216,239061468,263592049,289570547,316296580,347005125,384017100,422996066,462987420,505062583,555077636,608818960,669228657,731043172,795740684,864950318,940538346,1021192007,1107161744,1196818672,1292227193,1395729680,1503467020,1620062574,1748486177,1879379394,2023159182,2169626370,2324382136,2484855761,2654201441,2835942711,3024130942,3215606226,3413784609,3633131161,3867502555,4109669424,4368008999,4634732141,4914411160,5221412062,5533154203,5890079902,6263105009,6664165184,7082787463,7519542401,7962470458,8424310954,8919010103,9434247683,9970656673,10514265683,11079910123,11668253212,12272103690,12883821823,13544372581,14247802565,14960052880,15690192442,16447795089,17233628368,18029044869,18883814365,19759087166,20665803779,21615754218,22621899813,23674767262,24788303410,25952232176,27155063299,28397763910,29667589320,30992994020,32361265505,33758686891]
def root (i : ℕ) := primes[i]?.getD 0
def w (i : ℕ) := weights[i]?.getD 0
def s (i : ℕ) := sums[i]?.getD 0
abbrev V (n k u bits : ℕ) := Cell w n k (s k) u bits

set_option maxRecDepth 20000 in
private theorem weight_step : ∀ i : Fin 132, s (i.val+1)=s i+w i := by decide +kernel
set_option maxRecDepth 20000 in
private theorem consecutive_w : ∀ i : Fin 131, w i.val ≤ w (i.val+1) := by decide +kernel

private theorem weight_order (i j : Fin 132) (h : j.val ≤ i.val) : w j ≤ w i := by
  have chain (a b : ℕ) (hab : a ≤ b) (hb : b < 132) : w a ≤ w b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ c hc ih => exact (ih (by omega)).trans (consecutive_w ⟨c,by omega⟩)
  exact chain j i h i.isLt
private theorem min_w {n k q : ℕ} (hn : n ≤ 132) (h : Reach w (range n) k q) : s k ≤ q :=
  minimum (w:=w) (s:=s) (by decide) (fun i hi => weight_step ⟨i,hi⟩)
    (fun j i hj hi => weight_order ⟨i,hi⟩ ⟨j,by omega⟩ hj) hn h

private theorem keepRow {n k z u a : ℕ} (la : ℕ) (p : V n (k+1) u a)
    (h : n ≤ 132 ∧ z ≤ u ∧ (la=0 ∨ z ≤ s (k+1)+la) ∧ z ≤ s k+w n) :
    V (n+1) (k+1) z (cutOpt la a) :=
  onlyLeft (s:=s) p (fun _ => min_w h.1) h.2

private theorem addRows {n k z u v a x : ℕ} (la lb d : ℕ) (p : V n (k+1) u a) (q : V n k v x)
    (h : z ≤ u ∧ z ≤ v+w n ∧ (la=0 ∨ z ≤ s (k+1)+la) ∧ (lb=0 ∨ z-w n ≤ s k+lb) ∧ s k+w n=s (k+1)+d) :
    V (n+1) (k+1) z (cutOpt la a ||| shiftOpt d (cutOpt lb x)) := pair p q h

private theorem takeRow {n k z v x : ℕ} (lb d : ℕ) (p : V n k v x)
    (h : n < k+1 ∧ z ≤ v+w n ∧ (lb=0 ∨ z-w n ≤ s k+lb) ∧ s k+w n=s (k+1)+d) :
    V (n+1) (k+1) z (shiftOpt d (cutOpt lb x)) := onlyRight p h
private theorem seedZero {n u x : ℕ} (h : x=1) : V n 0 u x := by
  change Cell w n 0 (s 0) u x
  rw [show s 0 = 0 from rfl,h]
  exact zeroK w n u
private def keep (p : ℕ) := decide (5 < p ∧ p.minFac = p)
private theorem partial_list {a b : ℕ} {xs ys : List ℕ}
    (l : (List.range' 0 a).filter keep = xs)
    (r : (List.range' a b).filter keep = ys) :
    (List.range' 0 (a+b)).filter keep = xs ++ ys := by
  rw [←List.range'_append_1,List.filter_append,l,Nat.zero_add,r]

private def part0 : List ℕ := []
private theorem check0 : (List.range' 0 0).filter keep = part0 := rfl
private def part16 := part0 ++ [7,11,13]
set_option maxRecDepth 20000 in
private theorem check16 : (List.range' 0 16).filter keep = part16 :=
  partial_list (a:=0) (b:=16) check0 (by decide +kernel)
private def part32 := part16 ++ [17,19,23,29,31]
set_option maxRecDepth 20000 in
private theorem check32 : (List.range' 0 32).filter keep = part32 :=
  partial_list (a:=16) (b:=16) check16 (by decide +kernel)
private def part48 := part32 ++ [37,41,43,47]
set_option maxRecDepth 20000 in
private theorem check48 : (List.range' 0 48).filter keep = part48 :=
  partial_list (a:=32) (b:=16) check32 (by decide +kernel)
private def part64 := part48 ++ [53,59,61]
set_option maxRecDepth 20000 in
private theorem check64 : (List.range' 0 64).filter keep = part64 :=
  partial_list (a:=48) (b:=16) check48 (by decide +kernel)
private def part80 := part64 ++ [67,71,73,79]
set_option maxRecDepth 20000 in
private theorem check80 : (List.range' 0 80).filter keep = part80 :=
  partial_list (a:=64) (b:=16) check64 (by decide +kernel)
private def part96 := part80 ++ [83,89]
set_option maxRecDepth 20000 in
private theorem check96 : (List.range' 0 96).filter keep = part96 :=
  partial_list (a:=80) (b:=16) check80 (by decide +kernel)
private def part112 := part96 ++ [97,101,103,107,109]
set_option maxRecDepth 20000 in
private theorem check112 : (List.range' 0 112).filter keep = part112 :=
  partial_list (a:=96) (b:=16) check96 (by decide +kernel)
private def part128 := part112 ++ [113,127]
set_option maxRecDepth 20000 in
private theorem check128 : (List.range' 0 128).filter keep = part128 :=
  partial_list (a:=112) (b:=16) check112 (by decide +kernel)
private def part144 := part128 ++ [131,137,139]
set_option maxRecDepth 20000 in
private theorem check144 : (List.range' 0 144).filter keep = part144 :=
  partial_list (a:=128) (b:=16) check128 (by decide +kernel)
private def part160 := part144 ++ [149,151,157]
set_option maxRecDepth 20000 in
private theorem check160 : (List.range' 0 160).filter keep = part160 :=
  partial_list (a:=144) (b:=16) check144 (by decide +kernel)
private def part176 := part160 ++ [163,167,173]
set_option maxRecDepth 20000 in
private theorem check176 : (List.range' 0 176).filter keep = part176 :=
  partial_list (a:=160) (b:=16) check160 (by decide +kernel)
private def part192 := part176 ++ [179,181,191]
set_option maxRecDepth 20000 in
private theorem check192 : (List.range' 0 192).filter keep = part192 :=
  partial_list (a:=176) (b:=16) check176 (by decide +kernel)
private def part208 := part192 ++ [193,197,199]
set_option maxRecDepth 20000 in
private theorem check208 : (List.range' 0 208).filter keep = part208 :=
  partial_list (a:=192) (b:=16) check192 (by decide +kernel)
private def part224 := part208 ++ [211,223]
set_option maxRecDepth 20000 in
private theorem check224 : (List.range' 0 224).filter keep = part224 :=
  partial_list (a:=208) (b:=16) check208 (by decide +kernel)
private def part240 := part224 ++ [227,229,233,239]
set_option maxRecDepth 20000 in
private theorem check240 : (List.range' 0 240).filter keep = part240 :=
  partial_list (a:=224) (b:=16) check224 (by decide +kernel)
private def part256 := part240 ++ [241,251]
set_option maxRecDepth 20000 in
private theorem check256 : (List.range' 0 256).filter keep = part256 :=
  partial_list (a:=240) (b:=16) check240 (by decide +kernel)
private def part272 := part256 ++ [257,263,269,271]
set_option maxRecDepth 20000 in
private theorem check272 : (List.range' 0 272).filter keep = part272 :=
  partial_list (a:=256) (b:=16) check256 (by decide +kernel)
private def part288 := part272 ++ [277,281,283]
set_option maxRecDepth 20000 in
private theorem check288 : (List.range' 0 288).filter keep = part288 :=
  partial_list (a:=272) (b:=16) check272 (by decide +kernel)
private def part304 := part288 ++ [293]
set_option maxRecDepth 20000 in
private theorem check304 : (List.range' 0 304).filter keep = part304 :=
  partial_list (a:=288) (b:=16) check288 (by decide +kernel)
private def part320 := part304 ++ [307,311,313,317]
set_option maxRecDepth 20000 in
private theorem check320 : (List.range' 0 320).filter keep = part320 :=
  partial_list (a:=304) (b:=16) check304 (by decide +kernel)
private def part336 := part320 ++ [331]
set_option maxRecDepth 20000 in
private theorem check336 : (List.range' 0 336).filter keep = part336 :=
  partial_list (a:=320) (b:=16) check320 (by decide +kernel)
private def part352 := part336 ++ [337,347,349]
set_option maxRecDepth 20000 in
private theorem check352 : (List.range' 0 352).filter keep = part352 :=
  partial_list (a:=336) (b:=16) check336 (by decide +kernel)
private def part368 := part352 ++ [353,359,367]
set_option maxRecDepth 20000 in
private theorem check368 : (List.range' 0 368).filter keep = part368 :=
  partial_list (a:=352) (b:=16) check352 (by decide +kernel)
private def part384 := part368 ++ [373,379,383]
set_option maxRecDepth 20000 in
private theorem check384 : (List.range' 0 384).filter keep = part384 :=
  partial_list (a:=368) (b:=16) check368 (by decide +kernel)
private def part400 := part384 ++ [389,397]
set_option maxRecDepth 20000 in
private theorem check400 : (List.range' 0 400).filter keep = part400 :=
  partial_list (a:=384) (b:=16) check384 (by decide +kernel)
private def part416 := part400 ++ [401,409]
set_option maxRecDepth 20000 in
private theorem check416 : (List.range' 0 416).filter keep = part416 :=
  partial_list (a:=400) (b:=16) check400 (by decide +kernel)
private def part432 := part416 ++ [419,421,431]
set_option maxRecDepth 20000 in
private theorem check432 : (List.range' 0 432).filter keep = part432 :=
  partial_list (a:=416) (b:=16) check416 (by decide +kernel)
private def part448 := part432 ++ [433,439,443]
set_option maxRecDepth 20000 in
private theorem check448 : (List.range' 0 448).filter keep = part448 :=
  partial_list (a:=432) (b:=16) check432 (by decide +kernel)
private def part464 := part448 ++ [449,457,461,463]
set_option maxRecDepth 20000 in
private theorem check464 : (List.range' 0 464).filter keep = part464 :=
  partial_list (a:=448) (b:=16) check448 (by decide +kernel)
private def part480 := part464 ++ [467,479]
set_option maxRecDepth 20000 in
private theorem check480 : (List.range' 0 480).filter keep = part480 :=
  partial_list (a:=464) (b:=16) check464 (by decide +kernel)
private def part496 := part480 ++ [487,491]
set_option maxRecDepth 20000 in
private theorem check496 : (List.range' 0 496).filter keep = part496 :=
  partial_list (a:=480) (b:=16) check480 (by decide +kernel)
private def part512 := part496 ++ [499,503,509]
set_option maxRecDepth 20000 in
private theorem check512 : (List.range' 0 512).filter keep = part512 :=
  partial_list (a:=496) (b:=16) check496 (by decide +kernel)
private def part528 := part512 ++ [521,523]
set_option maxRecDepth 20000 in
private theorem check528 : (List.range' 0 528).filter keep = part528 :=
  partial_list (a:=512) (b:=16) check512 (by decide +kernel)
private def part544 := part528 ++ [541]
set_option maxRecDepth 20000 in
private theorem check544 : (List.range' 0 544).filter keep = part544 :=
  partial_list (a:=528) (b:=16) check528 (by decide +kernel)
private def part560 := part544 ++ [547,557]
set_option maxRecDepth 20000 in
private theorem check560 : (List.range' 0 560).filter keep = part560 :=
  partial_list (a:=544) (b:=16) check544 (by decide +kernel)
private def part576 := part560 ++ [563,569,571]
set_option maxRecDepth 20000 in
private theorem check576 : (List.range' 0 576).filter keep = part576 :=
  partial_list (a:=560) (b:=16) check560 (by decide +kernel)
private def part592 := part576 ++ [577,587]
set_option maxRecDepth 20000 in
private theorem check592 : (List.range' 0 592).filter keep = part592 :=
  partial_list (a:=576) (b:=16) check576 (by decide +kernel)
private def part608 := part592 ++ [593,599,601,607]
set_option maxRecDepth 20000 in
private theorem check608 : (List.range' 0 608).filter keep = part608 :=
  partial_list (a:=592) (b:=16) check592 (by decide +kernel)
private def part624 := part608 ++ [613,617,619]
set_option maxRecDepth 20000 in
private theorem check624 : (List.range' 0 624).filter keep = part624 :=
  partial_list (a:=608) (b:=16) check608 (by decide +kernel)
private def part640 := part624 ++ [631]
set_option maxRecDepth 20000 in
private theorem check640 : (List.range' 0 640).filter keep = part640 :=
  partial_list (a:=624) (b:=16) check624 (by decide +kernel)
private def part656 := part640 ++ [641,643,647,653]
set_option maxRecDepth 20000 in
private theorem check656 : (List.range' 0 656).filter keep = part656 :=
  partial_list (a:=640) (b:=16) check640 (by decide +kernel)
private def part672 := part656 ++ [659,661]
set_option maxRecDepth 20000 in
private theorem check672 : (List.range' 0 672).filter keep = part672 :=
  partial_list (a:=656) (b:=16) check656 (by decide +kernel)
private def part688 := part672 ++ [673,677,683]
set_option maxRecDepth 20000 in
private theorem check688 : (List.range' 0 688).filter keep = part688 :=
  partial_list (a:=672) (b:=16) check672 (by decide +kernel)
private def part704 := part688 ++ [691,701]
set_option maxRecDepth 20000 in
private theorem check704 : (List.range' 0 704).filter keep = part704 :=
  partial_list (a:=688) (b:=16) check688 (by decide +kernel)
private def part720 := part704 ++ [709,719]
set_option maxRecDepth 20000 in
private theorem check720 : (List.range' 0 720).filter keep = part720 :=
  partial_list (a:=704) (b:=16) check704 (by decide +kernel)
private def part736 := part720 ++ [727,733]
set_option maxRecDepth 20000 in
private theorem check736 : (List.range' 0 736).filter keep = part736 :=
  partial_list (a:=720) (b:=16) check720 (by decide +kernel)
private def part752 := part736 ++ [739,743,751]
set_option maxRecDepth 20000 in
private theorem check752 : (List.range' 0 752).filter keep = part752 :=
  partial_list (a:=736) (b:=16) check736 (by decide +kernel)
private def part764 := part752 ++ [757,761]
set_option maxRecDepth 20000 in
private theorem check764 : (List.range' 0 764).filter keep = part764 :=
  partial_list (a:=752) (b:=12) check752 (by decide +kernel)
private theorem primes_eq_filtered :
    primes = (List.range 764).filter (fun p => decide (5 < p ∧ p.Prime)) := by
  have same : keep = (fun p => decide (5 < p ∧ p.Prime)) := by
    funext p
    by_cases h : 5 < p
    · have h2 : 2 ≤ p := by omega
      simp [keep,h,Nat.prime_def_minFac,h2]
    · simp [keep,h]
  rw [← same]
  rw [List.range_eq_range']
  exact check764.symm
private theorem root_cover : OMA.FourthH4.CardCases.pool = (range 132).image root := by
  have length : primes.length = 132 := rfl
  ext p
  have early : p ∈ OMA.FourthH4.CardCases.pool ↔ p ∈ primes := by
    rw [primes_eq_filtered]
    simp [OMA.FourthH4.CardCases.pool]
  rw [early,mem_image]
  constructor
  · intro hp
    obtain ⟨i,hi,hp⟩ := List.mem_iff_getElem.mp hp
    exact ⟨i,mem_range.mpr (by omega),by simpa [root,hi] using hp⟩
  · rintro ⟨i,hi,rfl⟩
    have hi' : i < primes.length := by simpa [length] using mem_range.mp hi
    exact List.mem_iff_getElem.mpr ⟨i,hi',by simp [root,hi']⟩

private theorem primes_distinct : primes.Nodup := primes_eq_filtered.symm ▸ (List.nodup_range.filter _)
private theorem root_injective : Set.InjOn root (↑(range 132) : Set ℕ) := by
  intro i hi j hj h
  have ia : i < primes.length := mem_range.mp hi
  have ja : j < primes.length := mem_range.mp hj
  apply (primes_distinct.getElem_inj_iff (i:=i) (j:=j) (hi:=ia) (hj:=ja)).mp
  simpa [root,ia,ja] using h
set_option maxRecDepth 20000 in
private theorem root_weights : ∀ i : Fin 132, (root i)^4/240 = w i := by decide +kernel

private theorem index_reach (k q : ℕ) :
    FourthQuotientCount.Reach w (range 132) k q ↔ OMA.FourthH4.CardCases.Reach k q := by
  have facts (T : Finset ℕ) (hT : T ⊆ range 132) :
      (T.image root).card = T.card ∧ (∑ p ∈ T.image root, p^4/240) = ∑ i ∈ T, w i := by
    have inj : Set.InjOn root (↑T : Set ℕ) := fun _ a _ b e => root_injective (hT a) (hT b) e
    refine ⟨card_image_of_injOn inj, ?_⟩
    rw [sum_image inj]
    exact sum_congr rfl (fun i hi => root_weights ⟨i,mem_range.mp (hT hi)⟩)
  constructor
  · rintro ⟨T,hT,hk,hq⟩
    refine ⟨T.image root,?_,(facts T hT).1.trans hk,(facts T hT).2.trans hq⟩
    rw [root_cover]
    exact image_subset_image hT
  · rintro ⟨S,hS,hk,hq⟩
    rw [root_cover] at hS
    obtain ⟨T,hT,rfl⟩ := subset_image_iff.mp hS
    exact ⟨T,hT,(facts T hT).1.symm.trans hk,(facts T hT).2.symm.trans hq⟩

def joinedBits (j low high : ℕ) : ℕ :=
  (low <<< (s j+2)) ||| (high <<< s (48+j))

set_option maxRecDepth 20000 in
private theorem third_floor : ∀ j : Fin 8, 388418762 ≤ s (64+j.val) := by decide +kernel

private theorem joined_iff {j u low high q : ℕ} (hj : j ≤ 7) (hu : u ≤ 388418762)
    (small : V 132 j (u-2) low) (middle : V 132 (48+j) u high) (hq : q < u) :
    (joinedBits j low high).testBit q = true ↔ OMA.S_oeis_a121571.Rep (240*q+145+j) := by
  have low_case :
      (s j+2 ≤ q ∧ low.testBit (q-(s j+2)) = true) ↔
      (2 ≤ q ∧ FourthQuotientCount.Reach w (range 132) j (q-2)) := by
    by_cases h : 2 ≤ q
    · rw [← small (q-2) (by omega)]
      have eq : q-(s j+2)=q-2-s j := by omega
      simp only [Hit,eq,h,true_and]
      constructor
      · exact fun p => ⟨by omega,p.2⟩
      · exact fun p => ⟨by omega,p.2⟩
    · have z : ¬ s j+2 ≤ q := by omega
      simp [h,z]
  have mid := middle q hq
  have no : ¬ FourthQuotientCount.Reach w (range 132) (64+j) q := by
    intro h
    have := min_w (by decide) h
    have floor := third_floor ⟨j,by omega⟩
    change 388418762 ≤ s (64+j) at floor
    omega
  rw [OMA.FourthH4.CardCases.rep_iff_reach _ _ hj (by omega),
    ← index_reach, ← index_reach, ← index_reach]
  simp only [joinedBits,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,ge_iff_le,low_case,no,or_false]
  exact or_congr Iff.rfl mid
private theorem plainKeep {n k z u a : ℕ} (p : V n (k+1) u a)
    (h : n ≤ 132 ∧ z ≤ u ∧ (0=0 ∨ z ≤ s (k+1)+0) ∧ z ≤ s k+w n) :
    V (n+1) (k+1) z a := by
  simpa only [cutOpt, ite_true] using keepRow 0 p h

private theorem plainTake {n k z v a : ℕ} (p : V n k v a)
    (h : n < k+1 ∧ z ≤ v+w n ∧ (0=0 ∨ z-w n ≤ s k+0) ∧ s k+w n=s (k+1)+0) :
    V (n+1) (k+1) z a := by
  simpa only [cutOpt, shiftOpt, ite_true] using takeRow 0 0 p h

private theorem plainCrop {n k z u a : ℕ} (t : ℕ)
    (p : V n (k+1) u a)     (h : n ≤ 132 ∧ z ≤ u ∧ (t+1=0 ∨ z ≤ s (k+1)+(t+1)) ∧ z ≤ s k+w n) :
    V (n+1) (k+1) z (h4Crop a (t+1)) := by
  simpa [cutOpt,trim,h4Crop] using keepRow (t+1) p h

private theorem plainMerge00 {n k z u v a c : ℕ} (d : ℕ)
    (p : V n (k+1) u a) (q : V n k v c)
        (h : z ≤ u ∧ z ≤ v+w n ∧ (0=0 ∨ z ≤ s (k+1)+0) ∧ (0=0 ∨ z-w n ≤ s k+0) ∧ s k+w n=s (k+1)+d) :
    V (n+1) (k+1) z (a ||| (c <<< d)) := by
  simpa [cutOpt,shiftOpt_eq,trim,h4Crop] using addRows 0 0 d p q h

private theorem plainMerge01 {n k z u v a c : ℕ} (b : ℕ) (d : ℕ)
    (p : V n (k+1) u a) (q : V n k v c)
        (h : z ≤ u ∧ z ≤ v+w n ∧ (0=0 ∨ z ≤ s (k+1)+0) ∧ ((b+1)=0 ∨ z-w n ≤ s k+(b+1)) ∧ s k+w n=s (k+1)+d) :
    V (n+1) (k+1) z (a ||| ((h4Crop c (b+1)) <<< d)) := by
  simpa [cutOpt,shiftOpt_eq,trim,h4Crop] using addRows 0 (b+1) d p q h

private theorem plainMerge10 {n k z u v a c : ℕ} (t : ℕ) (d : ℕ)
    (p : V n (k+1) u a) (q : V n k v c)
        (h : z ≤ u ∧ z ≤ v+w n ∧ ((t+1)=0 ∨ z ≤ s (k+1)+(t+1)) ∧ (0=0 ∨ z-w n ≤ s k+0) ∧ s k+w n=s (k+1)+d) :
    V (n+1) (k+1) z ((h4Crop a (t+1)) ||| (c <<< d)) := by
  simpa [cutOpt,shiftOpt_eq,trim,h4Crop] using addRows (t+1) 0 d p q h

private theorem plainMerge11 {n k z u v a c : ℕ} (t : ℕ) (b : ℕ) (d : ℕ)
    (p : V n (k+1) u a) (q : V n k v c)
        (h : z ≤ u ∧ z ≤ v+w n ∧ ((t+1)=0 ∨ z ≤ s (k+1)+(t+1)) ∧ ((b+1)=0 ∨ z-w n ≤ s k+(b+1)) ∧ s k+w n=s (k+1)+d) :
    V (n+1) (k+1) z ((h4Crop a (t+1)) ||| ((h4Crop c (b+1)) <<< d)) := by
  simpa [cutOpt,shiftOpt_eq,trim,h4Crop] using addRows (t+1) (b+1) d p q h

section
variable {x : ℕ} (h : x=1)
include h
private theorem L0_0 : V 0 0 388413566 x := seedZero h
private theorem L1_0 : V 1 0 388409728 x := seedZero h
private theorem L1_1 : V 1 1 388413576 x := plainTake (L0_0 h) (by decide)
private theorem L2_0 : V 2 0 388401980 x := seedZero h
private theorem L2_1 : V 2 1 388409789 (h4l2_1 x) := plainMerge00 51 (L1_1 h) (L1_0 h) (by decide)
private theorem L2_2 : V 2 2 388413637 x := plainTake (L1_1 h) (by decide)
private theorem L3_0 : V 3 0 388390325 x := seedZero h
private theorem L3_1 : V 3 1 388402099 (h4l3_1 x) := plainMerge00 109 (L2_1 h) (L2_0 h) (by decide)
private theorem L3_2 : V 3 2 388409908 (h4l3_2 x) := plainMerge00 58 (L2_2 h) (L2_1 h) (by decide)
private theorem L3_3 : V 3 3 388413756 x := plainTake (L2_2 h) (by decide)
private theorem L4_0 : V 4 0 388376428 x := seedZero h
private theorem L4_1 : V 4 1 388390673 (h4l4_1 x) := plainMerge00 338 (L3_1 h) (L3_0 h) (by decide)
private theorem L4_2 : V 4 2 388402447 (h4l4_2 x) := plainMerge00 287 (L3_2 h) (L3_1 h) (by decide)
private theorem L4_3 : V 4 3 388410256 (h4l4_3 x) := plainMerge00 229 (L3_3 h) (L3_2 h) (by decide)
private theorem L4_4 : V 4 4 388414104 x := plainTake (L3_3 h) (by decide)
private theorem L5_0 : V 5 0 388356639 x := seedZero h
private theorem L5_1 : V 5 1 388376971 (h4l5_1 x) := plainMerge00 533 (L4_1 h) (L4_0 h) (by decide)
private theorem L5_2 : V 5 2 388391216 (h4l5_2 x) := plainMerge00 482 (L4_2 h) (L4_1 h) (by decide)
private theorem L5_3 : V 5 3 388402990 (h4l5_3 x) := plainMerge00 424 (L4_3 h) (L4_2 h) (by decide)
private theorem L5_4 : V 5 4 388410799 (h4l5_4 x) := plainMerge00 195 (L4_4 h) (L4_3 h) (by decide)
private theorem L5_5 : V 5 5 388414647 x := plainTake (L4_4 h) (by decide)
private theorem L6_0 : V 6 0 388324928 x := seedZero h
private theorem L6_1 : V 6 1 388357805 (h4l6_1 x) := plainMerge00 1156 (L5_1 h) (L5_0 h) (by decide)
private theorem L6_2 : V 6 2 388378137 (h4l6_2 x) := plainMerge00 1105 (L5_2 h) (L5_1 h) (by decide)
private theorem L6_3 : V 6 3 388392382 (h4l6_3 x) := plainMerge00 1047 (L5_3 h) (L5_2 h) (by decide)
private theorem L6_4 : V 6 4 388404156 (h4l6_4 x) := plainMerge00 818 (L5_4 h) (L5_3 h) (by decide)
private theorem L6_5 : V 6 5 388411965 (h4l6_5 x) := plainMerge00 623 (L5_5 h) (L5_4 h) (by decide)
private theorem L6_6 : V 6 6 388415813 x := plainTake (L5_5 h) (by decide)
private theorem L7_0 : V 7 0 388277386 x := seedZero h
private theorem L7_1 : V 7 1 388327875 (h4l7_1 x) := plainMerge00 2937 (L6_1 h) (L6_0 h) (by decide)
private theorem L7_2 : V 7 2 388360752 (h4l7_2 x) := plainMerge00 2886 (L6_2 h) (L6_1 h) (by decide)
private theorem L7_3 : V 7 3 388381084 (h4l7_3 x) := plainMerge00 2828 (L6_3 h) (L6_2 h) (by decide)
private theorem L7_4 : V 7 4 388395329 (h4l7_4 x) := plainMerge00 2599 (L6_4 h) (L6_3 h) (by decide)
private theorem L7_5 : V 7 5 388407103 (h4l7_5 x) := plainMerge00 2404 (L6_5 h) (L6_4 h) (by decide)
private theorem L7_6 : V 7 6 388414912 (h4l7_6 x) := plainMerge00 1781 (L6_6 h) (L6_5 h) (by decide)
private theorem L7_7 : V 7 7 388418760 x := plainTake (L6_6 h) (by decide)
private theorem L8_0 : V 8 0 388223543 x := seedZero h
private theorem L8_1 : V 8 1 388281234 (h4l8_1 x) := plainMerge00 3838 (L7_1 h) (L7_0 h) (by decide)
private theorem L8_2 : V 8 2 388331723 (h4l8_2 x) := plainMerge00 3787 (L7_2 h) (L7_1 h) (by decide)
private theorem L8_3 : V 8 3 388364600 (h4l8_3 x) := plainMerge00 3729 (L7_3 h) (L7_2 h) (by decide)
private theorem L8_4 : V 8 4 388384932 (h4l8_4 x) := plainMerge00 3500 (L7_4 h) (L7_3 h) (by decide)
private theorem L8_5 : V 8 5 388399177 (h4l8_5 x) := plainMerge00 3305 (L7_5 h) (L7_4 h) (by decide)
private theorem L8_6 : V 8 6 388410951 (h4l8_6 x) := plainMerge00 2682 (L7_6 h) (L7_5 h) (by decide)
private theorem L8_7 : V 8 7 388418760 (h4l8_7 x) := plainMerge00 901 (L7_7 h) (L7_6 h) (by decide)
private theorem L9_0 : V 9 0 388147389 x := seedZero h
private theorem L9_1 : V 9 1 388231352 (h4l9_1 x) := plainMerge00 7799 (L8_1 h) (L8_0 h) (by decide)
private theorem L9_2 : V 9 2 388289043 (h4l9_2 x) := plainMerge00 7748 (L8_2 h) (L8_1 h) (by decide)
private theorem L9_3 : V 9 3 388339532 (h4l9_3 x) := plainMerge00 7690 (L8_3 h) (L8_2 h) (by decide)
private theorem L9_4 : V 9 4 388372409 (h4l9_4 x) := plainMerge00 7461 (L8_4 h) (L8_3 h) (by decide)
private theorem L9_5 : V 9 5 388392741 (h4l9_5 x) := plainMerge00 7266 (L8_5 h) (L8_4 h) (by decide)
private theorem L9_6 : V 9 6 388406986 (h4l9_6 x) := plainMerge00 6643 (L8_6 h) (L8_5 h) (by decide)
private theorem L9_7 : V 9 7 388418760 (h4l9_7 x) := plainMerge00 4862 (L8_7 h) (L8_6 h) (by decide)
private theorem L10_0 : V 10 0 388053281 x := seedZero h
private theorem L10_1 : V 10 1 388159163 (h4l10_1 x) := plainMerge00 11764 (L9_1 h) (L9_0 h) (by decide)
private theorem L10_2 : V 10 2 388243126 (h4l10_2 x) := plainMerge00 11713 (L9_2 h) (L9_1 h) (by decide)
private theorem L10_3 : V 10 3 388300817 (h4l10_3 x) := plainMerge00 11655 (L9_3 h) (L9_2 h) (by decide)
private theorem L10_4 : V 10 4 388351306 (h4l10_4 x) := plainMerge00 11426 (L9_4 h) (L9_3 h) (by decide)
private theorem L10_5 : V 10 5 388384183 (h4l10_5 x) := plainMerge00 11231 (L9_5 h) (L9_4 h) (by decide)
private theorem L10_6 : V 10 6 388404515 (h4l10_6 x) := plainMerge00 10608 (L9_6 h) (L9_5 h) (by decide)
private theorem L10_7 : V 10 7 388418760 (h4l10_7 x) := plainMerge00 8827 (L9_7 h) (L9_6 h) (by decide)
private theorem L11_0 : V 11 0 387949200 x := seedZero h
private theorem L11_1 : V 11 1 388067526 (h4l11_1 x) := plainMerge00 14235 (L10_1 h) (L10_0 h) (by decide)
private theorem L11_2 : V 11 2 388173408 (h4l11_2 x) := plainMerge00 14184 (L10_2 h) (L10_1 h) (by decide)
private theorem L11_3 : V 11 3 388257371 (h4l11_3 x) := plainMerge00 14126 (L10_3 h) (L10_2 h) (by decide)
private theorem L11_4 : V 11 4 388315062 (h4l11_4 x) := plainMerge00 13897 (L10_4 h) (L10_3 h) (by decide)
private theorem L11_5 : V 11 5 388365551 (h4l11_5 x) := plainMerge00 13702 (L10_5 h) (L10_4 h) (by decide)
private theorem L11_6 : V 11 6 388398428 (h4l11_6 x) := plainMerge00 13079 (L10_6 h) (L10_5 h) (by decide)
private theorem L11_7 : V 11 7 388418760 (h4l11_7 x) := plainMerge00 11298 (L10_7 h) (L10_6 h) (by decide)
private theorem L12_0 : V 12 0 387807240 x := seedZero h
private theorem L12_1 : V 12 1 387969532 (h4l12_1 x) := plainMerge00 20322 (L11_1 h) (L11_0 h) (by decide)
private theorem L12_2 : V 12 2 388087858 (h4l12_2 x) := plainMerge00 20271 (L11_2 h) (L11_1 h) (by decide)
private theorem L12_3 : V 12 3 388193740 (h4l12_3 x) := plainMerge00 20213 (L11_3 h) (L11_2 h) (by decide)
private theorem L12_4 : V 12 4 388277703 (h4l12_4 x) := plainMerge00 19984 (L11_4 h) (L11_3 h) (by decide)
private theorem L12_5 : V 12 5 388335394 (h4l12_5 x) := plainMerge00 19789 (L11_5 h) (L11_4 h) (by decide)
private theorem L12_6 : V 12 6 388385883 (h4l12_6 x) := plainMerge00 19166 (L11_6 h) (L11_5 h) (by decide)
private theorem L12_7 : V 12 7 388418760 (h4l12_7 x) := plainMerge00 17385 (L11_7 h) (L11_6 h) (by decide)
private theorem L13_0 : V 13 0 387642374 x := seedZero h
private theorem L13_1 : V 13 1 387840117 (h4l13_1 x) := plainMerge00 32867 (L12_1 h) (L12_0 h) (by decide)
private theorem L13_2 : V 13 2 388002409 (h4l13_2 x) := plainMerge00 32816 (L12_2 h) (L12_1 h) (by decide)
private theorem L13_3 : V 13 3 388120735 (h4l13_3 x) := plainMerge00 32758 (L12_3 h) (L12_2 h) (by decide)
private theorem L13_4 : V 13 4 388226617 (h4l13_4 x) := plainMerge00 32529 (L12_4 h) (L12_3 h) (by decide)
private theorem L13_5 : V 13 5 388310580 (h4l13_5 x) := plainMerge00 32334 (L12_5 h) (L12_4 h) (by decide)
private theorem L13_6 : V 13 6 388368271 (h4l13_6 x) := plainMerge00 31711 (L12_6 h) (L12_5 h) (by decide)
private theorem L13_7 : V 13 7 388418760 (h4l13_7 x) := plainMerge00 29930 (L12_7 h) (L12_6 h) (by decide)
private theorem L14_0 : V 14 0 387431437 x := seedZero h
private theorem L14_1 : V 14 1 387692863 (h4l14_1 x) := plainMerge00 50479 (L13_1 h) (L13_0 h) (by decide)
private theorem L14_2 : V 14 2 387890606 (h4l14_2 x) := plainMerge00 50428 (L13_2 h) (L13_1 h) (by decide)
private theorem L14_3 : V 14 3 388052898 (h4l14_3 x) := plainMerge00 50370 (L13_3 h) (L13_2 h) (by decide)
private theorem L14_4 : V 14 4 388171224 (h4l14_4 x) := plainMerge00 50141 (L13_4 h) (L13_3 h) (by decide)
private theorem L14_5 : V 14 5 388277106 (h4l14_5 x) := plainMerge00 49946 (L13_5 h) (L13_4 h) (by decide)
private theorem L14_6 : V 14 6 388361069 (h4l14_6 x) := plainMerge00 49323 (L13_6 h) (L13_5 h) (by decide)
private theorem L14_7 : V 14 7 388418760 (h4l14_7 x) := plainMerge00 47542 (L13_7 h) (L13_6 h) (by decide)
private theorem L15_0 : V 15 0 387120256 x := seedZero h
private theorem L15_1 : V 15 1 387489128 (h4l15_1 x) := plainMerge00 57681 (L14_1 h) (L14_0 h) (by decide)
private theorem L15_2 : V 15 2 387750554 (h4l15_2 x) := plainMerge00 57630 (L14_2 h) (L14_1 h) (by decide)
private theorem L15_3 : V 15 3 387948297 (h4l15_3 x) := plainMerge00 57572 (L14_3 h) (L14_2 h) (by decide)
private theorem L15_4 : V 15 4 388110589 (h4l15_4 x) := plainMerge00 57343 (L14_4 h) (L14_3 h) (by decide)
private theorem L15_5 : V 15 5 388228915 (h4l15_5 x) := plainMerge00 57148 (L14_5 h) (L14_4 h) (by decide)
private theorem L15_6 : V 15 6 388334797 (h4l15_6 x) := plainMerge00 56525 (L14_6 h) (L14_5 h) (by decide)
private theorem L15_7 : V 15 7 388418760 (h4l15_7 x) := plainMerge00 54744 (L14_7 h) (L14_6 h) (by decide)
private theorem L16_0 : V 16 0 386770634 x := seedZero h
private theorem L16_1 : V 16 1 387204219 (h4l16_1 x) := plainMerge00 83953 (L15_1 h) (L15_0 h) (by decide)
private theorem L16_2 : V 16 2 387573091 (h4l16_2 x) := plainMerge00 83902 (L15_2 h) (L15_1 h) (by decide)
private theorem L16_3 : V 16 3 387834517 (h4l16_3 x) := plainMerge00 83844 (L15_3 h) (L15_2 h) (by decide)
private theorem L16_4 : V 16 4 388032260 (h4l16_4 x) := plainMerge00 83615 (L15_4 h) (L15_3 h) (by decide)
private theorem L16_5 : V 16 5 388194552 (h4l16_5 x) := plainMerge00 83420 (L15_5 h) (L15_4 h) (by decide)
private theorem L16_6 : V 16 6 388312878 (h4l16_6 x) := plainMerge00 82797 (L15_6 h) (L15_5 h) (by decide)
private theorem L16_7 : V 16 7 388418760 (h4l16_7 x) := plainMerge00 81016 (L15_7 h) (L15_6 h) (by decide)
private theorem L17_0 : V 17 0 386407554 x := seedZero h
private theorem L17_1 : V 17 1 386876516 (h4l17_1 x) := plainMerge00 105872 (L16_1 h) (L16_0 h) (by decide)
private theorem L17_2 : V 17 2 387310101 (h4l17_2 x) := plainMerge00 105821 (L16_2 h) (L16_1 h) (by decide)
private theorem L17_3 : V 17 3 387678973 (h4l17_3 x) := plainMerge00 105763 (L16_3 h) (L16_2 h) (by decide)
private theorem L17_4 : V 17 4 387940399 (h4l17_4 x) := plainMerge00 105534 (L16_4 h) (L16_3 h) (by decide)
private theorem L17_5 : V 17 5 388138142 (h4l17_5 x) := plainMerge00 105339 (L16_5 h) (L16_4 h) (by decide)
private theorem L17_6 : V 17 6 388300434 (h4l17_6 x) := plainMerge00 104716 (L16_6 h) (L16_5 h) (by decide)
private theorem L17_7 : V 17 7 388418760 (h4l17_7 x) := plainMerge00 102935 (L16_7 h) (L16_6 h) (by decide)
private theorem L18_0 : V 18 0 385979715 x := seedZero h
private theorem L18_1 : V 18 1 386525880 (h4l18_1 x) := plainMerge00 118316 (L17_1 h) (L17_0 h) (by decide)
private theorem L18_2 : V 18 2 386994842 (h4l18_2 x) := plainMerge00 118265 (L17_2 h) (L17_1 h) (by decide)
private theorem L18_3 : V 18 3 387428427 (h4l18_3 x) := plainMerge00 118207 (L17_3 h) (L17_2 h) (by decide)
private theorem L18_4 : V 18 4 387797299 (h4l18_4 x) := plainMerge00 117978 (L17_4 h) (L17_3 h) (by decide)
private theorem L18_5 : V 18 5 388058725 (h4l18_5 x) := plainMerge00 117783 (L17_5 h) (L17_4 h) (by decide)
private theorem L18_6 : V 18 6 388256468 (h4l18_6 x) := plainMerge00 117160 (L17_6 h) (L17_5 h) (by decide)
private theorem L18_7 : V 18 7 388418760 (h4l18_7 x) := plainMerge00 115379 (L17_7 h) (L17_6 h) (by decide)
private theorem L19_0 : V 19 0 385553848 x := seedZero h
private theorem L19_1 : V 19 1 386142007 (h4l19_1 x) := plainMerge00 162282 (L18_1 h) (L18_0 h) (by decide)
private theorem L19_2 : V 19 2 386688172 (h4l19_2 x) := plainMerge00 162231 (L18_2 h) (L18_1 h) (by decide)
private theorem L19_3 : V 19 3 387157134 (h4l19_3 x) := plainMerge00 162173 (L18_3 h) (L18_2 h) (by decide)
private theorem L19_4 : V 19 4 387590719 (h4l19_4 x) := plainMerge00 161944 (L18_4 h) (L18_3 h) (by decide)
private theorem L19_5 : V 19 5 387959591 (h4l19_5 x) := plainMerge00 161749 (L18_5 h) (L18_4 h) (by decide)
private theorem L19_6 : V 19 6 388221017 (h4l19_6 x) := plainMerge00 161126 (L18_6 h) (L18_5 h) (by decide)
private theorem L19_7 : V 19 7 388418760 (h4l19_7 x) := plainMerge00 159345 (L18_7 h) (L18_6 h) (by decide)
private theorem L20_0 : V 20 0 385072227 x := seedZero h
private theorem L20_1 : V 20 1 385751591 (h4l20_1 x) := plainMerge00 197733 (L19_1 h) (L19_0 h) (by decide)
private theorem L20_2 : V 20 2 386339750 (h4l20_2 x) := plainMerge00 197682 (L19_2 h) (L19_1 h) (by decide)
private theorem L20_3 : V 20 3 386885915 (h4l20_3 x) := plainMerge00 197624 (L19_3 h) (L19_2 h) (by decide)
private theorem L20_4 : V 20 4 387354877 (h4l20_4 x) := plainMerge00 197395 (L19_4 h) (L19_3 h) (by decide)
private theorem L20_5 : V 20 5 387788462 (h4l20_5 x) := plainMerge00 197200 (L19_5 h) (L19_4 h) (by decide)
private theorem L20_6 : V 20 6 388157334 (h4l20_6 x) := plainMerge00 196577 (L19_6 h) (L19_5 h) (by decide)
private theorem L20_7 : V 20 7 388418760 (h4l20_7 x) := plainMerge00 194796 (L19_7 h) (L19_6 h) (by decide)
private theorem L21_0 : V 21 0 384249717 x := seedZero h
private theorem L21_1 : V 21 1 385333653 (h4l21_1 x) := plainMerge00 261416 (L20_1 h) (L20_0 h) (by decide)
private theorem L21_2 : V 21 2 386013017 (h4l21_2 x) := plainMerge00 261365 (L20_2 h) (L20_1 h) (by decide)
private theorem L21_3 : V 21 3 386601176 (h4l21_3 x) := plainMerge00 261307 (L20_3 h) (L20_2 h) (by decide)
private theorem L21_4 : V 21 4 387147341 (h4l21_4 x) := plainMerge00 261078 (L20_4 h) (L20_3 h) (by decide)
private theorem L21_5 : V 21 5 387616303 (h4l21_5 x) := plainMerge00 260883 (L20_5 h) (L20_4 h) (by decide)
private theorem L21_6 : V 21 6 388049888 (h4l21_6 x) := plainMerge00 260260 (L20_6 h) (L20_5 h) (by decide)
private theorem L21_7 : V 21 7 388418760 (h4l21_7 x) := plainMerge00 258479 (L20_7 h) (L20_6 h) (by decide)
private theorem L22_0 : V 22 0 383391506 x := seedZero h
private theorem L22_1 : V 22 1 384618589 (h4l22_1 x) := plainMerge00 368862 (L21_1 h) (L21_0 h) (by decide)
private theorem L22_2 : V 22 2 385702525 (h4l22_2 x) := plainMerge00 368811 (L21_2 h) (L21_1 h) (by decide)
private theorem L22_3 : V 22 3 386381889 (h4l22_3 x) := plainMerge00 368753 (L21_3 h) (L21_2 h) (by decide)
private theorem L22_4 : V 22 4 386970048 (h4l22_4 x) := plainMerge00 368524 (L21_4 h) (L21_3 h) (by decide)
private theorem L22_5 : V 22 5 387516213 (h4l22_5 x) := plainMerge00 368329 (L21_5 h) (L21_4 h) (by decide)
private theorem L22_6 : V 22 6 387985175 (h4l22_6 x) := plainMerge00 367706 (L21_6 h) (L21_5 h) (by decide)
private theorem L22_7 : V 22 7 388418760 (h4l22_7 x) := plainMerge00 365925 (L21_7 h) (L21_6 h) (by decide)
private theorem L23_0 : V 23 0 382357277 x := seedZero h
private theorem L23_1 : V 23 1 383825091 (h4l23_1 x) := plainMerge00 433575 (L22_1 h) (L22_0 h) (by decide)
private theorem L23_2 : V 23 2 385052174 (h4l23_2 x) := plainMerge00 433524 (L22_2 h) (L22_1 h) (by decide)
private theorem L23_3 : V 23 3 386136110 (h4l23_3 x) := plainMerge00 433466 (L22_3 h) (L22_2 h) (by decide)
private theorem L23_4 : V 23 4 386815474 (h4l23_4 x) := plainMerge00 433237 (L22_4 h) (L22_3 h) (by decide)
private theorem L23_5 : V 23 5 387403633 (h4l23_5 x) := plainMerge00 433042 (L22_5 h) (L22_4 h) (by decide)
private theorem L23_6 : V 23 6 387949798 (h4l23_6 x) := plainMerge00 432419 (L22_6 h) (L22_5 h) (by decide)
private theorem L23_7 : V 23 7 388418760 (h4l23_7 x) := plainMerge00 430638 (L22_7 h) (L22_6 h) (by decide)
private theorem L24_0 : V 24 0 381270818 x := seedZero h
private theorem L24_1 : V 24 1 382826239 (h4l24_1 x) := plainMerge00 468952 (L23_1 h) (L23_0 h) (by decide)
private theorem L24_2 : V 24 2 384294053 (h4l24_2 x) := plainMerge00 468901 (L23_2 h) (L23_1 h) (by decide)
private theorem L24_3 : V 24 3 385521136 (h4l24_3 x) := plainMerge00 468843 (L23_3 h) (L23_2 h) (by decide)
private theorem L24_4 : V 24 4 386605072 (h4l24_4 x) := plainMerge00 468614 (L23_4 h) (L23_3 h) (by decide)
private theorem L24_5 : V 24 5 387284436 (h4l24_5 x) := plainMerge00 468419 (L23_5 h) (L23_4 h) (by decide)
private theorem L24_6 : V 24 6 387872595 (h4l24_6 x) := plainMerge00 467796 (L23_6 h) (L23_5 h) (by decide)
private theorem L24_7 : V 24 7 388418760 (h4l24_7 x) := plainMerge00 466015 (L23_7 h) (L23_6 h) (by decide)
private theorem L25_0 : V 25 0 379763298 x := seedZero h
private theorem L25_1 : V 25 1 381816983 (h4l25_1 x) := plainMerge00 546155 (L24_1 h) (L24_0 h) (by decide)
private theorem L25_2 : V 25 2 383372404 (h4l25_2 x) := plainMerge00 546104 (L24_2 h) (L24_1 h) (by decide)
private theorem L25_3 : V 25 3 384840218 (h4l25_3 x) := plainMerge00 546046 (L24_3 h) (L24_2 h) (by decide)
private theorem L25_4 : V 25 4 386067301 (h4l25_4 x) := plainMerge00 545817 (L24_4 h) (L24_3 h) (by decide)
private theorem L25_5 : V 25 5 387151237 (h4l25_5 x) := plainMerge00 545622 (L24_5 h) (L24_4 h) (by decide)
private theorem L25_6 : V 25 6 387830601 (h4l25_6 x) := plainMerge00 544999 (L24_6 h) (L24_5 h) (by decide)
private theorem L25_7 : V 25 7 388418760 (h4l25_7 x) := plainMerge00 543218 (L24_7 h) (L24_6 h) (by decide)
private theorem L26_0 : V 26 0 378185267 x := seedZero h
private theorem L26_1 : V 26 1 380351457 (h4l26_1 x) := plainMerge00 588149 (L25_1 h) (L25_0 h) (by decide)
private theorem L26_2 : V 26 2 382405142 (h4l26_2 x) := plainMerge00 588098 (L25_2 h) (L25_1 h) (by decide)
private theorem L26_3 : V 26 3 383960563 (h4l26_3 x) := plainMerge00 588040 (L25_3 h) (L25_2 h) (by decide)
private theorem L26_4 : V 26 4 385428377 (h4l26_4 x) := plainMerge00 587811 (L25_4 h) (L25_3 h) (by decide)
private theorem L26_5 : V 26 5 386655460 (h4l26_5 x) := plainMerge00 587616 (L25_5 h) (L25_4 h) (by decide)
private theorem L26_6 : V 26 6 387739396 (h4l26_6 x) := plainMerge00 586993 (L25_6 h) (L25_5 h) (by decide)
private theorem L26_7 : V 26 7 388418760 (h4l26_7 x) := plainMerge00 585212 (L25_7 h) (L25_6 h) (by decide)
private theorem L27_0 : V 27 0 376333076 x := seedZero h
private theorem L27_1 : V 27 1 378864631 (h4l27_1 x) := plainMerge00 679354 (L26_1 h) (L26_0 h) (by decide)
private theorem L27_2 : V 27 2 381030821 (h4l27_2 x) := plainMerge00 679303 (L26_2 h) (L26_1 h) (by decide)
private theorem L27_3 : V 27 3 383084506 (h4l27_3 x) := plainMerge00 679245 (L26_3 h) (L26_2 h) (by decide)
private theorem L27_4 : V 27 4 384639927 (h4l27_4 x) := plainMerge00 679016 (L26_4 h) (L26_3 h) (by decide)
private theorem L27_5 : V 27 5 386107741 (h4l27_5 x) := plainMerge00 678821 (L26_5 h) (L26_4 h) (by decide)
private theorem L27_6 : V 27 6 387334824 (h4l27_6 x) := plainMerge00 678198 (L26_6 h) (L26_5 h) (by decide)
private theorem L27_7 : V 27 7 388418760 (h4l27_7 x) := plainMerge00 676417 (L26_7 h) (L26_6 h) (by decide)
private theorem L28_0 : V 28 0 374475713 x := seedZero h
private theorem L28_1 : V 28 1 377417012 (h4l28_1 x) := plainMerge00 1083926 (L27_1 h) (L27_0 h) (by decide)
private theorem L28_2 : V 28 2 379948567 (h4l28_2 x) := plainMerge00 1083875 (L27_2 h) (L27_1 h) (by decide)
private theorem L28_3 : V 28 3 382114757 (h4l28_3 x) := plainMerge00 1083817 (L27_3 h) (L27_2 h) (by decide)
private theorem L28_4 : V 28 4 384168442 (h4l28_4 x) := plainMerge00 1083588 (L27_4 h) (L27_3 h) (by decide)
private theorem L28_5 : V 28 5 385723863 (h4l28_5 x) := plainMerge00 1083393 (L27_5 h) (L27_4 h) (by decide)
private theorem L28_6 : V 28 6 387191677 (h4l28_6 x) := plainMerge00 1082770 (L27_6 h) (L27_5 h) (by decide)
private theorem L28_7 : V 28 7 388418760 (h4l28_7 x) := plainMerge00 1080989 (L27_7 h) (L27_6 h) (by decide)
private theorem L29_0 : V 29 0 372461978 x := seedZero h
private theorem L29_1 : V 29 1 375702796 (h4l29_1 x) := plainMerge00 1227073 (L28_1 h) (L28_0 h) (by decide)
private theorem L29_2 : V 29 2 378644095 (h4l29_2 x) := plainMerge00 1227022 (L28_2 h) (L28_1 h) (by decide)
private theorem L29_3 : V 29 3 381175650 (h4l29_3 x) := plainMerge00 1226964 (L28_3 h) (L28_2 h) (by decide)
private theorem L29_4 : V 29 4 383341840 (h4l29_4 x) := plainMerge00 1226735 (L28_4 h) (L28_3 h) (by decide)
private theorem L29_5 : V 29 5 385395525 (h4l29_5 x) := plainMerge00 1226540 (L28_5 h) (L28_4 h) (by decide)
private theorem L29_6 : V 29 6 386950946 (h4l29_6 x) := plainMerge00 1225917 (L28_6 h) (L28_5 h) (by decide)
private theorem L29_7 : V 29 7 388418760 (h4l29_7 x) := plainMerge00 1224136 (L28_7 h) (L28_6 h) (by decide)
private theorem L30_0 : V 30 0 370197521 x := seedZero h
private theorem L30_1 : V 30 1 373929792 (h4l30_1 x) := plainMerge00 1467804 (L29_1 h) (L29_0 h) (by decide)
private theorem L30_2 : V 30 2 377170610 (h4l30_2 x) := plainMerge00 1467753 (L29_2 h) (L29_1 h) (by decide)
private theorem L30_3 : V 30 3 380111909 (h4l30_3 x) := plainMerge00 1467695 (L29_3 h) (L29_2 h) (by decide)
private theorem L30_4 : V 30 4 382643464 (h4l30_4 x) := plainMerge00 1467466 (L29_4 h) (L29_3 h) (by decide)
private theorem L30_5 : V 30 5 384809654 (h4l30_5 x) := plainMerge00 1467271 (L29_5 h) (L29_4 h) (by decide)
private theorem L30_6 : V 30 6 386863339 (h4l30_6 x) := plainMerge00 1466648 (L29_6 h) (L29_5 h) (by decide)
private theorem L30_7 : V 30 7 388418760 (h4l30_7 x) := plainMerge00 1464867 (L29_7 h) (L29_6 h) (by decide)
private theorem L31_0 : V 31 0 367475335 x := seedZero h
private theorem L31_1 : V 31 1 371752942 (h4l31_1 x) := plainMerge00 1555411 (L30_1 h) (L30_0 h) (by decide)
private theorem L31_2 : V 31 2 375485213 (h4l31_2 x) := plainMerge00 1555360 (L30_2 h) (L30_1 h) (by decide)
private theorem L31_3 : V 31 3 378726031 (h4l31_3 x) := plainMerge00 1555302 (L30_3 h) (L30_2 h) (by decide)
private theorem L31_4 : V 31 4 381667330 (h4l31_4 x) := plainMerge00 1555073 (L30_4 h) (L30_3 h) (by decide)
private theorem L31_5 : V 31 5 384198885 (h4l31_5 x) := plainMerge00 1554878 (L30_5 h) (L30_4 h) (by decide)
private theorem L31_6 : V 31 6 386365075 (h4l31_6 x) := plainMerge00 1554255 (L30_6 h) (L30_5 h) (by decide)
private theorem L31_7 : V 31 7 388418760 (h4l31_7 x) := plainMerge00 1552474 (L30_7 h) (L30_6 h) (by decide)
private theorem L32_0 : V 32 0 365057007 x := seedZero h
private theorem L32_1 : V 32 1 369529020 (h4l32_1 x) := plainMerge00 2053675 (L31_1 h) (L31_0 h) (by decide)
private theorem L32_2 : V 32 2 373806627 (h4l32_2 x) := plainMerge00 2053624 (L31_2 h) (L31_1 h) (by decide)
private theorem L32_3 : V 32 3 377538898 (h4l32_3 x) := plainMerge00 2053566 (L31_3 h) (L31_2 h) (by decide)
private theorem L32_4 : V 32 4 380779716 (h4l32_4 x) := plainMerge00 2053337 (L31_4 h) (L31_3 h) (by decide)
private theorem L32_5 : V 32 5 383721015 (h4l32_5 x) := plainMerge00 2053142 (L31_5 h) (L31_4 h) (by decide)
private theorem L32_6 : V 32 6 386252570 (h4l32_6 x) := plainMerge00 2052519 (L31_6 h) (L31_5 h) (by decide)
private theorem L32_7 : V 32 7 388418760 (h4l32_7 x) := plainMerge00 2050738 (L31_7 h) (L31_6 h) (by decide)
private theorem L33_0 : V 33 0 361677933 x := seedZero h
private theorem L33_1 : V 33 1 367223197 (h4l33_1 x) := plainMerge00 2166180 (L32_1 h) (L32_0 h) (by decide)
private theorem L33_2 : V 33 2 371695210 (h4l33_2 x) := plainMerge00 2166129 (L32_2 h) (L32_1 h) (by decide)
private theorem L33_3 : V 33 3 375972817 (h4l33_3 x) := plainMerge00 2166071 (L32_3 h) (L32_2 h) (by decide)
private theorem L33_4 : V 33 4 379705088 (h4l33_4 x) := plainMerge00 2165842 (L32_4 h) (L32_3 h) (by decide)
private theorem L33_5 : V 33 5 382945906 (h4l33_5 x) := plainMerge00 2165647 (L32_5 h) (L32_4 h) (by decide)
private theorem L33_6 : V 33 6 385887205 (h4l33_6 x) := plainMerge00 2165024 (L32_6 h) (L32_5 h) (by decide)
private theorem L33_7 : V 33 7 388418760 (h4l33_7 x) := plainMerge00 2163243 (L32_7 h) (L32_6 h) (by decide)
private theorem L34_0 : V 34 0 358428288 x := seedZero h
private theorem L34_1 : V 34 1 364209488 (h4l34_1 x) := plainMerge00 2531545 (L33_1 h) (L33_0 h) (by decide)
private theorem L34_2 : V 34 2 369754752 (h4l34_2 x) := plainMerge00 2531494 (L33_2 h) (L33_1 h) (by decide)
private theorem L34_3 : V 34 3 374226765 (h4l34_3 x) := plainMerge00 2531436 (L33_3 h) (L33_2 h) (by decide)
private theorem L34_4 : V 34 4 378504372 (h4l34_4 x) := plainMerge00 2531207 (L33_4 h) (L33_3 h) (by decide)
private theorem L34_5 : V 34 5 382236643 (h4l34_5 x) := plainMerge00 2531012 (L33_5 h) (L33_4 h) (by decide)
private theorem L34_6 : V 34 6 385477461 (h4l34_6 x) := plainMerge00 2530389 (L33_6 h) (L33_5 h) (by decide)
private theorem L34_7 : V 34 7 388418760 (h4l34_7 x) := plainMerge00 2528608 (L33_7 h) (L33_6 h) (by decide)
private theorem L35_0 : V 35 0 355094010 x := seedZero h
private theorem L35_1 : V 35 1 361369587 (h4l35_1 x) := plainMerge00 2941289 (L34_1 h) (L34_0 h) (by decide)
private theorem L35_2 : V 35 2 367150787 (h4l35_2 x) := plainMerge00 2941238 (L34_2 h) (L34_1 h) (by decide)
private theorem L35_3 : V 35 3 372696051 (h4l35_3 x) := plainMerge00 2941180 (L34_3 h) (L34_2 h) (by decide)
private theorem L35_4 : V 35 4 377168064 (h4l35_4 x) := plainMerge00 2940951 (L34_4 h) (L34_3 h) (by decide)
private theorem L35_5 : V 35 5 381445671 (h4l35_5 x) := plainMerge00 2940756 (L34_5 h) (L34_4 h) (by decide)
private theorem L35_6 : V 35 6 385177942 (h4l35_6 x) := plainMerge00 2940133 (L34_6 h) (L34_5 h) (by decide)
private theorem L35_7 : V 35 7 388418760 (h4l35_7 x) := plainMerge00 2938352 (L34_7 h) (L34_6 h) (by decide)
private theorem L36_0 : V 36 0 351800498 x := seedZero h
private theorem L36_1 : V 36 1 358334828 (h4l36_1 x) := plainMerge00 3240808 (L35_1 h) (L35_0 h) (by decide)
private theorem L36_2 : V 36 2 364610405 (h4l36_2 x) := plainMerge00 3240757 (L35_2 h) (L35_1 h) (by decide)
private theorem L36_3 : V 36 3 370391605 (h4l36_3 x) := plainMerge00 3240699 (L35_3 h) (L35_2 h) (by decide)
private theorem L36_4 : V 36 4 375936869 (h4l36_4 x) := plainMerge00 3240470 (L35_4 h) (L35_3 h) (by decide)
private theorem L36_5 : V 36 5 380408882 (h4l36_5 x) := plainMerge00 3240275 (L35_5 h) (L35_4 h) (by decide)
private theorem L36_6 : V 36 6 384686489 (h4l36_6 x) := plainMerge00 3239652 (L35_6 h) (L35_5 h) (by decide)
private theorem L36_7 : V 36 7 388418760 (h4l36_7 x) := plainMerge00 3237871 (L35_7 h) (L35_6 h) (by decide)
private theorem L37_0 : V 37 0 347273938 x := seedZero h
private theorem L37_1 : V 37 1 355532769 (h4l37_1 x) := plainMerge00 3732261 (L36_1 h) (L36_0 h) (by decide)
private theorem L37_2 : V 37 2 362067099 (h4l37_2 x) := plainMerge00 3732210 (L36_2 h) (L36_1 h) (by decide)
private theorem L37_3 : V 37 3 368342676 (h4l37_3 x) := plainMerge00 3732152 (L36_3 h) (L36_2 h) (by decide)
private theorem L37_4 : V 37 4 374123876 (h4l37_4 x) := plainMerge00 3731923 (L36_4 h) (L36_3 h) (by decide)
private theorem L37_5 : V 37 5 379669140 (h4l37_5 x) := plainMerge00 3731728 (L36_5 h) (L36_4 h) (by decide)
private theorem L37_6 : V 37 6 384141153 (h4l37_6 x) := plainMerge00 3731105 (L36_6 h) (L36_5 h) (by decide)
private theorem L37_7 : V 37 7 388418760 (h4l37_7 x) := plainMerge00 3729324 (L36_7 h) (L36_6 h) (by decide)
private theorem L38_0 : V 38 0 341247489 x := seedZero h
private theorem L38_1 : V 38 1 351551545 (h4l38_1 x) := plainMerge00 4277597 (L37_1 h) (L37_0 h) (by decide)
private theorem L38_2 : V 38 2 359810376 (h4l38_2 x) := plainMerge00 4277546 (L37_2 h) (L37_1 h) (by decide)
private theorem L38_3 : V 38 3 366344706 (h4l38_3 x) := plainMerge00 4277488 (L37_3 h) (L37_2 h) (by decide)
private theorem L38_4 : V 38 4 372620283 (h4l38_4 x) := plainMerge00 4277259 (L37_4 h) (L37_3 h) (by decide)
private theorem L38_5 : V 38 5 378401483 (h4l38_5 x) := plainMerge00 4277064 (L37_5 h) (L37_4 h) (by decide)
private theorem L38_6 : V 38 6 383946747 (h4l38_6 x) := plainMerge00 4276441 (L37_6 h) (L37_5 h) (by decide)
private theorem L38_7 : V 38 7 388418760 (h4l38_7 x) := plainMerge00 4274660 (L37_7 h) (L37_6 h) (by decide)
private theorem L39_0 : V 39 0 334656011 x := seedZero h
private theorem L39_1 : V 39 1 345719502 (h4l39_1 x) := plainMerge00 4472003 (L38_1 h) (L38_0 h) (by decide)
private theorem L39_2 : V 39 2 356023558 (h4l39_2 x) := plainMerge00 4471952 (L38_2 h) (L38_1 h) (by decide)
private theorem L39_3 : V 39 3 364282389 (h4l39_3 x) := plainMerge00 4471894 (L38_3 h) (L38_2 h) (by decide)
private theorem L39_4 : V 39 4 370816719 (h4l39_4 x) := plainMerge00 4471665 (L38_4 h) (L38_3 h) (by decide)
private theorem L39_5 : V 39 5 377092296 (h4l39_5 x) := plainMerge00 4471470 (L38_5 h) (L38_4 h) (by decide)
private theorem L39_6 : V 39 6 382873496 (h4l39_6 x) := plainMerge00 4470847 (L38_6 h) (L38_5 h) (by decide)
private theorem L39_7 : V 39 7 388418760 (h4l39_7 x) := plainMerge00 4469066 (L38_7 h) (L38_6 h) (by decide)
private theorem L40_0 : V 40 0 328742698 x := seedZero h
private theorem L40_1 : V 40 1 340201275 (h4l40_1 x) := plainMerge00 5545254 (L39_1 h) (L39_0 h) (by decide)
private theorem L40_2 : V 40 2 351264766 (h4l40_2 x) := plainMerge00 5545203 (L39_2 h) (L39_1 h) (by decide)
private theorem L40_3 : V 40 3 361568822 (h4l40_3 x) := plainMerge00 5545145 (L39_3 h) (L39_2 h) (by decide)
private theorem L40_4 : V 40 4 369827653 (h4l40_4 x) := plainMerge00 5544916 (L39_4 h) (L39_3 h) (by decide)
private theorem L40_5 : V 40 5 376361983 (h4l40_5 x) := plainMerge00 5544721 (L39_5 h) (L39_4 h) (by decide)
private theorem L40_6 : V 40 6 382637560 (h4l40_6 x) := plainMerge00 5544098 (L39_6 h) (L39_5 h) (by decide)
private theorem L40_7 : V 40 7 388418760 (h4l40_7 x) := plainMerge00 5542317 (L39_7 h) (L39_6 h) (by decide)
private theorem L41_0 : V 41 0 322243500 x := seedZero h
private theorem L41_1 : V 41 1 334523898 (h4l41_1 x) := plainMerge00 5781190 (L40_1 h) (L40_0 h) (by decide)
private theorem L41_2 : V 41 2 345982475 (h4l41_2 x) := plainMerge00 5781139 (L40_2 h) (L40_1 h) (by decide)
private theorem L41_3 : V 41 3 357045966 (h4l41_3 x) := plainMerge00 5781081 (L40_3 h) (L40_2 h) (by decide)
private theorem L41_4 : V 41 4 367350022 (h4l41_4 x) := plainMerge00 5780852 (L40_4 h) (L40_3 h) (by decide)
private theorem L41_5 : V 41 5 375608853 (h4l41_5 x) := plainMerge00 5780657 (L40_5 h) (L40_4 h) (by decide)
private theorem L41_6 : V 41 6 382143183 (h4l41_6 x) := plainMerge00 5780034 (L40_6 h) (L40_5 h) (by decide)
private theorem L41_7 : V 41 7 388418760 (h4l41_7 x) := plainMerge00 5778253 (L40_7 h) (L40_6 h) (by decide)
private theorem L42_0 : V 42 0 314924041 x := seedZero h
private theorem L42_1 : V 42 1 328519077 (h4l42_1 x) := plainMerge00 6275567 (L41_1 h) (L41_0 h) (by decide)
private theorem L42_2 : V 42 2 340799475 (h4l42_2 x) := plainMerge00 6275516 (L41_2 h) (L41_1 h) (by decide)
private theorem L42_3 : V 42 3 352258052 (h4l42_3 x) := plainMerge00 6275458 (L41_3 h) (L41_2 h) (by decide)
private theorem L42_4 : V 42 4 363321543 (h4l42_4 x) := plainMerge00 6275229 (L41_4 h) (L41_3 h) (by decide)
private theorem L42_5 : V 42 5 373625599 (h4l42_5 x) := plainMerge00 6275034 (L41_5 h) (L41_4 h) (by decide)
private theorem L42_6 : V 42 6 381884430 (h4l42_6 x) := plainMerge00 6274411 (L41_6 h) (L41_5 h) (by decide)
private theorem L42_7 : V 42 7 388418760 (h4l42_7 x) := plainMerge00 6272630 (L41_7 h) (L41_6 h) (by decide)
private theorem L43_0 : V 43 0 307402527 x := seedZero h
private theorem L43_1 : V 43 1 321458371 (h4l43_1 x) := plainMerge00 6534320 (L42_1 h) (L42_0 h) (by decide)
private theorem L43_2 : V 43 2 335053407 (h4l43_2 x) := plainMerge00 6534269 (L42_2 h) (L42_1 h) (by decide)
private theorem L43_3 : V 43 3 347333805 (h4l43_3 x) := plainMerge00 6534211 (L42_3 h) (L42_2 h) (by decide)
private theorem L43_4 : V 43 4 358792382 (h4l43_4 x) := plainMerge00 6533982 (L42_4 h) (L42_3 h) (by decide)
private theorem L43_5 : V 43 5 369855873 (h4l43_5 x) := plainMerge00 6533787 (L42_5 h) (L42_4 h) (by decide)
private theorem L43_6 : V 43 6 380159929 (h4l43_6 x) := plainMerge00 6533164 (L42_6 h) (L42_5 h) (by decide)
private theorem L43_7 : V 43 7 388418760 (h4l43_7 x) := plainMerge00 6531383 (L42_7 h) (L42_6 h) (by decide)
private theorem L44_0 : V 44 0 299123333 x := seedZero h
private theorem L44_1 : V 44 1 315661358 (h4l44_1 x) := plainMerge00 8258821 (L43_1 h) (L43_0 h) (by decide)
private theorem L44_2 : V 44 2 329717202 (h4l44_2 x) := plainMerge00 8258770 (L43_2 h) (L43_1 h) (by decide)
private theorem L44_3 : V 44 3 343312238 (h4l44_3 x) := plainMerge00 8258712 (L43_3 h) (L43_2 h) (by decide)
private theorem L44_4 : V 44 4 355592636 (h4l44_4 x) := plainMerge00 8258483 (L43_4 h) (L43_3 h) (by decide)
private theorem L44_5 : V 44 5 367051213 (h4l44_5 x) := plainMerge00 8258288 (L43_5 h) (L43_4 h) (by decide)
private theorem L44_6 : V 44 6 378114704 (h4l44_6 x) := plainMerge00 8257665 (L43_6 h) (L43_5 h) (by decide)
private theorem L44_7 : V 44 7 388418760 (h4l44_7 x) := plainMerge00 8255884 (L43_7 h) (L43_6 h) (by decide)
private theorem L45_0 : V 45 0 291250429 x := seedZero h
private theorem L45_1 : V 45 1 309427389 (h4l45_1 x) := plainMerge00 10304046 (L44_1 h) (L44_0 h) (by decide)
private theorem L45_2 : V 45 2 325965414 (h4l45_2 x) := plainMerge00 10303995 (L44_2 h) (L44_1 h) (by decide)
private theorem L45_3 : V 45 3 340021258 (h4l45_3 x) := plainMerge00 10303937 (L44_3 h) (L44_2 h) (by decide)
private theorem L45_4 : V 45 4 353616294 (h4l45_4 x) := plainMerge00 10303708 (L44_4 h) (L44_3 h) (by decide)
private theorem L45_5 : V 45 5 365896692 (h4l45_5 x) := plainMerge00 10303513 (L44_5 h) (L44_4 h) (by decide)
private theorem L45_6 : V 45 6 377355269 (h4l45_6 x) := plainMerge00 10302890 (L44_6 h) (L44_5 h) (by decide)
private theorem L45_7 : V 45 7 388418760 (h4l45_7 x) := plainMerge00 10301109 (L44_7 h) (L44_6 h) (by decide)
private theorem L46_0 : V 46 0 282379126 x := seedZero h
private theorem L46_1 : V 46 1 302313920 (h4l46_1 x) := plainMerge00 11063481 (L45_1 h) (L45_0 h) (by decide)
private theorem L46_2 : V 46 2 320490880 (h4l46_2 x) := plainMerge00 11063430 (L45_2 h) (L45_1 h) (by decide)
private theorem L46_3 : V 46 3 337028905 (h4l46_3 x) := plainMerge00 11063372 (L45_3 h) (L45_2 h) (by decide)
private theorem L46_4 : V 46 4 351084749 (h4l46_4 x) := plainMerge00 11063143 (L45_4 h) (L45_3 h) (by decide)
private theorem L46_5 : V 46 5 364679785 (h4l46_5 x) := plainMerge00 11062948 (L45_5 h) (L45_4 h) (by decide)
private theorem L46_6 : V 46 6 376960183 (h4l46_6 x) := plainMerge00 11062325 (L45_6 h) (L45_5 h) (by decide)
private theorem L46_7 : V 46 7 388418760 (h4l46_7 x) := plainMerge00 11060544 (L45_7 h) (L45_6 h) (by decide)
private theorem L47_0 : V 47 0 272020560 x := seedZero h
private theorem L47_1 : V 47 1 293837703 (h4l47_1 x) := plainMerge00 11458567 (L46_1 h) (L46_0 h) (by decide)
private theorem L47_2 : V 47 2 313772497 (h4l47_2 x) := plainMerge00 11458516 (L46_2 h) (L46_1 h) (by decide)
private theorem L47_3 : V 47 3 331949457 (h4l47_3 x) := plainMerge00 11458458 (L46_3 h) (L46_2 h) (by decide)
private theorem L47_4 : V 47 4 348487482 (h4l47_4 x) := plainMerge00 11458229 (L46_4 h) (L46_3 h) (by decide)
private theorem L47_5 : V 47 5 362543326 (h4l47_5 x) := plainMerge00 11458034 (L46_5 h) (L46_4 h) (by decide)
private theorem L47_6 : V 47 6 376138362 (h4l47_6 x) := plainMerge00 11457411 (L46_6 h) (L46_5 h) (by decide)
private theorem L47_7 : V 47 7 388418760 (h4l47_7 x) := plainMerge00 11455630 (L46_7 h) (L46_6 h) (by decide)
private theorem L48_0 : V 48 0 261827706 x := seedZero h
private theorem L48_1 : V 48 1 284300958 (h4l48_1 x) := plainMerge00 12280388 (L47_1 h) (L47_0 h) (by decide)
private theorem L48_2 : V 48 2 306118101 (h4l48_2 x) := plainMerge00 12280337 (L47_2 h) (L47_1 h) (by decide)
private theorem L48_3 : V 48 3 326052895 (h4l48_3 x) := plainMerge00 12280279 (L47_3 h) (L47_2 h) (by decide)
private theorem L48_4 : V 48 4 344229855 (h4l48_4 x) := plainMerge00 12280050 (L47_4 h) (L47_3 h) (by decide)
private theorem L48_5 : V 48 5 360767880 (h4l48_5 x) := plainMerge00 12279855 (L47_5 h) (L47_4 h) (by decide)
private theorem L48_6 : V 48 6 374823724 (h4l48_6 x) := plainMerge00 12279232 (L47_6 h) (L47_5 h) (by decide)
private theorem L48_7 : V 48 7 388418760 (h4l48_7 x) := plainMerge00 12277451 (L47_7 h) (L47_6 h) (by decide)
private theorem L49_0 : V 49 0 250892161 x := seedZero h
private theorem L49_1 : V 49 1 275422742 (h4l49_1 x) := plainMerge00 13595026 (L48_1 h) (L48_0 h) (by decide)
private theorem L49_2 : V 49 2 297895994 (h4l49_2 x) := plainMerge00 13594975 (L48_2 h) (L48_1 h) (by decide)
private theorem L49_3 : V 49 3 319713137 (h4l49_3 x) := plainMerge00 13594917 (L48_3 h) (L48_2 h) (by decide)
private theorem L49_4 : V 49 4 339647931 (h4l49_4 x) := plainMerge00 13594688 (L48_4 h) (L48_3 h) (by decide)
private theorem L49_5 : V 49 5 357824891 (h4l49_5 x) := plainMerge00 13594493 (L48_5 h) (L48_4 h) (by decide)
private theorem L49_6 : V 49 6 374362916 (h4l49_6 x) := plainMerge00 13593870 (L48_6 h) (L48_5 h) (by decide)
private theorem L49_7 : V 49 7 388418760 (h4l49_7 x) := plainMerge00 13592089 (L48_7 h) (L48_6 h) (by decide)
private theorem L50_0 : V 50 0 238969507 x := seedZero h
private theorem L50_1 : V 50 1 264948005 (h4l50_1 x) := plainMerge00 14055834 (L49_1 h) (L49_0 h) (by decide)
private theorem L50_2 : V 50 2 289478586 (h4l50_2 x) := plainMerge00 14055783 (L49_2 h) (L49_1 h) (by decide)
private theorem L50_3 : V 50 3 311951838 (h4l50_3 x) := plainMerge00 14055725 (L49_3 h) (L49_2 h) (by decide)
private theorem L50_4 : V 50 4 333768981 (h4l50_4 x) := plainMerge00 14055496 (L49_4 h) (L49_3 h) (by decide)
private theorem L50_5 : V 50 5 353703775 (h4l50_5 x) := plainMerge00 14055301 (L49_5 h) (L49_4 h) (by decide)
private theorem L50_6 : V 50 6 371880735 (h4l50_6 x) := plainMerge00 14054678 (L49_6 h) (L49_5 h) (by decide)
private theorem L50_7 : V 50 7 388418760 (h4l50_7 x) := plainMerge00 14052897 (L49_7 h) (L49_6 h) (by decide)
private theorem L51_0 : V 51 0 228781499 x := seedZero h
private theorem L51_1 : V 51 1 255507532 (h4l51_1 x) := plainMerge00 16538015 (L50_1 h) (L50_0 h) (by decide)
private theorem L51_2 : V 51 2 281486030 (h4l51_2 x) := plainMerge00 16537964 (L50_2 h) (L50_1 h) (by decide)
private theorem L51_3 : V 51 3 306016611 (h4l51_3 x) := plainMerge00 16537906 (L50_3 h) (L50_2 h) (by decide)
private theorem L51_4 : V 51 4 328489863 (h4l51_4 x) := plainMerge00 16537677 (L50_4 h) (L50_3 h) (by decide)
private theorem L51_5 : V 51 5 350307006 (h4l51_5 x) := plainMerge00 16537482 (L50_5 h) (L50_4 h) (by decide)
private theorem L51_6 : V 51 6 370241800 (h4l51_6 x) := plainMerge00 16536859 (L50_6 h) (L50_5 h) (by decide)
private theorem L51_7 : V 51 7 388418760 (h4l51_7 x) := plainMerge00 16535078 (L50_7 h) (L50_6 h) (by decide)
private theorem L52_0 : V 52 0 216249914 x := seedZero h
private theorem L52_1 : V 52 1 246958459 (h4l52_1 x) := plainMerge00 18176950 (L51_1 h) (L51_0 h) (by decide)
private theorem L52_2 : V 52 2 273684492 (h4l52_2 x) := plainMerge00 18176899 (L51_2 h) (L51_1 h) (by decide)
private theorem L52_3 : V 52 3 299662990 (h4l52_3 x) := plainMerge00 18176841 (L51_3 h) (L51_2 h) (by decide)
private theorem L52_4 : V 52 4 324193571 (h4l52_4 x) := plainMerge00 18176612 (L51_4 h) (L51_3 h) (by decide)
private theorem L52_5 : V 52 5 346666823 (h4l52_5 x) := plainMerge00 18176417 (L51_5 h) (L51_4 h) (by decide)
private theorem L52_6 : V 52 6 368483966 (h4l52_6 x) := plainMerge00 18175794 (L51_6 h) (L51_5 h) (by decide)
private theorem L52_7 : V 52 7 388418760 (h4l52_7 x) := plainMerge00 18174013 (L51_7 h) (L51_6 h) (by decide)
private theorem L53_0 : V 53 0 199172733 x := seedZero h
private theorem L53_1 : V 53 1 236184708 (h4l53_1 x) := plainMerge00 19934784 (L52_1 h) (L52_0 h) (by decide)
private theorem L53_2 : V 53 2 266893253 (h4l53_2 x) := plainMerge00 19934733 (L52_2 h) (L52_1 h) (by decide)
private theorem L53_3 : V 53 3 293619286 (h4l53_3 x) := plainMerge00 19934675 (L52_3 h) (L52_2 h) (by decide)
private theorem L53_4 : V 53 4 319597784 (h4l53_4 x) := plainMerge00 19934446 (L52_4 h) (L52_3 h) (by decide)
private theorem L53_5 : V 53 5 344128365 (h4l53_5 x) := plainMerge00 19934251 (L52_5 h) (L52_4 h) (by decide)
private theorem L53_6 : V 53 6 366601617 (h4l53_6 x) := plainMerge00 19933628 (L52_6 h) (L52_5 h) (by decide)
private theorem L53_7 : V 53 7 388418760 (h4l53_7 x) := plainMerge00 19931847 (L52_7 h) (L52_6 h) (by decide)
private theorem L54_0 : V 54 0 193047590 x := seedZero h
private theorem L54_1 : V 54 1 220989876 (h4l54_1 x) := plainMerge00 21817133 (L53_1 h) (L53_0 h) (by decide)
private theorem L54_2 : V 54 2 258001851 (h4l54_2 x) := plainMerge00 21817082 (L53_2 h) (L53_1 h) (by decide)
private theorem L54_3 : V 54 3 288710396 (h4l54_3 x) := plainMerge00 21817024 (L53_3 h) (L53_2 h) (by decide)
private theorem L54_4 : V 54 4 315436429 (h4l54_4 x) := plainMerge00 21816795 (L53_4 h) (L53_3 h) (by decide)
private theorem L54_5 : V 54 5 341414927 (h4l54_5 x) := plainMerge00 21816600 (L53_5 h) (L53_4 h) (by decide)
private theorem L54_6 : V 54 6 365945508 (h4l54_6 x) := plainMerge00 21815977 (L53_6 h) (L53_5 h) (by decide)
private theorem L54_7 : V 54 7 388418760 (h4l54_7 x) := plainMerge00 21814196 (L53_7 h) (L53_6 h) (by decide)
private theorem L55_0 : V 55 0 193047590 x := seedZero h
private theorem L55_1 : V 55 1 212229556 (h4l55_1 x) := by rw [h4l55_1_at h]; exact plainMerge00 22473242 (L54_1 h) (L54_0 h) (by decide)
private theorem L55_2 : V 55 2 243463128 (h4l55_2 x) := by rw [h4l55_2_at h]; exact plainMerge00 22473191 (L54_2 h) (L54_1 h) (by decide)
private theorem L55_3 : V 55 3 280475103 (h4l55_3 x) := by rw [h4l55_3_at h]; exact plainMerge00 22473133 (L54_3 h) (L54_2 h) (by decide)
private theorem L55_4 : V 55 4 311183648 (h4l55_4 x) := by rw [h4l55_4_at h]; exact plainMerge00 22472904 (L54_4 h) (L54_3 h) (by decide)
private theorem L55_5 : V 55 5 337909681 (h4l55_5 x) := by rw [h4l55_5_at h]; exact plainMerge00 22472709 (L54_5 h) (L54_4 h) (by decide)
private theorem L55_6 : V 55 6 363888179 (h4l55_6 x) := by rw [h4l55_6_at h]; exact plainMerge00 22472086 (L54_6 h) (L54_5 h) (by decide)
private theorem L55_7 : V 55 7 388418760 (h4l55_7 x) := by rw [h4l55_7_at h]; exact plainMerge00 22470305 (L54_7 h) (L54_6 h) (by decide)
private theorem L56_0 : V 56 0 193047590 x := seedZero h
private theorem L56_1 : V 56 1 212128780 (h4l56_1 x) := plainMerge00 24530571 (L55_1 h) (L55_0 h) (by decide)
private theorem L56_2 : V 56 2 236760137 (h4l56_2 x) := plainMerge00 24530520 (L55_2 h) (L55_1 h) (by decide)
private theorem L56_3 : V 56 3 267993709 (h4l56_3 x) := plainMerge00 24530462 (L55_3 h) (L55_2 h) (by decide)
private theorem L56_4 : V 56 4 305005684 (h4l56_4 x) := plainMerge00 24530233 (L55_4 h) (L55_3 h) (by decide)
private theorem L56_5 : V 56 5 335714229 (h4l56_5 x) := plainMerge00 24530038 (L55_5 h) (L55_4 h) (by decide)
private theorem L56_6 : V 56 6 362440262 (h4l56_6 x) := plainMerge00 24529415 (L55_6 h) (L55_5 h) (by decide)
private theorem L56_7 : V 56 7 388418760 (h4l56_7 x) := plainMerge00 24527634 (L55_7 h) (L55_6 h) (by decide)
private theorem L57_0 : V 57 0 193047590 x := seedZero h
private theorem L57_1 : V 57 1 212128780 (h4l57_1 x) := plainMerge00 25978488 (L56_1 h) (L56_0 h) (by decide)
private theorem L57_2 : V 57 2 236760137 (h4l57_2 x) := plainMerge00 25978437 (L56_2 h) (L56_1 h) (by decide)
private theorem L57_3 : V 57 3 262235578 (h4l57_3 x) := plainMerge00 25978379 (L56_3 h) (L56_2 h) (by decide)
private theorem L57_4 : V 57 4 293972207 (h4l57_4 x) := plainMerge00 25978150 (L56_4 h) (L56_3 h) (by decide)
private theorem L57_5 : V 57 5 330984182 (h4l57_5 x) := plainMerge00 25977955 (L56_5 h) (L56_4 h) (by decide)
private theorem L57_6 : V 57 6 361692727 (h4l57_6 x) := plainMerge00 25977332 (L56_6 h) (L56_5 h) (by decide)
private theorem L57_7 : V 57 7 388418760 (h4l57_7 x) := plainMerge00 25975551 (L56_7 h) (L56_6 h) (by decide)
private theorem L58_0 : V 58 0 193047590 x := seedZero h
private theorem L58_1 : V 58 1 212128780 (h4l58_1 x) := plainMerge00 26726023 (L57_1 h) (L57_0 h) (by decide)
private theorem L58_2 : V 58 2 236760137 (h4l58_2 x) := plainMerge00 26725972 (L57_2 h) (L57_1 h) (by decide)
private theorem L58_3 : V 58 3 260055825 (h4l58_3 x) := plainMerge00 26725914 (L57_3 h) (L57_2 h) (by decide)
private theorem L58_4 : V 58 4 288961611 (h4l58_4 x) := plainMerge00 26725685 (L57_4 h) (L57_3 h) (by decide)
private theorem L58_5 : V 58 5 320698240 (h4l58_5 x) := plainMerge00 26725490 (L57_5 h) (L57_4 h) (by decide)
private theorem L58_6 : V 58 6 357710215 (h4l58_6 x) := plainMerge00 26724867 (L57_6 h) (L57_5 h) (by decide)
private theorem L58_7 : V 58 7 388418760 (h4l58_7 x) := plainMerge00 26723086 (L57_7 h) (L57_6 h) (by decide)
private theorem L59_0 : V 59 0 193047590 x := seedZero h
private theorem L59_1 : V 59 1 212128780 (h4l59_1 x) := plainMerge00 30708535 (L58_1 h) (L58_0 h) (by decide)
private theorem L59_2 : V 59 2 236760137 (h4l59_2 x) := plainMerge00 30708484 (L58_2 h) (L58_1 h) (by decide)
private theorem L59_3 : V 59 3 260055825 (h4l59_3 x) := plainMerge00 30708426 (L58_3 h) (L58_2 h) (by decide)
private theorem L59_4 : V 59 4 285062581 (h4l59_4 x) := plainMerge00 30708197 (L58_4 h) (L58_3 h) (by decide)
private theorem L59_5 : V 59 5 319670156 (h4l59_5 x) := plainMerge00 30708002 (L58_5 h) (L58_4 h) (by decide)
private theorem L59_6 : V 59 6 351406785 (h4l59_6 x) := plainMerge00 30707379 (L58_6 h) (L58_5 h) (by decide)
private theorem L59_7 : V 59 7 388418760 (h4l59_7 x) := plainMerge00 30705598 (L58_7 h) (L58_6 h) (by decide)
private theorem L60_0 : V 60 0 193047590 x := seedZero h
private theorem L60_1 : V 60 1 212128780 (h4l60_1 x) := plainMerge00 37011965 (L59_1 h) (L59_0 h) (by decide)
private theorem L60_2 : V 60 2 236760137 (h4l60_2 x) := plainMerge00 37011914 (L59_2 h) (L59_1 h) (by decide)
private theorem L60_3 : V 60 3 260055825 (h4l60_3 x) := plainMerge00 37011856 (L59_3 h) (L59_2 h) (by decide)
private theorem L60_4 : V 60 4 285062581 (h4l60_4 x) := plainMerge00 37011627 (L59_4 h) (L59_3 h) (by decide)
private theorem L60_5 : V 60 5 319670156 (h4l60_5 x) := plainMerge00 37011432 (L59_5 h) (L59_4 h) (by decide)
private theorem L60_6 : V 60 6 349593501 (h4l60_6 x) := plainMerge00 37010809 (L59_6 h) (L59_5 h) (by decide)
private theorem L60_7 : V 60 7 388418760 (h4l60_7 x) := plainMerge00 37009028 (L59_7 h) (L59_6 h) (by decide)
private theorem L61_0 : V 61 0 193047590 x := seedZero h
private theorem L61_1 : V 61 1 212128780 (h4l61_1 x) := plainMerge00 38978956 (L60_1 h) (L60_0 h) (by decide)
private theorem L61_2 : V 61 2 236760137 (h4l61_2 x) := plainMerge00 38978905 (L60_2 h) (L60_1 h) (by decide)
private theorem L61_3 : V 61 3 260055825 (h4l61_3 x) := plainMerge00 38978847 (L60_3 h) (L60_2 h) (by decide)
private theorem L61_4 : V 61 4 285062581 (h4l61_4 x) := plainMerge00 38978618 (L60_4 h) (L60_3 h) (by decide)
private theorem L61_5 : V 61 5 319670156 (h4l61_5 x) := plainMerge00 38978423 (L60_5 h) (L60_4 h) (by decide)
private theorem L61_6 : V 61 6 349593501 (h4l61_6 x) := plainMerge00 38977800 (L60_6 h) (L60_5 h) (by decide)
private theorem L61_7 : V 61 7 388418760 (h4l61_7 x) := plainMerge00 38976019 (L60_7 h) (L60_6 h) (by decide)
private theorem L62_0 : V 62 0 193047590 x := seedZero h
private theorem L62_1 : V 62 1 212128780 (h4l62_1 x) := plainMerge00 39991344 (L61_1 h) (L61_0 h) (by decide)
private theorem L62_2 : V 62 2 236760137 (h4l62_2 x) := plainMerge00 39991293 (L61_2 h) (L61_1 h) (by decide)
private theorem L62_3 : V 62 3 260055825 (h4l62_3 x) := plainMerge00 39991235 (L61_3 h) (L61_2 h) (by decide)
private theorem L62_4 : V 62 4 285062581 (h4l62_4 x) := plainMerge00 39991006 (L61_4 h) (L61_3 h) (by decide)
private theorem L62_5 : V 62 5 319670156 (h4l62_5 x) := plainMerge00 39990811 (L61_5 h) (L61_4 h) (by decide)
private theorem L62_6 : V 62 6 349593501 (h4l62_6 x) := plainMerge00 39990188 (L61_6 h) (L61_5 h) (by decide)
private theorem L62_7 : V 62 7 388418760 (h4l62_7 x) := plainMerge00 39988407 (L61_7 h) (L61_6 h) (by decide)
private theorem L63_0 : V 63 0 193047590 x := seedZero h
private theorem L63_1 : V 63 1 212128780 (h4l63_1 x) := by rw [h4l63_1_at h]; exact plainMerge00 42075153 (L62_1 h) (L62_0 h) (by decide)
private theorem L63_2 : V 63 2 236760137 (h4l63_2 x) := by rw [h4l63_2_at h]; exact plainMerge00 42075102 (L62_2 h) (L62_1 h) (by decide)
private theorem L63_3 : V 63 3 260055825 (h4l63_3 x) := by rw [h4l63_3_at h]; exact plainMerge00 42075044 (L62_3 h) (L62_2 h) (by decide)
private theorem L63_4 : V 63 4 285062581 (h4l63_4 x) := by rw [h4l63_4_at h]; exact plainMerge00 42074815 (L62_4 h) (L62_3 h) (by decide)
private theorem L63_5 : V 63 5 319670156 (h4l63_5 x) := by rw [h4l63_5_at h]; exact plainMerge00 42074620 (L62_5 h) (L62_4 h) (by decide)
private theorem L63_6 : V 63 6 349593501 (h4l63_6 x) := by rw [h4l63_6_at h]; exact plainMerge00 42073997 (L62_6 h) (L62_5 h) (by decide)
private theorem L63_7 : V 63 7 388418760 (h4l63_7 x) := by rw [h4l63_7_at h]; exact plainMerge00 42072216 (L62_7 h) (L62_6 h) (by decide)
private theorem L64_0 : V 64 0 193047590 x := seedZero h
private theorem L64_1 : V 64 1 212128780 (h4l64_1 x) := plainMerge00 50015043 (L63_1 h) (L63_0 h) (by decide)
private theorem L64_2 : V 64 2 236760137 (h4l64_2 x) := plainMerge00 50014992 (L63_2 h) (L63_1 h) (by decide)
private theorem L64_3 : V 64 3 260055825 (h4l64_3 x) := plainMerge00 50014934 (L63_3 h) (L63_2 h) (by decide)
private theorem L64_4 : V 64 4 285062581 (h4l64_4 x) := plainMerge00 50014705 (L63_4 h) (L63_3 h) (by decide)
private theorem L64_5 : V 64 5 319670156 (h4l64_5 x) := plainMerge00 50014510 (L63_5 h) (L63_4 h) (by decide)
private theorem L64_6 : V 64 6 349593501 (h4l64_6 x) := plainMerge00 50013887 (L63_6 h) (L63_5 h) (by decide)
private theorem L64_7 : V 64 7 388418760 (h4l64_7 x) := plainMerge00 50012106 (L63_7 h) (L63_6 h) (by decide)
private theorem L65_0 : V 65 0 193047590 x := seedZero h
private theorem L65_1 : V 65 1 212128780 (h4l65_1 x) := plainMerge00 53741314 (L64_1 h) (L64_0 h) (by decide)
private theorem L65_2 : V 65 2 236760137 (h4l65_2 x) := plainMerge00 53741263 (L64_2 h) (L64_1 h) (by decide)
private theorem L65_3 : V 65 3 260055825 (h4l65_3 x) := plainMerge00 53741205 (L64_3 h) (L64_2 h) (by decide)
private theorem L65_4 : V 65 4 285062581 (h4l65_4 x) := plainMerge00 53740976 (L64_4 h) (L64_3 h) (by decide)
private theorem L65_5 : V 65 5 319670156 (h4l65_5 x) := plainMerge00 53740781 (L64_5 h) (L64_4 h) (by decide)
private theorem L65_6 : V 65 6 349593501 (h4l65_6 x) := plainMerge00 53740158 (L64_6 h) (L64_5 h) (by decide)
private theorem L65_7 : V 65 7 388418760 (h4l65_7 x) := plainMerge00 53738377 (L64_7 h) (L64_6 h) (by decide)
private theorem L66_0 : V 66 0 193047590 x := seedZero h
private theorem L66_1 : V 66 1 212128780 (h4l66_1 x) := plainMerge00 60409687 (L65_1 h) (L65_0 h) (by decide)
private theorem L66_2 : V 66 2 236760137 (h4l66_2 x) := plainMerge00 60409636 (L65_2 h) (L65_1 h) (by decide)
private theorem L66_3 : V 66 3 260055825 (h4l66_3 x) := plainMerge00 60409578 (L65_3 h) (L65_2 h) (by decide)
private theorem L66_4 : V 66 4 285062581 (h4l66_4 x) := plainMerge00 60409349 (L65_4 h) (L65_3 h) (by decide)
private theorem L66_5 : V 66 5 319670156 (h4l66_5 x) := plainMerge00 60409154 (L65_5 h) (L65_4 h) (by decide)
private theorem L66_6 : V 66 6 349593501 (h4l66_6 x) := plainMerge00 60408531 (L65_6 h) (L65_5 h) (by decide)
private theorem L66_7 : V 66 7 388418760 (h4l66_7 x) := plainMerge00 60406750 (L65_7 h) (L65_6 h) (by decide)
private theorem L67_0 : V 67 0 193047590 x := seedZero h
private theorem L67_1 : V 67 1 212128780 (h4l67_1 x) := plainMerge00 61814505 (L66_1 h) (L66_0 h) (by decide)
private theorem L67_2 : V 67 2 236760137 (h4l67_2 x) := plainMerge00 61814454 (L66_2 h) (L66_1 h) (by decide)
private theorem L67_3 : V 67 3 260055825 (h4l67_3 x) := plainMerge00 61814396 (L66_3 h) (L66_2 h) (by decide)
private theorem L67_4 : V 67 4 285062581 (h4l67_4 x) := plainMerge00 61814167 (L66_4 h) (L66_3 h) (by decide)
private theorem L67_5 : V 67 5 319670156 (h4l67_5 x) := plainMerge00 61813972 (L66_5 h) (L66_4 h) (by decide)
private theorem L67_6 : V 67 6 349593501 (h4l67_6 x) := plainMerge00 61813349 (L66_6 h) (L66_5 h) (by decide)
private theorem L67_7 : V 67 7 388418760 (h4l67_7 x) := plainMerge00 61811568 (L66_7 h) (L66_6 h) (by decide)
private theorem L68_0 : V 68 0 193047590 x := seedZero h
private theorem L68_1 : V 68 1 212128780 (h4l68_1 x) := by rw [h4l68_1_at h]; exact plainMerge00 64697502 (L67_1 h) (L67_0 h) (by decide)
private theorem L68_2 : V 68 2 236760137 (h4l68_2 x) := by rw [h4l68_2_at h]; exact plainMerge00 64697451 (L67_2 h) (L67_1 h) (by decide)
private theorem L68_3 : V 68 3 260055825 (h4l68_3 x) := by rw [h4l68_3_at h]; exact plainMerge00 64697393 (L67_3 h) (L67_2 h) (by decide)
private theorem L68_4 : V 68 4 285062581 (h4l68_4 x) := by rw [h4l68_4_at h]; exact plainMerge00 64697164 (L67_4 h) (L67_3 h) (by decide)
private theorem L68_5 : V 68 5 319670156 (h4l68_5 x) := by rw [h4l68_5_at h]; exact plainMerge00 64696969 (L67_5 h) (L67_4 h) (by decide)
private theorem L68_6 : V 68 6 349593501 (h4l68_6 x) := by rw [h4l68_6_at h]; exact plainMerge00 64696346 (L67_6 h) (L67_5 h) (by decide)
private theorem L68_7 : V 68 7 388418760 (h4l68_7 x) := by rw [h4l68_7_at h]; exact plainMerge00 64694565 (L67_7 h) (L67_6 h) (by decide)
private theorem L69_0 : V 69 0 193047590 x := seedZero h
private theorem L69_1 : V 69 1 212128780 (h4l69_1 x) := plainMerge00 69209624 (L68_1 h) (L68_0 h) (by decide)
private theorem L69_2 : V 69 2 236760137 (h4l69_2 x) := plainMerge00 69209573 (L68_2 h) (L68_1 h) (by decide)
private theorem L69_3 : V 69 3 260055825 (h4l69_3 x) := plainMerge00 69209515 (L68_3 h) (L68_2 h) (by decide)
private theorem L69_4 : V 69 4 285062581 (h4l69_4 x) := plainMerge00 69209286 (L68_4 h) (L68_3 h) (by decide)
private theorem L69_5 : V 69 5 319670156 (h4l69_5 x) := plainMerge00 69209091 (L68_5 h) (L68_4 h) (by decide)
private theorem L69_6 : V 69 6 349593501 (h4l69_6 x) := plainMerge01 280382785 69208468 (L68_6 h) (L68_5 h) (by decide)
private theorem L69_7 : V 69 7 388418760 (h4l69_7 x) := plainMerge01 319206878 69206687 (L68_7 h) (L68_6 h) (by decide)
private theorem L70_0 : V 70 0 193047590 x := seedZero h
private theorem L70_1 : V 70 1 212128780 (h4l70_1 x) := plainMerge00 75588018 (L69_1 h) (L69_0 h) (by decide)
private theorem L70_2 : V 70 2 236760137 (h4l70_2 x) := plainMerge00 75587967 (L69_2 h) (L69_1 h) (by decide)
private theorem L70_3 : V 70 3 260055825 (h4l70_3 x) := plainMerge00 75587909 (L69_3 h) (L69_2 h) (by decide)
private theorem L70_4 : V 70 4 285062581 (h4l70_4 x) := plainMerge00 75587680 (L69_4 h) (L69_3 h) (by decide)
private theorem L70_5 : V 70 5 319670156 (h4l70_5 x) := plainMerge01 244081589 75587485 (L69_5 h) (L69_4 h) (by decide)
private theorem L70_6 : V 70 6 349593501 (h4l70_6 x) := plainMerge01 274004391 75586862 (L69_6 h) (L69_5 h) (by decide)
private theorem L70_7 : V 70 7 388418760 (h4l70_7 x) := plainMerge01 312828484 75585081 (L69_7 h) (L69_6 h) (by decide)
private theorem L71_0 : V 71 0 193047590 x := seedZero h
private theorem L71_1 : V 71 1 212128780 (h4l71_1 x) := plainMerge00 80653651 (L70_1 h) (L70_0 h) (by decide)
private theorem L71_2 : V 71 2 236760137 (h4l71_2 x) := plainMerge00 80653600 (L70_2 h) (L70_1 h) (by decide)
private theorem L71_3 : V 71 3 260055825 (h4l71_3 x) := plainMerge00 80653542 (L70_3 h) (L70_2 h) (by decide)
private theorem L71_4 : V 71 4 285062581 (h4l71_4 x) := plainMerge01 204408729 80653313 (L70_4 h) (L70_3 h) (by decide)
private theorem L71_5 : V 71 5 319670156 (h4l71_5 x) := plainMerge01 239015956 80653118 (L70_5 h) (L70_4 h) (by decide)
private theorem L71_6 : V 71 6 349593501 (h4l71_6 x) := plainMerge01 268938758 80652495 (L70_6 h) (L70_5 h) (by decide)
private theorem L71_7 : V 71 7 388418760 (h4l71_7 x) := plainMerge01 307762851 80650714 (L70_7 h) (L70_6 h) (by decide)
private theorem L72_0 : V 72 0 193047590 x := seedZero h
private theorem L72_1 : V 72 1 212128780 (h4l72_1 x) := plainMerge00 85969727 (L71_1 h) (L71_0 h) (by decide)
private theorem L72_2 : V 72 2 236760137 (h4l72_2 x) := plainMerge00 85969676 (L71_2 h) (L71_1 h) (by decide)
private theorem L72_3 : V 72 3 260055825 (h4l72_3 x) := plainMerge00 85969618 (L71_3 h) (L71_2 h) (by decide)
private theorem L72_4 : V 72 4 285062581 (h4l72_4 x) := plainMerge01 199092653 85969389 (L71_4 h) (L71_3 h) (by decide)
private theorem L72_5 : V 72 5 319670156 (h4l72_5 x) := plainMerge01 233699880 85969194 (L71_5 h) (L71_4 h) (by decide)
private theorem L72_6 : V 72 6 349593501 (h4l72_6 x) := plainMerge01 263622682 85968571 (L71_6 h) (L71_5 h) (by decide)
private theorem L72_7 : V 72 7 388418760 (h4l72_7 x) := plainMerge01 302446775 85966790 (L71_7 h) (L71_6 h) (by decide)
private theorem L73_0 : V 73 0 193047590 x := seedZero h
private theorem L73_1 : V 73 1 212128780 (h4l73_1 x) := by rw [h4l73_1_at h]; exact plainMerge00 89656918 (L72_1 h) (L72_0 h) (by decide)
private theorem L73_2 : V 73 2 236760137 (h4l73_2 x) := by rw [h4l73_2_at h]; exact plainMerge00 89656867 (L72_2 h) (L72_1 h) (by decide)
private theorem L73_3 : V 73 3 260055825 (h4l73_3 x) := by rw [h4l73_3_at h]; exact plainMerge00 89656809 (L72_3 h) (L72_2 h) (by decide)
private theorem L73_4 : V 73 4 285062581 (h4l73_4 x) := by rw [h4l73_4_at h]; exact plainMerge01 195405462 89656580 (L72_4 h) (L72_3 h) (by decide)
private theorem L73_5 : V 73 5 319670156 (h4l73_5 x) := by rw [h4l73_5_at h]; exact plainMerge01 230012689 89656385 (L72_5 h) (L72_4 h) (by decide)
private theorem L73_6 : V 73 6 349593501 (h4l73_6 x) := by rw [h4l73_6_at h]; exact plainMerge01 259935491 89655762 (L72_6 h) (L72_5 h) (by decide)
private theorem L73_7 : V 73 7 388418760 (h4l73_7 x) := by rw [h4l73_7_at h]; exact plainMerge01 298759584 89653981 (L72_7 h) (L72_6 h) (by decide)
private theorem L74_0 : V 74 0 193047590 x := seedZero h
private theorem L74_1 : V 74 1 212128780 (h4l74_1 x) := plainMerge00 95408511 (L73_1 h) (L73_0 h) (by decide)
private theorem L74_2 : V 74 2 236760137 (h4l74_2 x) := plainMerge00 95408460 (L73_2 h) (L73_1 h) (by decide)
private theorem L74_3 : V 74 3 260055825 (h4l74_3 x) := plainMerge01 164647232 95408402 (L73_3 h) (L73_2 h) (by decide)
private theorem L74_4 : V 74 4 285062581 (h4l74_4 x) := plainMerge01 189653869 95408173 (L73_4 h) (L73_3 h) (by decide)
private theorem L74_5 : V 74 5 319670156 (h4l74_5 x) := plainMerge01 224261096 95407978 (L73_5 h) (L73_4 h) (by decide)
private theorem L74_6 : V 74 6 349593501 (h4l74_6 x) := plainMerge01 254183898 95407355 (L73_6 h) (L73_5 h) (by decide)
private theorem L74_7 : V 74 7 388418760 (h4l74_7 x) := plainMerge01 293007991 95405574 (L73_7 h) (L73_6 h) (by decide)
private theorem L75_0 : V 75 0 193047590 x := seedZero h
private theorem L75_1 : V 75 1 212128780 (h4l75_1 x) := plainMerge00 103502477 (L74_1 h) (L74_0 h) (by decide)
private theorem L75_2 : V 75 2 236760137 (h4l75_2 x) := plainMerge00 103502426 (L74_2 h) (L74_1 h) (by decide)
private theorem L75_3 : V 75 3 260055825 (h4l75_3 x) := plainMerge01 156553266 103502368 (L74_3 h) (L74_2 h) (by decide)
private theorem L75_4 : V 75 4 285062581 (h4l75_4 x) := plainMerge01 181559903 103502139 (L74_4 h) (L74_3 h) (by decide)
private theorem L75_5 : V 75 5 319670156 (h4l75_5 x) := plainMerge01 216167130 103501944 (L74_5 h) (L74_4 h) (by decide)
private theorem L75_6 : V 75 6 349593501 (h4l75_6 x) := plainMerge01 246089932 103501321 (L74_6 h) (L74_5 h) (by decide)
private theorem L75_7 : V 75 7 388418760 (h4l75_7 x) := plainMerge01 284914025 103499540 (L74_7 h) (L74_6 h) (by decide)
private theorem L76_0 : V 76 0 193047590 x := seedZero h
private theorem L76_1 : V 76 1 212128780 (h4l76_1 x) := plainMerge00 107737330 (L75_1 h) (L75_0 h) (by decide)
private theorem L76_2 : V 76 2 236760137 (h4l76_2 x) := plainMerge00 107737279 (L75_2 h) (L75_1 h) (by decide)
private theorem L76_3 : V 76 3 260055825 (h4l76_3 x) := plainMerge01 152318413 107737221 (L75_3 h) (L75_2 h) (by decide)
private theorem L76_4 : V 76 4 285062581 (h4l76_4 x) := plainMerge01 177325050 107736992 (L75_4 h) (L75_3 h) (by decide)
private theorem L76_5 : V 76 5 319670156 (h4l76_5 x) := plainMerge01 211932277 107736797 (L75_5 h) (L75_4 h) (by decide)
private theorem L76_6 : V 76 6 349593501 (h4l76_6 x) := plainMerge01 241855079 107736174 (L75_6 h) (L75_5 h) (by decide)
private theorem L76_7 : V 76 7 388418760 (h4l76_7 x) := plainMerge01 280679172 107734393 (L75_7 h) (L75_6 h) (by decide)
private theorem L77_0 : V 77 0 193047590 x := seedZero h
private theorem L77_1 : V 77 1 212128780 (h4l77_1 x) := plainMerge00 116595544 (L76_1 h) (L76_0 h) (by decide)
private theorem L77_2 : V 77 2 236760137 (h4l77_2 x) := plainMerge00 116595493 (L76_2 h) (L76_1 h) (by decide)
private theorem L77_3 : V 77 3 260055825 (h4l77_3 x) := plainMerge01 143460199 116595435 (L76_3 h) (L76_2 h) (by decide)
private theorem L77_4 : V 77 4 285062581 (h4l77_4 x) := plainMerge01 168466836 116595206 (L76_4 h) (L76_3 h) (by decide)
private theorem L77_5 : V 77 5 319670156 (h4l77_5 x) := plainMerge01 203074063 116595011 (L76_5 h) (L76_4 h) (by decide)
private theorem L77_6 : V 77 6 349593501 (h4l77_6 x) := plainMerge01 232996865 116594388 (L76_6 h) (L76_5 h) (by decide)
private theorem L77_7 : V 77 7 388418760 (h4l77_7 x) := plainMerge01 271820958 116592607 (L76_7 h) (L76_6 h) (by decide)
private theorem L78_0 : V 78 0 193047590 x := seedZero h
private theorem L78_1 : V 78 1 212128780 (h4l78_1 x) := by rw [h4l78_1_at h]; exact plainMerge00 128423593 (L77_1 h) (L77_0 h) (by decide)
private theorem L78_2 : V 78 2 236760137 (h4l78_2 x) := by rw [h4l78_2_at h]; exact plainMerge01 108336523 128423542 (L77_2 h) (L77_1 h) (by decide)
private theorem L78_3 : V 78 3 260055825 (h4l78_3 x) := by rw [h4l78_3_at h]; exact plainMerge01 131632150 128423484 (L77_3 h) (L77_2 h) (by decide)
private theorem L78_4 : V 78 4 285062581 (h4l78_4 x) := by rw [h4l78_4_at h]; exact plainMerge01 156638787 128423255 (L77_4 h) (L77_3 h) (by decide)
private theorem L78_5 : V 78 5 319670156 (h4l78_5 x) := by rw [h4l78_5_at h]; exact plainMerge01 191246014 128423060 (L77_5 h) (L77_4 h) (by decide)
private theorem L78_6 : V 78 6 349593501 (h4l78_6 x) := by rw [h4l78_6_at h]; exact plainMerge01 221168816 128422437 (L77_6 h) (L77_5 h) (by decide)
private theorem L78_7 : V 78 7 388418760 (h4l78_7 x) := by rw [h4l78_7_at h]; exact plainMerge01 259992909 128420656 (L77_7 h) (L77_6 h) (by decide)
private theorem L79_0 : V 79 0 193047590 x := seedZero h
private theorem L79_1 : V 79 1 212128780 (h4l79_1 x) := plainMerge00 130893207 (L78_1 h) (L78_0 h) (by decide)
private theorem L79_2 : V 79 2 236760137 (h4l79_2 x) := plainMerge01 105866909 130893156 (L78_2 h) (L78_1 h) (by decide)
private theorem L79_3 : V 79 3 260055825 (h4l79_3 x) := plainMerge01 129162536 130893098 (L78_3 h) (L78_2 h) (by decide)
private theorem L79_4 : V 79 4 285062581 (h4l79_4 x) := plainMerge01 154169173 130892869 (L78_4 h) (L78_3 h) (by decide)
private theorem L79_5 : V 79 5 319670156 (h4l79_5 x) := plainMerge01 188776400 130892674 (L78_5 h) (L78_4 h) (by decide)
private theorem L79_6 : V 79 6 349593501 (h4l79_6 x) := plainMerge01 218699202 130892051 (L78_6 h) (L78_5 h) (by decide)
private theorem L79_7 : V 79 7 388418760 (h4l79_7 x) := plainMerge01 257523295 130890270 (L78_7 h) (L78_6 h) (by decide)
private theorem L80_0 : V 80 0 193047590 x := seedZero h
private theorem L80_1 : V 80 1 212128780 (h4l80_1 x) := plainMerge00 143779778 (L79_1 h) (L79_0 h) (by decide)
private theorem L80_2 : V 80 2 236760137 (h4l80_2 x) := plainMerge01 92980338 143779727 (L79_2 h) (L79_1 h) (by decide)
private theorem L80_3 : V 80 3 260055825 (h4l80_3 x) := plainMerge01 116275965 143779669 (L79_3 h) (L79_2 h) (by decide)
private theorem L80_4 : V 80 4 285062581 (h4l80_4 x) := plainMerge01 141282602 143779440 (L79_4 h) (L79_3 h) (by decide)
private theorem L80_5 : V 80 5 319670156 (h4l80_5 x) := plainMerge01 175889829 143779245 (L79_5 h) (L79_4 h) (by decide)
private theorem L80_6 : V 80 6 349593501 (h4l80_6 x) := plainMerge01 205812631 143778622 (L79_6 h) (L79_5 h) (by decide)
private theorem L80_7 : V 80 7 388418760 (h4l80_7 x) := plainMerge01 244636724 143776841 (L79_7 h) (L79_6 h) (by decide)
private theorem L81_0 : V 81 0 193047590 x := seedZero h
private theorem L81_1 : V 81 1 212128780 (h4l81_1 x) := plainMerge00 146467178 (L80_1 h) (L80_0 h) (by decide)
private theorem L81_2 : V 81 2 236760137 (h4l81_2 x) := plainMerge01 90292938 146467127 (L80_2 h) (L80_1 h) (by decide)
private theorem L81_3 : V 81 3 260055825 (h4l81_3 x) := plainMerge01 113588565 146467069 (L80_3 h) (L80_2 h) (by decide)
private theorem L81_4 : V 81 4 285062581 (h4l81_4 x) := plainMerge01 138595202 146466840 (L80_4 h) (L80_3 h) (by decide)
private theorem L81_5 : V 81 5 319670156 (h4l81_5 x) := plainMerge01 173202429 146466645 (L80_5 h) (L80_4 h) (by decide)
private theorem L81_6 : V 81 6 349593501 (h4l81_6 x) := plainMerge01 203125231 146466022 (L80_6 h) (L80_5 h) (by decide)
private theorem L81_7 : V 81 7 388418760 (h4l81_7 x) := plainMerge01 241949324 146464241 (L80_7 h) (L80_6 h) (by decide)
private theorem L82_0 : V 82 0 193047590 x := seedZero h
private theorem L82_1 : V 82 1 212128780 (h4l82_1 x) := plainMerge00 154755756 (L81_1 h) (L81_0 h) (by decide)
private theorem L82_2 : V 82 2 236760137 (h4l82_2 x) := plainMerge01 82004360 154755705 (L81_2 h) (L81_1 h) (by decide)
private theorem L82_3 : V 82 3 260055825 (h4l82_3 x) := plainMerge01 105299987 154755647 (L81_3 h) (L81_2 h) (by decide)
private theorem L82_4 : V 82 4 285062581 (h4l82_4 x) := plainMerge01 130306624 154755418 (L81_4 h) (L81_3 h) (by decide)
private theorem L82_5 : V 82 5 319670156 (h4l82_5 x) := plainMerge01 164913851 154755223 (L81_5 h) (L81_4 h) (by decide)
private theorem L82_6 : V 82 6 349593501 (h4l82_6 x) := plainMerge01 194836653 154754600 (L81_6 h) (L81_5 h) (by decide)
private theorem L82_7 : V 82 7 388418760 (h4l82_7 x) := plainMerge01 233660746 154752819 (L81_7 h) (L81_6 h) (by decide)
private theorem L83_0 : V 83 0 193047590 x := seedZero h
private theorem L83_1 : V 83 1 212128780 (h4l83_1 x) := by rw [h4l83_1_at h]; exact plainMerge00 160473615 (L82_1 h) (L82_0 h) (by decide)
private theorem L83_2 : V 83 2 236760137 (h4l83_2 x) := by rw [h4l83_2_at h]; exact plainMerge01 76286501 160473564 (L82_2 h) (L82_1 h) (by decide)
private theorem L83_3 : V 83 3 260055825 (h4l83_3 x) := by rw [h4l83_3_at h]; exact plainMerge01 99582128 160473506 (L82_3 h) (L82_2 h) (by decide)
private theorem L83_4 : V 83 4 285062581 (h4l83_4 x) := by rw [h4l83_4_at h]; exact plainMerge01 124588765 160473277 (L82_4 h) (L82_3 h) (by decide)
private theorem L83_5 : V 83 5 319670156 (h4l83_5 x) := by rw [h4l83_5_at h]; exact plainMerge01 159195992 160473082 (L82_5 h) (L82_4 h) (by decide)
private theorem L83_6 : V 83 6 349593501 (h4l83_6 x) := by rw [h4l83_6_at h]; exact plainMerge01 189118794 160472459 (L82_6 h) (L82_5 h) (by decide)
private theorem L83_7 : V 83 7 388418760 (h4l83_7 x) := by rw [h4l83_7_at h]; exact plainMerge01 227942887 160470678 (L82_7 h) (L82_6 h) (by decide)
private theorem L84_0 : V 84 0 193047590 x := seedZero h
private theorem L84_1 : V 84 1 212128780 (h4l84_1 x) := plainMerge00 169345670 (L83_1 h) (L83_0 h) (by decide)
private theorem L84_2 : V 84 2 236760137 (h4l84_2 x) := plainMerge01 67414446 169345619 (L83_2 h) (L83_1 h) (by decide)
private theorem L84_3 : V 84 3 260055825 (h4l84_3 x) := plainMerge01 90710073 169345561 (L83_3 h) (L83_2 h) (by decide)
private theorem L84_4 : V 84 4 285062581 (h4l84_4 x) := plainMerge01 115716710 169345332 (L83_4 h) (L83_3 h) (by decide)
private theorem L84_5 : V 84 5 319670156 (h4l84_5 x) := plainMerge01 150323937 169345137 (L83_5 h) (L83_4 h) (by decide)
private theorem L84_6 : V 84 6 349593501 (h4l84_6 x) := plainMerge01 180246739 169344514 (L83_6 h) (L83_5 h) (by decide)
private theorem L84_7 : V 84 7 388418760 (h4l84_7 x) := plainMerge01 219070832 169342733 (L83_7 h) (L83_6 h) (by decide)
private theorem L85_0 : V 85 0 193047590 x := seedZero h
private theorem L85_1 : V 85 1 212128780 (h4l85_1 x) := plainMerge00 181741260 (L84_1 h) (L84_0 h) (by decide)
private theorem L85_2 : V 85 2 236760137 (h4l85_2 x) := plainMerge01 55018856 181741209 (L84_2 h) (L84_1 h) (by decide)
private theorem L85_3 : V 85 3 260055825 (h4l85_3 x) := plainMerge01 78314483 181741151 (L84_3 h) (L84_2 h) (by decide)
private theorem L85_4 : V 85 4 285062581 (h4l85_4 x) := plainMerge01 103321120 181740922 (L84_4 h) (L84_3 h) (by decide)
private theorem L85_5 : V 85 5 319670156 (h4l85_5 x) := plainMerge01 137928347 181740727 (L84_5 h) (L84_4 h) (by decide)
private theorem L85_6 : V 85 6 349593501 (h4l85_6 x) := plainMerge01 167851149 181740104 (L84_6 h) (L84_5 h) (by decide)
private theorem L85_7 : V 85 7 388418760 (h4l85_7 x) := plainMerge01 206675242 181738323 (L84_7 h) (L84_6 h) (by decide)
private theorem L86_0 : V 86 0 193047590 x := seedZero h
private theorem L86_1 : V 86 1 212128780 (h4l86_1 x) := plainMerge00 188188221 (L85_1 h) (L85_0 h) (by decide)
private theorem L86_2 : V 86 2 236760137 (h4l86_2 x) := plainMerge01 48571895 188188170 (L85_2 h) (L85_1 h) (by decide)
private theorem L86_3 : V 86 3 260055825 (h4l86_3 x) := plainMerge01 71867522 188188112 (L85_3 h) (L85_2 h) (by decide)
private theorem L86_4 : V 86 4 285062581 (h4l86_4 x) := plainMerge01 96874159 188187883 (L85_4 h) (L85_3 h) (by decide)
private theorem L86_5 : V 86 5 319670156 (h4l86_5 x) := plainMerge01 131481386 188187688 (L85_5 h) (L85_4 h) (by decide)
private theorem L86_6 : V 86 6 349593501 (h4l86_6 x) := plainMerge01 161404188 188187065 (L85_6 h) (L85_5 h) (by decide)
private theorem L86_7 : V 86 7 388418760 (h4l86_7 x) := plainMerge01 200228281 188185284 (L85_7 h) (L85_6 h) (by decide)
private theorem L87_0 : V 87 0 193047590 x := seedZero h
private theorem L87_1 : V 87 1 212128780 (h4l87_1 x) := plainMerge00 191475274 (L86_1 h) (L86_0 h) (by decide)
private theorem L87_2 : V 87 2 236760137 (h4l87_2 x) := plainMerge01 45284842 191475223 (L86_2 h) (L86_1 h) (by decide)
private theorem L87_3 : V 87 3 260055825 (h4l87_3 x) := plainMerge01 68580469 191475165 (L86_3 h) (L86_2 h) (by decide)
private theorem L87_4 : V 87 4 285062581 (h4l87_4 x) := plainMerge01 93587106 191474936 (L86_4 h) (L86_3 h) (by decide)
private theorem L87_5 : V 87 5 319670156 (h4l87_5 x) := plainMerge01 128194333 191474741 (L86_5 h) (L86_4 h) (by decide)
private theorem L87_6 : V 87 6 349593501 (h4l87_6 x) := plainMerge01 158117135 191474118 (L86_6 h) (L86_5 h) (by decide)
private theorem L87_7 : V 87 7 388418760 (h4l87_7 x) := plainMerge01 196941228 191472337 (L86_7 h) (L86_6 h) (by decide)
private theorem L88_0 : V 88 0 193047590 x := seedZero h
private theorem L88_1 : V 88 1 212128780 (h4l88_1 x) := by rw [h4l88_1_at h]; exact plainMerge00 198178373 (L87_1 h) (L87_0 h) (by decide)
private theorem L88_2 : V 88 2 236760137 (h4l88_2 x) := by rw [h4l88_2_at h]; exact plainMerge01 38581743 198178322 (L87_2 h) (L87_1 h) (by decide)
private theorem L88_3 : V 88 3 260055825 (h4l88_3 x) := by rw [h4l88_3_at h]; exact plainMerge01 61877370 198178264 (L87_3 h) (L87_2 h) (by decide)
private theorem L88_4 : V 88 4 285062581 (h4l88_4 x) := by rw [h4l88_4_at h]; exact plainMerge01 86884007 198178035 (L87_4 h) (L87_3 h) (by decide)
private theorem L88_5 : V 88 5 319670156 (h4l88_5 x) := by rw [h4l88_5_at h]; exact plainMerge01 121491234 198177840 (L87_5 h) (L87_4 h) (by decide)
private theorem L88_6 : V 88 6 349593501 (h4l88_6 x) := by rw [h4l88_6_at h]; exact plainMerge01 151414036 198177217 (L87_6 h) (L87_5 h) (by decide)
private theorem L88_7 : V 88 7 388418760 (h4l88_7 x) := by rw [h4l88_7_at h]; exact plainMerge01 190238129 198175436 (L87_7 h) (L87_6 h) (by decide)
private theorem L89_0 : V 89 0 193047590 x := seedZero h
private theorem L89_1 : V 89 1 212128780 (h4l88_1 x) := plainKeep (L88_1 h) (by decide)
private theorem L89_2 : V 89 2 236760137 (h4l89_2 x) := plainMerge01 17413574 219346491 (L88_2 h) (L88_1 h) (by decide)
private theorem L89_3 : V 89 3 260055825 (h4l89_3 x) := plainMerge01 40709201 219346433 (L88_3 h) (L88_2 h) (by decide)
private theorem L89_4 : V 89 4 285062581 (h4l89_4 x) := plainMerge01 65715838 219346204 (L88_4 h) (L88_3 h) (by decide)
private theorem L89_5 : V 89 5 319670156 (h4l89_5 x) := plainMerge01 100323065 219346009 (L88_5 h) (L88_4 h) (by decide)
private theorem L89_6 : V 89 6 349593501 (h4l89_6 x) := plainMerge01 130245867 219345386 (L88_6 h) (L88_5 h) (by decide)
private theorem L89_7 : V 89 7 388418760 (h4l89_7 x) := plainMerge01 169069960 219343605 (L88_7 h) (L88_6 h) (by decide)
private theorem L90_0 : V 90 0 193047590 x := seedZero h
private theorem L90_1 : V 90 1 212128780 (h4l88_1 x) := plainKeep (L89_1 h) (by decide)
private theorem L90_2 : V 90 2 236760137 (h4l90_2 x) := by rw [h4l90_2_at h]; exact plainMerge01 2388732 234371333 (L89_2 h) (L89_1 h) (by decide)
private theorem L90_3 : V 90 3 260055825 (h4l90_3 x) := plainMerge01 25684359 234371275 (L89_3 h) (L89_2 h) (by decide)
private theorem L90_4 : V 90 4 285062581 (h4l90_4 x) := plainMerge01 50690996 234371046 (L89_4 h) (L89_3 h) (by decide)
private theorem L90_5 : V 90 5 319670156 (h4l90_5 x) := plainMerge01 85298223 234370851 (L89_5 h) (L89_4 h) (by decide)
private theorem L90_6 : V 90 6 349593501 (h4l90_6 x) := plainMerge01 115221025 234370228 (L89_6 h) (L89_5 h) (by decide)
private theorem L90_7 : V 90 7 388418760 (h4l90_7 x) := plainMerge01 154045118 234368447 (L89_7 h) (L89_6 h) (by decide)
private theorem L91_0 : V 91 0 193047590 x := seedZero h
private theorem L91_1 : V 91 1 212128780 (h4l88_1 x) := plainKeep (L90_1 h) (by decide)
private theorem L91_2 : V 91 2 236760137 (h4l90_2 x) := plainKeep (L90_2 h) (by decide)
private theorem L91_3 : V 91 3 260055825 (h4l91_3 x) := plainMerge01 17888884 242166750 (L90_3 h) (L90_2 h) (by decide)
private theorem L91_4 : V 91 4 285062581 (h4l91_4 x) := plainMerge01 42895521 242166521 (L90_4 h) (L90_3 h) (by decide)
private theorem L91_5 : V 91 5 319670156 (h4l91_5 x) := plainMerge01 77502748 242166326 (L90_5 h) (L90_4 h) (by decide)
private theorem L91_6 : V 91 6 349593501 (h4l91_6 x) := plainMerge01 107425550 242165703 (L90_6 h) (L90_5 h) (by decide)
private theorem L91_7 : V 91 7 388418760 (h4l91_7 x) := plainMerge01 146249643 242163922 (L90_7 h) (L90_6 h) (by decide)
private theorem L92_0 : V 92 0 193047590 x := seedZero h
private theorem L92_1 : V 92 1 212128780 (h4l88_1 x) := plainKeep (L91_1 h) (by decide)
private theorem L92_2 : V 92 2 236760137 (h4l90_2 x) := plainKeep (L91_2 h) (by decide)
private theorem L92_3 : V 92 3 260055825 (h4l92_3 x) := by rw [h4l92_3_at h]; exact plainMerge01 1716178 258339456 (L91_3 h) (L91_2 h) (by decide)
private theorem L92_4 : V 92 4 285062581 (h4l92_4 x) := plainMerge01 26722815 258339227 (L91_4 h) (L91_3 h) (by decide)
private theorem L92_5 : V 92 5 319670156 (h4l92_5 x) := plainMerge01 61330042 258339032 (L91_5 h) (L91_4 h) (by decide)
private theorem L92_6 : V 92 6 349593501 (h4l92_6 x) := plainMerge01 91252844 258338409 (L91_6 h) (L91_5 h) (by decide)
private theorem L92_7 : V 92 7 388418760 (h4l92_7 x) := plainMerge01 130076937 258336628 (L91_7 h) (L91_6 h) (by decide)
private theorem L93_0 : V 93 0 193047590 x := seedZero h
private theorem L93_1 : V 93 1 212128780 (h4l88_1 x) := plainKeep (L92_1 h) (by decide)
private theorem L93_2 : V 93 2 236760137 (h4l90_2 x) := plainKeep (L92_2 h) (by decide)
private theorem L93_3 : V 93 3 260055825 (h4l92_3 x) := plainKeep (L92_3 h) (by decide)
private theorem L93_4 : V 93 4 285062581 (h4l93_4 x) := by rw [h4l93_4_at h]; exact plainMerge01 18339248 266722794 (L92_4 h) (L92_3 h) (by decide)
private theorem L93_5 : V 93 5 319670156 (h4l93_5 x) := by rw [h4l93_5_at h]; exact plainMerge01 52946475 266722599 (L92_5 h) (L92_4 h) (by decide)
private theorem L93_6 : V 93 6 349593501 (h4l93_6 x) := by rw [h4l93_6_at h]; exact plainMerge01 82869277 266721976 (L92_6 h) (L92_5 h) (by decide)
private theorem L93_7 : V 93 7 388418760 (h4l93_7 x) := by rw [h4l93_7_at h]; exact plainMerge01 121693370 266720195 (L92_7 h) (L92_6 h) (by decide)
private theorem L94_0 : V 94 0 193047590 x := seedZero h
private theorem L94_1 : V 94 1 212128780 (h4l88_1 x) := plainKeep (L93_1 h) (by decide)
private theorem L94_2 : V 94 2 236760137 (h4l90_2 x) := plainKeep (L93_2 h) (by decide)
private theorem L94_3 : V 94 3 260055825 (h4l92_3 x) := plainKeep (L93_3 h) (by decide)
private theorem L94_4 : V 94 4 285062581 (h4l94_4 x) := by rw [h4l94_4_at h]; exact plainMerge01 5383371 279678671 (L93_4 h) (L93_3 h) (by decide)
private theorem L94_5 : V 94 5 319670156 (h4l94_5 x) := plainMerge01 39990598 279678476 (L93_5 h) (L93_4 h) (by decide)
private theorem L94_6 : V 94 6 349593501 (h4l94_6 x) := plainMerge01 69913400 279677853 (L93_6 h) (L93_5 h) (by decide)
private theorem L94_7 : V 94 7 388418760 (h4l94_7 x) := plainMerge01 108737493 279676072 (L93_7 h) (L93_6 h) (by decide)
private theorem L95_0 : V 95 0 193047590 x := seedZero h
private theorem L95_1 : V 95 1 212128780 (h4l88_1 x) := plainKeep (L94_1 h) (by decide)
private theorem L95_2 : V 95 2 236760137 (h4l90_2 x) := plainKeep (L94_2 h) (by decide)
private theorem L95_3 : V 95 3 260055825 (h4l92_3 x) := plainKeep (L94_3 h) (by decide)
private theorem L95_4 : V 95 4 285062581 (h4l94_4 x) := plainKeep (L94_4 h) (by decide)
private theorem L95_5 : V 95 5 319670156 (h4l95_5 x) := plainMerge01 12668715 307000359 (L94_5 h) (L94_4 h) (by decide)
private theorem L95_6 : V 95 6 349593501 (h4l95_6 x) := plainMerge01 42591517 306999736 (L94_6 h) (L94_5 h) (by decide)
private theorem L95_7 : V 95 7 388418760 (h4l95_7 x) := plainMerge01 81415610 306997955 (L94_7 h) (L94_6 h) (by decide)
private theorem L96_0 : V 96 0 193047590 x := seedZero h
private theorem L96_1 : V 96 1 212128780 (h4l88_1 x) := plainKeep (L95_1 h) (by decide)
private theorem L96_2 : V 96 2 236760137 (h4l90_2 x) := plainKeep (L95_2 h) (by decide)
private theorem L96_3 : V 96 3 260055825 (h4l92_3 x) := plainKeep (L95_3 h) (by decide)
private theorem L96_4 : V 96 4 285062581 (h4l94_4 x) := plainKeep (L95_4 h) (by decide)
private theorem L96_5 : V 96 5 319670156 (h4l96_5 x) := by rw [h4l96_5_at h]; exact plainMerge01 7927476 311741598 (L95_5 h) (L95_4 h) (by decide)
private theorem L96_6 : V 96 6 349593501 (h4l96_6 x) := by rw [h4l96_6_at h]; exact plainMerge01 37850278 311740975 (L95_6 h) (L95_5 h) (by decide)
private theorem L96_7 : V 96 7 388418760 (h4l96_7 x) := plainMerge01 76674371 311739194 (L95_7 h) (L95_6 h) (by decide)
private theorem L97_0 : V 97 0 193047590 x := seedZero h
private theorem L97_1 : V 97 1 212128780 (h4l88_1 x) := plainKeep (L96_1 h) (by decide)
private theorem L97_2 : V 97 2 236760137 (h4l90_2 x) := plainKeep (L96_2 h) (by decide)
private theorem L97_3 : V 97 3 260055825 (h4l92_3 x) := plainKeep (L96_3 h) (by decide)
private theorem L97_4 : V 97 4 285062581 (h4l94_4 x) := plainKeep (L96_4 h) (by decide)
private theorem L97_5 : V 97 5 319670156 (h4l96_5 x) := plainKeep (L96_5 h) (by decide)
private theorem L97_6 : V 97 6 349593501 (h4l96_6 x) := plainKeep (L96_6 h) (by decide)
private theorem L97_7 : V 97 7 388418760 (h4l97_7 x) := plainMerge01 31490813 356922752 (L96_7 h) (L96_6 h) (by decide)
private theorem L98_0 : V 98 0 193047590 x := seedZero h
private theorem L98_1 : V 98 1 212128780 (h4l88_1 x) := plainKeep (L97_1 h) (by decide)
private theorem L98_2 : V 98 2 236760137 (h4l90_2 x) := plainKeep (L97_2 h) (by decide)
private theorem L98_3 : V 98 3 260055825 (h4l92_3 x) := plainKeep (L97_3 h) (by decide)
private theorem L98_4 : V 98 4 285062581 (h4l94_4 x) := plainKeep (L97_4 h) (by decide)
private theorem L98_5 : V 98 5 319670156 (h4l96_5 x) := plainKeep (L97_5 h) (by decide)
private theorem L98_6 : V 98 6 349593501 (h4l96_6 x) := plainKeep (L97_6 h) (by decide)
private theorem L98_7 : V 98 7 388418760 (h4l98_7 x) := by rw [h4l98_7_at h]; exact plainMerge01 15391405 373022160 (L97_7 h) (L97_6 h) (by decide)
private theorem L99_0 : V 99 0 193047590 x := seedZero h
private theorem L99_1 : V 99 1 212128780 (h4l88_1 x) := plainKeep (L98_1 h) (by decide)
private theorem L99_2 : V 99 2 236760137 (h4l90_2 x) := plainKeep (L98_2 h) (by decide)
private theorem L99_3 : V 99 3 260055825 (h4l92_3 x) := plainKeep (L98_3 h) (by decide)
private theorem L99_4 : V 99 4 285062581 (h4l94_4 x) := plainKeep (L98_4 h) (by decide)
private theorem L99_5 : V 99 5 319670156 (h4l96_5 x) := plainKeep (L98_5 h) (by decide)
private theorem L99_6 : V 99 6 349593501 (h4l96_6 x) := plainKeep (L98_6 h) (by decide)
private theorem L99_7 : V 99 7 388418760 (h4l98_7 x) := plainKeep (L98_7 h) (by decide)
private theorem L100_0 : V 100 0 193047590 x := seedZero h
private theorem L100_1 : V 100 1 212128780 (h4l88_1 x) := plainKeep (L99_1 h) (by decide)
private theorem L100_2 : V 100 2 236760137 (h4l90_2 x) := plainKeep (L99_2 h) (by decide)
private theorem L100_3 : V 100 3 260055825 (h4l92_3 x) := plainKeep (L99_3 h) (by decide)
private theorem L100_4 : V 100 4 285062581 (h4l94_4 x) := plainKeep (L99_4 h) (by decide)
private theorem L100_5 : V 100 5 319670156 (h4l96_5 x) := plainKeep (L99_5 h) (by decide)
private theorem L100_6 : V 100 6 349593501 (h4l96_6 x) := plainKeep (L99_6 h) (by decide)
private theorem L100_7 : V 100 7 388418760 (h4l98_7 x) := plainKeep (L99_7 h) (by decide)
private theorem L101_0 : V 101 0 193047590 x := seedZero h
private theorem L101_1 : V 101 1 212128780 (h4l88_1 x) := plainKeep (L100_1 h) (by decide)
private theorem L101_2 : V 101 2 236760137 (h4l90_2 x) := plainKeep (L100_2 h) (by decide)
private theorem L101_3 : V 101 3 260055825 (h4l92_3 x) := plainKeep (L100_3 h) (by decide)
private theorem L101_4 : V 101 4 285062581 (h4l94_4 x) := plainKeep (L100_4 h) (by decide)
private theorem L101_5 : V 101 5 319670156 (h4l96_5 x) := plainKeep (L100_5 h) (by decide)
private theorem L101_6 : V 101 6 349593501 (h4l96_6 x) := plainKeep (L100_6 h) (by decide)
private theorem L101_7 : V 101 7 388418760 (h4l98_7 x) := plainKeep (L100_7 h) (by decide)
private theorem L102_0 : V 102 0 193047590 x := seedZero h
private theorem L102_1 : V 102 1 212128780 (h4l88_1 x) := plainKeep (L101_1 h) (by decide)
private theorem L102_2 : V 102 2 236760137 (h4l90_2 x) := plainKeep (L101_2 h) (by decide)
private theorem L102_3 : V 102 3 260055825 (h4l92_3 x) := plainKeep (L101_3 h) (by decide)
private theorem L102_4 : V 102 4 285062581 (h4l94_4 x) := plainKeep (L101_4 h) (by decide)
private theorem L102_5 : V 102 5 319670156 (h4l96_5 x) := plainKeep (L101_5 h) (by decide)
private theorem L102_6 : V 102 6 349593501 (h4l96_6 x) := plainKeep (L101_6 h) (by decide)
private theorem L102_7 : V 102 7 388418760 (h4l98_7 x) := plainKeep (L101_7 h) (by decide)
private theorem L103_0 : V 103 0 193047590 x := seedZero h
private theorem L103_1 : V 103 1 212128780 (h4l88_1 x) := plainKeep (L102_1 h) (by decide)
private theorem L103_2 : V 103 2 236760137 (h4l90_2 x) := plainKeep (L102_2 h) (by decide)
private theorem L103_3 : V 103 3 260055825 (h4l92_3 x) := plainKeep (L102_3 h) (by decide)
private theorem L103_4 : V 103 4 285062581 (h4l94_4 x) := plainKeep (L102_4 h) (by decide)
private theorem L103_5 : V 103 5 319670156 (h4l96_5 x) := plainKeep (L102_5 h) (by decide)
private theorem L103_6 : V 103 6 349593501 (h4l96_6 x) := plainKeep (L102_6 h) (by decide)
private theorem L103_7 : V 103 7 388418760 (h4l98_7 x) := plainKeep (L102_7 h) (by decide)
private theorem L104_0 : V 104 0 193047590 x := seedZero h
private theorem L104_1 : V 104 1 212128780 (h4l88_1 x) := plainKeep (L103_1 h) (by decide)
private theorem L104_2 : V 104 2 236760137 (h4l90_2 x) := plainKeep (L103_2 h) (by decide)
private theorem L104_3 : V 104 3 260055825 (h4l92_3 x) := plainKeep (L103_3 h) (by decide)
private theorem L104_4 : V 104 4 285062581 (h4l94_4 x) := plainKeep (L103_4 h) (by decide)
private theorem L104_5 : V 104 5 319670156 (h4l96_5 x) := plainKeep (L103_5 h) (by decide)
private theorem L104_6 : V 104 6 349593501 (h4l96_6 x) := plainKeep (L103_6 h) (by decide)
private theorem L104_7 : V 104 7 388418760 (h4l98_7 x) := plainKeep (L103_7 h) (by decide)
private theorem L105_0 : V 105 0 193047590 x := seedZero h
private theorem L105_1 : V 105 1 212128780 (h4l88_1 x) := plainKeep (L104_1 h) (by decide)
private theorem L105_2 : V 105 2 236760137 (h4l90_2 x) := plainKeep (L104_2 h) (by decide)
private theorem L105_3 : V 105 3 260055825 (h4l92_3 x) := plainKeep (L104_3 h) (by decide)
private theorem L105_4 : V 105 4 285062581 (h4l94_4 x) := plainKeep (L104_4 h) (by decide)
private theorem L105_5 : V 105 5 319670156 (h4l96_5 x) := plainKeep (L104_5 h) (by decide)
private theorem L105_6 : V 105 6 349593501 (h4l96_6 x) := plainKeep (L104_6 h) (by decide)
private theorem L105_7 : V 105 7 388418760 (h4l98_7 x) := plainKeep (L104_7 h) (by decide)
private theorem L106_0 : V 106 0 193047590 x := seedZero h
private theorem L106_1 : V 106 1 212128780 (h4l88_1 x) := plainKeep (L105_1 h) (by decide)
private theorem L106_2 : V 106 2 236760137 (h4l90_2 x) := plainKeep (L105_2 h) (by decide)
private theorem L106_3 : V 106 3 260055825 (h4l92_3 x) := plainKeep (L105_3 h) (by decide)
private theorem L106_4 : V 106 4 285062581 (h4l94_4 x) := plainKeep (L105_4 h) (by decide)
private theorem L106_5 : V 106 5 319670156 (h4l96_5 x) := plainKeep (L105_5 h) (by decide)
private theorem L106_6 : V 106 6 349593501 (h4l96_6 x) := plainKeep (L105_6 h) (by decide)
private theorem L106_7 : V 106 7 388418760 (h4l98_7 x) := plainKeep (L105_7 h) (by decide)
private theorem L107_0 : V 107 0 193047590 x := seedZero h
private theorem L107_1 : V 107 1 212128780 (h4l88_1 x) := plainKeep (L106_1 h) (by decide)
private theorem L107_2 : V 107 2 236760137 (h4l90_2 x) := plainKeep (L106_2 h) (by decide)
private theorem L107_3 : V 107 3 260055825 (h4l92_3 x) := plainKeep (L106_3 h) (by decide)
private theorem L107_4 : V 107 4 285062581 (h4l94_4 x) := plainKeep (L106_4 h) (by decide)
private theorem L107_5 : V 107 5 319670156 (h4l96_5 x) := plainKeep (L106_5 h) (by decide)
private theorem L107_6 : V 107 6 349593501 (h4l96_6 x) := plainKeep (L106_6 h) (by decide)
private theorem L107_7 : V 107 7 388418760 (h4l98_7 x) := plainKeep (L106_7 h) (by decide)
private theorem L108_0 : V 108 0 193047590 x := seedZero h
private theorem L108_1 : V 108 1 212128780 (h4l88_1 x) := plainKeep (L107_1 h) (by decide)
private theorem L108_2 : V 108 2 236760137 (h4l90_2 x) := plainKeep (L107_2 h) (by decide)
private theorem L108_3 : V 108 3 260055825 (h4l92_3 x) := plainKeep (L107_3 h) (by decide)
private theorem L108_4 : V 108 4 285062581 (h4l94_4 x) := plainKeep (L107_4 h) (by decide)
private theorem L108_5 : V 108 5 319670156 (h4l96_5 x) := plainKeep (L107_5 h) (by decide)
private theorem L108_6 : V 108 6 349593501 (h4l96_6 x) := plainKeep (L107_6 h) (by decide)
private theorem L108_7 : V 108 7 388418760 (h4l98_7 x) := plainKeep (L107_7 h) (by decide)
private theorem L109_0 : V 109 0 193047590 x := seedZero h
private theorem L109_1 : V 109 1 212128780 (h4l88_1 x) := plainKeep (L108_1 h) (by decide)
private theorem L109_2 : V 109 2 236760137 (h4l90_2 x) := plainKeep (L108_2 h) (by decide)
private theorem L109_3 : V 109 3 260055825 (h4l92_3 x) := plainKeep (L108_3 h) (by decide)
private theorem L109_4 : V 109 4 285062581 (h4l94_4 x) := plainKeep (L108_4 h) (by decide)
private theorem L109_5 : V 109 5 319670156 (h4l96_5 x) := plainKeep (L108_5 h) (by decide)
private theorem L109_6 : V 109 6 349593501 (h4l96_6 x) := plainKeep (L108_6 h) (by decide)
private theorem L109_7 : V 109 7 388418760 (h4l98_7 x) := plainKeep (L108_7 h) (by decide)
private theorem L110_0 : V 110 0 193047590 x := seedZero h
private theorem L110_1 : V 110 1 212128780 (h4l88_1 x) := plainKeep (L109_1 h) (by decide)
private theorem L110_2 : V 110 2 236760137 (h4l90_2 x) := plainKeep (L109_2 h) (by decide)
private theorem L110_3 : V 110 3 260055825 (h4l92_3 x) := plainKeep (L109_3 h) (by decide)
private theorem L110_4 : V 110 4 285062581 (h4l94_4 x) := plainKeep (L109_4 h) (by decide)
private theorem L110_5 : V 110 5 319670156 (h4l96_5 x) := plainKeep (L109_5 h) (by decide)
private theorem L110_6 : V 110 6 349593501 (h4l96_6 x) := plainKeep (L109_6 h) (by decide)
private theorem L110_7 : V 110 7 388418760 (h4l98_7 x) := plainKeep (L109_7 h) (by decide)
private theorem L111_0 : V 111 0 193047590 x := seedZero h
private theorem L111_1 : V 111 1 212128780 (h4l88_1 x) := plainKeep (L110_1 h) (by decide)
private theorem L111_2 : V 111 2 236760137 (h4l90_2 x) := plainKeep (L110_2 h) (by decide)
private theorem L111_3 : V 111 3 260055825 (h4l92_3 x) := plainKeep (L110_3 h) (by decide)
private theorem L111_4 : V 111 4 285062581 (h4l94_4 x) := plainKeep (L110_4 h) (by decide)
private theorem L111_5 : V 111 5 319670156 (h4l96_5 x) := plainKeep (L110_5 h) (by decide)
private theorem L111_6 : V 111 6 349593501 (h4l96_6 x) := plainKeep (L110_6 h) (by decide)
private theorem L111_7 : V 111 7 388418760 (h4l98_7 x) := plainKeep (L110_7 h) (by decide)
private theorem L112_0 : V 112 0 193047590 x := seedZero h
private theorem L112_1 : V 112 1 212128780 (h4l88_1 x) := plainKeep (L111_1 h) (by decide)
private theorem L112_2 : V 112 2 236760137 (h4l90_2 x) := plainKeep (L111_2 h) (by decide)
private theorem L112_3 : V 112 3 260055825 (h4l92_3 x) := plainKeep (L111_3 h) (by decide)
private theorem L112_4 : V 112 4 285062581 (h4l94_4 x) := plainKeep (L111_4 h) (by decide)
private theorem L112_5 : V 112 5 319670156 (h4l96_5 x) := plainKeep (L111_5 h) (by decide)
private theorem L112_6 : V 112 6 349593501 (h4l96_6 x) := plainKeep (L111_6 h) (by decide)
private theorem L112_7 : V 112 7 388418760 (h4l98_7 x) := plainKeep (L111_7 h) (by decide)
private theorem L113_0 : V 113 0 193047590 x := seedZero h
private theorem L113_1 : V 113 1 212128780 (h4l88_1 x) := plainKeep (L112_1 h) (by decide)
private theorem L113_2 : V 113 2 236760137 (h4l90_2 x) := plainKeep (L112_2 h) (by decide)
private theorem L113_3 : V 113 3 260055825 (h4l92_3 x) := plainKeep (L112_3 h) (by decide)
private theorem L113_4 : V 113 4 285062581 (h4l94_4 x) := plainKeep (L112_4 h) (by decide)
private theorem L113_5 : V 113 5 319670156 (h4l96_5 x) := plainKeep (L112_5 h) (by decide)
private theorem L113_6 : V 113 6 349593501 (h4l96_6 x) := plainKeep (L112_6 h) (by decide)
private theorem L113_7 : V 113 7 388418760 (h4l98_7 x) := plainKeep (L112_7 h) (by decide)
private theorem L114_0 : V 114 0 193047590 x := seedZero h
private theorem L114_1 : V 114 1 212128780 (h4l88_1 x) := plainKeep (L113_1 h) (by decide)
private theorem L114_2 : V 114 2 236760137 (h4l90_2 x) := plainKeep (L113_2 h) (by decide)
private theorem L114_3 : V 114 3 260055825 (h4l92_3 x) := plainKeep (L113_3 h) (by decide)
private theorem L114_4 : V 114 4 285062581 (h4l94_4 x) := plainKeep (L113_4 h) (by decide)
private theorem L114_5 : V 114 5 319670156 (h4l96_5 x) := plainKeep (L113_5 h) (by decide)
private theorem L114_6 : V 114 6 349593501 (h4l96_6 x) := plainKeep (L113_6 h) (by decide)
private theorem L114_7 : V 114 7 388418760 (h4l98_7 x) := plainKeep (L113_7 h) (by decide)
private theorem L115_0 : V 115 0 193047590 x := seedZero h
private theorem L115_1 : V 115 1 212128780 (h4l88_1 x) := plainKeep (L114_1 h) (by decide)
private theorem L115_2 : V 115 2 236760137 (h4l90_2 x) := plainKeep (L114_2 h) (by decide)
private theorem L115_3 : V 115 3 260055825 (h4l92_3 x) := plainKeep (L114_3 h) (by decide)
private theorem L115_4 : V 115 4 285062581 (h4l94_4 x) := plainKeep (L114_4 h) (by decide)
private theorem L115_5 : V 115 5 319670156 (h4l96_5 x) := plainKeep (L114_5 h) (by decide)
private theorem L115_6 : V 115 6 349593501 (h4l96_6 x) := plainKeep (L114_6 h) (by decide)
private theorem L115_7 : V 115 7 388418760 (h4l98_7 x) := plainKeep (L114_7 h) (by decide)
private theorem L116_0 : V 116 0 193047590 x := seedZero h
private theorem L116_1 : V 116 1 212128780 (h4l88_1 x) := plainKeep (L115_1 h) (by decide)
private theorem L116_2 : V 116 2 236760137 (h4l90_2 x) := plainKeep (L115_2 h) (by decide)
private theorem L116_3 : V 116 3 260055825 (h4l92_3 x) := plainKeep (L115_3 h) (by decide)
private theorem L116_4 : V 116 4 285062581 (h4l94_4 x) := plainKeep (L115_4 h) (by decide)
private theorem L116_5 : V 116 5 319670156 (h4l96_5 x) := plainKeep (L115_5 h) (by decide)
private theorem L116_6 : V 116 6 349593501 (h4l96_6 x) := plainKeep (L115_6 h) (by decide)
private theorem L116_7 : V 116 7 388418760 (h4l98_7 x) := plainKeep (L115_7 h) (by decide)
private theorem L117_0 : V 117 0 193047590 x := seedZero h
private theorem L117_1 : V 117 1 212128780 (h4l88_1 x) := plainKeep (L116_1 h) (by decide)
private theorem L117_2 : V 117 2 236760137 (h4l90_2 x) := plainKeep (L116_2 h) (by decide)
private theorem L117_3 : V 117 3 260055825 (h4l92_3 x) := plainKeep (L116_3 h) (by decide)
private theorem L117_4 : V 117 4 285062581 (h4l94_4 x) := plainKeep (L116_4 h) (by decide)
private theorem L117_5 : V 117 5 319670156 (h4l96_5 x) := plainKeep (L116_5 h) (by decide)
private theorem L117_6 : V 117 6 349593501 (h4l96_6 x) := plainKeep (L116_6 h) (by decide)
private theorem L117_7 : V 117 7 388418760 (h4l98_7 x) := plainKeep (L116_7 h) (by decide)
private theorem L118_0 : V 118 0 193047590 x := seedZero h
private theorem L118_1 : V 118 1 212128780 (h4l88_1 x) := plainKeep (L117_1 h) (by decide)
private theorem L118_2 : V 118 2 236760137 (h4l90_2 x) := plainKeep (L117_2 h) (by decide)
private theorem L118_3 : V 118 3 260055825 (h4l92_3 x) := plainKeep (L117_3 h) (by decide)
private theorem L118_4 : V 118 4 285062581 (h4l94_4 x) := plainKeep (L117_4 h) (by decide)
private theorem L118_5 : V 118 5 319670156 (h4l96_5 x) := plainKeep (L117_5 h) (by decide)
private theorem L118_6 : V 118 6 349593501 (h4l96_6 x) := plainKeep (L117_6 h) (by decide)
private theorem L118_7 : V 118 7 388418760 (h4l98_7 x) := plainKeep (L117_7 h) (by decide)
private theorem L119_0 : V 119 0 193047590 x := seedZero h
private theorem L119_1 : V 119 1 212128780 (h4l88_1 x) := plainKeep (L118_1 h) (by decide)
private theorem L119_2 : V 119 2 236760137 (h4l90_2 x) := plainKeep (L118_2 h) (by decide)
private theorem L119_3 : V 119 3 260055825 (h4l92_3 x) := plainKeep (L118_3 h) (by decide)
private theorem L119_4 : V 119 4 285062581 (h4l94_4 x) := plainKeep (L118_4 h) (by decide)
private theorem L119_5 : V 119 5 319670156 (h4l96_5 x) := plainKeep (L118_5 h) (by decide)
private theorem L119_6 : V 119 6 349593501 (h4l96_6 x) := plainKeep (L118_6 h) (by decide)
private theorem L119_7 : V 119 7 388418760 (h4l98_7 x) := plainKeep (L118_7 h) (by decide)
private theorem L120_0 : V 120 0 193047590 x := seedZero h
private theorem L120_1 : V 120 1 212128780 (h4l88_1 x) := plainKeep (L119_1 h) (by decide)
private theorem L120_2 : V 120 2 236760137 (h4l90_2 x) := plainKeep (L119_2 h) (by decide)
private theorem L120_3 : V 120 3 260055825 (h4l92_3 x) := plainKeep (L119_3 h) (by decide)
private theorem L120_4 : V 120 4 285062581 (h4l94_4 x) := plainKeep (L119_4 h) (by decide)
private theorem L120_5 : V 120 5 319670156 (h4l96_5 x) := plainKeep (L119_5 h) (by decide)
private theorem L120_6 : V 120 6 349593501 (h4l96_6 x) := plainKeep (L119_6 h) (by decide)
private theorem L120_7 : V 120 7 388418760 (h4l98_7 x) := plainKeep (L119_7 h) (by decide)
private theorem L121_0 : V 121 0 193047590 x := seedZero h
private theorem L121_1 : V 121 1 212128780 (h4l88_1 x) := plainKeep (L120_1 h) (by decide)
private theorem L121_2 : V 121 2 236760137 (h4l90_2 x) := plainKeep (L120_2 h) (by decide)
private theorem L121_3 : V 121 3 260055825 (h4l92_3 x) := plainKeep (L120_3 h) (by decide)
private theorem L121_4 : V 121 4 285062581 (h4l94_4 x) := plainKeep (L120_4 h) (by decide)
private theorem L121_5 : V 121 5 319670156 (h4l96_5 x) := plainKeep (L120_5 h) (by decide)
private theorem L121_6 : V 121 6 349593501 (h4l96_6 x) := plainKeep (L120_6 h) (by decide)
private theorem L121_7 : V 121 7 388418760 (h4l98_7 x) := plainKeep (L120_7 h) (by decide)
private theorem L122_0 : V 122 0 193047590 x := seedZero h
private theorem L122_1 : V 122 1 212128780 (h4l88_1 x) := plainKeep (L121_1 h) (by decide)
private theorem L122_2 : V 122 2 236760137 (h4l90_2 x) := plainKeep (L121_2 h) (by decide)
private theorem L122_3 : V 122 3 260055825 (h4l92_3 x) := plainKeep (L121_3 h) (by decide)
private theorem L122_4 : V 122 4 285062581 (h4l94_4 x) := plainKeep (L121_4 h) (by decide)
private theorem L122_5 : V 122 5 319670156 (h4l96_5 x) := plainKeep (L121_5 h) (by decide)
private theorem L122_6 : V 122 6 349593501 (h4l96_6 x) := plainKeep (L121_6 h) (by decide)
private theorem L122_7 : V 122 7 388418760 (h4l98_7 x) := plainKeep (L121_7 h) (by decide)
private theorem L123_0 : V 123 0 193047590 x := seedZero h
private theorem L123_1 : V 123 1 212128780 (h4l88_1 x) := plainKeep (L122_1 h) (by decide)
private theorem L123_2 : V 123 2 236760137 (h4l90_2 x) := plainKeep (L122_2 h) (by decide)
private theorem L123_3 : V 123 3 260055825 (h4l92_3 x) := plainKeep (L122_3 h) (by decide)
private theorem L123_4 : V 123 4 285062581 (h4l94_4 x) := plainKeep (L122_4 h) (by decide)
private theorem L123_5 : V 123 5 319670156 (h4l96_5 x) := plainKeep (L122_5 h) (by decide)
private theorem L123_6 : V 123 6 349593501 (h4l96_6 x) := plainKeep (L122_6 h) (by decide)
private theorem L123_7 : V 123 7 388418760 (h4l98_7 x) := plainKeep (L122_7 h) (by decide)
private theorem L124_0 : V 124 0 193047590 x := seedZero h
private theorem L124_1 : V 124 1 212128780 (h4l88_1 x) := plainKeep (L123_1 h) (by decide)
private theorem L124_2 : V 124 2 236760137 (h4l90_2 x) := plainKeep (L123_2 h) (by decide)
private theorem L124_3 : V 124 3 260055825 (h4l92_3 x) := plainKeep (L123_3 h) (by decide)
private theorem L124_4 : V 124 4 285062581 (h4l94_4 x) := plainKeep (L123_4 h) (by decide)
private theorem L124_5 : V 124 5 319670156 (h4l96_5 x) := plainKeep (L123_5 h) (by decide)
private theorem L124_6 : V 124 6 349593501 (h4l96_6 x) := plainKeep (L123_6 h) (by decide)
private theorem L124_7 : V 124 7 388418760 (h4l98_7 x) := plainKeep (L123_7 h) (by decide)
private theorem L125_0 : V 125 0 193047590 x := seedZero h
private theorem L125_1 : V 125 1 212128780 (h4l88_1 x) := plainKeep (L124_1 h) (by decide)
private theorem L125_2 : V 125 2 236760137 (h4l90_2 x) := plainKeep (L124_2 h) (by decide)
private theorem L125_3 : V 125 3 260055825 (h4l92_3 x) := plainKeep (L124_3 h) (by decide)
private theorem L125_4 : V 125 4 285062581 (h4l94_4 x) := plainKeep (L124_4 h) (by decide)
private theorem L125_5 : V 125 5 319670156 (h4l96_5 x) := plainKeep (L124_5 h) (by decide)
private theorem L125_6 : V 125 6 349593501 (h4l96_6 x) := plainKeep (L124_6 h) (by decide)
private theorem L125_7 : V 125 7 388418760 (h4l98_7 x) := plainKeep (L124_7 h) (by decide)
private theorem L126_0 : V 126 0 193047590 x := seedZero h
private theorem L126_1 : V 126 1 212128780 (h4l88_1 x) := plainKeep (L125_1 h) (by decide)
private theorem L126_2 : V 126 2 236760137 (h4l90_2 x) := plainKeep (L125_2 h) (by decide)
private theorem L126_3 : V 126 3 260055825 (h4l92_3 x) := plainKeep (L125_3 h) (by decide)
private theorem L126_4 : V 126 4 285062581 (h4l94_4 x) := plainKeep (L125_4 h) (by decide)
private theorem L126_5 : V 126 5 319670156 (h4l96_5 x) := plainKeep (L125_5 h) (by decide)
private theorem L126_6 : V 126 6 349593501 (h4l96_6 x) := plainKeep (L125_6 h) (by decide)
private theorem L126_7 : V 126 7 388418760 (h4l98_7 x) := plainKeep (L125_7 h) (by decide)
private theorem L127_0 : V 127 0 193047590 x := seedZero h
private theorem L127_1 : V 127 1 212128780 (h4l88_1 x) := plainKeep (L126_1 h) (by decide)
private theorem L127_2 : V 127 2 236760137 (h4l90_2 x) := plainKeep (L126_2 h) (by decide)
private theorem L127_3 : V 127 3 260055825 (h4l92_3 x) := plainKeep (L126_3 h) (by decide)
private theorem L127_4 : V 127 4 285062581 (h4l94_4 x) := plainKeep (L126_4 h) (by decide)
private theorem L127_5 : V 127 5 319670156 (h4l96_5 x) := plainKeep (L126_5 h) (by decide)
private theorem L127_6 : V 127 6 349593501 (h4l96_6 x) := plainKeep (L126_6 h) (by decide)
private theorem L127_7 : V 127 7 388418760 (h4l98_7 x) := plainKeep (L126_7 h) (by decide)
private theorem L128_0 : V 128 0 193047590 x := seedZero h
private theorem L128_1 : V 128 1 212128780 (h4l88_1 x) := plainKeep (L127_1 h) (by decide)
private theorem L128_2 : V 128 2 236760137 (h4l90_2 x) := plainKeep (L127_2 h) (by decide)
private theorem L128_3 : V 128 3 260055825 (h4l92_3 x) := plainKeep (L127_3 h) (by decide)
private theorem L128_4 : V 128 4 285062581 (h4l94_4 x) := plainKeep (L127_4 h) (by decide)
private theorem L128_5 : V 128 5 319670156 (h4l96_5 x) := plainKeep (L127_5 h) (by decide)
private theorem L128_6 : V 128 6 349593501 (h4l96_6 x) := plainKeep (L127_6 h) (by decide)
private theorem L128_7 : V 128 7 388418760 (h4l98_7 x) := plainKeep (L127_7 h) (by decide)
private theorem L129_0 : V 129 0 193047590 x := seedZero h
private theorem L129_1 : V 129 1 212128780 (h4l88_1 x) := plainKeep (L128_1 h) (by decide)
private theorem L129_2 : V 129 2 236760137 (h4l90_2 x) := plainKeep (L128_2 h) (by decide)
private theorem L129_3 : V 129 3 260055825 (h4l92_3 x) := plainKeep (L128_3 h) (by decide)
private theorem L129_4 : V 129 4 285062581 (h4l94_4 x) := plainKeep (L128_4 h) (by decide)
private theorem L129_5 : V 129 5 319670156 (h4l96_5 x) := plainKeep (L128_5 h) (by decide)
private theorem L129_6 : V 129 6 349593501 (h4l96_6 x) := plainKeep (L128_6 h) (by decide)
private theorem L129_7 : V 129 7 388418760 (h4l98_7 x) := plainKeep (L128_7 h) (by decide)
private theorem L130_0 : V 130 0 193047590 x := seedZero h
private theorem L130_1 : V 130 1 212128780 (h4l88_1 x) := plainKeep (L129_1 h) (by decide)
private theorem L130_2 : V 130 2 236760137 (h4l90_2 x) := plainKeep (L129_2 h) (by decide)
private theorem L130_3 : V 130 3 260055825 (h4l92_3 x) := plainKeep (L129_3 h) (by decide)
private theorem L130_4 : V 130 4 285062581 (h4l94_4 x) := plainKeep (L129_4 h) (by decide)
private theorem L130_5 : V 130 5 319670156 (h4l96_5 x) := plainKeep (L129_5 h) (by decide)
private theorem L130_6 : V 130 6 349593501 (h4l96_6 x) := plainKeep (L129_6 h) (by decide)
private theorem L130_7 : V 130 7 388418760 (h4l98_7 x) := plainKeep (L129_7 h) (by decide)
private theorem L131_0 : V 131 0 193047590 x := seedZero h
private theorem L131_1 : V 131 1 212128780 (h4l88_1 x) := plainKeep (L130_1 h) (by decide)
private theorem L131_2 : V 131 2 236760137 (h4l90_2 x) := plainKeep (L130_2 h) (by decide)
private theorem L131_3 : V 131 3 260055825 (h4l92_3 x) := plainKeep (L130_3 h) (by decide)
private theorem L131_4 : V 131 4 285062581 (h4l94_4 x) := plainKeep (L130_4 h) (by decide)
private theorem L131_5 : V 131 5 319670156 (h4l96_5 x) := plainKeep (L130_5 h) (by decide)
private theorem L131_6 : V 131 6 349593501 (h4l96_6 x) := plainKeep (L130_6 h) (by decide)
private theorem L131_7 : V 131 7 388418760 (h4l98_7 x) := plainKeep (L130_7 h) (by decide)
private theorem L132_0 : V 132 0 193047590 x := seedZero h
private theorem L132_1 : V 132 1 212128780 (h4l88_1 x) := plainKeep (L131_1 h) (by decide)
private theorem L132_2 : V 132 2 236760137 (h4l90_2 x) := plainKeep (L131_2 h) (by decide)
private theorem L132_3 : V 132 3 260055825 (h4l92_3 x) := plainKeep (L131_3 h) (by decide)
private theorem L132_4 : V 132 4 285062581 (h4l94_4 x) := plainKeep (L131_4 h) (by decide)
private theorem L132_5 : V 132 5 319670156 (h4l96_5 x) := plainKeep (L131_5 h) (by decide)
private theorem L132_6 : V 132 6 349593501 (h4l96_6 x) := plainKeep (L131_6 h) (by decide)
private theorem L132_7 : V 132 7 388418760 (h4l98_7 x) := plainKeep (L131_7 h) (by decide)
private theorem H0_0 : V 0 0 149357294 x := seedZero h
private theorem H1_0 : V 1 0 124826723 x := seedZero h
private theorem H1_1 : V 1 1 149357304 x := plainTake (H0_0 h) (by decide)
private theorem H2_0 : V 2 0 98848286 x := seedZero h
private theorem H2_1 : V 2 1 124826784 (h4h2_1 x) := plainMerge00 51 (H1_1 h) (H1_0 h) (by decide)
private theorem H2_2 : V 2 2 149357365 x := plainTake (H1_1 h) (by decide)
private theorem H3_0 : V 3 0 72122372 x := seedZero h
private theorem H3_1 : V 3 1 98848405 (h4h3_1 x) := plainMerge00 109 (H2_1 h) (H2_0 h) (by decide)
private theorem H3_2 : V 3 2 124826903 (h4h3_2 x) := plainMerge00 58 (H2_2 h) (H2_1 h) (by decide)
private theorem H3_3 : V 3 3 149357484 x := plainTake (H2_2 h) (by decide)
private theorem H4_0 : V 4 0 41414175 x := seedZero h
private theorem H4_1 : V 4 1 72122720 (h4h4_1 x) := plainMerge00 338 (H3_1 h) (H3_0 h) (by decide)
private theorem H4_2 : V 4 2 98848753 (h4h4_2 x) := plainMerge00 287 (H3_2 h) (H3_1 h) (by decide)
private theorem H4_3 : V 4 3 124827251 (h4h4_3 x) := plainMerge00 229 (H3_3 h) (H3_2 h) (by decide)
private theorem H4_4 : V 4 4 149357832 x := plainTake (H3_3 h) (by decide)
private theorem H5_0 : V 5 0 4402743 x := seedZero h
private theorem H5_1 : V 5 1 41414718 (h4h5_1 x) := plainMerge00 533 (H4_1 h) (H4_0 h) (by decide)
private theorem H5_2 : V 5 2 72123263 (h4h5_2 x) := plainMerge00 482 (H4_2 h) (H4_1 h) (by decide)
private theorem H5_3 : V 5 3 98849296 (h4h5_3 x) := plainMerge00 424 (H4_3 h) (H4_2 h) (by decide)
private theorem H5_4 : V 5 4 124827794 (h4h5_4 x) := plainMerge00 195 (H4_4 h) (H4_3 h) (by decide)
private theorem H5_5 : V 5 5 149358375 x := plainTake (H4_4 h) (by decide)
private theorem H6_1 : V 6 1 4403909 (h4h6_1 x) := plainMerge00 1156 (H5_1 h) (H5_0 h) (by decide)
private theorem H6_2 : V 6 2 41415884 (h4h6_2 x) := plainMerge00 1105 (H5_2 h) (H5_1 h) (by decide)
private theorem H6_3 : V 6 3 72124429 (h4h6_3 x) := plainMerge00 1047 (H5_3 h) (H5_2 h) (by decide)
private theorem H6_4 : V 6 4 98850462 (h4h6_4 x) := plainMerge00 818 (H5_4 h) (H5_3 h) (by decide)
private theorem H6_5 : V 6 5 124828960 (h4h6_5 x) := plainMerge00 623 (H5_5 h) (H5_4 h) (by decide)
private theorem H6_6 : V 6 6 149359541 x := plainTake (H5_5 h) (by decide)
private theorem H7_2 : V 7 2 4406856 (h4h7_2 x) := plainMerge00 2886 (H6_2 h) (H6_1 h) (by decide)
private theorem H7_3 : V 7 3 41418831 (h4h7_3 x) := plainMerge00 2828 (H6_3 h) (H6_2 h) (by decide)
private theorem H7_4 : V 7 4 72127376 (h4h7_4 x) := plainMerge00 2599 (H6_4 h) (H6_3 h) (by decide)
private theorem H7_5 : V 7 5 98853409 (h4h7_5 x) := plainMerge00 2404 (H6_5 h) (H6_4 h) (by decide)
private theorem H7_6 : V 7 6 124831907 (h4h7_6 x) := plainMerge00 1781 (H6_6 h) (H6_5 h) (by decide)
private theorem H7_7 : V 7 7 149362488 x := plainTake (H6_6 h) (by decide)
private theorem H8_3 : V 8 3 4410704 (h4h8_3 x) := plainMerge00 3729 (H7_3 h) (H7_2 h) (by decide)
private theorem H8_4 : V 8 4 41422679 (h4h8_4 x) := plainMerge00 3500 (H7_4 h) (H7_3 h) (by decide)
private theorem H8_5 : V 8 5 72131224 (h4h8_5 x) := plainMerge00 3305 (H7_5 h) (H7_4 h) (by decide)
private theorem H8_6 : V 8 6 98857257 (h4h8_6 x) := plainMerge00 2682 (H7_6 h) (H7_5 h) (by decide)
private theorem H8_7 : V 8 7 124835755 (h4h8_7 x) := plainMerge00 901 (H7_7 h) (H7_6 h) (by decide)
private theorem H8_8 : V 8 8 149366336 x := plainTake (H7_7 h) (by decide)
private theorem H9_4 : V 9 4 4418513 (h4h9_4 x) := plainMerge00 7461 (H8_4 h) (H8_3 h) (by decide)
private theorem H9_5 : V 9 5 41430488 (h4h9_5 x) := plainMerge00 7266 (H8_5 h) (H8_4 h) (by decide)
private theorem H9_6 : V 9 6 72139033 (h4h9_6 x) := plainMerge00 6643 (H8_6 h) (H8_5 h) (by decide)
private theorem H9_7 : V 9 7 98865066 (h4h9_7 x) := plainMerge00 4862 (H8_7 h) (H8_6 h) (by decide)
private theorem H9_8 : V 9 8 124843564 (h4h9_8 x) := plainMerge00 3961 (H8_8 h) (H8_7 h) (by decide)
private theorem H9_9 : V 9 9 149374145 x := plainTake (H8_8 h) (by decide)
private theorem H10_5 : V 10 5 4430287 (h4h10_5 x) := plainMerge00 11231 (H9_5 h) (H9_4 h) (by decide)
private theorem H10_6 : V 10 6 41442262 (h4h10_6 x) := plainMerge00 10608 (H9_6 h) (H9_5 h) (by decide)
private theorem H10_7 : V 10 7 72150807 (h4h10_7 x) := plainMerge00 8827 (H9_7 h) (H9_6 h) (by decide)
private theorem H10_8 : V 10 8 98876840 (h4h10_8 x) := plainMerge00 7926 (H9_8 h) (H9_7 h) (by decide)
private theorem H10_9 : V 10 9 124855338 (h4h10_9 x) := plainMerge00 3965 (H9_9 h) (H9_8 h) (by decide)
private theorem H10_10 : V 10 10 149385919 x := plainTake (H9_9 h) (by decide)
private theorem H11_6 : V 11 6 4444532 (h4h11_6 x) := plainMerge00 13079 (H10_6 h) (H10_5 h) (by decide)
private theorem H11_7 : V 11 7 41456507 (h4h11_7 x) := plainMerge00 11298 (H10_7 h) (H10_6 h) (by decide)
private theorem H11_8 : V 11 8 72165052 (h4h11_8 x) := plainMerge00 10397 (H10_8 h) (H10_7 h) (by decide)
private theorem H11_9 : V 11 9 98891085 (h4h11_9 x) := plainMerge00 6436 (H10_9 h) (H10_8 h) (by decide)
private theorem H11_10 : V 11 10 124869583 (h4h11_10 x) := plainMerge00 2471 (H10_10 h) (H10_9 h) (by decide)
private theorem H11_11 : V 11 11 149400164 x := plainTake (H10_10 h) (by decide)
private theorem H12_7 : V 12 7 4464864 (h4h12_7 x) := plainMerge00 17385 (H11_7 h) (H11_6 h) (by decide)
private theorem H12_8 : V 12 8 41476839 (h4h12_8 x) := plainMerge00 16484 (H11_8 h) (H11_7 h) (by decide)
private theorem H12_9 : V 12 9 72185384 (h4h12_9 x) := plainMerge00 12523 (H11_9 h) (H11_8 h) (by decide)
private theorem H12_10 : V 12 10 98911417 (h4h12_10 x) := plainMerge00 8558 (H11_10 h) (H11_9 h) (by decide)
private theorem H12_11 : V 12 11 124889915 (h4h12_11 x) := plainMerge00 6087 (H11_11 h) (H11_10 h) (by decide)
private theorem H12_12 : V 12 12 149420496 x := plainTake (H11_11 h) (by decide)
private theorem H13_8 : V 13 8 4497741 (h4h13_8 x) := plainMerge00 29029 (H12_8 h) (H12_7 h) (by decide)
private theorem H13_9 : V 13 9 41509716 (h4h13_9 x) := plainMerge00 25068 (H12_9 h) (H12_8 h) (by decide)
private theorem H13_10 : V 13 10 72218261 (h4h13_10 x) := plainMerge00 21103 (H12_10 h) (H12_9 h) (by decide)
private theorem H13_11 : V 13 11 98944294 (h4h13_11 x) := plainMerge00 18632 (H12_11 h) (H12_10 h) (by decide)
private theorem H13_12 : V 13 12 124922792 (h4h13_12 x) := plainMerge00 12545 (H12_12 h) (H12_11 h) (by decide)
private theorem H13_13 : V 13 13 149453373 x := plainTake (H12_12 h) (by decide)
private theorem H14_9 : V 14 9 4548230 (h4h14_9 x) := plainMerge00 42680 (H13_9 h) (H13_8 h) (by decide)
private theorem H14_10 : V 14 10 41560205 (h4h14_10 x) := plainMerge00 38715 (H13_10 h) (H13_9 h) (by decide)
private theorem H14_11 : V 14 11 72268750 (h4h14_11 x) := plainMerge00 36244 (H13_11 h) (H13_10 h) (by decide)
private theorem H14_12 : V 14 12 98994783 (h4h14_12 x) := plainMerge00 30157 (H13_12 h) (H13_11 h) (by decide)
private theorem H14_13 : V 14 13 124973281 (h4h14_13 x) := plainMerge00 17612 (H13_13 h) (H13_12 h) (by decide)
private theorem H14_14 : V 14 14 149503862 x := plainTake (H13_13 h) (by decide)
private theorem H15_10 : V 15 10 4605921 (h4h15_10 x) := plainMerge00 45917 (H14_10 h) (H14_9 h) (by decide)
private theorem H15_11 : V 15 11 41617896 (h4h15_11 x) := plainMerge00 43446 (H14_11 h) (H14_10 h) (by decide)
private theorem H15_12 : V 15 12 72326441 (h4h15_12 x) := plainMerge00 37359 (H14_12 h) (H14_11 h) (by decide)
private theorem H15_13 : V 15 13 99052474 (h4h15_13 x) := plainMerge00 24814 (H14_13 h) (H14_12 h) (by decide)
private theorem H15_14 : V 15 14 125030972 (h4h15_14 x) := plainMerge00 7202 (H14_14 h) (H14_13 h) (by decide)
private theorem H15_15 : V 15 15 149561553 x := plainTake (H14_14 h) (by decide)
private theorem H16_11 : V 16 11 4689884 (h4h16_11 x) := plainMerge00 69718 (H15_11 h) (H15_10 h) (by decide)
private theorem H16_12 : V 16 12 41701859 (h4h16_12 x) := plainMerge00 63631 (H15_12 h) (H15_11 h) (by decide)
private theorem H16_13 : V 16 13 72410404 (h4h16_13 x) := plainMerge00 51086 (H15_13 h) (H15_12 h) (by decide)
private theorem H16_14 : V 16 14 99136437 (h4h16_14 x) := plainMerge00 33474 (H15_14 h) (H15_13 h) (by decide)
private theorem H16_15 : V 16 15 125114935 (h4h16_15 x) := plainMerge00 26272 (H15_15 h) (H15_14 h) (by decide)
private theorem H16_16 : V 16 16 149645516 x := plainTake (H15_15 h) (by decide)
private theorem H17_12 : V 17 12 4795766 (h4h17_12 x) := plainMerge00 85550 (H16_12 h) (H16_11 h) (by decide)
private theorem H17_13 : V 17 13 41807741 (h4h17_13 x) := plainMerge00 73005 (H16_13 h) (H16_12 h) (by decide)
private theorem H17_14 : V 17 14 72516286 (h4h17_14 x) := plainMerge00 55393 (H16_14 h) (H16_13 h) (by decide)
private theorem H17_15 : V 17 15 99242319 (h4h17_15 x) := plainMerge00 48191 (H16_15 h) (H16_14 h) (by decide)
private theorem H17_16 : V 17 16 125220817 (h4h17_16 x) := plainMerge00 21919 (H16_16 h) (H16_15 h) (by decide)
private theorem H17_17 : V 17 17 149751398 x := plainTake (H16_16 h) (by decide)
private theorem H18_13 : V 18 13 4914092 (h4h18_13 x) := plainMerge00 85449 (H17_13 h) (H17_12 h) (by decide)
private theorem H18_14 : V 18 14 41926067 (h4h18_14 x) := plainMerge00 67837 (H17_14 h) (H17_13 h) (by decide)
private theorem H18_15 : V 18 15 72634612 (h4h18_15 x) := plainMerge00 60635 (H17_15 h) (H17_14 h) (by decide)
private theorem H18_16 : V 18 16 99360645 (h4h18_16 x) := plainMerge00 34363 (H17_16 h) (H17_15 h) (by decide)
private theorem H18_17 : V 18 17 125339143 (h4h18_17 x) := plainMerge00 12444 (H17_17 h) (H17_16 h) (by decide)
private theorem H18_18 : V 18 18 149869724 x := plainTake (H17_17 h) (by decide)
private theorem H19_14 : V 19 14 5076384 (h4h19_14 x) := plainMerge00 111803 (H18_14 h) (H18_13 h) (by decide)
private theorem H19_15 : V 19 15 42088359 (h4h19_15 x) := plainMerge00 104601 (H18_15 h) (H18_14 h) (by decide)
private theorem H19_16 : V 19 16 72796904 (h4h19_16 x) := plainMerge00 78329 (H18_16 h) (H18_15 h) (by decide)
private theorem H19_17 : V 19 17 99522937 (h4h19_17 x) := plainMerge00 56410 (H18_17 h) (H18_16 h) (by decide)
private theorem H19_18 : V 19 18 125501435 (h4h19_18 x) := plainMerge00 43966 (H18_18 h) (H18_17 h) (by decide)
private theorem H19_19 : V 19 19 150032016 x := plainTake (H18_18 h) (by decide)
private theorem H20_15 : V 20 15 5274127 (h4h20_15 x) := plainMerge00 140052 (H19_15 h) (H19_14 h) (by decide)
private theorem H20_16 : V 20 16 42286102 (h4h20_16 x) := plainMerge00 113780 (H19_16 h) (H19_15 h) (by decide)
private theorem H20_17 : V 20 17 72994647 (h4h20_17 x) := plainMerge00 91861 (H19_17 h) (H19_16 h) (by decide)
private theorem H20_18 : V 20 18 99720680 (h4h20_18 x) := plainMerge00 79417 (H19_18 h) (H19_17 h) (by decide)
private theorem H20_19 : V 20 19 125699178 (h4h20_19 x) := plainMerge00 35451 (H19_19 h) (H19_18 h) (by decide)
private theorem H20_20 : V 20 20 150229759 x := plainTake (H19_19 h) (by decide)
private theorem H21_16 : V 21 16 5535553 (h4h21_16 x) := plainMerge00 177463 (H20_16 h) (H20_15 h) (by decide)
private theorem H21_17 : V 21 17 42547528 (h4h21_17 x) := plainMerge00 155544 (H20_17 h) (H20_16 h) (by decide)
private theorem H21_18 : V 21 18 73256073 (h4h21_18 x) := plainMerge00 143100 (H20_18 h) (H20_17 h) (by decide)
private theorem H21_19 : V 21 19 99982106 (h4h21_19 x) := plainMerge00 99134 (H20_19 h) (H20_18 h) (by decide)
private theorem H21_20 : V 21 20 125960604 (h4h21_20 x) := plainMerge00 63683 (H20_20 h) (H20_19 h) (by decide)
private theorem H21_21 : V 21 21 150491185 x := plainTake (H20_20 h) (by decide)
private theorem H22_17 : V 22 17 5904425 (h4h22_17 x) := plainMerge00 262990 (H21_17 h) (H21_16 h) (by decide)
private theorem H22_18 : V 22 18 42916400 (h4h22_18 x) := plainMerge00 250546 (H21_18 h) (H21_17 h) (by decide)
private theorem H22_19 : V 22 19 73624945 (h4h22_19 x) := plainMerge00 206580 (H21_19 h) (H21_18 h) (by decide)
private theorem H22_20 : V 22 20 100350978 (h4h22_20 x) := plainMerge00 171129 (H21_20 h) (H21_19 h) (by decide)
private theorem H22_21 : V 22 21 126329476 (h4h22_21 x) := plainMerge00 107446 (H21_21 h) (H21_20 h) (by decide)
private theorem H22_22 : V 22 22 150860057 x := plainTake (H21_21 h) (by decide)
private theorem H23_18 : V 23 18 6338010 (h4h23_18 x) := plainMerge00 315259 (H22_18 h) (H22_17 h) (by decide)
private theorem H23_19 : V 23 19 43349985 (h4h23_19 x) := plainMerge00 271293 (H22_19 h) (H22_18 h) (by decide)
private theorem H23_20 : V 23 20 74058530 (h4h23_20 x) := plainMerge00 235842 (H22_20 h) (H22_19 h) (by decide)
private theorem H23_21 : V 23 21 100784563 (h4h23_21 x) := plainMerge00 172159 (H22_21 h) (H22_20 h) (by decide)
private theorem H23_22 : V 23 22 126763061 (h4h23_22 x) := plainMerge00 64713 (H22_22 h) (H22_21 h) (by decide)
private theorem H23_23 : V 23 23 151293642 x := plainTake (H22_22 h) (by decide)
private theorem H24_19 : V 24 19 6806972 (h4h24_19 x) := plainMerge00 306670 (H23_19 h) (H23_18 h) (by decide)
private theorem H24_20 : V 24 20 43818947 (h4h24_20 x) := plainMerge00 271219 (H23_20 h) (H23_19 h) (by decide)
private theorem H24_21 : V 24 21 74527492 (h4h24_21 x) := plainMerge00 207536 (H23_21 h) (H23_20 h) (by decide)
private theorem H24_22 : V 24 22 101253525 (h4h24_22 x) := plainMerge00 100090 (H23_22 h) (H23_21 h) (by decide)
private theorem H24_23 : V 24 23 127232023 (h4h24_23 x) := plainMerge00 35377 (H23_23 h) (H23_22 h) (by decide)
private theorem H24_24 : V 24 24 151762604 x := plainTake (H23_23 h) (by decide)
private theorem H25_20 : V 25 20 7353137 (h4h25_20 x) := plainMerge00 348422 (H24_20 h) (H24_19 h) (by decide)
private theorem H25_21 : V 25 21 44365112 (h4h25_21 x) := plainMerge00 284739 (H24_21 h) (H24_20 h) (by decide)
private theorem H25_22 : V 25 22 75073657 (h4h25_22 x) := plainMerge00 177293 (H24_22 h) (H24_21 h) (by decide)
private theorem H25_23 : V 25 23 101799690 (h4h25_23 x) := plainMerge00 112580 (H24_23 h) (H24_22 h) (by decide)
private theorem H25_24 : V 25 24 127778188 (h4h25_24 x) := plainMerge00 77203 (H24_24 h) (H24_23 h) (by decide)
private theorem H25_25 : V 25 25 152308769 x := plainTake (H24_24 h) (by decide)
private theorem H26_21 : V 26 21 7941296 (h4h26_21 x) := plainMerge00 326733 (H25_21 h) (H25_20 h) (by decide)
private theorem H26_22 : V 26 22 44953271 (h4h26_22 x) := plainMerge00 219287 (H25_22 h) (H25_21 h) (by decide)
private theorem H26_23 : V 26 23 75661816 (h4h26_23 x) := plainMerge00 154574 (H25_23 h) (H25_22 h) (by decide)
private theorem H26_24 : V 26 24 102387849 (h4h26_24 x) := plainMerge00 119197 (H25_24 h) (H25_23 h) (by decide)
private theorem H26_25 : V 26 25 128366347 (h4h26_25 x) := plainMerge00 41994 (H25_25 h) (H25_24 h) (by decide)
private theorem H26_26 : V 26 26 152896928 x := plainTake (H25_25 h) (by decide)
private theorem H27_22 : V 27 22 8620660 (h4h27_22 x) := plainMerge00 310492 (H26_22 h) (H26_21 h) (by decide)
private theorem H27_23 : V 27 23 45632635 (h4h27_23 x) := plainMerge00 245779 (H26_23 h) (H26_22 h) (by decide)
private theorem H27_24 : V 27 24 76341180 (h4h27_24 x) := plainMerge00 210402 (H26_24 h) (H26_23 h) (by decide)
private theorem H27_25 : V 27 25 103067213 (h4h27_25 x) := plainMerge00 133199 (H26_25 h) (H26_24 h) (by decide)
private theorem H27_26 : V 27 26 129045711 (h4h27_26 x) := plainMerge00 91205 (H26_26 h) (H26_25 h) (by decide)
private theorem H27_27 : V 27 27 153576292 x := plainTake (H26_26 h) (by decide)
private theorem H28_23 : V 28 23 9704596 (h4h28_23 x) := plainMerge00 650351 (H27_23 h) (H27_22 h) (by decide)
private theorem H28_24 : V 28 24 46716571 (h4h28_24 x) := plainMerge00 614974 (H27_24 h) (H27_23 h) (by decide)
private theorem H28_25 : V 28 25 77425116 (h4h28_25 x) := plainMerge00 537771 (H27_25 h) (H27_24 h) (by decide)
private theorem H28_26 : V 28 26 104151149 (h4h28_26 x) := plainMerge00 495777 (H27_26 h) (H27_25 h) (by decide)
private theorem H28_27 : V 28 27 130129647 (h4h28_27 x) := plainMerge00 404572 (H27_27 h) (H27_26 h) (by decide)
private theorem H28_28 : V 28 28 154660228 x := plainTake (H27_27 h) (by decide)
private theorem H29_24 : V 29 24 10931679 (h4h29_24 x) := plainMerge00 758121 (H28_24 h) (H28_23 h) (by decide)
private theorem H29_25 : V 29 25 47943654 (h4h29_25 x) := plainMerge00 680918 (H28_25 h) (H28_24 h) (by decide)
private theorem H29_26 : V 29 26 78652199 (h4h29_26 x) := plainMerge00 638924 (H28_26 h) (H28_25 h) (by decide)
private theorem H29_27 : V 29 27 105378232 (h4h29_27 x) := plainMerge00 547719 (H28_27 h) (H28_26 h) (by decide)
private theorem H29_28 : V 29 28 131356730 (h4h29_28 x) := plainMerge00 143147 (H28_28 h) (H28_27 h) (by decide)
private theorem H29_29 : V 29 29 155887311 x := plainTake (H28_28 h) (by decide)
private theorem H30_25 : V 30 25 12399493 (h4h30_25 x) := plainMerge00 921649 (H29_25 h) (H29_24 h) (by decide)
private theorem H30_26 : V 30 26 49411468 (h4h30_26 x) := plainMerge00 879655 (H29_26 h) (H29_25 h) (by decide)
private theorem H30_27 : V 30 27 80120013 (h4h30_27 x) := plainMerge00 788450 (H29_27 h) (H29_26 h) (by decide)
private theorem H30_28 : V 30 28 106846046 (h4h30_28 x) := plainMerge00 383878 (H29_28 h) (H29_27 h) (by decide)
private theorem H30_29 : V 30 29 132824544 (h4h30_29 x) := plainMerge00 240731 (H29_29 h) (H29_28 h) (by decide)
private theorem H30_30 : V 30 30 157355125 x := plainTake (H29_29 h) (by decide)
private theorem H31_26 : V 31 26 13954914 (h4h31_26 x) := plainMerge00 967262 (H30_26 h) (H30_25 h) (by decide)
private theorem H31_27 : V 31 27 50966889 (h4h31_27 x) := plainMerge00 876057 (H30_27 h) (H30_26 h) (by decide)
private theorem H31_28 : V 31 28 81675434 (h4h31_28 x) := plainMerge00 471485 (H30_28 h) (H30_27 h) (by decide)
private theorem H31_29 : V 31 29 108401467 (h4h31_29 x) := plainMerge00 328338 (H30_29 h) (H30_28 h) (by decide)
private theorem H31_30 : V 31 30 134379965 (h4h31_30 x) := plainMerge00 87607 (H30_30 h) (H30_29 h) (by decide)
private theorem H31_31 : V 31 31 158910546 x := plainTake (H30_30 h) (by decide)
private theorem H32_27 : V 32 27 16008599 (h4h32_27 x) := plainMerge00 1374321 (H31_27 h) (H31_26 h) (by decide)
private theorem H32_28 : V 32 28 53020574 (h4h32_28 x) := plainMerge00 969749 (H31_28 h) (H31_27 h) (by decide)
private theorem H32_29 : V 32 29 83729119 (h4h32_29 x) := plainMerge00 826602 (H31_29 h) (H31_28 h) (by decide)
private theorem H32_30 : V 32 30 110455152 (h4h32_30 x) := plainMerge00 585871 (H31_30 h) (H31_29 h) (by decide)
private theorem H32_31 : V 32 31 136433650 (h4h32_31 x) := plainMerge00 498264 (H31_31 h) (H31_30 h) (by decide)
private theorem H32_32 : V 32 32 160964231 x := plainTake (H31_31 h) (by decide)
private theorem H33_28 : V 33 28 18174789 (h4h33_28 x) := plainMerge00 1082254 (H32_28 h) (H32_27 h) (by decide)
private theorem H33_29 : V 33 29 55186764 (h4h33_29 x) := plainMerge00 939107 (H32_29 h) (H32_28 h) (by decide)
private theorem H33_30 : V 33 30 85895309 (h4h33_30 x) := plainMerge00 698376 (H32_30 h) (H32_29 h) (by decide)
private theorem H33_31 : V 33 31 112621342 (h4h33_31 x) := plainMerge00 610769 (H32_31 h) (H32_30 h) (by decide)
private theorem H33_32 : V 33 32 138599840 (h4h33_32 x) := plainMerge00 112505 (H32_32 h) (H32_31 h) (by decide)
private theorem H33_33 : V 33 33 163130421 x := plainTake (H32_32 h) (by decide)
private theorem H34_29 : V 34 29 20706344 (h4h34_29 x) := plainMerge00 1304472 (H33_29 h) (H33_28 h) (by decide)
private theorem H34_30 : V 34 30 57718319 (h4h34_30 x) := plainMerge00 1063741 (H33_30 h) (H33_29 h) (by decide)
private theorem H34_31 : V 34 31 88426864 (h4h34_31 x) := plainMerge00 976134 (H33_31 h) (H33_30 h) (by decide)
private theorem H34_32 : V 34 32 115152897 (h4h34_32 x) := plainMerge00 477870 (H33_32 h) (H33_31 h) (by decide)
private theorem H34_33 : V 34 33 141131395 (h4h34_33 x) := plainMerge00 365365 (H33_33 h) (H33_32 h) (by decide)
private theorem H34_34 : V 34 34 165661976 x := plainTake (H33_33 h) (by decide)
private theorem H35_30 : V 35 30 23647643 (h4h35_30 x) := plainMerge00 1473485 (H34_30 h) (H34_29 h) (by decide)
private theorem H35_31 : V 35 31 60659618 (h4h35_31 x) := plainMerge00 1385878 (H34_31 h) (H34_30 h) (by decide)
private theorem H35_32 : V 35 32 91368163 (h4h35_32 x) := plainMerge00 887614 (H34_32 h) (H34_31 h) (by decide)
private theorem H35_33 : V 35 33 118094196 (h4h35_33 x) := plainMerge00 775109 (H34_33 h) (H34_32 h) (by decide)
private theorem H35_34 : V 35 34 144072694 (h4h35_34 x) := plainMerge00 409744 (H34_34 h) (H34_33 h) (by decide)
private theorem H35_35 : V 35 35 168603275 x := plainTake (H34_34 h) (by decide)
private theorem H36_31 : V 36 31 26888461 (h4h36_31 x) := plainMerge00 1685397 (H35_31 h) (H35_30 h) (by decide)
private theorem H36_32 : V 36 32 63900436 (h4h36_32 x) := plainMerge00 1187133 (H35_32 h) (H35_31 h) (by decide)
private theorem H36_33 : V 36 33 94608981 (h4h36_33 x) := plainMerge00 1074628 (H35_33 h) (H35_32 h) (by decide)
private theorem H36_34 : V 36 34 121335014 (h4h36_34 x) := plainMerge00 709263 (H35_34 h) (H35_33 h) (by decide)
private theorem H36_35 : V 36 35 147313512 (h4h36_35 x) := plainMerge00 299519 (H35_35 h) (H35_34 h) (by decide)
private theorem H36_36 : V 36 36 171844093 x := plainTake (H35_35 h) (by decide)
private theorem H37_32 : V 37 32 30620732 (h4h37_32 x) := plainMerge00 1678586 (H36_32 h) (H36_31 h) (by decide)
private theorem H37_33 : V 37 33 67632707 (h4h37_33 x) := plainMerge00 1566081 (H36_33 h) (H36_32 h) (by decide)
private theorem H37_34 : V 37 34 98341252 (h4h37_34 x) := plainMerge00 1200716 (H36_34 h) (H36_33 h) (by decide)
private theorem H37_35 : V 37 35 125067285 (h4h37_35 x) := plainMerge00 790972 (H36_35 h) (H36_34 h) (by decide)
private theorem H37_36 : V 37 36 151045783 (h4h37_36 x) := plainMerge00 491453 (H36_36 h) (H36_35 h) (by decide)
private theorem H37_37 : V 37 37 175576364 x := plainTake (H36_36 h) (by decide)
private theorem H38_33 : V 38 33 34898339 (h4h38_33 x) := plainMerge00 2111417 (H37_33 h) (H37_32 h) (by decide)
private theorem H38_34 : V 38 34 71910314 (h4h38_34 x) := plainMerge00 1746052 (H37_34 h) (H37_33 h) (by decide)
private theorem H38_35 : V 38 35 102618859 (h4h38_35 x) := plainMerge00 1336308 (H37_35 h) (H37_34 h) (by decide)
private theorem H38_36 : V 38 36 129344892 (h4h38_36 x) := plainMerge00 1036789 (H37_36 h) (H37_35 h) (by decide)
private theorem H38_37 : V 38 37 155323390 (h4h38_37 x) := plainMerge00 545336 (H37_37 h) (H37_36 h) (by decide)
private theorem H38_38 : V 38 38 179853971 x := plainTake (H37_37 h) (by decide)
private theorem H39_34 : V 39 34 39370352 (h4h39_34 x) := plainMerge00 1940458 (H38_34 h) (H38_33 h) (by decide)
private theorem H39_35 : V 39 35 76382327 (h4h39_35 x) := plainMerge00 1530714 (H38_35 h) (H38_34 h) (by decide)
private theorem H39_36 : V 39 36 107090872 (h4h39_36 x) := plainMerge00 1231195 (H38_36 h) (H38_35 h) (by decide)
private theorem H39_37 : V 39 37 133816905 (h4h39_37 x) := plainMerge00 739742 (H38_37 h) (H38_36 h) (by decide)
private theorem H39_38 : V 39 38 159795403 (h4h39_38 x) := plainMerge00 194406 (H38_38 h) (H38_37 h) (by decide)
private theorem H39_39 : V 39 39 184325984 x := plainTake (H38_38 h) (by decide)
private theorem H40_34 : V 40 34 16973330 (h4h40_34 x) := plainCrop 668647 (H39_34 h) (by decide)
private theorem H40_35 : V 40 35 44915616 (h4h40_35 x) := plainMerge00 2603965 (H39_35 h) (H39_34 h) (by decide)
private theorem H40_36 : V 40 36 81927591 (h4h40_36 x) := plainMerge00 2304446 (H39_36 h) (H39_35 h) (by decide)
private theorem H40_37 : V 40 37 112636136 (h4h40_37 x) := plainMerge00 1812993 (H39_37 h) (H39_36 h) (by decide)
private theorem H40_38 : V 40 38 139362169 (h4h40_38 x) := plainMerge00 1267657 (H39_38 h) (H39_37 h) (by decide)
private theorem H40_39 : V 40 39 165340667 (h4h40_39 x) := plainMerge00 1073251 (H39_39 h) (H39_38 h) (by decide)
private theorem H40_40 : V 40 40 189871248 x := plainTake (H39_39 h) (by decide)
private theorem H41_35 : V 41 35 22754530 (h4h41_35 x) := plainMerge10 3508548 2839901 (H40_35 h) (H40_34 h) (by decide)
private theorem H41_36 : V 41 36 50696816 (h4h41_36 x) := plainMerge00 2540382 (H40_36 h) (H40_35 h) (by decide)
private theorem H41_37 : V 41 37 87708791 (h4h41_37 x) := plainMerge00 2048929 (H40_37 h) (H40_36 h) (by decide)
private theorem H41_38 : V 41 38 118417336 (h4h41_38 x) := plainMerge00 1503593 (H40_38 h) (H40_37 h) (by decide)
private theorem H41_39 : V 41 39 145143369 (h4h41_39 x) := plainMerge00 1309187 (H40_39 h) (H40_38 h) (by decide)
private theorem H41_40 : V 41 40 171121867 (h4h41_40 x) := plainMerge00 235936 (H40_40 h) (H40_39 h) (by decide)
private theorem H41_41 : V 41 41 195652448 x := plainTake (H40_40 h) (by decide)
private theorem H42_36 : V 42 36 29030107 (h4h42_36 x) := plainMerge10 6543307 3034759 (H41_36 h) (H41_35 h) (by decide)
private theorem H42_37 : V 42 37 56972393 (h4h42_37 x) := plainMerge00 2543306 (H41_37 h) (H41_36 h) (by decide)
private theorem H42_38 : V 42 38 93984368 (h4h42_38 x) := plainMerge00 1997970 (H41_38 h) (H41_37 h) (by decide)
private theorem H42_39 : V 42 39 124692913 (h4h42_39 x) := plainMerge00 1803564 (H41_39 h) (H41_38 h) (by decide)
private theorem H42_40 : V 42 40 151418946 (h4h42_40 x) := plainMerge00 730313 (H41_40 h) (H41_39 h) (by decide)
private theorem H42_41 : V 42 41 177397444 (h4h42_41 x) := plainMerge00 494377 (H41_41 h) (H41_40 h) (by decide)
private theorem H42_42 : V 42 42 201928025 x := plainTake (H41_41 h) (by decide)
private theorem H43_37 : V 43 37 35564437 (h4h43_37 x) := plainMerge10 9345366 2802059 (H42_37 h) (H42_36 h) (by decide)
private theorem H43_38 : V 43 38 63506723 (h4h43_38 x) := plainMerge00 2256723 (H42_38 h) (H42_37 h) (by decide)
private theorem H43_39 : V 43 39 100518698 (h4h43_39 x) := plainMerge00 2062317 (H42_39 h) (H42_38 h) (by decide)
private theorem H43_40 : V 43 40 131227243 (h4h43_40 x) := plainMerge00 989066 (H42_40 h) (H42_39 h) (by decide)
private theorem H43_41 : V 43 41 157953276 (h4h43_41 x) := plainMerge00 753130 (H42_41 h) (H42_40 h) (by decide)
private theorem H43_42 : V 43 42 183931774 (h4h43_42 x) := plainMerge00 258753 (H42_42 h) (H42_41 h) (by decide)
private theorem H43_43 : V 43 43 208462355 x := plainTake (H42_42 h) (by decide)
private theorem H44_38 : V 44 38 43823268 (h4h44_38 x) := plainMerge10 13326590 3981224 (H43_38 h) (H43_37 h) (by decide)
private theorem H44_39 : V 44 39 71765554 (h4h44_39 x) := plainMerge00 3786818 (H43_39 h) (H43_38 h) (by decide)
private theorem H44_40 : V 44 40 108777529 (h4h44_40 x) := plainMerge00 2713567 (H43_40 h) (H43_39 h) (by decide)
private theorem H44_41 : V 44 41 139486074 (h4h44_41 x) := plainMerge00 2477631 (H43_41 h) (H43_40 h) (by decide)
private theorem H44_42 : V 44 42 166212107 (h4h44_42 x) := plainMerge00 1983254 (H43_42 h) (H43_41 h) (by decide)
private theorem H44_43 : V 44 43 192190605 (h4h44_43 x) := plainMerge00 1724501 (H43_43 h) (H43_42 h) (by decide)
private theorem H44_44 : V 44 44 216721186 x := plainTake (H43_43 h) (by decide)
private theorem H45_38 : V 45 38 31654072 (h4h45_38 x) := plainCrop 1157394 (H44_38 h) (by decide)
private theorem H45_39 : V 45 39 54127324 (h4h45_39 x) := plainMerge10 19158633 5832043 (H44_39 h) (H44_38 h) (by decide)
private theorem H45_40 : V 45 40 82069610 (h4h45_40 x) := plainMerge00 4758792 (H44_40 h) (H44_39 h) (by decide)
private theorem H45_41 : V 45 41 119081585 (h4h45_41 x) := plainMerge00 4522856 (H44_41 h) (H44_40 h) (by decide)
private theorem H45_42 : V 45 42 149790130 (h4h45_42 x) := plainMerge00 4028479 (H44_42 h) (H44_41 h) (by decide)
private theorem H45_43 : V 45 43 176516163 (h4h45_43 x) := plainMerge00 3769726 (H44_43 h) (H44_42 h) (by decide)
private theorem H45_44 : V 45 44 202494661 (h4h45_44 x) := plainMerge00 2045225 (H44_44 h) (H44_43 h) (by decide)
private theorem H45_45 : V 45 45 227025242 x := plainTake (H44_44 h) (by decide)
private theorem H46_39 : V 46 39 42717563 (h4h46_39 x) := plainMerge10 7748872 6591478 (H45_39 h) (H45_38 h) (by decide)
private theorem H46_40 : V 46 40 65190815 (h4h46_40 x) := plainMerge10 24676860 5518227 (H45_40 h) (H45_39 h) (by decide)
private theorem H46_41 : V 46 41 93133101 (h4h46_41 x) := plainMerge00 5282291 (H45_41 h) (H45_40 h) (by decide)
private theorem H46_42 : V 46 42 130145076 (h4h46_42 x) := plainMerge00 4787914 (H45_42 h) (H45_41 h) (by decide)
private theorem H46_43 : V 46 43 160853621 (h4h46_43 x) := plainMerge00 4529161 (H45_43 h) (H45_42 h) (by decide)
private theorem H46_44 : V 46 44 187579654 (h4h46_44 x) := plainMerge00 2804660 (H45_44 h) (H45_43 h) (by decide)
private theorem H46_45 : V 46 45 213558152 (h4h46_45 x) := plainMerge00 759435 (H45_45 h) (H45_44 h) (by decide)
private theorem H46_46 : V 46 46 238088733 x := plainTake (H45_45 h) (by decide)
private theorem H47_40 : V 47 40 54176140 (h4h47_40 x) := plainMerge10 13662185 5913313 (H46_40 h) (H46_39 h) (by decide)
private theorem H47_41 : V 47 41 76649392 (h4h47_41 x) := plainMerge10 30354237 5677377 (H46_41 h) (H46_40 h) (by decide)
private theorem H47_42 : V 47 42 104591678 (h4h47_42 x) := plainMerge00 5183000 (H46_42 h) (H46_41 h) (by decide)
private theorem H47_43 : V 47 43 141603653 (h4h47_43 x) := plainMerge00 4924247 (H46_43 h) (H46_42 h) (by decide)
private theorem H47_44 : V 47 44 172312198 (h4h47_44 x) := plainMerge00 3199746 (H46_44 h) (H46_43 h) (by decide)
private theorem H47_45 : V 47 45 199038231 (h4h47_45 x) := plainMerge00 1154521 (H46_45 h) (H46_44 h) (by decide)
private theorem H47_46 : V 47 46 225016729 (h4h47_46 x) := plainMerge00 395086 (H46_46 h) (H46_45 h) (by decide)
private theorem H47_47 : V 47 47 249547310 x := plainTake (H46_46 h) (by decide)
private theorem H48_40 : V 48 40 41925957 (h4h48_40 x) := plainCrop 1412002 (H47_40 h) (by decide)
private theorem H48_41 : V 48 41 66456538 (h4h48_41 x) := plainMerge10 20161383 6499198 (H47_41 h) (H47_40 h) (by decide)
private theorem H48_42 : V 48 42 88929790 (h4h48_42 x) := plainMerge10 36359058 6004821 (H47_42 h) (H47_41 h) (by decide)
private theorem H48_43 : V 48 43 116872076 (h4h48_43 x) := plainMerge00 5746068 (H47_43 h) (H47_42 h) (by decide)
private theorem H48_44 : V 48 44 153884051 (h4h48_44 x) := plainMerge00 4021567 (H47_44 h) (H47_43 h) (by decide)
private theorem H48_45 : V 48 45 184592596 (h4h48_45 x) := plainMerge00 1976342 (H47_45 h) (H47_44 h) (by decide)
private theorem H48_46 : V 48 46 211318629 (h4h48_46 x) := plainMerge00 1216907 (H47_46 h) (H47_45 h) (by decide)
private theorem H48_47 : V 48 47 237297127 (h4h48_47 x) := plainMerge00 821821 (H47_47 h) (H47_46 h) (by decide)
private theorem H48_48 : V 48 48 261827708 x := plainTake (H47_47 h) (by decide)
private theorem H49_41 : V 49 41 55520993 (h4h49_41 x) := plainMerge10 9225838 7813836 (H48_41 h) (H48_40 h) (by decide)
private theorem H49_42 : V 49 42 80051574 (h4h49_42 x) := plainMerge10 27480842 7319459 (H48_42 h) (H48_41 h) (by decide)
private theorem H49_43 : V 49 43 102524826 (h4h49_43 x) := plainMerge10 43419764 7060706 (H48_43 h) (H48_42 h) (by decide)
private theorem H49_44 : V 49 44 130467112 (h4h49_44 x) := plainMerge00 5336205 (H48_44 h) (H48_43 h) (by decide)
private theorem H49_45 : V 49 45 167479087 (h4h49_45 x) := plainMerge00 3290980 (H48_45 h) (H48_44 h) (by decide)
private theorem H49_46 : V 49 46 198187632 (h4h49_46 x) := plainMerge00 2531545 (H48_46 h) (H48_45 h) (by decide)
private theorem H49_47 : V 49 47 224913665 (h4h49_47 x) := plainMerge00 2136459 (H48_47 h) (H48_46 h) (by decide)
private theorem H49_48 : V 49 48 250892163 (h4h49_48 x) := plainMerge00 1314638 (H48_48 h) (H48_47 h) (by decide)
private theorem H49_49 : V 49 49 275422744 x := plainTake (H48_48 h) (by decide)
private theorem H50_42 : V 50 42 69576837 (h4h50_42 x) := plainMerge10 17006105 7780267 (H49_42 h) (H49_41 h) (by decide)
private theorem H50_43 : V 50 43 94107418 (h4h50_43 x) := plainMerge10 35002356 7521514 (H49_43 h) (H49_42 h) (by decide)
private theorem H50_44 : V 50 44 116580670 (h4h50_44 x) := plainMerge10 49216777 5797013 (H49_44 h) (H49_43 h) (by decide)
private theorem H50_45 : V 50 45 144522956 (h4h50_45 x) := plainMerge00 3751788 (H49_45 h) (H49_44 h) (by decide)
private theorem H50_46 : V 50 46 181534931 (h4h50_46 x) := plainMerge00 2992353 (H49_46 h) (H49_45 h) (by decide)
private theorem H50_47 : V 50 47 212243476 (h4h50_47 x) := plainMerge00 2597267 (H49_47 h) (H49_46 h) (by decide)
private theorem H50_48 : V 50 48 238969509 (h4h50_48 x) := plainMerge00 1775446 (H49_48 h) (H49_47 h) (by decide)
private theorem H50_49 : V 50 49 264948007 (h4h50_49 x) := plainMerge00 460808 (H49_49 h) (H49_48 h) (by decide)
private theorem H50_50 : V 50 50 289478588 x := plainTake (H49_49 h) (by decide)
private theorem H51_42 : V 51 42 60136364 (h4h51_42 x) := by rw [h4h51_42_at h]; exact plainCrop 7565632 (H50_42 h) (by decide)
private theorem H51_43 : V 51 43 86114862 (h4h51_43 x) := by rw [h4h51_43_at h]; exact plainMerge10 27009800 10003695 (H50_43 h) (H50_42 h) (by decide)
private theorem H51_44 : V 51 44 110645443 (h4h51_44 x) := by rw [h4h51_44_at h]; exact plainMerge10 43281550 8279194 (H50_44 h) (H50_43 h) (by decide)
private theorem H51_45 : V 51 45 133118695 (h4h51_45 x) := by rw [h4h51_45_at h]; exact plainMerge10 55450746 6233969 (H50_45 h) (H50_44 h) (by decide)
private theorem H51_46 : V 51 46 161060981 (h4h51_46 x) := by rw [h4h51_46_at h]; exact plainMerge00 5474534 (H50_46 h) (H50_45 h) (by decide)
private theorem H51_47 : V 51 47 198072956 (h4h51_47 x) := by rw [h4h51_47_at h]; exact plainMerge00 5079448 (H50_47 h) (H50_46 h) (by decide)
private theorem H51_48 : V 51 48 228781501 (h4h51_48 x) := by rw [h4h51_48_at h]; exact plainMerge00 4257627 (H50_48 h) (H50_47 h) (by decide)
private theorem H51_49 : V 51 49 255507534 (h4h51_49 x) := by rw [h4h51_49_at h]; exact plainMerge00 2942989 (H50_49 h) (H50_48 h) (by decide)
private theorem H51_50 : V 51 50 281486032 (h4h51_50 x) := by rw [h4h51_50_at h]; exact plainMerge00 2482181 (H50_50 h) (H50_49 h) (by decide)
private theorem H51_51 : V 51 51 306016613 x := plainTake (H50_50 h) (by decide)
private theorem H52_43 : V 52 43 78313324 (h4h52_43 x) := plainMerge10 19208262 11642630 (H51_43 h) (H51_42 h) (by decide)
private theorem H52_44 : V 52 44 104291822 (h4h52_44 x) := plainMerge10 36927929 9918129 (H51_44 h) (H51_43 h) (by decide)
private theorem H52_45 : V 52 45 128822403 (h4h52_45 x) := plainMerge10 51154454 7872904 (H51_45 h) (H51_44 h) (by decide)
private theorem H52_46 : V 52 46 151295655 (h4h52_46 x) := plainMerge10 62564215 7113469 (H51_46 h) (H51_45 h) (by decide)
private theorem H52_47 : V 52 47 179237941 (h4h52_47 x) := plainMerge00 6718383 (H51_47 h) (H51_46 h) (by decide)
private theorem H52_48 : V 52 48 216249916 (h4h52_48 x) := plainMerge00 5896562 (H51_48 h) (H51_47 h) (by decide)
private theorem H52_49 : V 52 49 246958461 (h4h52_49 x) := plainMerge00 4581924 (H51_49 h) (H51_48 h) (by decide)
private theorem H52_50 : V 52 50 273684494 (h4h52_50 x) := plainMerge00 4121116 (H51_50 h) (H51_49 h) (by decide)
private theorem H52_51 : V 52 51 299662992 (h4h52_51 x) := plainMerge00 1638935 (H51_51 h) (H51_50 h) (by decide)
private theorem H52_52 : V 52 52 324193573 x := plainTake (H51_51 h) (by decide)
private theorem H53_43 : V 53 43 71522085 (h4h53_43 x) := plainCrop 12417023 (H52_43 h) (by decide)
private theorem H53_44 : V 53 44 98248118 (h4h53_44 x) := plainMerge10 30884225 11675963 (H52_44 h) (H52_43 h) (by decide)
private theorem H53_45 : V 53 45 124226616 (h4h53_45 x) := plainMerge10 46558667 9630738 (H52_45 h) (H52_44 h) (by decide)
private theorem H53_46 : V 53 46 148757197 (h4h53_46 x) := plainMerge10 60025757 8871303 (H52_46 h) (H52_45 h) (by decide)
private theorem H53_47 : V 53 47 171230449 (h4h53_47 x) := plainMerge10 71040432 8476217 (H52_47 h) (H52_46 h) (by decide)
private theorem H53_48 : V 53 48 199172735 (h4h53_48 x) := plainMerge00 7654396 (H52_48 h) (H52_47 h) (by decide)
private theorem H53_49 : V 53 49 236184710 (h4h53_49 x) := plainMerge00 6339758 (H52_49 h) (H52_48 h) (by decide)
private theorem H53_50 : V 53 50 266893255 (h4h53_50 x) := plainMerge00 5878950 (H52_50 h) (H52_49 h) (by decide)
private theorem H53_51 : V 53 51 293619288 (h4h53_51 x) := plainMerge00 3396769 (H52_51 h) (H52_50 h) (by decide)
private theorem H53_52 : V 53 52 319597786 (h4h53_52 x) := plainMerge00 1757834 (H52_52 h) (H52_51 h) (by decide)
private theorem H53_53 : V 53 53 344128367 x := plainTake (H52_52 h) (by decide)
private theorem H54_43 : V 54 43 62630683 (h4h54_43 x) := plainCrop 3525621 (H53_43 h) (by decide)
private theorem H54_44 : V 54 44 93339228 (h4h54_44 x) := plainMerge10 25975335 13558312 (H53_44 h) (H53_43 h) (by decide)
private theorem H54_45 : V 54 45 120065261 (h4h54_45 x) := plainMerge10 42397312 11513087 (H53_45 h) (H53_44 h) (by decide)
private theorem H54_46 : V 54 46 146043759 (h4h54_46 x) := plainMerge10 57312319 10753652 (H53_46 h) (H53_45 h) (by decide)
private theorem H54_47 : V 54 47 170574340 (h4h54_47 x) := plainMerge10 70384323 10358566 (H53_47 h) (H53_46 h) (by decide)
private theorem H54_48 : V 54 48 193047592 (h4h54_48 x) := plainMerge10 80577177 9536745 (H53_48 h) (H53_47 h) (by decide)
private theorem H54_49 : V 54 49 220989878 (h4h54_49 x) := plainMerge00 8222107 (H53_49 h) (H53_48 h) (by decide)
private theorem H54_50 : V 54 50 258001853 (h4h54_50 x) := plainMerge00 7761299 (H53_50 h) (H53_49 h) (by decide)
private theorem H54_51 : V 54 51 288710398 (h4h54_51 x) := plainMerge00 5279118 (H53_51 h) (H53_50 h) (by decide)
private theorem H54_52 : V 54 52 315436431 (h4h54_52 x) := plainMerge00 3640183 (H53_52 h) (H53_51 h) (by decide)
private theorem H54_53 : V 54 53 341414929 (h4h54_53 x) := plainMerge00 1882349 (H53_53 h) (H53_52 h) (by decide)
private theorem H54_54 : V 54 54 365945510 x := plainTake (H53_53 h) (by decide)
private theorem H55_44 : V 55 44 85103935 (h4h55_44 x) := plainMerge10 17740042 14214421 (H54_44 h) (H54_43 h) (by decide)
private theorem H55_45 : V 55 45 115812480 (h4h55_45 x) := plainMerge10 38144531 12169196 (H54_45 h) (H54_44 h) (by decide)
private theorem H55_46 : V 55 46 142538513 (h4h55_46 x) := plainMerge10 53807073 11409761 (H54_46 h) (H54_45 h) (by decide)
private theorem H55_47 : V 55 47 168517011 (h4h55_47 x) := plainMerge10 68326994 11014675 (H54_47 h) (H54_46 h) (by decide)
private theorem H55_48 : V 55 48 193047592 (h4h55_48 x) := plainMerge00 10192854 (H54_48 h) (H54_47 h) (by decide)
private theorem H55_49 : V 55 49 212229558 (h4h55_49 x) := plainMerge11 86164107 77285891 8878216 (H54_49 h) (H54_48 h) (by decide)
private theorem H55_50 : V 55 50 243463130 (h4h55_50 x) := plainMerge00 8417408 (H54_50 h) (H54_49 h) (by decide)
private theorem H55_51 : V 55 51 280475105 (h4h55_51 x) := plainMerge00 5935227 (H54_51 h) (H54_50 h) (by decide)
private theorem H55_52 : V 55 52 311183650 (h4h55_52 x) := plainMerge00 4296292 (H54_52 h) (H54_51 h) (by decide)
private theorem H55_53 : V 55 53 337909683 (h4h55_53 x) := plainMerge00 2538458 (H54_53 h) (H54_52 h) (by decide)
private theorem H55_54 : V 55 54 363888181 (h4h55_54 x) := plainMerge00 656109 (H54_54 h) (H54_53 h) (by decide)
private theorem H55_55 : V 55 55 388418762 x := plainTake (H54_54 h) (by decide)
private theorem H56_44 : V 56 44 72622541 (h4h56_44 x) := plainCrop 5258648 (H55_44 h) (by decide)
private theorem H56_45 : V 56 45 109634516 (h4h56_45 x) := plainMerge10 31966567 14226525 (H55_45 h) (H55_44 h) (by decide)
private theorem H56_46 : V 56 46 140343061 (h4h56_46 x) := plainMerge10 51611621 13467090 (H55_46 h) (H55_45 h) (by decide)
private theorem H56_47 : V 56 47 167069094 (h4h56_47 x) := plainMerge10 66879077 13072004 (H55_47 h) (H55_46 h) (by decide)
private theorem H56_48 : V 56 48 193047592 (h4h56_48 x) := plainMerge00 12250183 (H55_48 h) (H55_47 h) (by decide)
private theorem H56_49 : V 56 49 212128782 (h4h56_49 x) := plainMerge11 86063331 75127786 10935545 (H55_49 h) (H55_48 h) (by decide)
private theorem H56_50 : V 56 50 236760139 (h4h56_50 x) := plainMerge10 96638844 10474737 (H55_50 h) (H55_49 h) (by decide)
private theorem H56_51 : V 56 51 267993711 (h4h56_51 x) := plainMerge00 7992556 (H55_51 h) (H55_50 h) (by decide)
private theorem H56_52 : V 56 52 305005686 (h4h56_52 x) := plainMerge00 6353621 (H55_52 h) (H55_51 h) (by decide)
private theorem H56_53 : V 56 53 335714231 (h4h56_53 x) := plainMerge00 4595787 (H55_53 h) (H55_52 h) (by decide)
private theorem H56_54 : V 56 54 362440264 (h4h56_54 x) := plainMerge00 2713438 (H55_54 h) (H55_53 h) (by decide)
private theorem H56_55 : V 56 55 388418762 (h4h56_55 x) := plainMerge00 2057329 (H55_55 h) (H55_54 h) (by decide)
private theorem H57_45 : V 57 45 98601039 (h4h57_45 x) := plainMerge10 20933090 15674442 (H56_45 h) (H56_44 h) (by decide)
private theorem H57_46 : V 57 46 135613014 (h4h57_46 x) := plainMerge10 46881574 14915007 (H56_46 h) (H56_45 h) (by decide)
private theorem H57_47 : V 57 47 166321559 (h4h57_47 x) := plainMerge10 66131542 14519921 (H56_47 h) (H56_46 h) (by decide)
private theorem H57_48 : V 57 48 193047592 (h4h57_48 x) := plainMerge00 13698100 (H56_48 h) (H56_47 h) (by decide)
private theorem H57_49 : V 57 49 212128782 (h4h57_49 x) := plainMerge01 73679869 12383462 (H56_49 h) (H56_48 h) (by decide)
private theorem H57_50 : V 57 50 236760139 (h4h57_50 x) := plainMerge01 84716190 11922654 (H56_50 h) (H56_49 h) (by decide)
private theorem H57_51 : V 57 51 262235580 (h4h57_51 x) := plainMerge11 105576260 96135787 9440473 (H56_51 h) (H56_50 h) (by decide)
private theorem H57_52 : V 57 52 293972209 (h4h57_52 x) := plainMerge00 7801538 (H56_52 h) (H56_51 h) (by decide)
private theorem H57_53 : V 57 53 330984184 (h4h57_53 x) := plainMerge00 6043704 (H56_53 h) (H56_52 h) (by decide)
private theorem H57_54 : V 57 54 361692729 (h4h57_54 x) := plainMerge00 4161355 (H56_54 h) (H56_53 h) (by decide)
private theorem H57_55 : V 57 55 388418762 (h4h57_55 x) := plainMerge00 3505246 (H56_55 h) (H56_54 h) (by decide)
private theorem H58_45 : V 58 45 86348106 (h4h58_45 x) := by rw [h4h58_45_at h]; exact plainCrop 8680157 (H57_45 h) (by decide)
private theorem H58_46 : V 58 46 125327072 (h4h58_46 x) := by rw [h4h58_46_at h]; exact plainMerge10 36595632 15662542 (H57_46 h) (H57_45 h) (by decide)
private theorem H58_47 : V 58 47 162339047 (h4h58_47 x) := by rw [h4h58_47_at h]; exact plainMerge10 62149030 15267456 (H57_47 h) (H57_46 h) (by decide)
private theorem H58_48 : V 58 48 193047592 (h4h58_48 x) := by rw [h4h58_48_at h]; exact plainMerge00 14445635 (H57_48 h) (H57_47 h) (by decide)
private theorem H58_49 : V 58 49 212128782 (h4h58_49 x) := by rw [h4h58_49_at h]; exact plainMerge01 72932334 13130997 (H57_49 h) (H57_48 h) (by decide)
private theorem H58_50 : V 58 50 236760139 (h4h58_50 x) := by rw [h4h58_50_at h]; exact plainMerge01 83968655 12670189 (H57_50 h) (H57_49 h) (by decide)
private theorem H58_51 : V 58 51 260055827 (h4h58_51 x) := by rw [h4h58_51_at h]; exact plainMerge11 103396507 93208499 10188008 (H57_51 h) (H57_50 h) (by decide)
private theorem H58_52 : V 58 52 288961613 (h4h58_52 x) := by rw [h4h58_52_at h]; exact plainMerge10 114125333 8549073 (H57_52 h) (H57_51 h) (by decide)
private theorem H58_53 : V 58 53 320698242 (h4h58_53 x) := by rw [h4h58_53_at h]; exact plainMerge00 6791239 (H57_53 h) (H57_52 h) (by decide)
private theorem H58_54 : V 58 54 357710217 (h4h58_54 x) := by rw [h4h58_54_at h]; exact plainMerge00 4908890 (H57_54 h) (H57_53 h) (by decide)
private theorem H58_55 : V 58 55 388418762 (h4h58_55 x) := by rw [h4h58_55_at h]; exact plainMerge00 4252781 (H57_55 h) (H57_54 h) (by decide)
private theorem H59_46 : V 59 46 117056651 (h4h59_46 x) := plainMerge10 28325211 19645054 (H58_46 h) (H58_45 h) (by decide)
private theorem H59_47 : V 59 47 156035617 (h4h59_47 x) := plainMerge10 55845600 19249968 (H58_47 h) (H58_46 h) (by decide)
private theorem H59_48 : V 59 48 193047592 (h4h59_48 x) := plainMerge00 18428147 (H58_48 h) (H58_47 h) (by decide)
private theorem H59_49 : V 59 49 212128782 (h4h59_49 x) := plainMerge01 68949822 17113509 (H58_49 h) (H58_48 h) (by decide)
private theorem H59_50 : V 59 50 236760139 (h4h59_50 x) := plainMerge01 79986143 16652701 (H58_50 h) (H58_49 h) (by decide)
private theorem H59_51 : V 59 51 260055827 (h4h59_51 x) := plainMerge01 89225987 14170520 (H58_51 h) (H58_50 h) (by decide)
private theorem H59_52 : V 59 52 285062583 (h4h59_52 x) := plainMerge11 110226303 97694718 12531585 (H58_52 h) (H58_51 h) (by decide)
private theorem H59_53 : V 59 53 319670158 (h4h59_53 x) := plainMerge00 10773751 (H58_53 h) (H58_52 h) (by decide)
private theorem H59_54 : V 59 54 351406787 (h4h59_54 x) := plainMerge00 8891402 (H58_54 h) (H58_53 h) (by decide)
private theorem H59_55 : V 59 55 388418762 (h4h59_55 x) := plainMerge00 8235293 (H58_55 h) (H58_54 h) (by decide)
private theorem H60_46 : V 60 46 114077272 (h4h60_46 x) := plainCrop 25345832 (H59_46 h) (by decide)
private theorem H60_47 : V 60 47 154068626 (h4h60_47 x) := plainMerge10 53878609 25553398 (H59_47 h) (H59_46 h) (by decide)
private theorem H60_48 : V 60 48 193047592 (h4h60_48 x) := plainMerge00 24731577 (H59_48 h) (H59_47 h) (by decide)
private theorem H60_49 : V 60 49 212128782 (h4h60_49 x) := plainMerge01 62646392 23416939 (H59_49 h) (H59_48 h) (by decide)
private theorem H60_50 : V 60 50 236760139 (h4h60_50 x) := plainMerge01 73682713 22956131 (H59_50 h) (H59_49 h) (by decide)
private theorem H60_51 : V 60 51 260055827 (h4h60_51 x) := plainMerge01 82922557 20473950 (H59_51 h) (H59_50 h) (by decide)
private theorem H60_52 : V 60 52 285062583 (h4h60_52 x) := plainMerge01 91391288 18835015 (H59_52 h) (H59_51 h) (by decide)
private theorem H60_53 : V 60 53 319670158 (h4h60_53 x) := plainMerge01 107821903 17077181 (H59_53 h) (H59_52 h) (by decide)
private theorem H60_54 : V 60 54 349593503 (h4h60_54 x) := plainMerge01 117810454 15194832 (H59_54 h) (H59_53 h) (by decide)
private theorem H60_55 : V 60 55 388418762 (h4h60_55 x) := plainMerge00 14538723 (H59_55 h) (H59_54 h) (by decide)
private theorem H61_46 : V 61 46 110981075 (h4h61_46 x) := plainCrop 22249635 (H60_46 h) (by decide)
private theorem H61_47 : V 61 47 153056238 (h4h61_47 x) := plainMerge10 52866221 27520389 (H60_47 h) (H60_46 h) (by decide)
private theorem H61_48 : V 61 48 193047592 (h4h61_48 x) := plainMerge00 26698568 (H60_48 h) (H60_47 h) (by decide)
private theorem H61_49 : V 61 49 212128782 (h4h61_49 x) := plainMerge01 60679401 25383930 (H60_49 h) (H60_48 h) (by decide)
private theorem H61_50 : V 61 50 236760139 (h4h61_50 x) := plainMerge01 71715722 24923122 (H60_50 h) (H60_49 h) (by decide)
private theorem H61_51 : V 61 51 260055827 (h4h61_51 x) := plainMerge01 80955566 22440941 (H60_51 h) (H60_50 h) (by decide)
private theorem H61_52 : V 61 52 285062583 (h4h61_52 x) := plainMerge01 89424297 20802006 (H60_52 h) (H60_51 h) (by decide)
private theorem H61_53 : V 61 53 319670158 (h4h61_53 x) := plainMerge01 105854912 19044172 (H60_53 h) (H60_52 h) (by decide)
private theorem H61_54 : V 61 54 349593503 (h4h61_54 x) := plainMerge01 115843463 17161823 (H60_54 h) (H60_53 h) (by decide)
private theorem H61_55 : V 61 55 388418762 (h4h61_55 x) := plainMerge01 132851579 16505714 (H60_55 h) (H60_54 h) (by decide)
private theorem H62_46 : V 62 46 100957376 (h4h62_46 x) := plainCrop 12225936 (H61_46 h) (by decide)
private theorem H62_47 : V 62 47 150972429 (h4h62_47 x) := plainMerge10 50782412 28532777 (H61_47 h) (H61_46 h) (by decide)
private theorem H62_48 : V 62 48 193047592 (h4h62_48 x) := plainMerge00 27710956 (H61_48 h) (H61_47 h) (by decide)
private theorem H62_49 : V 62 49 212128782 (h4h62_49 x) := plainMerge01 59667013 26396318 (H61_49 h) (H61_48 h) (by decide)
private theorem H62_50 : V 62 50 236760139 (h4h62_50 x) := plainMerge01 70703334 25935510 (H61_50 h) (H61_49 h) (by decide)
private theorem H62_51 : V 62 51 260055827 (h4h62_51 x) := plainMerge01 79943178 23453329 (H61_51 h) (H61_50 h) (by decide)
private theorem H62_52 : V 62 52 285062583 (h4h62_52 x) := plainMerge01 88411909 21814394 (H61_52 h) (H61_51 h) (by decide)
private theorem H62_53 : V 62 53 319670158 (h4h62_53 x) := plainMerge01 104842524 20056560 (H61_53 h) (H61_52 h) (by decide)
private theorem H62_54 : V 62 54 349593503 (h4h62_54 x) := plainMerge01 114831075 18174211 (H61_54 h) (H61_53 h) (by decide)
private theorem H62_55 : V 62 55 388418762 (h4h62_55 x) := plainMerge01 131839191 17518102 (H61_55 h) (H61_54 h) (by decide)
private theorem H63_46 : V 63 46 89291215 (h4h63_46 x) := plainCrop 559775 (H62_46 h) (by decide)
private theorem H63_47 : V 63 47 143032539 (h4h63_47 x) := plainMerge10 42842522 30616586 (H62_47 h) (H62_46 h) (by decide)
private theorem H63_48 : V 63 48 193047592 (h4h63_48 x) := plainMerge00 29794765 (H62_48 h) (H62_47 h) (by decide)
private theorem H63_49 : V 63 49 212128782 (h4h63_49 x) := plainMerge01 57583204 28480127 (H62_49 h) (H62_48 h) (by decide)
private theorem H63_50 : V 63 50 236760139 (h4h63_50 x) := plainMerge01 68619525 28019319 (H62_50 h) (H62_49 h) (by decide)
private theorem H63_51 : V 63 51 260055827 (h4h63_51 x) := plainMerge01 77859369 25537138 (H62_51 h) (H62_50 h) (by decide)
private theorem H63_52 : V 63 52 285062583 (h4h63_52 x) := plainMerge01 86328100 23898203 (H62_52 h) (H62_51 h) (by decide)
private theorem H63_53 : V 63 53 319670158 (h4h63_53 x) := plainMerge01 102758715 22140369 (H62_53 h) (H62_52 h) (by decide)
private theorem H63_54 : V 63 54 349593503 (h4h63_54 x) := plainMerge01 112747266 20258020 (H62_54 h) (H62_53 h) (by decide)
private theorem H63_55 : V 63 55 388418762 (h4h63_55 x) := plainMerge01 129755382 19601911 (H62_55 h) (H62_54 h) (by decide)
private theorem H64_47 : V 64 47 139306268 (h4h64_47 x) := by rw [h4h64_47_at h]; exact plainMerge10 39116251 38556476 (H63_47 h) (H63_46 h) (by decide)
private theorem H64_48 : V 64 48 193047592 (h4h64_48 x) := by rw [h4h64_48_at h]; exact plainMerge00 37734655 (H63_48 h) (H63_47 h) (by decide)
private theorem H64_49 : V 64 49 212128782 (h4h64_49 x) := by rw [h4h64_49_at h]; exact plainMerge01 49643314 36420017 (H63_49 h) (H63_48 h) (by decide)
private theorem H64_50 : V 64 50 236760139 (h4h64_50 x) := by rw [h4h64_50_at h]; exact plainMerge01 60679635 35959209 (H63_50 h) (H63_49 h) (by decide)
private theorem H64_51 : V 64 51 260055827 (h4h64_51 x) := by rw [h4h64_51_at h]; exact plainMerge01 69919479 33477028 (H63_51 h) (H63_50 h) (by decide)
private theorem H64_52 : V 64 52 285062583 (h4h64_52 x) := by rw [h4h64_52_at h]; exact plainMerge01 78388210 31838093 (H63_52 h) (H63_51 h) (by decide)
private theorem H64_53 : V 64 53 319670158 (h4h64_53 x) := by rw [h4h64_53_at h]; exact plainMerge01 94818825 30080259 (H63_53 h) (H63_52 h) (by decide)
private theorem H64_54 : V 64 54 349593503 (h4h64_54 x) := by rw [h4h64_54_at h]; exact plainMerge01 104807376 28197910 (H63_54 h) (H63_53 h) (by decide)
private theorem H64_55 : V 64 55 388418762 (h4h64_55 x) := by rw [h4h64_55_at h]; exact plainMerge01 121815492 27541801 (H63_55 h) (H63_54 h) (by decide)
private theorem H65_47 : V 65 47 132637895 (h4h65_47 x) := plainCrop 32447878 (H64_47 h) (by decide)
private theorem H65_48 : V 65 48 193047592 (h4h65_48 x) := plainMerge00 41460926 (H64_48 h) (H64_47 h) (by decide)
private theorem H65_49 : V 65 49 212128782 (h4h65_49 x) := plainMerge01 45917043 40146288 (H64_49 h) (H64_48 h) (by decide)
private theorem H65_50 : V 65 50 236760139 (h4h65_50 x) := plainMerge01 56953364 39685480 (H64_50 h) (H64_49 h) (by decide)
private theorem H65_51 : V 65 51 260055827 (h4h65_51 x) := plainMerge01 66193208 37203299 (H64_51 h) (H64_50 h) (by decide)
private theorem H65_52 : V 65 52 285062583 (h4h65_52 x) := plainMerge01 74661939 35564364 (H64_52 h) (H64_51 h) (by decide)
private theorem H65_53 : V 65 53 319670158 (h4h65_53 x) := plainMerge01 91092554 33806530 (H64_53 h) (H64_52 h) (by decide)
private theorem H65_54 : V 65 54 349593503 (h4h65_54 x) := plainMerge01 101081105 31924181 (H64_54 h) (H64_53 h) (by decide)
private theorem H65_55 : V 65 55 388418762 (h4h65_55 x) := plainMerge01 118089221 31268072 (H64_55 h) (H64_54 h) (by decide)
private theorem H66_47 : V 66 47 131233077 (h4h66_47 x) := plainCrop 31043060 (H65_47 h) (by decide)
private theorem H66_48 : V 66 48 193047592 (h4h66_48 x) := plainMerge00 48129299 (H65_48 h) (H65_47 h) (by decide)
private theorem H66_49 : V 66 49 212128782 (h4h66_49 x) := plainMerge01 39248670 46814661 (H65_49 h) (H65_48 h) (by decide)
private theorem H66_50 : V 66 50 236760139 (h4h66_50 x) := plainMerge01 50284991 46353853 (H65_50 h) (H65_49 h) (by decide)
private theorem H66_51 : V 66 51 260055827 (h4h66_51 x) := plainMerge01 59524835 43871672 (H65_51 h) (H65_50 h) (by decide)
private theorem H66_52 : V 66 52 285062583 (h4h66_52 x) := plainMerge01 67993566 42232737 (H65_52 h) (H65_51 h) (by decide)
private theorem H66_53 : V 66 53 319670158 (h4h66_53 x) := plainMerge01 84424181 40474903 (H65_53 h) (H65_52 h) (by decide)
private theorem H66_54 : V 66 54 349593503 (h4h66_54 x) := plainMerge01 94412732 38592554 (H65_54 h) (H65_53 h) (by decide)
private theorem H66_55 : V 66 55 388418762 (h4h66_55 x) := plainMerge01 111420848 37936445 (H65_55 h) (H65_54 h) (by decide)
private theorem H67_47 : V 67 47 128350080 (h4h67_47 x) := plainCrop 28160063 (H66_47 h) (by decide)
private theorem H67_48 : V 67 48 193047592 (h4h67_48 x) := plainMerge00 49534117 (H66_48 h) (H66_47 h) (by decide)
private theorem H67_49 : V 67 49 212128782 (h4h67_49 x) := plainMerge01 37843852 48219479 (H66_49 h) (H66_48 h) (by decide)
private theorem H67_50 : V 67 50 236760139 (h4h67_50 x) := plainMerge01 48880173 47758671 (H66_50 h) (H66_49 h) (by decide)
private theorem H67_51 : V 67 51 260055827 (h4h67_51 x) := plainMerge01 58120017 45276490 (H66_51 h) (H66_50 h) (by decide)
private theorem H67_52 : V 67 52 285062583 (h4h67_52 x) := plainMerge01 66588748 43637555 (H66_52 h) (H66_51 h) (by decide)
private theorem H67_53 : V 67 53 319670158 (h4h67_53 x) := plainMerge01 83019363 41879721 (H66_53 h) (H66_52 h) (by decide)
private theorem H67_54 : V 67 54 349593503 (h4h67_54 x) := plainMerge01 93007914 39997372 (H66_54 h) (H66_53 h) (by decide)
private theorem H67_55 : V 67 55 388418762 (h4h67_55 x) := plainMerge01 110016030 39341263 (H66_55 h) (H66_54 h) (by decide)
private theorem H68_47 : V 68 47 123837958 (h4h68_47 x) := plainCrop 23647941 (H67_47 h) (by decide)
private theorem H68_48 : V 68 48 193047592 (h4h68_48 x) := plainMerge00 52417114 (H67_48 h) (H67_47 h) (by decide)
private theorem H68_49 : V 68 49 212128782 (h4h68_49 x) := plainMerge01 34960855 51102476 (H67_49 h) (H67_48 h) (by decide)
private theorem H68_50 : V 68 50 236760139 (h4h68_50 x) := plainMerge01 45997176 50641668 (H67_50 h) (H67_49 h) (by decide)
private theorem H68_51 : V 68 51 260055827 (h4h68_51 x) := plainMerge01 55237020 48159487 (H67_51 h) (H67_50 h) (by decide)
private theorem H68_52 : V 68 52 285062583 (h4h68_52 x) := plainMerge01 63705751 46520552 (H67_52 h) (H67_51 h) (by decide)
private theorem H68_53 : V 68 53 319670158 (h4h68_53 x) := plainMerge01 80136366 44762718 (H67_53 h) (H67_52 h) (by decide)
private theorem H68_54 : V 68 54 349593503 (h4h68_54 x) := plainMerge01 90124917 42880369 (H67_54 h) (H67_53 h) (by decide)
private theorem H68_55 : V 68 55 388418762 (h4h68_55 x) := plainMerge01 107133033 42224260 (H67_55 h) (H67_54 h) (by decide)
private theorem H69_47 : V 69 47 117459564 (h4h69_47 x) := plainCrop 17269547 (H68_47 h) (by decide)
private theorem H69_48 : V 69 48 193047592 (h4h69_48 x) := plainMerge00 56929236 (H68_48 h) (H68_47 h) (by decide)
private theorem H69_49 : V 69 49 212128782 (h4h69_49 x) := plainMerge01 30448733 55614598 (H68_49 h) (H68_48 h) (by decide)
private theorem H69_50 : V 69 50 236760139 (h4h69_50 x) := plainMerge01 41485054 55153790 (H68_50 h) (H68_49 h) (by decide)
private theorem H69_51 : V 69 51 260055827 (h4h69_51 x) := plainMerge01 50724898 52671609 (H68_51 h) (H68_50 h) (by decide)
private theorem H69_52 : V 69 52 285062583 (h4h69_52 x) := plainMerge01 59193629 51032674 (H68_52 h) (H68_51 h) (by decide)
private theorem H69_53 : V 69 53 319670158 (h4h69_53 x) := plainMerge01 75624244 49274840 (H68_53 h) (H68_52 h) (by decide)
private theorem H69_54 : V 69 54 349593503 (h4h69_54 x) := plainMerge01 85612795 47392491 (H68_54 h) (H68_53 h) (by decide)
private theorem H69_55 : V 69 55 388418762 (h4h69_55 x) := plainMerge01 102620911 46736382 (H68_55 h) (H68_54 h) (by decide)
private theorem H70_47 : V 70 47 112393931 (h4h70_47 x) := plainCrop 12203914 (H69_47 h) (by decide)
private theorem H70_48 : V 70 48 193047592 (h4h70_48 x) := plainMerge00 63307630 (H69_48 h) (H69_47 h) (by decide)
private theorem H70_49 : V 70 49 212128782 (h4h70_49 x) := plainMerge01 24070339 61992992 (H69_49 h) (H69_48 h) (by decide)
private theorem H70_50 : V 70 50 236760139 (h4h70_50 x) := plainMerge01 35106660 61532184 (H69_50 h) (H69_49 h) (by decide)
private theorem H70_51 : V 70 51 260055827 (h4h70_51 x) := plainMerge01 44346504 59050003 (H69_51 h) (H69_50 h) (by decide)
private theorem H70_52 : V 70 52 285062583 (h4h70_52 x) := plainMerge01 52815235 57411068 (H69_52 h) (H69_51 h) (by decide)
private theorem H70_53 : V 70 53 319670158 (h4h70_53 x) := plainMerge01 69245850 55653234 (H69_53 h) (H69_52 h) (by decide)
private theorem H70_54 : V 70 54 349593503 (h4h70_54 x) := plainMerge01 79234401 53770885 (H69_54 h) (H69_53 h) (by decide)
private theorem H70_55 : V 70 55 388418762 (h4h70_55 x) := plainMerge01 96242517 53114776 (H69_55 h) (H69_54 h) (by decide)
private theorem H71_47 : V 71 47 107077855 (h4h71_47 x) := by rw [h4h71_47_at h]; exact plainCrop 6887838 (H70_47 h) (by decide)
private theorem H71_48 : V 71 48 193047592 (h4h71_48 x) := by rw [h4h71_48_at h]; exact plainMerge00 68373263 (H70_48 h) (H70_47 h) (by decide)
private theorem H71_49 : V 71 49 212128782 (h4h71_49 x) := by rw [h4h71_49_at h]; exact plainMerge01 19004706 67058625 (H70_49 h) (H70_48 h) (by decide)
private theorem H71_50 : V 71 50 236760139 (h4h71_50 x) := by rw [h4h71_50_at h]; exact plainMerge01 30041027 66597817 (H70_50 h) (H70_49 h) (by decide)
private theorem H71_51 : V 71 51 260055827 (h4h71_51 x) := by rw [h4h71_51_at h]; exact plainMerge01 39280871 64115636 (H70_51 h) (H70_50 h) (by decide)
private theorem H71_52 : V 71 52 285062583 (h4h71_52 x) := by rw [h4h71_52_at h]; exact plainMerge01 47749602 62476701 (H70_52 h) (H70_51 h) (by decide)
private theorem H71_53 : V 71 53 319670158 (h4h71_53 x) := by rw [h4h71_53_at h]; exact plainMerge01 64180217 60718867 (H70_53 h) (H70_52 h) (by decide)
private theorem H71_54 : V 71 54 349593503 (h4h71_54 x) := by rw [h4h71_54_at h]; exact plainMerge01 74168768 58836518 (H70_54 h) (H70_53 h) (by decide)
private theorem H71_55 : V 71 55 388418762 (h4h71_55 x) := by rw [h4h71_55_at h]; exact plainMerge01 91176884 58180409 (H70_55 h) (H70_54 h) (by decide)
private theorem H72_47 : V 72 47 103390664 (h4h72_47 x) := plainCrop 3200647 (H71_47 h) (by decide)
private theorem H72_48 : V 72 48 193047592 (h4h72_48 x) := plainMerge00 73689339 (H71_48 h) (H71_47 h) (by decide)
private theorem H72_49 : V 72 49 212128782 (h4h72_49 x) := plainMerge01 13688630 72374701 (H71_49 h) (H71_48 h) (by decide)
private theorem H72_50 : V 72 50 236760139 (h4h72_50 x) := plainMerge01 24724951 71913893 (H71_50 h) (H71_49 h) (by decide)
private theorem H72_51 : V 72 51 260055827 (h4h72_51 x) := plainMerge01 33964795 69431712 (H71_51 h) (H71_50 h) (by decide)
private theorem H72_52 : V 72 52 285062583 (h4h72_52 x) := plainMerge01 42433526 67792777 (H71_52 h) (H71_51 h) (by decide)
private theorem H72_53 : V 72 53 319670158 (h4h72_53 x) := plainMerge01 58864141 66034943 (H71_53 h) (H71_52 h) (by decide)
private theorem H72_54 : V 72 54 349593503 (h4h72_54 x) := plainMerge01 68852692 64152594 (H71_54 h) (H71_53 h) (by decide)
private theorem H72_55 : V 72 55 388418762 (h4h72_55 x) := plainMerge01 85860808 63496485 (H71_55 h) (H71_54 h) (by decide)
private theorem H73_48 : V 73 48 193047592 (h4h73_48 x) := by rw [h4h73_48_at h]; exact plainMerge00 77376530 (H72_48 h) (H72_47 h) (by decide)
private theorem H73_49 : V 73 49 212128782 (h4h73_49 x) := plainMerge01 10001439 76061892 (H72_49 h) (H72_48 h) (by decide)
private theorem H73_50 : V 73 50 236760139 (h4h73_50 x) := plainMerge01 21037760 75601084 (H72_50 h) (H72_49 h) (by decide)
private theorem H73_51 : V 73 51 260055827 (h4h73_51 x) := plainMerge01 30277604 73118903 (H72_51 h) (H72_50 h) (by decide)
private theorem H73_52 : V 73 52 285062583 (h4h73_52 x) := plainMerge01 38746335 71479968 (H72_52 h) (H72_51 h) (by decide)
private theorem H73_53 : V 73 53 319670158 (h4h73_53 x) := plainMerge01 55176950 69722134 (H72_53 h) (H72_52 h) (by decide)
private theorem H73_54 : V 73 54 349593503 (h4h73_54 x) := plainMerge01 65165501 67839785 (H72_54 h) (H72_53 h) (by decide)
private theorem H73_55 : V 73 55 388418762 (h4h73_55 x) := plainMerge01 82173617 67183676 (H72_55 h) (H72_54 h) (by decide)
private theorem H74_48 : V 74 48 193047592 (h4h73_48 x) := plainKeep (H73_48 h) (by decide)
private theorem H74_49 : V 74 49 212128782 (h4h74_49 x) := by rw [h4h74_49_at h]; exact plainMerge01 4249846 81813485 (H73_49 h) (H73_48 h) (by decide)
private theorem H74_50 : V 74 50 236760139 (h4h74_50 x) := plainMerge01 15286167 81352677 (H73_50 h) (H73_49 h) (by decide)
private theorem H74_51 : V 74 51 260055827 (h4h74_51 x) := plainMerge01 24526011 78870496 (H73_51 h) (H73_50 h) (by decide)
private theorem H74_52 : V 74 52 285062583 (h4h74_52 x) := plainMerge01 32994742 77231561 (H73_52 h) (H73_51 h) (by decide)
private theorem H74_53 : V 74 53 319670158 (h4h74_53 x) := plainMerge01 49425357 75473727 (H73_53 h) (H73_52 h) (by decide)
private theorem H74_54 : V 74 54 349593503 (h4h74_54 x) := plainMerge01 59413908 73591378 (H73_54 h) (H73_53 h) (by decide)
private theorem H74_55 : V 74 55 388418762 (h4h74_55 x) := plainMerge01 76422024 72935269 (H73_55 h) (H73_54 h) (by decide)
private theorem H75_48 : V 75 48 193047592 (h4h73_48 x) := plainKeep (H74_48 h) (by decide)
private theorem H75_49 : V 75 49 212128782 (h4h74_49 x) := plainKeep (H74_49 h) (by decide)
private theorem H75_50 : V 75 50 236760139 (h4h75_50 x) := plainMerge01 7192201 89446643 (H74_50 h) (H74_49 h) (by decide)
private theorem H75_51 : V 75 51 260055827 (h4h75_51 x) := plainMerge01 16432045 86964462 (H74_51 h) (H74_50 h) (by decide)
private theorem H75_52 : V 75 52 285062583 (h4h75_52 x) := plainMerge01 24900776 85325527 (H74_52 h) (H74_51 h) (by decide)
private theorem H75_53 : V 75 53 319670158 (h4h75_53 x) := plainMerge01 41331391 83567693 (H74_53 h) (H74_52 h) (by decide)
private theorem H75_54 : V 75 54 349593503 (h4h75_54 x) := plainMerge01 51319942 81685344 (H74_54 h) (H74_53 h) (by decide)
private theorem H75_55 : V 75 55 388418762 (h4h75_55 x) := plainMerge01 68328058 81029235 (H74_55 h) (H74_54 h) (by decide)
private theorem H76_48 : V 76 48 193047592 (h4h73_48 x) := plainKeep (H75_48 h) (by decide)
private theorem H76_49 : V 76 49 212128782 (h4h74_49 x) := plainKeep (H75_49 h) (by decide)
private theorem H76_50 : V 76 50 236760139 (h4h76_50 x) := by rw [h4h76_50_at h]; exact plainMerge01 2957348 93681496 (H75_50 h) (H75_49 h) (by decide)
private theorem H76_51 : V 76 51 260055827 (h4h76_51 x) := plainMerge01 12197192 91199315 (H75_51 h) (H75_50 h) (by decide)
private theorem H76_52 : V 76 52 285062583 (h4h76_52 x) := plainMerge01 20665923 89560380 (H75_52 h) (H75_51 h) (by decide)
private theorem H76_53 : V 76 53 319670158 (h4h76_53 x) := plainMerge01 37096538 87802546 (H75_53 h) (H75_52 h) (by decide)
private theorem H76_54 : V 76 54 349593503 (h4h76_54 x) := plainMerge01 47085089 85920197 (H75_54 h) (H75_53 h) (by decide)
private theorem H76_55 : V 76 55 388418762 (h4h76_55 x) := plainMerge01 64093205 85264088 (H75_55 h) (H75_54 h) (by decide)
private theorem H77_48 : V 77 48 193047592 (h4h73_48 x) := plainKeep (H76_48 h) (by decide)
private theorem H77_49 : V 77 49 212128782 (h4h74_49 x) := plainKeep (H76_49 h) (by decide)
private theorem H77_50 : V 77 50 236760139 (h4h76_50 x) := plainKeep (H76_50 h) (by decide)
private theorem H77_51 : V 77 51 260055827 (h4h77_51 x) := by rw [h4h77_51_at h]; exact plainMerge01 3338978 100057529 (H76_51 h) (H76_50 h) (by decide)
private theorem H77_52 : V 77 52 285062583 (h4h77_52 x) := by rw [h4h77_52_at h]; exact plainMerge01 11807709 98418594 (H76_52 h) (H76_51 h) (by decide)
private theorem H77_53 : V 77 53 319670158 (h4h77_53 x) := plainMerge01 28238324 96660760 (H76_53 h) (H76_52 h) (by decide)
private theorem H77_54 : V 77 54 349593503 (h4h77_54 x) := plainMerge01 38226875 94778411 (H76_54 h) (H76_53 h) (by decide)
private theorem H77_55 : V 77 55 388418762 (h4h77_55 x) := plainMerge01 55234991 94122302 (H76_55 h) (H76_54 h) (by decide)
private theorem H78_48 : V 78 48 193047592 (h4h73_48 x) := plainKeep (H77_48 h) (by decide)
private theorem H78_49 : V 78 49 212128782 (h4h74_49 x) := plainKeep (H77_49 h) (by decide)
private theorem H78_50 : V 78 50 236760139 (h4h76_50 x) := plainKeep (H77_50 h) (by decide)
private theorem H78_51 : V 78 51 260055827 (h4h77_51 x) := plainKeep (H77_51 h) (by decide)
private theorem H78_52 : V 78 52 285062583 (h4h77_52 x) := plainKeep (H77_52 h) (by decide)
private theorem H78_53 : V 78 53 319670158 (h4h78_53 x) := by rw [h4h78_53_at h]; exact plainMerge01 16410275 108488809 (H77_53 h) (H77_52 h) (by decide)
private theorem H78_54 : V 78 54 349593503 (h4h78_54 x) := by rw [h4h78_54_at h]; exact plainMerge01 26398826 106606460 (H77_54 h) (H77_53 h) (by decide)
private theorem H78_55 : V 78 55 388418762 (h4h78_55 x) := by rw [h4h78_55_at h]; exact plainMerge01 43406942 105950351 (H77_55 h) (H77_54 h) (by decide)
private theorem H79_48 : V 79 48 193047592 (h4h73_48 x) := plainKeep (H78_48 h) (by decide)
private theorem H79_49 : V 79 49 212128782 (h4h74_49 x) := plainKeep (H78_49 h) (by decide)
private theorem H79_50 : V 79 50 236760139 (h4h76_50 x) := plainKeep (H78_50 h) (by decide)
private theorem H79_51 : V 79 51 260055827 (h4h77_51 x) := plainKeep (H78_51 h) (by decide)
private theorem H79_52 : V 79 52 285062583 (h4h77_52 x) := plainKeep (H78_52 h) (by decide)
private theorem H79_53 : V 79 53 319670158 (h4h79_53 x) := plainMerge01 13940661 110958423 (H78_53 h) (H78_52 h) (by decide)
private theorem H79_54 : V 79 54 349593503 (h4h79_54 x) := plainMerge01 23929212 109076074 (H78_54 h) (H78_53 h) (by decide)
private theorem H79_55 : V 79 55 388418762 (h4h79_55 x) := plainMerge01 40937328 108419965 (H78_55 h) (H78_54 h) (by decide)
private theorem H80_48 : V 80 48 193047592 (h4h73_48 x) := plainKeep (H79_48 h) (by decide)
private theorem H80_49 : V 80 49 212128782 (h4h74_49 x) := plainKeep (H79_49 h) (by decide)
private theorem H80_50 : V 80 50 236760139 (h4h76_50 x) := plainKeep (H79_50 h) (by decide)
private theorem H80_51 : V 80 51 260055827 (h4h77_51 x) := plainKeep (H79_51 h) (by decide)
private theorem H80_52 : V 80 52 285062583 (h4h77_52 x) := plainKeep (H79_52 h) (by decide)
private theorem H80_53 : V 80 53 319670158 (h4h80_53 x) := by rw [h4h80_53_at h]; exact plainMerge01 1054090 123844994 (H79_53 h) (H79_52 h) (by decide)
private theorem H80_54 : V 80 54 349593503 (h4h80_54 x) := plainMerge01 11042641 121962645 (H79_54 h) (H79_53 h) (by decide)
private theorem H80_55 : V 80 55 388418762 (h4h80_55 x) := plainMerge01 28050757 121306536 (H79_55 h) (H79_54 h) (by decide)
private theorem H81_48 : V 81 48 193047592 (h4h73_48 x) := plainKeep (H80_48 h) (by decide)
private theorem H81_49 : V 81 49 212128782 (h4h74_49 x) := plainKeep (H80_49 h) (by decide)
private theorem H81_50 : V 81 50 236760139 (h4h76_50 x) := plainKeep (H80_50 h) (by decide)
private theorem H81_51 : V 81 51 260055827 (h4h77_51 x) := plainKeep (H80_51 h) (by decide)
private theorem H81_52 : V 81 52 285062583 (h4h77_52 x) := plainKeep (H80_52 h) (by decide)
private theorem H81_53 : V 81 53 319670158 (h4h80_53 x) := plainKeep (H80_53 h) (by decide)
private theorem H81_54 : V 81 54 349593503 (h4h81_54 x) := plainMerge01 8355241 124650045 (H80_54 h) (H80_53 h) (by decide)
private theorem H81_55 : V 81 55 388418762 (h4h81_55 x) := plainMerge01 25363357 123993936 (H80_55 h) (H80_54 h) (by decide)
private theorem H82_48 : V 82 48 193047592 (h4h73_48 x) := plainKeep (H81_48 h) (by decide)
private theorem H82_49 : V 82 49 212128782 (h4h74_49 x) := plainKeep (H81_49 h) (by decide)
private theorem H82_50 : V 82 50 236760139 (h4h76_50 x) := plainKeep (H81_50 h) (by decide)
private theorem H82_51 : V 82 51 260055827 (h4h77_51 x) := plainKeep (H81_51 h) (by decide)
private theorem H82_52 : V 82 52 285062583 (h4h77_52 x) := plainKeep (H81_52 h) (by decide)
private theorem H82_53 : V 82 53 319670158 (h4h80_53 x) := plainKeep (H81_53 h) (by decide)
private theorem H82_54 : V 82 54 349593503 (h4h82_54 x) := by rw [h4h82_54_at h]; exact plainMerge01 66663 132938623 (H81_54 h) (H81_53 h) (by decide)
private theorem H82_55 : V 82 55 388418762 (h4h82_55 x) := plainMerge01 17074779 132282514 (H81_55 h) (H81_54 h) (by decide)
private theorem H83_48 : V 83 48 193047592 (h4h73_48 x) := plainKeep (H82_48 h) (by decide)
private theorem H83_49 : V 83 49 212128782 (h4h74_49 x) := plainKeep (H82_49 h) (by decide)
private theorem H83_50 : V 83 50 236760139 (h4h76_50 x) := plainKeep (H82_50 h) (by decide)
private theorem H83_51 : V 83 51 260055827 (h4h77_51 x) := plainKeep (H82_51 h) (by decide)
private theorem H83_52 : V 83 52 285062583 (h4h77_52 x) := plainKeep (H82_52 h) (by decide)
private theorem H83_53 : V 83 53 319670158 (h4h80_53 x) := plainKeep (H82_53 h) (by decide)
private theorem H83_54 : V 83 54 349593503 (h4h82_54 x) := plainKeep (H82_54 h) (by decide)
private theorem H83_55 : V 83 55 388418762 (h4h83_55 x) := plainMerge01 11356920 138000373 (H82_55 h) (H82_54 h) (by decide)
private theorem H84_48 : V 84 48 193047592 (h4h73_48 x) := plainKeep (H83_48 h) (by decide)
private theorem H84_49 : V 84 49 212128782 (h4h74_49 x) := plainKeep (H83_49 h) (by decide)
private theorem H84_50 : V 84 50 236760139 (h4h76_50 x) := plainKeep (H83_50 h) (by decide)
private theorem H84_51 : V 84 51 260055827 (h4h77_51 x) := plainKeep (H83_51 h) (by decide)
private theorem H84_52 : V 84 52 285062583 (h4h77_52 x) := plainKeep (H83_52 h) (by decide)
private theorem H84_53 : V 84 53 319670158 (h4h80_53 x) := plainKeep (H83_53 h) (by decide)
private theorem H84_54 : V 84 54 349593503 (h4h82_54 x) := plainKeep (H83_54 h) (by decide)
private theorem H84_55 : V 84 55 388418762 (h4h84_55 x) := by rw [h4h84_55_at h]; exact plainMerge01 2484865 146872428 (H83_55 h) (H83_54 h) (by decide)
private theorem H85_48 : V 85 48 193047592 (h4h73_48 x) := plainKeep (H84_48 h) (by decide)
private theorem H85_49 : V 85 49 212128782 (h4h74_49 x) := plainKeep (H84_49 h) (by decide)
private theorem H85_50 : V 85 50 236760139 (h4h76_50 x) := plainKeep (H84_50 h) (by decide)
private theorem H85_51 : V 85 51 260055827 (h4h77_51 x) := plainKeep (H84_51 h) (by decide)
private theorem H85_52 : V 85 52 285062583 (h4h77_52 x) := plainKeep (H84_52 h) (by decide)
private theorem H85_53 : V 85 53 319670158 (h4h80_53 x) := plainKeep (H84_53 h) (by decide)
private theorem H85_54 : V 85 54 349593503 (h4h82_54 x) := plainKeep (H84_54 h) (by decide)
private theorem H85_55 : V 85 55 388418762 (h4h84_55 x) := plainKeep (H84_55 h) (by decide)
private theorem H86_48 : V 86 48 193047592 (h4h73_48 x) := plainKeep (H85_48 h) (by decide)
private theorem H86_49 : V 86 49 212128782 (h4h74_49 x) := plainKeep (H85_49 h) (by decide)
private theorem H86_50 : V 86 50 236760139 (h4h76_50 x) := plainKeep (H85_50 h) (by decide)
private theorem H86_51 : V 86 51 260055827 (h4h77_51 x) := plainKeep (H85_51 h) (by decide)
private theorem H86_52 : V 86 52 285062583 (h4h77_52 x) := plainKeep (H85_52 h) (by decide)
private theorem H86_53 : V 86 53 319670158 (h4h80_53 x) := plainKeep (H85_53 h) (by decide)
private theorem H86_54 : V 86 54 349593503 (h4h82_54 x) := plainKeep (H85_54 h) (by decide)
private theorem H86_55 : V 86 55 388418762 (h4h84_55 x) := plainKeep (H85_55 h) (by decide)
private theorem H87_48 : V 87 48 193047592 (h4h73_48 x) := plainKeep (H86_48 h) (by decide)
private theorem H87_49 : V 87 49 212128782 (h4h74_49 x) := plainKeep (H86_49 h) (by decide)
private theorem H87_50 : V 87 50 236760139 (h4h76_50 x) := plainKeep (H86_50 h) (by decide)
private theorem H87_51 : V 87 51 260055827 (h4h77_51 x) := plainKeep (H86_51 h) (by decide)
private theorem H87_52 : V 87 52 285062583 (h4h77_52 x) := plainKeep (H86_52 h) (by decide)
private theorem H87_53 : V 87 53 319670158 (h4h80_53 x) := plainKeep (H86_53 h) (by decide)
private theorem H87_54 : V 87 54 349593503 (h4h82_54 x) := plainKeep (H86_54 h) (by decide)
private theorem H87_55 : V 87 55 388418762 (h4h84_55 x) := plainKeep (H86_55 h) (by decide)
private theorem H88_48 : V 88 48 193047592 (h4h73_48 x) := plainKeep (H87_48 h) (by decide)
private theorem H88_49 : V 88 49 212128782 (h4h74_49 x) := plainKeep (H87_49 h) (by decide)
private theorem H88_50 : V 88 50 236760139 (h4h76_50 x) := plainKeep (H87_50 h) (by decide)
private theorem H88_51 : V 88 51 260055827 (h4h77_51 x) := plainKeep (H87_51 h) (by decide)
private theorem H88_52 : V 88 52 285062583 (h4h77_52 x) := plainKeep (H87_52 h) (by decide)
private theorem H88_53 : V 88 53 319670158 (h4h80_53 x) := plainKeep (H87_53 h) (by decide)
private theorem H88_54 : V 88 54 349593503 (h4h82_54 x) := plainKeep (H87_54 h) (by decide)
private theorem H88_55 : V 88 55 388418762 (h4h84_55 x) := plainKeep (H87_55 h) (by decide)
private theorem H89_48 : V 89 48 193047592 (h4h73_48 x) := plainKeep (H88_48 h) (by decide)
private theorem H89_49 : V 89 49 212128782 (h4h74_49 x) := plainKeep (H88_49 h) (by decide)
private theorem H89_50 : V 89 50 236760139 (h4h76_50 x) := plainKeep (H88_50 h) (by decide)
private theorem H89_51 : V 89 51 260055827 (h4h77_51 x) := plainKeep (H88_51 h) (by decide)
private theorem H89_52 : V 89 52 285062583 (h4h77_52 x) := plainKeep (H88_52 h) (by decide)
private theorem H89_53 : V 89 53 319670158 (h4h80_53 x) := plainKeep (H88_53 h) (by decide)
private theorem H89_54 : V 89 54 349593503 (h4h82_54 x) := plainKeep (H88_54 h) (by decide)
private theorem H89_55 : V 89 55 388418762 (h4h84_55 x) := plainKeep (H88_55 h) (by decide)
private theorem H90_48 : V 90 48 193047592 (h4h73_48 x) := plainKeep (H89_48 h) (by decide)
private theorem H90_49 : V 90 49 212128782 (h4h74_49 x) := plainKeep (H89_49 h) (by decide)
private theorem H90_50 : V 90 50 236760139 (h4h76_50 x) := plainKeep (H89_50 h) (by decide)
private theorem H90_51 : V 90 51 260055827 (h4h77_51 x) := plainKeep (H89_51 h) (by decide)
private theorem H90_52 : V 90 52 285062583 (h4h77_52 x) := plainKeep (H89_52 h) (by decide)
private theorem H90_53 : V 90 53 319670158 (h4h80_53 x) := plainKeep (H89_53 h) (by decide)
private theorem H90_54 : V 90 54 349593503 (h4h82_54 x) := plainKeep (H89_54 h) (by decide)
private theorem H90_55 : V 90 55 388418762 (h4h84_55 x) := plainKeep (H89_55 h) (by decide)
private theorem H91_48 : V 91 48 193047592 (h4h73_48 x) := plainKeep (H90_48 h) (by decide)
private theorem H91_49 : V 91 49 212128782 (h4h74_49 x) := plainKeep (H90_49 h) (by decide)
private theorem H91_50 : V 91 50 236760139 (h4h76_50 x) := plainKeep (H90_50 h) (by decide)
private theorem H91_51 : V 91 51 260055827 (h4h77_51 x) := plainKeep (H90_51 h) (by decide)
private theorem H91_52 : V 91 52 285062583 (h4h77_52 x) := plainKeep (H90_52 h) (by decide)
private theorem H91_53 : V 91 53 319670158 (h4h80_53 x) := plainKeep (H90_53 h) (by decide)
private theorem H91_54 : V 91 54 349593503 (h4h82_54 x) := plainKeep (H90_54 h) (by decide)
private theorem H91_55 : V 91 55 388418762 (h4h84_55 x) := plainKeep (H90_55 h) (by decide)
private theorem H92_48 : V 92 48 193047592 (h4h73_48 x) := plainKeep (H91_48 h) (by decide)
private theorem H92_49 : V 92 49 212128782 (h4h74_49 x) := plainKeep (H91_49 h) (by decide)
private theorem H92_50 : V 92 50 236760139 (h4h76_50 x) := plainKeep (H91_50 h) (by decide)
private theorem H92_51 : V 92 51 260055827 (h4h77_51 x) := plainKeep (H91_51 h) (by decide)
private theorem H92_52 : V 92 52 285062583 (h4h77_52 x) := plainKeep (H91_52 h) (by decide)
private theorem H92_53 : V 92 53 319670158 (h4h80_53 x) := plainKeep (H91_53 h) (by decide)
private theorem H92_54 : V 92 54 349593503 (h4h82_54 x) := plainKeep (H91_54 h) (by decide)
private theorem H92_55 : V 92 55 388418762 (h4h84_55 x) := plainKeep (H91_55 h) (by decide)
private theorem H93_48 : V 93 48 193047592 (h4h73_48 x) := plainKeep (H92_48 h) (by decide)
private theorem H93_49 : V 93 49 212128782 (h4h74_49 x) := plainKeep (H92_49 h) (by decide)
private theorem H93_50 : V 93 50 236760139 (h4h76_50 x) := plainKeep (H92_50 h) (by decide)
private theorem H93_51 : V 93 51 260055827 (h4h77_51 x) := plainKeep (H92_51 h) (by decide)
private theorem H93_52 : V 93 52 285062583 (h4h77_52 x) := plainKeep (H92_52 h) (by decide)
private theorem H93_53 : V 93 53 319670158 (h4h80_53 x) := plainKeep (H92_53 h) (by decide)
private theorem H93_54 : V 93 54 349593503 (h4h82_54 x) := plainKeep (H92_54 h) (by decide)
private theorem H93_55 : V 93 55 388418762 (h4h84_55 x) := plainKeep (H92_55 h) (by decide)
private theorem H94_48 : V 94 48 193047592 (h4h73_48 x) := plainKeep (H93_48 h) (by decide)
private theorem H94_49 : V 94 49 212128782 (h4h74_49 x) := plainKeep (H93_49 h) (by decide)
private theorem H94_50 : V 94 50 236760139 (h4h76_50 x) := plainKeep (H93_50 h) (by decide)
private theorem H94_51 : V 94 51 260055827 (h4h77_51 x) := plainKeep (H93_51 h) (by decide)
private theorem H94_52 : V 94 52 285062583 (h4h77_52 x) := plainKeep (H93_52 h) (by decide)
private theorem H94_53 : V 94 53 319670158 (h4h80_53 x) := plainKeep (H93_53 h) (by decide)
private theorem H94_54 : V 94 54 349593503 (h4h82_54 x) := plainKeep (H93_54 h) (by decide)
private theorem H94_55 : V 94 55 388418762 (h4h84_55 x) := plainKeep (H93_55 h) (by decide)
private theorem H95_48 : V 95 48 193047592 (h4h73_48 x) := plainKeep (H94_48 h) (by decide)
private theorem H95_49 : V 95 49 212128782 (h4h74_49 x) := plainKeep (H94_49 h) (by decide)
private theorem H95_50 : V 95 50 236760139 (h4h76_50 x) := plainKeep (H94_50 h) (by decide)
private theorem H95_51 : V 95 51 260055827 (h4h77_51 x) := plainKeep (H94_51 h) (by decide)
private theorem H95_52 : V 95 52 285062583 (h4h77_52 x) := plainKeep (H94_52 h) (by decide)
private theorem H95_53 : V 95 53 319670158 (h4h80_53 x) := plainKeep (H94_53 h) (by decide)
private theorem H95_54 : V 95 54 349593503 (h4h82_54 x) := plainKeep (H94_54 h) (by decide)
private theorem H95_55 : V 95 55 388418762 (h4h84_55 x) := plainKeep (H94_55 h) (by decide)
private theorem H96_48 : V 96 48 193047592 (h4h73_48 x) := plainKeep (H95_48 h) (by decide)
private theorem H96_49 : V 96 49 212128782 (h4h74_49 x) := plainKeep (H95_49 h) (by decide)
private theorem H96_50 : V 96 50 236760139 (h4h76_50 x) := plainKeep (H95_50 h) (by decide)
private theorem H96_51 : V 96 51 260055827 (h4h77_51 x) := plainKeep (H95_51 h) (by decide)
private theorem H96_52 : V 96 52 285062583 (h4h77_52 x) := plainKeep (H95_52 h) (by decide)
private theorem H96_53 : V 96 53 319670158 (h4h80_53 x) := plainKeep (H95_53 h) (by decide)
private theorem H96_54 : V 96 54 349593503 (h4h82_54 x) := plainKeep (H95_54 h) (by decide)
private theorem H96_55 : V 96 55 388418762 (h4h84_55 x) := plainKeep (H95_55 h) (by decide)
private theorem H97_48 : V 97 48 193047592 (h4h73_48 x) := plainKeep (H96_48 h) (by decide)
private theorem H97_49 : V 97 49 212128782 (h4h74_49 x) := plainKeep (H96_49 h) (by decide)
private theorem H97_50 : V 97 50 236760139 (h4h76_50 x) := plainKeep (H96_50 h) (by decide)
private theorem H97_51 : V 97 51 260055827 (h4h77_51 x) := plainKeep (H96_51 h) (by decide)
private theorem H97_52 : V 97 52 285062583 (h4h77_52 x) := plainKeep (H96_52 h) (by decide)
private theorem H97_53 : V 97 53 319670158 (h4h80_53 x) := plainKeep (H96_53 h) (by decide)
private theorem H97_54 : V 97 54 349593503 (h4h82_54 x) := plainKeep (H96_54 h) (by decide)
private theorem H97_55 : V 97 55 388418762 (h4h84_55 x) := plainKeep (H96_55 h) (by decide)
private theorem H98_48 : V 98 48 193047592 (h4h73_48 x) := plainKeep (H97_48 h) (by decide)
private theorem H98_49 : V 98 49 212128782 (h4h74_49 x) := plainKeep (H97_49 h) (by decide)
private theorem H98_50 : V 98 50 236760139 (h4h76_50 x) := plainKeep (H97_50 h) (by decide)
private theorem H98_51 : V 98 51 260055827 (h4h77_51 x) := plainKeep (H97_51 h) (by decide)
private theorem H98_52 : V 98 52 285062583 (h4h77_52 x) := plainKeep (H97_52 h) (by decide)
private theorem H98_53 : V 98 53 319670158 (h4h80_53 x) := plainKeep (H97_53 h) (by decide)
private theorem H98_54 : V 98 54 349593503 (h4h82_54 x) := plainKeep (H97_54 h) (by decide)
private theorem H98_55 : V 98 55 388418762 (h4h84_55 x) := plainKeep (H97_55 h) (by decide)
private theorem H99_48 : V 99 48 193047592 (h4h73_48 x) := plainKeep (H98_48 h) (by decide)
private theorem H99_49 : V 99 49 212128782 (h4h74_49 x) := plainKeep (H98_49 h) (by decide)
private theorem H99_50 : V 99 50 236760139 (h4h76_50 x) := plainKeep (H98_50 h) (by decide)
private theorem H99_51 : V 99 51 260055827 (h4h77_51 x) := plainKeep (H98_51 h) (by decide)
private theorem H99_52 : V 99 52 285062583 (h4h77_52 x) := plainKeep (H98_52 h) (by decide)
private theorem H99_53 : V 99 53 319670158 (h4h80_53 x) := plainKeep (H98_53 h) (by decide)
private theorem H99_54 : V 99 54 349593503 (h4h82_54 x) := plainKeep (H98_54 h) (by decide)
private theorem H99_55 : V 99 55 388418762 (h4h84_55 x) := plainKeep (H98_55 h) (by decide)
private theorem H100_48 : V 100 48 193047592 (h4h73_48 x) := plainKeep (H99_48 h) (by decide)
private theorem H100_49 : V 100 49 212128782 (h4h74_49 x) := plainKeep (H99_49 h) (by decide)
private theorem H100_50 : V 100 50 236760139 (h4h76_50 x) := plainKeep (H99_50 h) (by decide)
private theorem H100_51 : V 100 51 260055827 (h4h77_51 x) := plainKeep (H99_51 h) (by decide)
private theorem H100_52 : V 100 52 285062583 (h4h77_52 x) := plainKeep (H99_52 h) (by decide)
private theorem H100_53 : V 100 53 319670158 (h4h80_53 x) := plainKeep (H99_53 h) (by decide)
private theorem H100_54 : V 100 54 349593503 (h4h82_54 x) := plainKeep (H99_54 h) (by decide)
private theorem H100_55 : V 100 55 388418762 (h4h84_55 x) := plainKeep (H99_55 h) (by decide)
private theorem H101_48 : V 101 48 193047592 (h4h73_48 x) := plainKeep (H100_48 h) (by decide)
private theorem H101_49 : V 101 49 212128782 (h4h74_49 x) := plainKeep (H100_49 h) (by decide)
private theorem H101_50 : V 101 50 236760139 (h4h76_50 x) := plainKeep (H100_50 h) (by decide)
private theorem H101_51 : V 101 51 260055827 (h4h77_51 x) := plainKeep (H100_51 h) (by decide)
private theorem H101_52 : V 101 52 285062583 (h4h77_52 x) := plainKeep (H100_52 h) (by decide)
private theorem H101_53 : V 101 53 319670158 (h4h80_53 x) := plainKeep (H100_53 h) (by decide)
private theorem H101_54 : V 101 54 349593503 (h4h82_54 x) := plainKeep (H100_54 h) (by decide)
private theorem H101_55 : V 101 55 388418762 (h4h84_55 x) := plainKeep (H100_55 h) (by decide)
private theorem H102_48 : V 102 48 193047592 (h4h73_48 x) := plainKeep (H101_48 h) (by decide)
private theorem H102_49 : V 102 49 212128782 (h4h74_49 x) := plainKeep (H101_49 h) (by decide)
private theorem H102_50 : V 102 50 236760139 (h4h76_50 x) := plainKeep (H101_50 h) (by decide)
private theorem H102_51 : V 102 51 260055827 (h4h77_51 x) := plainKeep (H101_51 h) (by decide)
private theorem H102_52 : V 102 52 285062583 (h4h77_52 x) := plainKeep (H101_52 h) (by decide)
private theorem H102_53 : V 102 53 319670158 (h4h80_53 x) := plainKeep (H101_53 h) (by decide)
private theorem H102_54 : V 102 54 349593503 (h4h82_54 x) := plainKeep (H101_54 h) (by decide)
private theorem H102_55 : V 102 55 388418762 (h4h84_55 x) := plainKeep (H101_55 h) (by decide)
private theorem H103_48 : V 103 48 193047592 (h4h73_48 x) := plainKeep (H102_48 h) (by decide)
private theorem H103_49 : V 103 49 212128782 (h4h74_49 x) := plainKeep (H102_49 h) (by decide)
private theorem H103_50 : V 103 50 236760139 (h4h76_50 x) := plainKeep (H102_50 h) (by decide)
private theorem H103_51 : V 103 51 260055827 (h4h77_51 x) := plainKeep (H102_51 h) (by decide)
private theorem H103_52 : V 103 52 285062583 (h4h77_52 x) := plainKeep (H102_52 h) (by decide)
private theorem H103_53 : V 103 53 319670158 (h4h80_53 x) := plainKeep (H102_53 h) (by decide)
private theorem H103_54 : V 103 54 349593503 (h4h82_54 x) := plainKeep (H102_54 h) (by decide)
private theorem H103_55 : V 103 55 388418762 (h4h84_55 x) := plainKeep (H102_55 h) (by decide)
private theorem H104_48 : V 104 48 193047592 (h4h73_48 x) := plainKeep (H103_48 h) (by decide)
private theorem H104_49 : V 104 49 212128782 (h4h74_49 x) := plainKeep (H103_49 h) (by decide)
private theorem H104_50 : V 104 50 236760139 (h4h76_50 x) := plainKeep (H103_50 h) (by decide)
private theorem H104_51 : V 104 51 260055827 (h4h77_51 x) := plainKeep (H103_51 h) (by decide)
private theorem H104_52 : V 104 52 285062583 (h4h77_52 x) := plainKeep (H103_52 h) (by decide)
private theorem H104_53 : V 104 53 319670158 (h4h80_53 x) := plainKeep (H103_53 h) (by decide)
private theorem H104_54 : V 104 54 349593503 (h4h82_54 x) := plainKeep (H103_54 h) (by decide)
private theorem H104_55 : V 104 55 388418762 (h4h84_55 x) := plainKeep (H103_55 h) (by decide)
private theorem H105_48 : V 105 48 193047592 (h4h73_48 x) := plainKeep (H104_48 h) (by decide)
private theorem H105_49 : V 105 49 212128782 (h4h74_49 x) := plainKeep (H104_49 h) (by decide)
private theorem H105_50 : V 105 50 236760139 (h4h76_50 x) := plainKeep (H104_50 h) (by decide)
private theorem H105_51 : V 105 51 260055827 (h4h77_51 x) := plainKeep (H104_51 h) (by decide)
private theorem H105_52 : V 105 52 285062583 (h4h77_52 x) := plainKeep (H104_52 h) (by decide)
private theorem H105_53 : V 105 53 319670158 (h4h80_53 x) := plainKeep (H104_53 h) (by decide)
private theorem H105_54 : V 105 54 349593503 (h4h82_54 x) := plainKeep (H104_54 h) (by decide)
private theorem H105_55 : V 105 55 388418762 (h4h84_55 x) := plainKeep (H104_55 h) (by decide)
private theorem H106_48 : V 106 48 193047592 (h4h73_48 x) := plainKeep (H105_48 h) (by decide)
private theorem H106_49 : V 106 49 212128782 (h4h74_49 x) := plainKeep (H105_49 h) (by decide)
private theorem H106_50 : V 106 50 236760139 (h4h76_50 x) := plainKeep (H105_50 h) (by decide)
private theorem H106_51 : V 106 51 260055827 (h4h77_51 x) := plainKeep (H105_51 h) (by decide)
private theorem H106_52 : V 106 52 285062583 (h4h77_52 x) := plainKeep (H105_52 h) (by decide)
private theorem H106_53 : V 106 53 319670158 (h4h80_53 x) := plainKeep (H105_53 h) (by decide)
private theorem H106_54 : V 106 54 349593503 (h4h82_54 x) := plainKeep (H105_54 h) (by decide)
private theorem H106_55 : V 106 55 388418762 (h4h84_55 x) := plainKeep (H105_55 h) (by decide)
private theorem H107_48 : V 107 48 193047592 (h4h73_48 x) := plainKeep (H106_48 h) (by decide)
private theorem H107_49 : V 107 49 212128782 (h4h74_49 x) := plainKeep (H106_49 h) (by decide)
private theorem H107_50 : V 107 50 236760139 (h4h76_50 x) := plainKeep (H106_50 h) (by decide)
private theorem H107_51 : V 107 51 260055827 (h4h77_51 x) := plainKeep (H106_51 h) (by decide)
private theorem H107_52 : V 107 52 285062583 (h4h77_52 x) := plainKeep (H106_52 h) (by decide)
private theorem H107_53 : V 107 53 319670158 (h4h80_53 x) := plainKeep (H106_53 h) (by decide)
private theorem H107_54 : V 107 54 349593503 (h4h82_54 x) := plainKeep (H106_54 h) (by decide)
private theorem H107_55 : V 107 55 388418762 (h4h84_55 x) := plainKeep (H106_55 h) (by decide)
private theorem H108_48 : V 108 48 193047592 (h4h73_48 x) := plainKeep (H107_48 h) (by decide)
private theorem H108_49 : V 108 49 212128782 (h4h74_49 x) := plainKeep (H107_49 h) (by decide)
private theorem H108_50 : V 108 50 236760139 (h4h76_50 x) := plainKeep (H107_50 h) (by decide)
private theorem H108_51 : V 108 51 260055827 (h4h77_51 x) := plainKeep (H107_51 h) (by decide)
private theorem H108_52 : V 108 52 285062583 (h4h77_52 x) := plainKeep (H107_52 h) (by decide)
private theorem H108_53 : V 108 53 319670158 (h4h80_53 x) := plainKeep (H107_53 h) (by decide)
private theorem H108_54 : V 108 54 349593503 (h4h82_54 x) := plainKeep (H107_54 h) (by decide)
private theorem H108_55 : V 108 55 388418762 (h4h84_55 x) := plainKeep (H107_55 h) (by decide)
private theorem H109_48 : V 109 48 193047592 (h4h73_48 x) := plainKeep (H108_48 h) (by decide)
private theorem H109_49 : V 109 49 212128782 (h4h74_49 x) := plainKeep (H108_49 h) (by decide)
private theorem H109_50 : V 109 50 236760139 (h4h76_50 x) := plainKeep (H108_50 h) (by decide)
private theorem H109_51 : V 109 51 260055827 (h4h77_51 x) := plainKeep (H108_51 h) (by decide)
private theorem H109_52 : V 109 52 285062583 (h4h77_52 x) := plainKeep (H108_52 h) (by decide)
private theorem H109_53 : V 109 53 319670158 (h4h80_53 x) := plainKeep (H108_53 h) (by decide)
private theorem H109_54 : V 109 54 349593503 (h4h82_54 x) := plainKeep (H108_54 h) (by decide)
private theorem H109_55 : V 109 55 388418762 (h4h84_55 x) := plainKeep (H108_55 h) (by decide)
private theorem H110_48 : V 110 48 193047592 (h4h73_48 x) := plainKeep (H109_48 h) (by decide)
private theorem H110_49 : V 110 49 212128782 (h4h74_49 x) := plainKeep (H109_49 h) (by decide)
private theorem H110_50 : V 110 50 236760139 (h4h76_50 x) := plainKeep (H109_50 h) (by decide)
private theorem H110_51 : V 110 51 260055827 (h4h77_51 x) := plainKeep (H109_51 h) (by decide)
private theorem H110_52 : V 110 52 285062583 (h4h77_52 x) := plainKeep (H109_52 h) (by decide)
private theorem H110_53 : V 110 53 319670158 (h4h80_53 x) := plainKeep (H109_53 h) (by decide)
private theorem H110_54 : V 110 54 349593503 (h4h82_54 x) := plainKeep (H109_54 h) (by decide)
private theorem H110_55 : V 110 55 388418762 (h4h84_55 x) := plainKeep (H109_55 h) (by decide)
private theorem H111_48 : V 111 48 193047592 (h4h73_48 x) := plainKeep (H110_48 h) (by decide)
private theorem H111_49 : V 111 49 212128782 (h4h74_49 x) := plainKeep (H110_49 h) (by decide)
private theorem H111_50 : V 111 50 236760139 (h4h76_50 x) := plainKeep (H110_50 h) (by decide)
private theorem H111_51 : V 111 51 260055827 (h4h77_51 x) := plainKeep (H110_51 h) (by decide)
private theorem H111_52 : V 111 52 285062583 (h4h77_52 x) := plainKeep (H110_52 h) (by decide)
private theorem H111_53 : V 111 53 319670158 (h4h80_53 x) := plainKeep (H110_53 h) (by decide)
private theorem H111_54 : V 111 54 349593503 (h4h82_54 x) := plainKeep (H110_54 h) (by decide)
private theorem H111_55 : V 111 55 388418762 (h4h84_55 x) := plainKeep (H110_55 h) (by decide)
private theorem H112_48 : V 112 48 193047592 (h4h73_48 x) := plainKeep (H111_48 h) (by decide)
private theorem H112_49 : V 112 49 212128782 (h4h74_49 x) := plainKeep (H111_49 h) (by decide)
private theorem H112_50 : V 112 50 236760139 (h4h76_50 x) := plainKeep (H111_50 h) (by decide)
private theorem H112_51 : V 112 51 260055827 (h4h77_51 x) := plainKeep (H111_51 h) (by decide)
private theorem H112_52 : V 112 52 285062583 (h4h77_52 x) := plainKeep (H111_52 h) (by decide)
private theorem H112_53 : V 112 53 319670158 (h4h80_53 x) := plainKeep (H111_53 h) (by decide)
private theorem H112_54 : V 112 54 349593503 (h4h82_54 x) := plainKeep (H111_54 h) (by decide)
private theorem H112_55 : V 112 55 388418762 (h4h84_55 x) := plainKeep (H111_55 h) (by decide)
private theorem H113_48 : V 113 48 193047592 (h4h73_48 x) := plainKeep (H112_48 h) (by decide)
private theorem H113_49 : V 113 49 212128782 (h4h74_49 x) := plainKeep (H112_49 h) (by decide)
private theorem H113_50 : V 113 50 236760139 (h4h76_50 x) := plainKeep (H112_50 h) (by decide)
private theorem H113_51 : V 113 51 260055827 (h4h77_51 x) := plainKeep (H112_51 h) (by decide)
private theorem H113_52 : V 113 52 285062583 (h4h77_52 x) := plainKeep (H112_52 h) (by decide)
private theorem H113_53 : V 113 53 319670158 (h4h80_53 x) := plainKeep (H112_53 h) (by decide)
private theorem H113_54 : V 113 54 349593503 (h4h82_54 x) := plainKeep (H112_54 h) (by decide)
private theorem H113_55 : V 113 55 388418762 (h4h84_55 x) := plainKeep (H112_55 h) (by decide)
private theorem H114_48 : V 114 48 193047592 (h4h73_48 x) := plainKeep (H113_48 h) (by decide)
private theorem H114_49 : V 114 49 212128782 (h4h74_49 x) := plainKeep (H113_49 h) (by decide)
private theorem H114_50 : V 114 50 236760139 (h4h76_50 x) := plainKeep (H113_50 h) (by decide)
private theorem H114_51 : V 114 51 260055827 (h4h77_51 x) := plainKeep (H113_51 h) (by decide)
private theorem H114_52 : V 114 52 285062583 (h4h77_52 x) := plainKeep (H113_52 h) (by decide)
private theorem H114_53 : V 114 53 319670158 (h4h80_53 x) := plainKeep (H113_53 h) (by decide)
private theorem H114_54 : V 114 54 349593503 (h4h82_54 x) := plainKeep (H113_54 h) (by decide)
private theorem H114_55 : V 114 55 388418762 (h4h84_55 x) := plainKeep (H113_55 h) (by decide)
private theorem H115_48 : V 115 48 193047592 (h4h73_48 x) := plainKeep (H114_48 h) (by decide)
private theorem H115_49 : V 115 49 212128782 (h4h74_49 x) := plainKeep (H114_49 h) (by decide)
private theorem H115_50 : V 115 50 236760139 (h4h76_50 x) := plainKeep (H114_50 h) (by decide)
private theorem H115_51 : V 115 51 260055827 (h4h77_51 x) := plainKeep (H114_51 h) (by decide)
private theorem H115_52 : V 115 52 285062583 (h4h77_52 x) := plainKeep (H114_52 h) (by decide)
private theorem H115_53 : V 115 53 319670158 (h4h80_53 x) := plainKeep (H114_53 h) (by decide)
private theorem H115_54 : V 115 54 349593503 (h4h82_54 x) := plainKeep (H114_54 h) (by decide)
private theorem H115_55 : V 115 55 388418762 (h4h84_55 x) := plainKeep (H114_55 h) (by decide)
private theorem H116_48 : V 116 48 193047592 (h4h73_48 x) := plainKeep (H115_48 h) (by decide)
private theorem H116_49 : V 116 49 212128782 (h4h74_49 x) := plainKeep (H115_49 h) (by decide)
private theorem H116_50 : V 116 50 236760139 (h4h76_50 x) := plainKeep (H115_50 h) (by decide)
private theorem H116_51 : V 116 51 260055827 (h4h77_51 x) := plainKeep (H115_51 h) (by decide)
private theorem H116_52 : V 116 52 285062583 (h4h77_52 x) := plainKeep (H115_52 h) (by decide)
private theorem H116_53 : V 116 53 319670158 (h4h80_53 x) := plainKeep (H115_53 h) (by decide)
private theorem H116_54 : V 116 54 349593503 (h4h82_54 x) := plainKeep (H115_54 h) (by decide)
private theorem H116_55 : V 116 55 388418762 (h4h84_55 x) := plainKeep (H115_55 h) (by decide)
private theorem H117_48 : V 117 48 193047592 (h4h73_48 x) := plainKeep (H116_48 h) (by decide)
private theorem H117_49 : V 117 49 212128782 (h4h74_49 x) := plainKeep (H116_49 h) (by decide)
private theorem H117_50 : V 117 50 236760139 (h4h76_50 x) := plainKeep (H116_50 h) (by decide)
private theorem H117_51 : V 117 51 260055827 (h4h77_51 x) := plainKeep (H116_51 h) (by decide)
private theorem H117_52 : V 117 52 285062583 (h4h77_52 x) := plainKeep (H116_52 h) (by decide)
private theorem H117_53 : V 117 53 319670158 (h4h80_53 x) := plainKeep (H116_53 h) (by decide)
private theorem H117_54 : V 117 54 349593503 (h4h82_54 x) := plainKeep (H116_54 h) (by decide)
private theorem H117_55 : V 117 55 388418762 (h4h84_55 x) := plainKeep (H116_55 h) (by decide)
private theorem H118_48 : V 118 48 193047592 (h4h73_48 x) := plainKeep (H117_48 h) (by decide)
private theorem H118_49 : V 118 49 212128782 (h4h74_49 x) := plainKeep (H117_49 h) (by decide)
private theorem H118_50 : V 118 50 236760139 (h4h76_50 x) := plainKeep (H117_50 h) (by decide)
private theorem H118_51 : V 118 51 260055827 (h4h77_51 x) := plainKeep (H117_51 h) (by decide)
private theorem H118_52 : V 118 52 285062583 (h4h77_52 x) := plainKeep (H117_52 h) (by decide)
private theorem H118_53 : V 118 53 319670158 (h4h80_53 x) := plainKeep (H117_53 h) (by decide)
private theorem H118_54 : V 118 54 349593503 (h4h82_54 x) := plainKeep (H117_54 h) (by decide)
private theorem H118_55 : V 118 55 388418762 (h4h84_55 x) := plainKeep (H117_55 h) (by decide)
private theorem H119_48 : V 119 48 193047592 (h4h73_48 x) := plainKeep (H118_48 h) (by decide)
private theorem H119_49 : V 119 49 212128782 (h4h74_49 x) := plainKeep (H118_49 h) (by decide)
private theorem H119_50 : V 119 50 236760139 (h4h76_50 x) := plainKeep (H118_50 h) (by decide)
private theorem H119_51 : V 119 51 260055827 (h4h77_51 x) := plainKeep (H118_51 h) (by decide)
private theorem H119_52 : V 119 52 285062583 (h4h77_52 x) := plainKeep (H118_52 h) (by decide)
private theorem H119_53 : V 119 53 319670158 (h4h80_53 x) := plainKeep (H118_53 h) (by decide)
private theorem H119_54 : V 119 54 349593503 (h4h82_54 x) := plainKeep (H118_54 h) (by decide)
private theorem H119_55 : V 119 55 388418762 (h4h84_55 x) := plainKeep (H118_55 h) (by decide)
private theorem H120_48 : V 120 48 193047592 (h4h73_48 x) := plainKeep (H119_48 h) (by decide)
private theorem H120_49 : V 120 49 212128782 (h4h74_49 x) := plainKeep (H119_49 h) (by decide)
private theorem H120_50 : V 120 50 236760139 (h4h76_50 x) := plainKeep (H119_50 h) (by decide)
private theorem H120_51 : V 120 51 260055827 (h4h77_51 x) := plainKeep (H119_51 h) (by decide)
private theorem H120_52 : V 120 52 285062583 (h4h77_52 x) := plainKeep (H119_52 h) (by decide)
private theorem H120_53 : V 120 53 319670158 (h4h80_53 x) := plainKeep (H119_53 h) (by decide)
private theorem H120_54 : V 120 54 349593503 (h4h82_54 x) := plainKeep (H119_54 h) (by decide)
private theorem H120_55 : V 120 55 388418762 (h4h84_55 x) := plainKeep (H119_55 h) (by decide)
private theorem H121_48 : V 121 48 193047592 (h4h73_48 x) := plainKeep (H120_48 h) (by decide)
private theorem H121_49 : V 121 49 212128782 (h4h74_49 x) := plainKeep (H120_49 h) (by decide)
private theorem H121_50 : V 121 50 236760139 (h4h76_50 x) := plainKeep (H120_50 h) (by decide)
private theorem H121_51 : V 121 51 260055827 (h4h77_51 x) := plainKeep (H120_51 h) (by decide)
private theorem H121_52 : V 121 52 285062583 (h4h77_52 x) := plainKeep (H120_52 h) (by decide)
private theorem H121_53 : V 121 53 319670158 (h4h80_53 x) := plainKeep (H120_53 h) (by decide)
private theorem H121_54 : V 121 54 349593503 (h4h82_54 x) := plainKeep (H120_54 h) (by decide)
private theorem H121_55 : V 121 55 388418762 (h4h84_55 x) := plainKeep (H120_55 h) (by decide)
private theorem H122_48 : V 122 48 193047592 (h4h73_48 x) := plainKeep (H121_48 h) (by decide)
private theorem H122_49 : V 122 49 212128782 (h4h74_49 x) := plainKeep (H121_49 h) (by decide)
private theorem H122_50 : V 122 50 236760139 (h4h76_50 x) := plainKeep (H121_50 h) (by decide)
private theorem H122_51 : V 122 51 260055827 (h4h77_51 x) := plainKeep (H121_51 h) (by decide)
private theorem H122_52 : V 122 52 285062583 (h4h77_52 x) := plainKeep (H121_52 h) (by decide)
private theorem H122_53 : V 122 53 319670158 (h4h80_53 x) := plainKeep (H121_53 h) (by decide)
private theorem H122_54 : V 122 54 349593503 (h4h82_54 x) := plainKeep (H121_54 h) (by decide)
private theorem H122_55 : V 122 55 388418762 (h4h84_55 x) := plainKeep (H121_55 h) (by decide)
private theorem H123_48 : V 123 48 193047592 (h4h73_48 x) := plainKeep (H122_48 h) (by decide)
private theorem H123_49 : V 123 49 212128782 (h4h74_49 x) := plainKeep (H122_49 h) (by decide)
private theorem H123_50 : V 123 50 236760139 (h4h76_50 x) := plainKeep (H122_50 h) (by decide)
private theorem H123_51 : V 123 51 260055827 (h4h77_51 x) := plainKeep (H122_51 h) (by decide)
private theorem H123_52 : V 123 52 285062583 (h4h77_52 x) := plainKeep (H122_52 h) (by decide)
private theorem H123_53 : V 123 53 319670158 (h4h80_53 x) := plainKeep (H122_53 h) (by decide)
private theorem H123_54 : V 123 54 349593503 (h4h82_54 x) := plainKeep (H122_54 h) (by decide)
private theorem H123_55 : V 123 55 388418762 (h4h84_55 x) := plainKeep (H122_55 h) (by decide)
private theorem H124_48 : V 124 48 193047592 (h4h73_48 x) := plainKeep (H123_48 h) (by decide)
private theorem H124_49 : V 124 49 212128782 (h4h74_49 x) := plainKeep (H123_49 h) (by decide)
private theorem H124_50 : V 124 50 236760139 (h4h76_50 x) := plainKeep (H123_50 h) (by decide)
private theorem H124_51 : V 124 51 260055827 (h4h77_51 x) := plainKeep (H123_51 h) (by decide)
private theorem H124_52 : V 124 52 285062583 (h4h77_52 x) := plainKeep (H123_52 h) (by decide)
private theorem H124_53 : V 124 53 319670158 (h4h80_53 x) := plainKeep (H123_53 h) (by decide)
private theorem H124_54 : V 124 54 349593503 (h4h82_54 x) := plainKeep (H123_54 h) (by decide)
private theorem H124_55 : V 124 55 388418762 (h4h84_55 x) := plainKeep (H123_55 h) (by decide)
private theorem H125_48 : V 125 48 193047592 (h4h73_48 x) := plainKeep (H124_48 h) (by decide)
private theorem H125_49 : V 125 49 212128782 (h4h74_49 x) := plainKeep (H124_49 h) (by decide)
private theorem H125_50 : V 125 50 236760139 (h4h76_50 x) := plainKeep (H124_50 h) (by decide)
private theorem H125_51 : V 125 51 260055827 (h4h77_51 x) := plainKeep (H124_51 h) (by decide)
private theorem H125_52 : V 125 52 285062583 (h4h77_52 x) := plainKeep (H124_52 h) (by decide)
private theorem H125_53 : V 125 53 319670158 (h4h80_53 x) := plainKeep (H124_53 h) (by decide)
private theorem H125_54 : V 125 54 349593503 (h4h82_54 x) := plainKeep (H124_54 h) (by decide)
private theorem H125_55 : V 125 55 388418762 (h4h84_55 x) := plainKeep (H124_55 h) (by decide)
private theorem H126_48 : V 126 48 193047592 (h4h73_48 x) := plainKeep (H125_48 h) (by decide)
private theorem H126_49 : V 126 49 212128782 (h4h74_49 x) := plainKeep (H125_49 h) (by decide)
private theorem H126_50 : V 126 50 236760139 (h4h76_50 x) := plainKeep (H125_50 h) (by decide)
private theorem H126_51 : V 126 51 260055827 (h4h77_51 x) := plainKeep (H125_51 h) (by decide)
private theorem H126_52 : V 126 52 285062583 (h4h77_52 x) := plainKeep (H125_52 h) (by decide)
private theorem H126_53 : V 126 53 319670158 (h4h80_53 x) := plainKeep (H125_53 h) (by decide)
private theorem H126_54 : V 126 54 349593503 (h4h82_54 x) := plainKeep (H125_54 h) (by decide)
private theorem H126_55 : V 126 55 388418762 (h4h84_55 x) := plainKeep (H125_55 h) (by decide)
private theorem H127_48 : V 127 48 193047592 (h4h73_48 x) := plainKeep (H126_48 h) (by decide)
private theorem H127_49 : V 127 49 212128782 (h4h74_49 x) := plainKeep (H126_49 h) (by decide)
private theorem H127_50 : V 127 50 236760139 (h4h76_50 x) := plainKeep (H126_50 h) (by decide)
private theorem H127_51 : V 127 51 260055827 (h4h77_51 x) := plainKeep (H126_51 h) (by decide)
private theorem H127_52 : V 127 52 285062583 (h4h77_52 x) := plainKeep (H126_52 h) (by decide)
private theorem H127_53 : V 127 53 319670158 (h4h80_53 x) := plainKeep (H126_53 h) (by decide)
private theorem H127_54 : V 127 54 349593503 (h4h82_54 x) := plainKeep (H126_54 h) (by decide)
private theorem H127_55 : V 127 55 388418762 (h4h84_55 x) := plainKeep (H126_55 h) (by decide)
private theorem H128_48 : V 128 48 193047592 (h4h73_48 x) := plainKeep (H127_48 h) (by decide)
private theorem H128_49 : V 128 49 212128782 (h4h74_49 x) := plainKeep (H127_49 h) (by decide)
private theorem H128_50 : V 128 50 236760139 (h4h76_50 x) := plainKeep (H127_50 h) (by decide)
private theorem H128_51 : V 128 51 260055827 (h4h77_51 x) := plainKeep (H127_51 h) (by decide)
private theorem H128_52 : V 128 52 285062583 (h4h77_52 x) := plainKeep (H127_52 h) (by decide)
private theorem H128_53 : V 128 53 319670158 (h4h80_53 x) := plainKeep (H127_53 h) (by decide)
private theorem H128_54 : V 128 54 349593503 (h4h82_54 x) := plainKeep (H127_54 h) (by decide)
private theorem H128_55 : V 128 55 388418762 (h4h84_55 x) := plainKeep (H127_55 h) (by decide)
private theorem H129_48 : V 129 48 193047592 (h4h73_48 x) := plainKeep (H128_48 h) (by decide)
private theorem H129_49 : V 129 49 212128782 (h4h74_49 x) := plainKeep (H128_49 h) (by decide)
private theorem H129_50 : V 129 50 236760139 (h4h76_50 x) := plainKeep (H128_50 h) (by decide)
private theorem H129_51 : V 129 51 260055827 (h4h77_51 x) := plainKeep (H128_51 h) (by decide)
private theorem H129_52 : V 129 52 285062583 (h4h77_52 x) := plainKeep (H128_52 h) (by decide)
private theorem H129_53 : V 129 53 319670158 (h4h80_53 x) := plainKeep (H128_53 h) (by decide)
private theorem H129_54 : V 129 54 349593503 (h4h82_54 x) := plainKeep (H128_54 h) (by decide)
private theorem H129_55 : V 129 55 388418762 (h4h84_55 x) := plainKeep (H128_55 h) (by decide)
private theorem H130_48 : V 130 48 193047592 (h4h73_48 x) := plainKeep (H129_48 h) (by decide)
private theorem H130_49 : V 130 49 212128782 (h4h74_49 x) := plainKeep (H129_49 h) (by decide)
private theorem H130_50 : V 130 50 236760139 (h4h76_50 x) := plainKeep (H129_50 h) (by decide)
private theorem H130_51 : V 130 51 260055827 (h4h77_51 x) := plainKeep (H129_51 h) (by decide)
private theorem H130_52 : V 130 52 285062583 (h4h77_52 x) := plainKeep (H129_52 h) (by decide)
private theorem H130_53 : V 130 53 319670158 (h4h80_53 x) := plainKeep (H129_53 h) (by decide)
private theorem H130_54 : V 130 54 349593503 (h4h82_54 x) := plainKeep (H129_54 h) (by decide)
private theorem H130_55 : V 130 55 388418762 (h4h84_55 x) := plainKeep (H129_55 h) (by decide)
private theorem H131_48 : V 131 48 193047592 (h4h73_48 x) := plainKeep (H130_48 h) (by decide)
private theorem H131_49 : V 131 49 212128782 (h4h74_49 x) := plainKeep (H130_49 h) (by decide)
private theorem H131_50 : V 131 50 236760139 (h4h76_50 x) := plainKeep (H130_50 h) (by decide)
private theorem H131_51 : V 131 51 260055827 (h4h77_51 x) := plainKeep (H130_51 h) (by decide)
private theorem H131_52 : V 131 52 285062583 (h4h77_52 x) := plainKeep (H130_52 h) (by decide)
private theorem H131_53 : V 131 53 319670158 (h4h80_53 x) := plainKeep (H130_53 h) (by decide)
private theorem H131_54 : V 131 54 349593503 (h4h82_54 x) := plainKeep (H130_54 h) (by decide)
private theorem H131_55 : V 131 55 388418762 (h4h84_55 x) := plainKeep (H130_55 h) (by decide)
private theorem H132_48 : V 132 48 193047592 (h4h73_48 x) := plainKeep (H131_48 h) (by decide)
private theorem H132_49 : V 132 49 212128782 (h4h74_49 x) := plainKeep (H131_49 h) (by decide)
private theorem H132_50 : V 132 50 236760139 (h4h76_50 x) := plainKeep (H131_50 h) (by decide)
private theorem H132_51 : V 132 51 260055827 (h4h77_51 x) := plainKeep (H131_51 h) (by decide)
private theorem H132_52 : V 132 52 285062583 (h4h77_52 x) := plainKeep (H131_52 h) (by decide)
private theorem H132_53 : V 132 53 319670158 (h4h80_53 x) := plainKeep (H131_53 h) (by decide)
private theorem H132_54 : V 132 54 349593503 (h4h82_54 x) := plainKeep (H131_54 h) (by decide)
private theorem H132_55 : V 132 55 388418762 (h4h84_55 x) := plainKeep (H131_55 h) (by decide)
end

end FourthH4
namespace FourthH4
open Finset
private theorem h4force_eq {α : Type} (v : ℕ) (f : ℕ → α) : h4ForceNat v f = f v := by
  cases v <;> rfl

private theorem h4sum_eq (f : ℕ → ℕ) (is : List ℕ) (acc : ℕ) :
    h4Sum f is acc = acc+(is.map f).sum := by
  induction is generalizing acc with
  | nil => simp [h4Sum]
  | cons i is ih => simp [h4Sum,h4force_eq,ih,Nat.add_assoc]

private theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

theorem h4pop_spec (n x : ℕ) (h : n ≤ 1417710524) :
    ((range n).filter (fun q => x.testBit q = false)).card = h4Pop n x := by
  rw [← missing_count x n ((n+31)/32) (by omega) (by omega)]
  simp [h4Pop,h4force_eq,h4sum_eq,list_sum_range,FourthPop.fastCount,FourthPop.fastMask,missing]

end FourthH4
namespace CompactH4Tail
namespace TailWeightTables
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end TailWeightTables
namespace TailWeightTables
open Finset

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end TailWeightTables
namespace TailWeightTables.DAG
open Finset

structure Band where
  n : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def empty : Band := ⟨0,0,1,0⟩

def Good (w : ℕ → ℕ) (b : Band) : Prop :=
  ∀ q, b.lo ≤ q → q ≤ b.hi → Reach w (range b.n) b.k q

theorem empty_good (w : ℕ → ℕ) : Good w empty := by
  intro q lhs rhs
  change 1 ≤ q at lhs
  change q ≤ 0 at rhs
  omega

def move (w : ℕ → ℕ) (b : Band) (n : ℕ) : Band :=
  if b.n < n then ⟨n,b.k+1,b.lo+w (n-1),b.hi+w (n-1)⟩ else empty

theorem move_good {w : ℕ → ℕ} {b : Band} (h : Good w b) (n : ℕ) : Good w (move w b n) := by
  unfold move
  split
  · rename_i ht
    intro q hq htop
    change b.lo+w (n-1) ≤ q at hq
    change q ≤ b.hi+w (n-1) at htop
    change Reach w (range n) (b.k+1) q
    obtain ⟨s,sub,card,sum⟩ := h (q-w (n-1)) (by omega) (by omega)
    have no : n-1 ∉ s := fun hp => by have := Finset.mem_range.mp (sub hp); omega
    refine ⟨insert (n-1) s, ?_, by rw [Finset.card_insert_of_notMem no,card], ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with eq | old
      · exact Finset.mem_range.mpr (by omega)
      · apply Finset.mem_range.mpr
        have := Finset.mem_range.mp (sub old)
        omega
    · rw [Finset.sum_insert no,sum]; omega
  · exact empty_good w

def flip (w : ℕ → ℕ) (b : Band) : Band :=
  let total := ∑ i ∈ range b.n, w i
  if b.lo ≤ b.hi ∧ b.hi ≤ total then ⟨b.n,b.n-b.k,total-b.hi,total-b.lo⟩ else empty

theorem flip_good {w : ℕ → ℕ} {b : Band} (h : Good w b) : Good w (flip w b) := by
  dsimp only [flip]
  split
  · rename_i ok
    intro q hq htop
    let total := ∑ i ∈ range b.n, w i
    change total-b.hi ≤ q at hq
    change q ≤ total-b.lo at htop
    change b.lo ≤ b.hi ∧ b.hi ≤ total at ok
    obtain ⟨s,sub,card,wt⟩ := h (total-q) (by omega) (by omega)
    have hs := Finset.sum_sdiff (f := w) sub
    change (∑ i ∈ range b.n \ s, w i) + (∑ i ∈ s, w i) = total at hs
    refine ⟨range b.n \ s, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub,Finset.card_range,card]
    · omega
  · exact empty_good w
theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

end TailWeightTables.DAG
namespace TailWeightTables.DAG
open Finset

structure Window where
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def leafBands : ℕ → List (List Window) → List Band
  | _, [] => []
  | n, group::tail => group.map (fun v => ⟨n,v.k,v.lo,v.hi⟩) ++ leafBands (n+1) tail

end TailWeightTables.DAG
namespace TailWeightTables.DAG
open Finset

abbrev Segment := ℕ × ℕ

def intervalCheck : List Segment → ℕ → ℕ → Bool
  | [], lo, hi => decide (hi < lo)
  | (a,b)::tail, lo, hi => decide (hi<lo) || (decide (a≤lo) && intervalCheck tail (max lo (b+1)) hi)

theorem intervalCheck_sound {F : ℕ → Prop} {segments : List Segment}
    (ok : ∀ I ∈ segments, ∀ q, I.1 ≤ q → q ≤ I.2 → F q) {lo hi : ℕ}
    (check : intervalCheck segments lo hi = true) : ∀ q, lo ≤ q → q ≤ hi → F q := by
  intro q left right
  induction segments generalizing lo with
  | nil => simp [intervalCheck] at check; omega
  | cons s tail ih =>
    obtain ⟨a,b⟩ := s
    have good : ¬ hi < lo := by omega
    simp only [intervalCheck,decide_eq_false good,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at check
    by_cases inside : q ≤ b
    · exact ok (a,b) List.mem_cons_self q (check.1.trans left) inside
    · apply ih (fun I hI => ok I (List.mem_cons_of_mem _ hI)) check.2
      omega

end TailWeightTables.DAG
namespace Tail
open Finset TailWeightTables TailWeightTables.DAG
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240

def seedGroups : List (List Window) := List.replicate 57 [] ++ [[⟨11,111900894,132000894⟩],[⟨11,122423112,142523112⟩],[⟨11,133857533,153957533⟩],[⟨11,151788318,171888318⟩],[⟨11,166135927,186235927⟩],[⟨11,182831593,202931593⟩],[⟨11,199900000,220000000⟩,⟨10,165292425,185392425⟩],[⟨10,185384133,205484133⟩,⟨9,146558874,166658874⟩]]

def seed (i : ℕ) := ((leafBands 0 seedGroups)[i]?).getD empty

def band (i : ℕ) : Band := ([⟨57,46,157569653,177669653⟩,⟨58,47,173773468,193873468⟩,⟨59,48,193047592,213147592⟩,⟨60,49,212128782,232228782⟩,⟨61,50,236760139,256860139⟩,⟨62,51,260055827,280155827⟩,⟨63,52,285062583,305162583⟩,⟨63,53,319670158,339770158⟩,⟨64,54,349593503,369693503⟩,⟨64,55,388418762,408518762⟩] : List Band)[i]?.getD empty

inductive Route where
  | stay | one (n : ℕ) | two (n m : ℕ)

def routeBand (j : ℕ) : Route → Band
  | .stay => band (j+2)
  | .one n => move weight (band (j+1)) n
  | .two n m => move weight (move weight (band j) n) m

def routes : List (List Route) := [
[.stay,.one 61,.two 59 63,.two 61 65,.two 58 72,.two 60 74,.two 67 73,.two 70 74,.two 67 78,.two 62 84,.two 59 88,.two 66 86,.two 76 83,.two 65 90,.two 77 87,.two 72 91,.two 73 92,.two 84 88,.two 76 94,.two 74 96,.two 83 93,.two 73 97,.two 82 96,.two 89 93,.two 69 101,.two 59 104,.two 86 97,.two 78 101,.two 69 105,.one 109,.two 71 107,.two 76 106,.two 84 104,.two 74 109,.two 93 101,.two 94 102,.two 79 111,.two 64 114,.two 93 105,.one 117,.two 83 112,.two 78 114,.two 68 118,.two 89 112,.two 84 115,.two 68 119,.two 85 116,.two 75 119,.two 87 117,.two 93 115,.two 92 116,.two 72 122,.two 102 111,.two 89 119,.two 80 122,.two 99 114,.two 107 109,.two 60 125,.two 108 110,.two 70 125,.two 74 125,.two 102 117,.two 106 114],
[.stay,.one 61,.two 60 62,.two 63 65,.two 62 70,.two 62 74,.two 69 72,.two 59 80,.two 64 80,.two 69 80,.two 72 81,.two 65 88,.two 73 85,.two 79 83,.two 69 91,.two 68 93,.two 84 85,.two 78 91,.two 87 88,.two 78 94,.two 84 92,.two 73 97,.two 82 96,.two 89 93,.two 69 101,.two 59 104,.two 86 97,.two 78 101,.one 108,.two 73 105,.two 86 101,.two 76 106,.two 84 104,.two 74 109,.two 93 101,.one 113,.two 79 111,.two 64 114,.two 93 105,.two 88 110,.two 83 112,.two 78 114,.two 68 118,.two 89 112,.two 84 115,.two 68 119,.two 85 116,.two 75 119,.two 87 117,.two 93 115,.two 92 116,.two 72 122,.two 102 111,.two 89 119,.two 80 122,.two 99 114,.one 125,.two 81 123,.two 108 110,.two 70 125,.two 74 125,.two 102 117],
[.stay,.one 63,.two 61 63,.two 61 67,.two 62 71,.two 60 75,.two 68 74,.one 83,.two 61 83,.two 68 82,.two 74 80,.two 73 84,.two 71 88,.one 94,.two 66 92,.two 81 87,.two 84 86,.two 68 96,.two 77 94,.two 85 90,.two 84 93,.one 101,.two 61 101,.two 86 95,.two 90 94,.two 61 104,.two 77 101,.two 60 106,.two 79 103,.two 69 107,.two 77 105,.two 62 111,.two 90 101,.two 82 106,.two 64 112,.two 96 100,.two 81 110,.two 62 115,.two 72 113,.two 91 108,.two 63 117,.two 67 117,.two 98 104,.two 78 116,.two 64 119,.two 69 119,.two 60 121,.two 76 119,.two 70 121,.two 101 108,.two 100 110,.two 96 115,.two 99 112,.two 105 108,.two 104 110,.two 68 124,.two 79 123,.two 75 124,.two 100 116,.two 101 116,.two 100 118],
[.stay,.one 63,.one 67,.one 71,.two 66 68,.two 69 70,.two 69 74,.two 65 79,.two 66 80,.two 69 82,.one 89,.two 75 83,.two 68 89,.two 67 91,.two 73 90,.two 82 86,.two 78 90,.two 70 95,.two 83 91,.two 86 90,.two 79 96,.two 73 98,.two 61 102,.two 62 103,.two 91 94,.two 90 95,.two 86 98,.two 72 104,.two 85 100,.two 89 99,.two 75 106,.two 92 99,.two 70 110,.two 61 112,.two 76 111,.one 114,.two 74 112,.two 97 100,.two 87 110,.two 82 112,.two 98 103,.two 91 111,.two 80 115,.two 85 114,.two 100 104,.two 81 117,.two 101 105,.two 68 121,.two 62 122,.two 104 105,.two 82 120,.two 101 111,.two 67 123,.two 97 115,.two 96 118,.two 105 111,.two 102 113,.two 103 113,.two 90 122,.two 88 123],
[.stay,.one 63,.one 67,.two 62 68,.two 65 69,.two 67 71,.two 70 72,.two 72 74,.two 62 83,.two 73 79,.two 63 88,.two 67 88,.two 66 89,.two 76 87,.two 79 86,.two 71 92,.two 77 91,.two 80 90,.two 72 96,.two 88 89,.two 71 97,.two 88 92,.two 90 91,.two 74 99,.two 65 103,.two 77 100,.two 62 105,.two 79 102,.two 64 107,.two 69 107,.two 77 105,.two 62 111,.two 90 101,.two 82 106,.two 64 112,.two 96 100,.two 81 110,.two 62 115,.two 72 113,.one 117,.two 77 114,.two 86 112,.two 94 109,.two 78 116,.two 64 119,.two 69 119,.two 81 118,.two 92 113,.two 101 107,.two 64 122,.two 95 114,.two 104 107,.two 76 122,.two 98 113,.two 81 122,.two 67 124,.two 78 123,.two 108 109,.two 66 125],
[.stay,.one 65,.two 63 65,.two 65 67,.two 65 71,.two 68 73,.two 63 79,.two 67 79,.two 74 77,.two 75 78,.two 65 88,.two 73 85,.two 79 83,.two 69 91,.two 68 93,.two 84 85,.two 78 91,.two 87 88,.two 78 94,.two 84 92,.two 73 97,.two 82 96,.two 89 93,.two 69 101,.two 92 93,.two 86 97,.two 78 101,.two 69 105,.two 66 107,.two 93 97,.two 78 105,.two 89 102,.two 77 108,.two 73 111,.two 66 112,.two 78 111,.two 82 110,.two 91 106,.two 72 114,.two 66 116,.two 76 115,.two 67 118,.two 81 115,.two 99 104,.two 96 110,.two 66 120,.two 88 116,.one 122,.two 88 118,.two 99 111,.two 102 109,.two 80 121,.two 96 116,.two 90 119,.two 96 118,.two 105 111,.two 102 113],
[.stay,.one 64,.one 69,.two 65 69,.two 67 71,.two 70 72,.two 72 74,.two 65 81,.two 75 77,.two 74 80,.two 73 84,.two 71 88,.two 80 82,.two 70 91,.two 74 91,.two 84 86,.two 68 96,.two 77 94,.two 85 90,.two 84 93,.two 80 96,.two 77 97,.two 85 96,.two 70 101,.two 74 101,.two 73 103,.two 78 102,.two 94 96,.two 77 104,.two 92 98,.two 76 107,.two 90 101,.two 82 106,.two 64 112,.two 96 100,.two 81 110,.two 85 109,.two 72 113,.two 91 108,.two 96 105,.two 77 115,.two 71 117,.two 78 116,.two 64 119,.two 69 119,.two 81 118,.two 92 113,.two 101 107,.two 64 122,.two 95 114,.two 104 107,.two 76 122,.two 98 113,.two 81 122,.two 67 124],
[.stay,.one 65,.two 64 65,.two 65 69,.two 67 71,.two 70 72,.two 72 74,.two 65 81,.two 75 77,.two 74 80,.two 73 84,.two 71 88,.two 80 82,.two 70 91,.two 74 91,.two 84 86,.two 68 96,.two 77 94,.two 85 90,.two 84 93,.two 80 96,.two 77 97,.two 85 96,.two 70 101,.two 74 101,.two 73 103,.two 78 102,.two 94 96,.two 77 104,.two 92 98,.two 76 107,.two 90 101,.two 82 106,.two 64 112,.two 96 100,.two 81 110,.two 85 109,.two 72 113,.two 91 108,.two 96 105,.two 77 115,.two 71 117,.two 78 116,.one 120,.two 64 120,.two 97 109,.two 73 120,.two 98 111,.two 78 120,.two 77 121,.two 86 119,.two 93 118,.two 70 123]]

def segments (j : ℕ) := ((routes[j]?).getD []).map (routeBand j)

def cutoff (j : ℕ) := (band (j+2)).lo

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem reach_from_seeds
    (base : ∀ i : Fin 10, Good weight (seed i))
    (j q : ℕ) (hj : j ≤ 7) (hlo : cutoff j ≤ q) (hhi : q ≤ 1417710523) :
    Reach weight (range 132) (48+j) q := by
  have flips : ∀ i : Fin 10, band i = flip weight (seed i) := by decide +kernel
  have hb (i : ℕ) (hi : i < 10) : Good weight (band i) := by
    rw [flips ⟨i,hi⟩]
    exact flip_good (base ⟨i,hi⟩)
  have sound (b : Band) (hi : b ∈ segments j) : Good weight b := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hi
    cases d with
    | stay => exact hb _ (by omega)
    | one i => exact move_good (hb _ (by omega)) i
    | two i l => exact move_good (move_good (hb j (by omega)) i) l
  have verified : ∀ i : Fin 8, (segments i).all
      (fun b => decide (b.n ≤ 132 ∧ b.k = 48+i.val)) = true ∧
      intervalCheck ((segments i).map (fun b => (b.lo,b.hi))) (cutoff i) 1417710523 = true := by
    decide +kernel
  have checks := verified ⟨j,by omega⟩
  apply intervalCheck_sound (F := fun v => Reach weight (range 132) (48+j) v)
    (segments := (segments j).map (fun b => (b.lo,b.hi))) _ checks.2 q hlo hhi
  rintro I hI v va vb
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hI
  have shape := of_decide_eq_true ((List.all_eq_true.mp checks.1) b mem)
  change b.n ≤ 132 ∧ b.k = 48+j at shape
  simpa only [shape.2] using on_larger_prefix shape.1 (sound b mem v va vb)

end Tail
end CompactH4Tail

namespace CompactH4Tail.Tail
open Finset TailWeightTables TailWeightTables.DAG

private structure Packed (n k o : ℕ) where
  bits : ℕ
  sound : ∀ q, bits.testBit q → Reach weight (range n) k (o+q)

private def unit (n : ℕ) : Packed n 0 0 := ⟨1,by
  intro q h
  simpa only [Nat.zero_add] using (empty_card.mpr
    (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) : Reach weight (range n) 0 q)⟩
private def void (n k : ℕ) : Packed n k 0 := ⟨0,by simp⟩

private def cut (width v : ℕ) := if width=0 then v else v &&& ((1 <<< width)-1)
private theorem fromCut {width v q : ℕ} (h : (cut width v).testBit q) : v.testBit q := by
  unfold cut at h
  split at h
  · exact h
  · simp only [Nat.testBit_land, Bool.and_eq_true] at h
    exact h.1

private def align (v src dst : ℕ) :=
  if src ≤ dst then v >>> (dst-src) else v <<< (src-dst)

private theorem align_bit {v src dst q : ℕ} (h : (align v src dst).testBit q) :
    ∃ i, v.testBit i ∧ src+i = dst+q := by
  unfold align at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨_,h,by omega⟩
  · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_,h.2,by omega⟩

private def next {n k oa ob : ℕ} (a : Packed n (k+1) oa) (b : Packed n k ob)
    (o width : ℕ) : Packed (n+1) (k+1) o where
  bits := cut width (align a.bits oa o ||| align b.bits (ob+weight n) o)
  sound q raw := by
    have h := fromCut raw
    rw [Finset.range_add_one,reach_step (by simp)]
    simp only [Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i,hit,eq⟩ := align_bit h
      exact Or.inl (eq ▸ a.sound i hit)
    · obtain ⟨i,hit,eq⟩ := align_bit h
      refine Or.inr ⟨by omega,?_⟩
      have id : o+q-weight n = ob+i := by omega
      rw [id]
      exact b.sound i hit

private def freeze {n k o : ℕ} (v : Packed n k o) (x : ℕ) (eq : v.bits=x) :
    Packed n k o := ⟨x,eq ▸ v.sound⟩

private theorem allBits {n k o : ℕ} (p : Packed n k o) (lo hi : ℕ) (hb : o ≤ lo)
    (ok : fullMask p.bits (lo-o) (hi-o) = true) : Good weight ⟨n,k,lo,hi⟩ := by
  intro q hq hhi
  change lo ≤ q at hq
  change q ≤ hi at hhi
  have h := p.sound (q-o) (fullMask_sound ok _ (by omega) (by omega))
  have eq : o+(q-o)=q := by omega
  rwa [eq] at h

private def s1_1 := next (void 0 1) (unit 0) 10 0
private def s2_1 := next s1_1 (unit 1) 10 0
private def s2_2 := next (void 1 2) s1_1 71 0
private def s3_1 := next s2_1 (unit 2) 10 0
private def s3_2 := next s2_2 s2_1 71 0
private def s3_3 := next (void 2 3) s2_2 190 0
private def s4_1 := next s3_1 (unit 3) 10 0
private def s4_2 := next s3_2 s3_1 71 0
private def s4_3 := next s3_3 s3_2 190 0
private def s4_4 := next (void 3 4) s3_3 538 0
private def s5_1 := next s4_1 (unit 4) 10 0
private def s5_2 := next s4_2 s4_1 71 0
private def s5_3 := next s4_3 s4_2 190 0
private def s5_4 := next s4_4 s4_3 538 0
private def s5_5 := next (void 4 5) s4_4 1081 0
private def s6_1 := next s5_1 (unit 5) 10 0
private def s6_2 := next s5_2 s5_1 71 0
private def s6_3 := next s5_3 s5_2 190 0
private def s6_4 := next s5_4 s5_3 538 0
private def s6_5 := next s5_5 s5_4 1081 0
private def s6_6 := next (void 5 6) s5_5 2247 0
private def s7_1 := next s6_1 (unit 6) 10 0
private def s7_2 := next s6_2 s6_1 71 0
private def s7_3 := next s6_3 s6_2 190 0
private def s7_4 := next s6_4 s6_3 538 0
private def s7_5 := next s6_5 s6_4 1081 0
private def s7_6 := next s6_6 s6_5 2247 0
private def s8_1 := next s7_1 (unit 7) 10 0
private def s8_2 := next s7_2 s7_1 71 0
private def s8_3 := next s7_3 s7_2 190 0
private def s8_4 := next s7_4 s7_3 538 0
private def s8_5 := next s7_5 s7_4 1081 0
private def s8_6 := next s7_6 s7_5 2247 0
private def s9_1 := next s8_1 (unit 8) 10 0
private def s9_2 := next s8_2 s8_1 71 0
private def s9_3 := next s8_3 s8_2 190 0
private def s9_4 := next s8_4 s8_3 538 0
private def s9_5 := next s8_5 s8_4 1081 0
private def s9_6 := next s8_6 s8_5 2247 0
private def s10_1 := next s9_1 (unit 9) 10 0
private def s10_2 := next s9_2 s9_1 71 0
private def s10_3 := next s9_3 s9_2 190 0
private def s10_4 := next s9_4 s9_3 538 0
private def s10_5 := next s9_5 s9_4 1081 0
private def s10_6 := next s9_6 s9_5 2247 0
private def s11_1 := next s10_1 (unit 10) 10 0
private def s11_2 := next s10_2 s10_1 71 0
private def s11_3 := next s10_3 s10_2 190 0
private def s11_4 := next s10_4 s10_3 538 0
private def s11_5 := next s10_5 s10_4 1081 0
private def s11_6 := next s10_6 s10_5 2247 0
private def s12_1 := next s11_1 (unit 11) 10 0
private def s12_2 := next s11_2 s11_1 71 0
private def s12_3 := next s11_3 s11_2 190 0
private def s12_4 := next s11_4 s11_3 538 0
private def s12_5 := next s11_5 s11_4 1081 0
private def s12_6 := next s11_6 s11_5 2247 0
private def s13_1 := next s12_1 (unit 12) 10 0
private def s13_2 := next s12_2 s12_1 71 0
private def s13_3 := next s12_3 s12_2 190 0
private def s13_4 := next s12_4 s12_3 538 0
private def s13_5 := next s12_5 s12_4 1081 0
private def s13_6 := next s12_6 s12_5 2247 0
private def s14_1 := next s13_1 (unit 13) 10 0
private def s14_2 := next s13_2 s13_1 71 0
private def s14_3 := next s13_3 s13_2 190 0
private def s14_4 := next s13_4 s13_3 538 0
private def s14_5 := next s13_5 s13_4 1081 0
private def s14_6 := next s13_6 s13_5 2247 0
private def s15_1 := next s14_1 (unit 14) 10 0
private def s15_2 := next s14_2 s14_1 71 0
private def s15_3 := next s14_3 s14_2 190 0
private def s15_4 := next s14_4 s14_3 538 0
private def s15_5 := next s14_5 s14_4 1081 0
private def s15_6 := next s14_6 s14_5 2247 0
private def s16_1 := next s15_1 (unit 15) 10 0
private def s16_2 := next s15_2 s15_1 71 0
private def s16_3 := next s15_3 s15_2 190 0
private def s16_4 := next s15_4 s15_3 538 0
private def s16_5 := next s15_5 s15_4 1081 0
private def s16_6 := next s15_6 s15_5 2247 0
private def s17_1 := next s16_1 (unit 16) 10 0
private def s17_2 := next s16_2 s16_1 71 0
private def s17_3 := next s16_3 s16_2 190 0
private def s17_4 := next s16_4 s16_3 538 0
private def s17_5 := next s16_5 s16_4 1081 0
private def s17_6 := next s16_6 s16_5 2247 0
private def s18_1 := next s17_1 (unit 17) 10 0
private def s18_2 := next s17_2 s17_1 71 0
private def s18_3 := next s17_3 s17_2 190 0
private def s18_4 := next s17_4 s17_3 538 0
private def s18_5 := next s17_5 s17_4 1081 0
private def s18_6 := next s17_6 s17_5 2247 0
private def s19_1 := next s18_1 (unit 18) 10 0
private def s19_2 := next s18_2 s18_1 71 0
private def s19_3 := next s18_3 s18_2 190 0
private def s19_4 := next s18_4 s18_3 538 0
private def s19_5 := next s18_5 s18_4 1081 0
private def s19_6 := next s18_6 s18_5 2247 0
private def s20_1 := next s19_1 (unit 19) 10 0
private def s20_2 := next s19_2 s19_1 71 0
private def s20_3 := next s19_3 s19_2 190 0
private def s20_4 := next s19_4 s19_3 538 0
private def s20_5 := next s19_5 s19_4 1081 0
private def s20_6 := next s19_6 s19_5 2247 0
private def s21_1 := next s20_1 (unit 20) 10 0
private def s21_2 := next s20_2 s20_1 71 0
private def s21_3 := next s20_3 s20_2 190 0
private def s21_4 := next s20_4 s20_3 538 0
private def s21_5 := next s20_5 s20_4 1081 0
private def s21_6 := next s20_6 s20_5 2247 0
private def raws22_1 := next s21_1 (unit 21) 10 0
private def bitss22_1 : ℕ := eval% raws22_1.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s22_1 := freeze raws22_1 bitss22_1 (by decide +kernel)
private def raws22_2 := next s21_2 s21_1 71 0
private def bitss22_2 : ℕ := eval% raws22_2.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s22_2 := freeze raws22_2 bitss22_2 (by decide +kernel)
private def raws22_3 := next s21_3 s21_2 190 0
private def bitss22_3 : ℕ := eval% raws22_3.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s22_3 := freeze raws22_3 bitss22_3 (by decide +kernel)
private def raws22_4 := next s21_4 s21_3 538 0
private def bitss22_4 : ℕ := eval% raws22_4.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s22_4 := freeze raws22_4 bitss22_4 (by decide +kernel)
private def raws22_5 := next s21_5 s21_4 1081 0
private def bitss22_5 : ℕ := eval% raws22_5.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s22_5 := freeze raws22_5 bitss22_5 (by decide +kernel)
private def raws22_6 := next s21_6 s21_5 2247 0
private def bitss22_6 : ℕ := eval% raws22_6.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s22_6 := freeze raws22_6 bitss22_6 (by decide +kernel)
private def s23_1 := next s22_1 (unit 22) 10 0
private def s23_2 := next s22_2 s22_1 71 0
private def s23_3 := next s22_3 s22_2 190 0
private def s23_4 := next s22_4 s22_3 538 0
private def s23_5 := next s22_5 s22_4 1081 0
private def s23_6 := next s22_6 s22_5 2247 0
private def s24_1 := next s23_1 (unit 23) 10 0
private def s24_2 := next s23_2 s23_1 71 0
private def s24_3 := next s23_3 s23_2 190 0
private def s24_4 := next s23_4 s23_3 538 0
private def s24_5 := next s23_5 s23_4 1081 0
private def s24_6 := next s23_6 s23_5 2247 0
private def s25_1 := next s24_1 (unit 24) 10 0
private def s25_2 := next s24_2 s24_1 71 0
private def s25_3 := next s24_3 s24_2 190 0
private def s25_4 := next s24_4 s24_3 538 0
private def s25_5 := next s24_5 s24_4 1081 0
private def s25_6 := next s24_6 s24_5 2247 0
private def s26_1 := next s25_1 (unit 25) 10 0
private def s26_2 := next s25_2 s25_1 71 0
private def s26_3 := next s25_3 s25_2 190 0
private def s26_4 := next s25_4 s25_3 538 0
private def s26_5 := next s25_5 s25_4 1081 0
private def s26_6 := next s25_6 s25_5 2247 0
private def s27_1 := next s26_1 (unit 26) 10 0
private def s27_2 := next s26_2 s26_1 71 0
private def s27_3 := next s26_3 s26_2 190 0
private def s27_4 := next s26_4 s26_3 538 0
private def s27_5 := next s26_5 s26_4 1081 0
private def s27_6 := next s26_6 s26_5 2247 0
private def s28_1 := next s27_1 (unit 27) 10 0
private def s28_2 := next s27_2 s27_1 71 0
private def s28_3 := next s27_3 s27_2 190 0
private def s28_4 := next s27_4 s27_3 538 0
private def s28_5 := next s27_5 s27_4 1081 0
private def s28_6 := next s27_6 s27_5 2247 0
private def s29_1 := next s28_1 (unit 28) 10 0
private def s29_2 := next s28_2 s28_1 71 0
private def s29_3 := next s28_3 s28_2 190 0
private def s29_4 := next s28_4 s28_3 538 0
private def s29_5 := next s28_5 s28_4 1081 0
private def s29_6 := next s28_6 s28_5 2247 0
private def s30_1 := next s29_1 (unit 29) 10 0
private def s30_2 := next s29_2 s29_1 71 0
private def s30_3 := next s29_3 s29_2 190 0
private def s30_4 := next s29_4 s29_3 538 0
private def s30_5 := next s29_5 s29_4 1081 0
private def s30_6 := next s29_6 s29_5 2247 0
private def s31_1 := next s30_1 (unit 30) 10 0
private def s31_2 := next s30_2 s30_1 71 0
private def s31_3 := next s30_3 s30_2 190 0
private def s31_4 := next s30_4 s30_3 538 0
private def s31_5 := next s30_5 s30_4 1081 0
private def s31_6 := next s30_6 s30_5 2247 0
private def s32_1 := next s31_1 (unit 31) 10 0
private def s32_2 := next s31_2 s31_1 71 0
private def s32_3 := next s31_3 s31_2 190 0
private def s32_4 := next s31_4 s31_3 538 0
private def s32_5 := next s31_5 s31_4 1081 0
private def s32_6 := next s31_6 s31_5 2247 0
private def s33_1 := next s32_1 (unit 32) 10 0
private def s33_2 := next s32_2 s32_1 71 0
private def s33_3 := next s32_3 s32_2 190 0
private def s33_4 := next s32_4 s32_3 538 0
private def s33_5 := next s32_5 s32_4 1081 0
private def s33_6 := next s32_6 s32_5 2247 0
private def s34_1 := next s33_1 (unit 33) 10 0
private def s34_2 := next s33_2 s33_1 71 0
private def s34_3 := next s33_3 s33_2 190 0
private def s34_4 := next s33_4 s33_3 538 0
private def s34_5 := next s33_5 s33_4 1081 0
private def s34_6 := next s33_6 s33_5 2247 0
private def s35_1 := next s34_1 (unit 34) 10 0
private def s35_2 := next s34_2 s34_1 71 0
private def s35_3 := next s34_3 s34_2 190 0
private def s35_4 := next s34_4 s34_3 538 0
private def s35_5 := next s34_5 s34_4 1081 0
private def s35_6 := next s34_6 s34_5 2247 0
private def raws36_1 := next s35_1 (unit 35) 10 0
private def bitss36_1 : ℕ := eval% raws36_1.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s36_1 := freeze raws36_1 bitss36_1 (by decide +kernel)
private def raws36_2 := next s35_2 s35_1 71 0
private def bitss36_2 : ℕ := eval% raws36_2.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s36_2 := freeze raws36_2 bitss36_2 (by decide +kernel)
private def raws36_3 := next s35_3 s35_2 190 0
private def bitss36_3 : ℕ := eval% raws36_3.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s36_3 := freeze raws36_3 bitss36_3 (by decide +kernel)
private def raws36_4 := next s35_4 s35_3 538 0
private def bitss36_4 : ℕ := eval% raws36_4.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s36_4 := freeze raws36_4 bitss36_4 (by decide +kernel)
private def raws36_5 := next s35_5 s35_4 1081 0
private def bitss36_5 : ℕ := eval% raws36_5.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s36_5 := freeze raws36_5 bitss36_5 (by decide +kernel)
private def raws36_6 := next s35_6 s35_5 2247 0
private def bitss36_6 : ℕ := eval% raws36_6.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s36_6 := freeze raws36_6 bitss36_6 (by decide +kernel)
private def s37_1 := next s36_1 (unit 36) 10 0
private def s37_2 := next s36_2 s36_1 71 0
private def s37_3 := next s36_3 s36_2 190 0
private def s37_4 := next s36_4 s36_3 538 0
private def s37_5 := next s36_5 s36_4 1081 0
private def s37_6 := next s36_6 s36_5 2247 0
private def s37_7 := next (void 36 7) s36_6 17101420 0
private def s38_1 := next s37_1 (unit 37) 10 0
private def s38_2 := next s37_2 s37_1 71 0
private def s38_3 := next s37_3 s37_2 190 0
private def s38_4 := next s37_4 s37_3 538 0
private def s38_5 := next s37_5 s37_4 1081 0
private def s38_6 := next s37_6 s37_5 2247 0
private def s38_7 := next s37_7 s37_6 17101420 0
private def s39_1 := next s38_1 (unit 38) 10 0
private def s39_2 := next s38_2 s38_1 71 0
private def s39_3 := next s38_3 s38_2 190 0
private def s39_4 := next s38_4 s38_3 538 0
private def s39_5 := next s38_5 s38_4 1081 0
private def s39_6 := next s38_6 s38_5 2247 0
private def s39_7 := next s38_7 s38_6 17101420 0
private def s40_1 := next s39_1 (unit 39) 10 0
private def s40_2 := next s39_2 s39_1 71 0
private def s40_3 := next s39_3 s39_2 190 0
private def s40_4 := next s39_4 s39_3 538 0
private def s40_5 := next s39_5 s39_4 1081 0
private def s40_6 := next s39_6 s39_5 2247 0
private def s40_7 := next s39_7 s39_6 17101420 0
private def s41_1 := next s40_1 (unit 40) 10 0
private def s41_2 := next s40_2 s40_1 71 0
private def s41_3 := next s40_3 s40_2 190 0
private def s41_4 := next s40_4 s40_3 538 0
private def s41_5 := next s40_5 s40_4 1081 0
private def s41_6 := next s40_6 s40_5 2247 0
private def s41_7 := next s40_7 s40_6 17101420 0
private def s42_1 := next s41_1 (unit 41) 10 0
private def s42_2 := next s41_2 s41_1 71 0
private def s42_3 := next s41_3 s41_2 190 0
private def s42_4 := next s41_4 s41_3 538 0
private def s42_5 := next s41_5 s41_4 1081 0
private def s42_6 := next s41_6 s41_5 2247 0
private def s42_7 := next s41_7 s41_6 17101420 0
private def s43_1 := next s42_1 (unit 42) 10 0
private def s43_2 := next s42_2 s42_1 71 0
private def s43_3 := next s42_3 s42_2 190 0
private def s43_4 := next s42_4 s42_3 538 0
private def s43_5 := next s42_5 s42_4 1081 0
private def s43_6 := next s42_6 s42_5 2247 0
private def s43_7 := next s42_7 s42_6 17101420 0
private def s43_8 := next (void 42 8) s42_7 38918563 0
private def s44_1 := next s43_1 (unit 43) 10 0
private def s44_2 := next s43_2 s43_1 71 0
private def s44_3 := next s43_3 s43_2 190 0
private def s44_4 := next s43_4 s43_3 538 0
private def s44_5 := next s43_5 s43_4 1081 0
private def s44_6 := next s43_6 s43_5 2247 0
private def s44_7 := next s43_7 s43_6 17101420 0
private def s44_8 := next s43_8 s43_7 38918563 0
private def raws45_1 := next s44_1 (unit 44) 10 0
private def bitss45_1 : ℕ := eval% raws45_1.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_1 := freeze raws45_1 bitss45_1 (by decide +kernel)
private def raws45_2 := next s44_2 s44_1 71 0
private def bitss45_2 : ℕ := eval% raws45_2.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_2 := freeze raws45_2 bitss45_2 (by decide +kernel)
private def raws45_3 := next s44_3 s44_2 190 0
private def bitss45_3 : ℕ := eval% raws45_3.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_3 := freeze raws45_3 bitss45_3 (by decide +kernel)
private def raws45_4 := next s44_4 s44_3 538 0
private def bitss45_4 : ℕ := eval% raws45_4.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_4 := freeze raws45_4 bitss45_4 (by decide +kernel)
private def raws45_5 := next s44_5 s44_4 1081 0
private def bitss45_5 : ℕ := eval% raws45_5.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_5 := freeze raws45_5 bitss45_5 (by decide +kernel)
private def raws45_6 := next s44_6 s44_5 2247 0
private def bitss45_6 : ℕ := eval% raws45_6.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_6 := freeze raws45_6 bitss45_6 (by decide +kernel)
private def raws45_7 := next s44_7 s44_6 17101420 0
private def bitss45_7 : ℕ := eval% raws45_7.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_7 := freeze raws45_7 bitss45_7 (by decide +kernel)
private def raws45_8 := next s44_8 s44_7 38918563 0
private def bitss45_8 : ℕ := eval% raws45_8.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s45_8 := freeze raws45_8 bitss45_8 (by decide +kernel)
private def s46_1 := next s45_1 (unit 45) 10 0
private def s46_2 := next s45_2 s45_1 71 0
private def s46_3 := next s45_3 s45_2 190 0
private def s46_4 := next s45_4 s45_3 538 0
private def s46_5 := next s45_5 s45_4 1081 0
private def s46_6 := next s45_6 s45_5 2247 0
private def s46_7 := next s45_7 s45_6 17101420 0
private def s46_8 := next s45_8 s45_7 38918563 0
private def s46_9 := next (void 45 9) s45_8 61391815 0
private def s47_1 := next s46_1 (unit 46) 10 0
private def s47_2 := next s46_2 s46_1 71 0
private def s47_3 := next s46_3 s46_2 190 0
private def s47_4 := next s46_4 s46_3 538 0
private def s47_5 := next s46_5 s46_4 1081 0
private def s47_6 := next s46_6 s46_5 2247 0
private def s47_7 := next s46_7 s46_6 17101420 0
private def s47_8 := next s46_8 s46_7 38918563 0
private def s47_9 := next s46_9 s46_8 61391815 0
private def s48_1 := next s47_1 (unit 47) 10 0
private def s48_2 := next s47_2 s47_1 71 0
private def s48_3 := next s47_3 s47_2 190 0
private def s48_4 := next s47_4 s47_3 538 0
private def s48_5 := next s47_5 s47_4 1081 0
private def s48_6 := next s47_6 s47_5 2247 0
private def s48_7 := next s47_7 s47_6 17101420 0
private def s48_8 := next s47_8 s47_7 38918563 0
private def s48_9 := next s47_9 s47_8 61391815 0
private def s49_1 := next s48_1 (unit 48) 10 0
private def s49_2 := next s48_2 s48_1 71 0
private def s49_3 := next s48_3 s48_2 190 0
private def s49_4 := next s48_4 s48_3 538 0
private def s49_5 := next s48_5 s48_4 1081 0
private def s49_6 := next s48_6 s48_5 2247 0
private def s49_7 := next s48_7 s48_6 17101420 0
private def s49_8 := next s48_8 s48_7 38918563 0
private def s49_9 := next s48_9 s48_8 61391815 0
private def s49_10 := next (void 48 10) s48_9 85922396 0
private def s50_2 := next s49_2 s49_1 71 0
private def s50_3 := next s49_3 s49_2 190 0
private def s50_4 := next s49_4 s49_3 538 0
private def s50_5 := next s49_5 s49_4 1081 0
private def s50_6 := next s49_6 s49_5 2247 0
private def s50_7 := next s49_7 s49_6 17101420 0
private def s50_8 := next s49_8 s49_7 38918563 0
private def s50_9 := next s49_9 s49_8 61391815 0
private def s50_10 := next s49_10 s49_9 85922396 0
private def raws51_2 := next s50_2 (void 50 1) 71 15138257
private def bitss51_2 : ℕ := eval% raws51_2.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_2 := freeze raws51_2 bitss51_2 (by decide +kernel)
private def raws51_3 := next s50_3 s50_2 190 0
private def bitss51_3 : ℕ := eval% raws51_3.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_3 := freeze raws51_3 bitss51_3 (by decide +kernel)
private def raws51_4 := next s50_4 s50_3 538 0
private def bitss51_4 : ℕ := eval% raws51_4.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_4 := freeze raws51_4 bitss51_4 (by decide +kernel)
private def raws51_5 := next s50_5 s50_4 1081 0
private def bitss51_5 : ℕ := eval% raws51_5.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_5 := freeze raws51_5 bitss51_5 (by decide +kernel)
private def raws51_6 := next s50_6 s50_5 2247 0
private def bitss51_6 : ℕ := eval% raws51_6.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_6 := freeze raws51_6 bitss51_6 (by decide +kernel)
private def raws51_7 := next s50_7 s50_6 17101420 0
private def bitss51_7 : ℕ := eval% raws51_7.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_7 := freeze raws51_7 bitss51_7 (by decide +kernel)
private def raws51_8 := next s50_8 s50_7 38918563 0
private def bitss51_8 : ℕ := eval% raws51_8.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_8 := freeze raws51_8 bitss51_8 (by decide +kernel)
private def raws51_9 := next s50_9 s50_8 61391815 0
private def bitss51_9 : ℕ := eval% raws51_9.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_9 := freeze raws51_9 bitss51_9 (by decide +kernel)
private def raws51_10 := next s50_10 s50_9 85922396 0
private def bitss51_10 : ℕ := eval% raws51_10.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_10 := freeze raws51_10 bitss51_10 (by decide +kernel)
private def raws51_11 := next (void 50 11) s50_10 111900894 0
private def bitss51_11 : ℕ := eval% raws51_11.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s51_11 := freeze raws51_11 bitss51_11 (by decide +kernel)
private def s52_3 := next s51_3 s51_2 190 33315098
private def s52_4 := next s51_4 s51_3 538 0
private def s52_5 := next s51_5 s51_4 1081 0
private def s52_6 := next s51_6 s51_5 2247 0
private def s52_7 := next s51_7 s51_6 17101420 0
private def s52_8 := next s51_8 s51_7 38918563 0
private def s52_9 := next s51_9 s51_8 61391815 0
private def s52_10 := next s51_10 s51_9 85922396 0
private def s52_11 := next s51_11 s51_10 111900894 0
private def s53_3 := next s52_3 (void 52 2) 190 16237917
private def s53_4 := next s52_4 s52_3 538 53249544
private def s53_5 := next s52_5 s52_4 1081 0
private def s53_6 := next s52_6 s52_5 897605 0
private def s53_7 := next s52_7 s52_6 17101420 0
private def s53_8 := next s52_8 s52_7 38918563 0
private def s53_9 := next s52_9 s52_8 61391815 0
private def s53_10 := next s52_10 s52_9 85922396 0
private def s53_11 := next s52_11 s52_10 111900894 0
private def s54_4 := next s53_4 s53_3 538 38054712
private def s54_5 := next s53_5 s53_4 1081 75066144
private def s54_6 := next s53_6 s53_5 3440624 0
private def s54_7 := next s53_7 s53_6 22714748 0
private def s54_8 := next s53_8 s53_7 38918563 0
private def s54_9 := next s53_9 s53_8 61391815 0
private def s54_10 := next s53_10 s53_9 85922396 0
private def s54_11 := next s53_11 s53_10 111900894 0
private def s55_4 := next s54_4 (void 54 3) 538 21702705
private def s55_5 := next s54_5 s54_4 1081 60527421
private def s55_6 := next s54_6 s54_5 6731910 90808567
private def s55_7 := next s54_7 s54_6 25913876 0
private def s55_8 := next s54_8 s54_7 45188000 0
private def s55_9 := next s54_9 s54_8 61391815 0
private def s55_10 := next s54_10 s54_9 85922396 0
private def s55_11 := next s54_11 s54_10 111900894 0
private def raws56_4 := next s55_4 (void 55 3) 538 7254320
private def bitss56_4 : ℕ := eval% raws56_4.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_4 := freeze raws56_4 bitss56_4 (by decide +kernel)
private def raws56_5 := next s55_5 s55_4 1081 46232743
private def bitss56_5 : ℕ := eval% raws56_5.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_5 := freeze raws56_5 bitss56_5 (by decide +kernel)
private def raws56_6 := next s55_6 s55_5 6731910 78327173
private def bitss56_6 : ℕ := eval% raws56_6.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_6 := freeze raws56_6 bitss56_6 (by decide +kernel)
private def raws56_7 := next s55_7 s55_6 31363267 90707791
private def bitss56_7 : ℕ := eval% raws56_7.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_7 := freeze raws56_7 bitss56_7 (by decide +kernel)
private def raws56_8 := next s55_8 s55_7 50444457 0
private def bitss56_8 : ℕ := eval% raws56_8.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_8 := freeze raws56_8 bitss56_8 (by decide +kernel)
private def raws56_9 := next s55_9 s55_8 69718581 0
private def bitss56_9 : ℕ := eval% raws56_9.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_9 := freeze raws56_9 bitss56_9 (by decide +kernel)
private def raws56_10 := next s55_10 s55_9 85922396 0
private def bitss56_10 : ℕ := eval% raws56_10.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_10 := freeze raws56_10 bitss56_10 (by decide +kernel)
private def raws56_11 := next s55_11 s55_10 111900894 0
private def bitss56_11 : ℕ := eval% raws56_11.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s56_11 := freeze raws56_11 bitss56_11 (by decide +kernel)
private def s57_5 := next s56_5 s56_4 1081 33232275
private def s57_6 := next s56_6 s56_5 7234967 64977355
private def s57_7 := next s56_7 s56_6 32710408 78327173
private def s57_8 := next s56_8 s56_7 57341765 90707791
private def s57_9 := next s56_9 s56_8 76422955 0
private def s57_10 := next s56_10 s56_9 95697079 0
private def s57_11 := next s56_11 s56_10 111900894 0
private def s58_5 := next s57_5 (void 57 4) 1081 19966954
private def s58_6 := next s57_6 s57_5 7234967 52724422
private def s58_7 := next s57_7 s57_6 36140753 62797602
private def s58_8 := next s57_8 s57_7 59436441 78327173
private def s58_9 := next s57_9 s57_8 84067798 90707791
private def s58_10 := next s57_10 s57_9 103148988 0
private def s58_11 := next s57_11 s57_10 122423112 0
private def s59_5 := next s58_5 (void 58 4) 1081 8600336
private def s59_6 := next s58_6 s58_5 7234967 43441613
private def s59_7 := next s58_7 s58_6 41842542 48825392
private def s59_8 := next s58_8 s58_7 66849298 62797602
private def s59_9 := next s58_9 s58_8 90144986 78327173
private def s59_10 := next s58_10 s58_9 114776343 90707791
private def s59_11 := next s58_11 s58_10 133857533 86142468
private def raws60_6 := next s59_6 s59_5 14323597 31289795
private def bitss60_6 : ℕ := eval% raws60_6.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s60_6 := freeze raws60_6 bitss60_6 (by decide +kernel)
private def raws60_7 := next s59_7 s59_6 44246942 43441613
private def bitss60_7 : ℕ := eval% raws60_7.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s60_7 := freeze raws60_7 bitss60_7 (by decide +kernel)
private def raws60_8 := next s59_8 s59_7 78854517 48825392
private def bitss60_8 : ℕ := eval% raws60_8.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s60_8 := freeze raws60_8 bitss60_8 (by decide +kernel)
private def raws60_9 := next s59_9 s59_8 103861273 62797602
private def bitss60_9 : ℕ := eval% raws60_9.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s60_9 := freeze raws60_9 bitss60_9 (by decide +kernel)
private def raws60_10 := next s59_10 s59_9 127156961 78327173
private def bitss60_10 : ℕ := eval% raws60_10.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s60_10 := freeze raws60_10 bitss60_10 (by decide +kernel)
private def raws60_11 := next s59_11 s59_10 151788318 68211683
private def bitss60_11 : ℕ := eval% raws60_11.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s60_11 := freeze raws60_11 bitss60_11 (by decide +kernel)
private def s61_6 := next s60_6 (void 60 5) 14477304 20100001
private def s61_7 := next s60_7 s60_6 53302563 31289795
private def s61_8 := next s60_8 s60_7 83225908 43441613
private def s61_9 := next s60_9 s60_8 117833483 48825392
private def s61_10 := next s60_10 s60_9 142840239 62643895
private def s61_11 := next s60_11 s60_10 166135927 53864074
private def raws62_7 := next s61_7 s61_6 54468658 20100001
private def bitss62_7 : ℕ := eval% raws62_7.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s62_7 := freeze raws62_7 bitss62_7 (by decide +kernel)
private def raws62_8 := next s61_8 s61_7 93293917 31289795
private def bitss62_8 : ℕ := eval% raws62_8.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s62_8 := freeze raws62_8 bitss62_8 (by decide +kernel)
private def raws62_9 := next s61_9 s61_8 123217262 43441613
private def bitss62_9 : ℕ := eval% raws62_9.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s62_9 := freeze raws62_9 bitss62_9 (by decide +kernel)
private def raws62_10 := next s61_10 s61_9 157824837 47659297
private def bitss62_10 : ℕ := eval% raws62_10.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s62_10 := freeze raws62_10 bitss62_10 (by decide +kernel)
private def raws62_11 := next s61_11 s61_10 182831593 37168408
private def bitss62_11 : ℕ := eval% raws62_11.bits
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def s62_11 := freeze raws62_11 bitss62_11 (by decide +kernel)
private def s63_8 := next s62_8 s62_7 96543821 20100001
private def s63_9 := next s62_9 s62_8 135369080 31289795
private def s63_10 := next s62_10 s62_9 165292425 40191709
private def s63_11 := next s62_11 s62_10 199900000 20100001
private def s64_9 := next s63_9 s63_8 146558874 20100001
private def s64_10 := next s63_10 s63_9 185384133 20100001
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok0 : Good weight (seed 0) := allBits s57_11 111900894 132000894 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok1 : Good weight (seed 1) := allBits s58_11 122423112 142523112 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok2 : Good weight (seed 2) := allBits s59_11 133857533 153957533 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok3 : Good weight (seed 3) := allBits s60_11 151788318 171888318 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok4 : Good weight (seed 4) := allBits s61_11 166135927 186235927 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok5 : Good weight (seed 5) := allBits s62_11 182831593 202931593 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok6 : Good weight (seed 6) := allBits s63_11 199900000 220000000 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok7 : Good weight (seed 7) := allBits s63_10 165292425 185392425 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok8 : Good weight (seed 8) := allBits s64_10 185384133 205484133 (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
private def ok9 : Good weight (seed 9) := allBits s64_9 146558874 166658874 (by decide) (by decide +kernel)
private theorem certified (i : Fin 10) : Good weight (seed i) := by
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9

theorem tail_reach (j q : ℕ) (hj : j ≤ 7) (lo : cutoff j ≤ q) (hi : q ≤ 1417710523) :
    Reach weight (range 132) (48+j) q := reach_from_seeds certified j q hj lo hi

end CompactH4Tail.Tail
namespace CompactH4Tail.Tail
open Finset

set_option maxRecDepth 12000 in
private theorem same_weights : ∀ i : Fin 132, weight i = _root_.FourthH4.w i := by
  decide +kernel

theorem tails (j q : ℕ) (hj : j ≤ 7) (lo : cutoff j ≤ q) (hi : q ≤ 1417710523) :
    OMA.S_oeis_a121571.Rep (240*q+145+j) := by
  obtain ⟨S,hS,hk,hw⟩ := tail_reach j q hj lo hi
  apply (OMA.FourthH4.CardCases.rep_iff_reach j q hj (by omega)).mpr
  apply Or.inr
  apply Or.inl
  apply (_root_.FourthH4.index_reach (48+j) q).mp
  refine ⟨S,hS,hk,?_⟩
  calc
    ∑ i ∈ S, _root_.FourthH4.w i = ∑ i ∈ S, weight i :=
      Finset.sum_congr rfl (fun i h => (same_weights ⟨i,Finset.mem_range.mp (hS h)⟩).symm)
    _ = q := hw

end CompactH4Tail.Tail
namespace FourthH4
open Finset
open scoped Classical
noncomputable def rowCount (r : ℕ) :=
  ((range (340250525752 / 240 + 1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

private theorem row_at {j n x : ℕ} (hj : j ≤ 7) (hn : n ≤ 1417710524)
    (hcut : CompactH4Tail.Tail.cutoff j = n)
    (hit : ∀ q < n, x.testBit q = true ↔ OMA.S_oeis_a121571.Rep (240*q+145+j)) :
    rowCount (145+j) = h4Pop n x := by
  rw [← h4pop_spec n x hn]
  unfold rowCount
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_range]
  change (q < 1417710524 ∧ 240*q+(145+j) ≤ 340250525752 ∧ 0 < 240*q+(145+j) ∧
    ¬ OMA.S_oeis_a121571.Rep (240*q+(145+j))) ↔ q < n ∧ x.testBit q = false
  rw [← Nat.add_assoc]
  by_cases hq : q < n
  · have hb : 240*q+145+j ≤ 340250525752 := by omega
    have hp : 0 < 240*q+145+j := by omega
    have hx := hit q hq
    cases bit : x.testBit q <;> simp_all <;> omega
  · constructor
    · rintro ⟨bound,_,_,absent⟩
      exact False.elim (absent <| CompactH4Tail.Tail.tails j q hj (by omega) (by omega))
    · exact fun h => False.elim (hq h.1)

end FourthH4
namespace FourthH4
open Finset
open scoped Classical

private theorem rowFromCells {j n x low high a b answer : ℕ}
    (hj : j ≤ 7) (hn : n ≤ 388418762) (hc : CompactH4Tail.Tail.cutoff j = n)
    (bits : x = ((low <<< a) ||| (high <<< b)))
    (ha : a = s j + 2) (hb : b = s (48+j))
    (small : V 132 j (n-2) low) (middle : V 132 (48+j) n high)
    (pop : h4Pop n x = answer) : rowCount (145+j) = answer := by
  refine (row_at (j:=j) (n:=n) (x:=x) hj (by omega) hc ?_).trans pop
  intro q hq
  calc
    x.testBit q = true ↔ (joinedBits j low high).testBit q = true := by
      simp only [bits, ha, hb, joinedBits]
    _ ↔ OMA.S_oeis_a121571.Rep (240*q+145+j) :=
      joined_iff (j:=j) (u:=n) (low:=low) (high:=high) hj hn
        small
        middle hq

private theorem row0 : rowCount 145 = 167580748 := by
  exact rowFromCells (j:=0) (n:=193047592) (x:=h4bits145) (low:=1) (high:=h4h73_48 1)
    (a:=2) (b:=112470414) (answer:=167580748) (by decide) (by decide) (by decide)
    (by delta h4bits145 <;> rfl) (by decide) (by decide)
    (L132_0 (x:=1) rfl) (H132_48 (x:=1) rfl) h4total145

private theorem row1 : rowCount 146 = 185810429 := by
  exact rowFromCells (j:=1) (n:=212128782) (x:=h4bits146) (low:=h4l88_1 1) (high:=h4h74_49 1)
    (a:=12) (b:=126065450) (answer:=185810429) (by decide) (by decide) (by decide)
    (by delta h4bits146 <;> rfl) (by decide) (by decide)
    (L132_1 (x:=1) rfl) (H132_49 (x:=1) rfl) h4total146

private theorem row2 : rowCount 147 = 205687352 := by
  exact rowFromCells (j:=2) (n:=236760139) (x:=h4bits147) (low:=h4l90_2 1) (high:=h4h76_50 1)
    (a:=73) (b:=140121294) (answer:=205687352) (by decide) (by decide) (by decide)
    (by delta h4bits147 <;> rfl) (by decide) (by decide)
    (L132_2 (x:=1) rfl) (H132_50 (x:=1) rfl) h4total147

private theorem row3 : rowCount 148 = 227298024 := by
  exact rowFromCells (j:=3) (n:=260055827) (x:=h4bits148) (low:=h4l92_3 1) (high:=h4h77_51 1)
    (a:=192) (b:=156659319) (answer:=227298024) (by decide) (by decide) (by decide)
    (by delta h4bits148 <;> rfl) (by decide) (by decide)
    (L132_3 (x:=1) rfl) (H132_51 (x:=1) rfl) h4total148

private theorem row4 : rowCount 149 = 249169768 := by
  exact rowFromCells (j:=4) (n:=285062583) (x:=h4bits149) (low:=h4l94_4 1) (high:=h4h77_52 1)
    (a:=540) (b:=174836279) (answer:=249169768) (by decide) (by decide) (by decide)
    (by delta h4bits149 <;> rfl) (by decide) (by decide)
    (L132_4 (x:=1) rfl) (H132_52 (x:=1) rfl) h4total149

private theorem row5 : rowCount 150 = 247855669 := by
  exact rowFromCells (j:=5) (n:=319670158) (x:=h4bits150) (low:=h4l96_5 1) (high:=h4h80_53 1)
    (a:=1083) (b:=194771073) (answer:=247855669) (by decide) (by decide) (by decide)
    (by delta h4bits150 <;> rfl) (by decide) (by decide)
    (L132_5 (x:=1) rfl) (H132_53 (x:=1) rfl) h4total150

private theorem row6 : rowCount 151 = 93082930 := by
  exact rowFromCells (j:=6) (n:=349593503) (x:=h4bits151) (low:=h4l96_6 1) (high:=h4h82_54 1)
    (a:=2249) (b:=216588216) (answer:=93082930) (by decide) (by decide) (by decide)
    (by delta h4bits151 <;> rfl) (by decide) (by decide)
    (L132_6 (x:=1) rfl) (H132_54 (x:=1) rfl) h4total151

private theorem row7 : rowCount 152 = 3034126 := by
  exact rowFromCells (j:=7) (n:=388418762) (x:=h4bits152) (low:=h4l98_7 1) (high:=h4h84_55 1)
    (a:=5196) (b:=239061468) (answer:=3034126) (by decide) (by decide) (by decide)
    (by delta h4bits152 <;> rfl) (by decide) (by decide)
    (L132_7 (x:=1) rfl) (H132_55 (x:=1) rfl) h4total152

private def vals (r : ℕ) := ([167580748,185810429,205687352,227298024,249169768,247855669,93082930,3034126] : List ℕ)[r-145]?.getD 0
theorem finished : OMA.R_oeis_a121571_R1_H3_R1.H4 := by
  classical
  change (∑ r ∈ range 240, if 145 ≤ r ∧ r ≤ 152 then rowCount r else 0) = _
  calc
    _ = ∑ r ∈ range 240, if 145 ≤ r ∧ r ≤ 152 then vals r else 0 := by
      apply sum_congr rfl
      intro r _
      split_ifs with h
      · obtain ⟨lo, hi⟩ := h
        interval_cases r
        · exact row0
        · exact row1
        · exact row2
        · exact row3
        · exact row4
        · exact row5
        · exact row6
        · exact row7
      · rfl
    _ = 1379519046 := by decide +kernel
end FourthH4

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1.H4 := by
  exact FourthH4.finished
