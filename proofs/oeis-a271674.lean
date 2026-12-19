import OMAStatements.S_oeis_a271674

/-!
# Eleven-dimensional f.c.c. excursions (OEIS A271674)

We derive a 37-state formal differential system for the lattice moments,
prove a linear invariant, and telescope its successive derivatives to
obtain the order-27 scalar ODE. Coefficient extraction then gives a
polynomial recurrence at all nonnegative indices.

For the large polynomials, we verify identities at a single integer
using a proved bound on the sum of absolute coefficients. The candidate
coefficients are reconstructed in Lean by binary integer arithmetic.
The reconstruction algorithm need not be correct: only the ensuing
kernel-checked polynomial equalities, degree and non-vanishing proofs
are used.

Credits:
* All-dimension moment construction and norm lemmas, from merged A271670:
  https://github.com/lefttosolve2/open-math-agents/blob/4a69afa0e5d556d8de3bdac67426b2847429f541/proofs/oeis-a271670.lean#L949-L3743
  and lines 5481–5590, 5621–5692.
* The step bijection, norm packing, differentiation and telescoping
  arguments adapt our companion proof of A271672 (9 dimensions).
* Prior project notes https://lefttosolve.com/p/oeis-a271674,
  particularly the four parts of 2026-12-16 09:08 and the earlier
  notes of 2026-12-12 05:35 to 14:19 on this family.
* C. Koutschan, http://www.koutschan.de/data/fcc1/fcc11_mop.txt
  (SHA-256 84e2eebc3e9ebbdece96e839db9ac547e1a6c3d6c3a9bd7565c957fb61bdee36).
  Only a rescaling of the top differential coefficient is stored.
-/

namespace F11

private def rad : Nat := (2^144)^24

/-!
## Witness generation (not a premise of any soundness lemma)

We describe the search so that the numbers are reproducible. Everything
in this section just *defines integers*. No divisibility, lifting,
modulus, Gaussian pivot or other search hypothesis is needed. The
subtype definitions serve to share large intermediate numerals between
declarations while keeping the amount of working memory bounded.

Write t for the certificate variable; x = 11 t. Use A, B for the
unscaled moment matrices, c = 2520 and E = 220 c. The helper diagSolve
multiplies on the right by the inverse of E I - x c B, using diagonal
block adjugates and integer division. All matrices act on rows here.
-/
private noncomputable def xval : Int := 11 * (rad:Int)
private noncomputable def evd (v : List Int) := v.foldr (fun z y => z + xval * y) 0
private noncomputable def diagSolve (r : List Int) : List Int :=
  let b0 := r.getD 0 0
  let b1 := r.getD 1 0
  let b2 := r.getD 2 0
  let b3 := r.getD 3 0
  let b4 := r.getD 4 0
  let b5 := r.getD 5 0
  let b6 := r.getD 6 0
  let d0 := evd [392861367360000000,-742865131008000000,395718540940800000,-32987367705600000,-13368266537472000,516301277184000,122573670912000,1982002176000]
  let w0 := (b0 * evd [708624400000,-1339944320000,726662112000,-79647040000,-16574250880,980221440,107896320] + b1 * evd [0,-12884080000,24362624000,-13595366400,1998726400,115198336,-18004224] + b2 * evd [0,0,-1874048000,2691814400,-910074880,-889856,9590784] + b3 * evd [0,0,0,-1226649600,959016960,-53121024,-13676544] + b4 * evd [0,0,0,-1635532800,29736960,247087104,20987904] + b5 * evd [0,0,-59969536000,98131968000,-42662625280,-1174339584,323649536] + b6 * evd [0,-13193297920000,26146717696000,-15927908761600,2967352115200,22083928064,-36350590976]) / d0
  let w1 := (b0 * evd [0,-708624400000,1108030880000,-414633120000,-2691814400,7982128000,356294400] + b1 * evd [708624400000,-1339944320000,747745152000,-109929952000,-6335908480,830565120,-31933440] + b2 * evd [0,103072640000,-148049792000,50054118400,-731653120,-527493120,14192640] + b3 * evd [0,0,67465728000,-58879180800,5709496320,1046200320,-14192640] + b4 * evd [0,0,0,89954304000,-24830361600,-3792814080,-18923520] + b5 * evd [0,0,-299847680000,490659840000,36477337600,16836526080,1122795520] + b6 * evd [0,-65966489600000,130733588480000,-79639543808000,14836760576000,1091414917120,-74735288320]) / d0
  let w2 := (b0 * evd [0,-1594404900000,2145199320000,-566079624000,-59070844800,8090834400,641995200] + b1 * evd [0,144945900000,-179205840000,28749600000,13048833600,-847772640,-128399040] + b2 * evd [708624400000,-1017842320000,331237984000,13476108800,-9395408000,91456640,57066240] + b3 * evd [0,463826880000,-404794368000,34652851200,12043468800,-646525440,-85155840] + b4 * evd [0,0,674657280000,-239196672000,-18845798400,3217674240,156119040] + b5 * evd [0,0,-224885760000,2085304320000,-159984844800,-22002647040,1523343360] + b6 * evd [0,-49474867200000,98050191360000,-59729657856000,17871912960000,205439139840,-203200757760]) / d0
  let w3 := (b0 * evd [0,0,-202924260000,158649876000,-2750378400,-3945664800,-202910400] + b1 * evd [0,0,18447660000,-12410244000,-1506304800,545640480,40582080] + b2 * evd [0,90188560000,-78710016000,6738054400,2423097600,-152324480,-18036480] + b3 * evd [708624400000,-940537840000,312966016000,9157280000,-8129264000,-221288320,18036480] + b4 * evd [0,1030726400000,-824581120000,94043136000,27035852800,313477120,-28385280] + b5 * evd [0,0,2698629120000,-1315240960000,-77638246400,4700692480,-413163520] + b6 * evd [0,16491622400000,-32683397120000,30213742592000,-8205418496000,-623695790080,47296184320]) / d0
  let w4 := (b0 * evd [0,0,0,-13835745000,3521826000,708939000,24948000] + b1 * evd [0,0,0,1257795000,-182952000,-111850200,-4989600] + b2 * evd [0,0,6149220000,-2124276000,-233772000,38623200,2217600] + b3 * evd [0,48315300000,-38652240000,4312440000,1347456000,7312800,-2217600] + b4 * evd [708624400000,-966306000000,323741792000,4506233600,-8787504000,-463760000,-2956800] + b5 * evd [0,1803771200000,-1850622400000,244818816000,46875980800,360870400,44352000] + b6 * evd [0,-3092179200000,13212038400000,-10817005056000,1437819187200,242036889600,-1714944000]) / d0
  let w5 := (b0 * evd [0,0,0,0,-377338500,-34303500] + b1 * evd [0,0,0,0,34303500,6860700] + b2 * evd [0,0,0,167706000,0,-3049200] + b3 * evd [0,0,1317690000,-598950000,-63162000,3049200] + b4 * evd [0,19326120000,-19677504000,2414966400,566860800,4065600] + b5 * evd [708624400000,-1095146800000,398703712000,6039545600,-7441596800,-241225600] + b6 * evd [0,3092179200000,-4863154560000,1856329728000,-9831782400,-32583936000,-786508800]) / d0
  let w6 := (b0 * evd [0,0,0,0,0,-1715175,-155925] + b1 * evd [0,0,0,0,0,155925,31185] + b2 * evd [0,0,0,0,762300,0,-13860] + b3 * evd [0,0,0,5989500,-2722500,-287100,13860] + b4 * evd [0,0,87846000,-89443200,10977120,2576640,18480] + b5 * evd [0,3221020000,-4977940000,1812289600,27452480,-33825440,-1096480] + b6 * evd [708624400000,-1339944320000,727833392000,-81606272000,-15675172480,886589440,72983680]) / d0
  let b7 := r.getD 7 0 + xval * ((-138600) * w0 + (30240) * w2 + (-38707200) * w6)
  let b8 := r.getD 8 0 + xval * ((40320) * w2 + (151200) * w3 + (45158400) * w6)
  let b9 := r.getD 9 0 + xval * ((60480) * w3 + (352800) * w4 + (-17740800) * w6)
  let b10 := r.getD 10 0 + xval * ((60480) * w4 + (635040) * w5 + (3024000) * w6)
  let b11 := r.getD 11 0 + xval * ((40320) * w5 + (806400) * w6)
  let d7 := evd [32467881600000,61984137600000,41666220288000,12130839705600,1511250048000,64403942400]
  let w7 := (b7 * evd [58564000,102220800,59125440,13131008,923040] + b8 * evd [0,-4259200,-5653120,-2113408,-213120] + b9 * evd [0,0,1858560,1486848,230400] + b10 * evd [0,0,0,-2027520,-626688] + b11 * evd [0,0,0,0,4128768]) / d7
  let w8 := (b7 * evd [0,-9583200,-12719520,-4755168,-479520] + b8 * evd [58564000,87313600,41778880,7685568,479520] + b9 * evd [0,-25555200,-24625920,-6513408,-518400] + b10 * evd [0,0,27878400,13178880,1410048] + b11 * evd [0,0,0,-56770560,-9289728]) / d7
  let w9 := (b7 * evd [0,0,914760,731808,113400] + b8 * evd [0,-5590200,-5386920,-1424808,-113400] + b9 * evd [58564000,80924800,37829440,6872448,410400] + b10 * evd [0,-63888000,-56918400,-15100800,-1116288] + b11 * evd [0,0,130099200,75694080,7354368]) / d7
  let w10 := (b7 * evd [0,0,0,-41580,-12852] + b8 * evd [0,0,254100,120120,12852] + b9 * evd [0,-2662000,-2371600,-629200,-46512] + b10 * evd [58564000,83054400,38913600,7168832,416160] + b11 * evd [0,-119257600,-132267520,-38359552,-2741760]) / d7
  let w11 := (b7 * evd [0,0,0,0,567] + b8 * evd [0,0,0,-3465,-567] + b9 * evd [0,0,36300,21120,2052] + b10 * evd [0,-798600,-885720,-256872,-18360] + b11 * evd [58564000,93702400,47819200,8904192,496800]) / d7
  let b12 := r.getD 12 0 + xval * ((2520) * w2 + (-6451200) * w6 + (-22680) * w7 + (-10080) * w8)
  let b13 := r.getD 13 0 + xval * ((15120) * w3 + (19353600) * w6 + (-35280) * w8 + (-60480) * w9)
  let b14 := r.getD 14 0 + xval * ((37800) * w4 + (-12096000) * w6 + (-37800) * w9 + (-151200) * w10)
  let b15 := r.getD 15 0 + xval * ((70560) * w5 + (2822400) * w6 + (-30240) * w10 + (-282240) * w11)
  let b16 := r.getD 16 0 + xval * ((-113400) * w6 + (-12600) * w11)
  let d12 := evd [519486105600000,472260096000000,156790351872000,23780052172800,1657700352000,42939187200]
  let w12 := (b12 * evd [937024000,749619200,203202560,21987328,802560] + b13 * evd [0,-34073600,-19824640,-3317248,-158720] + b14 * evd [0,0,7434240,2433024,159744] + b15 * evd [0,0,0,-4055040,-442368] + b16 * evd [0,0,0,0,4128768]) / d12
  let w13 := (b12 * evd [0,-59628800,-34693120,-5805184,-277760] + b13 * evd [937024000,647398400,150698240,14316544,476160] + b14 * evd [0,-204441600,-89210880,-11692032,-479232] + b15 * evd [0,0,111513600,24330240,1327104] + b16 * evd [0,0,0,-113541120,-12386304]) / d12
  let w14 := (b12 * evd [0,0,2032800,665280,43680] + b13 * evd [0,-31944000,-13939200,-1826880,-74880] + b14 * evd [937024000,613324800,140631040,13178880,432640] + b15 * evd [0,-511104000,-223027200,-29230080,-1198080] + b16 * evd [0,0,520396800,170311680,11182080]) / d12
  let w15 := (b12 * evd [0,0,0,-27720,-3024] + b13 * evd [0,0,435600,95040,5184] + b14 * evd [0,-12777600,-5575680,-730752,-29952] + b15 * evd [937024000,647398400,150698240,14316544,476160] + b16 * evd [0,-954060800,-555089920,-92882944,-4444160]) / d12
  let w16 := (b12 * evd [0,0,0,0,63] + b13 * evd [0,0,0,-990,-108] + b14 * evd [0,0,29040,9504,624] + b15 * evd [0,-2129600,-1239040,-207328,-9920] + b16 * evd [937024000,749619200,203202560,21987328,802560]) / d12
  let b17 := r.getD 17 0 + xval * ((-15120) * w12 + (-5040) * w13)
  let b18 := r.getD 18 0 + xval * ((-18900) * w13 + (-30240) * w14)
  let b19 := r.getD 19 0 + xval * ((-17640) * w14 + (-75600) * w15)
  let b20 := r.getD 20 0 + xval * ((-11340) * w15 + (-141120) * w16)
  let d17 := evd [15938778240000,8114287104000,1450736179200,108218880000,2856268800]
  let w17 := (b17 * evd [28749600,12196800,1604064,65280] + b18 * evd [0,-696960,-194304,-12160] + b19 * evd [0,0,101376,12288] + b20 * evd [0,0,0,-36864]) / d17
  let w18 := (b17 * evd [0,-914760,-255024,-15960] + b18 * evd [28749600,10454400,1181664,42560] + b19 * evd [0,-4181760,-861696,-43008] + b20 * evd [0,0,1520640,129024]) / d17
  let w19 := (b17 * evd [0,0,13860,1680] + b18 * evd [0,-435600,-89760,-4480] + b19 * evd [28749600,10105920,1135200,40320] + b20 * evd [0,-10454400,-2407680,-120960]) / d17
  let w20 := (b17 * evd [0,0,0,-63] + b18 * evd [0,0,1980,168] + b19 * evd [0,-130680,-30096,-1512] + b20 * evd [28749600,11151360,1312608,47040]) / d17
  let b21 := r.getD 21 0 + xval * ((-11760) * w17 + (-3360) * w18)
  let b22 := r.getD 22 0 + xval * ((-12600) * w18 + (-20160) * w19)
  let b23 := r.getD 23 0 + xval * ((-10080) * w19 + (-50400) * w20)
  let b24 := r.getD 24 0 + xval * ((-4200) * w20)
  let d21 := evd [37780807680000,13051551744000,1614270873600,85155840000,1625702400]
  let w21 := (b21 * evd [68147200,18895360,1644544,45120] + b22 * evd [0,-1239040,-214016,-8448] + b23 * evd [0,0,135168,9216] + b24 * evd [0,0,0,-36864]) / d21
  let w22 := (b21 * evd [0,-1161600,-200640,-7920] + b22 * evd [68147200,16417280,1267200,31680] + b23 * evd [0,-7434240,-1013760,-34560] + b24 * evd [0,0,2027520,138240]) / d21
  let w23 := (b21 * evd [0,0,7920,540] + b22 * evd [0,-464640,-63360,-2160] + b23 * evd [68147200,16417280,1267200,31680] + b24 * evd [0,-18585600,-3210240,-126720]) / d21
  let w24 := (b21 * evd [0,0,0,-9] + b22 * evd [0,0,528,36] + b23 * evd [0,-77440,-13376,-528] + b24 * evd [68147200,18895360,1644544,45120]) / d21
  let b25 := r.getD 25 0 + xval * ((-9450) * w21 + (-2520) * w22)
  let b26 := r.getD 26 0 + xval * ((-8820) * w22 + (-15120) * w23)
  let b27 := r.getD 27 0 + xval * ((-5670) * w23 + (-37800) * w24)
  let d25 := evd [335412000000,67082400000,4306579200,89107200]
  let w25 := (b25 * evd [605000,88000,3048] + b26 * evd [0,-8800,-608] + b27 * evd [0,0,768]) / d25
  let w26 := (b25 * evd [0,-5500,-380] + b26 * evd [605000,74800,2280] + b27 * evd [0,-52800,-2880]) / d25
  let w27 := (b25 * evd [0,0,15] + b26 * evd [0,-1650,-90] + b27 * evd [605000,79200,2440]) / d25
  let b28 := r.getD 28 0 + xval * ((-7560) * w25 + (-2016) * w26)
  let b29 := r.getD 29 0 + xval * ((-6048) * w26 + (-12096) * w27)
  let b30 := r.getD 30 0 + xval * ((-2520) * w27)
  let d28 := evd [482993280000,67326336000,3051417600,45158400]
  let w28 := (b28 * evd [871200,84480,1968] + b29 * evd [0,-10560,-448] + b30 * evd [0,0,768]) / d28
  let w29 := (b28 * evd [0,-3960,-168] + b29 * evd [871200,73920,1568] + b30 * evd [0,-63360,-2688]) / d28
  let w30 := (b28 * evd [0,0,3] + b29 * evd [0,-660,-28] + b30 * evd [871200,84480,1968]) / d28
  let b31 := r.getD 31 0 + xval * ((-5880) * w28 + (-1680) * w29)
  let b32 := r.getD 32 0 + xval * ((-3780) * w29 + (-10080) * w30)
  let d31 := evd [853776000,57657600,950400]
  let w31 := (b31 * evd [1540,56] + b32 * evd [0,-16]) / d31
  let w32 := (b31 * evd [0,-3] + b32 * evd [1540,48]) / d31
  let b33 := r.getD 33 0 + xval * ((-4320) * w31 + (-1440) * w32)
  let b34 := r.getD 34 0 + xval * ((-1800) * w32)
  let d33 := evd [975744000,39916800,403200]
  let w33 := (b33 * evd [1760,36] + b34 * evd [0,-16]) / d33
  let w34 := (b33 * evd [0,-1] + b34 * evd [1760,36]) / d33
  let b35 := r.getD 35 0 + xval * ((-2835) * w33 + (-1260) * w34)
  let d35 := evd [554400,5600]
  let w35 := (b35 * evd [1]) / d35
  let b36 := r.getD 36 0 + xval * ((-1400) * w35)
  let d36 := evd [554400]
  let w36 := (b36 * evd [1]) / d36
  [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,w21,w22,w23,w24,w25,w26,w27,w28,w29,w30,w31,w32,w33,w34,w35,w36]
private noncomputable def mulA (w : List Int) : List Int :=
  [0,
  ((-2520) * w.getD 1 0 + (-5160960) * w.getD 6 0 + (-10080) * w.getD 7 0),
  ((-2520) * w.getD 2 0 + (-22680) * w.getD 7 0 + (-30240) * w.getD 8 0),
  ((-2520) * w.getD 3 0 + (3225600) * w.getD 6 0 + (-17640) * w.getD 8 0 + (-50400) * w.getD 9 0),
  ((-2520) * w.getD 4 0 + (-1612800) * w.getD 6 0 + (-12600) * w.getD 9 0 + (-70560) * w.getD 10 0),
  ((-2520) * w.getD 5 0 + (302400) * w.getD 6 0 + (-7560) * w.getD 10 0 + (-90720) * w.getD 11 0),
  ((-22680) * w.getD 6 0 + (-2520) * w.getD 11 0),
  ((-2520) * w.getD 7 0 + (-15120) * w.getD 12 0),
  ((-5040) * w.getD 8 0 + (-15120) * w.getD 12 0 + (-30240) * w.getD 13 0),
  ((-7560) * w.getD 9 0 + (-11340) * w.getD 13 0 + (-45360) * w.getD 14 0),
  ((-10080) * w.getD 10 0 + (-7560) * w.getD 14 0 + (-60480) * w.getD 15 0),
  ((-12600) * w.getD 11 0 + (-3780) * w.getD 15 0 + (-75600) * w.getD 16 0),
  ((-5040) * w.getD 12 0 + (-20160) * w.getD 17 0),
  ((-7560) * w.getD 13 0 + (-11760) * w.getD 17 0 + (-33600) * w.getD 18 0),
  ((-10080) * w.getD 14 0 + (-8400) * w.getD 18 0 + (-47040) * w.getD 19 0),
  ((-12600) * w.getD 15 0 + (-5040) * w.getD 19 0 + (-60480) * w.getD 20 0),
  ((-15120) * w.getD 16 0 + (-1680) * w.getD 20 0),
  ((-7560) * w.getD 17 0 + (-25200) * w.getD 21 0),
  ((-10080) * w.getD 18 0 + (-9450) * w.getD 21 0 + (-37800) * w.getD 22 0),
  ((-12600) * w.getD 19 0 + (-6300) * w.getD 22 0 + (-50400) * w.getD 23 0),
  ((-15120) * w.getD 20 0 + (-3150) * w.getD 23 0 + (-63000) * w.getD 24 0),
  ((-10080) * w.getD 21 0 + (-30240) * w.getD 25 0),
  ((-12600) * w.getD 22 0 + (-7560) * w.getD 25 0 + (-42336) * w.getD 26 0),
  ((-15120) * w.getD 23 0 + (-4536) * w.getD 26 0 + (-54432) * w.getD 27 0),
  ((-17640) * w.getD 24 0 + (-1512) * w.getD 27 0),
  ((-12600) * w.getD 25 0 + (-35280) * w.getD 28 0),
  ((-15120) * w.getD 26 0 + (-5880) * w.getD 28 0 + (-47040) * w.getD 29 0),
  ((-17640) * w.getD 27 0 + (-2940) * w.getD 29 0 + (-58800) * w.getD 30 0),
  ((-15120) * w.getD 28 0 + (-40320) * w.getD 31 0),
  ((-17640) * w.getD 29 0 + (-4320) * w.getD 31 0 + (-51840) * w.getD 32 0),
  ((-20160) * w.getD 30 0 + (-1440) * w.getD 32 0),
  ((-17640) * w.getD 31 0 + (-45360) * w.getD 33 0),
  ((-20160) * w.getD 32 0 + (-2835) * w.getD 33 0 + (-56700) * w.getD 34 0),
  ((-20160) * w.getD 33 0 + (-50400) * w.getD 35 0),
  ((-22680) * w.getD 34 0 + (-1400) * w.getD 35 0),
  ((-22680) * w.getD 35 0 + (-55440) * w.getD 36 0),
  ((-25200) * w.getD 36 0)]
private noncomputable def mulB (w : List Int) : List Int :=
  [((-10080) * w.getD 1 0 + (-10321920) * w.getD 6 0),
  ((-554400) * w.getD 0 0 + (80640) * w.getD 2 0 + (-51609600) * w.getD 6 0),
  ((-1247400) * w.getD 0 0 + (113400) * w.getD 1 0 + (252000) * w.getD 2 0 + (362880) * w.getD 3 0 + (-38707200) * w.getD 6 0),
  ((70560) * w.getD 2 0 + (312480) * w.getD 3 0 + (806400) * w.getD 4 0 + (12902400) * w.getD 6 0),
  ((37800) * w.getD 3 0 + (292320) * w.getD 4 0 + (1411200) * w.getD 5 0 + (-2419200) * w.getD 6 0),
  ((15120) * w.getD 4 0 + (191520) * w.getD 5 0 + (2419200) * w.getD 6 0),
  ((2520) * w.getD 5 0),
  ((-138600) * w.getD 0 0 + (30240) * w.getD 2 0 + (-38707200) * w.getD 6 0 + (-90720) * w.getD 7 0 + (-40320) * w.getD 8 0),
  ((40320) * w.getD 2 0 + (151200) * w.getD 3 0 + (45158400) * w.getD 6 0 + (-90720) * w.getD 7 0 + (-231840) * w.getD 8 0 + (-241920) * w.getD 9 0),
  ((60480) * w.getD 3 0 + (352800) * w.getD 4 0 + (-17740800) * w.getD 6 0 + (-52920) * w.getD 8 0 + (-292320) * w.getD 9 0 + (-604800) * w.getD 10 0),
  ((60480) * w.getD 4 0 + (635040) * w.getD 5 0 + (3024000) * w.getD 6 0 + (-25200) * w.getD 9 0 + (-272160) * w.getD 10 0 + (-1128960) * w.getD 11 0),
  ((40320) * w.getD 5 0 + (806400) * w.getD 6 0 + (-7560) * w.getD 10 0 + (-171360) * w.getD 11 0),
  ((2520) * w.getD 2 0 + (-6451200) * w.getD 6 0 + (-22680) * w.getD 7 0 + (-10080) * w.getD 8 0 + (-60480) * w.getD 12 0 + (-20160) * w.getD 13 0),
  ((15120) * w.getD 3 0 + (19353600) * w.getD 6 0 + (-35280) * w.getD 8 0 + (-60480) * w.getD 9 0 + (-35280) * w.getD 12 0 + (-120960) * w.getD 13 0 + (-120960) * w.getD 14 0),
  ((37800) * w.getD 4 0 + (-12096000) * w.getD 6 0 + (-37800) * w.getD 9 0 + (-151200) * w.getD 10 0 + (-18900) * w.getD 13 0 + (-141120) * w.getD 14 0 + (-302400) * w.getD 15 0),
  ((70560) * w.getD 5 0 + (2822400) * w.getD 6 0 + (-30240) * w.getD 10 0 + (-282240) * w.getD 11 0 + (-7560) * w.getD 14 0 + (-120960) * w.getD 15 0 + (-564480) * w.getD 16 0),
  ((-113400) * w.getD 6 0 + (-12600) * w.getD 11 0 + (-1260) * w.getD 15 0 + (-60480) * w.getD 16 0),
  ((-15120) * w.getD 12 0 + (-5040) * w.getD 13 0 + (-47040) * w.getD 17 0 + (-13440) * w.getD 18 0),
  ((-18900) * w.getD 13 0 + (-30240) * w.getD 14 0 + (-17640) * w.getD 17 0 + (-80640) * w.getD 18 0 + (-80640) * w.getD 19 0),
  ((-17640) * w.getD 14 0 + (-75600) * w.getD 15 0 + (-8400) * w.getD 18 0 + (-87360) * w.getD 19 0 + (-201600) * w.getD 20 0),
  ((-11340) * w.getD 15 0 + (-141120) * w.getD 16 0 + (-2520) * w.getD 19 0 + (-67200) * w.getD 20 0),
  ((-11760) * w.getD 17 0 + (-3360) * w.getD 18 0 + (-37800) * w.getD 21 0 + (-10080) * w.getD 22 0),
  ((-12600) * w.getD 18 0 + (-20160) * w.getD 19 0 + (-9450) * w.getD 21 0 + (-57960) * w.getD 22 0 + (-60480) * w.getD 23 0),
  ((-10080) * w.getD 19 0 + (-50400) * w.getD 20 0 + (-3780) * w.getD 22 0 + (-57960) * w.getD 23 0 + (-151200) * w.getD 24 0),
  ((-4200) * w.getD 20 0 + (-630) * w.getD 23 0 + (-37800) * w.getD 24 0),
  ((-9450) * w.getD 21 0 + (-2520) * w.getD 22 0 + (-30240) * w.getD 25 0 + (-8064) * w.getD 26 0),
  ((-8820) * w.getD 22 0 + (-15120) * w.getD 23 0 + (-5040) * w.getD 25 0 + (-42336) * w.getD 26 0 + (-48384) * w.getD 27 0),
  ((-5670) * w.getD 23 0 + (-37800) * w.getD 24 0 + (-1512) * w.getD 26 0 + (-38304) * w.getD 27 0),
  ((-7560) * w.getD 25 0 + (-2016) * w.getD 26 0 + (-23520) * w.getD 28 0 + (-6720) * w.getD 29 0),
  ((-6048) * w.getD 26 0 + (-12096) * w.getD 27 0 + (-2520) * w.getD 28 0 + (-30240) * w.getD 29 0 + (-40320) * w.getD 30 0),
  ((-2520) * w.getD 27 0 + (-420) * w.getD 29 0 + (-23520) * w.getD 30 0),
  ((-5880) * w.getD 28 0 + (-1680) * w.getD 29 0 + (-17280) * w.getD 31 0 + (-5760) * w.getD 32 0),
  ((-3780) * w.getD 29 0 + (-10080) * w.getD 30 0 + (-1080) * w.getD 31 0 + (-20160) * w.getD 32 0),
  ((-4320) * w.getD 31 0 + (-1440) * w.getD 32 0 + (-11340) * w.getD 33 0 + (-5040) * w.getD 34 0),
  ((-1800) * w.getD 32 0 + (-315) * w.getD 33 0 + (-11340) * w.getD 34 0),
  ((-2835) * w.getD 33 0 + (-1260) * w.getD 34 0 + (-5600) * w.getD 35 0),
  ((-1400) * w.getD 35 0)]


/- Put Z = (I - x B/220)⁻¹, Θ = x d/dx, and write Y for the state
vector. If Tⱼ Y = xʲ P⁽ʲ⁾, the differential system suggests
  T₀ = e₀,   Tⱼ₊₁ = Θ Tⱼ + Tⱼ (Z (I+A) - (j+1) I).
Take a degree-31 common denominator d, L = d/2¹⁸, and generate the
scaled rows W₀ = e₀ and Wⱼ = 2¹⁸ Lʲ Tⱼ for j > 0. dW and dT are d
and Θd at t = rad. To apply Θ to a packed polynomial we use ten masks:
mask k selects those slots whose index has binary bit k set. Multiplying
the selected slots by 2ᵏ, summing and subtracting the weighted bias
implements multiplication of each coefficient by its index. -/
private noncomputable def evr (v : List Int) := v.foldr (fun z y => z + (rad : Int)*y) 0
private noncomputable def dW := evr [8573040000000000000000000000,175209804000000000000000000000,253151780544000000000000000000,-21080014511918400000000000000000,-213442570582104960000000000000000,-475955423085089856000000000000000,5572058624204900172800000000000000,52591630557479447616000000000000000,198902330495941220215808000000000000,230131648524304472137420800000000000,-1349744994033372174855086080000000000,-8458917751145299435405664256000000000,-25612225971949703573171014860800000000,-50107381425619539710075424276480000000,-63468879906685484086368669138944000000,-36961482066319571689173837296435200000,43073894580050100530199369754869760000,152050195528207732442990949468471296000,237057605758524739419001685648867328000,256996288803601568499798077018388561920,212855750229847575496656454800554065920,139368541458921090838623602024025948160,73127969346639300349131558667230904320,30855710493395565164419690508603883520,10433868174454511447043035506283642880,2801016436133023519440722544484679680,587396734853456521756439685365760000,93840144315570128092797703217479680,10984242670335806287667528183316480,883816431530152580647163736883200,43429573375754065461528389222400,975443559226386529637986467840]
private noncomputable def dT := evr [0,175209804000000000000000000000,506303561088000000000000000000,-63240043535755200000000000000000,-853770282328419840000000000000000,-2379777115425449280000000000000000,33432351745229401036800000000000000,368141413902356133312000000000000000,1591218643967529761726464000000000000,2071184836718740249236787200000000000,-13497449940333721748550860800000000000,-93048095262598293789462306816000000000,-307346711663396442878052178329600000000,-651395958533054016230980515594240000000,-888564318693596777209161367945216000000,-554422230994793575337607559446528000000,689182313280801608483189916077916160000,2584853323979531451530846140964012032000,4267036903653445309542030341679611904000,4882929487268429801496163463349382676480,4257115004596951509933129096011081318400,2926739370637342907611095642504544911360,1608815325626064607680894290679079895040,709681341348097998781652881697889320960,250412836186908274729032852150807429120,70025410903325587986018063612116992000,15272315106189869565667431819509760000,2533683896520393458505537986871951360,307558794769402576054690789132861440,25630676514374424838767748369612800,1302887201272621963845851676672000,30238750336017982418777580503040]
private noncomputable def widthW (j : Nat) := (31*j+1)*3456
private noncomputable def maskW (j : Nat) : Nat := (1 <<< widthW j)-1
private noncomputable def biasW (j : Nat) : Nat := (maskW j / (rad-1)) <<< 3455
private noncomputable def wval (j w i : Nat) := (w >>> (widthW j * i)) &&& maskW j
private noncomputable def widMask (k : Nat) : Nat :=
 let m := 3456*(1 <<< k)
 (((1 <<< (1024*3456))-1) / ((1 <<< m)+1)) <<< m
private noncomputable def wtW (r : Nat) : Nat :=
  ((r &&& widMask 0) <<< 0) +
  ((r &&& widMask 1) <<< 1) +
  ((r &&& widMask 2) <<< 2) +
  ((r &&& widMask 3) <<< 3) +
  ((r &&& widMask 4) <<< 4) +
  ((r &&& widMask 5) <<< 5) +
  ((r &&& widMask 6) <<< 6) +
  ((r &&& widMask 7) <<< 7) +
  ((r &&& widMask 8) <<< 8) +
  ((r &&& widMask 9) <<< 9)
private noncomputable def wfirst :=
 let t := biasW 0
 1 + t * (((1 <<< (37*3456))-1)/(rad-1))
private noncomputable def wrStep (j w : Nat) : Nat :=
 let v := (List.range 37).map (fun i => (wval j w i : Int) - (biasW j : Int))
 let y := diagSolve (v.map (fun t => 554400 * dW * t))
 let t := mulA y
 let f := (j:Int)*dT + ((j:Int)+1)*dW
 let cell (i : Nat) :=
   let dw : Int := (wtW (wval j w i) : Int) - (wtW (biasW j) : Int)
   let h := t.getD i 0 / 2520 + y.getD i 0 + dW * dw - f * v.getD i 0
   let z := if j = 0 then h else h / 262144
   (z + (biasW (j+1) : Int)).toNat
 let s := widthW (j+1)
 (((((cell 0 + (cell 1 <<< (s*1))) + ((cell 2 + (cell 3 <<< (s*1))) <<< (s*2))) + (((cell 4 + (cell 5 <<< (s*1))) + ((cell 6 + ((cell 7 + (cell 8 <<< (s*1))) <<< (s*1))) <<< (s*2))) <<< (s*4))) + ((((cell 9 + (cell 10 <<< (s*1))) + ((cell 11 + (cell 12 <<< (s*1))) <<< (s*2))) + (((cell 13 + (cell 14 <<< (s*1))) + ((cell 15 + ((cell 16 + (cell 17 <<< (s*1))) <<< (s*1))) <<< (s*2))) <<< (s*4))) <<< (s*9))) + (((((cell 18 + (cell 19 <<< (s*1))) + ((cell 20 + (cell 21 <<< (s*1))) <<< (s*2))) + (((cell 22 + (cell 23 <<< (s*1))) + ((cell 24 + ((cell 25 + (cell 26 <<< (s*1))) <<< (s*1))) <<< (s*2))) <<< (s*4))) + ((((cell 27 + (cell 28 <<< (s*1))) + ((cell 29 + ((cell 30 + (cell 31 <<< (s*1))) <<< (s*1))) <<< (s*2))) + (((cell 32 + (cell 33 <<< (s*1))) + ((cell 34 + ((cell 35 + (cell 36 <<< (s*1))) <<< (s*1))) <<< (s*2))) <<< (s*5))) <<< (s*9))) <<< (s*18)))
private noncomputable def w0 := wfirst
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r1 : {n : Nat // wrStep 0 w0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r2 : {n : Nat // wrStep 1 r1.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r3 : {n : Nat // wrStep 2 r2.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r4 : {n : Nat // wrStep 3 r3.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r5 : {n : Nat // wrStep 4 r4.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r6 : {n : Nat // wrStep 5 r5.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r7 : {n : Nat // wrStep 6 r6.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r8 : {n : Nat // wrStep 7 r7.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r9 : {n : Nat // wrStep 8 r8.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r10 : {n : Nat // wrStep 9 r9.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r11 : {n : Nat // wrStep 10 r10.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r12 : {n : Nat // wrStep 11 r11.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r13 : {n : Nat // wrStep 12 r12.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r14 : {n : Nat // wrStep 13 r13.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r15 : {n : Nat // wrStep 14 r14.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r16 : {n : Nat // wrStep 15 r15.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r17 : {n : Nat // wrStep 16 r16.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r18 : {n : Nat // wrStep 17 r17.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r19 : {n : Nat // wrStep 18 r18.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r20 : {n : Nat // wrStep 19 r19.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r21 : {n : Nat // wrStep 20 r20.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r22 : {n : Nat // wrStep 21 r21.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r23 : {n : Nat // wrStep 22 r22.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r24 : {n : Nat // wrStep 23 r23.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r25 : {n : Nat // wrStep 24 r24.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r26 : {n : Nat // wrStep 25 r25.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def r27 : {n : Nat // wrStep 26 r26.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf


/- The leading coefficient of Koutschan’s operator at 11 t, divided
by 11^372, in ascending powers of t. Restore the powers of 2, 5 and 11
that have been stripped from each integer for compactness. -/
private noncomputable def leadContent : List (Nat × Nat × Nat) :=
 [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(200,287,26),(189,284,26),(187,281,26),(178,276,26),(173,273,26),(170,271,26),(166,268,26),(163,266,28),(163,265,26),(157,263,26),(152,261,26),(149,259,26),(148,257,26),(142,255,26),(140,253,26),(135,252,26),(131,248,26),(130,246,26),(125,245,26),(121,243,26),(119,241,26),(116,239,26),(114,237,26),(111,235,26),(109,233,26),(110,231,27),(105,228,26),(101,226,26),(99,225,26),(98,224,26),(95,222,26),(93,220,26),(92,219,26),(87,219,26),(85,216,27),(83,214,26),(84,212,26),(78,211,28),(78,210,26),(78,209,26),(72,207,26),(70,205,26),(68,204,26),(67,203,26),(65,202,26),(63,201,26),(61,200,26),(60,199,27),(57,198,26),(55,198,26),(53,196,26),(53,195,26),(50,194,26),(49,193,26),(49,192,26),(47,191,26),(45,190,26),(44,189,27),(43,188,26),(42,187,26),(41,186,26),(42,185,26),(40,184,27),(38,184,27),(36,183,26),(36,181,26),(43,180,26),(33,179,26),(32,178,26),(31,177,26),(31,176,26),(34,175,26),(28,174,26),(29,173,26),(27,172,26),(25,171,26),(24,170,26),(23,169,26),(23,168,26),(22,167,26),(22,167,26),(22,165,26),(21,165,26),(19,163,26),(18,162,26),(17,161,26),(17,160,26),(16,159,26),(16,159,27),(15,159,26),(15,156,26),(16,155,26),(18,154,26),(13,153,26),(13,152,26),(15,151,26),(14,150,26),(12,149,26),(11,148,26),(12,147,26),(11,146,26),(12,145,26),(9,146,26),(9,143,26),(9,142,26),(10,141,26),(10,141,26),(9,139,26),(10,138,26),(10,137,26),(9,136,26),(9,135,26),(9,134,26),(12,133,26),(10,132,26),(9,131,26),(10,130,26),(10,129,26),(11,128,26),(11,127,26),(13,126,26),(10,126,26),(13,125,26),(11,123,26),(11,123,26),(13,122,26),(12,120,26),(13,119,26),(13,118,26),(17,118,26),(18,116,26),(13,115,26),(15,114,26),(14,113,26),(12,113,26),(12,112,26),(12,111,26),(13,109,27),(13,108,26),(12,107,26),(13,107,26),(13,105,26),(12,104,27),(12,103,26),(12,102,26),(16,101,26),(13,101,26),(12,99,26),(13,99,26),(13,97,26),(13,96,26),(13,95,26),(13,95,26),(13,93,27),(14,92,26),(13,91,26),(15,90,26),(14,92,26),(13,88,26),(13,88,26),(13,88,26),(14,85,26),(13,84,26),(13,83,26),(13,82,26),(16,83,26),(11,80,26),(11,79,26),(11,78,26),(12,77,26),(12,76,27),(11,76,26),(12,74,27),(12,73,26),(11,72,27),(11,71,26),(11,70,26),(14,69,26),(12,68,26),(11,67,26),(12,66,27),(12,65,26),(15,65,27),(14,64,26),(13,63,26),(12,63,26),(14,62,26),(16,61,26),(13,60,26),(14,59,26),(13,58,27),(13,57,27),(13,57,26),(16,56,26),(15,56,26),(13,54,26),(16,54,27),(14,53,27),(12,52,26),(12,51,26),(12,50,26),(13,49,26),(13,49,26),(12,49,26),(13,48,26),(13,47,26),(12,45,26),(12,45,26),(12,44,26),(17,43,26),(13,42,26),(12,41,27),(13,41,26),(13,41,26),(13,39,27),(13,38,26),(13,37,26),(13,37,26),(14,36,26),(13,35,26),(17,34,26),(15,33,26),(13,33,26),(13,32,26),(13,31,26),(13,31,26),(12,29,26),(14,29,26),(12,28,26),(13,27,26),(10,26,26),(10,25,26),(10,25,26),(11,25,28),(11,23,26),(10,22,26),(11,21,26),(11,21,26),(10,20,26),(10,20,26),(10,18,27),(13,17,26),(11,17,26),(10,16,26),(11,15,26),(11,14,26),(12,13,26),(12,13,26),(13,13,26),(11,12,26),(15,11,26),(12,10,26),(12,10,26),(16,10,26),(15,10,26),(13,10,26),(13,9,27),(21,9,26),(16,8,26),(13,8,26),(15,7,26),(14,6,26),(12,6,26),(12,5,27),(12,5,26),(13,4,26),(13,3,26),(12,3,26),(13,3,26),(13,3,26),(12,3,26),(12,2,26),(12,3,26),(16,2,26),(13,2,26),(12,2,26),(13,1,26),(13,2,26),(13,1,26),(13,1,26),(13,1,26),(13,0,28),(14,2,26),(13,0,26),(15,3,26),(14,1,26),(13,0,26),(13,1,26),(13,0,26),(14,0,26),(13,0,26),(13,0,26),(13,0,26),(15,0,26),(11,1,26),(11,0,26),(11,1,26),(12,0,26),(12,0,27),(11,0,26),(12,1,26),(12,0,26),(11,0,26),(11,0,26),(11,0,26),(14,0,26),(12,1,26),(11,2,26),(12,0,26),(12,0,26),(14,1,26),(15,1,26),(13,0,26),(12,0,26),(14,0,26),(14,0,26),(13,0,26),(14,0,26),(13,0,27),(13,0,26),(13,0,26),(16,0,26),(15,0,26),(13,1,26),(20,0,26),(14,0,26),(12,0,27),(12,1,26),(12,1,26),(13,1,26),(13,0,26),(12,0,27),(13,0,26),(13,2,26),(12,1,26),(12,0,26),(12,0,26),(20,0,26),(13,0,26),(12,0,26),(13,1,26),(13,0,26),(13,0,26),(13,1,26),(13,1,26),(13,1,26),(14,0,26),(13,0,26),(16,1,26),(13,0,26),(14,0,26),(13,0,26),(13,1,26),(12,0,26),(11,0,26),(12,0,26),(11,0,26),(12,0,26),(9,1,26),(9,0,26),(9,0,26),(10,1,26),(10,0,26),(9,0,28),(10,0,27),(10,0,27),(9,1,27),(9,0,27),(9,0,27),(12,0,27),(10,2,27),(9,0,27),(10,1,27),(10,0,27),(11,0,28),(11,0,28),(15,1,28),(10,0,29),(13,2,31),(11,1,31),(11,1,31),(13,1,32),(12,1,33),(18,1,34),(14,1,34),(20,1,35),(18,2,36),(21,1,37)]
private noncomputable def leadCore : List Int :=
 [0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  -0x151e7c01498a13ec1bb675606d0cacd67b824badeb3749bf955b24f899257db6451d8e4e0d1110f00d08dca27001fa9bf,
  0xca8e6810eb170404e68c8081b1733bbbfbe104c71c2b3c7b63058d25d8e29bc823f1615eafead888e9b6ed302a08d8cb11eb0bb1,
  -0x156ec00450a215abf6315437e2049735fef69c60d9aa6cc07e1a00f8fa9746510ed42a7fa21a6cd3139cd9d95197899cb0154a3db7d7fab,
  0x2ba88904081ebeb4b7501addee6c74ea7685a748e37abe5c4d7ed4533e20ee62425f8975bfb2559e55c954b440de44a31def23e20ce45bd40e9687b,
  0xa4f0a9eb6ab1dde39ad60168eabc41ec3f73f3bd396e310612443973bbdf770066ac4e2a8a3961a8074c4348451703138aecd7cf24ddb00b9e75dd86d9ff1,
  0x463a5431e9306a2e0e28e2e24224ce5fafb1f00caac6aee4d4ba462e65f343a9f6bf4d307a547080a0ddd0d0beab0a38566c61f756d031543be1e372d7ca2bcb3,
  0x6770e2b6a2ed9b61e68b4d0b269346092eb600fb1935ea1d4a0b55fb377ee7cbea8f17f2550ac4d7218c4e0f4709d3c0cb281ced630c12f3587b93dced94c48c5ba76fd7,
  0x4fe6bf53ebc915a7a9f8b6debe1d2cde0626dbf13f62bfaf783fd6a36ad1c0e0bca3c12755ef36e2dee9160ede5fad1bf2601777ecb15d4b9cd034bb6a0985bb8a1880553ab,
  0x113b0ba915ea4e3e2d83003a3257cfff24bfcbc725c1bb15f646b9e6fa7683605d131a2bfe4f90d2e9440b6f7f18ebeb589f97b5796ab6f512ba9516bd8708da1193864e7d3d8ab9,
  0x74d349d8d6342c485cc5ebdcb670d6963ba93c1939eb3369fd218efca9f77d3ef267e31158d71997e59baf1348f55dc1e7a554bbf39f990bbeb79f51c2e2d73c9f260a3528815ccdd08b7,
  -0xb9eca55d7e758b119a33f6ee60617aa47e10d00b07e1aaa5e782e783ef50bab4506e58a6bd9eed40a18a086f436d11ea2cc634a41a1ed76d3740dda4667dbcaed3df01467b3475f3ba07060a69,
  -0x1c8adf8ad5db349c3640496651033f85b5a1bf9b1a204da2aeb873ab828d152824ac7b228b735d5fdb29ad713a8a5e436c4f5dafcd67e14b0990b5e994aecea54bb957ffd0b86941a9a20640f6241,
  -0x756e0b0dcfe1ed1462d8345b0d12c0c5f6d8eb7c0b29e1b4e7beaed768cd64ed50c4ad9572069ef94603c1d887bf83366520efca0dfe412533ca44d9aa4a444434c00c32f6844943f7742726a915e87529,
  -0xb8634d85d9c83879c9736210d614a0671f4eeb6d126a53a5fdda315719720de98c9393b449dbbd030f785455f1f0ee7270d3fba41a763a7a0261dd07a9edf961478eb794544690448e5bcdbb16ab3b34be1f59,
  -0x23e9d31bfbd59b30d22e5c5e47fdc30a0194eefafa15ede6ef0da949e07d09610707188de3a79882021f99f486ac5b5a226f813df4be4d6db3a169f6a003dd10e5524fc484eaf60106b4f3d9d082e904666ab87289,
  0x1202b0cd6dd98317f55b5036a16a167eb4c2c19e72107b8e2c62a075376785c7c5008acc4e1b63349631c82a10834fff9ac2c8646a644862ed5fec356d90fb3761909203573fff303c5f5bd6e363edd25bd77e36856f2771,
  -0xb486bf6578179e51e62f11e62901830a554238e01babd9edaf07d75b9c2cf53ebd8a3c4345e52b6a6442fe0d49b8a4066f63b19bf0983e3a03478deec69919c9fd6e07a191d26db990184666c67532a4111ca03b6cdc7239d008d,
  0x1575ab16079486e19928988b2500aa2239c7de6db63f82cb3791b3341074fe5631b68bf4810e0083c0479e6ad4994f57ce9f795ccebace013024bc74371da04edba9840647662d14e9a9cb53e48f5776f1306a561441c3e549d42c6f3,
  0x24130560396fa34858f4fe3a20e81f8814f481d3be7e9964098da5193965582b5e8f760fb86594a17d09241391a6860c546c196d0507b205ff0bad5bc65d34b721ac4c17d8474d425d243716cf49c7e35247737c4fc258fb65fda89d7f7e7,
  0x7791176848d07be1ef10105535ed9d5c388ff539180899d0a1158dbcda3d9e791f91b7fb3466614bab258295b6cbc0f9641acac508ecb86435a257c6ff55e80b56ef27d26886f6ed81329c96ef7462eee7d0e40307a31536a764c81937c474cc3,
  0x32ff53dac346120fa4d7ca69957c1056f5b98944a383b3fda3c750c2a8536c67548f725b4800bf4b038e7e60f43690abca649303a951c127e5d3c488e5d0d6c1465f0d0bf45facffb933cc7c577a436ff02de96c96e2095a93ca62f150fe7af21379f,
  0x2a7dc83845658a2d60650b357445daff7041adf47ca64d56fb33ae8c311faeac24ff20eb9ea4301e3f2e117cab07a4e33fd7374aef55235a4dd4f67cea61a47ee24003bb56ec15e3668daa0d75f89f22f4979f1d39c92f98e43285f9e67e20f06914abbe1,
  0x21cf4c990a459753752b873f30e6a14b0bc5edee79bec5324140fdd4cb47708120abddcbc3d9ce5efb13a29886771d1bfdc7465d87329abc9c273735add2f69e5e9987f4ce58601d1331d5cac18a09fad35380f56f354a036b670599f2375ada657a7d93d83d,
  -0x17e93388cc3840fe2b809190b5075090821e31bc09e40aea534fda06dfcd437d6c239403763d6aea09a386523e39a5afe449a3a8809e0927cbe661e2e46c93e17961b86fa62c1eafa3de7393b4ff72a70d47c497e6653778305e5d36a37452a3798d001e637aa589,
  -0x8d0c6c9519c5b59cfff80ebe57e32354824e7304badda613fe804d10e94f43a0293d2f0b9b53af92329c7a34368efccc80c7bed74c9a72cc5ab641e8a5322fb1b670b90c1774206e88f1705e23dcd92e3f1c7654fdaf928b069fb22050f5cce70257fc071545b3f72cb,
  -0x11760daa5221860e4ab14be9421dbe6c48b743d23284df054fb7a7bb563c41e4a27d217b1fa98f0531766fe208ac55f222a561f14613f334044071312a9c8ed0035ca180ce2b4b60cfa1975f179a2163a9f43cb64826027ec5ccc4a4b4a1e0d0f21a6df4d939831cf27259,
  -0xc3bc87c9dd3a6cc6ca428447bc41d0f460cc01df84adbbd80af88e4ea9262a25554f76a0c3f4484fa88782dbb9d88719f6982278d9e910ab049d95ee4c99d2e4821e001cafee2b7ec99a41e5452cf5af7e048a5aa7d1aa9d1ebede44325ec162ffb9a11ac15e6644276aeca3985,
  -0x1693b016897edbb961a1986dd73624bad090bf48b36e31af7e46091c7abb43470903b871f1e306aff211beac04f2be81d8287dfdba59b54d8a0885d46137bc88992057089734cb29b736f2454f9402eb0cba36c76ac77a1766c2cca96abe3fcd21d168a8c377bcb7524d3e2345d4f13f,
  -0x14c5940d160ec380e67c9a17e94f79e4b39de6375d69c844010466eb19d8a005c8f1bd408ddc452d8954d777018f0e55ee7d613ac0a34f132891988bbc78e5344ea3fbd57ece43d48fd1ed84bf61f0870446e2b6682539551ffa8e3e857db3dfcf7ed1c94a403bf6d6c77da8553d0e093a3,
  -0x78486cba60e4b1e83b3bcce898eb97608fca6826fddeef476a01650da2ec891e69a2035d0204960544e756af5f4168ab57a5ead9e17f551459a4f52174c5354634439c8e1d71c6f265916a91a33b2fcda5c13a0df87591571c0db078379cf11c3b7a85cfdc04b8c1d7f7031a036625ca28cfb,
  -0x2f4e77cc7bb98f074fdcb4351968f724faec609cd3b903f833ffb44107607d0cc2f0615ef976eb32852c36ef1b0eb436ec9c25fb933a03584d3b2fb05d59524460646600b7e162e6e9f0e5fa68aee66855f9f238a7ba1bed3d62ee08b2545b23f8ec357db2231c7e386ebc664522dff987eb3fec3,
  -0x78985d889e8b4c22c0108e0d9df303c3a5f10e3f41a86c198c63affab09db87259af9bd791973e6af7f586fc27e1e00ab8080e33a33e5b3a328d77c5c4f6a76fbc6456dfd211826cdae73157a5a383689113259db937223fe40797c41d8a04ea812004862434af425aec6c6784bc6bbe0539873a951f,
  -0x14dae6218b6acf8aa8ea2cedb2fabddc63a28a7c3bc20b8ba010d29361d495f6c91bda48c7a550db1b05cd70e34f5c6402f8b37d3c8162613e487b824e77a71bb79b275106016637013466bd76009136e10db9aa5ee4a28f3cfdd16a4d14ce76006c4098945a41d26fe87f53766534c4133fa534da265e7,
  -0x6ba20153a8c706e08f179624638da9238133942fd54d4c16be773c3bd66004d0c01e0e10fc1613227c3de54b6f789c03b18ecf7bcba36d74358966ba0c68a1506d14f54bb607492b67d39fff92920640bbc376ec327bf2dd657006508679842d6b3bc83715d8d53cef5c874121c0fdb994f6bcae8a50c1f49,
  -0x10e2fa95cf3c40f02ee7a2c8076faa280e04214b5b5fcc4f1099386f5be37038cac86c1f34ee16fd31bcd0a9201eed07ff6ddc212623d7cd8cc54254f6a17d3639a1cfbfdcea9808d7c43a7a4eafd12b5476d8d27eb792a02f43e70bcff3e5e45d0a7598c658dcd47cf60937b10adc785dfb785ca703d69278bd,
  0x274edcae5757faa02e5bd28dc5e51093d7232bc56c87533c9ab9e22dace8f31d00537e7b49e0156bab5bf5cb12774f10f262a59c77204e4ef8be2ddff36a71cdef625d2bc945f8740eff92c5a4edc19a28878faf8d18297f4bd3ebbdaf2ed1930ddc06f060e4b9eb21b740cc8e974fdc670e642d63c26e5c435c6cd9,
  0x12fd264966dd7c132edf475c18cd60771693823d6b9a179581c0467664bdd27da47e47c73d22c3a2baf76ca529b0d1b1fbb87d676a3b8601179102d28794a0249cd7b0bf05dd1b6a449fef25fa644053bdff9ce08c80cfbfc8dfe2264b0c688d1ab2660cb4c2ae5f2311d229886d59393acb284fa985b9e66007714ccf1,
  0x13aae57f8d686c443ecffbb30b574208cbd599abb68a5d5084117aaa9219ce137c3c33f7d51e15ffce55654e7fa28e78c591ae5db442f5c2aa545897785cc173e6cdaeea478a931fa3e1e9704ea5d22873fda63b9939e253e479f8398430e079c1ba860cb6925e680fe6a633639f81321286795fdcbcda7f6f347c8f4ac83,
  0xe80ce2f9ee2aec445b6074ec57cd5f4d25322f740f93a0a466c19fb72ba1762b3a5660302dc8ea6f3d85ef185b591e067b2f5b2a6af92dbabec99d9686dc75b75b11388f814713657c016845e97f94e9d969757a257e0c1ff715ff0a883d281fd4e4df3e4d55571fcac8920cb3886dc8a10a4b9b693a911c8c9624d33573d643,
  0x13d3425854487ef0f45b8f8f1a3e81420551cc9579535191c0fdee0b17d375d8eb51771f5bda896d0a09b91a13860aaf0a6b076bdc38a81cfbdc23380300399a0c44c67b6f95c36f20fe57b251e265210fa15d491eafb0f53e1319c15bfd5ed409be538e19208af3edaa617c9a124a8f8bf085a874f5b019830a04d567051f938b5,
  0x21b1b2e78ea0c0b058136ac5f258da61d6238a83a3302d10d4a97f2d356110836cbec2320240aa36c5695a023365dcb32c320dffa1d23982661b530b33fcbaedcfc73f3ecae34e7bffafe5e5fe0da626129384a327450117499611d0ccb86063773b223c492c5c275f4551ea16a561fb0090698cca1963f9395d6fffa93bbd2698902d5,
  0x38ba95173b40e6b4885bbb2c54dd139dbc601086e44e58f4a680a4d7f23ceb500db57eb2f46537cfaf88702c478ed8c0318df60c20c9ac266b3e2dc039044af6fd9b0cfb3cf4d25061332fdcdafed547922ac71ed96f17d06f5e4bbbe0dee07ef1ac6406799d23cb73184dda9fc5e7f75204feca42857ac9d62637acb21ac21d45497dca41,
  0x10ae9863b812b0708344232832081706afa83e73082c2e0a7e6b6b188ea95080cf43574800435f5d8e45eae89a814f1128dd9b44774d956864f0806b58d3bb2f6ad9c9c82a0bf75a564af9a154766fc2758c26d56fae87c31a9dfefda08f854ff685f670f154ec104077c11f0c769a645892bb3205c14908b77af8f2b64e4a74375af8b46c837,
  0x203390255f4f054c2cdac47098a2d1f5d383a6662db98849cbc0ce2207c1949fd1b972092430b91a3124627738102171a754118ad70a4e6994209f3059a17a5fdce2129a8580ffc0a2fff82b3a9afd31cbd83210e65a7baf7070b882b9e01019c54197cbaf15b3a3fc07be5943010ba10e984ea28fd3ad8f971360897a6c6060be169e6f6a06aad,
  0x68fed77ee2f2b51fe2918d64afc6bfc17448a0443d2fc5cc6f9da03a9d2d88fc2588a561f6c2e4bb326e006a81f4c051cdd78629ec3a20e6b704fc1c102b79077ace6279614b589601301c12a274fc53b3aec986060b4cd8cb08089afb24966e0e152744780433c2cabef9ffe621be517da9fc6fc1700a374595b594c8b973b18e8a522dbc56aee55,
  0x140b1d1589fd05d4365673364ecbc4628e7814a1bfa6229c14d84bedd9098639ac509d0a4d53bea4e25f34ee8ed250e9848d495fdc418188c8bfbd2fce05c452953dd5858ceb5a28f8dd504ef643f8795e3e6055f612f56f1619f18354edaf47d3a87b5ecf87c89dd034779898b48f3c59360d35846504996af326e539a826f2be19a93601b751d6f8f7,
  0x42a23a30a83b8ae8418b94c8eec9ed98aaa175b7781d1937df2cd3e639d93ed3b0da0e811d2647334c45bba6571f230d4954326940f377bb27b7b4e9ffb4ddd34a5a655c7bb4d6acc63142beabe2cffca0d03e4022f352209af4cd462f9df119fd508fc49ce2835ed01967aaa6bd58b18cd962964704e3337b8386abbe667a5cf7531a08ba9d8e85e4126d,
  0xba5e0d266fc464bee8f1fb52a206fee07220ad851746d0f867f0ee98fb99d7fedded6c702ab0990ad40bbe253d9a1ed180335a67ee60a0f4650ad098f0a5f06db2b80b12629b4f4895cba308d84a66417ffe7c0adcea7bda844fe98fbb30aa740d944a9d8c722363993368faecfa2c7b6e4b93f58aca59a866e41fda4bbe3aa5f24da187801374fd91de8e9,
  0x4148a49670b3049c3a4610dc11d3e268f6b621f933a157ddd82fa6b65dbd57cb1aec0632943bb5a2fe729207ca46ba6e8c98d091ff2b924a925b42cd97ef4fefa7745e5bf3537fc849739152d25aea5b3a50bbbee5d3cb3b28565f6cd9b55f5f1a38cd3f56cce3adbb1947177ce8242ac0b0401678f126c3ef1e1f272c80ab19e3cf91c45c00b15f25c6c0b89db,
  0x3330c9a1ed217b3aabf36f81dc8432021a4960f46acffa3ef6d60fe8424fba8e6ec32e391b9aa4647192cdf0c6d0a52e66f0f40540dd78ef62f602315776e8e8d1168229e5104dc0ea13f6697f796fec73eaf596278fe72929d272c328640c5dee11f221e1aed8d6589578895c4145ff84cf42cf088277214f73922063a7cdd6bf9df5cea807696897f6248426205,
  0x39cc9dad2430cc280d6e0a115649b132485a686f6c322fddcd32437fb21bf600dc0f681ce40643f01fc16a2270d8e0ce8d22d2586af045d3abf2d831195f7d2da140f23c16c3b4d210d41780a7f63ba7cc4a2d1dad4122a85204ca40238acf453d617a78cd8f8d558c072edc5fa0fe67aa4e5f78a06075cd72dc6b246ea1b0b09b8326c0f16e1739ccc05d267bc79aa3,
  0x2f92b3dd1524f9f197de8b3cffa9a6b33f50e723b211f631244d62a1b05e256b753cb1e872f6460e3813ecee548ed0f3986efc125837b1ab1ef27d7fe6e7d6dd8ab0e81699519059eb2cd149a16f7486dd53855805fed6ac2a843dce76a8194dfccb9b8b883b9cd49c76bb67b3fe3d11660bec675ccc7f0b29c8000a838b14b203aeb494d2c11298f02da6235dd3bfc04d,
  0x11df73bc93b8e5c73482083df96f89b565c2d8b47eee97fdb730b0d612fdf655fe336ac2e2a3d39b711dd6d2370b3867b1fa086aa79fb959e3e14264c88e5c1994c6f0c023219f5e093f29187845c8cbaf6ff68df3fe71f413d9292971601518ae36b48e0b9939d3dccb141e4d6fff9c6811789a89de1a66c7469b62a02ffaab91024787ac838a3e2edd4881e3ea16ccce9b1,
  0x18d08b89cc9832b565a107a2333b36f88dea73ba7134da8f1a0318b9cd849d5ae75f340c374ceb7a6c8a9d78c53119103bc2933c40d4399c807c307e62cde6f6810fa2220ec0da4f82312212f5a0e82f51268c95c4b208f512c5590d9c8b26351265c3bcc81618dac46b56df7175b2995b20a34852d7d54298974ebe97d3dee367b0f43becee74621094b2ffb908a13cd0afb35,
  0x1047cf0567e7a851e76840489e163ca60114d0c0d349e888d47f641f6d9c48fdf518d76f38160b397224614ada30f174779525e5068551c89ba59e3c510f93356745ad065309a437a83973e53c25163c86b43a424afecd04f8cc60a178a0046659e1025893daefff5f560c9ab02db52bb15b7d117971781a37ba9b9fb70707a26aa42812ef5d34242e6fb8db1d65db088d538deb3,
  0x29778fb7bd9c6325c5ff9e795a515d40441a7c49baa2a49f7d2b279bedb99fadb07923dceab95db8578ddebf9913f949fddecfc9dcb68abeb8091aa8cadcef4347147969cb275fa5e128dd00791b2e65eb366dabeb35e84f4f6ad930da2fbcd8d10e94530c41c2009c9d8cb77ef827e15fb5d0e729325fef453176c43c57d2135646afc3b0f4a25e208410a6c82ad20b5830875b663,
  0x67b4c6a85e222916575155a38e801b7421e66276f719528238b3b7f847d9e9cd055bf6045ebd8b2f76921af2f53c6ae704da464f5c7b1a5738e519a61457857923a6c5e0fd615a036f51503612c3f5ddb33ac1c757ce7dbdb916a6df98790cad0bb738781077cb55e7c9d159f7c84981104dc89927f691eb700c664052979e7793a1d34e7e5b0c4e1ac3b700c8140f4db21bcb00a6141,
  0xb5c3edb79df2e2bc04a98dd4d570b69aef90817134e0a93cdcdb0fbd542e35eb0722effad381aef4353ff81029de3f52925c62fa9c7d5ab8be97dd3549847af32b5eb6f6833b6c30304d804c62314a5fbaf5166626fb6b4b090253833775acdb9cd02a3dcc1db859f29e5ef2aef6ffdced033d10dc9cfa3f5b959db50fe39bd0cb8b86cb8641b575620d8ad5ab9488404e0b66a8428237,
  0x8b0edabdd29bbef764ea24488f8ee289e6b09580570eff4e7c881a51acedf23f6db21859c4a9906667f583256e17ba57cc0599f088179dc39af67dec6a29195a864ff9d4cf1c98363c9afa52d52b548755b9194cd8a43132c47e3ca72de2287d1332ca6d35bd960e62701cb8d2054778cd03c79de3f639e81e1ee8ddf5634a601ec5d538eab9d13efe24976f9322ec2b520a50102d0c8100d,
  0x88133827a57d299be3a82bf02a2b1ff61b51797a63cb26e1315adfe9229729aebd8a45e52a95997182bd4af780ae1285a01686573d65f657ddcce73c73b259f802e4cc99e98f5be3e3582f1c8eaf16bfd08fd9f93e7bb3cfd511af4bda78b573e06d6234eb2a2e88c2a602dd9c7cbf9d2dfd8bcad39e2dfca268033f81082213a107cd370b46f177a1e363770e02894f9737cba514b9fcce0cd,
  0x6f890d618647cbe221caf8704100c517b8675375dd205a4594ab4990e876a41417a7f2e74c2f3fedddd163813e3cb09870753e39da4b9bf3e2e0b6bf36578ce60a2cfe3930fbf3ea1d97bad42525a1bb144eff5404e73d61eeb0e455aa1a4b671c81dbac41d443dcb60ed6162cdf6dc7c78e8287edc06522833d0cc7183e7b20581fd38c67bbb2324a5feb47dafc9c7fe4e7e8439669cda9a3fc5,
  0x122d2f1ae20d459afddaf2e751c2a7727d102c00bcc1be3b4b5247c6c3e992e6dd9c84063b7d32ee97e4d18cd67a4598eda4588666349c18056b01eb7ff214a7bde05f14dedca17005fb9b3777c42f4fd8d09ce92fd1bfca2d16034e6893212730d51abe9eeafc94369952f4b3163317771659f01fb6fe2fb22c42267ab7ae92c96f05da0cd170e0bd35a4198eddf300c7a518ccc4b6375c4f1056b,
  0x1ab4f083b8226ce199059620b18d80f5b69b9150c31ac33d3d289d46e10756551e631092aaf88a367996d861ddba4147fcd6d2ffa749ba636257f375c61f40a3ef2b746fd1f093c1b4e4941f4bb881e7fb5da741c048e46777c9aa28f7174ee4001c8096a575e769d43e72ec52f597b34c9ee568cc0cc8420221372fea470eda88d72094a6156178ed9d8a3902c351c37ba7e1bbcf30d1969d744f1d,
  0x5f76ee25178c0067de13cc0d955c62923c8bbf3bfa79a93b7d80fb8dd3f73b3409be2a4e4a4c129a073873d1b1a011bac4d78fa2476fb9f0b8bd3fb961ff87db8dd814585608ce1947054ec373b95f3c1cb52e0840f598a2143cd8398edab564cdd06e339ffe55f0ada8eee83270c0e3551fd0dbb9723303c91260984adaa29300f08b1ab516532a477232865690cf1cf958320b309afdf35130dc571,
  0xc0d4e97cb4a87eb0a951ff897b0ed7b7ed746a5db4a353a123a0dc2d4c0ed215bbb147fc470ce4638e12879688a8854467b86779d07bb56a6d3736fe28de03ebf949bedb52f766a5114d4fdf8e5ef88b8116c8477555d25ff4211cf7ba452d3e7f0cbdd48dac34a473b4950480de7f930d27eb2b384e2283c1777b500925d9a5efb76954a09bec751df46851f908a903fd9308026640e260f7cac524965d,
  0x39bb653a5077ce4d431b91fa67e9e067fa5b02ef6c83dd25e4ca92ac08e52ab9da0a6b1d71d80415cf35b016fab9ac3a9d82bbc033156cf435cea701707c1371377ec4b85d4fc90fe8eec17ae08d99437b02ee7d790b22cb0c2f3cf22b9b881d25610c727dfed727adc6860f0d562ba3476e2259696ab9d827c0271d17cc0b3d377a5106dd54675f14fd888724e47a97cb4867105a49d5c341d139c4a0b92bd,
  0x57a34a750dc54b945a7ac283c87b723dd395579e5e88e2ccc2d9bf6aa2bcf3149524d92121db73664e76fed31483b62b0a65a1e9a7b83b4ea14113d06c813949383d4ca0347ea543e5fae051051a311bf6fcd51403eadaf836935af4d49e7cb3945cd8b87054b7929d8b8bda4a0d74850a3fa8b0c924a6ceb1d778412474d6409180b1ea78ceee56f13afc8a148ba75b4bfe39693f402e27f06197fd32a8c73,
  0xd3fa34bd76ee3599df6201ba8504c2245d497a974d6eec084076cf569690345cc89a4f3da1a14619263a183c63a0aaa5f038a8e7ffbba127946916b2c987f934f17c45d08b63c53c8c7d367425cae296dd6613e8896b6d870185d93305839b296562b63604f3748e80ac0f6a8711a9e153a0a65fc2e5c772270ae94d932b6ce4f457812a56db6587e2bbf7fbb3044f1ea52433c844e7e5b4ae9f135325cfa46b27d,
  0xd624d366a82e350287421396b348256438c8132d39ddd6e301502798ca95206810776e06b7192d0c32df35b088c5c67eb23fd3aceaf4347d5026157803dcebacf6eb7d75ecc53fa9a456505a30c1eb88b0c7c6352a177ee7ae52b955f6ed2a987d960b28cbf410a9ab495b6bb8de30e6cac796ff96f6a167930b92b4ec34c4a87f09577cdbc45c01f025a73e77b869440bb694114072f92aaedae82e8e52ef0585d17,
  0xbb0880749828d9a52624919339d2608c8e2993f06a87559cd07fc451cd731f5791170938099856003c9aa270293da0f9d3a7da39916800e5d5c3ca9972dce8b04fa87207cd070440e22d93afc1627d7cf039c8f57209fec3f279f7a868412cc8dcf5f3ce8a8d5f8bd4391474513f8385d22c945558b6b29fd06d1deccd3dded6878cf6e5d51893938ef846689aea50bc7c0bba3f29bd7d7e27ca1b47b8b47d26018eee5,
  0x48502e8c3657ff4ab10a1b99c161d28c644c6e03c2cbb0bf4f32fc06da6759e277131b1990f34eaa8337ceacffbac183cdbc2a0bfbd88edb29803ba8360a697e6de99fbb0e35861cd6c6e7f284075152905c6b70fd440df461c4c62a609d4e91f6cbfb083eb698fd9de32720f6a93bf0408367b2cf785f475d36c6427e5d803ecffebc7296fdcc9085efa4f7ff338e8b3ec1962b6e3c09dc7999c5d18992e0448ac59a377,
  0x325e5e1b808cb25c7ced55af2e450f6a3abf50242652aea0c106feadd0d7efac99e2dc26eb0b5848d3c123b1993b8d5eee54384e537a336e2be8d954f31e0db2ef6ebf7e6516d85e49d167522e56d073f2025b82f7ed08a0205a251e1fac68ee937caf07552380685ae540de8614a628f6f66ee0935e30046a3639b42e5dc9a3b1f78f19fa90a3f4f160bce52d3941659ebfd4d3b5649527268d5ebc9d1759f91b4914e6f9,
  0x400952c12909d42a7f2e5e41ae7cfc1e454cb5760e8511910ed82a5169da400bd8165b8cdfdd967375f0d7188e708f09a06377f005c1597c0d9a2b1726213f6302f26db2a8c0edc8c812321af2d8207741dbcfef3a5886ec57086b82cdad1643d4a2dd18ce59192bb97feae88a1411196d2e34cae24861d27209357f2333ea25410ebc2396f6c25c308f4735c7b42e6942be0c50c48edc9c057d9334d39a83581e1839dac213f,
  0x960cce2eb8d6e01da23c1e8c135d0b5cd2cfe02827ac300177203f129a5e20a9f94be1b2c55c9332d561fc16361eea6d0ff78b45ca395c1cb68568ee98ce13cf5066058a481b410655944053d80993f35aa9637db75d692143023db26a5e1a545f0369a2c52a79e42796e4b2d6812c1d1571bb1008fe63488034bc4b2a03df19e9f752d20882d069bb13a00747249e96d29b2325f70fc22651af74908753aff6c49376c2f3c15b,
  0xa2fac99d736df514b624969301d60ee3cc3682c3685001a18c32bec004e418f8977cbbdfaab4f1c1407b9730bfe90852c22ac094c9cf71a79bfcec5b36360f217373156d36af953151220281e16027ffc6a2ec09d3edd9ab88afbb46bd466c223c09a142945db43271b0b31c1ccffcc9ce2b229dec53e4ed5eb911d379611fc0a5be087f9db5aeb78780bc174b8c18910ba7cfc0a5c301610ef756b4f06071d5e5b7f14bc9779a5f,
  0xa44382a6f8f027ec7be62ff36aa13f028139c4851e1ad548f0aa9c7eadc941efad381d7d0c30c5ac66400ed7c2bfd43b57e37742b82c4ebadb21fa6247fdf7e6ce76fa36d62450cd2cb47ed2559033b7573b29b013fd16c07bf0452cf926e5e087953e02de42fe6ee135ef95855009b03fca427ff9dd0fe675e31ce0bda050447999e7aaab43fd36ba78cec8dda1047390b265a7e9b7ef712d2c876c2d80e8ec43af6075637fe3284f,
  0x4c4878032906752906615641bd859bae5357d0418f88f5dcc445ea571e56c8029c132f4d6a93c5d21720618b117793d4aa81172f2ea388a82f0808c816182ae4626a0129dd74dad9c9796aee37dc5f2789c865c29cc5eef959ac74312624ed424699bb0b0f830c21e9def2fca9b4fb12ae4ad9f2b4af920bfc49c03c88fc36fd4c8e412942efee87efe4da48c6b947f42dd7d5cfce3c907c0b0d4c81de4490c5fdaedc46674701dff895,
  0x1ffbc260a21a89f47ef92406626bb7ec038440b440b056b557de85205d7fe85c7d6f9816f692d08802ffb8edfc0b8cbecf294341656cc836834e3f1ff38bce0e1a817c9fd48ccea997d5ab370a0e2febbae32fbef6b5bf3d3219985143170652e1a44422cb4e0ee927d1b2543b565b3f61a32e4ff65446cfbcadad8b6925d0992b63bd388ec41856a45af5c93fcee5d1e3b3504f577b92c60ed3dcef2884b180e083c7a0cdf6fcc81688c5,
  0x5c10fdd929eab18ff426ea84eca0f709a6c15bb9f5b75a050b7b4a62a4e2f1e23d332ca343e75e7f1ec003e135e8d59acd74c78711f383633327d6ffaa343a3f559768d8f7e402a4993103552ccc7216b9bcd4510a6c16c8c9b9ed657cf03c9d9931ab3a1a0fff7ef8dd0f5045ea60e892ee79234abff7db4b1c3591d272f65d93505f90fccd7f75982282359694259c50afb921996a3ba8188f069c9077f0f1e7f166cd96bff2b7742e43f,
  0x184d6d49abd7d386f7f9e065dfae9ac32649ca2798cc8a6041e1e1295332cb46438c96e21a799ed79b783ee591b12290be24d6bba0ef1d836a93ac41faa62b15f09f70d1670ee2d02b6ea3d7c2fb7db4be9ecae88750ad32e8e3caa37b0ff8e2918106b39709ea35cb5919af6bac87d4b67fad2eaf0e52904828c9d896c2d1c582b2b4eac1a86d5aefd483870f6bf7045115a79292a450443e552c40806e999b253f036d61ab8e30b541ff70b,
  0x13784660095b6ca8f4cb30b2248f443efa354db0b232c348f9eeefd896ae4643d2877204ee466d31066e5e25b2569f385ca227bfb44913011ed3a49afcebc2ceedfd69da3d75ba4d47fcf5f9cab0ef52482e59a81a9a5a96a0268f9f42461339edf07ba9631d8b1df0ef89b379fad9990ae7cc696c59849b4811e01b5a128e623ff304231a26402c84d46e17a2539b2e9ff4e4bd7d55a513f289d18bd3caa84f1bd92124576d675bfeeeca1b7,
  -0x1309b130f46f86478c0e12e401dcaa967c353a3d57f064840a2005bdaed7cd2488f5c9d80390bb4b4784d73b781c56e4efa50eea0ca32fd2becdbb7383650312859c33c8ddcea3decb08b847f490dde69a0e99b18c91c4f9284fff4c9bcddc194c4270d9e68a26a25c3d5408de3c12a995a7962a8e1728132d0fff74d14e2721550834286b05dc676d3ab6332a54cd4b8ea39af315e907347954209e1eb284cef3e37a7183d2b2fe554174c7ee9b,
  -0x36e432895b5f6539eba974af3f7ed6e016934414c893ba8a232b2e3362b9b9a51f6305d7afea7ca7741f1f5a1a856e31b9ece90b8daad1b42dd1a72ce5374b7a12c08802a714215c341dc9dd2e5db775e105f70c18cf44f8b2a76ef089f98ef4d002585f7890c0c7eb7395e47515be1207e6243f1ff39b6dde1363e85f4d8a8e3de9775c7db938326dde5a0d1e5b7b78e797ffc3f184c2bc7b016d389a7cf12deeace70e65ad4f3eb84f172a5f5df,
  -0x151fd1973d294f4a06a6047b4c0ca2fb8bb0126c646a3139451506cba7ec634141670197fd501632d0dd59c6468cc8e73fa9e85c38fedf6a65a4947438498afcc396e2625d4849f9568d5c93be4bf578121f29aa3eb3a72f311a8dfa5c2abfd468388049c88a2bdbe28308f2c96b21c9e81bf9d66b2d0d465ac54f239f2cbdc562282122badd4319fd459f7902f3afeb783ad7b5cbb37471593ed04d343a1ad77dcd8e076d2a5c18c6e510b259ce000f,
  -0xa9b36a601edb769261f05bb1a2e7d8e83514a98c6180a51135a1bc409364d268080e7e4c4b7a9ee04d53ab1c804da9398fbfdf0e509c3b43026bfb62cd2dbe32b9e32f4f64b25df63613538d657753eca9ff35eb8a3ff5c228cb93eb8178a10f8f54171cd31a8fc9dbe65396ea04bd22223b6cf61a47635fbd50a339d0558a135fe63577d9bf693c2797723754b9cbe5d949c308ef2965af6c023739555fb892266059f14d296c512ce1ffec257019ba5,
  -0x4823bc723c23f8e695eab3a6637d9e6bfb24e3d2fd669784faefb804f21f464d2fb4e136bc36fbf44c467988ea53f14b3e96d13a5435bfd434fc0d782f80fda2e4d0f4374977152badc223ba785f17834a6d0944f16e308974b070f1f66784fe2638f5dbbc75f606b0d0ca8adbe40f99b0faccfea653cf2fe2ed1b09ed95210a6a76f878ace5a5b32e0097c41eae724293dbc8771e32b6f9db7f246aa592616d426f04341c6d4f1fef1a62b551e624e66fd,
  -0xccff9bd6d064a119d25d6e188b9882a883947d41554b790e551fdae9fcabc63bb60bc57c9328ef21297a82a0a1e8f6ab02955158617e7c2d3c483a049d8ca9c979f833707394f95c5a47be0664f22278a51c946757cf18f29d4854ca92f728b8fcff5d55476f56327264ae36f28c9bae7f60636aff26d466ab83a1f57b35d8cb8ea0fcc164059a4e65edb9c4b775f7b1680c1a1f0d0a6955ab733fa708b74bcbb000761b3798b865379bf64b795028a9be39,
  -0x37d3a9516eed102315d7d407ae4164f70607bfa0f474c83bc28f3bbca56d06e760d16e6893969c08e4abe72df35a776c483522dca7c03edbcfa06a06588da90b103e61b690ad8d15430eb3c74add29c24acce1c412cda50236c0f899349e3e8cdd2d6e6ea5f50e03ab4655bea8bc3a52eecf3c3bd61550f069ed3cea46313c1115dd16f5ff954f304481ef914a04120391ec76c9b4e79e26e9af30544c9f98a0f7df98bfc2f7ffc5155523b4feb8469558565b,
  -0x10917f6eeeb3d752e903fbcaaed115e527b94b0bfa6a381d901564ec3fc7ae237b9f9f232200046d3d3e25bb20a38b75fae3226b6b32d41fb28c5173b41645f52d880df757bc2fc652263d11822dbfe9590442b16a25d8cda33b2508d4c5025b615ca9db2a69bd87b2e90944ea5e6fa031dbdad5163f0a57114e6e818b084ef6447ce36494261d1ad652a1b76f4b22b07bbd4a1634141140ad6ab0434a5bdf55b82e93cb8ffda3becc00452cea04907112cfdb,
  0x1461eaec4c68f166ccbb93a723cd5c2a0531241d983d495ab12049a60deeea3a7fbda1361fe72e4215170e524eaad846c0a9d1a8d061d9895878f86e775212d6ccaf8442adeab3c1bf87f122bd9140f102553bbb590607dfda7b28d526b1e29bfb653706ecc589820878d2f67d93e94f7db480fce22e9cb6e9095c971254a3cc2a04546964bdbbef6bf4aa1fb5392331b0d64683d3c14a947ab6af13b94da0dcfcaec27c94beb1a7e8f2026bc04b32a0325ab4dd,
  0x1049b3097500e2d95783bec893f9f566df2100763cbd21b3b51e36cd508479674e19f8e1137841af9e1f94254bd495e26fcc104738a05ac8a39b6cdbedb4b7ab4f3cf57dc31f19f4dbb04cb802f7fbe52dc40155986a0433e60a0cdfe4238cf7939f8b794f7cfd6fbf8dd86ee6b99d10c3d4ae51467f81c2ffa6b5bd13f6e4989b68c307cc895acc8e6a0df753acd516bdf4eef697915cc5542bd4df3c861cb8c55316579468adc3e09ce9a68570641c8b3aee7e4ed,
  0x252bbe51e5a838a4948fdc5b0041fb1fb58b5c63f5d426aa68244bcc338e05c65b3dd0046c333f2c055902f79a23697e6183dbf8941ff182f22c23506857f132e94991e2626bf8b2552dbf49586fef9783e36d94cc85ddf9110491ddec7373975507d1cbc76ba56ec97e328630f069ec825213e4691fc3b76a7148c96ca8a4e67441c2e42f3e9b3eea975ab3d99270c228437f3def43dc56d042299999bf6cf4c5bbd23b3306002e49e056ab1865209835b1fcabd08b,
  0x213baf73e4d929af5059338be4b7c9bdf16f8579bbb6b7ba07f3cab0d46436a5f17ad18eaa1528856f0074393e3901c5d8b4b7162b98e04e4e37c26f0d5e2cb95b4f3adf574d412b1080b46d9e3842010f1516aeb550a462adbca427938678d0427ef0458f137bb48c41ce281bee7782e8cec2fb6e81d0f70d8ab2fc2e7631ffd3ed2a189074d9694afa88c316a093d31af1e9e480de715ef1905a203ac73e87ab6f9e90c15699244fffb4e3d649b8a2c8ef0b64d4ddd,
  0xc683a0028032b12723e6049dd87e7e4a83dff732875c488f2798f1f172eb58fd64ee9b60407f0ca5f1c9309c587df5bc1e8442c5da5c44bcd1a961cca2ebb2c8d519a0eb15e2003562cd19b9de828e4ef7943a85649f3baad0cc6c1c0f203026689c749776c8d118adb772d5f738ee47f0b2f9b9d44a404c61c59694e787547b724b1754cd26e2233bec64515a8cd68eb066033c26243b49cf8b363defc33f97a84131153a4264173b6de14a2079490deddf8bd159979e5,
  0x1eb45628dab4cc657601e1ca17f3c21ec4a9a61cf8b8b7574bc2a5aeb287952d7ab06dfcc6ed4f8fc31e2f6f553e20052e5b3dcf92c7a90f992737e3b6f6c991e03d7c5dc2a9005c1fdd6534e79e6635836ba3867311898a41acd20dbcb23bc7cd4cf9975a7520ae2f5fb5a707f3760aa5e4e321158da478c73620552fe66e4b1eeb08e951e9a211d5f8c6dcad2d42e83dca10cf41f817b15a9ae2ebe09ccc1febd8a67934a8951088800c103a8abcb4869585b51b57e5fab,
  0xe3a5385e38016b9caab24fafa4e920237b2372d00768efbe4d1d50e5602c3a8711338f33d210120d0db6b9748f87e6e074f248ef8c15eb1ce19f85d4a2081bf071238e5fa9c26cf2b69370ea6d3ead01f3288de9e8f78d4ef129d803d5ce4ef93ec04d807cdac068e1ad08e6156f1f42f4f2f0ecb92481623ea423b00d3e0afeeb6a86d5112cfd3445d2a500632c933385677025c970e73f951019244601bdffff78a24926cf6de2be52e861fb971437432eb3c34c1efadcb,
  0x1278cc798a497ca2e33430da9f0d889bb3487428b78ef261eebc9042c1d0f5d1a17ee27d1744d1604996eec1a2783fbaf251417110b265f379ea2971ea46b20ba71ed1c9c3443f44322cc51736c176c7e211c180b008f4aaff91a474d98c941b1a1d010de774733f067beca4a2b388b700f61b2eef069da7ee79bacf61fac0a5eeec00f2462dbe82cd480e221a68dc6e3159933387f1d2390adcee2c6c0589bfbc5520abf1a3a6dc3b6c433e6f2ecfd4e2951db1c705b257b93,
  -0x26794b5f56bc1d7d03fb2429cddb003c47f1fc556f5adeab632b7ae389485672c6a0e81b51f56dc2171311ff26c94bdca08e276f593eab9a42f925f2727c7dd9be3421e709b608d6f3a88cca765193e82b2dec75d0c75c30fbbbc89f86284d683e019e234056a27e8ce08976e6ecd9097918d5cf9985f515c4a6598c3f98df45e01b3a35ac2c87b3dcff89a832cbf86fbbdc70aa6f5365d5055136d8764250038c21fc2a6b99720064f70e77daef626fd4b1caed554eb1f547c3f,
  -0x1fe95e7b2567b5b4b8bc921f6bfca5fe2dc3a5a419217fcfa8b52cb6ed32dc99c47491ab908f3301992efb08c07d0d6c0bc5ca749c24fc364f3a8f12f75ba6bf61470dc2fdc1f202b330c3efe43507eeeae4883a055c39576a5fbfc778d3e6bddf02966aa8a2fce16ac1c71dc2f8a75b047f1f7bf0cb797f589110920a45051a046b6c91895d696c7faaceb4387e0d880a2cb4abecc58a6c0cce1b8ae6af5f25656761688f18253c1a57446163d6a322365cffad4a67d7f667cdf7b,
  -0x439ed0e1c9313ea6a764dbe9b1892ebf20634bf548d81f70085136e1eb8c386041b6c3af52c2486ea38670ff772393affe3847425021fd7ab69744a07022a6361959594c6cc77778baa823f01dd8c52cf805938befb565ba29173444ed527d4b05d796f307dcc5c0dc91246dd37aaf33d960721f18e1c25a70a08f102b9dd3ac86683f1d6133011967c5ecfe6901b237f2535e9d24faf0343cb84d8e8bf8e4fd19e6500955dd93ad1370a5a5f69ca99bae9046abd9625893e699c6b1,
  -0x1db66cbe1b7961b78323b58d17edde44ac804ec2ed643c5db3316edd30d5c3720892bd45a953248a156b7c598c694cd0c9df1f590bf9aeb27be36c2456382b08df6c34818f4f291ae5045533dee61e58ddf645c07ff12bdd49f0f373813d1e164f869c5e5f568a73b24d86222fcc4c448a79aa9c50e1eb87d96e87f7e1dfe11e7d6a68f97148849d6dd58356ebb2ee8ad37be924fdf2d96802a8ee65ab191522855b5c66305c756687709a80f197c51822a9107888d7648818b0bf03f7,
  -0x2e7d563474db950bd4f5b128df657df9f57d7859dc602bbbfc91226c71604ba93cc7891ac1fede80b44e5dd8689e81993880ff322b03ced96f7c826dc71972f72420e49e16b0e7facc38456ecb9951102163a54f1ec59a3d66561ddc7c614ee38daa7d3bd4f60367e20a5e3747d51d7b3674174075dd879df5879b1bb4c07a44ae6f2f8a4df997a9f3cc9933e64fb19901cadc078c6058d6ed4d269c1136ef04847da309e8f225af73f9966390d7f213f7316f33c4987dfa88a667d403b,
  -0x2ab496c53cdbbb0e6b501831c2981eeabfc736d7621658ba66d0a1783beac620cff3a47a0dfed4ae78c482b772d479175929663a26a413da6a4881d8a62868cd81351e58db394fcf94dff0b587fdc474f5941ac4bead6881e1e39c06681e30316b1966564c27cadefb30679bded424aada8a4418edebb4a73884a9e23a4d607e0fe933201a9bd57184b95033c54cee4344224c7ae12b574ff321bf3bd32e795d3a98407548fefd361d497a4c8f44c406e3fae37ebca85531bd2e4ce0bf07,
  -0xb283fc716055bde27fe8bd1808e3a30eb3fb1d907e975d45fb39bdedb9f632e6a3f0db5c73e18e9b54d27addebe15e91840ad3d15f5aa9f7bd3e3f30c1d33cb6c2ef2411abce9a2f95caec0ab8c70d7006df650e4bb692c2ce9e3feec6297c5d37da3872e67eec638adeffc5614e71000889cca03673de6a664690e61de4cc757afdd11a85cc4f99f603c53f259af63074af7c21dda1db5d3b278c073379c4d48af77b6e2d2f0171cbb05105f447cbf169e8866295ecee22d24c1c4864f5c7,
  -0x1c15a7c9bcef66d031e8d7983ec849913ade4ba648266a59c50c6f7ee9c95b44c33f9e2245c7641271c24c9371c327b90a4054aa343b2323d4f4313769ac8d5ae46aa1054128af0fb4278b98f60a01afef7548d8cf226999a5856f66f3685a44d2c71b7b5a33c18f038683039eefade55cd7f9160f0dff679c05f93a0cc56c7cb8a1445092bdecc3cee476178de4c8766785dead872e1907836136d7c326ed64162b59e540d2737f2128d4392ba9c821eafef11baf40512be071439baa578397,
  -0x21787d1d90cb3b232f9f1244b80d8949631b3b7f2b3aef8ed2960c7d982cad286354f3d3029fb8994e715e03ebcf4e7466bf845bd506eae4a98ccdde7589787494427f37925dff48d357521b1aabf19490cf0508eb79d47d27ef9b5bf39d1b0a626e0d92678a39881c462723f77744ddff9348076d86a26efd544ca4c1631d2333cab1e865228f1bf863ddd58603f63ea74d89b81d9451dc314b170cef4ab021a828c0f611ef98954d1bae07ec36d4850d58daaa98d1fa75628d0c4bc428401ab,
  -0xf2db93654579c7a7159729e8e0673fad024a07c19bc8998e93bd87c1ad0ec9f9e575e8052b393d70cc228c41d9696e89825fa98ab04d2b65d006c5098e8acc71794dd62377ca293a2f5d196a712596f560131bce2652ae4002c63c136b4cec4e3f3a895d2e665217c5c02564bc7f1d7eca71ba3d970d5c2245aafacc729cec51075a3b9014786ba4ae8caf272907e7a457321dd71a702311e9fefdd57fc6c631106d1bd9eeecd2fa5a33e4d745f24d9cd12d4b36a2d2f16c355460c1081c070a1,
  -0x148788e2317a9f5ab26b3ef9e4ccc8cbe6e7917e2b7f28530d0183a91c08b6bf8dd72078560e433d3caa6adc49faf2bb4be6b05976fccd09724a44e35b1c89282bbd664ebaf870d3a13ed54184442d95c06f54a577c763244ecc23f86fb9defab22c32b372e4a21851ffb6adfa3200e6a6d11e4bcbf34c05773d7d9c58679854fcd1a2fb53e72cb8399c6851308152378e780d532dec184133479bf55d69dc5010978dabf4d602ac37fa9bba20beb2c192c1bf1a19a47fcc91a9ff2e8b1cdaff1c5b,
  -0x153bf0fbb4e41c2eabe3a97f35a2d11e1ddb29fd7cafe24c323c25ab1eea77ba939e7a04abcf42badb6d972305e408d1ae6a984cfec3621a447b9f3eb3c6045f34582af2c34428407449544e315123b1126a4b27446cc54fac369c3f5998a412a6b646cac3232ca88609972450bcef45dd462401952d9377937a6904a456174ba7f96a5a62af4fd020012dc6fdc2e29470f606115600db533558295eb72066188d2d4fd414f452ad107cc6edfae4f1f8a47288516e04bfba9563987eed6ec3dd2dd3b,
  -0x29ee73756b20f0b5dad599c27389c50694ee1571642e0d3299c69ea612313b9de2ffcadbf43b44d065b349fd78b1a1f5095f2f040a7ee911be3c691b67e83a13db159040a8b90c6c15c5f6272a5b75d04b0ab0048bfdb87ed59dac3aac8fa3c002f977263b9a376e52e25358f6148d14e57a0f51e1614b309fa7f43210a12a4322e2b71adf04368687bd5d21ae72912cb2c76ea1b408e3f034f245d4ff62b5e23a24befa02049f704fa8cf49ff8838c97d5794a704372827962d42b43f503cd053f9ed,
  -0x9ce80d1aabe7322ed41cba6693830380f1f23c598deee0e200ea86d304cdd8471a7cd3ee2a3fde7d286fce9bef9ba5eefded0cf3ba06dbab41488ae86d518a71084d5c3d6ba94a334df4645ca3cee7e17f77e5711cf8ddb10090952d098cb7fd78f6e69bd281ad0c85c1f1975f23e71ad86ae80c5a2c7da7820c151cfea13b525159a3253be7812833f170560d0b277269eb414b83c72c0e99a9e138ff0ed0372e409c667e9ddae28d8807d67aad6ae7a7fb90742595270a385b9f3eee7cca493998011,
  -0x1107467e54d6d913af82a0007d421c8817c4eae6a72179327b62c20d9595f291d391f32b559def9a9280dad5b27d7d68a88d6b14ca5d5077e696555941d434d3f1c4405838900ac161ff13a0cbcfe029e3e0b8d80b56b4a4a6ae00832275060089791363a0671685c0d462357ea960fd4ae2c56fd0ca97d9cbbc29987cc98ebfd4da196388eb7845ca62526e092b0b52c8e9eef56e2ba6eb06591f18340c3327f993adc95152305718153d05d8a8ccd2300d0ceaf7340d584f46fc52141edcca77155dc41,
  -0x19fd15bc063df99b58aef77b06d1e4cc87c63b1dfe4cbd59b14579488d14a3bd5d7290cf1404e7941af4fc2f6a9f960faeb4efc1d7828f11b4ec6a3aab03e7119e4bb80a9fb24348a0130d6ee8e14724f15c51f8cca9af8ad26bc095d8da0856a15552d360de58b8ab2aadc8d4fabba7aaf2f25a7b3a671a2884c2f8544c6ca34c88d517baabb746f45ae8ee55c4b22d1a3d5a6f7d0d4f2a0dccb8541e362252c111c602ccf169efa943d8364d4e596fe2353d5aa270535b3f6de92d107a1063f1071cb531,
  -0x39efd8477cd212e46154600143eb2f41e3b6936490a940a22c3df86a2bc550c42a7d39e0b97801cca908723e18574a24e2b6d41f5614278f2c317f981ee98c4b793e67feec0d157e2e47171a21080902d72ad3abe4a2332fb31587e6faf72786702aa1c4f9976a8014d9c8414719d1e02ba723ba11f226c28448dcb06235f124b89cc147ecef8107f4da58c6a2cb3d1841cec85ae2d9f25a652b0556dcc03de6eb74194810e0adc24afe78f67263173a9647edcda3147b28c2aefdc3a552f8233e4843e975,
  0x1e31d1a19f5627b6d2e6b35168a71fe7e27c5217ad7f11dcedda3085e0c1a93410bac53a591e1fe69cc10c6fb5ff9e795ddcc3d8759a2b633d165f732fa1f3519465636f6330d29e734e94f9cfe02323295e89713613b660eba92bd2da1b915f2f82dcf53a4cdf3f701c9a02e8ec1dc5e7b2262bf19fb33b3613d5289314ba79b8f63c1123acf3becd7a491f9d4bf769c70e651085d142d1510c83c27ea92033dbad28c8c8a36b6ae24bf2dd124d13c186c7974f84d9d99040a0393dc32f84da7e225364ab5,
  0xa3d353a38295188a04263208dda50b09fc2d2ee4946a43a8dab869ee7870d3122aee3690aebf45143a5c9330ddd042506724f879787016b237b9f1542b8d8fad158f839c6cd8356f9f29aeffd47855bb3651deb72a7ab8ef69a82ab2b38a509b73941fcd4cbcc6b69752757db7d66dc1ab15610aaa4f0ab3a8c96cd3af8407152c9183be14ace61e9df72f68234cfdddaf17b8fb386c6bb8b93e2daa27965ff6e0d96f458c901b5a3b4dfa0b1cae11329d615e002ac1ef61e64cfb755e4769e88e6f879d09693,
  0x15dcb1730ecbe236374985416e9982f9328210545e9b5f4a70f1f002af653daafc79e2398bb189e6f6efcb7cd10447291d759a247cc85ef406137382b52a74734c4a87d627bf3d0655c55ed37c3bb69a9d849d259e273643888b5f802c5e94c85b2ac45a3590f4b51533036311f0a454fad5aa94d2f25b7f19d0ee9e935adade3108044e0901ce086972427e7890c0498ea36058f3ae3dc24eaaf7a36e90713116113673aac338bbcde003c3a867abc33b6d57f9d4df035fbf5acd5b77d92e2bb9c9df63bb41ae3,
  0x4584a3e09511791f479a34e22d6537fbd7ef07d3319e5479797f8fbf88aa0c23a35268f39c5b1016ba89ba4c615e4cbe8cdd32aa39ced06e9623621deddbe790f021361ff1fc20f14ab16413f3784a456d5a898378a76393e91889d4cdd599265c10d844d5ea6b488dc7e68a25ab90e74f065830806b8b87e49738007e9b6c71ec06f3e8d2e6ecc3f5094cb3f551f5e6760ad1bca7a94c200b1fd1708c17d5b814e8aedf236f3063247444f4d476aac473d1ee8cccdba6f05caa02361626636b3c940ff45c32e1a5,
  0x5febfa30be744cc165c7b32dd3eb25085e80cb20d22f167d86adabf9d2b61db485be3742b29e814c6aa6c96df80fc21fbdb01cdee1c653aaaad5954fe4c927a2731c4b2f47b1754214491df7286bc3a89529b78fd2577068557294d498663f8ef4d270ff32d1865eea30459c6a85a96dff854299e9f37f2d706115cb6dbdc3db5a88c2d6f0d96bb1acc0e3364b59e7ffa7c0aba9109f0ed9242382a83ef407c514c28d2c504407abdfdbf2f2d1d751398e271eafe6e4559c0669a37acfeb7c19d17f0c035812f46d9,
  0xf0e1f8bd92bf25929aaac0ea61225f807915e1ce5eda02c41f3b6f186086b0e62a7d08cd8316e4238b217c5340a96d134c7fcc3a43c017dcc5507b29d7d304b1cb9ce0dad4a1f5f1794cb0f0f7502809f5c24c9f77e09df25d816a5e05fa246d2c14d1dc9ae3b401c1e2ff584a25cb1e2abbceaa2ec3213e3c0fdc4d0b1a2792393ab6ffc802132f874bf12dafde0d134f860d7b32d754a702265a6b51cb58a73bd84ad052b9a2f7c8fc45aa9ebd35eab4fac2b44a496baf98233d74669c40d4b646a35c74dc05dff7,
  0x8c7105e417274b45e97c9a4ab8a52951913207bd92002308e94b612ab712fa95ea7c49f086e7ce560818d20f4b0dd8fbdcc3be724d943ac42a8b0d63a900308c48e48097c9c6f6e48a7c2c5b73d2f44d05554add9c82645a43a1644ee10dc0c6f3192c909f1133103ecf57f4047fc68d462d381a3187f78ab3c1da3c277d01f79d0f95af447b8ef4ec4caebdeabe930cd4ceecf10833958542b493273544869dfe4cd53b42316214c217ad6299a4e7bc29c06bde96bd94b9167d48d415045718abeb88a20b393e9b06d,
  0x1ebafe8cb77e92619ebb9e4b13f79c8f635de33abaac10802bf510abe85e7e4706b049ae50fd730730e17e9ad5810b6d7b0014a2189f4886182f458a73b9d8b8b2bc92528fd3fab236a53bf4465849db0d99f990c002a1aa68c7b73644d5430f01dcd1c9412db7c60690716a6a678365b9fcce8db5c40c6251b072f18e4a9bcc7400bd9accf8340ead18a258096d45bfebd7a4f2edd6c57ffea2ba35f5d8570c3c2a3dff39d129db5c7aa5e21cbe9234d3d94042e2bfd7029c881c66e79344b780baa3f07a5a354f01a67,
  0x7ee7710d646eb478810181327eeb59bc578e8335250e2245ecc4a177bdbf3f6c45e266e51dbd0382184f6d763571a5cf7bf99093902ff88b4b920bfe6cacbeb2d133b6cd6b2c5917e1a8e4c43db1f210c64022929521ead31b44c932f1c3fc5476c4d42739933daec4bc8f4c2c015c380b5cc4687bd239037028f788f04363026b9e4111cef8e90ed8b8d21c37febfb4dffd5442d756b6efca1bb26d4a62025d05c3ddb68f5d0c9439b3d633934d9836991e7d9e19a0bff06245b57ce962180e9482bb2443bd7b4bc8efd,
  0x13617617215b50d9b5a71cf91ccc977f2e0b9ef742fac2efc6d9420f63f3edcb2114b2d35b2c76e4ef147484ed6bf23c03af27fbc89cacd3e5bbae256646d1cb2a66981524f88ca5e75c005e9d26831f6fef27b1268d8c4e0c759fff4463a3e28acde9741d3fd6605c2938a347291255113191c57354dd8c0e91ae4a9adc27bf543687fb54c89eeb474e2841f4a8b24b7a87e906f919790fa7cc4985481718d832e412dc8c7db6d5e6180c761379c684eb8ec35b56673a94e7285c616626f45a7262b51e5713a86a70c9ac85,
  0x72fa79d76731743276e87dc2abb962047a7fa0d3ead8915526687c374d4acdfcf7be81b769fb14796990a8168d839ee1f38a8a0b67ff2e348f86199ffe8a9c882d9a2bd3acc4f237d3fff9aeb77485d475c71687922dba12c34bd43103e7fc7bf8d6bf89077d7718638da3ee71d10fb328cbf602bf294da7afb04ba581a5f67564b70d80926958f65d252e9ff02a0ec700f29f7d944cccaa23ada845117c5c6f203f06446f6b9aa31ff187a025303f630e8b216d7d6f9975c19252c92bb1ca14610e49f491772aeb8f218d6d,
  0x3292939bc8d3e47bfa33d2ce97a15a7aa77fceaeab456a42f150af967e2454314d1bc01cabae8ae48214f153c5af544eeb0d95096203c24cf07dffa2267e0f0acc9a469fd089902723c48cddc5f5c0954103c7b46c906f69c105be332e54b8ee320768e6d8b4fc066b9f41cabac225c45ec22fe0090f1c568c6f219da262257266e497b98ee6755fa3aca07198049087703ee44570de840e249ec135dafbdf3b078f6eb63cfba1997c1f31653525114ef7d5662a684b35de045342fee42897d107bd8d5bed380cb44a4ad78e1,
  0x34bff173df705c7f33c33207d5c2e74d16083d8779c2313ac2bdce5a56a4d73d82e1f2605faca36f3ffd01676a3aa3ffd882971dfe702ef3041ae3b128364f0d86c52aec917be830940d3bf532e5216b2b9d1ab9a891a11850a90e900c8c1fc0529376033cd624db3b6ed31cb14714329e52425c0016c88437c6302aca8f805cda377de434434b8cce2e10d5bfdef4bad4e94f5d4d25e0a7e7f798ed4f2954e46b0f3d63d5e62c0b6b2130353e394a5d7bc1f5abe18b369f284a3d24d23a1c6de9ad60c3ae9548ac7747cfa26c7,
  0x29ae93f1e1724c2027240a20213f2d71bc532b8822fd9c3dde1889d5596dc08c1921fc0937e4f713ed588141aedb822f20af67f603a2f6c7fdd42964b37b56039e64a91e2ac9c0fc0a964b8be21519b6ea95075bf32bd0bca44f845d41618b8204f5957f307be9df027e45d8897368025fe1cbc544415f965fdc095bf880f4ea98e8d8495661fc10bdda23d3fc7009b97796f5b4888bf6cf7787578a6d958dc92f51aa40a018cf5139318d9328d20d48406deb02c995f182c21c6ec878aee2518d9ccf92106261c4e5d45dfc1c37,
  0x3e2a2242539b5e677a0162597bec4fd597191f976c6afdf9fdea783968936369cb3cd6df7600a45b1033867eec4a44c284c166c0300b9ab6a69eeeaef7e6fc1563f800f22d1ee7d1fabe8511301ecd2109a5b8f458b485aa99cdcdbe4a77c0c9e6f8abc54d24844a4a54abcfc58e868937136302d669416915429519b74661c7ed14c1739b556b062ebec4cc34c0803831dcb0be619bc4893e0a713e624f9221cdd5c9b47a5adf7d78e85fa8e2f2e11ef8db121e1a87cac11af19d0b60ef6dc9ccde78689078e0fa6ac03187208e5,
  0x11639269e2d0575b1f4202cf4992b432067eb8d83ac994572baf5771f2ac2f17cf497d4145cdfe3837d421e2728465a646b1eb1cfe75d75d908de01c980f9a01b2aee4e58aa1b7856f7164bb2099b0714f1ca56a047b6975e20aceefde7cd8c56352b0fdd4a4273d0ce32796fb42773aa26f68e389af89082cb1923b3b7cbee9bc836abcd09347245df52f812d6e58f3cb55479a782728062de93d95203f7ee9d08f5fae58e0566923e88bdcbf17f662f1464f86a096dce04d7d9b1c983c23f9ad7be6f977a8ad49a84210992c053,
  0x385c31ea33db70ecddc5736b870a9eeb17c9edeb433a4a97acaf0bee5a351e362a307f9135312da5c95c3ff1576af62efdb9177f7a707ecaf4a3b88ba5c030cbbe3d27d81f16271718f25ab167f0ba730f718eb6e642813f59f8b3b588bb2139e9517c195d98892f728d428aa5148dfd0c78523634fcb098f72909386ef6d20b6b8124fd943712b68b23857d8925bdba69b2ab5c8c4fed5c928b38f77a6ad45f8ec8cf4ab0b9f37b47e6a3dde8430ec96721765e42402c80c3cbe377a81dab8cbedf45834945d628a1281d7ee3b4f9,
  0x845a5e7d68b0c27dec8a807a22b7a061ba807d431b640cf6d67702e4e7e460ce9a18687fdbb99648b45907f02cac21ce1401dfcc9621d669a9e3a7b7e511d1f146e0ed3dffdf42d3a31d3c71c6d1f805a1035fdeaefef87aa079b0130d03704312ca61cef2e2b5aec8c21f12884ac4a9a32af758675c0df9cacff3638dac6e7b0954a937f9b3060cb89827a558bdade445b7726fb8f13b5e4cbe2d554dc9828c6e1536fbb2efcffb810965b37e9556bbb14957168b8b456daf1100f93032a8c8343d1a08de506f25d262a9adedeaddcf,
  0x2150dfdc8ea6e0c4b18ba55840601b56f2c1b91e274d58ce9c80e2d12437d80af9d3c68e2019194aeed8004330e37ca298ba88e21988cc44ae6491fe3b9ea75a23f524e33774c4c20d9964e5cb102de2ab3fdbaa8f47e949b525ea1d1cd7ae22d39d324753b105e16e88547a7a23a4aa535a83b8194c576f35ffc3fc866df4fc75e04b2d3a7c1e52dce828716eefe79c4ec8c3878bdb459ea8d10a53fb54030f0da66401d55e988004cc369a62ecc9cf45508a4bbc45f3669691674a728d3ff5142f4fafd973317d175812758f10f1341,
  0x2fe9fc0960c45a3ab34d43acfd86508ba36dedee9a076d85c85efcc086cf8cb896f56fff7765c6fd3dead9e179d53f24e4b4c891b4197f99fd2bb52de522a71896391fd9915df4a82a2897b4dbe2569ecd3ba4820908586162bd8d12efdacd974e7303418c62a8107e5028ef749503c5ac7d9dbf09da3b94a3bb0f4e62f73d34f087870ba5832d1c07aaceb97fd92e47f8dc3fde047f49fbfaeb4975ba00acefe70dd53eadd6e0251b22179b11ce6ec0425f5d046e2535ddf45ec33ce88601b062838d141eb1372915e5a3644cfed19de1,
  -0x32de7389b094f52f10c6a722ecd4af98dc9e7a2d3d8513e259448f5cec701f22ad7d8e69b9bcfab749b8c6493963a0ac09b8db3c444fa01c5852725ad4b0d4ff57eeb2f1ac306dbd76b0d4ba23ab4b919fdc67db9282550ee52abfec15f9388cd085e6af28a0825cd45e27030fa569a1226901fc4b1cdbafe77879f1cc7df8881abbf5d8d3f931319e7d157cbe2029262eb85f831224dadc10793ed6c6049ed60e5496cdcf8b916b3c358d66fd89c1144f98cf9a1e86a224efbd33cb1bc89f06d2c70db421388a4b82394e0f9b519632f9,
  -0x5609482bee6107b02898ea761ce0ebe8bdb4ea179002d7384916543140b6c493c4dc1da6eecd0f75fcbf7596bfc68ab95df92a73859ff5f0743cc5b31ea524fbc9d6c243e598757a2f9af78d3a0b254b808ff0789736a04248ef37fda03c0e9999349702e227e92eb85ceca8cad4f8cbbc9f3a894589320f95d2f1cbd780b4279148978c766b0f38f35a16824b7634b3e1b431a1d329caed3b4ce71e3a3de012de7e350f8b96dd25c01ee54ed27b4d40ff89fa80c09ed55f02b75107fc978e00bfa5c3483fe08b04f708657cf5eb922a7e09,
  -0xe46c87491d44e7f21b5cc63f6d69718eb9155d8f4e215d8ed759707e154dace27829a53dbc955146d757e4a53b3c3e5774b4be37a2eb7dec9dd2fcad25323ab7bf42b841df0ce16a7b5cd8da76da1fbf5b46e036bd27afd657638a6a50b9a7df02fc886c7ede8dac9bb0358f8432f7638c63ae2a1bdf81be56bd0c086636eee7b3eb54d62140104790a8689fe05f0eb5ce8c4e07ef0d89d45cfcc7638df9f7bd0b7aa3d616a33930c9cb9f85994293c0f4909f52078ec2948fc0b47b9f180dd51108fbfc9b704a36fd3d5e281d1b46d9c38b9,
  -0x6671e76c7b9f1dc271a4659df9916e268942b8b629a4c0e7e0ab10a8fa25de597c8ffaff391e608b7ece9126dd6e2a6bd81cedab15f5fcc1c7cf72e602dd1283f02d4034a578dc0af24be0a7ac5dcba6cc388cb801b5d46d2097edd72878d3d6945bac657c653e7ddae4831ea4858b3156c3d5026105015dcce3e44ec4e6483a1ae2f05886d34819607f393166a605069be7ff1f471e68e5ab9fef0c580bfe93c8adfc8c24001b4b3f225c051ee57d5bb99d4325df4a905645da573851a256d3fb00357d7980e433d917492c304ed3bb89fce5,
  -0x78c66a364ff6e99896b1c19317ceca48d34781aaeb3c2df8a16f28bda641a3779eeacd215b1fae6e86c98d477499aee52988a479f0b16b7f391649363ecb7e8e7483c65a7248b65b400505bcfbc7e029aa1ef25e321505165ca88e85b2dfdc1680f0a39692e73aced5c6e8501d625c2e32c661bb055862da5af3f20572e0273498500ad677405d8a02dc59712306012156c4811b8c0c28dd96bef4a27628934f26fa5799b565d371f8c82f4711def6001097a1bf64e31166953914be1c24692d4757842d9bec9f635b730a2c625c35acad882327,
  -0x179da70d7554550bb5145ce8c16c29db3be8b9200fb2330bba5393f465516eda96fea9d818dd1261e0142bf48197633b6f449b0094cf0705acf8706945b7e70debf325d8dab13ee5e6157822b3a8678490c0eaeb5cf2c45e03ca740342cf3fbce9edf1a7373a1898e2b8fb7d0d7136dc5c64583cb1b6cb47ca45050ef7652be98c8d650ec4e90ff6289efb6aa1d11380b356114cc6a1d5d97793aaafce7dd81433608d0318f7bef66acf2392fa2ce31ed5d2e94707be0caee4122a56af0d0c0b5f184353766e3beacc8e837fa3943ad1342a95d059,
  -0x36f258162e34de71d9ce9260384386ec69394b4356fc55363baf47507fe3baab5a953694b3914ad11d72cccb4f1f612ded6f3fa8ec5f8d51a57b0dc8191fdba8bdb7a9be0bb515b051a7929c3133b22e0ef60027a1e2a4ad8c7cdac803147217830c91ee708793107d12b8b7ce8aa83c68603a95697282dc215a134b9a88408fe34e6cc54dcba692a807e1558c3962a59e07f81f9058b1bbf033cf023660b5c5eea0fc679c071db6a27895fe6b6c271f9d6b2c482c0a03c1f35c0f5f35cebb50e34217426d2a033e7a3a0bfa569565150932d6a9c1,
  -0x1756f975f2e25ce94036646d726d6d872c4fe4418225d5c79504b8583aeef1c0c711c2f715daee2096147dbe7d516b3fdeccb80af2f012e4c53525c0bbccf65a68c4607ecd27c15602e6288b79372ea313c3b0a2e200eb0b0d826bd2aeac71fa4dfd48b8c2c841a8e2866eeddf5096dd03b917fc413d304c9543a04df1b10528818ed1a4a9d0ee06e0680559b5b12a86c739d814f060ed9bfc109ef5b029b786f1c782e19cb00888faf5c062b60dfe2d92a389d2323cdd972294eb1327e490e4e093341c5e5c184417ee12b74eac439ad42cc015944b,
  -0x55eab1d12e57ec5d22a6a918d4735f888b3a2bf3a17bf05bafee9409aa1df1afe79ae5195afcb6bbe81d6f32326a7cfab1acb06d2a616698d13aed4bd2ddb68544a3a11f7d3e0420448c49e061326f84cc81f0f982974a37cef5eb55547a3f0896284e6f451216c8e29590b95c0cb9564de3cd93b7eacf8b7175a4ef1c8ea9ba55e7615a54355a166e2bee83ee4adfd15121c7ec3453cb63c37542af3eeabb90861dee61c0d8c9f40b7ea6ac47bc74b2d7997c559d2dd5b8dac464fde726c8477c052d828e98283a63390e76e44b171d6e933756ae59,
  -0x4481907b5a7835623c1ae6dbf2a20ff09346209c1fcad676cfb66ad1cc7baa4c5ba8ddc8d7ab441196b7d4062288455ed8f6ea73d0895a916991eba8a6613bc1396676f5ea7411d9cc7e70cfac2c5791b18343b4bcd47264dc9913b29f41def77d47bf730044996d38d3638e2bd6809d7b08f2f7e09007606b7e8a9fe84d4620d527004d722a986aeb5b5e8c89bb69aaac494383dbe0977526de40bc526dae5b149ba7a7154ca65e1641edec157c44b3e56f838146dce46685f201421aa9876d3d55e1f976f98b91c24f449c6b48439a2c607259de728b,
  -0x4616876ca4d9633f48cc0b98aa81a3feb0b2663c89b91f3d6cbe74f6169b672f0906117ad8af779b68914f3fa2ce3e05455ba73fdd9127f9c016eb1f9af90c36d41ad050a3537bdee4fa6ec92c42464ee43911f00fa3f86eedcdc176ba9bf7f3f793b3ecd2467d17e79afb62be33957571a3419412630d2c89caed4bccf6e3875d44cf0e991d1ba124bf1517412e3ae2f93551af6983aad086cdb2ba2fd9bd087eef5a4f4d31dd4d8ddc704eab1a797ef88a5b6ebcbdfbdaa151e79260b7e046733ea8460d97dec98dd09c9e2d87b7be6b5599e33e20563,
  -0x38b2922df86260131f053eceb5e7c2a1a694316fbd902ab770d500d0a1338078c4c89d56c7fc30231eee22c9caeb4e0337a65dfb92a8b16a637b8433c25dff113a902cd3d51135b47cca828c8039f1bbe150b23157094671b4583efeec9745e944b1d61e0732dce5c56eb9063d38bdf8beaafa0d3fb545597b801c7f4ece797f1efc80f89c8f097d04828203c3beb721b92a278269ae4c00b9dc158312c05c8ac4762e7a268dc3b0c381739c12e8c31ec498c0b93daa736b2415395cc45ffff5c333bb5f64590cbe01e94cb08eecf58be28e098ee54efb3,
  -0x1e8c0464620ea8db8ecea15b9df5e79e2fc17a6a5711479e936548191f9b5cc8c1d7793244bef0485d091f7ef4be75f36bc165eb8c0b4baba6583a7c424c1b57f8cd84ff280118dfcbc83b046a6ebbd5c3399a0c36a4644b6d86885a63f133559f9d36b2b0224bb696d45bd9b40a4936f4f5e7de348994136584c4ab264b2fecde8341942ef20e8b4ae72421072f665e0506e393a705bae3b38838dcb66f77fc68f66f93f8f437bccfa3aa1ce8ed48411b3751eebcf34700fa9d9d40b981c33ea356ffb1b06740d3eeecba5e6bb081c2a7b23209a8685301,
  0x3562a45241ea78ed8aa0b9a11b06f14adb822df3590980ac06387818ea1fc2a917e074f4b2c8828378eca3a761b3318fc93322ae009fc942ce7f0683c0e4810141583f8bd8378cbe95cffe08e2d03527cb06447a164bfbdda110ab5734675045ef5d1ec525a242690b6714cd53abc9742a8c0781d30b9b955c071ee5cf58c483eced8a459895aad0c1005ff187734418e3d5a813694034733ab38868776171ae284ed98484a97c6c970b0ed4d219395810bfa6ba65d7d374c1e9c1c859b35c95d6ec45c4d8fb9438906d58ce1e2d031f724b4cd35f878a0241,
  0x1120626bb95802fd9e46a46bbd611eff14319e3611c2fb221640e0776811c0d0d5ef0385b05be440ecd1a2e42389d68931fe9d31a3d478f3d60bed33d3c5a79f083c4179a47dcb9ba24f2f67fa2f5bf1d71c9098830352e2dbb8450cff03bb50a1aa94046e9a444b4dabaacb12c0409a12f1be01a33dcb10be999276fcf901478ed77afd14d308639e1c6ae96b79066f15f877cf2c0b9a4d39a0a8a41ae3e5fb2eaf6bd79899b48b7501fcaf1723d515045d8a7d615868eecd80dbac54c392aef301c8bd53448b11a0adfd35ab56dac6c29de905ea92d9c5641,
  0xab45ae0d59d2cbbb6dbaee8608181be723deb17ece62afbef44df0d89bb2ba282a42e3b2ddfe45c3ac6729c349540817be83e116800c63bd6e7e995fec17e36590df7e71007442addbacc8e728ac1d19778b09ab0192d1c99b3db2e511379d1718c86b7749ce598ed888bc3863bbab17b00578f8e478fb434645f8e433aeed8a1b6ffc2dc1f3cb1ee66ec44f1e7065b720e86a50dd1df858e06c46e646f7649b8498cc40c8671e429c00cf63c4d5dfe50fb675fe20a221bda9b68f77f1e3eff05f3bc5cd545aae62e71eb030d1e1b0cd2f3af3c03ccbe8a300bb,
  0x11cccceb870f0300648cf98bffdbb32a35ea3a0070a8921dca0c930e18a90b5df539a8dfe7b8a1e8105e7e6c9793d32ca1ca525520db71457bc92273dec9ff62a2fcf90558fc866ced510bde0e2bd069892b1a026c4c34eda444af4d0606bc8698e083d378524330a2edd6400b8f57130acab07f74c0ca2766a1d5c671e6f174e737e277cdf33a31b615dd6e59ebab1bc3bbbaa0b324124a5bcfa888d2c8edeb4a9777102ca82a9f347abff158b272bac5283623a555754576c4708559124cfff94114393fee85dca15b0fca4e823a0cdf556715d48aabce4e995d,
  0x1a6f36de20fef65eda3b391df07b4402725bf5c0b48d37b1e7a2820bcea06a6e3086cdefc7f015a06ce758012b1c3e019924f69552eeaf1abcf49adf5be3a2b7874e926d0d21a02a6956474899e8b9b0603faf632bd66fc23788e8837c01a329d0bbd931a6d5ef01cb3cc7b044b4732ae11d586cf4a92712fe06e525bbcb6352170878ad4b76ba13a18b333c3bf95145d9e94343a5bd0586e7a59d0fe3712546547e21b2d4919529bae9081588578482c28ccaa5559036ae8d57435998f338a389e0a848349be47174d9949949e0d60ba26ba05200cc2d10dbc5f6d,
  0x73535a9cd58dd33b1ae713a5b72743470ad675515001145cb3998a7b42b2dcb31debe623ad4bca9ef8946cd40d5704b7e738258df4fc4e5bcd3ddeedc799e5c3c6e1c6245a002f58420fa424fbb1d748155d78d4454f55c4191c64f23f90e3895160bbaa9671f13edb3439a7cd87128dc93cfa6eefacfb2b13ab28c3c7784c5240208cfa5968552ee543eaceca730444ce817d0eda68db972b5c7ca19e957d9c73f6401b625fa9daaac97749f6f3d7d1669a400831a88dd420e2f3c19961a22483c03ddb80a59ebadad839ddfa039b4add23fda25d9b3112fa3992b,
  0x426225de9e7c19476d67dbc99cee696a1e16526431d40e149a00d7bd2e4f7cc53c564ce3fcb8fbdc43ca5434f13123e022fe738bfccb828b3a13719d4b4f07b8c188dea2092fb6235710a179b4edd1a446a15bf0ba1b2f40abd94a99c7a40276fdea119014e736df9e666c49a1f911a72582caf284dcadef87cc6930e89b0387c3f7c0d5731cc707fd6643d6625dcc16a3b39fbc7883601a176ea969d3651be9da15c54d1ccaa9a3d5e73275a0eb171559c930bef03c99199ef356c6b919fbe72269088ebd986c7b8b02b2cba84677394323671fd3e4bb9e60e3ddc9,
  0x1aefd5cb52701ce3f717f9c0c5299a371983cfc81d933e4be3b23bc9d18e845c0e888f18fb5de2ddc50469f76f8be8033cd872155b2755edb44bee245c8fcee963dcd97a1a742647e0f22c9e5cef7550630b169d52060027f5b9eae77781254419b426cc2be3268c44f93e47a663f1817bf97570748122ad1e3dce75132d20f4a0ccca32eca5e909df0fc741f413dd5a36f3e89b0d91ab9687098ff9be59ecda237c4abddb159a181b95c419d2b2b7412bfe8ac3371ada42f43cc94de55ca42ce9937247a33a7239f8b3aa87345e0160254da2af1404305dc77faaef29,
  0x3b1bdba9acdb5182ec9e0baeafccd103f790447ac184245c79e9073cb693d5eb4cd384bcfc86e2dadcbd8be51e3a37e5737dfa7f150ac96fde0f6010c66affe3f6b898fa0eb451a8ec9c7ea1bfb22b500f9d67777f662249a3005b0e981a108a9234b71943f397e6ec28dc1b6bb9d9dc95d024625d9fb3a8cf55ace69bfb9cde0ec3955e7ce33142d3588bec15407ade340b7347e31a28a4172c1a5944ed2517d61803777ce3749be77f23c9da886cd5ebfee93d9b3ed9a5f3213515bb0d49efeb22f9580a218d72b63b55548d3491b3d1204aa4f644d7c664057e49435,
  0xee760078cd1ff211b9b6f6076f0f474251f4c83e31527edf8e289b3e8695123a28f1cd7d406684684050c15960667f7e8f94e1bf00c2227cf4b24d4e76dae00ac46a467f8ca32d40d43f0e3d7f0b0ff26857580b5b964b956ce2a9efaa27bb1dce561a864a17ae2a1aedf3cc1ede2e7c027b2f40631b150088e63be6d6b18929766b4b9c0ed97f92dfa06a9b2c11adf5db56a005e61a20d12fd63462b18b39a7c673a9cca9b6f874b6ba4e3bf79e0d045f173b1ab9a7e890ee8b2df4d3184938e5f5a515ba80081a906d2239790eaf7827f9a3ef30a8969476f454e97c7,
  0x371a9027f42b74e2710b9212a7066d4ebc192e8270c6b7d8dfb72308db5afcec9f120df1f45b41224ee141aa17b3d91c179afa886f317dfbe97e414c60be8c10fcd87361eff96d2911d959e4fd436cf7bde365189fff328980e6ce18b9a49f52908797a90156f0d7790275123f64d15ac3ac02dcce689a482699ebff3ee1b14eac95849805416fa96443e3fb637912d1c190929ff3cbb712f23e4394079534ee746c6e67eb84ac83b81aec43a9ceb125105fd89d7335f8baa753a0f1ef089a50ae96892931d77734b4f539f0a98e65cd2ece2c9730a22c750954007f5ed,
  0x28868b80e7d0f98e88a423a35fea15465ba15a4be9703671e5b16386d805a0773dc6b83bf1dc1c9eacd52069620dabb729dad0924b84cdbcdabb715f51e017a6335a4fd89a66ce600bde81b2abf51d606c54c1c52f47c4233a7d5ed6386ec5a4d438f7308eb8ae12315e83fe2a6fc4f8564cf8930b082745d0744518e2e7b7b33cafb0ef1f5c8066e2f72f765dd6cbbbdc51ff5ac1b3a7911c7c516d8c80209abe7b9e41bdd9c7eba6d826b33c124c0128319c718f0a80e8915bbe1719de8198ac64ae239c71c19167dc5e7fb4771bb274f27ccb35b826811ecd8ee8e2a09d,
  0x3d7c696bf74c83ce01e140b3ac178f8451bca2bcd85f727f371b5913d6256fb022cd51300891d4a29ddc6128130180f5336cb6e3b752f547039d5952466d9e21891ba5a2e66d072b0167d6259ac57a3d023444e4dec393e78525032a78e5af232230a7b1b1e19b8e08b047065328b2e5edba01d5c0679d0ca829e04d5b4d7d12e5f91a63dacd7e5281d5c5c7b1bcd426668532de4e15eb99e63f4ed023d1e9d7c7c4a1dd25a02bfa89f512505950eb54b8a779f97fe6966b51e733022ad8c6d7c752aab608dc5a25bbb73677d357a18188f4211b1882ba7166b26c15373bad,
  -0x652b171ec66c2874b851e3858464004e94bc63746aa62c864aa8e80ce8eee03286954da8165a0121cbadaab77569695af8ed76b084a371e0e95af6c2645b2d331679b32a6cdf1f3093ae8e6e51bece1e24b5ce5d85eec069abd4cd1a1397743820c28b30285eb73b08dc0f499e3faea9d7c187a89ecbb0a8a57f5b3286bcc9257e5a7ece2514c807f4e15a2228855a3a8626859a5277288063ea5f95a8724f7e8116288ba296b962ca956e96975e91aae666240c788eebcbfe20c2f8c74aa97f6eb958f3b5bfd9fe96d7904f0468819eaf9d68990ed4d627212d98c1c00a53,
  -0x16d93328d4b1f90de7d9b9bbb610e209a5652eeca5abc2d4810c5add83d582c810e9b90a4cf304bc6e802029eba3da3f704db6dcf8819dbc9757bbb3539f16c4c4043dc73783150ddb5d4b2d58959d60d714db607c0c27ee9ccd711e5cafe22747eda1df37dc14ea598d6f910c74e469225ac2fa65d52cac8f79034691b0f2c0c679d6696baec58c6713ff5db013381849a62a22435e56bfa3af2edd05b847542b7b78d507ee579f4e3f7533356606ffe95b92586968e2592ef3ba6b298d7e7ab2123f9be7586ae6144798aade6a50223182de23675db6ae608f14b520ca7a307,
  -0x5672d9cff5e828784d79aae6c91fd71523fb0e58192849b2ab2c45bf1bb559a2442a9b9eee93ee8d945c9bbea829a0d907fff5b2a5fa037acf7db86519e879caf71b3c1d79f821ba7379c11d939fe3c419d3859388beb18ac9fb2addfcc0ba20bc409660f7e6f4f88991dfbc2313320689b46d00102479d5a0551984f5347c254fb69963f769951183021c1357f4252006d8f0106e58807cc00343afc40c275fcddad060f79b96c90ebe6b445870178588d6c540524b4bba94f81ff60fe25fd214a6e7f8cd77ba4c52fb718400c0984264c61e1447cc5dd6e31948a18a024adf37,
  -0x81d1de57b73f329039a33fb9175355f767812787903b77df297c41155ebab64161c2634946fccbfdd7ce3c4731867fe39726bb68bbfec1baff06db3880ac4f3e22f410c1529f36943c1eecc5a441b2474914841e2b7d2aa79fd69f49af0ad6be3bc77c8cae337d76012928e14af783a2d78f06381d550af9c6999269c07e20e4217929e7dec7baea76cf2152c4c058b22e2be3a899c4b4043d9dad4624c4c19faec5f19b7972b09765c3ae2cc257e57f18f62835e3f0ea8d3945dd11f059689b4bfff19c14220fa60c5697046a90136b4f4dc59804b4e9e1fd039b1757aa79e7091,
  -0xad3f0eba38cf39fca1438add0aedfb7c8e475a68dbab16a328c0cc163f9e87ce489effef83d721caf2c2700f9f9324185d1ae5bf58fc80d43ea10f3196df5758820f4b19c79a3bbd25c4fbecce42abb9ac136b206cf139dec78c7d0c7414f901d729fbb9e7464b96611c79e64ebe60e949c3a7bde2d6ee82d6eb5f9d402e9d10c2097950c39e386c8e15e5dc85becbb346bf402cc5c9bb9d28e03f356bb46fb16d91669abeb1f6b5e8f674280d24f90becd647ae9b4ea31e5ac586c4a8bff60f2614703f8ef8435624974df415fa1411cbea147c56f527cd06919a60561563e124c7,
  -0x11233044d54d4fa309259ee81043e4c7161fad8d004aebe09b505121c636da52f2efa6420b4ea2e58e3150c5add3f3ffd202f3a2a99c6951138a7f64d1639476b4424a82832a9f51f8615a5eaa6479dc56a77dbc923aae36e1a5d24f9ac3cd52d6623c155e5086e7af8e6e1d0ee981cbd50203e36748920eeb3d7e60339c3a9f043512a9e0fdbf95b6c49113bfb4d423238cbf03157522b1e5a6550ebd26a13a2f501955337b208f40b1ea9605e2d64de130aec84b998c53d7122bad2c445556c699949439094a0398e53afe237277736636d15339e281b50371dc422560b25b8f79,
  -0x3ea368011c28cfad3ab4937c2fc45f48dac1b191c4a24c04e7ad421c22db8ec43210976b350cb9c64b354c275bb7cf03a86ee909cffcae805f76dbfdc86e2b884b8fe41b0456ddb05a445ea997714177ffd53480be10f2cf18e8fa18f8051c95ea2bdd1215c771adc693605ed07af16f043feea2942eeca3d931e9f642ebb674ac08598df84cc8c2a1147bede1073d14eea7474f7b737f53cdc0588a99ea33b81961cd7b4878c6d46d0ad4755f38fb15273f60cc9248dd117c58d25317f58f6a1e5f6c1ffbf6dc30a1dbc25abbdb19ebff720c3bf37b2978858c7eec5e44df3cb6255c1,
  -0x4626310832e0f00a213342c3cf85dc102f2bc798e7086370465f931cbc3b23dddc3439ca50eaeaf14fd94f2c701c718a18c710db740f0dce5aed20bf9c77fca317f9d52672bd08ea18c578d61b2ccbc901114b2420c95e7cdfe9e0474b1a8d3d8f486ca415142f01e3314cf7de15efe34062cb80a4851a1effe7d431bd7cf4e61f3b80499d9d96f5f55df5807d0bfe59ac5e52b6fe0ea029461d017210f1936b7639a4126ab12d69ee00f78675958597048d49e04e27ba8f3ae26390c9a8b6e8d0eed28e5985369a877c267ccca11e80d32fded22a3febe05a6e8a789fbe224c1660ec79,
  -0x4bd4883fe34714c140b530729b06bf072181a1b4eb739c14684ee9efdfe4ec023bf7ee67371a6a4f6c9d7dd62c38bf37edde05b9bc16fa479100424969cf4b27948edf45cf5aea022ab9f6d725ba4f99a4ffde8c322b4694286c9194d781bb7c011411c6454a5c04d06905ec6c1bd3bfc6b56a8667998819f1c0689d76f4970ce8c32ae563e81ad03fe6c87fe48ec85b59307a0c67f908a67e259b5e63f22462f74e7d17df798b27b6abc6ce6a6bdb39904a37de7dc946b43c04534a2171c67d1f838fd2e45b384a1d14f49182f636a602e808d100c5c5faf23728306a352b43a0eaf5ec9,
  -0x27ca3930dc1fbb5e69ea723cb0825c9b369839cb107687d27e2a0f54c6e9b8eaa4def894e1f5f9f6c743a363af5fc8871b5b7816576229e0114b582a7c9dbdbe211a115b50b7f157702e5a2ecc18b1c5c336c9c86f9f40f20c044877f301e020e43d1ad23551a2883a38347fe9eed7e5cd83b6a9120c748e13370d67f05187d99224768737beb5fabbe902a114528351e5c22e7ffcbb32d359284c4e881dbdcbe9adc9905bcf1b437327a3cb9b146eef0b5b7b72498df104f9c76a0f095f64bef04ca523c9e22dac0ced91bf13165bd636d4e19ff1141e0687d8404140357afc24326a6569,
  -0x3b38b2d385ab317ca2ab46ee463882832aa560a4090693489f60f2036ba533377eaf17583d5080f7c93786a94fe13d29d85e52b15dff9bc93e850829c5ed3f58fde9a3c74bce1028a50eee3b771ac30757db35b366926b11de5ae2cb33027fcc967d89e86326773074ce5283af802852275db48b4e39595255f7266a3df8b9579d3b7a5ccb449b0791d2b401463fc6b2537c692516833c4bb058e4a5a276cd0d277c32fd3f7cb19b34ae3b732f95a265e4f6cc84ccb520abb95776e29e0d4ef70634fab65a2fe2623c790cae2265dad3c5b31b69cb5fac6311b7bffcd80f15d5bbc2c20771,
  -0x104d306d21588cb9742030965543f6b7ad22c2b0e1b4828a993d13d08df9ff523ab5bb244f8d3e05b2c128739a65386874250baa175b7c5a6278d925655de65e6c254d24f60a3840a60f0f8a498927458c764dcca8a1f00b41477f9574ba27a19491f9f67c9cade4ef84669b7f5d9836ead40096cb13274cbe8bc316304c649bd2122054901e436d25130542d77841de5631bcd9ecd7ebee9c499de417abc62debe15a7ba67c693d159e20d2c91667046817dd01d9aa7d79500ca88e6b534b8aef0f9c989a1534eba88357195ab415f87b60134c90534a06565c481804d62e6a0b2e127deac1,
  -0x3a2e9f2ff55238309a9db26858c06292608d2a7cf96abe443ccab3e49cab337713119dd947e55a5709f2a35543f680b72519c7be03418f966a9e979729099e84acab9e22840b902a9a4b46ed8a7fc6476876360affbf5c5b45aa5630f72098e0abe998eff8ab3f9593a25be65dc26f2b3d2268e35c548c6da5723a7fd297431a0417e6443c767ab0e9985ed22d60dabbacab865325b9ef1e2237ac886e278e8a24394787cec3f2ff4bababbe96f8eca0c14aa865f2cf72ed6e8ba84c8c955d4b3bf55207241640078338e1ba48825d71802d9993c143b43f2d8ac41d031d4960f980e39c5227,
  -0x268f29cde62fbf11d1109ddab191f628bc1eb51c3d1b901ff1a3de4a213623ef81417461aa8cc5a4afd7348d967540c09e0355e0b77f6d49918cd9e50fcbd3f4e4466d46d521a596a1db70a674fec573fd1ce2a68e2f07e1855cff7b05ccb1a692b9f56ef9c49ff58e4463cefe3ee4e50452a0c1e24ce72fded9812e169d1624b93cd3a8782a82ff97069b353e7215c51155c09234a7a4599f1870810f73b22cec47058cd67b848dc0d5b53d7d848d8580931186d5435260020df0e8c679af7b35d312c472b0a9d5274127e74b7a952897916177518ffa360f2125d2346e1abdd9bfbed80f31eb,
  -0x6a4a012f789aa8b0ce61125bbecc98983d0be4666172395e135421ef1cba483aca783fc3e5e1d5eb8e1d9028c6c2fbd7a98ec611e9633e9d65df801994ed9527eadedb3c919052801fcc7005e57274af05fc6768af2d19070572dd96a01e4dca0db305b497676e317e8c7f95794ad442d455f83abe833822958b0168f368bb0e7d8508b97d4df3b7250f5b663f63ebacff831a99a738eada0e26096f09e01343df73cf3042a434ec481a097ae2cca094c2dcb4e22f0e0fa5b5c765177c25b41056f9e8fc3192bafb90054939885bd7247223d9c4c652c562551f2eec7d99f75dbbab28459e049d,
  -0x4411e0b47e71779bd62d5b5c89a0b61d80627adf819165fb333ce083d5336e1edacab3072ce67759846626070456950561a8f38582c600ff39c08ebd96df1ba75c9b2b10f8559fe77d906677d24553064d20ac164bbc3b99f2872d4cbcf653ad47e0a850de961925bb8d706ee9e834b8a503ba9384fd3003c841ccdb371f0d611ba561e47af998ecf275f96e4c79f7d4be6ba05355560d5423ea18ce38f0d187a05ec353ee8958194987756f3fafccf3cb9e541cae28dffa4d3668560931d3c3ee99c9ccbd0a25500cb3be6610ea97255231b3b1523e549b8497259a7aff0573e5e714b22889a79f,
  -0x3e4d837ceeef374c7daf25c5e69bf0de2d9f1a521badd47e898358ffa9eda1e415ccab7f072d95a0a6d6ab796b49fa94662a8bc0135789e9aab5fff56370321019b596658b50881fd49ae58688cec2e047c40153eec34e6811c9662e98860d50c144170d5da3a538ba790c358f97c05acf7b6cf1c1f86a30896caa8e634fa67dcbd2bff1bd74de7f62a4caa1ebf56208588d01656cc9d97b089b7413c0a7e85eaadc76dc53b230467ba55260731eedbcba11bfd7ed21c696bee165d677922965d1ebfa0a33de4369a31a9dabc9683694d033ff0bdddf230342870954a225666982581b7554acf11bf,
  -0x6fef9eca417815a1b00ed7a7cdbf7d39ce726f170fb5c905f15cf9672204e6896764874369f3ebdbd754f554a7cac37da66f173f43b14f5342511b726877f0186a0e6e08220a77e66c36a9f7830088c4566ef0f8e79543bf741190b30384b8d3d3baef60727036bf2b5405364a336aa3815e9020671e6e1fca8bf014db238884d5750ab3c331c1e7c23abfc0cf6b0ce8731d6f228f1fedbd7509c4a1218e877f9423c2a4788ddb5b3d70fd9d28ae27021c46468b6fca436ef573f783535bc7773db4dd244431f2c795dc3bb3143cf66eacdcb2be3b55d56628efec9cc35dead861acefd0ff561ee81,
  -0x18a240fdc990b248694d9fe27b777a44013a281edab3013915037e62d979b5ba61fd4ead2f54cc6104d7bbb91489994253ee505a435f32acb8a406edd50f56fd1ef604acb9a8892d53cdfdbdbfa0ffd99ae5b8d507881aeaa7ac6d7012e4a4bc472ea92efd0b8ae3bdb35be67b84ed72d16cd8b72bb2f3e3fe3431387265b7fbf878f1cbb86f3b641784e0342219b500b5810308a0702acf0fa764534044a7cbae2ba3e692aac545d894685ec58540694504e688e1d4c8d58e667a4e22c3a5b4b7ada7b8d7885a7cfb8c5c683f8a6be709d487954dfef010df0fc69e90a3f57a4a4b007aa50561a8a7d,
  -0x2a69d8e2f82e9e9cb3e6932a89119f1a284c0b95a4f4c6aa2372e157f18a2ebce8f2e38ec6aedae5b498189edce7ba410ca37d112129b4736fab9f8044523045a0bee75a4fadd213b711bf27b041c4f27953b146dfd03d34fc2d8c803e961902152b8ece7286f59f1a6b6d16a77c87714246cb8c659b66c734c67e1ea858329dacd650ff2515b80f32d9ce1542a4934831a3fc2d69c88882628116713f7128367c2a66bd5449cbd941c82c014c7603401e7f5bd6c16c70a174cf90575aecd18c840d313a45f68310342d4cb22edd8a6d9d41a47b315e29daa88b2b8d77adbff3a8304e89566ba4896f53,
  -0x19e86ee12ac220ce5c092cc47780457c6b22da25692d2ce1b98bdf3643626d50cf27562f3ac204879cff0a1b37d1a9f44ba80344c27383c7a113560f29d41b250d60df446ffcac7f730da970e649ab3c216d7cf8ce9e7e494dd08ec094b0e8f8f0f28e508a3eb5bc10a271422821e903c43b26d0bacc138755eab348cbbb609dd5993e89151c095c018de57fcc354005f1a98e26a6e1b38d293a5fa2741c0f2704afcb8de29fa29aec0b63539a95771e669a2e46ccd12320605de97bf77b786772bfdc8892f80516ebd68d669bbf14d779cf3edcb83bd586899f4b7579ef6f836c93cf32032eba0f5f41,
  -0xe8e299d0db823ac1039317dc3427fbf4e6b060614ac44b9ccfa2c9d7593bb55d6efe479a98a9c458df027da8f76051176979ae9eff343c92a5e044441c085c5833c4b53fc9f85983ab3fd65df059581208d6a4014115c507b0ea17ce8ab24da0b60b9993b6be1a605e263512e31ce81a2e0de4ff959c3034a5e04c25c0ee633033d3809b9a06ef8fa11622f6d6b38bdc4c3b103900fd55bdd1def31e6d0c1506b75516cca5fc48a2e0f064f83aa6fa99298ae3c8689441669b9491619c9a9afce5844dac270f7628629f9efa119300de5689268390288d69f35c513952b3972db18243e1d3aec296dfbdd,
  -0x6b5fa161e736741e3f4820cdc4a4749aee582e6f2a232de74515d3a6ff2a2e4d7ea8bb48f2a4dbc5f53da1a6847f76f6c06fcd3049383ea24d693337b62663b2e8100aeedc1e6bc5347beb51d290df82183257aa1b35e5e9c7f10a5018e6f47e29533a692eb46042f91a426a97d8db70067ba6a92e6dfd289597c958561940618d65dc7f127ebb7dfae9e48f5d66d797743997dbc53b390130f675b1c8f15b19e119851b5f57e0db35f6ec5df628e4f530d21f1ebcd0cb228ef1af2719b7f359422a8b93e455b1c7bec75c008304921bdc837a6ca45e91dccaac3758b8b981434242d57acbf23f5bb89f,
  -0x70fda677750966722e796bc0a3ea83ed330133ada15fc57c907ff42f6bfb51ad04db25be79e0507792d9f903addc4c2212824173bc77767514fd2e53b945e36916cffafb89a33818b8cfaeb751bb2e0c08bec9f2ca890604c64bf9947060c78663814388b1c80ae40c57a0828955f5ce7a7dad212f383b1f0d8e51d3a56884c66648f04f43f5f391ac87e84e1208e83a42463beb62485ee7e585d74c442cbd4812a5f07c1d7e940c1ae15cb46dab357c2f8e1014133d3a998359704f3cebf7d403c7baaef0bc4549f0d2e425c1edd5f40cf4f8f171500e616aa6af071c5fa907a6a84b5f3e24c65629236f,
  -0xa6206edc95ac757e1db447f3d2e302f7351627acca51185c31d6e51e9691d6c284057bbf2d521d8f09167d9ff954998142e1dcc0d6bd68866f72dd16a49b4018c09c796aa3afac593e5137886d362dc3142e075bcd817c585f2cf5221fef1199e91073ab5acca42d4a69c992c37d4b916e7d3fe242d4cae910e1cb74460f64704be75280334bb1d2885223f182c02d1bc086910419eb6ec3d5b57a5cac827db252765d81e0bed9798e609c7f7472f361e66ecf4e28e3efab93032f8511aab9fbd0982b0f9acb6963cd781592f6ff4b434b5a5fea50bca1f0a979debdc135eebfde94c85f44502901a58eb3b,
  -0x2e8f4ac4217c72646e0822e4c18697a9a46323c9a43e1bd46f9e848ccb77aa9d7d8667872ce36e5f3b4287a3acaaf32d45efd2438ce7e872e9f5bd8e25c599cd7607d02681f8000ef28e6ea57a340840329e237e57ed891848b9964102766106a6a677e79e77944e6f32b675b22fb32b0575028ea3c2cd3bd40176d24fbdcd3ec5a91115c8dbcf2f0fb43fa4db669239e114558d4f67b794ca0c3475914009ce84ea831efe2b90398ed4ac549376279199b40264244b0bd9cad17dfce23770bf21048ad97023c4aceb291e81cfe490fa7776834eb9d475388bc3f261893cf40fc045bc8680cdbf0aa2baa0ff,
  -0x7ad8cf7806bd520e7a59d7fffd6dd614e16c552721a3b8faeb26b2156f0ef9a9fce43e9f817d119694e7fade98e606830b34bb7c5f903b62d635aa7e1efdb0d900fca0ae869b584309d19d8da8826c8ac69773969d9e20a5e24883fc3e2131076ff6f7f5cac6cfb5e8de453a399282468f305acb4d3b8ac1836e1e48a03bc70817fcd069325bc577d718871266540860e055f4d668e188d0dd7dcc1c5b40bef2b35a7b058c4fda019f1fe86d0330ebd0dc47d68ca9c06ba2c8035605ffe3e5052a1c3a2086ceca7667aebf874205a62df20dd8ddb713291338e014c2dec88274f8d084b8de65e78a8cbf4e2b,
  -0x12a6d51e824e7364ed55fdf762a43677df0cc06563c49324a499041f2601c1fca4138281621f0961055d7119e50b564ab2cbb3772920696f4fed4587babd24604ff318b6bdfec13ab8372655f06dd1201198fc08e0a98b2249873aeef0c07cd6faa3ef72a966a807eee8e9249023e3a5c433999dc3625a24dec9e2ebcc4a075ebcc622719ce1583baa9937952c8457dd94f250ba3dbe09bb3326fa000be32efa213c65c93976e1b65a72a61a61dec5df45cee3d3f4a2c27db9febc86a5c1b1e36967a71fe0fe22dd908f7deebeadb4064c8deec664de742c03d930b770b4781686a68f26bfb833f89b43709bd,
  -0x4f837fcf5b39b6863e4ace50729079f4f73f9079cb76bda533657cc6f9a5d233e08c23301bba7dc9be409cc1483022732a26e89e68922fb1e9cc285f28e4ad4f0f0ffff2c75fafd1cb723d2a1da0c911c646e97776b50412049e3478e18564c85804dd339956c6fa8e4a15cc93d93012cbe80596883e0b17a44f051d01f42b59b48e5711f655d00af4ad445ec0bbd14b090277be6818bd86f26f63a27b9b12a807d397d4dca7a05344b69e171ece283bc7da7435d03e6df064f11d8ca6de4acbce1089eeaa4efd0677bdf983bd65d6f2a2d52d184a0673cf931e58016960fcb8b294e866496f842dfbf930d2e7,
  -0x1016cf29bd026d9ce36765ac92ad4bb4d1e1e7ddb5ad6bb8b9662e43b7bfe108fa919d6e594c1b1443b638afe346460d504195721071fc423b8d77a8092ab64273f8ef68f0bbe96874558c722bf20d4012d98cbc0eeeceb5996fc4f60ef5e843d3ab28d2e98082a4b1bea3a55a3c49edec316c713cf2656a5780aadb0f1f65512fe7ad581cc6d784d695a2e8069bbe9fa342df5af2a538f8779c7debd97e5f3e448a89ce0a6dd1c3a0e35906a46bac8e5c7c5f86c1ba98428b63aad40070dfcf0c54ad7a013618fcbc1bbbda1e4b0a3e7e685a9c03c0fc90bf38ea83d16f9eccf48708b75ab0b59e87d595e7e0d,
  -0x39c439bb116f0a61f425eadae286e039af4f05fb1b995becb4605529f209edb525679ab8bc6d10b3d2b64b44901b66febc00ce8df21701eb29a85ed96de191ed9dc2aefe09762b7f4912464584b85a331ac1e586adb37d8491b493a2357d781e47f5655dd72b77ef35de0e4f56d43b86d8014a96b95edc80c09981abf5365290a121ee621e061ff65259ea72ca87cb501d17e6147d9480661412408e9afead066b3408d971fef92628fce23821b634efa6ed177e2ab34bf5d23db97d4ea830eb2398998b6ff0a373c0ec838f48d2da78a52510874e35339866e27d78d4155b5d8cf94262610a465acbe7bc2605,
  0x1488159554194d478c5f09c76d4c9939b6b99665e4578ff15c5c4db501200d95881e99459bea42a58858e52993e197132a88add08fbf83417f9334bae2ed58d38aabfb1b7fd43ee06921af29709667b6edc960628169a3c29b482e0336e4320ecd1ce2e07e5cc88c7f075e4a17ca5db10cded7a20777d496fa3604a3497b26dc3b939f1d9e26b7cce176a9ceff8df64d6c596ced37b1d67cb0eae996e7de1a20264db18ea7a33feeabff83eb3eb5c9f4ed75d9bc82467858ca6419c59e176d1c9f9b958b7f0d88927ce29656d1cee8c1cefff4a9635673d743f34372d74f6c7c9d4fc8ff161d7e64f36947205175,
  0x452f669b8293ecd49988943d97c34e7445f29c80be1ddef884885694bb7b65e6658aeb1e2b16581e88e24f46dd6733a66d14be762c238f3cd1ad1b2111f48a0f31c2dfa00f6d65a1bb428439139fdb4e1b07712182f24eff5b34e333e4374b8042fef5e1c45d3ec2b6d57930580ab473e24d8b579a85ae94bc0bb6c70c8748e056823a44ce7b577e897af895883aa42599159b8af64a9b85b6dab696cd0b5a92ab68d577cef25a17347410eaa9646c51152aa2f4c17b877f2c1f06c4cca3f455c3c02cb0971b0eb34fbe353a75699b9419d6f3ee3b0e15333ac0b771f764b9d290cb76ef89f8ab07003760d33fe3f,
  0x952a61ecd59ea71a039467a63f6cada398230ef9f75dd07e6e532c063824f8a5fb01834918600e05243a7ee0bb1022186ba92f921aa5d926df41e51afcb14a1f23c8da7085b0a7f1f8e2371e65e3a2d11e2602b13590a5628edf8d1e16f976f4f0b27bb314e205fc18ecdb5a374466c5e80d8d57acb0c0782f1bd474f8b6b35ffad5ef541033e4047cf18b873348c848a8309bba0871e50f51e1079b21acc76bd91fe508e022396f23e17ab9d07534bb84cb3601bded4b9bed4f11f7982bdd3eccc3846045d221db3c39de009cb9d5d684039b548a594b5f240ea78efbcef386ee189aa94da5ac2433186d554db5d,
  0x3775301ebcd6b4f4595dfc9f3c1e9f6fa6c10f68ac32a891cdee995e21733f3588cf70c2bc3fca17fcf19409d74a723ac68880458664daec170ece4b037a1137ca4d623f30b943d6158ee3771738c4a4f6c63041c821655e9b4e3d0affbb5ac915a6865d65405d12f5d3cb556f45f76a8f152bec91008f7b67ff5ba5326708d01a494ea8fdec30735d78ddc3a139326406050d954cf933f85265bb296c65163509b87ded3d397329d9b80d51848fb5e368c3841859f13d41d8596af2752c9b58a95ceaffa110a5f1f35098ab59d1ae8ba474e2d7bc8d870e5f3bb58855428fd25fee3c52042c497a7a887a47aceb25,
  0x3b01176988eb53f3d3934f9551df2e220f084f28c7925de5de2684ebd2bfefc27d6e21a3641aa4a23d5b858f8f78ef5f51975a254debc4e7842de945f9e12fc7435355f5452737a4f65c3594c90a8f5957767f8efa072f914a384c9323b0e68f65a0218b7e8fbb89439aa9563033c084dfffa0bf3944bb767676f35401ef01cc43dde80a62fb564c07e94ee376b5bad0b3f839530987c2f15fb1ba7fd8789812d539ed81c6cc18e200d2f1ecd3b2cd0fa0e55c758c518b1bab9c5283f83cb9403fb84db3ee34eda12884aab6eb04a777462893c2b7a16121b1168b4ba7a2d776e684e461ef38d8b94dc4c1d6e0a6bf8b,
  0x1b7c0d8094b50153551b4b8567aebb88576f414271503ee8743a50b73ff141166ddd9009fc101852610ffa30d30f8447fdccd6380b29b464e82d8993adf59931b4bd14f5f0c3e4f34845da7186924a6d9c2750111a788f22e7244ca8cdcaaee2ccc0e1a9fca4838033fcc25abb8c92e8121ef984f777669bb49006d33203f77e549b238a897accd7f724667702ed1823f43c6372941bab891a7ca9c1ddcf3d8c60e38fd1815ef9b983f63ade3821e57cc71b690f6bfbbcf1f858a5adff3cc5b543aee1f9052b2e5cf586eec32f1b454faeb04682090aad17451565d3adb3f19c0b6fcad6c5a4153eee7e35af7a8f793,
  0x540564e792c928f56c0cdbf2ee9b9d13994a53c1d304184db497f8dc836247a5920041604e30c95bab3b5e88357eef08058063a0512b9d217b592c1c4c4d93654e74ed18a4ab03e5906aab6a8b81dc67d994616a6a7eac2a058425696cc173c2bd8f3e10beb2fa05a31ab576c00e724546b126c66d4d5d0a0c89f57a8691aebcfae69374fb29c8694ea34fd139d256348154ab1801cab40b091fb236d0bba33b9caf10bda728f1d4e241029bd1e291d07e6e2b6860fcbfda57775e53e9c39d00fe0f54cf45bd67cee7d960d7982e07071f1d0cdbf4fbf2e3072e104d28287d417b2ffd2e66c27ac2d042bca9e6f3b55f,
  0xaa2b7fd357ad0afbc8adbb0e26585b5696a3089424ed3c49f01d599252c912dfa23538ce021414f78c4002ba31a4bf2eb9644a45162a4e56bb651080da6a1e4cde7b17581eaf7170a6739a2a5d9b3d77f30b361793a760aa216dcdee2c751ecba11e1fcfc3846fbb2688edb2258a2861e8f2a1cf6df78ec16ded64948b9167f661b9ee80f995f32f63b5fa600cbc2a33f13d70756d683e96c2b413fd4720456139dbf537ce7e10b96a72303e0c9af7a5c66a1c53c37569dffed3e51ae81ce16fc0326228f39ae1952d73d24d8bd41bb642c6a956c4ac1466eb89b7fac66daf534d56d85977f0a612659f077ebcd9c73a3d,
  0x7997339164c9d3619185d03b713c16afe5b53a6edf590ea0f285fda934f5804e5c09ce953d03a4a01d3e0986ae961c2660f0d257bb954f718220d355a5110981171babe6f0ca6c5fb0a10783ef173a859429668bd39557ef981894e9189f0871c1dc2e86cb8b5df1d499e38ccf77da8d4c4af50b06bb127bf34cbaf40c5a8c44b4243b0210ec17b90a34589f889d1b5c81e421755dc922ff5c4770628c7904cd1ad7e1fd135f757f099a19f6556abab28dd51b5ce39f9c1ff3f16fc7d99c015afa15fe1642b3f337cc31a35e2abd7c2a74a90a3e627b21d9f0a1aba750239be214e633c5b50acb51acc9b6108b0cd7df71d,
  0x54bb26af5b01fcb1bf2160d99ed50e45ccc70ff156a677132a2ef33bc15d79b9f3b9dbf5efd666a6db427f4284feedba44f65a81a4541e00af849058e46c7d3ce4faa0874ba5f554961032bd22df1fd8db17c6cae483071209a4f60f8a50ef1b61805fbf5d9680e8794129e1db86c3cc2dfd3c2aa6da6125d358f92692ce92a04df06894526acbf3d500c7784a58ab6c40b445145c978457cc2dba3ed4547f0aea41311f992f7f544b0aebb7414604ff669133c8634cbbee59cccca1921ddc23c182827af51664eb61f2604c7aa6d582802d976c6eea0d7a290f679cf6646ea2da6c9101619edddca9190cd488117782642d,
  0x1cea259535e3adee86e3231a128118b8ede4e90c3ce2a8f5f75855dee26569c95a56be4df6b079a581f291ab7b53e0fec88052ce03555fb1a20994fced63d254d3575aa57a51e243bd88593538de3958d2ce3c797cc85e79ee51379d7693d71e28f570cb9196b8938d1a54ece3f06de38f92eb5a1679a0a72e3152991e3bacf11a9ef351c084f2434dd071e261b3372069b1af3bb15ff9c2ec97ca9ca5c23da29ff59ddd8322e0b062343b0abaa36daa81319d75a6c8d0f6113c4a1d47f1801ec5289b7b62694fc4f175809e07d983bb58166a2c74293f9d1d36363a742532a84b4bcc32c78a0e035191e72b6701276c52eeb,
  0x3e10238d91449c88df6f343e4f6ef69412ffeb04e2a53b5444727d11b0a88b45209e97c8b47c54ac5c9ba7529fe5a48ed30cd1bd0176b54dcdb8a94b1bf406120318699045d15f352554df700aa6d5f0777e85e314f806459e1e1daf2c92be37aa419ed75982aedeceaf2dce37b8fd782f022b7becfa3d8e62cabeb6fed7ebbad1b6e45c80c3262d678c2e877670d649325dc0a5dbed084dafb3082d4e621675369dc2ea33dd4cf0e0cfa637808c552e4fb6f3d54793f6010e3deea82b8950e700485ea7ba726a431d43a8f894c9f914b4176185346680a1c2f00f6ed72cc8ee52fcb2d49fbd290ea23073d0aab9ddd9acd8b,
  0x1068d9db9d8f64df0c48fd77a784a1e745696ea3ce6e7fcf5781f10129414a5acc3383fb95ca14903eaaa5c30fc8b560278f3bd73b5f3c6134cf24f93d3ca8640c6c05fa3ff7899f6453501ea1ca0be3fdf19d22ce1eb53cf26b5460228c5553ed13e70cc266247e9d9acf9f5c3a326c1e323cb087275a111f8e7ec439e94916b1bebb3f2307e2939a2dfd717d858f7194f68a9348d9cca2a22780016ebe4091c06c49e15a76ec8f01e41fb0cb93e6ced1fd26c4d9f4f8b96c54ee748f1e130edb78b474f0570b0af43f3be94939d82334056d3dcdd78e32cbd7d638ae71701d4f2fce7f7c3ed369d3c3a6731874cdc6ed9351,
  0x55ae06faa3a2f6e4b68b727077878a5b238a044955a453154432b2306d3fc14459a6b6934bde55f578d9b3a20117eec0e9a56a5654200fcc343e9988552c950fd7ce3ba3e24a8bf18cc50da11783a644c8a12ea03be54e775a28fea6c027c86e8c0e641cab75ec59fd5e567e8d49e946e76a7b4c4e8578a21df15e74f189ed3d8038e7c1007c3e611c19e3f4f00b265e552f024e51e2ed2cb86412714b25c754dc1b1385d8daac05aa365ae79d9edfb5a8c5b0db34d3a70241d44f77aa2cb794c2e3d040f70d0e028ea06c1632676bd786aa3cce3804d602651b1fb8b4ffe5d2ecd0e0ae4e96555800bda142f77c92aa2a3445,
  0x3747622d8c4a1adb540e749589b171208d11d4824f9e3b83503818a6c83aaabdccbdc506b7431cd349d84abe3d7f6956446117b88d5851dc7016e17e389c4b13b0eadc6216d07f170d7cc8f7fccf1984189dfdbe7994b6dfed23c87b92f700a76b9d9b635951ad3ac70efd1585b65b0af65d17fb8f3c2e89689ea2a572b5afcf731dc63bbd86f4da5c50d50be9e26c9d7471768dcf67e1d541b8872958caf8c783fdc16ff0a4cf29f2b449d591a1d3be4e2a19f9cf1ea7cb630ba8c06d683a270ea76d00f7d023f87d86161319f7f6e57c44c0c982e84e0f034abfa1bbcbc25f0fb8ea6ecf2e6b5ed139a4f31331c5cd7159a0b,
  0x160afc21cf46f9e3b6480afcc07319feaa009d93eb1193cdedc7a5bf43a4b48ee1b717b9878ff4cf4601c0db1ae733eb2a3208e6d0f0d3fcdb1b13e7b7501dc953932bf2df5443217ec4a078ceb1f3838fcdbd57e8cdc62d3f01a312a571361f38545484a3ef79c83c200cac827f3a23356994fb4f665eedfe55651d5ea0c03eb3ef1512755b9f8a0c3da5f4bafb8edf0ca3a0b2273e2a3dae889e44984e23453605b2a6292c09c050ef6d0ad8264279c9918fd0ff307f762951b532ceca2e474850229b170256a7a4d80e48a8f4925abbc6a9506273d38722f038a367f311d66c4b5540314cab85d21bf2dc884baa5a016103857,
  0x2c7d04fe2bba9e23d4027c708c6a36b71dd6a92b9ffa54ea33a33eb58978f6064c8146498425e00ff1a77b79d92f55b5707608c859e6b8aa92aa34ecc8b24b6319dbe09187c7c823e15759a94b40efb9522645bb190ea7d36dde6a85480f4da3a9d1faac068cbaf3ac7e120cf874bf6a167db5834cb7543f3dca3c1a33c67e46ed78462101a6eec6e3f161b06006ed48593598372c65f1e31f0539f1b826cc4bd3e870cbb4a2100f5eef5462197733b9a023075ac60cd4a8f08d19b7443343f3c737270b1926b2a347943bc8f96dfd3c53ac3cd7eb76f99c993a02468eb8763ffc34a732f7738d44887a82880b37d66e9a4014bf3,
  0x1bb635e23005c2a0d5d4f7c1a81ca882b58932dbe29ea1e442c3ec37c87d0307db56b041767f1db270801fe70c62dcd93a5b7a872dae4ad2325e6dab822dcaf194f29c5da48afb05f320977e5c495a0c049ba3965398de40454739563be621737f06ec5538a812c7a538125267c0c8f7f3ae9ff1135f3f4e957c2b5e4b35a68b4e07565d02c9960d60f65f00f9a6ff73007ff74e51c42aa02f558f0a223e34c0628788e0fbb15bd57ac85e1ecd6b2bf0c1f22d152c0ecd0f986c0df14fb4f439ebe70c96a2098ddd71a0ffa77f702d8cfc0a7de6fdf9b72434974c2286669c8bee2ec67df730cf3788d481eb8e68cd303296c7e05b,
  0x8832c931eb389f8009d2f17dbfefa8549c7f5adf30d2bef5073c25a50412f7d70d44fb4be865088636674efb975b8d54e7616acf3c41e39cd6976965fb6371ad6d67ac1d91a4c3a07dd77a4aba0c6c748ea976c9492a5afaa88f722a6eff642ab7c147ee1c371c321bca7cd9d02884c34cfa81b7c26d9bd337d05a438fbfeb2d189be54a524cfc704c48cb046d1f29d601f717f538771c73e5c58adf99c2d366079557458438d0d85eadf46e9cf06907ea533fa5475e78c739ab2198aeb9d6a6fbd9c30d5351609c4e269150bdec2994e3242d0fc2ee0b6e2190ecac6a8e612c18ade8cd820dc7f78c99726975a02c4961a2a1731,
  0x5264a3c849da1f5d3affd59adacca56f37732f1b12ddf9d085f0d34bab15b35bf1c5a8b44f25fe3fe5b58a33a6c730599764a23dbd20142f8ec5afd3eb8695e5555825da5880dd72808a619f4a320ba9e7e4cb67bdfc3e2ba6c792dfb7e217fe39950bc3d3845bd8de79b4f0e39bd0a0c182a0e143303c649df89539ba064a2847ea71f2649fe342b9257da017d4356afc4dc5bb6da67221ebeb4e659ee8e325c7b74ded09858bfdb2163c89dfd8b2e68fc91e96254304da7ab03f5f70346f98de2471ffde305d1238403d6e45de8047c53046677828a9347149d532e81e5ed5ced17ca04f1d38270cc3b38aaf97e7ba4fa523a57a5,
  0x8e893015bc16b42b7338bfc91364e2b366d7bcc93eead5f5731f14a6c4ddf96d5111e2b06c02b15222b4c93543a40ea76c212d8bba71bfe05d9b9dc5ea853a5d4e26a97b3237336240be3474df42d63ad22ad613ccae5810aeee0f92d794a870f5e50753fea8511c81cd43189e354a23191dc19b00553a67cf1dfa3c195c79894192794bb7d649913dbcdcaac971e7fe910d3424e0c8bb632c03d7baccc3e0db87a6479050404913e32343dc12e23c71c81a8572ca6232bb48c250b2b7dbc41dbeff93c4b9d1a0a026086550ecd6999274d8a19602dc68b02458d5f58f2403807de988e7063ea2bc7a8f5032f0243d06ee6edfd1895,
  0x5b7f32cadeb43f5285af46772092f3c0c1df8d0fa4d92124f3f072e1423c110d58d19869b222cf27627f29f6084ae19282e5a4439696f2c5192e2a4b293107443b1b30e5941351f6a32654a742373f9ed55b2382470f559d67825a424bc5d03ffbca8cf048893655b0195f6884e1be28b96b4e4c759f18d3ac5116a09d642a1dbfaef9bb4126919e0ff226ce5d90c9092d1a9f348ae047c953a7a46a350fcee4eb16553d54d23d4f46c1a12a883da880cb25370731a8bd35a1f390894715a54a9f408fd1fffce9dfe6f6f66072725dc4af51bf0978fc91c89070d7af97c9cd18cbe8dac5aeab8bcb61375e4dd74cb31ba6e06f86a90f,
  0xa76512e472a9389ccebedc7ec864f7e8efc2bc71cfe2274986687e83c3e381e9f01514241789009a1fbceb1952acafc229bd408c1db47a8c0339cf022d9e624e0abe58c85f28ecdb8787c75839552566317d79f4834ccf97c0abd24684045f0582eb779f0a7d0f6d10c0cdea9499d932dbb029a47f5d8e040cd793fbf2302ca8fc3fd48b57999ebf685f668f3f268a95d1346995dd26080d34c11d4568597e1e13fa8060c0d4d0c9f8a626d82a2b9de6fe9cd31fed8733144e4f4ec942a7d38578a343a50a3df4c8d1f0018141a0efc0fdfcb61df9a87762944d5c610fda7087bfd9daccfbfa539d67571450a508ab64d2aaa7ed557d,
  0x2a8d4c7f784787520fc2236e683149191f919cd58db7f9d155bec0f2e87612820995d39560eed8287c4a6a7b2b197e144c61a5802293f8207a88763b0fe9861aa2db6a451edc3507edff36c7367faa3ff9bfabd6b86dc10ac3f300b75a373ce1c036ec4b11ad3df4312f34193225a8dbd4d461fc1f042090ab6b7e7d12fc6f53d73cd6b87048abc0bd486c12e10026a78792990040944b717b1e5b589449433311a558f1d3970f3e8e2bc8b5d2e67f46db303d85ec6312d9be5a3ed1625e6a927a65050b30bbf9159f421a7394621d0d4fe9bd40b02f963d7098e13cef8bd89a48627f51995c1ca37eed7ba6ae56b18cecab5f52df89f,
  0xffaa5342e07c092f07ceb7894b13b682f1a074943dad79b656afaf411e3d593be5efd123cc2a4311191f66dd8899f62a9d077fed8f627a8cdda2e5d721a33f111cf24ca9670c2011ac37788cb0cd38af3c8cdd1fbfd334371c4e2f530bb5f43881bf00cf5a7d2c2728c6f8fc12b75d79adb000cf90f0c5c82bcece245d2373a100defdb21d64a112427e9786092b6d7c26226154753576e58f02383869bf11524df87f90ea5df850fa023a60e9279c8ee634c6dc818855bb7d7a251abf5c25596144aa0259189564d981078193e865f614f803180bdfaae253f8be3193a08bc8a14a9e380592cd54c803f51ef768fc228b161f7b754c5d,
  0x88308cb202dc3c3f2334c5611da161fced308206c9c538f4e9433249c2e8814f0c91ef6c312e92df9192c7200a415bb1c1c904f36d3e8548b4e290069e1a4eb745890cbd462d970e415bd14de3f1de74fc8ad88e8a86b9d3e8ae10dd6ed2e80eb3cc9108ba84f5166cb10a27620b8178ef68a9fb4744093aa9a973c21171c855a6142d0825e0fdb206e126fcb98a0bfae8fcd4ad3455dff99f97a533e0f1ba9fd896d6e83268a4df8e3d75caf4ee4de1ad1160b94225326abcf158627a0c57e2dda1162ed1c0661e34f4349a10153eea83a732e42e2a46cdd41d31ada21fad6431fbee0720d0e7cd5dd961c2e49314e7dfb3e96bdaf0dd3,
  0xe20d4eb7d9c815d3d7f6f1c58f295f3e7ef355bc726c99c5813cc9f67a884ac832f45b37db73cff1d1add50386ba4bb9ba8026bd6d13197da86a81c9e3f658167a545d1fafbd1c63eeb3d9e37e51895e00e4f642607d8110d01618393a4b35aec56e4d73c17aaeb37b3b70cd5d56619816d1164646d4679f2519ca1e85a1f61f8aec8cd49bdc2554df79de7213b2ec58a8e69bed436d172ce35e91715808c83167bbdc89920b966a40c233ac8be3f8562134e542a5d4c083ec0adfbe549cec34019336ddbe7645e5d7e24d906baa1b3017b82931822c4d930b3ec50705328ca8f70f60b708e23031fd2f4012f1052b7353cd5aa0c774539,
  0x38fd5daf86b30a5894a18ac310a58c46dbe5c1c0bf98d21aec42ba020de318c78a935672a8fe8f6528620a5f758ef1079b36b0833b403158ddd4e73f92c43ddde71c2afe235d74f2d3ec4514b3f0c3dd70078cfaf17838571f2e2feba47ed7194a6c075bf717d280ce62de01ad8ed8f7236672637d955075aa55ffb1c92784e5dd38b1908a129b0dab07fc77407fcb47136cdd84c251bdde00ac5ed86770258c36193acb5046431d4be8a7e9533b16ec4f6cf83a6b182c44e7db2fb4c6d2b61046d6937c3c352d87243235c584d313da3446da731702734d94b887c2d98688c49a4e00ea991645ad8c48ed6bba31c160f9dddacef53fa0b5,
  0x37c12be2585af076e22cabe577fda243d00363cd6d5610025ff36693741a05707e346a8930fdfe82063e44526e5362050f8c73af666d97109a25ff7eddc9085705ee1ce86fe55becdc794221e0b714cf9cbefaa66405e0e5214ab926071a6175b6ad05938647c1a227f62e381ed84a0919f334d3b3cc4c98a8994fdb6c4ff4ed9b9b91e1dbb5c4b1220d49dc7a6baa3df79e19161da41e10d3a97ad2ed66cdb5c7f13161d9050c29db838dca4cb17053252111a4980d4cc42517156443e4b6b4657ee8c56bd5f3acf6185918933a711868c5c2cd72b3ea1b1e4e200bbb4f3ca08cdc42c232057eb1b3f53a49891d1eab80dd23b5daba21839,
  0x1a647b5222a7a293b8e8b7fd5566da701c2fcf1beaf3f82a26aa298ce2e2df15712c67ccc3b6aba98c3d78707e628580023e97e04225da395eb15ef611102b9c48abb2244626ed1b2c67da396217077da8a26b4b0713516aca7981db081f2ea45c3b1b3221230914eedb9cbe4f0d0cece991151e91bfe49bc23bbfd962e245b9d12e30ba8aa17e0eec884e58af487f7b40c0deaff604bb358a39bf8de245855f64e640495c1ce5ff676ee86b04beb454fd4950559dbd80004465c56109307345cc300e69a9a476d9728661925b92ac2345424f0b18879ea9a687d30ad681c5851f04dc0cd2d1b272575800fa5c644c43a52f5e64fc262a65b,
  0x3032b0d508afe52d7a2fca4cdf515db5eda92ca08bcb415134ed69fe39bf36b6b0b7fcd19b9ba3447017381ea7839095c5150881133b7ae347a270b684e1aec93584aa5a415c397bb4285e748d21a33c2b85e652ee7d70b40af16ca17a47e6bc80504b6a20237639b8dc64e3e7bfe1587230df434be4d95902150b73e6ec05c442a1f5a6ef0175aefa867349b70b0ea914183b0d76fd75b5b6a3ceaf6d9e57c5b0761b9c853842a634041bdf6b57e13e8e56eb1239657e1ac88599682b2777a3a975c15352c1755a026ba87e9d9b2197c8977b42bc5c6fbc6024ecab4bea5285d2c4e7a31fb0a8a94e34deec12616ed05ee5859144a9dbd759,
  0x10e5bd88ad410d63eca2050f3e0041a4a3d2c57b6e7f2576d0b03c698b9a43613e615aa3c780d1a0b2521c1ec9009ddfc1330bee208e652beb24625808e65d480e5f53d06169e9039884aa8ac04f7f9e44b0e3e4c144b2d76d0ab9d8e38163d9aa840ed9a8124bfc60c5a12dfb304952820b407bb954def7e26a48a57bce220c1596fc51f88ad74fad750087dd5f6b7d8fe9b41707ac828545c132b9b2995d6367df2f8379decc06004be47b607eff218df1e127ae907f1ab73e800fb3ce9989c5c471e9838ceb081aac463514d314360dcfa2f5ed46559a033387a380a7eefb5b217121492a6b4f78b3b9644f87e34e591a9ceba698a6609b7,
  0x70e656ece7bf881b96a143d41f2bf111ca7bc4366dffd3aa6553061b8c5c094693403666c36e06ea853b951f22bb52997890dcad4e4a5f337504ea9e0bcc2e5fbe9d499f96ff6275e0c5a437c78610a5c753ca58968d0910f36a3df3bb93db60ab32181d2626d0cd404219b1bd05c6e519a6af836f23f134ea7b48b634747f2e986db55dd8eac74982ba2a5c8b94338765ae65e410de7848e0226dfdbb57f2e6b92e5f8d65d48066158397641203f33ad769e1e9140284d272da798e8a00a0f3d16276ceb6d248419214a59b584a9cef8bc22ed6242728816cc547fa25467ab4102561984d9a2c19e8ffc96a98df10c694ded03979c5ce46bd5,
  0x2c636ca7b227848234f39ac65e960dd34ed7c753b03d4b4561112107834e2ab15710776c6c4b85aa96bbf35928ad9aaa67b6c7cafdef42cceacb4b737bbc64f4c0163f5d7694f79c2931b88c00ceaa3c25c2e682dcf54e7a7e4f97f8a5480c2d0a52b5c2a578cd06026f676cf3710b3798b497c7fa2afe0b6fef4b9f84f1497f8386af558364b2aed53581696429cc2acbb798055066fe4d1e14d13a5c3cd8cab49eea144a4462c5ce67659354241643b2ae525e84e59cf1bb52ccb171c775b18c34c594a78e03ce672393530a38be6e1b749930b35fcf50dcccf78e25226dcff8431e59bee2cfdb88b16368761a28d2a5c9171625d0306a658d,
  0x336c3ec26b46f789178ba1be452567b8e97f16631026974963d12e858d8fde656cb3b261c0eab73100997ca021f73f68d67ec20302c29cbb9d4b44c593f7c3ce0694846f1b3b6127e78ad37f0925e221017f3f8629c90b21c60e7762c2c16281b981c8ed9516d9bb222673d204edf0c14e85c4e51d1d0f574fa0c9013951aa9a0e23fc6b5f3b692429c6b241cdfd6b09c7581a7908497b673e13e436db910672f7d572b455b3158771fd6835bbe18953d5d2e17ce9cbbc33f5fbfe4eb4206a7608ddeb9701686ece56cbd5a36f0894d03b03d35d0fa6465704448f642db569e39969a5e385bce76ee7a7f6c4556df204076a22ebc4899477e0af,
  0xa33cb13553609496e26a6031d943815c6bc8b2f13aee20a0c0eaca9a89f720ca7207bdd451495843196a0a93dfcf855b4b4610d8f4c50490bd3e6cdf9ed79e77c9b7fe984bd4703fa766bae60f3ad89c7b37e85aff9d62031bd0a1e5726c0d16186e5eac75e6d05c074bbb3cec2efe993c5fc67f62b2d5c2895e4950d2f8a6e1f7588d151a489682de76b6e1565d862f617dee2aa276f268416ddc6805cb06c46aad99f5e2abc602b08f9e6dd3052862c979de6bd46bdd56f01c81aa1835189fcffca24812169f21429d56d1461e1ce27cca3076bb69018f7f78718d7236097e439deb90ba029ac07d4a815e9aa1316f51d29480db85ea315449f,
  0x1f5202ee06049c175f7a1b01d4265c8d7f64cfdc31ffc72c8036cdaee4d1d20051fbca774c2ff0530dff2e70b99173ff84889faf0f6a07695d8d8babee1b6be121f1ceda3d7ac1668dfdf668bf4c310d8c8a60b211b1b40154541575e66cb98108853fdeec088dcad778626b7b9665d1ac5ac743da616c6cdad0dc76d41024f126d1421242c96c592544407d7047b9a50573e057e77934b2f7644aba265dce437caef074072d37a6c7f215c9becc61d6e6dd878a713661536697305ccbb8759e10965cd0a705e67abcddd89ccc18a92a00b82526f6ea5f32aa0017882671455928bde267df4fc42136bfd7edb6a0960860d93091126a1dc7c81b5,
  0x4c06625d928d60264d75124b058a9c9dbd9bd2e54a6db5b37fa49fab44b54233f2e956e3ff8648d8a0895920986ba340b172e3dd4c014f0a9d03fa56bc69402361a8ff72285e43bebc792d27531f6d54b5cc6ff0e8919795e97f282a07297df75a10b9093bca7e156cfba2d4dd0e68486163b5e1cd7cbc813019d7586be36e9485b9cff726c83e0076e03577e460ebab5df2071f4767a2bb4c6cea9404c4335c8bbd831f81f322c11836a4ab9479944aa273efb53fae5c656111ae11c8060a86a255c6db83516662ede5f2fb1593c9b0b7adcd004e6fcc0ae05346295be8d0a3b6cdd6bfec35db5adf54ff538352c42573e317bbcdc196bdbd827,
  -0xa534323d82bee17c3793a516e0c77be1414f6b34a1517cfce334b1be75341a6ee2c7ebaf46792e3155859af80f647ecc94d1e16961a105ef2b1eb3c1089c979eb8f4fafdb999928d529937603b6d12baf1c9802f0d42dc01e41b8a6228eeb4f112f6c066cf8add78d31b9dee47d2d640c6d9b03d25205b49287ed7e17466d7513a468f27eafb5d68385b7839f9b43214871839ee3fda564fc8ef21d3df8e53aee1c73b6412be1b895341190e0e2b03cf78e5a3deca763cd5531088b868c80e2c086c8992ef6c043aa8f9784e1d7e0ae880c20df201aceec72880956484d6d605e63319421462887593d0bc17e797b053f7e324ae78f0ba37a8e987,
  -0x4ae563566e7e2d27731d0eb4e9758cae565b12896ee179e8e75d73f04e7325018cf28773540a8f823291bee328f942c026d855fbf7a0434164ba5000e5fe8001479c4bb6ba4ab90c8ef6a923dffb25474a7cf1776ea20c204b63980b848a96ce46c8791fa99b191db95332d56a0a86b1e46f3901f98af7d72d7ea7243b7fd39cbdd29be307ac320b42269b282f5c9814edf0eb342077cd920ec4ace4e3b25dff59670e24bb0430edff09476965a4368b162696af24b277adc8ade9c3ecef18265ac865569f33adeb3dce5e6a2f321275de3daa5cfdabb882f289b33e0340fba58cc26436444c3a60e8a02a4c188b935ecbf83486fd7285faee6cf845,
  -0x303ab4193e344d1ac7a220d31c84568ebb287420cbeb3d6c211441e0f115077edfffb81af366c77f291ec728f666f9c50ca3b04a715244af2e23fcde741a221d5431e5a02023fde128158e811286529ebda4557a98a728e1ebb7e002b8c6c0e8f7b782c259c72d160d4ebcb4ff1dbe6f8a694af1d75f0abd2452f4124d1b4411f07038f6a62f7f30a421ad76c4e4845c5e763d92ee1ab22c5bca66dfca26aff2f7e80112604236c327dacb209c12d8828ac8c39798d90d7aaab6a9cc0ceed6209d197ea458fe5a1f80084aa9a82cf47c92969234f77186f4b06419a1a53b2cc279350dbff5668c142ab2eefe50cd8cc45b0bd951bad730f2e72bd686d,
  -0x55cc4202cde8ee00a5245e88e12426500e3a539b4c2b8f8fdd8f5ea84012ca092f9afa72b6090346318bc5143ec6151832937fe3da597400207faeaa06ee210099a524b463aee58a0a8a5d5e20eb5033686c25679ab1cf15e8d350eb3e720bc45549d50e9075e5537d4a8800116b6a28c5eaf7a13f0a3ed45e6099f0a625ef6d7366820eb54f2d91ad38a1d6d122ad3d524b9a7dada0b35e84f89c0126caef3a68a0b2478b1b658542e8e6701b65b5253e37aa74290f4e35f3faf93a41e5c7c243b86b9ea48e8a5ecc152b653efd0efcf1e372d696ade6c57b54b477b946383f64191ae270864976d5238d005382cd190a6530f8110b4d870766c6639,
  -0x93b4d0d021a8cb453acf071883535d3e7e5370194521500388c049cdfa7656e19f89bbd6928d1d214bd38c4ce55c22d4ff8322167307d36e37129f0f8eebd6243defc871e7c15edbd4a139241d37fd1c7b6b494773cfcd8ee3351ba3f9eeb6f44b5fc758f4a0d796e3933156f7a6d72ec8431210d939b53d7cb3e9ae70179ea5a312a646b052e2f68986586372447aa9835d089c5ece9350272f611e865a917371061d8cd661e57e60c4ce59f0ed4d99598db382bda0c475e2941453ed533816d9e4ee2bffd14307852832ccdabf848dd3de5b43dd2bf71f49b519a81d9f5e5bb151ea97f85f281e60c9bc3e9bf7bf3942d8ebf5184ec243ebec611,
  -0xa68568136cca0330bbd1703c90fa501042b5b5d093f739b3fc171dda7dd70d7dc17f7c3a6916df79f6f5e038cdade8d1722746d689bc9963784e107bffdf4f231c11869636f36729e4cb2b6f760a84b558f35f5406b3cf37fd57ca87e670f42fd01a6be64c08f12a2fad7475e471d9303c06fbf5dce96fbe90e5c0ddef8c521a0fd2904ad4cdbb265732c593da8d43ba0161c4ce5ceb1134125aad7fd51a5a3856a2a01b4c5bee99cb29738370a8e238438886475a9de08d6e09e81cacb5b6900174f9027763b099f6058f2146fe6bbafc3ed2036d5cdaad2327605f7c805b0171deb6b7633703d720672b860bb07c898a9834fa4b35e7451c298e360b,
  -0x96f615f516a163e19288fa103904ee1e938b91d91142f861014b183c6f708d11c4abdbd62693bb7598037a2a0a1bd28884459e5debb041132374836240f6bbba4527ea5d6936e75dff428dbd62af77a67d25370bcd96658ad6e82efde8b604ba24a7b4c1a2da60c09f2829f70cb82644a36903c3c2bf515417aa3fa6a8f2478498f4f7cf2e95f8a695b5c7c7229d6b5209ab0f44d6dd6fe8c508ca60c9e62ebc46ef41020769f6d4cb2945d2b6d1f27aade03ef5c4bb9609adb5e02973d08939ca8666d3290ee2f0ac0211209297aff1ad3c2e9ee7721d8a0c0064e0006b958256ca2a42893741aaf26da9062dfdbc025cee4767a9eafbb997584316035,
  -0x20bf04f3e09f216d447af4545217472840710adea8e10e73663a302ed40f1a22d941458f72ebe80e5dbaea5609331cb58c43aef76dada6051c9fe4852891652e66d952fb12daf6bc6dea340b3b5b9effd87b7d884868b8c3ea5a7658a5dca4625ddb76440a79590f523bedddff00720bb37dcae9ff48c10ee290bae936e32638c356e2962d7c405274201513fb0f66745e4d5e1190f7d3861d732a22c7f939310979075cce621ea7fa19d651d86b58fd10347affd2b55d08d233420b6b0f651a0c23e41a61431332685eb16aa5137058a47e33ee367cf2b027d80ce6cc477b04d81f56e946b7aa0f7d96f1e12dba1ea65f23695a2edd1484acb239a9f7a5,
  -0x2bb064f3e5c286fdc85ae350f0a0b4a8220db85f0c6c250bdf79171866d1272d58d55c9251da1f170728fc828a79b4cb04620209d545c0a397465735301fe8f22ced22b7ef55455c4cc13e6b333610c4ea87367536ae5a3bd25a30180fac3a1fb39027c0d9d357579e25f21e01ea8d49aca035ba44dadad974c1d6d05937b1982179848c6807b36579d29bc438f1d40dfa154ce2ed3933bc80eaaa40ffb7f47161d0028805355822e876be2e99b57ce98cfe243bf68485e51c96bcca4ca3724416b463ea21c0e01322d3f34162a3f7683ec6b6d04e27d5c61d39fe596e8d7d4b3e825e8d9d01d703bf36c5eeacf8faef0f10ae00fc89b4d18dc0b1898997,
  -0x23149a695641008df8297b4df044b54be82b177c08149ae61fb669ee3cce7c87e82c8c10caeded67d1e27d9cd6f52ac672aecdc95f278906434a2a764378d0cd3ca98a7f39190280dbf4dda673f0d5a8fde2ac7f3aed7046a2c2a82831119706ff14585d7e213e1a365ce00133aa4f836b9004b1915428ba283179eb7a2aa4b6e72ba41c8064cf55813bb2a52a8852fc183ca859b4bd3f4f6f92b3d688a4bdaf575980e2ddcd168c21cd6643196df33dc94d41620b78fdef4949f41a36180cc5b421acfc5c9fb12854b3a2dc78d2fcbe52000c114215c4823c10526fd0b8d7f38d81e7d3c77ca975ddef7354a0e2abf192cd8da3aa4e80949d6b238350f33,
  -0x2b68cfc6a51ab4052c4ece5d14ee310c3fe0dec4971bab860ab9b37ecaa6ca23c544caf9776b79f4b5b0e0056ab4bdd9923af07d13fdf8770aec08c1b1e8deb8466909702759bd928e295bdff1b160aedd2a6342178e0fb8dfe548e3adfb95b110cfed30410f55ee6f593daca09904155309354d8b618b0bc7c3dbb046f9f035a6deaede6d9e95b377322489fd5035b9098f88889e2c48c565637d8df8f638ef628253f9358bbd37c136359c88a5eb0dc81d1ff6e194275c89bf61c1b1099edf86d7b955521d44896453fba5254badbcb4a8476173509bc943990c0c804ec485423282626b788ad959beb5e437203de1202b285d7f2d7d043a52159477c47,
  -0x75653f9d2fbbe8eb4fa59b6a186d0441bee3a118671e69ebb99648630f03c8e86a7792e500699a2b3f8083a58a03b601184ec2a7f296a6ad0b2ef48912298f1fd820a1d563476298887b8f80f25f9273b02bd0d8c7414435627cf64425c81af68605df927ca52737f6ea2207a5dfdc0d51bc44eaf7c1c0f672e99b829aef823fb01abd7dccdd307c4f3cf83f4615cf10f925f9c67ad883c4984191f934e10e5565bcb2a2f987cb75c7e605c51bb4b1b9ed1bc1942cf674a981b1742c13f8acfb6d8af37b10aa6e97e661a8fb90da8050fc27cc7bcc70964f7f9507b6492fb36a712609c91b031d48847d74ef565773717b8ec1cf41adedd29ff91d41dfb59,
  -0x397b8b231e4db91a41689753d51e0c644c71e90b326f72223e47d06dbaddaae6f0f9553eb86a776eeab1b1f336404bceb160206929492250b7608c204d0d4058d8bea9b37408579ca839367aeb270d8577a18de3ceb0a4b7f70cea36420c80fe7237c47b95bd24a155d75b23dbd8e0fc81e3378f680a7c07a800f20d2c51437e838b6bdc53915f38a5761689c774b7255b71d857e47b9df38f90bbca267485c2aaaedfc8c6871e4d1bfa8a5525e442d4fc4f21ea4e8775ba1a6cc9b89e5097a95ba050734b4feba3a6ef02830166f15b53e27708ddc586aa5ebab173301e0ad6d69656ae99ae95a2ec3e82395c1ebfd521d5c6cc96add9fecfb183c0636cfb,
  -0xf8e0044b756cc5f7ed039dc94d4070eeaf03807fb9a02db701e5aa5c11f5335af95c15155f8931a67e97648877f63b067dfe0b050a9f06fe8683e6a92074b79bd7258fe7bc1c3498d48fc7110b040b8e23bd76042a23d5b9ccfa8a67265cdf047bec010efbae5998f53f5e4ea4c061fafe51377836195c1ef668af51f7a3cb6b43d1742042de9f2cae6d5c8579c5c5a096c8af6a145655c73e9ff95c10a6bd8be4009a46c2f4783200b53a2774fd5ac23a78ff2d5b33153e229df4371b996a5e6f4e34c16413dd624383895ab2b315177e24c1af47518def8e3dec6929acfd0e37db50afff7aad19d0478fa11c1078193cafcdd3e39309e53c7c466012b39d,
  -0x9d5eaac5e6e8e37ebba5245713142b0eb087a20682c9bdf91d0aa89c939f6ef09b241f930333de9449dd345b64777679fe10d305307766156ad67cb3e04735e8087cc79060b7d1399bb1929795f7ba60c1f04103c124aa70486357e233dcbb40c8f4539107ec89dcd57d8c3550bf9525878be820a8e842c689ee078ef21567d19c376022f5fc4efd4fd88b3ad1056a8536b8b1abddacca41ac487e3b4e46866eff0fed6e6842b8c2d0e4566665f60953a777e5112526dad860271d5d06b59e59a12c31b978a18c25854ebfcd46e55dcb54a1f901927465651ab671b5adb12acde1d74d7395d84bbd9e15535bfe7990d27d6900828063fea4862b989d65ad03b,
  -0x1676b43f876502f2fe2024dd7bbf7362ed1a373c20223e2eca2eb873df75e917cc5e7d54a020b7922936e105aa297e91d2804d16fa466dc9d113294185e14ee9f9e88e5f4437be4e3b297eb4ccc5f3afea4fab76996e3de8380fb9798f57507cb94cffeb0a16ae94cb3cb0767432b9630990898e53f08beee796d7538632b4efb7c52038de8124d84a094f1093a9672939146da9abeec0a71c10bd7c9ffda698c246eb90da0b9bf93e79c09e8a790a2381dbeac74697c9b050cd62a8155e2c0b718121bfd3713dc21cc221769c6e9b4aa09e8e6c136c08f18dbe019b160f756a55e695187bcc2dcb541e5c1c571ed684ac589f501271e80685101ca067e7041b,
  -0x5473e129401331684895b00a2bc27844703a7641ea067125cffa9d822491ec325933921bfbd8df1e532cc14938df74e871c48158eebfa341df62bd247f83dc9288fbe85b659ecfec8c038a3d93d0a9f3d90281886b6c9764162babac7de00f6c27d6d28519bb412e17e5282f3f1d5378f9412e83b714151cfd2a7c4c88542c23c769ba6b0737a5273cdd7b87537795dc89c117e3e6dca6855adab473d084728f0f6a78ecdc0c75b4d79229869335cd223b994d86d554aef5de2b6cc5eb4f03a63457f44c2404d5303c34c91e3f42ef5c2725049c4921288e858aa8141e3262343ae4771ea89c582fd9e0ba5777d5b7acf8ac05db88b96d7cf258d70c00c351ad,
  -0x52eb9ff58077c1c6d9edb20238929275c12ac480287ff9495bba667c8b9cf91df3211102aa277cb42553bc6a9fe17db15b286a8b1670fc0bfdfdf8759e29aafbee04a16b514a2cafea9025e66efde8825f024e4f9d8d3b644b51a7eedb34c68371c7a0508dcaea1a2f5387516cec29092db2b639a0d36427388aea66aa0c92b974eea08543ef7b1a9216a58602881f1b948000309b0caae0db57f7dc6b6d8e8e6da8d3f1a53e39e9e132c1ce2637b9188e981db71a68651e29bf29e90b030a43d33d491c80fbc5b26be0838ec1042cfca37b0e8adbb2e4c931fa4a5c0ade1765ea7c8895d30f916a3e9803f8f20af7892d56dbdc018af31aba55636619e2d5bf,
  0x79ad1af57459e4fe101a0548fdbd0abdd0f9f9f34a1fc8e80d2973e061d1770cebf64fdf75187eed43ba44c3cbaebf636fb02c53497f2d7d11fb7e0286442c397478b28640574e3149352d4199d6c8d73d5a2afe06f3ed524b6a15836710aca60117266ae3f179f66591f029c728d7148da19ae3ce0c0dcfec03fe3840c74ac7aa226bddbdd96a93681c2a1e78715854e2fa8f548846e53577acb958bd1e23670588dad6d6e93a81f51bbb1bf5151379800c4883e7278920a7853790fc615de512c685703d050a328da8c261c8a6b448397d3da672dcf43180dbc4acf5683fda252138009a59a3ef2f25c2ddae7a75be238adfde11597b4c96b3a8af3178756f,
  0xd347fc29f467ecc3e6a7787b739aeef4aadbab1569289429b1f552a2c091587eb498f793d2a594d4dde773ea37ba0af953a2f54efb79bc827b6072f73b76a7f40a5154c23cdf0eadbf500acfa3ba311cc1ccdab5cf3d6ca478c6691b36f042c211a6ff11b3d4c00a188ac16e5c96e52fad2880e97af37e1abc2fe198f3f53b6ddde5fe9bf8a418917952fb35840a9190982376168d4c9bff6c763986583422e2aec078674dc650ce308565ae7cb9b7df608a7765fa9ebc3bf2df8fc2706ca8e2058a6548edfa88a51c158de74e4cdb8fc09810ce2ea0087963e8eb816697d9c9bf6d5a53cffa982ea5372cc896ff50e7c352d75fce394cc19c43e50e45bf744f,
  0x20daa441d84fad9859a98b06bef23ffd215a33296ebdb254d482541f9c8c970708aa9ed7e80306302d7a3c55d970c68a4344866c20d3746f0668e5cd6e68e443ba961147f0075e427efa47c649d479ea071c4f8250f8434979eec20ad0063e4db68aeab4e673711d8dc12bf40b6c727c9129240fc2c56422d021abe3c16e7c7ac56d606300cb415ab58a7206056cc08bcb43f6225d04981e9c1e8e21fd37eeacdb3abda886dee3acd6b9421ece1d008e5badbb716f110935fc2865831b237e17227e2c004dc921ea235cdfbaedae0efab6d72f22387080471e4ff4115ed7789c270f873b0ab9814c54d813759350778bc807f70ba6fb78ee8fe31244d54ab170b5,
  0x111386819565963bc334352b81d03a63ab1817dcbeb29fe73dc101f9ac4193bc2892bd2d6776769406e5c3d6a293b5dfaf0ac372a38e1e664843c206cf94813f2d51c4bca570bc45ec9e1797f9f3f0c922ffe5d9702aca1002575d816907fc5398792ea27de9d3df270f8b8fa80c5153ae9d62b5c1044d125a3e2f6b83713ee152e9786aa1f389c7882956373866b79f9a4813f3a26c1eb2b63ee1bc8aa28eedf555c8ac83d4c5829a59e76d4c69f986547872abe2b44ff631f2e9404940b0f381c98415a29a937f7aa713905a00c5bcb2ca69ef35844c007fbee2ca778cca304f05642b77846a19ea15e4f1fcdbc6f05ed3e346ebb6a2e32c533594126c047239,
  0x4098361834d4d13d091cd5b95ad9c95485a04e85efb138c330a4000f94cf59c3a5f03b28a9a40d848f3004e14393c2752f4efc24ecab552fe03fbc84d4e8cca610ff39956a6ef846c7fb0b9af951ef4bdeec7735b0670147dc52872ec7268cf9bd1356c14d5113cf309c3cc9e32bed8aee486b5d5e3217c3f73d80e0d23ae147bd08d730e7521099c45fc144b9c226a5a552692072ced5550adc33686e5bb04259967559de27a179f1f6722cbdccd5ac2565a4d6a890f1611506dcf72d7b67b0549111742e2a244a32a260a2d6e6e2b43b3fed49b33ad04c7ab0a46a18c42116723922ea435bd7f7a9bb821bc3c0f401a0995b2aeb4436f0803d5d6ff7688a638ad,
  0x5bea46420647913fe1b9185dddcc600887ca34df674ccbe4aa0238331755410308a4ad0a8784286e3ac9b226a9759b99fd9ba0fa554b16f082a4aab4285c7a97665bef356e1ad2e11d9d169de93777b3e8b8994672cf81c7437e7e2cd9651a7b343db204103424a7a4c97082ad152412fa41880c174bc7b0ecff37c273a9d3fe7909460943ad597cef514aadd48e337a41a5e6d7327d41ff807b2fbbdc0e4f652f908f94ae1d71f0c73426385a87694d43795027903e718a2054b72bdd6deb8a945866d05af7bf0f3a6322319b0150ee050dec6d585fb9d1ce38b407a3957767012ab20984fedcc5cf2715fc192fd20c16436f3c1ca572e5d45f4c3b16895aaddb7,
  0x7d06cb883ebd3a5bd032d3580213e8ed6997ee250d013629ba649917ff2afe46412f1f0fb6079f77b7b60946320a95a23df67c47c18c1650cfcb94906a4d96177b074677763499ad8c87b0d8d4d91e1ba3528a495dbc59e9ea5756e13e0cc34bd8a39f5f9566c688ed07774ad668a3d1985b73c1f7bcd0234c56c449df9a892eccbe1f4aed7910a0e8ba6d271cb6994cbc69b05f5b4260428264bfeb7319907ca743ac484a54af521056e76c7aa4dec16324cd48c6684e5bd5cdf37f4d8429ec88bfe40135b0635c911926c9209fe1ae87efc5b9bd4f2f2b92cdf4e7d976b92e97ec0db3006d5c6afb446619035c61e1dc81d2a734b48669390a78bcecdfbf133f,
  0x14821ccf5ad5b06c017cb8852e883cfdf1476f57a85ca9876f623305f841e0f1e32322a307d6a43885447e8e26bee514f4a8d9f24e21d6cc4bbee1e1632d70b9f5173d457fde7b4de59dfd479ad75e3ea488cfb71a7ac53baecfdf57684ed11c8afc2699b0426c2fb33c33bf89f85eb07cbbf81117800e40db5f1daf33fd9ba394f9513b1066394bb8b0a1df61afce2d747e9708311084325f01031f71ed4567e51e05a64707659723c0c94d2fd052dcb5d3b34ef2e21542a098ca31e4422a3c1c797045c50b6f2a90fea252567d44ea541406e87a14396671485a5ba177c775b0f2b6293a93112fc62a664c5eb989d15c2f229cc429965eaf9182ad73f045f149b,
  0x686e44b010abad74e8d80645ed52c05813cee874035edf402a3f2cf017e1ec7f63e907f10b99b28e482866fe7a4431ff296a0f24aacdf57b6265f5248b482c74c3ffa2848af3d10aa87b6a97498fa3527576c96a7ae94591d5313881ac624b29feb25d8979b0815ecaa90e3ddd691120ac59192c03d8f2c70310b3e6c367b216fec8b2da845252017bb0d72563c0000d4b6b043683c225520ac18b5c262c4586adde5844709e0961247e298ed6f8a3c1125d5f9a369071605c029cfc0d01333161b31ba556078ad29b7efd1e36de60b6e3104f0341207c68b46435443581670a68eaea61af65129df9cab1752f170093dbf5a6a2fe3b48937031324ce5b4773c4f1,
  0x3ad5a35bff729240e3b5428463df89bb18b42cb0b7dc9b4ded4f80e7b019d38006691357663e6ed0ea79de9ac8e6c684860cf8bc2d719c468fd3055351eee8928855ea140e54c687d7878bc9ef635193806640b22991ae91144ff0ce64fc715d98dc78d06b600a6baac27e0f4049a375cd0d6a8e625188ef825e89f34d4307b8f7007d09c28575f222e1145dc1f3ea737f7b06783665af55277a1f2ccfa8f59610819e69614d525fb681c481f1855037486bcdd7b7c7356361d024cc8df2d7e604b24ab54a7a16949aa759289e29abaea8d806a8fe519278e3f029a641ed4d8a6e8e2332ec616457ce8770bbbfdabd6e051d9359ce6e2ffe4a60ad12aa2d2386643,
  0x30ee0d33f1a748dc5ac39fddebf7d23c9063c52773a420f9f3d4a76359c934b60cfe35f1706f959e8b51455a4a09be7f0cd72d817e7a7a356ab8d012b54b06c9e6c85bc7f683c70ba6498e6890de7080db13f6d82625ac1244979cd37b5e1990056fd31670a2dfdb0a5b141c89d19c0596fb6f580235f02a8288f35c41e803d67fd83e3e21b3c27b4652375e7091cc89144aeb6252c143428273ab641cba41df3ee85298978b062157efec4e6f451862a8293a1665d3a5d8e55a01f11818f474f4c679619881448bff6fbdeda49810671060db79dac1b068c8de8369ece0cf6fdcbf1593e97b61a9baf710a0d75fedac429cbdc77a3b52581087f36f531cc157e5,
  0x242aa46f5a19bed56c3950da6162dd2b2d8ed6fa9e27d8b1609c9a8f1a245f4890bcc4245e93a3f97281b5cc29c6ed2794a6d70affa1e4637efa8e266b6b9df91be0b3d9e3c2ef4dc75f346b8b3b05d898a8414fd3412a8d4d25a26619416ce493ea439a07ce4327fa0913bcec543188f4f6caad5abeb5394d84240e7b2667db5bf43d3e20decbcbd1d50c704fa71caaf0759bb2a4e54f33e8f443d75872e86e5dd0e711e7c2a169cec867f6ca4a5820412abbbeade44ee26fd077bf27941751a9eb724196a2f20f793f47dd873601a67d2bcd9e6c6182c76fb7523381186a542d21066570476a7f89148384e0dea99fe68bf1d8262888f6d4810ac3a760f60c3d01,
  0x14ef213fd44a9cabe4f8feccc94c750acd869f4f4c43017762f97e0e5f0cd42ec043a46f526a76b4a50494152983c964e8b1f4e2a6f6be56e740d7e7e47d81708a54bfe4ef0ea03105fc79ac8a11901cb3a04bb003c4eefdae028640dc6d55416dbcfd6f1338cdcc1faf3323d192511c060f6f9573620146c7e0d3257f2b3b65f02fcdb3c2a6aa68ae76fe964d259b9c72e1d6202a565d865e9d4205636c72e78b0f88674a148bca438781b3093ebd546c06930ad8153900713ab31db9860de286160500c9e5c52cdfb0a9ff0cb2c779f62687cc8006664dafb8a98d42a101827cfb3ef7fcb49f90b7ae6a718b56220ce62ce30d661ed665b9787170cd9f23f1f0291,
  0x1dae43e4f1352276260c9f03e993c5ae6ed1f31393f922efe960f4834985852b9bd0dd4920bd7d8b41d347cd2912c3c3233873a214c945c75ef20d325e4962f48646a153cc9617f7aea05b43b5356f0298dd4ed101d6c1522e26c91d371a7c48fef5e76c13087c35951bf5c676603b86e0007723a4fdb2fd31febc64a7a2cf7c34caa9086fd057b3f30400e698cd6b75cedf447e9b7a398e6a9385c5ccd8401feb544fa169deafae9fb01ee367284e39e285ed26aa4cc3d254c345e9e4a11ef8297b97d6b82ea0c46fb9d210a46f1a1017386f2c22930295701920ea64aadace2ac2f6a52648172a4e7c184e85d7f41740bd343a7863d7f209abb0b20736647243b21,
  0x14a18ccbdbbb316868c6020ad1f72619f09ef40d378b3e102d1948edbe5598b2500a073d814d72291af7435be28af9840b7ac614e389ff2be1c588b1dd06c5b1e4d2b5c7d61190f4cf7f103eaf0f0aae0d8cb179777f7a5260950cde75848542a0a094b58b76435fbef2513e11d709b109f527628daae763298acf2c2302f30ae3b4764560da82f723bf632e0791be2b10b859d4ae354dd495a67839a543f2840e4b1a2ce43ea47cf3a7d2a1dcf84d95eacf715425ad3f0091ce486b258e9b48411e5a57648e7582f0470d9f09d55386c470cfc262df8ac0f7d93b03995b2d302da84fc19b285f3803ba19cf943ad5f3260bc51d09da4f2dc796d20857581df3673887,
  0x5a0c359b072bffac7bd81f18d3f90b459c9e9cc79cc98e954e4bd63f6d452ff77509e2c008bb35744601d5cc932f09492402ce9aa9587b51274270f638c231bf7d3d766e1778ec348c4abf610c5d5da850213bf27724320a7c4ce3763420b5758df40826c87055be3b1f081c4fd53cd7c98f8abc9278405de3cdf493e2576f1fb5c3c5ca7ec58d107772768577439f881143d6bcbbc3ce61f0e277914ab5020c684279b8113c4c4cbcf3abe862bb70aabc341f74270d6f3e54aac6f149fef827114a9658e361430a26205f875346376f511719bb96f000a41ddce8e862ab8f2b323867fbae7d6aa6ad7732a6437ac7aaa796291d09a7e6585d086b105772bc88ad21bd,
  0x2bd7b4bfa672de21715f60823aa50f388a23a5aa000acff381ca74aab83ca81005a095ff89f4f3bbb05766c0980a3f4281a0cb91871ef511aba92f9ed9ef4682cf62f2ba48250efb505af0221703bf00f72d6a74ec67a4693ad10b4f403602c91278d24fc8bcf9e909cf313769a51d97a564ae211c8d46552e8783182e195e1934ce52fe889d37bee6cdf965b4b9f9196363ce05fc4f1bc84a6717e4dcda5a2c473f0b6504d98ae979370d4fcd004e4db5787f927fc923c0898c8c23af6c195552d0a217b536668c587195574cdc40e010714011589a01399bc5becf6509f6d7640921d7d227e193b2e3dbc6fdb70b2806be9a6f83845a823c179c143f6262993c81a7,
  0x1fb56c69cbdd6673c8aa3bbc9d9c230069254ece686e99b8020ba570990d65db18badef91ce86242e7308c87c960a4361ff2fbf660447dde48f339cbb1e7e51b4ba390b0cf773665c2a3beb712d3019b8175f10d3333b087757f06f00849fc2abeb2b260e2ae1787723a4b8a60cafdd1a4fce1cdd901ccc87dbd973258b800bbb911dcc90f8a08be7ae9fc4b9138105d49ed7a4cbe89632fd3a3fd41f890016f724b63d815e4dadc18c2ac0fc17f636e7adf0cd706396ae27b3335c9aa3080400b8847c60540f5c14b4a2fe4bad7b056048994e5dd2736f6fc1e4f34954121ae99db6724924cbf855a027f1065c73447e470e0f47be64c80781aa945059fd572a0c9979,
  0x51f001e836a3665087aac2a349bdcd0d588833ac68d359ff240fcd9a4bb6c549f321a583a583fc59742aa9227ec529eeba6d1c4cf2f4170aa5b5ea3256c855f6852a99f1e70864468b8e232777d566ff18f90caddcc72fd216fd893450ded07f9b90a29a80420dc8c346199c13f526de0205eec3c9f16ab03524321d1e0754636faa9cc5b231ea84fed072734134c10b16bd84a36d2f276b01f3350182528518c83b71bd13443fcc07aa9e65c6f2e3d1fa769663ace1eae7a7de0e0409d7a06940c3b5a8a45e4d3d176cd324e08e2cf97cd443ed91b9ca79be612127281ab2ba6506287ba24ab1dea32855579b181b89bca0c08832d6130c295380d6bae3e3aba5446b3,
  0x1a04056ca55f7496236ac6437bf42bbbb7d6b584ba58d33a6f5c0518d1e519834bd6744a4507781abbcf305a62f69c2281d83d509864200c31ad181686b6efba07f3deb4409d6c0e7f2e885380dc77e8b729ab07d95577a9bdd34792ab541c35f2d34bfcf5a2195bc3a00b8dbb2dfd38a47a150217b522ec1a5f35874ef0caea5d1ba6d39104d4183fd48bf9bc3aa26c8cbdccd1fe02cde53ba440379ba73fab33e25b5dd4156ac2ab55cd55e74ed3609c020078461e28bc6953a9c732ec25c0d2be9acd9e58f43a90a8cb8fba1ddc5d70b1e27e5f6757796c0016da3103fd364f962c1ecb2681ff3a7d5ba9ef97a0d99f8cf3394fee3ec7070cc777dda84212fecc813b,
  0x33fc48c7a6168c0ee093346996d55d37811044a03bd7ec361739106e6fd7e83f820610d9b977756ef61896e13caff6edc90594b36dddb0222c43c431434d126ecd729e40b9f440505d58e5eefaa4fa041a8af6ad911a4d3275f076a0e814b74e193e4fccd2139df5e1e541b8901ac25b501320d4ce54574cc2f343a2818a061271d7f278132d1f1faf50aa1c3c3024bd4960b8c28e116b589de01c9d31231af3d2df8723beb466e4287936d21538d49c9abb7c7a9d1656b6e06e20b0e5d8b6cdded78efa11c39e7f382b81d406ba31a37f5065d61488c47bc99f743b18b7b68a6367b0001a30064a897c2ab53b46b84342175bbe651081dd749ce3b7efe8760f429a0601,
  0x198c346f4b5ebe29519a80bade2374fd6a9aaade839677528ee4fc915c47145067c19c8aeef3eb4f3df2fc663a17fdcc4b3c1fad748a118fc08c9bbfbae9b716d4184b2c7089dcfd7bd5366304a47e47902066fbc0d078931b9583443340537b9577f8b90feffd7b7a432ff252ac74fefce86604ad8cc283cb88594806879e00281feca776a498f957fbd3ce54f782802a7f292d77887939ca4d7415d0c8f5ff6aedaba301eb6311f45689914e62f3795e8c3d489364f6b42986b891e7a8f26cd0f310972f4d23bd55fa53d146f9a3c0cc1c667fda5d50024abd2d9d159da9f02f6fd4d7125318ff3b030c81841f1d77019b1d840979fbfb8c084eada0b84283e617ea79,
  0x18b616e8008e4a8a1658ec832b3ef62b242f04c53032f57fe8f725f64462b0ae5f3e0c6264a82d59b6873a1c2290d7067f6f2a9f6ab5e204da9fa71677fdd396e27ed95bd8f38add85b3820019388f6e2312dc179c4aa9fba8af09926c953c6b02943875dcf8126e6ad5a5485dbe1f9c59ace57f3540f77964ea07cb8cb27eeaf626f31097ca00e3cf079b783d5d772af16835b96727fa88c60b75eb9b6f489353838d19eb3d8733f2772e34badab596f3a9f05236e92c4777001e45d171b329102acdb8fbc9cf756a2e4ddc973c73cbaf5aaf3c40a14baa81602e192d8904fb279dc1bc098e405e6704561d7a2628d0396bdb85c3ba7499621ccf304a57f97b1f160aeb,
  0x2f0fc5b2569ac39136db90cb07da3ec367717c73b2aae77f8f65f4c36a64a0652dc79976d7412cba623e79c93a164505a793ae74c76fd5a3e5dd221d7da0bb8e3ae1ec50adc55b3e2617cee16b5cfa9e233ac38dcc2f13b93e7221ebd0c013831e65eaeb4f20b1922bf0404e4c396c971e9366c5e987318b9c4e14135ad0022788477f7d9d9d9cf816c5292cc20edeb3aaa710a42281e2543b7efbc04a88e43dcd82de8d888eabd0d20899e3c7d22a24064a85f0aed3ad01b10fabc036f703e5d5c3504a507850ffbe5f237f9cf15f38830fa8c18cbf08e67360ca0617390b562bdc3158571d1e2837c41a035f963538ad4b171684d53520508a6db840fe9c664281cd87,
  0xdca8068fda0165dc6ec61b1088f237ec79e49c1f26f6024b31cc816b4c9c8433eb1d8338428f593c70d183bfc0851924f268a75e7bb2ee4017f80f22bc97ff887ad931776261a7bc39c237160aaf5af06cad8a959ee3fb66c99fe915d42721dd8a1de368910857f24d6500c1962c091cece2801026e4aefebb4c43cf4ea7a726d0d09c401f2901169a020cc2db3d0e4f6c1b2ad48dbc26aa9ddb5adb5dae5a4339c5f772c125fe34a49b0b528659020651e291d59db1155f1841d9ae204e67dd313ee98cefe65f0bec0f600c5a25bb2e21eb7f369a9ca6715c776a59bbee5b0015b820b39a5be630369b3ce102edd9f9a3816b5ca36213f1e704ffbae37c0298fc35b57f,
  0x28c3e53715d3ce3f4d0d07bb1303afe9d7dcb0db0bbd05b9ba3f312a186a76d8aad82c366a0ff39915745d47f940f7ff42f13356ba836899c817d786084862668a37fc7457c2be57b6f020ad48c6ac6b36e76f025aa1ee91e3d8640405a56b8a902a3289bfd58316fa457a44693176963e0120104cb65ea2bf52de1683acff8337926d80b553aba1d123c71bb7e991a48b9f2dfdde9df5800cd94c47845a985437f36f223f5c71166e2851c81f204f58c23c86813d58490fd06fb3a8ef606ad0e20da0d70993ea0415dfd7bc16ff14c95a401bc87cd22335f54473f4d32357843d904aae05900020bbcef9030fa53e2d66b045e76bf44c9e3766e12f227d4f4c38c73daf,
  0xb98337f348b850ee06b15525e21f77cd9daa31f48d52fa093fdfb0ab0a04990291a627899142855d186398a0dda67b5825846afce3bf1b19a7d091ccb5330ea68fdaf6af33291a252b2ceeeb1833550c4e46fbbb3b45e6bc65588c10c1431e1759d83027fff1739ab50199ad7b1f330d665d80036d96a7326c67d622016a7509ce3087fddcf7c1fd594e197dc72bad7a7ec94e15505c0a5a40109c2f68d2d56a58b85c1911edfc6505c381867d5ea34182ee9244d522af69b0ab7dc83a994b0a896b3f7f76b4061dafe05f01bc62f90e3d28375adf8b12d1e4f30636d73404f06a7059bfcccf0130b7df24b9778a440ecde3c96c73fc9cf5f12005e6d95155162755af5,
  0x53329e7d563e0da223a8caef5ba4e24f79ff9e0b5aff2c3f94cf558060654f6bfba7625e6949fb46597eb18e025a10e17822a378058d062ddaaf8fa1780a7f4a278f61d413f77dd85f175a9f5b2a2034bffc23a58878468b3cd03a210c4a3da334f3d564c7751aa0241ca89ab3c6b6fd72720a0357da54708de8111d72e2db2621f1bdbdb9baf235688d8fa4f8def0d8df214caede91a4a85cb3143873aa7a3e65bde037264b06754675252c0dd97fee2316f661c38ec22f4131161b709088d7c9209e68dc1dd385d860ae4cf419ad1418f2c73dc5c32d61f6cfe254ecb63459d5622873d52a95f87ab97c130521bf6e8b5cbbc553c5c42261c38352faef22e599280335,
  0x931a81dd28d469f0c1ba5ecc993a205b2f7dede74c1e9b932ae1f865b059b966bceb8d3091f1faf87f7e1300eb73d6a91377825e97ccc51835340d16b114457a94e3997997a29d9a0561e5634884e168046b5ff4f2bc64f9a4c7e18719721aa3490b5581ab45b624611a764b64ac0f589d7d3d57aeade7e5f0e8b731bc307e231a4405f08af42ff7727f3fb47706a4ebb163f5650a14a3589f699d667c87be5912f25e086bb9aee070b0ab7c7aa4c58e1ab76153b1219c95f3e86b1f0af73c4f9c384abb70f5065d3c9c33b8a2d05f10a4926e0e17d7082870e8f7a5a730a50c4f0f5a1ce44792a0b74a18ba62e5a3b8aa636add1e825021f82dc4742f1a9047eb3012d3,
  0x14078ca161b0a3b269d36d6e1085bd02a4c57d35ee323b41924a5802e857699681444ffe45c753d5a7ca5afb6d2bed9c05b12af6dfd30a0b023681f63a04371a851c848b6db02844a8d4bab3f9d4c4a31375ace94882ccd8364c7c0b2449fe997246143f6b5e5529dad479b709dda38ddf215591e66325a84c8e3bb0500fb2a20be034c7747c33b5e15c7a18ed93e9e9171c1a8da3c1126745286c618f2430e0b7c9137bd22183a50069cb6e59ad0c77f7867b8c1300de155ffd14119a4e8ce411300eabff1db8447f335acd037b383f3b97c9548d5934e72bcbfc8b56a867190785776f193083fbbe4e601fd38d97df7ddf2213ace7f30371e9323d7b65781571cf67c2f,
  0x370e0207d5d79109e612c03efa9a68220652b56a5802a782abbc35556159b45d93a4daafb3c6deff0940bc166a1e871c6edbc1ca27ee1ffefd4e56dad7ad72bb53e7c85a7d63f9b3eac7421a85efc23d9a78f29eef8c69df5e3f3102c08f80620cdf4ae1a45c22b3b20f59da5867abfc2c7acc66cf0bde58298777f067db5faeaaa7c165cf946290e36896dc9b5e3eebf755cb6522a4e5557d0dfc0acf2cf3d3361f333c7559f5e08dfbb9c65ac5bfde8287ae48053746415d280f8eb5bd9c2392dd1954a8f34d56384b69c7988b3e1e424e1ec8d1562dec6d7cb057b1b83d21538e3cc5066645c571ed096ad21100f2f14dd616e02ea8c906e4a473e41f8c0d0a4ba479,
  0xe90e7f483b877b011d9cd14d3126883ab775a7d055cb4e0715c4d2a6edc2a8887b8be5f1c7e956e02b326b25381799016fb6378534d53fe5aae4af2fd439106b3de684f41fcdf8af5c8ad8976a2166a22d7842f729d9532797ff48ce4c041235ec1500ae2d89c5c22f5fabae9dca67f709595ea8ad5eb691ed41171e4c165aaa2e65df831f22df4dd6e241194ffc50f3faf6b826069a1763c3a0e4206136ef3fbd84b4bf66ea79442d559df2ab9d8997ed99f70d44ed9cc8d451ed1e4060405e98999e1e585b62eb7ff2090bd52c5ddf42a1247319a2f974f7fb64a2bfa7da80dc614e5c97d6d1ea4d6423e234af82da893dcf96ecad45b07e12d7f59878953078f0137b,
  0xc2756d82d537d12c16b1b2d15c412268e9a7a55f213b2e9b1bb30dfaa66ae4bd3904bed5cf296ce6039365a0a62a73a4a0d73426342f6fffa21a4eccb91fea033050483fb6c53c7c4771600478034acb29f3df9a61666868daac3108f1e40bb7803fb7872eca500034083720ac755ec6ef5ce4c9cafc3258058623dfb91a7a8023cd33efe322c03d7df3eaa8a06af7877efec7cdd2418ac557b7e84567bcb3675d14b5474ec9bba54f3bbfde601e5aabe7bea79653c41a8156fc0a50829205b2e4af9b92112845bd6f35c53855b94aa8a6a47eef99a0dca378e78512925e31d91265a1c044aa86cf5343a20162ccdf69e642bf992ec785bd3a69029fa75ffd9b1c2823bf,
  0x9fe0502e6e08cfbde43320f50d985ebb6859d683b58147b57da0fa2892d7353798291277129e40be039d948af3e4a59ad149e7eae5c175c76b103237d23e4f428d4cbe901dcdfde76c5f3f7cff417fa9fe475486b66e844d471b382143fdccd2da00fad7493ad89489c5f266356a107767ecc3620e2e6eb8537b5718e380c8ce01c911df730fd4b957204bd15b24a99160fbb372b0257f26a7493db44aff02199fed7260f7faafca5caf9250811a5624438ecf6666bf5feaaff652082e9b1af9ded6280117680466b0984baf46bcf5a60913c4d27bb82436c9d4e71e9dbddd37118a4ff0e51be8b5a1fb08d888f7471a375a064d1c63c057061f84a163420aa01087d381,
  0x559cb1ac6f7be29633648d917a2807aa03618b4a6e6167991445aadd49ecb987ecafda308259d2a6fe05164bbe85e13873d2b2ef9bb53f6412e23e738a8bcc322fa24ba16583da991caebd4de76996cf2476eb1e2e921a93c425c566390033c61cc5a8263f9c7d17b73a1ee70b4dd5669445492a84ff3212163c2e47449bd5836363408e51d51ee8aa289b81b167242ce1aed65b3f8072cf4450ec807ff4ecbd6bb8af9010ffd86eb5513acb907e8721b328897a36a0082045b80ff1afa025230a155360d19b0125e40404bfc3052776cf73efcd5a227cabd9e607cc7ea8f3fc697af5530a6dabd00d586f5aa052c48e7b323d7ac7ab539773cee5aff0cf4b61814dd79,
  0xa5429ecd666bebefcafb452e32264b65d3bbd1f7d209803289ced73e3a0220c4fa2dddcb461e21ca709a8e7044e73dee733eef92c1b2a98a94c48d77327d9336d4083d49bd131306e2fe31132cfc76bbe52b09ac335995c49833665255ef35a9047a3584d10fb4f542da7f71e48a17a23daddb0a63ad19815c6fc6dc175b3e3b11aa9343345cb579503d7994920a28648e069807429113785f9d2836b4a23af3e025c8379ef324f9f721d9e0006d40b2b7fdfb93a4db52551d9af91866564e1ecb754df5f8a0647141b4bf65f848ff4576355dd4410df26de39dbe88cc05b6f1f66cc66bce2eee8feffff03946ba57322a1d3d5780ab2f4efb78779e863376aeaefd32b,
  0x195941269dbc22bdd1fd76b68c47e241cfd0e0abfeda238c1956533e040b01c4f07f32cf8f6a8c84e2cf93105fa65a7d2ecf38c6a126f783299cec2e370eff0013f25c1676bab96fbc73d3f31c13a7aba9f1ca2792de287537b662dcc09e996d388f34902629d5789ca2a1ae3f8d5b52395b7647a0f56fef17719a425309fc13496c6c70e8aa73a413d178d525389e04bdd48e5c04c949d834cde1fedeb83eabd763b1961f83a7eb9b3318f6ef67bc5bd12a2d0d634b40f6aa71522bdcd28956bc29268c323b9512ae1a06a6b7e4f1a138527bca4454e5cd104cdb077a3cedec43f1f9a0ff41d3458397054ea5b141efc2968b4c281738711b305b358f755ed1d389c2653,
  0xa08215897c347eab984fde33faffa9e127b3987a3946389fc1827f1fe004583d23cd5bd0d9d754775c6812b9e8d811a203a64ac8748fbbbb5372a4034a7e661ce5be9e4c03d8aa52a22b81801421423e013dc790fa7c54f7b682563c5e2f797ab09186df3b272e0066e1c685b816e96b4427bddf4f7f0cb97a12846c5f81df02d2dc3da76734a00fe317b65700e9f064c7d179a51ca87e93c33a3c0cb237c544b20c5e6d8817bb68c5713f06ff609e3023e7642d7201140a6848722cde85e2fa17519fee401e42e76ada173ca07766d3777ae2f88d6e7ff997902c9962c230fe6fd7574464c605f909bdfa2946703190fa7a53c2a6db00f2a27712bb540e942a1e98e3,
  0x17d7542bcc95183549c3ca66973ff69f90d05a60f7f277139272c58a9df4f18bb8958be6b7008b5c82ebf0e140991a9ec9a8ebd5521b955461842dd591a10b5d51d0a689f3afe5ad2f82eac06e486b259217bda9d8fb29beb9bcabc82fb30d8429f8b0ac9024ff6e43f1ad2e8e06a934d9f907fe97c586efca04b0f17e056f9c032405f2d8e129c515b1e22925d18ca3526c071332156fa00791b4683718aa5f121c0907cadc896a010c0667c9c0d6f0fbf1fccbe17237e03a3f63eac1eec033d74d4b276b6e328752899cd9f2365c2022900cadf4b45b22358bbd9156139c5229b1c736a66bb26ecbd41805d98c7e07fddeef07bc94f9b3b79edae457cbb6e2dc4e9e37,
  0xb25460f025cab077e7604d66c818f9ac82b627170f97ce1dc1e0cb36227a14bfd267c1e7e827bfb858aba7e5c833ef8823a35b6f2197a8b2bd7357ddff43d748b73afdff67d169aafeb4f2878d944f518cedd693d930d2a41c376f4eab483f30c4a36eb5602cfc7c9be7c7813c978ca84c4064104375c3f1e5c5f5d38e16ed8c039f1d306e4b4d6753b8372ea3900a8ab7ea07bf11ffa6eb75bdd462f49ad59defd5234079d93e0541a35e1864c370c2302b6893e2362c408c038ac9b254309830c52a21c6ca8db3424176d5c176b189d2072c7333cd514eba7be1293c61288202d53f62762d93dadc702fc99b145d62c17a949554a9d151ffe2c28d477dade3b9e312c7,
  0x1a3adf2fb44d175c32eabd36bd59100a62b56cae66e41986816273c67419230453f8f6f11af08d2536dd35c4362d72ee4d2c6ee653709cd5933369069922c5c66151013dba6c2554d757c22d83517eedee734a6d361e6f48d059bc1baca8f0aa2663e7b4ca5ca39112b772f71d376a5a666609ba44a8eb26ef68ab13546197845be2e7e13fa70f24c61b6fa0931c5673efa221300a7524b42cf49069bda89aee21d5c95ad3ced006940ab565e548322b91ea23bb8eb0062d15ddb80933efcf6db2f00ed9b46ff29afb23201897e3f17ce544709ec46003ac262e73f9d30a925652648996815289efffcdef8d75adf26772114728f0dfe0ea1f24d89855f0b61f0c9698a3,
  0x5ecd2357922a83192b9bdf52e39673d281d3d98df2bd86429382801c94baa7a79275766533ec349fa67e6e3dd131bd320ce9c5532c78d946200f71c408d9580b85aeba1cef6876eb192d8e022a29f14106a25ab37991298d961bced8d1da8484547fdaaa310532516bfa6ce4141d26beda4cdbda23756cae5c817f01f51fa8bfe67cd0fe3ec104dd8f548e87aff7a7bc2af73e7c1143c386a4ea6e9d409a137da1c75c7652570320324864f655a48f551ee94f40d55e25b472d2a5aa9c5cc64d238a85dd8f95061a7c56e59374d79dfd70ed785b6f4501c2c5ab0cf029b6154b48b50da65c6c81eaa2a1ce295c2eddefd4f45064e82efeca281f91f6d3c8cfe66dcc511f,
  0x21aa8b7cbd16536699e9e421c20526e0dd1c80a95cf8e2d0476b71cfd00872e60d95baed2ec414276d0120ff52f088957266e094163975151edc8a42f8093077d293dad4168f144cbb487fab6f4ca88b71b50691f6f179a00256a71e810d3479b2b8b4153f08ef766d5d68c45c08786292f2b6248a883c84e3575456ea8d2af90e9a82a10935326dfca30349fd4b5ad9775292e0c95f6d7e4d745849976299fd05d416164a7748c7f27dddf382b156762f8fe19807814f42eb9e1669d70f52a02519c47a7b22e41004234c5765fd221d12c973b30fa71e860f56d7d09981a5add0e87ebccec41f1e1fe9a8d10084979f1cae28e12485fd7677999d40abc9cfc8ef053921,
  0x2ef98c24ac5d4b9c083ed45dc5318e13652eb5e9c69d4147de779fd8821f02318c9cd6bb7382cd4f75f3f99cc807be5ad7bcd290df213dcf0cb98f374101e280aa901c3702f41f8591c5e7d0e58bf9b56293cb74bc6ea117ecf1450115bbf24877438a3e3dfb8bca1e3265c83071acaa20456954d7aee5d2fa437adde1dc678bdd3a78e28bf40d23e249c756a27aa767517f3d918c78e072485c3d3c1aa4dea438d1e923b0971a936949b2b4aefe3caeca3d7116b89d6b405afc02b8101c3d818075b70c138fb79f4c2f11cfad16a7f9055ec702f9196d92cc0d8d8372b1f648070370fb3c19ada1ea0aae9c4fa3e3b911a61dc585494fd49593e2c6d755f1f53bf37835,
  0x202e9dfbfb690ccaddc6f4a6027e6f324beff8218bf8d4857de424204a764748854448a13bf600f3ee17d8427fdf36b60aa24fdf76813047f5efcba474d4d2bcb54605f703192f3419cf1acfa9cd7a269d3c33626bae15757bf3c01dd420fdee6c46d76c74c0364ea090f0a6fa918ba63a8408005b70eacb3b1c750051a1e8bfb4bcc29d6306e6ea777cffdb83511ffa16d86b04c59b041db42210a8d5fbdd2253abb0fc1718f478e9534d256670bc7ec8b12f09863b0288fa1ed20948909320ac08835816c8e74bf4ab1a6002ed08ba15e448febe98e5abce18241eb68a7a8f6ad98f01227858de13c4e9c3d68b51853f89cff3da7b2f321a905e74b498adb036b9148d,
  0x15a524548e158195606b7405c0ce41dbf7b7c8a6e60c7c2c4bfac6a2f9ba4bea79761c11f6b1e092d5c51c92f4109c668ed9e6b591c8d16e1ad747127c3992f6dc855eb9db3d205eccb31129aadba93b22ac4030b1dd20bed5295b619c2b18df8e6f0121f4aff32c634a056581f8bf10a2f23a8c183ad3aefed451948fc11c6007c9baa42e930f98b33b7b3f57140941a05a70fa8b6c8d4000275e9f090e19cda7cc851da62a7acd3af195b4b50f0259c0a33379d3dad970881200ecb84cb4ba3de3ab0149d46cd6f0c0c79221ff386fe95113369a15e3f4dfe6414a958f8bab977da977b6bd7e4dcefd47406d1f3e955e5ec6dbfbb5e978298135780e2403b6533c4075,
  0x3927c574124c625947243c64aa74eb8a0a54da441a5e3a38e723e02de2f344ab2a2c1da8c948626759cc101cd775bbd6ff357b9bfbcafef6d8ed97f0900c16cb055eb2c3e8614d390f716805e2f33382ce6ccfa7de52d3a3744dce41c7e89263be0f6a470f567eb8f84c8c15a578613d185db075dae6b95c12f055ac066f10f1b138790e343bb6ae1bbd5e80be4af60d8d472d4b83d18f9fa57eb8f60e11ca8362d9ca298559c956b12c356605dc91d63ccdc990cca0e54ed892c422fad991e72edaf542b4b9a4ab20c2ef17151b0affdc23fe72045b5da02cc03c6d1731da3c258aa91c3dea34b1c0bdf0eea56e8662641f76d2a9b7a97d6caec8b6b69a55dcaaf922f,
  0x767ae1bd3778eb4f2fbbc5e4bdd4e28f66da5c5c9298b4699e49f2a70050df3738fb81de555d4f167664d38a81e1eb08324b9cb46a36721d4f06babd97fdcedde97354e438d59610e800c1eaa88aa8b2f853b83229302f1a283d31d62362955e62f47f6b029ff2a1bd12be6aa76e1278f41394206a03faabce9fcba744115d39c2989c241196bd6b4f30c3159a384beda4a69a2330d6650ef05df6c4e39cc2024a0cb6704a05ed1ddf6fb7c7f39de3b7824df18cfb34085e5894ea205e9d62ff5e4fbce33a1b8714f71ec815f24d506e104a56026099af58bb21d6bd54401eaadc19017f80c163d2ffead5e64cec172de3c6e8224f47e3bc1d40b3d810be116c76ca003,
  0x17881a83f0479d76a9537a3373bd00bb7494f68d30a0267c468ef902edba6528d4c8ff08c05b52742d37b0a3b9c4bbc1a36658f9c36ce84d230d39e4c025bd2d137e38df935006d4f302bd92f7d42428c20e53f6b01045df765e87b57f7ff21ca4b2010ce38c8623ca193b8e51d767e7509c7fe86ae70e229309086bec7223a2fbc56c147b881fdb6178967e5af9ebd66be28dd849d97fae99acd041a38c057652ec51e61f42a792b93e2edb18c9b2a9c40e5be0cfc9e006bebf77da66bb35cac056821a4f630b0952331e130a3bcbf8298a7ec73c1a170a231aca3b14a824cd5c21c7ff425d8d65c78de97e200f847c71f5cce291e10e7e235e81f517c9c07a6430b40b,
  0x2ef275750053b4b134bf16e85fa0f44f70a010c742eb04af4509726da49272553cff1ec6858861889ba91cd5263741dc820c3dec47a11b38eab55b7b1d71ece248cc54b8316686a23ab51577fb314c547f1b9746be6ff86717b7c5246f47c02b0a85c62ae27225cfd36b2b23b9e9ed9003530805c08b483c08907e5f70f08d8fa23795f6479f9f0e999ebd603fd1b18124187586782aa6aa9ad0ae3d75c4bbd92dfed4a37a63bf067b2f5fbd7416cd4e442875741b4a887d97fa4cd0010d5b8c80eee5d3da013a8cfb61ec4b3672bd3a19ed5e4b93b1f0d99d109f25f94c0bdc92b73a2620e3ea609647854bef1202b7f3a303a8e1efddd0b63b3586bffde24eff9f273,
  0x47c5378ce2e8abe085a797a4a0306e1b83a64fcb8fc1767bd94e830b8837eb5ce22d1443247830c49e330f7b752ae435459cb0bc436c97bc4fa8921ed85856f144a9a4f8cb97af7e58902e71acad1bcc9dce24de3d0aa0bb9a7a9cf5dc3c77c25ea89a81efd7a97f27aba1a02f61a7f91c2ff1a06f7bb37c9348af39a8565ac0f866adbc4ec83998f33cf86d8b64c67985edb8dfc9372eb580b80d5f4055439ff149a5833305ddfa5f012646faac263e286ab3ae12abc4746400a74c1a04f8d2f47f54a6865f1a7aae6b04fcf64f741da51663a03f4115b0372fd4b95b89b499425df7f61ae13753f0332a2523ad187383cff411a4e12fdc2f46e1fdcd488b114ff362b,
  0x3e9af8d565551a084256278fbb36ced77f6a112ad37ce053d80de3d36a8419594c28449c81ff7dfda675f2ee9cc2dd922ed8bbbca85af1c69cfc962596787dbd474a9e70e337be6ec7d530653a47f3d440022b454485dfbd09e58e1fb7abc78a4db52f121cbc63852ab7fa76f20e10b1e3bac119ba3da82e070718af0e9360da626546526504bd002bccc8f0250960ca94a3594f9a2f5f1aa836b66963832452f654b6daa72566607d586ed482b3ffd5a94a2db09e20cedc90759d8ca9ea292ac705772d7d026941cdb31bb3fa154f1f3164a5351f75f9f305a6e6efea63f1255287f66b415c577470a35e4f8782e001f2b70a95636e6d72a0975ab104ead77878732f,
  0x329fd9208ea7825bb3eb1b2e34447460f593e860f81838eeed3e5379a26e1414bde490768b5202c22c7936022d308a51504aead17a932a11b1a6787ca0cb51a72838f5a8ea563c0b30912f44e084126e9dcc22a85378e9bb18ebb4aa8cb8c6fc98de4c15b1e9816c12824ec67ea46a30e5ef4e0e5fef4b4e2c0fdf855e1389d8bae992f232682c5f1b9eb14e2bcb77b19f8c06241d9b1047b81f473e23250e3cfa63016ccc609180b25ea7654e1f8dec8d619c3c09f60ce512f1e38149035bf3bc1824e33b20cf4a740694329f259c3fa81ea4fea114fab344aab1a5a93450b8e87bfba5198d4fccd01b3fcdc2df1aa5bed05d033f0d642dab09702b23f19e7c967a61f,
  0x2eb5b8e2e41692615f2cb88de7f6f6ce79ee611623ae2471e57c01cb4059fe3b88d0a2d8d1e72b6e1e878a499f70762e88765c23d54db3229c7211ddd6d6e267a519d8c9beca5309073406696efaeb73fea57bfdec3bcef4193925aabac45d3ced40479287655da086e07f0d5bb4c8d9cb576b328bcd423443928397464249cb4e451f88b955eb28da658b9025b26bf732a43ba0d463d8d1315777886ed577a7c544db2488e76b1a61f739d8583dd753732cb4dfb0eccdeaf296714c7a71c65fe56947afa766d0605326aa75cd9f20cbd0959280d7f435e271a3b0b81a037e2901d2e269bbb7a0d9e17839e05b1badfa69ab19a5b48176be0ebe320fb1e0809f9be9df,
  0x840fdfe925ca8de574f4bb336c0a3c8e3dd4aa8a7c3e190eb67b3897ba98aed324034c660e2f3e7351a84db1c93d4aa146a40217d4b7728f94f25e5e0529460730f91fb900860724e1378f6e11d1ea7b796ce2c5bd25bc68b70bc9351c57c523ffb7d715e229789943927fe7a85e3a19a613345e2aeaefd71bd5fc3a1848b72ea501528967525ae609f1afd8e9c1caa1e2eb493a8e5047ed91c1ebd5fe2859622be3a10e4ae9c17904e11fdfea1b530d7d3fd7be3e801235af87cda5cc0e6b11b7347fea0c48cd7b31efe00ead3aa80fa2cbd04866b6f12feff93178561c0985b45b7c23dcdb0ec02f1f67aec2cd4df48d39a19103653b3f1c2aeca16ae35dbaaa46e9,
  0x927236480c9f7833f789d9a67f2785638694a12a0a2aaf3180fdfd88453352ea8fba2a0dcd60fd07519cc10481aca4c837e0194e23265557e9e71c2cfa67eecc50d0f8a089279f89255946abbd30481b10aa7504905f68c3b8dd06dfb744d48e4fd56b537804572827eb11e1f5fccb166f3f700e4f8b2387214ecda4ea3632ce4ac2ec673d2da52cce1b4f2a79879f573875c0db66be3e1e33bf45503ea391341444ad6a9fed0bf7e5034bf863005b76b5f209b6d6d33e67a75498f50cd447ef3d1bb98d57580cd08b919a82a69c2be31dff5ce290b19bea4b4879e0609d99c8c6f33eb8d365113a1aaf49d11833e515686a6c5a4820c1fa3ee034fbd8f73cd325a191,
  0x4f9f10a0c753d5f835dda69885ddea5e33c0b3c2468e71c5ce897b0380af1914198bae5ed14af6b15bad025982b03b5b6e9a0c63bd77f0e255c3a7e70ffebcaac94f0b443c06c0662c43035c43fe5b97bfdc9df2237e8f543222d31fa42f107492079a76dc98eaf34ddc6f4fe0f1ceb5f5b0d0553fca9d3a7d53bfccb96b30234a419e260a6ee4dd060993787b62f4ef958e54ad52fce93b9e35112c4decfe0e842a8bc0f4407179608120792edf4165f3fc84a507acc33b8db35b4071c1ce00239bf90b60d70ac3932e7f8e978a11d3d2dae2c6aeaffb7c3f6977e6bbcb37ecf2a4b394c85ed4c079b9028a9b67eb4a38bf49367bae9dac38461f18690611ec24b01d,
  0x2a7357992efd2dde674dc3abbefb3a950322eec9674142ec41596eb5db5ac7fd91cb63e6261615e3b608ed73fe88206776a00176a6c3e8f1f1bcb1d92472f054c6a82fee723bc6a46a571349d6b6daace1e018fdbf904904ebc77fed6603846ab1cc61af7ea9f49651a8316ec8775c6dd47dfb17c93aedb43820723347aaeba91829aee2a340cfbf0a3ac454a2d03f47d32f185f9714e532fb66bc71cb266007c7fd04347f1ca51f11a087d11d71823a988b5ea95252b21ca2d79583bce13f83ef8d10eb26c9a2d6fc46c5b290c2bb31624e2aedcb6a05057d692e410db6e9b57230f995fa79d8759a5f6699cafa232dc1b8fbcf23a36ce6f4560beebd8d3fa98605f9,
  0x2c64293b335e46177cbab3f632dfd4ba18d507a24d21a151bc73cbb5e9e94647487a171234b6e7cde8c620530dc6cc4c38c7594d633533cda0b1966f187673dcdf9f78ac0570cbaecb44328adc1706b7cf57d315faa83f5e50e22d81d6d11ba67e0c3c4a6393077c5b47c64bd6c70b0c95b7bc2cef4c87b2f7034e17c3c7bfe3a4037976430cc20689bb248436b8d99a2bd080bcd1bd769b8c5b0db4924a8624a46ebba71ea6f4901390de696f170766e42b2621f4c2c2c4226d54518fb8e9d2e02f1fcf16a92b71591422c8da492e9e2db7de922923ae5540eca3635799e87e88ee4130df3e89a0c6a4aab5eaae9aed580c625a666e2802abff8b1cb57d83b8b3f5f,
  0x123600a3c2fae3f75a2ca2699de0f420c4b653ce670dd95ceafdc28e53036192a49550fae6c0803435c459fdaa2bd890926ee76bfe6b71200684517a20959db6f9a6b3cbc6e907ab9047dbd545cd652b890242b4e2f651eaf8660509b10a410bcf058a8c1da85e507d6d7ced637c095e0929aca52638e2f43a990dbc4757093709a859d8ec1dabfda5a5e030307da4be330aa860d566fedd4e5979c7d130fed3c78db6cad6f28b94a11d9687fedb501c649d8eeff72b28e151c34f2e5f7818a245df8fef39cad80c854371a06124d791f4d5335168f688e3380a5a764b671fb38ac94d0c544002a1f1b24f3e0fedffb5eba22789981f6563274d41f8f78bad29f0e57,
  0x3a9eb99d91b1f31fc84a3384323d11516df38cc2daf9ce547438666e52992c199604ffe3aaa3d17b798320bed5f9bf8d02f5ad1790a69d563239d8d7a40a1c801900ce1573f997954b3c014dc88f2c2bf94ef6480c7a4a517a18b1a1aa3655ce41b9d0bb8258a6fbe6e0caf862b79d636f37894a423ec26371093eb01e225743bd4f8e4b3477420bbbb1edb459206f183947bbfa11f6b66d24d73a5025af0bc6640dbf98a6f23a00bbea861db578cdf1ad61c6b333f39d5a921b6ec858ba453896c0a8380fd2061f868921aa1286962ce1f8024254d0c74ab67d75546f44e6dad9b0a8f9cde5d152c0bc3e1295ce5ece57c57a10876d5311fcf34372b93f5df436f1,
  0x1697c629c43dbb74c574dcdb124e24cc747fff9406ec43fceabb2227546506447efc74fe781e1b8296e261ca652870b72a1e0fa0e0b6f85944662784e8e00c293635ca061e217884d0ef41c1c07c507a167d5c1ba8b784c36e1cec6005439914a05ba1016200cb64245adfa02debac42342d772955e931a18b9fe14057dccfb82ec108252eaa3821d5b8b97ac5ffaadffb6c3153951e4a17d82babf219c9c3f7efce8da1cbee7ad10448093098e309c7c70ce77d9315e008caa12791d03f0f9a3309fa095f05443e105b10506c37e6cbc525afdec7b7d622378c6e09ad0653ea5bbf8630a16508429e191dacbd6699b7259538cca72dec48c06ee0f205d07de4fe0ed,
  0xaee8ebedf02245130e90dd0faeba262bc1aa51caee75ed563a8397f41519497f9db108a6dba1c86e1127714532ddaceaa084a5166794076153ef0846619b9a1cd8f04b66f9ad63eae1e3fadd2f348256cb744266994e435090ca207898ac8f8bf7d1b8a2d47e15eace488ed2e37b585a315313734db6e5f78f1ffcccff1e0bceb09a5d5f08aca11df14b7476a9ba91040ef8f9b2db15a5787ab64c646c4b2b652953c2b5761aabbdd801664832c160f9198182db24e3978e6d02ad051dde7705fb724d9e6e2ffdd32f08e81a49eb5a4552c6ca01b1fcdd39790a99501bea17316f90771ff528e4629c57902b755324a93f5096e8a54278604096fba83bd6f7a15e6f,
  0x4265c91da9d3dc698939b65fc096ddab569fa5968df92c01a441539ff008238d5352bbc2cef9df50578ee04b0bbd556279ebc41a7051125725e896a3cec33783469be7b459be804ca23dfee8c4ce582b21788fe3f186d7d3fb823deae4bd2728186c6fbc9090ccd7eec5c67ab965fbe67ae1e112feb03c6f41d1a17a08753e97b9fb2c9c1080fab67b06cca4403132baaddc22f9cd591d949882d6e31a9d5d3daf1ccfad663cfcfab621e61b29cdaed5545512c8ec654003e85a5dde95ac0eddba51eb68f36801bf3fd4ed2a3cf39b2ee870dd4552a0eebbe793b5351fb2b55f7fba735af07d399873bbd4e37e00a1052b0d00810cfb1bb18737a447cf6b367682b,
  0xf71a5238e016f3f7abe1e52cba30be99a027cd6be592330150902d1ea5573a7c6426831aa499e03d9665d1b4ad40dbf7a3efac4c80469e6b0e6ed4b9eec5af97a0d61ce1c714db3da63a731ec15cff411915a3ca3d193f3c68e547ab03bf55af5a992b13c03cd115a81ef5267e3fffd7fda18260469ae88b58da821f294b6e7d47018362ed6e6f463516b65bb6c94819d705601aebe06a0c74dc74fcb8be86e6939dd1754c6459d01cb615053491be0f34c292ff4f2b39f34805c4a8b8959e6591242bc564a378720b24f9d1dcfb1aca4c52a4a85ff0a189fc6aa1b019926365a3d439dd0d8be450de6b53363a522c1bf942cf2b6d96dd63eac02d43cdb43c46f5,
  0x8cc92b73c9b38bb25cd6620bd55f36a3b0d38083bef228222638bcf394902ba949dbdf2ff5d3abc255994d10cc046494871eadd31577962c19f083ec69d66af75420419d7bb6c7378eba11242601bd82332e579e303219a3238fc2c5bdfb4043c1da3b49347376e9779e8b98eb7be8ea82092c9e0c2b4db7b8821531ff8fafb20ac007e0460b56401ffda0b1e522c4db67a5a69ef4fb7388fb037a844476745809abd68be247e6d175d9330cbdb6e7e98018f92053a9126ec56d870e6da9df288025bd4334b0f618bb8dd7cec447a8fac4023e02dc99cbe711a0413b8b976e0bc55d2538b4f6240c2315b476844c606e740e0f7e679e8e8e8f684d77b4b283a5aa3,
  0x7da040beed16235c7b3602472ce94ee6fdfec11fa3e7e103eb5c88ad054c85a61b33a951b1e52b27d97c46d37572e68f3b97acdda8dcb49d980b92c5786b7162fc2fde08b0fd97714eef5ad6a46243425a35be7ceb99730b22c809365c115df0b5e57173a521cfbb139fa9d0f55ba70df440c2e469de73a78cbba4ba898f33c57d4c9df8fbb90bf4505431f976498acda0a0d9b4e20d2b3610f42d44c961b4ebee31d0f9ce597084646c0d982b7c036267c74db3cb36313a2f4cd2c02917769665368e1ce9f66fcf7ce90e085d0ad482364786a44bdc707177c5a4bf7ab74943bc1afdd9624e57fa546ab8e0c1b28dd4e853abe4cd3832d461d30697b23b401fc55,
  0xdb2057f2cde6e60487b4f55b8ad04002fec8d12363a9b2a0dc9e3cd2eb729dcf9f0821687f09a668bdc769a4efa87338c8e6868d675e18288c7a3821e75117ec99aadfaccee3706af976e87f6022fb2c71093ee124b3ecef7514e4a8ed5f6998533bed0920f7a6569c68cae5f0b30b9e17c41ca83b47676289a95b3f5ef633021d0d2edc4a2b8c24b00cf015bad24b317e04c35715a30c59a04830780f5de34e776926c65330f146d13877945ca8272c2caf60cb9c6a6022ab89ce7fc3b0e056d93de8b87dd7b7ba51371640e1f77f5e45684cd8326cdc103b18553afa1e6277beda0c2c83d34baa0b6504cb0a34a04da0a1f25e2fe080e045ca3259baa338dbe3,
  0x5d2d86b6963193d75a107da5803d7417f3c209405309ad08d0843b558781ff3d918321c5d92c47388dc4bc3c575254e69b7b9b2d5d2b565d95b13c20f124f1e9ed712622df9e912dc3f79bb5ed3adb35fd74d8e4f2c35c3ee1655feb52dafcc1288227a05e7e91e55534627b0a8502d4490595fe6993b86cc447ae458ddf067ba6cfa96d669676225376881cb77badfabe2286d68b4cc0c3b4a5c3ce339914b99ce5a4aff4440236eeeafe3e888b3041b136f371734771b45ca1b404ad73e7ca05c3d0001454af5f99d30b8d448b0cea8b170be1e7684527aa5bfabcf752e0d8e2c1fdf5550c0aac074391be9158f514ae2dcb115e4e423d2e5f63ce77515165b9,
  0x4d00912cd03a383cb0e76cfe3c974a1b04c4c9f0f97b293200f3f035a75b187881ba10fcb9eb7ac676294628e7159ed7eeff28e2faed2f53e10babf70cd151667fddf82e62179012f5896788ae99492c48ecc56597a006542e3c14154c65f04332ed35b76d00b9409e680006bcc27baabf7e842d86c8c6fb54368295723c0d3951480b6ed9afd43a8b4d6e644be798699cfd5d0a58b86acac1d7953b3cccf73a82687a78fe156aadb5db65689c4dc92e70ea69e16aaff90a3752b29d4622d2ce9f657ca72b600eca7d4ce859ee467c0a262348447edb1257ec4e719190730c78fae8ac9cc051115b53c72ef7b6df773b6dc5cf7f1d06cd4e576ce4dc1568d118cd,
  0xf603852302314adc10fc0c57e7831ca77604a70b983558cbe12057dabe0248174bb78e7bbf43b88d928d48e761a4508b63ee433b7187faee9c31d75420720d1a5d20594c47937b9f861a49c824c7716d1d048ee69dce03f6cf8ad79e7e0a477605bb916ecd00f37e575ca8687a6a175e1f26d871aa0675164d0f7c04e18c0d79816fd530d032098c2c44f8f219f885ef2f17faa037e9aceb888117d0eb2088a67a823aa340e93a9b748133e14d3fb5487d2f3d742634f5684f13ab1de31ded486a52e382f4e5488fa989f78d4235bc385731b648e658275e2e0ec61fd100c195df302ef96b1b7993e0cf2b85dd216a032ae205c749d2bd0de7bc9ab297dbaa3d1,
  0x111e1bf551b1baacd4933cd7aa565c4ebc2380b7a26c91267c4b9c477aff93c5397ac352132bbe9fb83b052a0e3e16ed5f895e632177c5f9075e1b729310d8429ad52eb1a77625839ca639f9595d3c3e79d844fb63d2a9dfffda16a98071d3a6b497f0b39c38f12db7c489572c664a70dab53450a19c9cc3df623bd24f0477165b8e6aacd1890a5a6317a9ec1672a3aa94bdeb98b783212fcc96dee5d5b8a25ea13e6b84e198bb2986b81c7b8046bb3c36af3ae2a68a8a5077ffb35cd8570aae2238e19f6944daa1493f7284534667d025316a68281060dffc611d6c96f34ecb17eae0e556677e7197a81223b3f0f345277f06c07fe93a1cd66cad2769fe592d5,
  0x440bfbda211606bb1fa85258d527f7d7e1e1b4e3f97f0bcc7d117c9f52706b9dc420e4bb5990f7aa844091e3c432ca4f9a45c772411a469bea1cc0c51704988e9904ec12ce990474000f4abc5538496df6c46dd738f35004ca4addf57b2aa646d6d189d74ebb6e23fb9f788dc3fd4647620fdca25ece1d8cd0e37d662e60a8f1b9a1cf991a2e1ca7bc03a675ad1cde9d3238eb1d4905bfca561cd1dc907a510c2f94ff2bb0f6b47704b00b48ac0c9aa88c3e0d46f75a5d064d3f0568ff8bc9a99d14f0955c67fa3b8651cdc1d2011c23e7f67819383aa5f2c00b91054bea3f4aaa9afa0c9273aba18e95137a16abdeca3865f52b6fd7e5628bb152e2c194ec309,
  0x1694b3b1f3488ad59e1fa8734438f3330e85a5a3b09e3653a3d18c6af993e27de67bca3f12fb0133817f418354f8e1934fc801fe3f95abe46c0dfd5be899d73d869132ed0d05b8605ebf3232a7154b0e8a0ae0233616e7f109b796ffb6b28997a0fc444d22c368a9a59769569683e2b39e98c0e9080874139734cde447103c0ab2662101fd1b0cda64c6393c4ecd81cfc40abfec1f57b7eba92046b6df6b67c037c668515017d40b06a35355f71386c994b36bf492e4cd4fdfa17a5caa4bb50ad833dad23bc6289804e6e68ce9df3124804cfbd373d2946c63505d0fbe0f0ec31a5d8cdd1fdfbb851f6b89ca802f8613548a60c2e70c57e8510421316b7271a81,
  0xce36dfa0c77a2693ea24505185529e531ff01acf2bf115a56f69a8c7a64225c8c1fb2ade82adb494b2c6a29bea7596ed6c3e38dd59a3e3abdfdba42e41124964fb584565fcd9bb0d444f967c306d220b6c3b581462d7fb843a73ac93c656f8a01b78f089c847f2652e207e1d674d240b639e1a948b669818da222353e309f5175d5f281d203fa2ca7f0afff9343ab541a18bd03fb32cdd97cb479da8551adb5c5a471f085b022b699964a836c9e2d53ea38798651baa402b09378a5ea157650d801de447a61f9fd53ed5c4ac486c18c58789432f5ccb928173d6c9c1d809fb5d3326c08ac8a83b5a1e285199f4b1d2746baf91a6adb1d64b23d2348368b8035,
  0x501037bdecdb01d16eed58092f02e2d33304c4e36e68a0b8313ff0ac32d1f8aa1b097844c130670ef8387c450fb9773f5a7cf887997408663bb28b217399351eac0937c2c43dc0c050238792f6ccaf63974922f8349ad93024042f4e205ae229fe1da5441e5a7d854515fde88504dcf135a102977e1a03c8dbff731b1b15d76b2465b543bdd49625fce79f395b91618237aec3a6980cd4c8dbdf45d35bee4d8613376133d9dfcf35ae4aed5d260a42d019bd6e4c3983a2552556eb67bf6f31ed5f281ea516b7136cc1fdba9a372b603baaf43e2f7df4e2b9b7620f13b2bfa1cf9e34232d82de29ef6cd4bf5dec799ccd04d0e506b87e534a2a05c3748014e61,
  -0x70429fd2810fdda3b2f83f4b4f6431946f78537abf03a70993712aa9eac62625d458750dce2ffa0ccc8ee1296d0453167993dc1b6ec178ce5ccd3ed2b0c1512149a2f514186246172e31727c20132f76e66ccd2ee6e9c3c5379628cef510b3fde865f916be361d9f628eb1a0c69f9c815d7b151b28b7c482891e243a2ad1e3de0e496338c14bdc16190fe5faca653d2a6661f3b3d500654acd39073ec319c9bc11534dcf4d0523a309b3f60a202053e234f7b242fba2ef9b9a48471368af110917e98b772a96dce71916e43e1542bd0a246d5fe906dcd722c8390b1b2d614c7f3d9fc9c058e1fc54016b4320d0be2e9fbb6211919d800ff82a63ecee52443b,
  -0xb05f708e6d66a35d670838b626cde68ca49788b328ff86f6ed66f0039f871aedcfcb0aef761403cc5332dca62ecbb3f5e4dc22ce39f6210ddc7ccb6a5a2a539fe8cca4dbce6dbadbe4869af4a37ca5b94de773921f67ef589c9edb6f43c325c80d9b005a6db88be73bbbdde8d4d1a249a42526d6e2c27dc422dfb44e2cdb62e00160d75b64da1a64689ca8c36b40e3b54ee0b064dbab1f71adf95a9103da9a7495733dae1128efa3af5f488f158c27b5302d3d4af9f9c91fa6d5185aa39ce0a4363afa4c551eece0f33ba9ffbe1a6390c6471c63da2af6ff1e6b187b7717fbc540f67526b4b9226de2d81636ec506e715a191ac99625c9a660ca74c6b9e23,
  -0x219fe69a7f0e8fe765e4f5f74bc11ff34f4162ac10ecb16e52999b11e10fedae70d9f2b10a9fb5c57efd34fa62cb9d097ceb1e38705a6de508131d27db79d3a158d1ebcb4108b9fe942e27e0f71ac26d522669a14c744debd0540c1cbb73bbe458f7aaea878742856f3247b7e8ad928a78db4b90c3450ed723a526188c711ca6c275fccf4da6e4c7e9c30a5d1b024e030013c58c5545bb8f794886ec95f4c99d5dd38c9f9125d65cc42b957880beaa7ee11e8b42aeb743ebfa89a78b2d4ce7e62ffea32aad27dc5272f7b2dd252d9d02801220b27de4d78affc76ab434f1b502a6b148ca131880cd3022157cfcde1c00d9ab1b1d2797aa50579cc43d4c6531d,
  -0x7449c9d05ceb637ec0a07274862c16106c93198c8f62dcee21964f056f1ac73feafca2e8e2d2cb759671c64468a52b9f0b4ae599096e321f96fd248fbf09a26473b9eeaa7ae9c9773673c3f8e0caf6d996cca22ce537d4aa09c43e4e152458fae2d0be1f5e9ec06e5099728be1ddbf0af38c7a0c502bf949fa7618ebb480f5eb0948d1589c6706330d4d17f201417b4c9be2c4f610534f428f19f9d534d72b585d1bb5141fde38be7d6d6c5b8dd104605b3de3b2a51e0c1f12cf4376711712f57079d31b54eaee89c54b093d97124d14f1bc324da5408994f5da6a4eb5e36ab72c444723b5c0f1ffb67389a30f3fe081153910a3389de9a41c56a6d14f6b6f,
  -0x86a3b7576238a4ebc13de40affb693698242b301ff10b6396b028945cf4b27371feec40f67fe3fdd344ea71e152384034efdcf355f9f11b03cc3361ddc52d7069124b126ed2c1b56e4e557081fecfcd44eaad68401e348d336a4183f41cbc0c74e74b94d924938a475ecd8430d113781f064c9005ee420896965be34b65ccf97325170b8af55e9ab3635730dd708ddc1537fb55d6d00738b8558948671e35d92cdfed14d4c17a112e0055ade28fd491b409fbc8ad83abc00ab6b226097fbf0529f41637692246c2ef10643209658a04f0bcab22e3c1db05dba91675f1e3983179bab88027d1fed87f872c64866baefb8d2875f5c32c11a6fe8d2d1cba64c8d,
  -0x4185c743a5182c6331b45eb3fee3588dfc14deebac233a8f455562dd3befe7d9daec6d409e6be0e1b6e657ade87c8652f22d57e1e25d1077c46599b5e746c4cee98d7b1ab50d395ca9c7a75f3793f331971b5922f722d5889cb6b5553706d19f060323f6d2c9b2601188176a212590cbb71c756adb12bc77769a187b7b3af73567e4db1e5131916596bc31acdcba8c6dd0ffe44fa2f72ba8fb1a3e94a211c1073f698439aca48f262dcfa35e5195583921d23640c8852c12db94bf965baf9cf9c48c38673a2446a537f6db15863471b4427723f219da24498b5e55f1a6ddb9fd9ca58044c3bab96a2839ba428518f6ce27be871de1206f1faf6140a5dc1979,
  -0xf09e1c4ccf5ca0fe98ea8361a71069b86347a84385514586a683ad00d11f3041ef35c96f882389fe7c5bea93e8ef780dbb9e51d7c18134b84540af9483bad8cf473da33b813e2862d2f672d6f53df0704602901151467b131a991b4cea928f1618a08f46227b68642a523635f74623581f4d2aef1604e870a65910e6047aec084cf163485c2398067a648f454d8809fc06e674a1e297697627b47f97afd3424daa0aa9788aa86c0eee78b5095792c662a0c2da3ca09e8991e358e0436c1f063dce1f54b4713dba2b67050def21f6a3d3373f833e0d249870e981de6810c49d54ec3ca9769b39aeba1eee1421f4d2e4c7df8b842835ea46afd923d2dd870db,
  -0x20e7403d29ee2a5a280d8fbd52c61fa19b296efbc5101457f2df3e7bbb3a5876fc72ed99e16864b1fdbb25a6858497ff81c012d3e004805c3fe36addc5a585f37f4c2cb3e3980a43f502426bbafb52a3465f39387835e9f1176dd36ac3b15276bae7ff27a673439e3f9ad310fbf70bed6f333ad1d790b89b4dcec256c53a25c89cdbcd62cdad3c8cc2a5f04e5c229eec702d7828fb50593b12dacffa6ccfa2b0498a57e105a24a1e0926eddba981ff7549fbde62b57a89b1730663ca76a90ba3ee8b093e012a22b4c01b0a2cf69f2b6ec0454e5c94fd5067f0803c67e041baf1e4c7fe0fe6e503cdb27ab3883eb75e57d4898251eac3c40e2c1497952f1f1f,
  -0x282cb4b0d82a84ac48b35fee6ed6e314799a12b31d9648ef55ecd43369802033f95f2df97d372107ec584f9e9656af452df539c03bcc28e435164cff1da631cfa9570e3ac5d2c357a5501b32e18cd7a6d4ffe315c3fb0b8e846355e537affc1efba3e3f830b1595044d1bed4c67e9cd6d11594e78a40a383486f28b59b368607234b8e81863bb2d89cbc3079c54067fc59b745ba350c0dfa8be852749f42bb3bb72fd386beff309ae4fd3be27ce9ac628b87cfd80ee876f6ba2f315f62113c389b6ae1203ef64bdb6104a4721113ad6fc8cabb1b65ec51edfd57ecf7b36a83117ae8904afc4ebd18ce25853bd24b5f223e90e465d7ea421d465304696c347,
  -0x594b0dff4a99196e30c443792c82097986f8cc6aa4257d8f64ec8a5c7b04e6af100fc8c47759eb9ab1822776394d2a5aba0c5503b61f4b7ed5ee150c7145b8d1c97b66ba34eda69e8452aa3b3ec58854f148878039778f817c3522fd8e3cf38f04225d3ac1cf5caa04f60bf09d867a9952bbbac240078f6fbdb6ac4c0ad9f990f30e3d93c68d522c447d406196e9fe3a60960ad1d2fa2655e14ccc6e51a80d6d687e8b8bd41f0f038bcae70c1733ce8da05cb02dad927971263efa10edc1d9c7735a0ad50bab7907018cb0bf319ee6131f48fe793fc24e27b5df6330740918977ed572639ce38728d14978885fcf88e08f4984baa6765f38b1d0b906b664d,
  -0x164a49f41a12a5ba56ea9ab96b025a862e1e0b5acec048b721026d74ba42bbe87e2113865767884ae4e1b24792a965c04c247f670d5a36a72025c85bb7a11c0d611cc11d57995ad0ed9032413af01cd19e6cf72534f8ed10a02d7b0e1cdd65a9d872bbf31305acab21c88fb9fb3aa9268332e51e63cec9a6c54238d15261bf369558ed6f9b24df9ece3b6a7a4ecc65d6af9a022e9ac3cd9dbc8b432e099ee41e661c73de0934628af60093e6ef91999d5c4a1b4293a35152611a079c158585303873d95be649e8941176bebafede5bc8e9bd3b77791e8ae066fbe213e6ccdef7d89309f3b56e3f4ea68b9fe34777526af80b6c3c0d7f3854b41a439bd43f,
  -0x540cb437f7e9ef1c36e15550efdc9e54ebf1f23e3c1c4a91ab3fedefbd67c9070f9afeaaca88d02aacbdcf2115dac4cb75d075e10f232b2df69e4981fcbacc7bd7db63a2c6996e10efdc0f09f8810d76746226bad8fded3af13e20ab126cf270de1589d0ceafe71028f10ad0a9bc5f5f21f38917111311f6f4b4f12a676dbbbeb77e48ffaea796744e8a50826062bb671bf5799423dde465368c88d96aa989e0c3870adc80c1e3f3e6d8bc3a1b2a27ecfa19b9b988100d9358add10af6bf7662cabba41c99f934623041fdd1846854fdcf05c71f31db666ba4a947c19675c45d203c88d2843e8168f949e469f7a20d5439ab09d4cd5838c50756924e90cf,
  -0x9959fbf2d03718cf802173d84ad4cee9e5ba993c7f1c4889fe593f95e1e0c85991a94dac6a5b9db084412b5b1be726df0aa2d422660efa48141cc5d3b584c84805db87fdd2dd802032e345816f75564528bf06793ecf98e456fd455654cde92d3309577430777a98d08ce42f76db8297aa79af38f3bb1ca5c2ff5e263fbef4adc3048075d2a85b3d5423828ec7000eb2f8fc9549acb45d248a7b43ef12a643a4bd7c55b5441e036db40112cdc9ce4db87b7d83d168a98018a34bc6dac3030dbbb1d454829cb283cdc9e888b8426386b8c770c20f83eb0820326b676cd4b0b59977c6d9dc6cc91c5206fd01168cae54f3f5678c5045ff846dc46a6014aa97,
  -0x3630a6e18e3574dd0431ae0b1d796f6bbb2a2a53999cdb79d7b387bdc944f93cfcc3525468f19525af8fd1f613192323fbc107f1fde2205a168026d2bd4a3d1c9fdeb04bb505dd75d4524c19da1909d4aa51ba0c2c931ed6b205ccf50beec59ffbd34bcd66a33059dea234ec3fcf6c26d56258e21b912bcb62cf186a71abdcbd1d8a435d2f102596da52576364150d8e131af975cacb1256d13804ae0bc32794d5a4835e3f8ce5178c37e78a8123609f8899893595e64babb413c2329b4202dc8fbb41c2d7eea8fbd20aa85126a4967c402b45a7de8702c71f2c0418efd2bf4169f4aadd34e5e6334f85c40a98535aa40c0e1f0d87768ef3b4161466d833,
  -0x128d1b0f957682cca125a9a9a59844f43357f85ceba275e452b447aff693ce48f14c2f398217277fb4d0448392c7bcc25e508bdbc135c9c471df7bd63b4732ff39a691fd25f7c0151cd25450b5747ee8d19d7a26f5156780abb057bf68de15da603f228f38bd49120aeb494629b725c8e12bf713c3c59f1980c231517a8b14f9cc7fcba0af8138ee8d9a545c8014bf2d52e232bc9562a8c38008ed6b694a4bfbb39aff5d6aeb88d97c1f367bd5159be7cce6339dee31666831b3335573aadde64a8ec9ebe426cfad1e8ebd041b7af0d7d0396bcfbf0d2dba2a3af5710e7a23c3edbc88cbc85e5b648af6c6c0b9c61c822e5787c68ac7ff81fee19b2b01,
  -0x313a96945279c2e79b522bae7081f3cf7894158d073b19e76f0d89d8c56ba18102558e45d1f302546cabb1743f78057cc7b8f5ee5fbb483897d971e25a2eb01554bfb71070f0ba765a8a4e04906355cbc009e292704596017d83c16c0969f422308429b19065f8155402f5d67ca97dc0ce875839ff47154555313588751721bc82384508bd00c72ae9ef3ad1a24817868e27dc506b4714aedfb885a7dcd8a2983380519d70595d6d57beb19a74cc6a80ca86f06ecbe3e3eef8e529e3275c842c19668adb4e91389412b704bd6858d86166be1707ffacc7bed5203ed27f48f5d1ea06e1e85f0b06d496596ebaca370b0354b1152b68d538d377d39438bc5,
  -0x1fa59b3833dc95b1b8707578a40ccc2b6babde457b968deb3b596bfc67891864c8d400425cdfe672fbc47800889e13109302da9cb60c2415c2dd97ab0d1c4d401e4a8b39ade4e747291f86a5dbc92d4037bea8ed40ce53e64d97c72c2f370962288d2f1ae0fcca6067eceb3e6b29ee112df948cf220eb93a685007cc6b0881faef769c27001902c6f977201394b00c47342492905ebfed3fe08378e563599afd33379147b3d84109eb9050c4f678b9edbb6017dcc34f4ec3f9730553b71c0e5a0bf0581421f4f696f12aad4261e1e2f15e48ca6adca287ea311b41b66c6569d044bb7fbcdd997ce968ac7168fb9f812219ec7333fec42417babe62360eb,
  -0xfc5040bec74fb67238ab0be2637adda6648e54e10420a473532c1600d98353f55a1a1945f2ec27d5de28182b36e77a46a4212435496396c0f48b9f6a1b3c0188fc089aa60801ef146eb713f4660339101a021e9f99c7a927c003ca101483e03105db21e669beb605779d125fbb9d2e15c5170e560648d33a25bdca07f22f4bd1ae132be9741d51c95ec31e9bacc15b79e836cc250869b80ed857b36bb505721c9789f31899cde624cf65f744d40ba74d9d12227e082cff20e808f398763f58707ab7f764ea3b29f82aeb52cf0f960d430acfc75f8e1fdb742f7969f65f6fb7989b8512e968ff9b03b8e8c7626d4e6b6d5a8182fca1b24fe7d78a38f87,
  -0x17c9dd7a49097f48693873b808feef79ed0537381c80fadfae3a48c1eef82e34a87571c5476c92daff9ea8ce952b3be06329a773fd5f9541d39f121d5217977158d033e764ec3079081deac8669f1c0555a2a04877cd0de51abe7f089bd02989e275b519eab65e8e1baeedfb30a24cfc9f6cfdc6b9ae0f9d397150565e1dfea02f7d00a9a0b5ef8bca09c9f7e26c812a50248dc125c3e0d537fd1e589ae74be53cd47157541e1cf90c840644369e5dcaeff22134e769f141d98179bc371a373c695b11120f970ffdb05ef4289ec40f5491ecaefa0fd593737870459051db7400cd41ea2c65e402d1f419943374bfd22dfbc86bd13c63218f3af2254849,
  -0x6f366e294d525ee8192e73015e14db9ef329dc4913490e2069b9398b407ed591842d8bb4689d61fc58d4d7a34a1238e9e0b1cf4b3afe9bda5ecb800ed6df3ade7d0b1c222a5c1ab57cf3d51adb08bd549c9fa356df5f15327ba9ac9801a6b9f4b45b6c89c32b2d303d6ddbda10645a43db68c92c0fdb5fa199eabc0c5195beec1bf9619e86e404f9d809efa05476d9ce9f3fbc68e8dbbbdcc65fa559b7197a7538216dee2b4a40ad9bce47ab97eb21080224f5f1965bed261719e187d652389a8fe4514799b1b291f0ee10e38a2053503c5b103142244598b858e5a51d0fa941c09a303fed4ef6eaad1a8a5c9cc769c4fe873fba741f5b37c6b97bfc5,
  -0x64abda31557fe950bfd777a1ce508182e7af5be117979068804b27ed3e406dec6a94aeb9b29f877a08ef5184362476ba01edd2b693515c745d121a527cc2a6e2dbbcc896b5033047a2785a7c835c259dd53aa06cbbf3a59906ed6de45ce47cb7e72d65940c29d19b16ad547f2595a8669742ef24d93ea0f0cd9ce063bafdae961da4b2a311da0ef1ef27ce685c96873273f83c9daf554295d19befc8e9ce6bdcf9f53ffde0d214fe5607802bd4aba2c348d873dfa9d8edcd6803204acb0bfa0ee41b7de5bca06ac8e9c48b8cb58f36ce236d199e39f8a7d304fa5dbc8c41f118a5e54a239512f5f4c90d50ba208d24742962c9d2864c71fa7f2fccbd,
  -0x1b8ef86196ae47a2f934f4a794c08b3ff591cb0adc82434dab48beef8c8df5d57dd15f39ccca5e3b5d6b5eb866b3249b68caf5d8056fde0b99b09f309cbaff8781f9044111cf2897aecabaa4a6ff786e890848bc21ad8ef01ca081772f6779eb6f675c28fb91ed26747481cb56245af6405b22848a06c0124e729f9b88fee94dd010902a9d9325101a9f9e8bef0b78526b2b955295e2716df1254adb127a7de20b6a631306deb64207c48e90e52e4d3d64e245dc47f6d894357727d7b7246ee8b4909cd26618693e72d67fc0c09e36a9b4a16d460aba72db92ad8c0d1ff97c3e8072210d96724f5cd24bc47d3f71bc8dd631ca022a507ee41053267f,
  -0x74bfac3ff3201a7ffd0250e7f56e12e1d7ed3e5ed59ba97f5a3110e0d168a988ea26ad8cfbbe0e6f77c901d6ab9e303b2d1096cfb1d13ef2d6197f9b4ba1668accb9943e7e18e880281e03c1162c6477654e11312c589c18a5f619df4b1467311b44480babffb7ad650de86d7ab3fceb821a171bb06194a84c624b6694e8f9b5e91d9d608739224ba59c0d41678b6cc763c50fe7e247bba6d38db93abc38a956089aa0c48fd6bc500b087bed5900bc93c4cac76946eb751b713aa23e637cec34d2cefe4d2ee091d4a5ead14335cc6daa98a3a1d41e1a3a26c3a7764c2b45242b231667a46649072ffa6167167c5e5478721d8a92722deb1151e827d,
  -0x4ab41df48c9500bf127d48dab73cc0cf7bd1b09c79abe6d15c298fc302ff27dd098e100dcdc382af43cc63f9e45387eec39a72e56635b7a73bd9aea482da9f49eebed95a5c14c28824c7ce3db91f3af1a35cabf6c4224623f9afa8042c91f326c8f3735170be94011b73f90563d547031491854943796453862a24706861c2ae34f51cd200d4353ed7387c03dec5c2e0cd25280cbbfe378eb1ef97563838238b1efbb87eb5de611ca4a6215d79442c82ab1172b1d47cb948cc01c9d50f1af3453762ff3f4fe22c770ee6ceb44250c1b3894206d981cbcab74ae4d33049a921be2afe9b81ca41a4dfbe31569b7f09934bbd3b6c672ac6d580926190b,
  -0x24f0b9616255c3bc5466ec3054eabc5d353f791741de2b6e47ddde6756a4a5c61c38f6cb7871c7c0a86a44db742824f4de6417e03fac7ecde4710e17958424bc37e3f8c2badf312d4b843c6cbb0ff1d60af3d0655f9612f57571977a926b24fa2156472329213d307b18afde1c28e2c022c61db20c03d22282a96eb313e5f2e3061c94caaf304198cd7ad7f5292ce9a09659ff8a7e78f2a0d7adae41531ee08f91668ad85a63007e8df802a5b558062e21e5bbae72436cc17ca55c4b79206074a1ddd45e617453e89bc2d607cf3424cc5b6e34555244fe19e445cb2fb2902fba131333ff9c4aed1004317d2bc878c9c43a43b4f2e6bb8f7af36c241,
  -0x386c480955e9f589d6dc9b5dc38f9dc75dcf63fc197b3bcc7c8d550ec139c656b18e5907fb8b4a3abaab1d4f0c2014094ced9cbd43d0352400b4ef55346ef11cb513eeb32be8cadd73e50e84c25b5abeb729d51d29d01c6e08adfce8e32a35718755fdd50ac0df57ca369b1c1b9894de17080f75d2d5ca05c51b9b3f8569b190dec9c0d0fddf0fd59a8a8695037c8c561af318c12a99cad5fff509f3459d899d1b91d238caf8775ab587bb34949d4d08ab5efc105fb342395308640eeb4a3b6dcca5ff1230e8031c0d3147318f9e8cd6ee5cdb14a42688eefb6c0d3933e37b13fbc570ac7be0bb37ca94c5e659f65f11df0315a3e23e37cce265d,
  -0x20776738fae60f8b3cd34753d92b4785837fa67bb06fbe12f80d344f67f1258298a4a998bc893df1efd8a10c70c41ebcdf0b3ab86d42068b853b09f265a734cc45d6d6f4088073ab530b28d30a69fe629fe5c46a9e486c76dad5a89bd5be98ad3bb65392b53b48abb1683a41aaf7edcef984ce5e8d26812b0e52f0f68f7a3472771fa6593128e9f47bb25a1e4ed0edddd86951bacb448cb501b06c78e8f6b30b089daa24eb0fa0dd30916b03cbe9278392794750b13724a547f1c2f3a89f2ebed12e2c46e049cc77474d9d7aea21b27cba2333446345adcfced731778c9bb3543d0edd75a41a064e043da2d9627e6ad343a8d05bd660821e507bad,
  -0x39985243beaeb7dafdd7929086064332f8059bc54874cb5789c43abeb566abf5ea466094c389c536d0f411a83c95a0c5dfc8c4b5c8f2c7c113c5edf4bc8d82d8b8cede222cfdd029657a6405718d80c131eb57dc8ac47bab63b4c7c17440f59373134168f569a8df373215016e9dc97833e966839c7aa206b2372f41b0d0fe09ec3d229d0920215dd691b14a20dd712e23148b4eba2668c500a2c36a3c34d516798288ffb3fb7bd3dc83a89f160e949d595631f2674b2405fc02589ee242926ddc46cf18839d466794e9b2495aafee17b0d9e395162e66e5233e9eb47afb1a686c21888f36f23f46934eb7507a884735083ab9965f419c6be7931,
  -0x189482bb762780775243c88a941eb1ab80a084fa072037c22bc9b041797ae94384f9aa76f169e26f9439a6289a71e3e913dd22f20c673c876f12d4f2247b8d9b822d9ac707b1149ac27409809af5db285973e98cb28fd138b1db471d87ebae90ce531f6a66ccb748dbb03a9a6621255deb5de81cece532ad8bf97de0313d65537d395e6793cc33bdef0d2f21d4ca54f62515e7ee900dee3a534affda098cd5c7d620d841a8af62d3616054465b1b7a65de0f3f5d4d1e2f912739bf8d17eb7f29495e30ba09b58cb3d8f90a1221112bc353768428a9a53534a9378654637514d56b529fa75d9d16f46b97e7206af6bb3bef92dee2eb45ea6679c8d,
  -0x102103e8b8074f76e587aa01597f12b02a72c666121e6e9cf8c3be6421f4692a823878e9284ffcb70be74ddf206016ce92433c11f28fbbcdf56e78789f1a28041f7fa2b7134248f6110d2267754e149a1dd23e01922a2601f41ce0b922083967bc7b9324471a93c5b1ae57d5b0e7ed4f50347345562a80c2045ee4665bb0167eaa4720b125e5b7a73522f884b60e8447f319d24d44a8b1c376e80f8f0c8e21ab036b6a625bedbd62d79d664a51fd30a51bcb8a3c90a68eae18ec9aebb5918f7da7acc9b301e1cc5c5d9510107637ca8671630d76e1e40251ff4c97fa7bae587b151b2e64f7e6515177b8d2bf1bb2431eb534eab4f8c61bb216ef,
  -0x1fba9ec26ebb5c9ff6e17d37da1ab7ca46d3a90841cf64e273c4cf5cb0bbd8dc0293a984db34305a395756127366489d0de5b5c650f9a3ff424384500329d315443ec29e3a1e7ae6365807c89a5620bc896cc05b80b4763769b6ec58574e86f540320702ffebff73d623a552ac474612b1e304ccf489c849342b23035307150697c033b11c77b07250a301ca04d7d265b2b020e2d53317a06fb17f593539b870934bf4e24ca8dd5d8ecccdf038f740e5e00e09ae3bb7863b99213b6545848f5e255fe1ffacb50685543c556177d3bb8d6553737cbad67a7dd63f3ce90b4e58f50833766268927a492faa6d34d333e9db808041c9809ccb99ce33,
  -0xbf395f9c258220f6e98f8ac2e088176c1684754b5f38c059cdcd28e92d9f302523a4fb7f93c30d8a6e01b22154b6795150eb1f08d211215cd670af71b9724667c813199b4ad6726bfade54ec1c8edf8e6d11593a0888814f12a032d3f5ab64e59ba289ad45510be4b361ee6ca8530710f22666d3568092a8fd9f37f1ad33c082b8d1091b5d0772bad2224e9a9bf11668df6db0a54a0aae29571bfee0b6edaea5606a78ab7f154cdd1f17d284db342253bb0d32f143b5eb9666d028eaf5b5dbaf406bcc769d4f9abbacec98951f7df85a69acd364d47ea2ab06a6f34a88d8be4659ac24dd56b075d9d2636d18df6ab8aaff9dd517d0e9c922343,
  -0x11320d9b988274f59b2cbd38dc00937ed645562702e12c2450cf44e2f85e97f7266a5b5431566dbd804458d444bcbd6dbb3014d96369c8239764bfb6c40fcaa84aa25b632ef6c9f5127a7fa7293c2d537c68c31f0f57b6fe9274d0840a6564072e70866aa9cefd3810dcb82aac265cd7751726fd79c3f050c70ae898d6449400d75513a824bee4876b32b3b0eeb81c34ebdf8f5a21e059c5815a19a657d1c701d8e0831fe590d867922cc4f4090f84b3c477c9db5951ee1edcefe02c3c7bf794f0fc44dc5e688fcb24f695bc4d387db518b45ad46829e0c633ad75617f6f4faff00a243de37c830a1c449ce5400ccf678a2c0767e25f9d9e0b7,
  -0x5e2f0bb3726a03f8fcd6562ea86b44b528d6854f114b10fb921d17d68d5737ad778fe27cfdbf383e4e0dd46aa5b0627f92edab421c8dbe17d49d1801d496d6dcdc3f0b826f5382d9c6cbcaee9f7e1667eecec4352f6354429e67dfa77e3d61dcdc0144c2a0cb1d6ba7cb8cc81503940abe95434756ed158eb25c173c00780f278af1a3d928256137ea007c4c0720a3a04f84ef45115ba98d7fe3025259cf42d32eeebe7831fa5876e25bc637e0fe1434f78d11b50a1f73a78240c028895021c4cd4bdee144d489f68a4a355911954dc69fecad2d4428dbe39c1c4906f75351db538ad4b3dd0ba0ba6816c24e18d7216c9391f510df2617de67,
  -0x7a2eac85503a5c2056e9bd35eaa0f1095fdd2879796aa0ff8ab7c47a9c642085b2f4d4aa23fdc766a0733b63220b5233a170ec2c8fa7d9b9076888decd331b2c13f01b18fcdc2ca51aa024268fe3b29aecd8202e0ffc59a2856bd1a71e7333f022614444aaaea283c691efb12e211058a5756db5a271b70653bf729fa3a8876b188091348119995c33c82ac12f49d689b651c761ec4cad0f4dba70c909f64be8a5e0e7f3f049c138ae3bc1ae5af8bd04044c2761679cb38020bcda03ad72752a8581408a7c74af61d69cc77aeeac58da9d51410acb30d6045032e90383823cdf4c3b88f69648cd4c062db63d4a8cde426a83775d3b647a0ab,
  -0x1dd6acb30950db645336014b520f0091c34f2aed0dba54374d3a04ac0a7077da46285e332a4cee02a5f81c9b3415c2341ba371dbbc77f5b43e3e2c9cd6630bc55853c2f6bc7313fd789d19a2bd899fd2beaa3e432cb197e508678e8db7175b183dfe99d96e2d9f2866786fa0f42c637ac605e31a5c1ebb70bf481f1ea54b729fb4530702c38807b09b6910fabe83be7fccd46e1507287ffa083cb4af870d2219b1434a14061e731a64d7a670fda696e4695c57cf3bea5ab77d982dd26783749d3b6ef48b32b1a562c0f31f0bfc6668796a72267bb28f740c735b829296ac5a3a996264af804aacc7724bf60d2eca1a72cea6ddf8e40c43403,
  -0x1538c7b28cde9bb059537e356dedd8d8708ebde36a884ffde2fff894034ae4bbcc532f60b7c20d2be5c26864531e5f8cf25e1ce692fa6d4630de545e0b634f3b393440d7b6574c1faa5a91c7f01e25c206793a2428c8ec7adb4ee3260b706186a40a52d2cfd5600975cb6a66b4ca4755e33f7b46d0f325e1c402f2db0f3c1fe1745e5ac0f1cd0384f264b3dd8adf3aeb358c1cc68904e9cd3524e1a1ba44d4f04e88c1870eb88fa12061a37a467d44c522174f062ca3e9e222344200d7cd96d1a744bc98d912f433b2eaa5711c5d3ae86f9001200cfce4f5ddf585731359e51b8f6b7028e92c99eba7f2d1d7d1de6c53f75631bdedf37cbfb,
  -0x2c4377da1a884f5c5f95550dec55f73dd86f0bbd2622c546bbc636e87b830cbe0851d0f007059aa20e5817fc6ed2e96072b184cefdc9e1bbe7c08bcd536c428f1f7b7cdbc1991ea44b7a4a72badd55a24de2fb286e617d631f3a56817c0770d7cdec9a0685adb6c4f61587098a778effa98d351a7027aa9045c6d3484718bd0eb895894310d820f492cdb152b7581a7ee173740534aff8c80be69d563ef6e954849d62564ea51a58a8a115abe8cc0a93c55d19d94d55efde1f2b9eb1335e1a605aceae2ddf16f70caa608cd2674c22102b1b356b9f4eac66e4fee7e5ea1e72c9edaded151073c0e5e0850282e5a2fe6675c876e14a5daacf,
  -0x830f2c938bc2d7046abba34b387791e7303e0f710880ed62178fb40b5ab754632df55d1b3475d0d6c4a54810543b78088756db5039f33e3614c7648be9aef524ee474006b7cba7a86421dc77b776388dc75b03599ce7bf5e69d9a0da162c57bed0d4ed4fd5200be7354474efca5b3d353a367bbb28dcfd2bbfaaecc9b9b410823b9a25271f67626ffb06d5613224d9c3e9c0ef23d99765674dba5554fa6710d97ea7c7239c9e1c24586ee431769272c0aa4ea478b4ac8c389b69df344ceeeab32f79ea893250c6448908d578da9240e0a4ad2950e853e0bfb7959ac82117af417895026f330328098d0324a0659374fbeab32f6adaf9eb,
  -0x3e21f9c9177ab086916c9714cb6b03e7058286be5e10ea2f8b6520b39ca4d06685d8ae265128a705ecca3379f6b691105ff2df540fcfadcb9a686391905cf77835cdfa2108c5e6f50fc4a60dd55c18aa9fb0e02440a61d2d2ce098cf8d9f357be34b6ce179158035c9838cce80520bb611a5a2dfcf27bd678de60119fdae4abc0df6419aff6ae7048c4e3c04ab18eaba7a5a7c701757a3bc6f9bd0ab90e05bb5660450998325520925d0d319e35d89dadbf67c81791afebb9523651062d7260a11e33e73dc1448b6362e380e3987f6ed51b8275565cda191d21b443056cb1e5da01b3de9a70eefb6fb7c8a5d53697d779f2c50fbf8a455,
  -0xece6bb6b2ddef03f0e62fc67b10db31e0f764ade7b416a19dc54bb1cbe7eaf5a6f8257242053da4a6a1f86f0a23ae7cb0e97e06391afbec3716cf071bbb9aa06a440282e092967555ef17d26df4d31434fd6dcfba0bcf57d669208dd93b232e64fb72abad428a3fa6098714a03101836ca7b0794440b362aaa5c8805863b19a985f6766209fec786ba0b8f69a11abc0958828ed4826dbe480e4aefaa14b6f28971fb60e9fb0b1704c3cf86bed81da36a9b539fd167b5be2be521e23f540b1e6b1e6458a4811fe9645f6b77b82ebba16847173086c2bd263f579af3ae36fd99c59546237795e6d68c625ff3898e0b8f88c14d0d5d3a7,
  0x6f2b3f3247a116be8c76f62abc3d6a98581bde11163a43db6bedae1bc37660d2ddc02f61fc6df3b62fd8201552b47560b9124dd37ee787600bffcd1721b2c4f4de9d045ead726f0beab4e6c05d364efd78398ca3c55f1a9a023e22aca80c02660c763eaf12f1cadbb39408c3eeee15d647cebd1269e0db8107c163e0780e697fd24f268a931e2a6afa2f872a2d6f21e24c71d135ee6eae31a513f05e8696a4b9ff41219a283bc4eabe95bafca8b8fd44e9c58b11a62ff28e336b4a26d8684b6ae020963de3f1074a410395fd294fcfe36e77a35dd7b70522a882ae383ea0f0aa37872fe22c536e84dd5575ed9c0a374dc51f34be437,
  0x3663fd5e600ba8b1724706d24afb915fc5ef18046de180af1e5dab33935807c760326090bddfd7d85df6cc3573fd7d3625c6df1a25fae2070df1a881e0118f22aa75034fb63cc639371e8f487e80e9029db409994d1a112624002500783fa553ed46e10a3797ef4cb7ef6be6dd9d545f79a5361680b400fa3e1d4085b25ab519745c0ccb07949ab9a05873c8d9ec3d2c50e55c11b9e45cc73cc584e3110ce2cd25bd42176b0bed1e6c4ae2a247761981a1af19a619f491160fe905d5be9432e78051c50b8aca0a45978265969dae5055194bc89458352faf1c38b050a4d0f4b46bd82d1b1086e9db5ffc188ad3ca129afa90d403e1d,
  0x4cd8f3355005771473c1645138140f420e85cd9803c5d4eb29bd409b1c459ec24bebbc45167ce8457fad0a7e471e722cc3f2a194b8ae942e71d045dc6e576a5248d9580dc708c8028fc7a536cda262b80938f507dea6cfe1c90769e741aa9451af5da27379c615f3b239deaa0ad1bc05a84123aa4ec0e1e07ee6f7a1af593b2e9a4a346150c5b24c60807cdce00ac7323ad4267bead358c98f887dc8e637ef4a5d41e22a0efafb9b8e71fcde0f753f45a4299cbecd34e07a76710ca489cf8856fc7c22d3fc056ee645b07b325c8417304f8ba5c0cd29090880af8f3ab51c6cb1601da9ab281a354971a7b2a5fa81003b89fc6adbc9,
  0x426f86188a679b248f085ca75148e058b9952d8d412a175fb445373e5d07c8cc758d9d3d6f0d5113886ce615c53c19efface6a529c817e1fcef04c38a56349c07aaf6639042fe30cdb793512fd8c2e1c0e029c75e7412b0a3959a9f8fa560032e5927379e6538148c895a1997adc13a3d3a439b3c47156cf6a1ddcdfd951a6ef68efad972b2f2abb041cd9cd9171593988d489632b4419b980d2269dd2e98cd9079d81f45b06eb8f57e40c3671a6ab93999e008fbb188741ac4df596f192b54881bdde2c992ebf691aa9d09c274935433c24c9052e95506d544c02e2cace8dc17934966bd88cc2a4b92df0a66243c33597bad13039,
  0x9f3016235cca7ea9090af0636244d277b50e37ef39453794bc48a18146c55e77e485c28452f79512accef7c73a43c4ab1f205151286ca74098fdc17b035e9b1dfc585f5158452ed03159f87706a06df55175cf9ed867f00861f2c9a41feb491b01613dc686ed74222354f988937b112c761ba9ec7cb190e89e1b1af2eb4477e719e5e94abbdd9cdd8a0682dcb2826758a0baefa2b9705b9692e2c07a65e110f1f0d20f08507efc9c57311bd47d260290275145b9447e7ad0afe5e7ddeb793d9489308b1221f01fc39c419dd2ed3b07ef6227c9b88a3c41b76d30f67516dfb6faef686d6980df4244f7688e3f4b5699fcc68c8dd15,
  0x2acb3f7e66ad17f016501a17a27510d07899b3e1429fc5b82b3f573670bcdc449f8746d308961a76c458f5ffe98965938f3e107699634099cddb1677e72a0bc68eb3e74141d4d02e6a2a97e5c530bdff15a80f001c932730f3991e2708fa66aa53b20281f63f0618b558e583589d2483290955e85624e1801528e8bd4521e4a85a3983a54e9514a183127fbdc092f9fd373ff6f394f2a26298067b8f8073d6de1ab7dd47953b1d5a7fa959646379dc5e6559cf30fe5facfd4f785c414d06d403161baaccec8a8372ba45d83984d71b2f51aeb8cd51e6fbeb9f5a623923f8d0c2da310fb1c4db1ae6cbc9d144317aebf63d50957d,
  0xd6c86bc4305d96dac3c589ba4d278e8ca881a6b0bfd8dca4896eeb546fca695fed250606f40e457b7cb1f462fe100094d5ae29b04a603d50acf0dd3f19149802721f9ed78dee31206807196434942a1cb9dd93666b6b051afa5360414e6df8d1968a8c09c34a1a08ebb70ba118df7f6a1750bcb9e4a5a7bb1ed076842d539dd152076cd9477d59551fc103eb1844cf78199029c85269c2dee888fba5f473602114bcf5aa53c4a305202e66592e596726b9d2190b328ebb51ce9c296446e59bdcc03d09ec46815d5f912155808f0cdb5cae2c32d1cbe34fb21637fe7d66319d1cdc292b46f1bf0c60a16812a5b0c824232d6ae7,
  0x4b82f5f9c4beabc45584f7ded7da180ea770f4022ecfeb53ca94f5a05d3766dddd366887b58b2b30d64dc9d3dfc6971c373d631dd412f295172afa45239080f2dfe307bf7acad03880515f68dfd29e9120cb45c219dae1c7bd9648fb0542590b8c20281212bea17026251a93d3cea26aeb64d5e33c18f9a23b5386beda2a8f76c018750a2f75a32b239971f3f2e752fa33f5ff31dcc42e46c13fdcd4ef1db27721bc0617255561248436f404d7bc4a5ee8e902044c1c26589f1f0d2a193daa8c464d1b0cb75e95e45cef772df38ecb42e83c7d0d781c8307b2d9ed5ea64487d8b082434add72b4fde2a689d74c064bdd713ed55,
  0xc83a4aa2f4c79caf1924556515b4d10e0ffed958790d15cceae9263850e11ead085f2180a7cece2703f16991ac1a93156f894de8ba9b6210c02535780176d8d7cfaa789e900d1a8c36b411427bd862fa8621eadd9349eeec42729a5a33d1da80de9d58c567951d4e497a71b3118d79c18208be72881cb00175f1009564f122b7db212b79f07467a5e225bb65b05a590c3d61397d27dc970bdbd07dccb1bca8987b0022d3eb06c54bddc69aed0664da4fcd2336e624bad5a05d838869a58f4a1c090f5d6c08c111b8d5d5fe122d795f73b9c223e8a486af70e3673a5e2ef060cabaa91c5cfd9b7c5cfb15db9d224bb829da72d,
  0x5f7be286b44d1864f2d689ae956362c5d60073b64d1a7f8496638264242476a339b1ca975f32377cb77067abc5d8bd727257d12193006f18f7e1a4c348408278fa67526942d609dd35b6bb6e273fb35bc502d17f5988500d1b6aeed2fa2d0626336074da2c9cacc0912357b2a43347d58fb63cd2be74abe66fb12c0d29a720990262dc877190f047940c14c9d72fe4e1ad1d5028f0f5359a9554225c77d8963836ab04a9202ef897e6ff3710fb26a710375aec9cd07e17f43a9b2edddb989d97fe61dd39d5ad9c5ee684b5ffda4ad759124b2c97f74f0da6cb3d28e5ad5a3d7ab1856585df541c3eb10e6f1d7f58f2e0e3ccb,
  0x6169381ebc23338689e7b6ca8144ae9dd487979ffb2d51590bb0783fc34ee079fe34fe854057d2d6a3ce0cf71f68d4d77346a34178a279e8c9a7f9a9481bf113f57fbceb3d0e90fe2451b5706e59dacd6ee781cd05162422ad910bf4e86e0d42b537f6db0011b95077560c44bc98f028dacaee58ef138e477b4ce076c59e06da129aa2b4c8da7728e309c5636c2679a9c8bf0b5e1f912f27b84a67c16c6f1021d52b0d8cb97a92508eb65b52f10edffd306c1198da9bb805162130079aab15729f4477db78b4302e550686358836e6b4d1cf91c4eef25d6b49f5a1ef802b918ebdf77c3a90939a93a4f048164292af31d3d,
  0x7d34e40b974c331b67bde2e9eed63fdee874c618f79ba3b9cc81cae85ab93c511d5825fffb66204eb7bd365d82dfb06609a0805deb2162bb1a69e51a75e4ca61c139430435162899172ed1e8a27aa503b0e756654d8d819962c68cc882e8d15992d3a026153ec1a753c5dcca6e9157f8d6a81a3c9d9ed6924c8edbe1c1a8c4bfe7bf22fb4e58b50929b459b7596272edf44c6431cbb6d4ed45b059aae2478f2f1e660478daa689f67d4d1257b0a8e832848cd819bd9daeced64ecd59824e01327de92c229b54b3f1e3d87b4d39d3dd330ff8d8bc4374f5f91325735cdce2e1979241f7ba104360c11d24cdfff3733387df,
  0x1d5bceb949231f685a00321bccb7ef03844a24a287be119fa38291ceb65f7e151b4faae337422a3f8a6b3bbf4df7b3e66e62889f8f34e3827e6f30d68bce46c40d16a3d06752fc31be3d60202e6dd3c185051142b80f54753dec201c22a9c5829daed48e5f21368af677cda1868be26b94e4c68f5710c9ef7a8fd73fa8fe217bc1a1e6b085329b7170980f1383659c378778de09eb386710379ad182f86d0e4f6d8046f9eaf9847b3c2146c6a7de4d21587a8c7570c25237b0a39f0332344558e8f6971c7a0f04be7e0fa3ab573991fb04b7e8c6278446d4de9979433ad375df74750dcae169300c81d4bbf42c061de7,
  0x1c5f34344f367a15e21698cdbb428a037e8ee55c287c8ceb032fb59418bc247c70bc9c647770339ca17664351ddabbac12554a13b7934e7d6cdaa89ec2e1a4bd21d5485eab9fbfc25dea49b45af2656bcd8be48b2a9e95027cf35b980311d43177703bed6179aab5d73bce41d1258f5e74e8846b304ef89d0f8b5ea3b74fc35236d8e306c8bf1a152c759657af39e62680537ddb49d88269e155d929cd7a9ae3b15662fb43d8185365028c8264780e97f6c762b158b77c2e4154d20a4e6c89a2b74ab235a276eac04e2a3ed63c202c01739f44ac020ce0df1e2173b166080f07b08829670b12c15b94bc6f53b2563655,
  0x497f9ab565e4b75e12fefbc66879a16b6fd4e7aea7f76b8129ad289b75a6a84f3dc45b69e449d025ae8499403df92a77ea5c4d2c9841edddae2e5b486dcc5f32a2eade00ba89179a9e697e801be24dfe9087c4161591a4170352698e6d96fd878a3ab0336b4a9c3385f8836172f0492eb8361f427134c9257ecc4c3aace2a12f5fc349de1d46f7acd7babc2888f8bad99ac630a622c7af518bff4755ddb5e72161a4a6ea5ef27cd31c7e8f5faa3a94b1381a9205a3ad3320529523dff20f2c35a9b1367704adfd3b69a06397371d39156079dbc9fbff1c615e902f4599f22ffb5172facab86ed488f5531f108d9,
  0x4e560190160c2e9a9dc561349c53c80ce1df483e67a3d54c21605ab1a5eef6122de90e231a25860cd37664799a70a6c4ca3656785ca4de4e96bd2eb842549bd64448d0236e20b7641dd3aae0599f0a62b0169aaa492848a64a28b18b04c517c62f99b22885ccb31631f03c25c3c2b00e47fee86ebebef7fae38a8bbea10598a0df020382bbdb581f5ce02662c71baf81a6da144090dc49717735dd48084ba6b38d57b8f722732f5dbd311a6dcf7ef4c41afde0a92225c2b68a3d6aa5353b46b6b4d2a8037bdae304b22e376af97994b62a62186a3b889a59bc460f484cbefabf44670a9e4b0b16ef099aee42a1b,
  0x3ad2f94cc67106c569cb86b50f020ff60d41d71961ab0a72fb26a2c4728e928a042b6278e31bbf69043fd38835ae1be4044e61b0590f1814d3d3acb2fba64b31ca1cdcbcb95a99f890f599096ce3fad97149673ef84a4a2abd98604098e611682bd0d6657ffafe22a1fbcf1dd35c5ea7c338c7f389084d62470f6b3eec5a50f9292f654d66c37e44efa2f4cee2762952efbf466126c3130134c693258d9c608b54e32c96d34f59768ddb0029147ccbfcf356d50b787be618f23ba39701ece6cc86c204889a7eb82dfb11d7f43cdd0367fa4d2ed53c48bce36e5dd0ed08f116b5464fd744417b6051d556bac867,
  0xdedd0c46212bc8150393d797588f20f4fa43cbb7696361cb35d878ee25fcf08f95241016204a79d7560fba03aeacddb4f5466f1e006b0de51b03ea192b8dab1fcc996737dcf55c7b17a247878f2bd29e23d0403909c39b9f605a97de5849e8d9ab19a7f2983d1623b9f92a94b6eb6aa97d9e3dbc49278bbebeb1aee6c46133fd78a6680a1396614bd759230253bc82e2370067760c7825facf2b95a11f62c9b2ab1a101c7ff4b2a5196e8754fbb8ced72ff75d8c325a7eac3f7793f83e6eb7f8305c7908af58ab70452b171dd5e219fdc43c48b4a29d64b2b79ad3c78b799e0a8c0973b96d28c13d06d96fb,
  0x166b117d29683ffbf0bb641eb573f886fc67c502b4ffad108d648ae52db48b3047f1e9035de0e9a7895b0269286d73fe8dde6391d7325bd0398e1fef09c6ab0e853756d716b9e75b12cee4429771e11d4d2851419469a1518f5f5c20980511b54eb16ff13505b9f1b4ac0e9ab5caffa1c58042bac22f0d342c9b808541d54afe3cc08df1469222ed99e263d394b11e0d5319a9b2bc9da4de8b743d82fbaea4ee1adaba922be55c02c59721d12d6568781cb4ab77334c5660486c5dafc6a8edf91cc10427efd79bb955550a1491eba19cb51417e9390d3ced29ff91afc74bbe7d8e609e9fbc63925750c23f,
  0x3b9d95bfef1891cf9466c3beeb947aa2d80878d1fc8d8ab806adcf6df30748795bfad76d57703ec760e2a545819cbb30fded1cc5433f7d0cf2fa7d9fd5972d3d8ba771af4bce82ddc0ae3e871dd452cd3f9221438980bac8bfbaa2754d99e1770051deeddd597b9673c931109b8f5efe7aa9f918057ef0c763edf717a783c4e7fd86a45593a79b042e6eed4233d89dbf5b8274a8203d12bd0448b74fa4991ca3fdaf4fcdda59023e9cb5084cad7642c9147c4a78fd6815055c1ac661607fc4058c82b606b2ad01c429481817d285d6668f5325b505821d7877c4e2715e4bfdb39bb2281e6d816efecd,
  0x159c644a1de253972b98a81aa99c923ffc327d7d937e66052f85927ae866780e9a123dc5012511370babb0f998c995fc6ac6bef0ba492668973482fdb5e75a2e67c0b82ce0ba2a90b03a225d8eecacdffe00aac2a0b9197599a0bb0439841d83d4717280658fd9f6a7817ace09a4b7d168e75fe32271b68c8800e12070b369379d29fd5071bdebbcd0bd8dbb3d77a36307ae7ddfac5f9958c59d82f9a60510d7620015746efcd0a9e4767fd23badc38792cb7dab7fe8c8a6b9d93ea52f829bfa60a6971627ee66c3063b467ceea62ad41d0dade8bf5fb020510b607ba98e664f83612069a410f00475,
  0x21e43614fa220b38b08c808db744d17b48711498e83751989b23c1bc094d9a155ea5ee98fcf8a2c241487a312ba4ea5edc4747ce234fb8497912cfa695576a7adbd1605410bbd2f47e2bf2c1bbf174dacbe6c104192849ac94c1180d04423cbdc20a0aafecafc8e4d69fdd9f1a6326a196d74776caa5e52ba9980944b2559deb3834ecb950bbda1c6e7a98d306d4a95c7d6a8e59eb4329accb572d36dea3026866852b3d493b408f0c4a07ef600cb5d69260d29c627747faf91937f7196d1673a32f7f57fbcde61aa51a123d55bba0c33c34a7eadf3505ce547c6c7cf03ad6d7db36f3acbd934f,
  0x7068e8a6bc31abf37d3b8e420cdca905b47498a826d8628b0635089928c2f6174a3bb31e68f9e46a6c46e3ab48821581a05ebcd12ba588c08b684d8f74d19f615f73bb09442b18c2882eec61abf73561b8226752e1fd145f9d018dcf3650daea61d6232c539bc0515df2e500663298769893f94a97e6a89eabc3dd72b5794d325e11a04967fe986d0e8b3bf190886d9c73d3bc7e059ed798d85fbfa3f428ffb876e78a3f07803439f988a2ebad097b9f66aafd35806fd088a00ed8cf574a61fb1bf610bee045b4d7e35ac93fd5d9c48286132200af736d34398923eb4967a112a77e338f48d,
  0x905efa082589f43e7d248dc5e12010552c03518c4489c9b260fcf979abb73b14b0974673d743fcd75ac41ead16f1f9df81ab5b09c72ca49c88a70cbcb8d7614cd3090aefc0eeb5ff507ea2f55a4425d9278ca726b17bc45908adaecb165cfb7c25b048bf07e0a008ba0e2d3ad39df1d0ac17280a2df400b2ed5b3a0f045189714c5cc8f8d512281deaa23bfcd86be116bb71cb5430f94324aec92c29214dd21a25b1630176ccaff367fb933cb9f0a200efe1746ad05bbb172724635991ad0f14e0d83334ccb8cf6c72bfb32bc70d02ad34f0fdc7f640b1d1b4aa6d64dc0d67b3040f48b3]
private noncomputable def lp (k : Nat × Nat × Nat) :=
 (2^k.1 * (5^(k.2.1 / 2))^2 * 5^(k.2.1 % 2) * 11^k.2.2 : Int)
private noncomputable def leading := evr (List.zipWith (fun z k => z * lp k) leadCore leadContent)


/- Binary row elimination for the untrusted generator. The modulus, the
pivot permutation and the shifts are only search parameters. They do
not occur in the correctness argument below. -/

/- Use the invariant row, then the 28 derivative rows. The last row
is dependent. We seek the relation whose multipliers on the derivative
rows (with the zeroth row also scaled by 2¹⁸) are
  qⱼ(x) (x L)^(27-j).
The last multiplier is given, and can be used to recover the other 27.
Each packed row stores lower factors, the inverse odd part of its pivot,
and normalized upper factors. Elimination is split into two blocks. -/
private noncomputable def gBits : Nat := 1486080
private noncomputable def gBound : Nat := 1 <<< gBits
private noncomputable def gMask := gBound-1
private noncomputable def gTrim (n : Int) : Nat :=
 if n < 0 then (gBound - (n.natAbs &&& gMask)) &&& gMask else n.toNat &&& gMask
private noncomputable def inv2 (a : Nat) : Nat → Nat
 | 0 => 1
 | k+1 =>
     let x := inv2 a k
     let m := 1 <<< min gBits (1 <<< (k+1))
     (x * (m + 2 - (((a &&& (m-1))*x) &&& (m-1)))) &&& (m-1)
private noncomputable def pivs : List Nat := [5, 0, 2, 12, 8, 4, 9, 6, 10, 14, 18, 11, 21, 16, 15, 19, 20, 23, 24, 26, 28, 27, 29, 30, 32, 33, 34, 36]
private noncomputable def gEx : List Nat := [4, 18, 3479, 6940, 6948, 10408, 10417, 13876, 13885, 17344, 17354, 17362, 17372, 20828, 20838, 20846, 24303, 24316, 27775, 27786, 27797, 31256, 31268, 34725, 38185, 38207, 41665, 48583]
private noncomputable def getG (row i : Nat) := (row >>> (gBits*i)) &&& gMask
private noncomputable def splitG : Nat → Nat → List Nat
 | 0, t => [t]
 | k+1, t =>
    let s := gBits*(1 <<< k)
    splitG k (t &&& ((1 <<< s)-1)) ++ splitG k (t >>> s)
private noncomputable def joinG (v : List Nat) : Nat :=
 ((((v.getD 0 0 + ((v.getD 1 0 + (v.getD 2 0 <<< (gBits*1))) <<< (gBits*1))) + (((v.getD 3 0 + (v.getD 4 0 <<< (gBits*1))) + ((v.getD 5 0 + (v.getD 6 0 <<< (gBits*1))) <<< (gBits*2))) <<< (gBits*3))) + (((v.getD 7 0 + ((v.getD 8 0 + (v.getD 9 0 <<< (gBits*1))) <<< (gBits*1))) + (((v.getD 10 0 + (v.getD 11 0 <<< (gBits*1))) + ((v.getD 12 0 + (v.getD 13 0 <<< (gBits*1))) <<< (gBits*2))) <<< (gBits*3))) <<< (gBits*7))) + ((((v.getD 14 0 + ((v.getD 15 0 + (v.getD 16 0 <<< (gBits*1))) <<< (gBits*1))) + (((v.getD 17 0 + (v.getD 18 0 <<< (gBits*1))) + ((v.getD 19 0 + (v.getD 20 0 <<< (gBits*1))) <<< (gBits*2))) <<< (gBits*3))) + (((v.getD 21 0 + ((v.getD 22 0 + (v.getD 23 0 <<< (gBits*1))) <<< (gBits*1))) + (((v.getD 24 0 + (v.getD 25 0 <<< (gBits*1))) + ((v.getD 26 0 + (v.getD 27 0 <<< (gBits*1))) <<< (gBits*2))) <<< (gBits*3))) <<< (gBits*7))) <<< (gBits*14)))
private noncomputable def elimG : List (List Nat) → List Nat → List Nat
 | [], r => r
 | p::ps, h::t =>
   h :: elimG ps (List.zipWith (fun x y => (x + gBound - ((h*y) &&& gMask)) &&& gMask) t p)
 | _, [] => []
private noncomputable def baseG (rows : List Nat) (k : Nat) : List (List Nat) :=
 (List.range rows.length).map fun i => ((splitG 5 (rows.getD i 0)).take 28).drop (i+k+1)
private noncomputable def partialG (rows r : List Nat) : Nat := joinG (elimG (baseG rows 0) r)
private noncomputable def reduceG (rows r : List Nat) (m : Nat) : Nat :=
 let z := r.take m ++ elimG (baseG rows m) (r.drop m)
 let k := rows.length + m
 if k = 28 then joinG z else
   let s := gEx.getD k 0
   let d := inv2 ((z.getD k 0) >>> s) 21
   joinG (z.take k ++ (d :: ((z.drop (k+1)).map fun a => ((a >>> s) * d) &&& gMask)))
private noncomputable def gW (j w : Nat) :=
 pivs.map fun i =>
   let z := (wval j w i : Int) - (biasW j : Int)
   gTrim (if j=0 then (262144:Int) * z else z)
private noncomputable def uv0 : List Int := [0, 225280, 0, -140800, 70400, -13200, 880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def uv1 : List Int := [2048, -10240, 38400, -20480, 5600, -768, 42, -7680, 47360, -32960, 8040, -662, -1280, 7680, -7200, 2240, -225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def gR := pivs.map fun i => gTrim (uv0.getD i 0 + xval * uv1.getD i 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g0 : {n : Nat // reduceG [] gR 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g1 : {n : Nat // reduceG [g0.val] (gW 0 w0) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g2 : {n : Nat // reduceG [g0.val,g1.val] (gW 1 r1.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g3 : {n : Nat // reduceG [g0.val,g1.val,g2.val] (gW 2 r2.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g4 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val] (gW 3 r3.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g5 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val] (gW 4 r4.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g6 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val] (gW 5 r5.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g7 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val] (gW 6 r6.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g8 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val] (gW 7 r7.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g9 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val] (gW 8 r8.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g10 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val] (gW 9 r9.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g11 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val] (gW 10 r10.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g12 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val] (gW 11 r11.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g13 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val] (gW 12 r12.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g14 : {n : Nat // reduceG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 13 r13.val) 0 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e15 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 14 r14.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g15 : {n : Nat // reduceG [g14.val] ((splitG 5 e15.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e16 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 15 r15.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g16 : {n : Nat // reduceG [g14.val,g15.val] ((splitG 5 e16.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e17 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 16 r16.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g17 : {n : Nat // reduceG [g14.val,g15.val,g16.val] ((splitG 5 e17.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e18 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 17 r17.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g18 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val] ((splitG 5 e18.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e19 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 18 r18.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g19 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val] ((splitG 5 e19.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e20 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 19 r19.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g20 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val] ((splitG 5 e20.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e21 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 20 r20.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g21 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val] ((splitG 5 e21.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e22 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 21 r21.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g22 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val] ((splitG 5 e22.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e23 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 22 r22.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g23 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val,g22.val] ((splitG 5 e23.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e24 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 23 r23.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g24 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val,g22.val,g23.val] ((splitG 5 e24.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e25 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 24 r24.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g25 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val,g22.val,g23.val,g24.val] ((splitG 5 e25.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e26 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 25 r25.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g26 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val,g22.val,g23.val,g24.val,g25.val] ((splitG 5 e26.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e27 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 26 r26.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g27 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val,g22.val,g23.val,g24.val,g25.val,g26.val] ((splitG 5 e27.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def e28 : {n : Nat // partialG [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val] (gW 27 r27.val) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def g28 : {n : Nat // reduceG [g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val,g22.val,g23.val,g24.val,g25.val,g26.val,g27.val] ((splitG 5 e28.val).take 28) 14 = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf

private noncomputable def gRows := [g0.val,g1.val,g2.val,g3.val,g4.val,g5.val,g6.val,g7.val,g8.val,g9.val,g10.val,g11.val,g12.val,g13.val,g14.val,g15.val,g16.val,g17.val,g18.val,g19.val,g20.val,g21.val,g22.val,g23.val,g24.val,g25.val,g26.val,g27.val,g28.val]
private noncomputable def gTable : List (List Nat) := gRows.map (splitG 5)
private noncomputable def backG (ofs : Nat) (a : List Nat) : Nat → List Nat
 | 0 => a
 | k+1 =>
   let ps := backG ofs a k
   let i := 27-ofs-k
   let xs := (gTable.drop (i+1)).map (fun r => r.getD i 0)
   let r := (List.zipWith (fun a b => a*b) ps xs).sum &&& gMask
   let d := (gTable.getD i []).getD i 0
   ((((gBound-r) >>> (gEx.getD i 0)) * d) &&& gMask) :: ps

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def gHalf : {n : Nat // joinG (backG 0 [gTrim leading] 13) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def gSolution : {n : Nat // joinG (backG 13 ((splitG 5 gHalf.val).take 14) 14) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf

private noncomputable def invFact := inv2 ((xval.toNat * (dW.toNat >>> 18)) >>> 3463) 21
private noncomputable def ifac : Nat → Nat
 | 0 => 1
 | k+1 => (invFact * ifac k) &&& gMask
private noncomputable def qraw (i : Nat) :=
 let j := 27-i
 let r := getG gSolution.val i
 ((r >>> (j*3463)) * ifac j) &&& ((1 <<< (3456*(383+i)))-1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def qValues : {n : Nat // joinG ((List.range 28).map qraw) = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf

private noncomputable def qpack (i : Nat) : Int :=
 let z := getG qValues.val i
 let d := 1 <<< (3456*(383+i))
 if 2*z < d then z else (z : Int)-d


private noncomputable def zD : ℤ := 68719476736 * (6*xval+55)^18

/- With the candidate operator fixed, work backwards from derivative
27 to derivative 0 to obtain multipliers on the differentiated moment
equations. These multipliers, too, are checked independently below. -/
private noncomputable def odeRhs (j : ℕ) (u v : List ℤ) (i : ℕ) : ℤ :=
  (if i=0 then 554400 * zD * xval^(27-j) * qpack j else 0) +
  220 * (mulA u).getD i 0 - 554400 * (j : ℤ) * u.getD i 0 +
  (2*(j : ℤ)+1) * xval * (mulB u).getD i 0 +
  ((j : ℤ)+1)^2 * xval * (mulB v).getD i 0

private noncomputable def vMask : Nat := (1 <<< 1486080)-1
private noncomputable def vBias : Nat := (vMask / (rad-1)) <<< 2700
private noncomputable def getV (w i : Nat) : Int := (((w >>> (1486080*i)) &&& vMask) : Nat) - (vBias : Int)
private noncomputable def valsV (w : Nat) := (List.range 37).map (getV w)
private noncomputable def vZero : Nat := vBias * (((1 <<< (1486080*37))-1) / vMask)
private noncomputable def stepV (j m n : Nat) : Nat :=
 let z := diagSolve ((List.range 37).map (odeRhs j (valsV m) (valsV n)))
 let cell (i : Nat) := (z.getD i 0 + (vBias : Int)).toNat
 (((((cell 0 + (cell 1 <<< (1486080*1))) + ((cell 2 + (cell 3 <<< (1486080*1))) <<< (1486080*2))) + (((cell 4 + (cell 5 <<< (1486080*1))) + ((cell 6 + ((cell 7 + (cell 8 <<< (1486080*1))) <<< (1486080*1))) <<< (1486080*2))) <<< (1486080*4))) + ((((cell 9 + (cell 10 <<< (1486080*1))) + ((cell 11 + (cell 12 <<< (1486080*1))) <<< (1486080*2))) + (((cell 13 + (cell 14 <<< (1486080*1))) + ((cell 15 + ((cell 16 + (cell 17 <<< (1486080*1))) <<< (1486080*1))) <<< (1486080*2))) <<< (1486080*4))) <<< (1486080*9))) + (((((cell 18 + (cell 19 <<< (1486080*1))) + ((cell 20 + (cell 21 <<< (1486080*1))) <<< (1486080*2))) + (((cell 22 + (cell 23 <<< (1486080*1))) + ((cell 24 + ((cell 25 + (cell 26 <<< (1486080*1))) <<< (1486080*1))) <<< (1486080*2))) <<< (1486080*4))) + ((((cell 27 + (cell 28 <<< (1486080*1))) + ((cell 29 + ((cell 30 + (cell 31 <<< (1486080*1))) <<< (1486080*1))) <<< (1486080*2))) + (((cell 32 + (cell 33 <<< (1486080*1))) + ((cell 34 + ((cell 35 + (cell 36 <<< (1486080*1))) <<< (1486080*1))) <<< (1486080*2))) <<< (1486080*5))) <<< (1486080*9))) <<< (1486080*18)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v26 : {n : Nat // stepV 27 vZero vZero = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v25 : {n : Nat // stepV 26 v26.val vZero = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v24 : {n : Nat // stepV 25 v25.val v26.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v23 : {n : Nat // stepV 24 v24.val v25.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v22 : {n : Nat // stepV 23 v23.val v24.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v21 : {n : Nat // stepV 22 v22.val v23.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v20 : {n : Nat // stepV 21 v21.val v22.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v19 : {n : Nat // stepV 20 v20.val v21.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v18 : {n : Nat // stepV 19 v19.val v20.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v17 : {n : Nat // stepV 18 v18.val v19.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v16 : {n : Nat // stepV 17 v17.val v18.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v15 : {n : Nat // stepV 16 v16.val v17.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v14 : {n : Nat // stepV 15 v15.val v16.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v13 : {n : Nat // stepV 14 v14.val v15.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v12 : {n : Nat // stepV 13 v13.val v14.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v11 : {n : Nat // stepV 12 v12.val v13.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v10 : {n : Nat // stepV 11 v11.val v12.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v9 : {n : Nat // stepV 10 v10.val v11.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v8 : {n : Nat // stepV 9 v9.val v10.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v7 : {n : Nat // stepV 8 v8.val v9.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v6 : {n : Nat // stepV 7 v7.val v8.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v5 : {n : Nat // stepV 6 v6.val v7.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v4 : {n : Nat // stepV 5 v5.val v6.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v3 : {n : Nat // stepV 4 v4.val v5.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v2 : {n : Nat // stepV 3 v3.val v4.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v1 : {n : Nat // stepV 2 v2.val v3.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private noncomputable def v0 : {n : Nat // stepV 1 v1.val v2.val = n} := by
 refine ⟨?v,?h⟩
 case h => conv => lhs; whnf
private noncomputable def zz (i : ℕ) := valsV ([v0.val,v1.val,v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,v12.val,v13.val,v14.val,v15.val,v16.val,v17.val,v18.val,v19.val,v20.val,v21.val,v22.val,v23.val,v24.val,v25.val,v26.val].getD i vZero)



/-!
## Part I. All-dimension face-centered cubic excursions and formal Hubbard-Stratonovich reduction
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4a69afa0e5d556d8de3bdac67426b2847429f541/proofs/oeis-a271670.lean#L949-L3743
/-- Unordered pairs of distinct coordinates in `Fin d`, represented by `p.1 < p.2`. -/
private abbrev CoordinatePairD (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- Allowed nearest-neighbor steps on the `d`-dimensional face-centered cubic lattice. -/
private abbrev StepD (d : ℕ) := CoordinatePairD d × Bool × Bool

/-- Displacement of a `d`-dimensional face-centered cubic step along coordinate `i`. -/
private noncomputable def stepVectorD (d : ℕ) (s : StepD d) (i : Fin d) : ℤ :=
  if i = s.1.val.1 then (if s.2.1 then 1 else -1)
  else if i = s.1.val.2 then (if s.2.2 then 1 else -1)
  else 0

/-- Number of `n`-step excursions returning to the origin on the `d`-dimensional f.c.c. lattice. -/
private noncomputable def excursions (d n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → StepD d //
    ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (w t) i = 0}

/-- Coordination number `2 d (d - 1)` of the `d`-dimensional face-centered cubic lattice. -/
private noncomputable def stepCount (d : ℕ) : ℕ := 2 * d * (d - 1)

/-- Formal return-probability (lattice Green) generating series `P_d(X)` over `ℚ`. -/
private noncomputable def greenSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (stepCount d : ℚ) ^ n

/-- Formal exponential generating series `F_d(t) = sum_n a_d(n) t^n / n!` over `ℚ`. -/
private noncomputable def egfSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (Nat.factorial n : ℚ)

/-- Number of times coordinate `i` occurs in a sequence `p` of `n` coordinate pairs. -/
private noncomputable def pairIncidence (d n : ℕ) (p : Fin n → CoordinatePairD d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun t : Fin n => i = (p t).val.1 ∨ i = (p t).val.2).card

/-- One-dimensional Laurent constant-term moment `[x^0] (x + x^{-1})^m`. -/
private noncomputable def centralMoment (m : ℕ) : ℚ :=
  if m % 2 = 0 then (Nat.choose m (m / 2) : ℚ) else 0

/-- Formal bivariate power series `sum_{a, b >= 0} f a b y^a t^b` over `ℚ`. -/
private abbrev BivSeries := ℕ → ℕ → ℚ

/-- Cauchy product of two formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivMul (f g : BivSeries) : BivSeries :=
  fun a b => ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
    f i j * g (a - i) (b - j)

/-- Multiplicative `d`-th power of a formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivPow (f : BivSeries) : ℕ → BivSeries
  | 0 => fun a b => if a = 0 ∧ b = 0 then 1 else 0
  | d + 1 => bivMul (bivPow f d) f

/-- Formal partial derivative with respect to `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivY (f : BivSeries) : BivSeries :=
  fun a b => ((a + 1 : ℕ) : ℚ) * f (a + 1) b

/-- Formal partial derivative with respect to `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivT (f : BivSeries) : BivSeries :=
  fun a b => ((b + 1 : ℕ) : ℚ) * f a (b + 1)

/-- Multiplication by `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulY (f : BivSeries) : BivSeries
  | 0, _ => 0
  | a' + 1, b => f a' b

/-- Multiplication by `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulT (f : BivSeries) : BivSeries
  | _, 0 => 0
  | a, b' + 1 => f a b'

/-- Backward-heat operator `(d/dt + (1/2) d^2/dy^2)` on `ℚ[[y, t]]`. -/
private noncomputable def bivHeat (f : BivSeries) : BivSeries :=
  fun a b => bivDerivT f a b + (1 / 2 : ℚ) * bivDerivY (bivDerivY f) a b

/-- One-dimensional Hubbard-Stratonovich factor `u(y, t) = [x^0] exp(y s - t s^2 / 2)`. -/
private noncomputable def uFactor : BivSeries :=
  fun a b => (-1 : ℚ) ^ b * centralMoment (a + 2 * b) /
    ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b)

/-- First `y`-derivative factor `v(y, t) = u_y(y, t)`. -/
private noncomputable def vFactor : BivSeries := bivDerivY uFactor

/-- Shifted second `y`-derivative factor `w(y, t) = u_{yy}(y, t) - 4 u(y, t)`. -/
private noncomputable def wFactor : BivSeries :=
  fun a b => bivDerivY vFactor a b - 4 * uFactor a b

/-- Standard Gaussian even moment `(2 k - 1)!! = (2 k)! / (2^k k!)`. -/
private noncomputable def gaussMoment : ℕ → ℚ
  | 0 => 1
  | k + 1 => (2 * (k : ℚ) + 1) * gaussMoment k

/-- Coefficient of `t^n` in the formal centered-variance-`t` Gaussian expectation `E_t[f]`. -/
private noncomputable def gaussExpect (f : BivSeries) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), gaussMoment k * f (2 * k) (n - k)

private lemma bool_sign_zero_card {α : Type*} [Fintype α] [DecidableEq α] :
    ((Fintype.card {σ : α → Bool //
      ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} : ℕ) : ℚ) =
      centralMoment (Fintype.card α) := by
  let m := Fintype.card α
  have hsum : ∀ σ : α → Bool,
      (∑ x : α, (if σ x then (1 : ℤ) else -1)) =
        2 * ((Finset.univ.filter fun x : α => σ x = true).card : ℤ) - (m : ℤ) := by
    intro σ
    let T := Finset.univ.filter fun x : α => σ x = true
    let F := Finset.univ.filter fun x : α => σ x = false
    have hsplit : (Finset.univ : Finset α) = T ∪ F := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, T, F]
      cases σ x <;> simp only [Bool.false_eq_true, or_true, Bool.true_eq_false, or_false]
    have hdisj : Disjoint T F :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hcard : (T.card : ℤ) + (F.card : ℤ) = (m : ℤ) := by
      have hm : m = T.card + F.card := by
        change (Finset.univ : Finset α).card = T.card + F.card
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast hm.symm
    have hT : ∑ x ∈ T, (if σ x then (1 : ℤ) else -1) = (T.card : ℤ) := by
      have : ∀ x ∈ T, (if σ x then (1 : ℤ) else -1) = 1 := fun x hx => by
        rw [(Finset.mem_filter.1 hx).2]; rfl
      rw [Finset.sum_congr rfl this]; simp only [Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    have hF : ∑ x ∈ F, (if σ x then (1 : ℤ) else -1) = -(F.card : ℤ) := by
      have : ∀ x ∈ F, (if σ x then (1 : ℤ) else -1) = -1 := fun x hx => by
        rw [(Finset.mem_filter.1 hx).2]; rfl
      rw [Finset.sum_congr rfl this]; simp only [Int.reduceNeg, Finset.sum_neg_distrib,
        Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    have htot : (∑ x : α, (if σ x then (1 : ℤ) else -1)) = (T.card : ℤ) - (F.card : ℤ) := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdisj, hT, hF]; ring1
    rw [htot]; change (T.card : ℤ) - (F.card : ℤ) = 2 * (T.card : ℤ) - (m : ℤ); omega
  change _ = centralMoment m
  by_cases he : m % 2 = 0
  · rw [centralMoment, if_pos he]
    refine congrArg Nat.cast ?_
    have hiff : ∀ σ : α → Bool,
        (∑ x : α, (if σ x then (1 : ℤ) else -1) = 0) ↔
          (Finset.univ.filter fun x : α => σ x = true).card = m / 2 := by
      intro σ; rw [hsum σ]; omega
    let e : {σ : α → Bool // ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} ≃
        {S : Finset α // S.card = m / 2} :=
      { toFun := fun σ => ⟨Finset.univ.filter fun x => σ.1 x = true, (hiff σ.1).1 σ.2⟩
        invFun := fun S => ⟨fun x => if x ∈ S.1 then true else false, (hiff _).2 (by
          have : (Finset.univ.filter fun x : α => (if x ∈ S.1 then true else false) = true) =
              S.1 := by ext x; simp only [Bool.if_false_right, Bool.and_true, decide_eq_true_eq,
                Finset.subset_univ, Finset.filter_mem_eq_of_subset]
          rw [this]; exact S.2)⟩
        left_inv := fun σ => Subtype.ext (funext fun x => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases σ.1 x <;> rfl)
        right_inv := fun S => Subtype.ext (by ext x; simp only [Bool.if_false_right, Bool.and_true,
          decide_eq_true_eq, Finset.subset_univ, Finset.filter_mem_eq_of_subset]) }
    rw [Fintype.card_congr e]
    have hps : Fintype.card {S : Finset α // S.card = m / 2} =
        ((Finset.univ : Finset α).powersetCard (m / 2)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, S.2⟩⟩
          invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.1 S.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hps, Finset.card_powersetCard]; rfl
  · rw [centralMoment, if_neg he]
    suffices h0 : Fintype.card {σ : α → Bool //
        ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} = 0 by simp only [Int.reduceNeg, h0,
          CharP.cast_eq_zero]
    refine Fintype.card_eq_zero_iff.2 ⟨fun σ => ?_⟩
    have h1 := σ.2; rw [hsum σ.1] at h1; omega

/-- Combinatorial constant-term expansion of `excursions d n` into one-dimensional moments. -/
private theorem excursions_eq_pair_moment_sum (d n : ℕ) :
    (excursions d n : ℚ) =
      ∑ p : Fin n → CoordinatePairD d,
        ∏ i : Fin d, centralMoment (pairIncidence d n p i) := by
  classical
  have hfib : excursions d n =
      ∑ p : Fin n → CoordinatePairD d,
        Fintype.card {s : Fin n → Bool × Bool //
          ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} := by
    unfold excursions
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun w => ⟨fun t => (w.1 t).1, ⟨fun t => (w.1 t).2, w.2⟩⟩
        invFun := fun ps => ⟨fun t => (ps.1 t, ps.2.1 t), ps.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hfib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let Inc (i : Fin d) := {t : Fin n // i = (p t).val.1 ∨ i = (p t).val.2}
  let bij : (Fin n → Bool × Bool) ≃ (∀ i : Fin d, Inc i → Bool) :=
    { toFun := fun s i x => if i = (p x.1).val.1 then (s x.1).1 else (s x.1).2
      invFun := fun f t =>
        (f (p t).val.1 ⟨t, Or.inl rfl⟩, f (p t).val.2 ⟨t, Or.inr rfl⟩)
      left_inv := fun s => funext fun t => by
        have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        simp only [↓reduceIte, hne, Prod.mk.eta]
      right_inv := fun f => funext fun i => funext fun x => by
        rcases x with ⟨t, h1 | h2⟩
        · cases h1; simp only [↓reduceIte]
        · cases h2
          have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
          simp only [hne, ↓reduceIte] }
  have hcond : ∀ s : Fin n → Bool × Bool,
      (∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0) ↔
        ∀ i : Fin d, ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) = 0 := by
    intro s
    refine forall_congr' fun i => ?_
    let S : Finset (Fin n) := Finset.univ.filter fun t => i = (p t).val.1 ∨ i = (p t).val.2
    have hs1 : ∑ t : Fin n, stepVectorD d (p t, s t) i =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, S] at ht
      simp only [stepVectorD, ht.1, ↓reduceIte, ht.2]
    have hs2 : ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      refine Finset.sum_bij (fun (x : Inc i) _ => x.1)
        (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, (Finset.mem_filter.1 ht).2⟩, Finset.mem_univ _, rfl⟩) ?_
      intro x _
      rcases x with ⟨t, h1 | h2⟩
      · simp only [Equiv.coe_fn_mk, h1, ↓reduceIte, Int.reduceNeg, stepVectorD, bij]
      · have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        subst h2; simp only [Equiv.coe_fn_mk, hne, ↓reduceIte, Int.reduceNeg, stepVectorD, bij]
    rw [hs1, hs2]
  have hcard : Fintype.card {s : Fin n → Bool × Bool //
      ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} =
      ∏ i : Fin d, Fintype.card {σ : Inc i → Bool //
        ∑ x : Inc i, (if σ x then (1 : ℤ) else -1) = 0} := by
    rw [← Fintype.card_pi]
    refine Fintype.card_congr
      { toFun := fun s i => ⟨bij s.1 i, (hcond s.1).1 s.2 i⟩
        invFun := fun g => ⟨bij.symm (fun i => (g i).1),
          (hcond _).2 fun i => by
            have he : bij (bij.symm (fun j => (g j).1)) i = (g i).1 :=
              congrFun (bij.apply_symm_apply (fun j => (g j).1)) i
            rw [he]; exact (g i).2⟩
        left_inv := fun s => Subtype.ext (bij.symm_apply_apply s.1)
        right_inv := fun g => funext fun i => Subtype.ext
          (congrFun (bij.apply_symm_apply (fun j => (g j).1)) i) }
  rw [hcard, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bool_sign_zero_card]
  exact congrArg centralMoment (Fintype.card_subtype _)

private lemma gaussMoment_formula (k : ℕ) :
    gaussMoment k * (Nat.factorial k : ℚ) * (2 : ℚ) ^ k =
      (Nat.factorial (2 * k) : ℚ) := by
  induction k with
  | zero => simp only [gaussMoment, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_zero]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring1
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, gaussMoment]
    push_cast
    calc (2 * (k : ℚ) + 1) * gaussMoment k * (((k : ℚ) + 1) * (Nat.factorial k : ℚ)) *
            ((2 : ℚ) ^ k * 2)
        = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
            (gaussMoment k * (Nat.factorial k : ℚ) * (2 : ℚ) ^ k) := by ring1
      _ = ((2 * (k : ℚ) + 1) + 1) * ((2 * (k : ℚ) + 1) * (Nat.factorial (2 * k) : ℚ)) := by
            rw [ih]; ring1

private lemma centralMoment_rec (m : ℕ) :
    ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) =
      4 * ((m + 1 : ℕ) : ℚ) * centralMoment m := by
  by_cases he : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have he1 : (2 * k) % 2 = 0 := by omega
    have he2 : (2 * k + 2) % 2 = 0 := by omega
    have hd1 : 2 * k / 2 = k := by omega
    have hd2 : (2 * k + 2) / 2 = k + 1 := by omega
    rw [centralMoment, if_pos he2, centralMoment, if_pos he1, hd1, hd2]
    have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        (2 * k + 2) * Nat.choose (2 * k + 1) k := by
      have h0 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      calc (k + 1) * Nat.choose (2 * k + 2) (k + 1)
          = Nat.choose (2 * k + 1 + 1) (k + 1) * (k + 1) := mul_comm _ _
        _ = (2 * k + 2) * Nat.choose (2 * k + 1) k := h0.symm
    have h2 : (k + 1) * Nat.choose (2 * k + 1) k =
        (2 * k + 1) * Nat.choose (2 * k) k := by
      have hA := Nat.add_one_mul_choose_eq (2 * k) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
        (Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + (k + 1) by omega)).symm
      calc (k + 1) * Nat.choose (2 * k + 1) k
          = Nat.choose (2 * k + 1) (k + 1) * (k + 1) := by rw [hsym, mul_comm]
        _ = (2 * k + 1) * Nat.choose (2 * k) k := hA.symm
    have hch : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h3 : (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
        calc (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1))
            = (2 * k + 2) * ((k + 1) * Nat.choose (2 * k + 1) k) := by rw [h1]; ring1
          _ = (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by rw [h2]; ring1
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3
    have hchQ : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ) =
        2 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by exact_mod_cast hch
    calc ((2 * k + 2 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ)
        = 2 * (((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ)) := by push_cast; ring1
      _ = 2 * (2 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by rw [hchQ]
      _ = 4 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by ring1
  · have h2 : (m + 2) % 2 ≠ 0 := by omega
    rw [centralMoment, if_neg h2, centralMoment, if_neg he]; ring1

private noncomputable def compFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter fun α => ∑ i, α i = N

private lemma mem_compFinset {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ compFinset d N ↔ ∑ i, α i = N := by
  simp only [compFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hs i
  have : α i ≤ N := by
    rw [← hs]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma compFinset_split (d N : ℕ) (F : (Fin (d + 1) → ℕ) → ℚ) :
    (∑ i ∈ Finset.range (N + 1), ∑ γ0 ∈ compFinset d i, F (Fin.snoc γ0 (N - i))) =
      ∑ γ ∈ compFinset (d + 1) N, F γ := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => Fin.snoc x.2 (N - x.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rcases Finset.mem_sigma.1 hx with ⟨hi, hγ⟩
    have hiN : x.1 ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hs : ∑ r, x.2 r = x.1 := mem_compFinset.1 hγ
    refine mem_compFinset.2 ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hs]; omega
  · intro x1 hx1 x2 hx2 heq
    have hγ : x1.2 = x2.2 := funext fun r => by
      simpa only [Fin.snoc_castSucc] using congrFun heq r.castSucc
    have hs1 : ∑ r, x1.2 r = x1.1 := mem_compFinset.1 (Finset.mem_sigma.1 hx1).2
    have hs2 : ∑ r, x2.2 r = x2.1 := mem_compFinset.1 (Finset.mem_sigma.1 hx2).2
    exact Sigma.ext (hs1.symm.trans ((congrArg _ hγ).trans hs2)) (heq_of_eq hγ)
  · intro γ hγ
    have hs : ∑ r, γ r = N := mem_compFinset.1 hγ
    let γ0 : Fin d → ℕ := fun r => γ r.castSucc
    let i : ℕ := ∑ r, γ0 r
    rw [Fin.sum_univ_castSucc] at hs
    change i + γ (Fin.last d) = N at hs
    have hlast : γ (Fin.last d) = N - i := by omega
    have hi1 : i < N + 1 := by omega
    refine ⟨⟨i, γ0⟩, Finset.mem_sigma.2
      ⟨Finset.mem_range.2 hi1, mem_compFinset.2 rfl⟩, ?_⟩
    ext r
    refine Fin.lastCases ?_ (fun r0 => by simp only [Fin.snoc_castSucc, γ0]) r
    simp only [Fin.snoc_last, hlast]

private lemma bivPow_uFactor (d a b : ℕ) :
    bivPow uFactor d a b =
      ((-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (Nat.factorial a : ℚ) * (Nat.factorial b : ℚ))) *
        ∑ α ∈ compFinset d a, ∑ β ∈ compFinset d b,
          (((Nat.factorial a : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial b : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            ∏ i, centralMoment (α i + 2 * β i) := by
  induction d generalizing a b with
  | zero =>
    simp only [bivPow]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hc0 : compFinset 0 0 = {fun i => Fin.elim0 i} := by
        ext α; simp only [Subsingleton.elim α (fun i => Fin.elim0 i), mem_compFinset,
          Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_singleton]
      simp only [and_self, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, ne_eq,
        one_ne_zero, not_false_eq_true, div_self, hc0, Finset.univ_eq_empty, Finset.prod_empty,
        Finset.sum_const, Finset.card_singleton, one_smul]
    · rw [if_neg hab]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun h => hab ⟨ha, h⟩
        have hcb : compFinset 0 b = ∅ := by
          ext β; simp only [mem_compFinset, Finset.univ_eq_empty, Finset.sum_empty, Ne.symm hb,
            Finset.notMem_empty]
        simp only [hcb, Finset.sum_empty, Finset.sum_const_zero, mul_zero]
      · have hca : compFinset 0 a = ∅ := by
          ext α; simp only [mem_compFinset, Finset.univ_eq_empty, Finset.sum_empty, Ne.symm ha,
            Finset.notMem_empty]
        simp only [hca, Finset.sum_empty, mul_zero]
  | succ d ih =>
    simp only [bivPow, bivMul]
    let K : ℚ := (-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (Nat.factorial a : ℚ) * (Nat.factorial b : ℚ))
    let term (i j : ℕ) (α0 β0 : Fin d → ℕ) : ℚ :=
      (((Nat.factorial a : ℚ) /
          ((∏ r, (Nat.factorial (α0 r) : ℚ)) * (Nat.factorial (a - i) : ℚ))) *
        ((Nat.factorial b : ℚ) /
          ((∏ r, (Nat.factorial (β0 r) : ℚ)) * (Nat.factorial (b - j) : ℚ)))) *
        ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
          centralMoment (a - i + 2 * (b - j)))
    have hterm : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
        bivPow uFactor d i j * uFactor (a - i) (b - j) =
          K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
      intro i hi j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [ih i j, uFactor]
      set Sij : ℚ := ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j,
        (((Nat.factorial i : ℚ) / ∏ r, (Nat.factorial (α0 r) : ℚ)) *
          ((Nat.factorial j : ℚ) / ∏ r, (Nat.factorial (β0 r) : ℚ))) *
          ∏ r, centralMoment (α0 r + 2 * β0 r)
      have hpow1 : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) = (-1 : ℚ) ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hjb]
      have hpow2 : (2 : ℚ) ^ j * (2 : ℚ) ^ (b - j) = (2 : ℚ) ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hjb]
      have hfi : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfa : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfb : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfai : (Nat.factorial (a - i) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfbj : (Nat.factorial (b - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2j : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num1)
      have h2bj : (2 : ℚ) ^ (b - j) ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hsc : ((-1 : ℚ) ^ j / ((2 : ℚ) ^ j * (Nat.factorial i : ℚ) * (Nat.factorial j : ℚ)) *
            Sij) *
          ((-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) /
            ((Nat.factorial (a - i) : ℚ) * (Nat.factorial (b - j) : ℚ) * (2 : ℚ) ^ (b - j))) =
          K * ((((Nat.factorial a : ℚ) /
                ((Nat.factorial i : ℚ) * (Nat.factorial (a - i) : ℚ))) *
              ((Nat.factorial b : ℚ) /
                ((Nat.factorial j : ℚ) * (Nat.factorial (b - j) : ℚ))) *
              centralMoment (a - i + 2 * (b - j))) * Sij) := by
        simp only [K]
        simp only [div_eq_mul_inv, mul_inv]
        trans (((Nat.factorial a : ℚ))⁻¹ * (Nat.factorial a : ℚ)) *
            (((Nat.factorial b : ℚ))⁻¹ * (Nat.factorial b : ℚ)) *
            ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) * Sij *
              ((2 : ℚ) ^ j)⁻¹ * ((2 : ℚ) ^ (b - j))⁻¹ *
              ((Nat.factorial i : ℚ))⁻¹ * ((Nat.factorial j : ℚ))⁻¹ *
              ((Nat.factorial (a - i) : ℚ))⁻¹ * ((Nat.factorial (b - j) : ℚ))⁻¹)
        · rw [inv_mul_cancel₀ hfa, inv_mul_cancel₀ hfb]; ring1
        · have hi2 : (2 : ℚ)⁻¹ ^ b = (2 : ℚ)⁻¹ ^ j * (2 : ℚ)⁻¹ ^ (b - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjb]
          simp only [inv_pow] at hi2 ⊢; rw [← hpow1, hi2]; ring1
      rw [hsc]
      congr 1
      simp only [Sij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α0 _ => Finset.sum_congr rfl fun β0 _ => ?_
      simp only [term, div_eq_mul_inv, mul_inv]
      have ei := inv_mul_cancel₀ hfi
      have ej := inv_mul_cancel₀ hfj
      calc ((Nat.factorial a : ℚ) * (((Nat.factorial i : ℚ))⁻¹ * ((Nat.factorial (a - i) : ℚ))⁻¹) *
            ((Nat.factorial b : ℚ) * (((Nat.factorial j : ℚ))⁻¹ *
              ((Nat.factorial (b - j) : ℚ))⁻¹)) *
            centralMoment (a - i + 2 * (b - j))) *
            (((Nat.factorial i : ℚ) * (∏ r, (Nat.factorial (α0 r) : ℚ))⁻¹ *
              ((Nat.factorial j : ℚ) * (∏ r, (Nat.factorial (β0 r) : ℚ))⁻¹)) *
              ∏ r, centralMoment (α0 r + 2 * β0 r))
          = (((Nat.factorial i : ℚ))⁻¹ * (Nat.factorial i : ℚ)) *
            (((Nat.factorial j : ℚ))⁻¹ * (Nat.factorial j : ℚ)) *
            (((Nat.factorial a : ℚ) * (((∏ r, (Nat.factorial (α0 r) : ℚ))⁻¹ *
              ((Nat.factorial (a - i) : ℚ))⁻¹)) *
              ((Nat.factorial b : ℚ) * (((∏ r, (Nat.factorial (β0 r) : ℚ))⁻¹ *
                ((Nat.factorial (b - j) : ℚ))⁻¹)))) *
              ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
                centralMoment (a - i + 2 * (b - j)))) := by ring1
        _ = _ := by rw [ei, ej]; ring1
    calc ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            bivPow uFactor d i j * uFactor (a - i) (b - j)
        = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
      _ = K * ∑ i ∈ Finset.range (a + 1), ∑ α0 ∈ compFinset d i,
            ∑ j ∈ Finset.range (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
          simp_rw [← Finset.mul_sum]
          exact congrArg (K * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
      _ = _ := by
          refine congrArg (K * ·) ?_
          have hin : ∀ (i : ℕ) (α0 : Fin d → ℕ),
              (∑ j ∈ Finset.range (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0) =
                ∑ β ∈ compFinset (d + 1) b,
                  (((Nat.factorial a : ℚ) /
                      ∏ r : Fin (d + 1),
                        (Nat.factorial (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r) : ℚ)) *
                    ((Nat.factorial b : ℚ) / ∏ r, (Nat.factorial (β r) : ℚ))) *
                    ∏ r : Fin (d + 1),
                      centralMoment (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r + 2 * β r) := by
            intro i α0
            rw [← compFinset_split d b]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β0 _ => ?_
            simp only [term, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          simp_rw [hin]
          exact compFinset_split d a fun (α : Fin (d + 1) → ℕ) =>
            ∑ β ∈ compFinset (d + 1) b,
              (((Nat.factorial a : ℚ) / ∏ r, (Nat.factorial (α r) : ℚ)) *
                ((Nat.factorial b : ℚ) / ∏ r, (Nat.factorial (β r) : ℚ))) *
                ∏ r, centralMoment (α r + 2 * β r)

private lemma multinomial_card_aux (d m : ℕ) (α : Fin d → ℕ) (hαm : ∑ i : Fin d, α i = m) :
    ((Finset.univ.filter fun f : Fin m → Fin d =>
      (fun i => (Finset.univ.filter fun t => f t = i).card) = α).card *
      ∏ i : Fin d, Nat.factorial (α i)) = Nat.factorial m := by
  induction d generalizing m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hαm
    cases hαm
    have hcard1 : (Finset.univ.filter fun f : Fin 0 → Fin 0 =>
        (fun i => (Finset.univ.filter fun t => f t = i).card) = α).card = 1 := by
      have : (Finset.univ.filter fun f : Fin 0 → Fin 0 =>
          (fun i => (Finset.univ.filter fun t => f t = i).card) = α) = Finset.univ := by
        ext f; simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
          Subsingleton.elim _ α, Finset.filter_true, Finset.univ_unique, Finset.mem_singleton]
      rw [this]; simp only [Finset.univ_unique, Finset.card_singleton]
    rw [hcard1]; simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.factorial_zero]
  | succ d ih =>
    let α0 : Fin d → ℕ := fun i => α i.castSucc
    let k : ℕ := α (Fin.last d)
    let m0 : ℕ := ∑ i : Fin d, α0 i
    have hmk : m0 + k = m := by rw [Fin.sum_univ_castSucc] at hαm; exact hαm
    have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)
    have hsub : m - k = m0 := by omega
    rw [hsub] at hchoose
    let G0 := Finset.univ.filter fun g : Fin m0 → Fin d =>
      (fun i => (Finset.univ.filter fun t => g t = i).card) = α0
    let F1 := Finset.univ.filter fun f : Fin m → Fin (d + 1) =>
      (fun i => (Finset.univ.filter fun t => f t = i).card) = α
    have hbij : F1.card = ((Finset.univ : Finset (Fin m)).powersetCard k).card * G0.card := by
      rw [← Finset.card_product]
      have hcomp : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Fintype.card {t : Fin m // t ∉ T} = m0 := by
        intro T hT
        have hc : T.card = k := (Finset.mem_powersetCard.1 hT).2
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hc]; omega
      let eT : ∀ T : Finset (Fin m), T ∈ (Finset.univ : Finset (Fin m)).powersetCard k →
          ({t : Fin m // t ∉ T} ≃ Fin m0) :=
        fun T hT => Fintype.equivFinOfCardEq (hcomp T hT)
      symm
      refine Finset.card_bij
        (fun (p : Finset (Fin m) × (Fin m0 → Fin d)) hp =>
          fun t => if ht : t ∈ p.1 then Fin.last d
            else (p.2 (eT p.1 (Finset.mem_product.1 hp).1 ⟨t, ht⟩)).castSucc)
        ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hT, hg⟩
        have hTc : p.1.card = k := (Finset.mem_powersetCard.1 hT).2
        have hgα := (Finset.mem_filter.1 hg).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i => ?_⟩
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · have heqT : (Finset.univ.filter fun t : Fin m =>
              (if ht : t ∈ p.1 then Fin.last d
                else (p.2 (eT p.1 hT ⟨t, ht⟩)).castSucc) = Fin.last d) = p.1 := by
            ext t
            by_cases ht : t ∈ p.1
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not,
              Finset.subset_univ, Finset.filter_mem_eq_of_subset, ht]
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not,
              Finset.subset_univ, Finset.filter_mem_eq_of_subset, ht]
          rw [heqT, hTc]
        · change _ = α0 i0; rw [← congrFun hgα i0]
          refine Finset.card_bij
            (fun (t : Fin m) ht =>
              eT p.1 hT ⟨t, fun hmem => by
                have h := (Finset.mem_filter.1 ht).2
                simp only [dif_pos hmem] at h
                exact Fin.castSucc_ne_last i0 h.symm⟩)
            ?_ (fun t1 _ t2 _ he => congrArg Subtype.val ((eT p.1 hT).injective he)) ?_
          · intro t ht
            have h := (Finset.mem_filter.1 ht).2
            have hnot : t ∉ p.1 := fun hmem => by
              simp only [dif_pos hmem] at h
              exact Fin.castSucc_ne_last i0 h.symm
            simp only [dif_neg hnot, Fin.castSucc_inj] at h
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
          · intro u hu
            let tv := (eT p.1 hT).symm u
            refine ⟨tv.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              (eT p.1 hT).apply_symm_apply u⟩
            simp only [dif_neg tv.2, Fin.castSucc_inj, Subtype.coe_eta, tv,
              Equiv.apply_symm_apply]
            exact (Finset.mem_filter.1 hu).2
      · intro p1 hp1 p2 _ heq
        rcases p1 with ⟨T1, g1⟩
        rcases p2 with ⟨T2, g2⟩
        have hT1 := (Finset.mem_product.1 hp1).1
        have hTeq : T1 = T2 := by
          ext t
          have ht := congrFun heq t
          by_cases h1 : t ∈ T1 <;> by_cases h2 : t ∈ T2
          · simp only [h1, h2]
          · simp only [dif_pos h1, dif_neg h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht.symm)
          · simp only [dif_neg h1, dif_pos h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht)
          · simp only [h1, h2]
        cases hTeq
        refine Prod.ext rfl (funext fun u => ?_)
        let tv := (eT T1 hT1).symm u
        have ht := congrFun heq tv.1
        simp only [dif_neg tv.2, Fin.castSucc_inj] at ht
        have hev : eT T1 hT1 tv = u := (eT T1 hT1).apply_symm_apply u
        rwa [hev] at ht
      · intro f hf
        have hfα := (Finset.mem_filter.1 hf).2
        let T : Finset (Fin m) := Finset.univ.filter fun t => f t = Fin.last d
        have hT : T ∈ (Finset.univ : Finset (Fin m)).powersetCard k :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, congrFun hfα (Fin.last d)⟩
        let g : Fin m0 → Fin d := fun u =>
          let tv := (eT T hT).symm u
          (f tv.1).castPred (by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, T] using tv.2)
        have hg : g ∈ G0 := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i0 => ?_⟩
          have hfi0 : (Finset.univ.filter fun t : Fin m => f t = i0.castSucc).card =
              α0 i0 := congrFun hfα i0.castSucc
          rw [← hfi0]
          refine Finset.card_bij (fun u _ => ((eT T hT).symm u).1) ?_
            (fun u1 _ u2 _ h => (eT T hT).symm.injective (Subtype.ext h)) ?_
          · intro u hu
            have hgu : g u = i0 := (Finset.mem_filter.1 hu).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← hgu]; exact Fin.castSucc_castPred (f ((eT T hT).symm u).1)
              (fun h => ((eT T hT).symm u).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
          · intro t ht
            have hft : f t = i0.castSucc := (Finset.mem_filter.1 ht).2
            have hnot : t ∉ T := by simp only [Finset.mem_filter, Finset.mem_univ, hft,
              Fin.castSucc_ne_last, and_false, not_false_eq_true, T]
            refine ⟨eT T hT ⟨t, hnot⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              by simp only [Equiv.symm_apply_apply]⟩
            apply Fin.castSucc_injective d
            simp only [g, Equiv.symm_apply_apply, Fin.castSucc_castPred, hft]
        refine ⟨(T, g), Finset.mem_product.2 ⟨hT, hg⟩, funext fun t => ?_⟩
        by_cases ht : t ∈ T
        · simp only [dif_pos ht]; exact ((Finset.mem_filter.1 ht).2).symm
        · simp only [dif_neg ht, g, Equiv.symm_apply_apply, Fin.castSucc_castPred]
    change F1.card * ∏ i : Fin (d + 1), Nat.factorial (α i) = Nat.factorial m
    rw [hbij, Finset.card_powersetCard, Finset.card_fin, Fin.prod_univ_castSucc]
    have hih : G0.card * ∏ i : Fin d, Nat.factorial (α0 i) = Nat.factorial m0 := ih m0 α0 rfl
    calc Nat.choose m k * G0.card *
          ((∏ i : Fin d, Nat.factorial (α0 i)) * Nat.factorial k)
        = Nat.choose m k * Nat.factorial k *
            (G0.card * ∏ i : Fin d, Nat.factorial (α0 i)) := by ring1
      _ = Nat.choose m k * Nat.factorial k * Nat.factorial m0 := by rw [hih]
      _ = Nat.choose m k * Nat.factorial m0 * Nat.factorial k := by ring1
      _ = Nat.factorial m := by rw [← hchoose]; ring1

private lemma multinomial_sum_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) (x : Fin d → R) :
    (∑ i : Fin d, x i) ^ m =
      ∑ α ∈ compFinset d m,
        algebraMap ℚ R ((Nat.factorial m : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
          ∏ i, x i ^ α i := by
  rw [Fintype.sum_pow]
  let deg (f : Fin m → Fin d) (i : Fin d) : ℕ := (Finset.univ.filter fun t => f t = i).card
  have hprod : ∀ f : Fin m → Fin d, ∏ t : Fin m, x (f t) = ∏ i : Fin d, x i ^ deg f i := by
    intro f
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ t ∈ Finset.univ.filter (fun t : Fin m => f t = i), x (f t) = x i :=
      fun t ht => congrArg x (Finset.mem_filter.1 ht).2
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have hdeg_sum : ∀ f : Fin m → Fin d, deg f ∈ compFinset d m := fun f =>
    mem_compFinset.2 <| by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin, deg] using this.symm
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := compFinset d m) (fun f _ => hdeg_sum f)]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin m → Fin d => deg f = α),
      (∏ i : Fin d, x i ^ deg f i) = ∏ i : Fin d, x i ^ α i :=
    fun f hf => by rw [(Finset.mem_filter.1 hf).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hq : (((Finset.univ.filter fun f : Fin m → Fin d => deg f = α).card : ℕ) : ℚ) =
      (Nat.factorial m : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ) := by
    have hne : (∏ i : Fin d, (Nat.factorial (α i) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [eq_div_iff hne]
    exact_mod_cast multinomial_card_aux d m α (mem_compFinset.1 hα)
  rw [← hq, map_natCast]

private lemma pair_quad_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : Fin d → R) :
    (∑ p : CoordinatePairD d, x p.1.1 * x p.1.2) =
      algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
  have hsq : (∑ i : Fin d, x i) ^ 2 =
      (∑ i : Fin d, x i ^ 2) + 2 * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    let sDiag : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 = p.2
    let sLt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
    let sGt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.2 < p.1
    have hdisj1 : Disjoint sDiag sLt :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => (ne_of_lt h2) h1
    have hdisj2 : Disjoint (sDiag ∪ sLt) sGt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hgt : p.2 < p.1 := (Finset.mem_filter.1 hp2).2
      rcases Finset.mem_union.1 hp1 with hd | hl
      · exact (ne_of_lt hgt) (Finset.mem_filter.1 hd).2.symm
      · exact lt_asymm (Finset.mem_filter.1 hl).2 hgt
    have hcov : (Finset.univ : Finset (Fin d × Fin d)) = (sDiag ∪ sLt) ∪ sGt := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        sDiag, sLt, sGt]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    change ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)), x p.1 * x p.2 = _
    rw [hcov, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hD : ∑ p ∈ sDiag, x p.1 * x p.2 = ∑ i : Fin d, x i ^ 2 := by
      symm
      exact Finset.sum_bij (fun (i : Fin d) _ => (i, i))
        (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.fst h)
        (fun p hp => ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.1 hp).2⟩)
        (fun i _ => sq (x i))
    have hL : ∑ p ∈ sLt, x p.1 * x p.2 = ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
      symm
      exact Finset.sum_bij (fun (p : CoordinatePairD d) _ => p.1)
        (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hG : ∑ p ∈ sGt, x p.1 * x p.2 = ∑ p ∈ sLt, x p.1 * x p.2 :=
      Finset.sum_bij (fun (p : Fin d × Fin d) _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩, rfl⟩)
        (fun p _ => mul_comm (x p.1) (x p.2))
    rw [hD, hG, hL, add_assoc, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun p _ => by ring1
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    have ht : (2 : R) = algebraMap ℚ R 2 := by rw [map_ofNat]
    rw [ht, ← map_mul]; norm_num1; exact map_one _
  calc ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2
      = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
          rw [h2, one_mul]
    _ = algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
          rw [hsq, mul_assoc]; congr 1; ring1

/-- Formal Hubbard-Stratonovich representation of the `d`-dimensional f.c.c. excursion EGF:
for every `d` and `n`, `a_d(n) / n! = E_t[u(y, t)^d]_n`. -/
private theorem hubbard_stratonovich_egf (d n : ℕ) :
    (excursions d n : ℚ) / (Nat.factorial n : ℚ) =
      gaussExpect (bivPow uFactor d) n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hq : (excursions d 0 : ℚ) = 1 := by
      rw [excursions_eq_pair_moment_sum]
      have hpi : ∀ (p : Fin 0 → CoordinatePairD d) (i : Fin d), pairIncidence d 0 p i = 0 :=
        fun _ _ => by simp only [pairIncidence, Finset.univ_eq_empty, Finset.filter_empty,
          Finset.card_empty]
      simp only [Finset.univ_unique, centralMoment, hpi, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
        Nat.choose_self, Nat.cast_one, Finset.prod_const_one, Finset.sum_const,
        Finset.card_singleton, one_smul]
    have hbp : ∀ d0 : ℕ, bivPow uFactor d0 0 0 = 1 := by
      intro d0; induction d0 with
      | zero => simp only [bivPow, and_self, ↓reduceIte]
      | succ d0 ih =>
        rw [bivPow, bivMul]; simp only [zero_add, Finset.range_one, uFactor, zero_tsub, pow_zero,
          centralMoment, mul_zero, add_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
          Nat.choose_self, Nat.cast_one, mul_one, Nat.factorial_zero, ne_eq, one_ne_zero,
          not_false_eq_true, div_self, Finset.sum_singleton, ih]
    rw [hq]; simp only [Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
      div_self, gaussExpect, zero_add, Finset.range_one, zero_tsub, Finset.sum_singleton,
      gaussMoment, mul_zero, hbp d, mul_one]
  let B : ℕ := 4 * n + 1
  let wt (i : Fin d) : ℕ := B ^ i.val
  let sP (i : Fin d) : Polynomial ℚ := Polynomial.X ^ (2 * wt i) + 1
  have hwt_sum : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 4 * n) →
      ∑ i : Fin d, γ i * wt i = ∑ i : Fin d, 2 * n * wt i → ∀ i, γ i = 2 * n := by
    intro γ hγ hsum
    have hgen : ∀ (r : ℕ) (α β : Fin r → ℕ),
        (∀ i, α i < B) → (∀ i, β i < B) →
        ∑ i : Fin r, α i * B ^ i.val = ∑ i : Fin r, β i * B ^ i.val → α = β := by
      intro r
      induction r with
      | zero => intro α β _ _ _; ext i; exact Fin.elim0 i
      | succ r ih =>
        intro α β hα hβ hs
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hs
        simp_rw [← mul_assoc, mul_comm _ B, mul_assoc, ← Finset.mul_sum] at hs
        have h0 : α 0 = β 0 := by
          have ha := hα 0; have hb := hβ 0
          have hm := congrArg (· % B) hs
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
          exact hm
        have hrest : ∑ x : Fin r, α x.succ * B ^ x.val =
            ∑ x : Fin r, β x.succ * B ^ x.val :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (by omega)
        have htl := ih (fun x => α x.succ) (fun x => β x.succ)
          (fun x => hα x.succ) (fun x => hβ x.succ) hrest
        exact funext fun i => Fin.cases h0 (fun x => congrFun htl x) i
    exact fun i => congrFun (hgen d γ (fun _ => 2 * n)
      (fun j => by have := hγ j; omega) (fun _ => by omega) hsum) i
  have h1d_poly : ∀ (w m : ℕ),
      (Polynomial.X ^ (2 * w) + (1 : Polynomial ℚ)) ^ m =
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (Nat.choose m r : ℚ) * Polynomial.X ^ (2 * r * w) := by
    intro w m
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm (Polynomial.X ^ _) _, map_natCast]
    congr 2; ring1
  let W : ℕ := ∑ i : Fin d, 2 * n * wt i
  have hprod_coeff : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 2 * n) →
      (∏ i : Fin d, (sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i))).coeff W =
        ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγ
    have hfac : ∀ i : Fin d,
        sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i) =
          ∑ r ∈ Finset.range (γ i + 1),
            Polynomial.C (Nat.choose (γ i) r : ℚ) *
              Polynomial.X ^ ((2 * r + (2 * n - γ i)) * wt i) := by
      intro i
      rw [h1d_poly (wt i) (γ i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← pow_add]; congr 2; ring1
    have hfac' : ∀ i : Fin d,
        sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i) =
          ∑ r : Finset.range (γ i + 1),
            Polynomial.C (Nat.choose (γ i) r.1 : ℚ) *
              Polynomial.X ^ ((2 * r.1 + (2 * n - γ i)) * wt i) :=
      fun i => (hfac i).trans (Finset.sum_attach _ _).symm
    simp_rw [hfac']; rw [Fintype.prod_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ r : ∀ i : Fin d, Finset.range (γ i + 1),
        (∏ i : Fin d, Polynomial.C (Nat.choose (γ i) (r i).1 : ℚ) *
            Polynomial.X ^ ((2 * (r i).1 + (2 * n - γ i)) * wt i)).coeff W =
        if ∀ i : Fin d, 2 * (r i).1 = γ i then
          ∏ i : Fin d, (Nat.choose (γ i) (r i).1 : ℚ)
        else 0 := by
      intro r
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hall : ∀ i : Fin d, 2 * (r i).1 = γ i
      · have hse : W = ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i :=
          Finset.sum_congr rfl fun i _ => by
            have := hall i; have := hγ i; congr 1; omega
        rw [if_pos hall, if_pos hse, mul_one]
      · rw [if_neg hall]
        have hne : W ≠ ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i := by
          intro heq; apply hall
          have h2eq := hwt_sum (fun i => 2 * (r i).1 + (2 * n - γ i)) (fun i => by
            have := Nat.lt_succ_iff.1 (Finset.mem_range.1 (r i).2)
            have := hγ i; omega) heq.symm
          intro i; have := h2eq i; have := hγ i; omega
        rw [if_neg hne, mul_zero]
    by_cases heven : ∀ i : Fin d, γ i % 2 = 0
    · let r0 : ∀ i : Fin d, Finset.range (γ i + 1) := fun i =>
        ⟨γ i / 2, Finset.mem_range.2 (by omega)⟩
      rw [Finset.sum_eq_single_of_mem r0 (Finset.mem_univ _)]
      · rw [hterm r0, if_pos (fun i => show 2 * (γ i / 2) = γ i by have := heven i; omega)]
        exact Finset.prod_congr rfl fun i _ => by simp only [centralMoment, heven i, ↓reduceIte, r0]
      · intro r _ hr
        rw [hterm r, if_neg]
        intro hall; apply hr; ext i
        change (r i).1 = γ i / 2; have := hall i; omega
    · push Not at heven
      rcases heven with ⟨i0, hi0⟩
      rw [Finset.sum_eq_zero, Finset.prod_eq_zero (Finset.mem_univ i0)]
      · simp only [centralMoment, hi0, ↓reduceIte]
      · intro r _; rw [hterm r, if_neg]; intro hall; have := hall i0; omega
  have hwtW : ∀ i : Fin d, wt i ≤ W := fun i =>
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * n))
      (Finset.single_le_sum (f := fun j : Fin d => 2 * n * wt j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let xP (i : Fin d) : Polynomial ℚ := sP i * Polynomial.X ^ (W - wt i)
  have hx_mom : ∀ γ : Fin d → ℕ, ∑ i, γ i = 2 * n →
      (∏ i : Fin d, xP i ^ γ i).coeff (2 * n * W) = ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγs
    have hγ : ∀ i, γ i ≤ 2 * n := fun i => by
      rw [← hγs]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hEW : ∑ i, γ i * wt i ≤ W :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hγ i)
    have hL : (∏ i : Fin d, sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i)) =
        (∏ i : Fin d, sP i ^ γ i) * Polynomial.X ^ (W - ∑ i : Fin d, γ i * wt i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hss : ∑ i : Fin d, (2 * n - γ i) * wt i + ∑ i : Fin d, γ i * wt i = W := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← add_mul, Nat.sub_add_cancel (hγ i)]
      omega
    have hm2 : (∏ i : Fin d, sP i ^ γ i).coeff (∑ i, γ i * wt i) =
        ∏ i : Fin d, centralMoment (γ i) := by
      have hc := hprod_coeff γ hγ
      rw [hL, Polynomial.coeff_mul_X_pow', if_pos (Nat.sub_le _ _), Nat.sub_sub_self hEW] at hc
      exact hc
    have hrew : ∏ i : Fin d, xP i ^ γ i =
        (∏ i : Fin d, sP i ^ γ i) * Polynomial.X ^ (2 * n * W - ∑ i, γ i * wt i) := by
      simp_rw [xP, mul_pow]
      rw [Finset.prod_mul_distrib]
      congr 1
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hadd : ∑ i : Fin d, (W - wt i) * γ i + ∑ i : Fin d, γ i * wt i = 2 * n * W := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin d, ((W - wt i) * γ i + γ i * wt i)
            = ∑ i : Fin d, γ i * W := Finset.sum_congr rfl fun i _ => by
                rw [mul_comm (W - wt i), ← mul_add, Nat.sub_add_cancel (hwtW i)]
          _ = (∑ i : Fin d, γ i) * W := (Finset.sum_mul _ _ _).symm
          _ = 2 * n * W := by rw [hγs]
      omega
    have hEW2 : ∑ i, γ i * wt i ≤ 2 * n * W :=
      le_trans hEW (Nat.le_mul_of_pos_left W (by omega : 0 < 2 * n))
    rw [hrew, Polynomial.coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self hEW2, hm2]
  have hL_eq : ((∑ p : CoordinatePairD d, xP p.1.1 * xP p.1.2) ^ n).coeff (2 * n * W) =
      (excursions d n : ℚ) := by
    rw [Fintype.sum_pow, Polynomial.finsetSum_coeff, excursions_eq_pair_moment_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hprod_p : (∏ t : Fin n, xP (p t).1.1 * xP (p t).1.2) =
        ∏ i : Fin d, xP i ^ pairIncidence d n p i := by
      have hstep : ∀ t : Fin n, xP (p t).1.1 * xP (p t).1.2 =
          ∏ i : Fin d, (if i = (p t).1.1 ∨ i = (p t).1.2 then xP i else 1) := by
        intro t
        have hne : (p t).1.1 ≠ (p t).1.2 := ne_of_lt (p t).2
        have hpair : (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [← Finset.prod_filter, hpair, Finset.prod_pair hne]
      simp_rw [hstep]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]; rfl
    have hinc_sum : ∑ i : Fin d, pairIncidence d n p i = 2 * n := by
      simp only [pairIncidence]
      have hswap : (∑ i : Fin d,
          (Finset.univ.filter fun t : Fin n => i = (p t).1.1 ∨ i = (p t).1.2).card) =
          ∑ t : Fin n,
            (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      have h2 : ∀ t : Fin n,
          (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card = 2 := by
        intro t
        have hpair : (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hpair, Finset.card_pair (ne_of_lt (p t).2)]
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hprod_p, hx_mom _ hinc_sum]
  have hR_eq : ((algebraMap ℚ (Polynomial ℚ) (1 / 2 : ℚ) *
      ((∑ i : Fin d, xP i) ^ 2 - ∑ i : Fin d, xP i ^ 2)) ^ n).coeff (2 * n * W) =
      (Nat.factorial n : ℚ) * gaussExpect (bivPow uFactor d) n := by
    rw [mul_pow, ← map_pow, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff, gaussExpect]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hterm_c : (((∑ i : Fin d, xP i) ^ 2) ^ k *
        (-(∑ i : Fin d, xP i ^ 2)) ^ (n - k) * (Nat.choose n k : Polynomial ℚ)) =
        Polynomial.C ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) *
          ((∑ i : Fin d, xP i) ^ (2 * k) * (∑ i : Fin d, xP i ^ 2) ^ (n - k)) := by
      rw [← pow_mul, neg_pow, map_mul, map_natCast,
        show Polynomial.C ((-1 : ℚ) ^ (n - k)) =
          (-1 : Polynomial ℚ) ^ (n - k) by simp only [map_pow, map_neg, map_one]]
      ring1
    rw [hterm_c, Polynomial.coeff_C_mul, multinomial_sum_ring d (2 * k) xP,
      multinomial_sum_ring d (n - k) (fun i => xP i ^ 2), Finset.sum_mul]
    simp_rw [Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.algebraMap_eq,
      mul_mul_mul_comm (Polynomial.C _) _ (Polynomial.C _) _, ← map_mul,
      Polynomial.coeff_C_mul, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    have hsum_ab :
        (∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            (∏ i : Fin d, xP i ^ (α i + 2 * β i)).coeff (2 * n * W)) =
        ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            ∏ i : Fin d, centralMoment (α i + 2 * β i) :=
      Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => by
        rw [hx_mom]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          mem_compFinset.1 hα, mem_compFinset.1 hβ]; omega
    rw [hsum_ab, bivPow_uFactor d (2 * k) (n - k)]
    set S : ℚ := ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
      (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
        ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
        ∏ i : Fin d, centralMoment (α i + 2 * β i)
    have hch : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hgm := gaussMoment_formula k
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf2k : (Nat.factorial (2 * k) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2nk : (2 : ℚ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2n : (1 / 2 : ℚ) ^ n = ((2 : ℚ) ^ k * (2 : ℚ) ^ (n - k))⁻¹ := by
      rw [one_div, inv_pow, ← pow_add, Nat.add_sub_of_le hkn]
    have h1 : (1 / 2 : ℚ) ^ n * (((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) * S) =
        (Nat.factorial n : ℚ) * (gaussMoment k *
          ((-1 : ℚ) ^ (n - k) /
            ((2 : ℚ) ^ (n - k) * (Nat.factorial (2 * k) : ℚ) *
              (Nat.factorial (n - k) : ℚ)) * S)) := by
      have hgm0 : gaussMoment k ≠ 0 := fun h =>
        hf2k (by rw [h, zero_mul, zero_mul] at hgm; exact hgm.symm)
      rw [h2n, ← hch, ← hgm]; simp only [div_eq_mul_inv, mul_inv]
      have e1 := inv_mul_cancel₀ h2k; have e2 := inv_mul_cancel₀ hfk
      have e3 := inv_mul_cancel₀ hfnk; have e4 := inv_mul_cancel₀ hgm0
      calc (((2 : ℚ) ^ k)⁻¹ * ((2 : ℚ) ^ (n - k))⁻¹) *
            ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * S)
          = (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) *
            (gaussMoment k * ((-1 : ℚ) ^ (n - k) *
              (((Nat.factorial (n - k) : ℚ))⁻¹ *
                (((gaussMoment k)⁻¹ * (((Nat.factorial k : ℚ))⁻¹ * ((2 : ℚ) ^ k)⁻¹)) *
                  ((2 : ℚ) ^ (n - k))⁻¹)) * S)) +
            (((2 : ℚ) ^ (n - k))⁻¹ * (-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * S) *
              (((2 : ℚ) ^ k)⁻¹ * (1 - (((Nat.factorial k : ℚ))⁻¹ * (Nat.factorial k : ℚ)) *
                (((Nat.factorial (n - k) : ℚ))⁻¹ * (Nat.factorial (n - k) : ℚ)) *
                ((gaussMoment k)⁻¹ * gaussMoment k))) := by ring1
        _ = _ := by rw [e2, e3, e4]; ring1
    exact h1
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [div_eq_iff hfn, mul_comm, ← hL_eq, ← hR_eq, pair_quad_ring d xP]

/-- Closed `y`-differential system and backward-heat annihilation of `(u, v, w)` in `ℚ[[y, t]]`. -/
private theorem factor_differential_closure :
    bivDerivY uFactor = vFactor ∧
    (∀ a b, bivDerivY vFactor a b = wFactor a b + 4 * uFactor a b) ∧
    (∀ a b, bivMulT (bivDerivY wFactor) a b = bivMulY wFactor a b + vFactor a b) ∧
    (∀ a b, bivHeat uFactor a b = 0) ∧
    (∀ a b, bivHeat vFactor a b = 0) ∧
    (∀ a b, bivHeat wFactor a b = 0) := by
  have hheat_u : ∀ a b, bivHeat uFactor a b = 0 := by
    intro a b
    simp only [bivHeat, bivDerivT, bivDerivY, uFactor]
    have hfa : (Nat.factorial (a + 2) : ℚ) =
        ((a + 2 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring1
    have hfb : (Nat.factorial (b + 1) : ℚ) = ((b + 1 : ℕ) : ℚ) * (Nat.factorial b : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have hidx : a + 2 * (b + 1) = a + 2 + 2 * b := by omega
    have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfb0 : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have ha2 : ((a + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hb1 : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [hidx, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]
    simp only [div_eq_mul_inv, mul_inv]
    have ea1 := inv_mul_cancel₀ ha1; have ea2 := inv_mul_cancel₀ ha2
    have eb1 := inv_mul_cancel₀ hb1; norm_num1
    trans ((((b + 1 : ℕ) : ℚ)⁻¹ * ((b + 1 : ℕ) : ℚ) -
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) * (((a + 2 : ℕ) : ℚ)⁻¹ * ((a + 2 : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ b * (-1) * centralMoment (a + 2 + 2 * b) *
          ((2 : ℚ) ^ b)⁻¹ * ((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹ * (1 / 2)))
    · ring1
    · rw [ea1, ea2, eb1]; ring1
  have hheat_dy : ∀ f : BivSeries, (∀ a b, bivHeat f a b = 0) →
      ∀ a b, bivHeat (bivDerivY f) a b = 0 := by
    intro f hf a b
    have h := hf (a + 1) b
    simp only [bivHeat, bivDerivT, bivDerivY] at h ⊢
    calc ((b + 1 : ℕ) : ℚ) * (((a + 1 : ℕ) : ℚ) * f (a + 1) (b + 1)) +
          1 / 2 * (((a + 1 : ℕ) : ℚ) * (((a + 1 + 1 : ℕ) : ℚ) *
            (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b)))
        = ((a + 1 : ℕ) : ℚ) * (((b + 1 : ℕ) : ℚ) * f (a + 1) (b + 1) +
            1 / 2 * (((a + 1 + 1 : ℕ) : ℚ) *
              (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b))) := by ring1
      _ = 0 := by rw [h, mul_zero]
  have hheat_v : ∀ a b, bivHeat vFactor a b = 0 := hheat_dy uFactor hheat_u
  have hheat_w : ∀ a b, bivHeat wFactor a b = 0 := by
    intro a b
    have h1 := hheat_dy vFactor hheat_v a b
    have h2 := hheat_u a b
    simp only [bivHeat, bivDerivT, bivDerivY, wFactor] at h1 h2 ⊢
    have hlin : ∀ p q r s : ℚ, p + q = 0 → r + s = 0 →
        (p - 4 * r) + (q - 4 * s) = 0 := fun p q r s hp hr => by
      calc (p - 4 * r) + (q - 4 * s) = (p + q) - 4 * (r + s) := by ring1
        _ = 0 := by rw [hp, hr]; ring1
    convert hlin _ _ _ _ h1 h2 using 1; ring1
  have hvf : ∀ a b, vFactor a b =
      (-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) /
        ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [vFactor, bivDerivY, uFactor]
    have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [hfa, mul_div_assoc', div_eq_mul_inv, mul_inv, mul_inv]
    trans ((((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
        ((-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) *
          (((2 : ℚ) ^ b)⁻¹ * (((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹))))
    · ring1
    · rw [inv_mul_cancel₀ ha1, one_mul]; simp only [div_eq_mul_inv, mul_inv]; ring1
  have hwf : ∀ a b, wFactor a b =
      (-1 : ℚ) ^ b * (centralMoment (a + 2 + 2 * b) - 4 * centralMoment (a + 2 * b)) /
        ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [wFactor, bivDerivY]
    rw [hvf (a + 1) b, uFactor]
    have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfb0 : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have hidx : a + 1 + 1 + 2 * b = a + 2 + 2 * b := by omega
    rw [hidx, hfa]; simp only [div_eq_mul_inv, mul_inv]
    rw [show ((a + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((Nat.factorial a : ℚ))⁻¹ *
          ((Nat.factorial b : ℚ))⁻¹ * ((2 : ℚ) ^ b)⁻¹)) =
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
            (((2 : ℚ) ^ b)⁻¹ * (((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹))) by ring1,
      inv_mul_cancel₀ ha1, one_mul]; ring1
  refine ⟨rfl, fun a b => by simp only [wFactor, sub_add_cancel], ?_, hheat_u, hheat_v, hheat_w⟩
  intro a b
  have hcr_gen : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
        4 * ((m + 1 : ℕ) : ℚ) * centralMoment m = 0 :=
    fun m => sub_eq_zero.2 (centralMoment_rec m)
  cases b with
  | zero =>
    cases a with
    | zero => simp only [bivMulT, bivMulY, hvf, pow_zero, centralMoment, zero_add, mul_zero,
      add_zero, Nat.mod_succ, one_ne_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one]
    | succ a' =>
      simp only [bivMulT, bivMulY, hwf, hvf, pow_zero, one_mul, mul_zero, add_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one]
      have hfa : (Nat.factorial (a' + 1) : ℚ) =
          ((a' + 1 : ℕ) : ℚ) * (Nat.factorial a' : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hfa0 : (Nat.factorial a' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hcr := hcr_gen a'
      have hidx : a' + 1 + 1 = a' + 2 := by omega
      rw [hidx, hfa]; symm
      apply mul_right_cancel₀ (mul_ne_zero ha1 hfa0)
      rw [zero_mul, add_mul, div_mul_cancel₀ _ (mul_ne_zero ha1 hfa0),
        div_mul_eq_mul_div, mul_div_assoc, mul_comm ((a' + 1 : ℕ) : ℚ),
        mul_div_cancel_left₀ _ hfa0]
      push_cast at hcr ⊢
      calc (centralMoment (a' + 2) - 4 * centralMoment a') * ((a' : ℚ) + 1) +
            centralMoment (a' + 2)
          = ((a' : ℚ) + 2) * centralMoment (a' + 2) -
              4 * ((a' : ℚ) + 1) * centralMoment a' := by ring1
        _ = 0 := hcr
  | succ b' =>
    let D : ℚ := (Nat.factorial a : ℚ) * (Nat.factorial (b' + 1) : ℚ) * (2 : ℚ) ^ (b' + 1)
    let m : ℕ := a + 1 + 2 * b'
    have hm2 : m + 2 = a + 1 + 2 * (b' + 1) := by omega
    have hL : bivMulT (bivDerivY wFactor) a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      simp only [bivMulT, bivDerivY, D]
      rw [hwf (a + 1) b']
      have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have hfb : (Nat.factorial (b' + 1) : ℚ) = ((b' + 1 : ℕ) : ℚ) * (Nat.factorial b' : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hb1 : ((b' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfb0 : (Nat.factorial b' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2b : (2 : ℚ) ^ b' ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hi1 : a + 1 + 2 + 2 * b' = m + 2 := by omega
      have hi2 : a + 1 + 2 * b' = m := rfl
      rw [hi1, hi2, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ), mul_div_assoc',
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hfa0) hfb0) h2b)
          (mul_ne_zero (mul_ne_zero hfa0 (mul_ne_zero hb1 hfb0)) (mul_ne_zero h2b two_ne_zero))]
      ring1
    have hR1 : bivMulY wFactor a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (a : ℚ) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      cases a with
      | zero => simp only [bivMulY, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div]
      | succ a' =>
        simp only [bivMulY, D]
        rw [hwf a' (b' + 1)]
        have hfa : (Nat.factorial (a' + 1) : ℚ) =
            ((a' + 1 : ℕ) : ℚ) * (Nat.factorial a' : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring1
        have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
        have hi1 : a' + 2 + 2 * (b' + 1) = m + 2 := by omega
        have hi2 : a' + 2 * (b' + 1) = m := by omega
        rw [hi1, hi2, hfa]; simp only [div_eq_mul_inv, mul_inv]
        trans ((((a' + 1 : ℕ) : ℚ)⁻¹ * ((a' + 1 : ℕ) : ℚ)) *
            ((-1 : ℚ) ^ (b' + 1) * (centralMoment (m + 2) - 4 * centralMoment m) *
              (((Nat.factorial a' : ℚ))⁻¹ * ((Nat.factorial (b' + 1) : ℚ))⁻¹ *
                ((2 : ℚ) ^ (b' + 1))⁻¹)))
        · rw [inv_mul_cancel₀ ha1, one_mul]
        · ring1
    have hR2 : vFactor a (b' + 1) = (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) / D := by
      rw [hvf a (b' + 1), ← hm2]
    rw [hL, hR1, hR2, ← add_div]
    refine congrArg (· / D) ?_
    have hcr := centralMoment_rec m
    have hm_cast : (m : ℚ) = (a : ℚ) + 1 + 2 * (b' : ℚ) := by push_cast [m]; ring1
    have hkey : (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) =
        (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2) := by
      apply eq_of_sub_eq_zero
      calc (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) -
            ((a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2))
          = -(((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
              4 * ((m + 1 : ℕ) : ℚ) * centralMoment m) := by push_cast; rw [hm_cast]; ring1
        _ = 0 := by rw [hcr]; ring1
    calc (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m)
        = (-1 : ℚ) ^ (b' + 1) * ((-2 * ((b' + 1 : ℕ) : ℚ)) *
            (centralMoment (m + 2) - 4 * centralMoment m)) := by ring1
      _ = (-1 : ℚ) ^ (b' + 1) * (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) +
            (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) := by rw [hkey]; ring1

/-- Formal Gaussian integration by parts `E_t[y f] = t E_t[f_y]` and formal Ito rule
`d/dt E_t[f] = E_t[f_t + (1/2) f_{yy}]` on `ℚ[[y, t]]`. -/
private theorem gaussExpect_ibp_and_ito (f : BivSeries) :
    gaussExpect (bivMulY f) 0 = 0 ∧
    (∀ n : ℕ, gaussExpect (bivMulY f) (n + 1) = gaussExpect (bivDerivY f) n) ∧
    (∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * gaussExpect f (n + 1) = gaussExpect (bivHeat f) n) := by
  refine ⟨by simp only [gaussExpect, zero_add, Finset.range_one, bivMulY, zero_tsub,
    Finset.sum_singleton, mul_zero], ?_, ?_⟩
  · intro n
    rw [gaussExpect, Finset.sum_range_succ']
    simp only [bivMulY, mul_zero, add_zero, gaussExpect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    have hmul : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsub, hmul, gaussMoment]
    change (2 * (k : ℚ) + 1) * gaussMoment k * f (2 * k + 1) (n - k) = _
    rw [bivDerivY]; push_cast; ring1
  · intro n
    have hsplit : gaussExpect (bivHeat f) n =
        (∑ k ∈ Finset.range (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) +
        (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) := by
      simp only [gaussExpect, bivHeat, bivDerivT, bivDerivY]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hs : n - k + 1 = n + 1 - k := by omega
      have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [gaussMoment, h2k]
      have hf1 : f (2 * k) (n - k + 1) = f (2 * k) (n + 1 - k) := congrArg (f (2 * k)) hs
      rw [hf1]; push_cast; ring1
    rw [hsplit]
    have hshift : (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) =
        ∑ k ∈ Finset.range (n + 2),
          (k : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs : n + 1 - (k + 1) = n - k := by omega
      rw [hs]
    have hext : (∑ k ∈ Finset.range (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 2),
          (((n + 1 : ℕ) : ℚ) - (k : ℚ)) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [sub_self, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hq : ((n - k + 1 : ℕ) : ℚ) + (k : ℚ) = ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast (show n - k + 1 + k = n + 1 by omega)
      rw [eq_sub_of_add_eq hq]
    rw [hshift, hext, ← Finset.sum_add_distrib, gaussExpect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring1

/-!
## Part II. All-dimension Birkhoff-Okubo differential system, matrix recurrence, and Fuchsian bound
-/
/-- Product-rule basis monomial `M_{d; a, b} = u^{d - a - b} v^a w^b` in `Q[[y, t]]`. -/
private noncomputable def boMonomial (d a b : ℕ) : BivSeries :=
  bivMul (bivMul (bivPow uFactor (d - a - b)) (bivPow vFactor a)) (bivPow wFactor b)
/-- Ordered list of Birkhoff-Okubo state pairs `(a, b)` for dimension `d`:
`(0, 0)` followed by all `(2 r, b)` with `b >= 1` and `2 r + b <= d`, ordered by `(b, 2 r)`. -/
private noncomputable def boStates (d : ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: ((List.range d).flatMap fun b0 =>
    let b := b0 + 1
    (List.range ((d - b) / 2 + 1)).map fun r => (2 * r, b))
/-- Rank `m(d) = |B_d|` of the `d`-dimensional Birkhoff-Okubo differential system. -/
private noncomputable def boRank (d : ℕ) : ℕ := (boStates d).length
/-- Lookup of a pair `(a, b)` inside a state list, returning `none` if absent. -/
private noncomputable def boFindAux : List (ℕ × ℕ) → ℕ × ℕ → Option ℕ
  | [], _ => none
  | p :: ps, q =>
    if p.1 = q.1 ∧ p.2 = q.2 then some 0
    else Option.map Nat.succ (boFindAux ps q)
/-- Basis vector in `Fin (boRank d) -> Q` attached to state `(a, b)`, or `0` if absent. -/
private noncomputable def boBasisVec (d a b : ℕ) : Fin (boRank d) → ℚ :=
  match boFindAux (boStates d) (a, b) with
  | some k => fun j => if j.val = k then 1 else 0
  | none => fun _ => 0
/-- Linear pencil `c_0 + t c_1` of Birkhoff-Okubo state coordinates for dimension `d`. -/
private abbrev BoPencil (d : ℕ) := (Fin (boRank d) → ℚ) × (Fin (boRank d) → ℚ)
/-- Zero Birkhoff-Okubo pencil. -/
private noncomputable def boPZero (d : ℕ) : BoPencil d := (fun _ => 0, fun _ => 0)
/-- Sum of two Birkhoff-Okubo pencils. -/
private noncomputable def boPAdd (d : ℕ) (u v : BoPencil d) : BoPencil d :=
  (fun j => u.1 j + v.1 j, fun j => u.2 j + v.2 j)
/-- Rational scalar multiple of a Birkhoff-Okubo pencil. -/
private noncomputable def boPScale (d : ℕ) (s : ℚ) (u : BoPencil d) : BoPencil d :=
  (fun j => s * u.1 j, fun j => s * u.2 j)
/-- Degree-zero pencil attached to a single state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle0 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun j => s * boBasisVec d a b j, fun _ => 0)
/-- Degree-one pencil `t * (s * e_{a, b})` attached to state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle1 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun _ => 0, fun j => s * boBasisVec d a b j)
/-- Closed-form elimination of `E_t[M_{d; a, 0}]` (even `a <= d`) into the `Z_d` basis. -/
private noncomputable def boElimB0 (d a : ℕ) : Fin (boRank d) → ℚ :=
  if a = 0 then boBasisVec d 0 0
  else fun j =>
    -(((d - a : ℕ) : ℚ) * boBasisVec d a 1 j) -
      (((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 2 j) -
      (4 * ((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 1 j)
/-- Closed-form pencil representing `t E_t[M_{d; a, b}]` for even `a` and `a + b <= d`. -/
private noncomputable def boElimTM (d a b : ℕ) : BoPencil d :=
  if b = 0 then (fun _ => 0, boElimB0 d a) else boPSingle0 d a b 1
/-- Pole-free part `E_t[y M_{d; a, b}] - (b / (1 - b)) E_t[M_{d; a + 1, b - 1}]` for `b >= 2`. -/
private noncomputable def boElimYNoPole (d a b : ℕ) : Fin (boRank d) → ℚ :=
  let inv : ℚ := (1 - (b : ℚ))⁻¹
  fun j =>
    inv * (((d - a - b : ℕ) : ℚ) * boBasisVec d (a + 1) b j +
      (a : ℚ) * boBasisVec d (a - 1) (b + 1) j +
      4 * (a : ℚ) * boBasisVec d (a - 1) b j)
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for `b >= 2` and odd `a`. -/
private noncomputable def boElimTYGe2 (d a b : ℕ) : BoPencil d :=
  boPAdd d (boPScale d ((b : ℚ) / (1 - (b : ℚ))) (boElimTM d (a + 1) (b - 1)))
    (fun _ => 0, boElimYNoPole d a b)
/-- Ascending recursion representing `t E_t[y M_{d; 2 r + 1, 1}]` for `2 r + 1 < d`. -/
private noncomputable def boElimTY1 (d : ℕ) : ℕ → BoPencil d
  | 0 =>
    boPScale d (-(((d - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d (boPAdd d (boPSingle0 d 0 1 2)
        (boPScale d ((d - 1 : ℕ) : ℚ) (boElimTM d 2 0)))
        (boPScale d 4 (boElimTM d 0 0)))
  | r + 1 =>
    let c : ℕ := 2 * (r + 1)
    boPScale d (-(((d - c - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d
        (boPAdd d
          (boPAdd d (boPSingle0 d c 1 ((c + 2 : ℕ) : ℚ))
            (boPScale d ((d - c - 1 : ℕ) : ℚ) (boElimTM d (c + 2) 0)))
          (boPScale d (4 * ((c + 1 : ℕ) : ℚ)) (boElimTM d c 0)))
        (boPAdd d
          (boPScale d (c : ℚ) (boElimTYGe2 d (2 * r + 1) 2))
          (boPScale d (4 * (c : ℚ)) (boElimTY1 d r))))
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for odd `a` and `b >= 1`. -/
private noncomputable def boElimTY (d a b : ℕ) : BoPencil d :=
  if b = 1 then boElimTY1 d (a / 2) else boElimTYGe2 d a b
/-- Closed-form Birkhoff-Okubo row pencil `(A_0^{(d)} + t A_1^{(d)})_{(a, b), *}` for `(a, b)`. -/
private noncomputable def boRowPencil (d a b : ℕ) : BoPencil d :=
  if a = 0 ∧ b = 0 then
    boPScale d ((d : ℚ) * ((d - 1 : ℕ) : ℚ) / 2) (boElimTM d 2 0)
  else
    let c : ℕ := d - a - b
    let base : BoPencil d := boPSingle0 d a b 1
    let part1 : BoPencil d :=
      if 2 ≤ b then
        let cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
        let inv : ℚ := (1 - (b : ℚ))⁻¹
        let head : Fin (boRank d) → ℚ :=
          if b = 2 then boElimB0 d (a + 2)
          else fun j => ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j
        boPAdd d
          (boPAdd d (fun j => cb2 * head j, fun _ => 0) (boPSingle0 d a b (cb2 * inv)))
          (boPAdd d
            (if 0 < c then boPScale d (cb2 * inv * (c : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d)
            (if 0 < a then
              boPAdd d (boPScale d (cb2 * inv * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
                (boPScale d (cb2 * inv * 4 * (a : ℚ)) (boElimTY d (a - 1) b))
              else boPZero d))
      else boPZero d
    let part2 : BoPencil d :=
      if 0 < c then
        boPAdd d (boPScale d ((c * b : ℕ) : ℚ) (boElimTY d (a + 1) b))
          (boPScale d ((c * b : ℕ) : ℚ) (boElimTM d (a + 2) (b - 1)))
      else boPZero d
    let part3 : BoPencil d :=
      if 0 < a then
        boPAdd d
          (boPAdd d (boPScale d ((a * b : ℕ) : ℚ) (boElimTY d (a - 1) (b + 1)))
            (boPSingle0 d a b ((a * b : ℕ) : ℚ)))
          (boPAdd d (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTY d (a - 1) b))
            (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTM d a (b - 1))))
      else boPZero d
    let part4 : BoPencil d :=
      boPAdd d
        (boPAdd d
          (if 2 ≤ c then boPSingle1 d (a + 2) b ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2)
            else boPZero d)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            boPAdd d (boPAdd d (boPSingle1 d (a - 2) (b + 2) ca2)
              (boPSingle1 d (a - 2) (b + 1) (8 * ca2)))
              (boPSingle1 d (a - 2) b (16 * ca2))
            else boPZero d))
        (if 0 < c ∧ 0 < a then
          boPAdd d (boPSingle1 d a (b + 1) ((c * a : ℕ) : ℚ))
            (boPSingle1 d a b (4 * ((c * a : ℕ) : ℚ)))
          else boPZero d)
    boPAdd d (boPAdd d (boPAdd d (boPAdd d base part1) part2) part3) part4
/-- State pair `(a, b)` indexed by `i : Fin (boRank d)`. -/
private noncomputable def boStateAt (d : ℕ) (i : Fin (boRank d)) : ℕ × ℕ :=
  ((boStates d).drop i.val).headD (0, 0)
/-- Residue matrix `A_0^{(d)}` at `t = 0` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boA0 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).1 j
/-- Exponential-type matrix `A_1^{(d)}` at `t = infinity` of the `d`-dimensional system. -/
private noncomputable def boA1 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).2 j
/-- Coefficient of `t^n` in the `i`-th Birkhoff-Okubo state series `Z_{d, i}(t)`. -/
private noncomputable def boZCoeff (d : ℕ) (i : Fin (boRank d)) (n : ℕ) : ℚ :=
  let p := boStateAt d i
  if p.1 = 0 ∧ p.2 = 0 then gaussExpect (boMonomial d 0 0) n
  else match n with
    | 0 => 0
    | n' + 1 => gaussExpect (boMonomial d p.1 p.2) n'
/-- Formal power-series state vector `Z_d(t)` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boZ (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk (boZCoeff d i)
/-- Factorial-rescaled state vector `w_d(n) = n! [t^n] Z_d(t)` with `w_{d, 0}(n) = a_d(n)`. -/
private noncomputable def boVec (d n : ℕ) (i : Fin (boRank d)) : ℚ :=
  (Nat.factorial n : ℚ) * boZCoeff d i n
/-- Formal Laplace-transformed state vector `W_d(X) = sum_n w_d(n) (X / S_d)^n`. -/
private noncomputable def boW (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => boVec d n i / (stepCount d : ℚ) ^ n
private lemma mem_boStates_iff (d a b : ℕ) :
    (a, b) ∈ boStates d ↔ (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) := by
  simp only [boStates, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range,
    List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨b0, hb0, r, hr, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (h | ⟨he, hb1, hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b - 1, by omega, a / 2, by omega, by omega, by omega⟩
private lemma boStates_nodup (d : ℕ) : (boStates d).Nodup := by
  rw [boStates, List.nodup_cons]
  refine ⟨?_, List.nodup_flatMap.2 ⟨?_, ?_⟩⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, not_exists, not_and]
    intro b0 _ r _ _; omega
  · intro b0 _
    exact List.Nodup.map (fun r1 r2 h => by have := congrArg Prod.fst h; omega) List.nodup_range
  · refine List.nodup_range.pairwise_of_forall_ne fun b1 _ b2 _ hne => ?_
    intro p hp1 hp2
    rcases List.mem_map.1 hp1 with ⟨_, _, e1⟩
    rcases List.mem_map.1 hp2 with ⟨_, _, e2⟩
    have := congrArg Prod.snd (e1.trans e2.symm); omega
private lemma headD_drop_eq_getElem :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length), (L.drop k).headD (0, 0) = L[k]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => headD_drop_eq_getElem xs k (Nat.lt_of_succ_lt_succ hk)
private lemma boStateAt_zero (d : ℕ) :
    boStateAt d ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ = (0, 0) := rfl
private lemma boStateAt_mem (d : ℕ) (i : Fin (boRank d)) : boStateAt d i ∈ boStates d := by
  rw [boStateAt, headD_drop_eq_getElem (boStates d) i.val i.isLt]; exact List.getElem_mem _
private lemma boStateAt_inj (d : ℕ) : Function.Injective (boStateAt d) := by
  intro i j hij
  simp only [boStateAt, headD_drop_eq_getElem (boStates d) _ i.isLt,
    headD_drop_eq_getElem (boStates d) _ j.isLt] at hij
  exact Fin.ext ((boStates_nodup d).getElem_inj_iff.1 hij)
private lemma boFindAux_spec :
    ∀ (L : List (ℕ × ℕ)), L.Nodup → ∀ (q : ℕ × ℕ),
      (∀ k (hk : k < L.length), L[k] = q → boFindAux L q = some k) ∧
      (q ∉ L → boFindAux L q = none)
  | [], _, _ => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | p :: ps, hnd, q => by
    rcases List.nodup_cons.1 hnd with ⟨hp, hps⟩
    rcases boFindAux_spec ps hps q with ⟨hs, hn⟩
    refine ⟨fun k hk he => ?_, fun hnm => ?_⟩
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at he
        simp only [boFindAux, he.symm, and_self, ↓reduceIte]
      | succ k' =>
        simp only [List.getElem_cons_succ] at he
        have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
          hp (by rw [Prod.ext e1 e2, ← he]; exact List.getElem_mem _)
        simp only [boFindAux, hne, ↓reduceIte, hs k' (Nat.lt_of_succ_lt_succ hk) he,
          Option.map_some, Nat.succ_eq_add_one]
    · have hne' : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
        hnm (by rw [← Prod.ext e1 e2]; exact List.mem_cons_self)
      simp only [boFindAux, hne', ↓reduceIte, hn (fun hm => hnm (List.mem_cons_of_mem _ hm)),
        Option.map_none]
private lemma boBasisVec_eval (d a b : ℕ) (j : Fin (boRank d)) :
    boBasisVec d a b j = if boStateAt d j = (a, b) then 1 else 0 := by
  rcases boFindAux_spec (boStates d) (boStates_nodup d) (a, b) with ⟨hs, hn⟩
  by_cases h : (a, b) ∈ boStates d
  · rcases List.mem_iff_getElem.1 h with ⟨k, hk, he⟩
    have hst : boStateAt d ⟨k, hk⟩ = (a, b) := by
      rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
    simp only [boBasisVec, hs k hk he]
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [if_pos hjk, hj, if_pos hst]
    · rw [if_neg hjk, if_neg (fun heq => hjk (congrArg Fin.val
        (boStateAt_inj d (heq.trans hst.symm))))]
  · simp only [boBasisVec, hn h]
    rw [if_neg (fun heq => h (by rw [← heq]; exact boStateAt_mem d j))]
private noncomputable def bivAdd (f g : BivSeries) : BivSeries := fun a b => f a b + g a b
private noncomputable def bivScale (s : ℚ) (f : BivSeries) : BivSeries := fun a b => s * f a b
private noncomputable def bivZero : BivSeries := fun _ _ => 0
private lemma bivMul_comm (f g : BivSeries) : bivMul f g = bivMul g f := by
  ext a b; simp only [bivMul]
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range (b + 1),
    f i j * g (a - i) (b - j))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hia : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← Finset.sum_range_reflect (fun j => f _ j * g _ (b - j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [Nat.add_sub_cancel, show a - (a - i) = i by omega,
    show b - (b - j) = j by omega, mul_comm]
private lemma sum_range_assoc {R : Type*} [CommSemiring R] (n : ℕ) (F : ℕ → ℕ → ℕ → R) :
    (∑ i ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (i + 1), F u (i - u) (n - i)) =
    (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n - u + 1), F u v (n - u - v)) := by
  symm
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ (fun x _ => ?_)
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · intro x1 _ x2 _ h
    have e1 : x1.1 + x1.2 = x2.1 + x2.2 := congrArg Sigma.fst h
    have e2 : x1.1 = x2.1 := congrArg Sigma.snd h
    rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    change a1 + b1 = a2 + b2 at e1; change a1 = a2 at e2
    subst e2; exact Sigma.ext rfl (heq_of_eq (show b1 = b2 by omega))
  · intro y hy; rcases y with ⟨y1, y2⟩
    rcases Finset.mem_sigma.1 hy with ⟨hy1, hy2⟩
    have h1 : y1 < n + 1 := Finset.mem_range.1 hy1
    have h2 : y2 < y1 + 1 := Finset.mem_range.1 hy2
    exact ⟨⟨y2, y1 - y2⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (show y2 < n + 1 by omega),
      Finset.mem_range.2 (show y1 - y2 < n - y2 + 1 by omega)⟩,
      Sigma.ext (show y2 + (y1 - y2) = y1 by omega) (heq_of_eq rfl)⟩
  · rcases x with ⟨x1, x2⟩
    change F x1 x2 (n - x1 - x2) = F x1 (x1 + x2 - x1) (n - (x1 + x2))
    rw [show x1 + x2 - x1 = x2 by omega, show n - (x1 + x2) = n - x1 - x2 by omega]
private lemma bivMul_assoc (f g h : BivSeries) :
    bivMul (bivMul f g) h = bivMul f (bivMul g h) := by
  ext a b; simp only [bivMul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [mul_assoc]
  have hsw : ∀ i : ℕ, (∑ j ∈ Finset.range (b + 1), ∑ u ∈ Finset.range (i + 1),
      ∑ k ∈ Finset.range (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j))) =
      ∑ u ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (b + 1),
      ∑ k ∈ Finset.range (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j)) :=
    fun _ => Finset.sum_comm
  simp_rw [hsw]
  rw [sum_range_assoc a (fun u v w => ∑ j ∈ Finset.range (b + 1),
    ∑ k ∈ Finset.range (j + 1), f u k * (g v (j - k) * h w (b - j)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc ∑ i ∈ Finset.range (a - u + 1), ∑ x ∈ Finset.range (b + 1),
        ∑ x_1 ∈ Finset.range (x + 1), f u x_1 * (g i (x - x_1) * h (a - u - i) (b - x))
      = ∑ i ∈ Finset.range (a - u + 1), ∑ p ∈ Finset.range (b + 1),
          ∑ q ∈ Finset.range (b - p + 1), f u p * (g i q * h (a - u - i) (b - p - q)) :=
        Finset.sum_congr rfl fun i _ =>
          sum_range_assoc b (fun p q r => f u p * (g i q * h (a - u - i) r))
    _ = _ := Finset.sum_comm
private lemma bivMul_add_left (f g h : BivSeries) :
    bivMul (bivAdd f g) h = bivAdd (bivMul f h) (bivMul g h) := by
  ext a b; simp only [bivMul, bivAdd, add_mul, Finset.sum_add_distrib]
private lemma bivMul_add_right (f g h : BivSeries) :
    bivMul f (bivAdd g h) = bivAdd (bivMul f g) (bivMul f h) := by
  rw [bivMul_comm, bivMul_add_left, bivMul_comm g, bivMul_comm h]
private lemma bivMul_scale_left (s : ℚ) (f g : BivSeries) :
    bivMul (bivScale s f) g = bivScale s (bivMul f g) := by
  ext a b; simp only [bivMul, bivScale, mul_assoc, Finset.mul_sum]
private lemma bivMul_scale_right (s : ℚ) (f g : BivSeries) :
    bivMul f (bivScale s g) = bivScale s (bivMul f g) := by
  rw [bivMul_comm, bivMul_scale_left, bivMul_comm]
private lemma bivMul_zero_left (f : BivSeries) : bivMul bivZero f = bivZero := by
  ext a b; simp only [bivMul, bivZero, zero_mul, Finset.sum_const_zero]
private lemma bivMul_zero_right (f : BivSeries) : bivMul f bivZero = bivZero := by
  rw [bivMul_comm, bivMul_zero_left]
private lemma bivMul_one_right (f g : BivSeries) : bivMul f (bivPow g 0) = f := by
  ext a b; simp only [bivMul, bivPow]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.2 (Nat.lt_succ_self a))]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.2 (Nat.lt_succ_self b))]
    · simp only [tsub_self, and_self, ↓reduceIte, mul_one]
    · intro j hj hjb; have := Finset.mem_range.1 hj; simp only [tsub_self, show b - j ≠ 0 by omega,
      and_false, ↓reduceIte, mul_zero]
  · intro i hi hia; have := Finset.mem_range.1 hi
    exact Finset.sum_eq_zero fun j _ => by simp only [show a - i ≠ 0 by omega, false_and,
      ↓reduceIte, mul_zero]
private lemma bivMul_one_left (f g : BivSeries) : bivMul (bivPow g 0) f = f := by
  rw [bivMul_comm, bivMul_one_right]
private lemma bivPow_succ_r (f : BivSeries) (k : ℕ) :
    bivMul (bivPow f k) f = bivPow f (k + 1) := rfl

private lemma bivPow_succ_l (f : BivSeries) (k : ℕ) :
    bivMul f (bivPow f k) = bivPow f (k + 1) := bivMul_comm f (bivPow f k)

private lemma bivPow_split (f : BivSeries) {k : ℕ} (hk : 1 ≤ k) :
    bivPow f k = bivMul (bivPow f (k - 1)) f := by
  cases k with | zero => omega | succ _ => rfl
private lemma bivMulY_add (f g : BivSeries) :
    bivMulY (bivAdd f g) = bivAdd (bivMulY f) (bivMulY g) := by
  ext a b; cases a <;> simp only [bivMulY, bivAdd, add_zero]
private lemma bivMulY_scale (s : ℚ) (f : BivSeries) :
    bivMulY (bivScale s f) = bivScale s (bivMulY f) := by
  ext a b; cases a <;> simp only [bivMulY, bivScale, mul_zero]
private lemma bivMulT_add (f g : BivSeries) :
    bivMulT (bivAdd f g) = bivAdd (bivMulT f) (bivMulT g) := by
  ext a b; cases b <;> simp only [bivMulT, bivAdd, add_zero]
private lemma bivMulT_scale (s : ℚ) (f : BivSeries) :
    bivMulT (bivScale s f) = bivScale s (bivMulT f) := by
  ext a b; cases b <;> simp only [bivMulT, bivScale, mul_zero]
private lemma bivMulT_zero : bivMulT bivZero = bivZero := by ext a b; cases b <;> rfl
private lemma bivMul_mulY_right (f g : BivSeries) :
    bivMul f (bivMulY g) = bivMulY (bivMul f g) := by
  ext a b; cases a with
  | zero => simp only [bivMul, zero_add, Finset.range_one, bivMulY, zero_tsub, mul_zero,
    Finset.sum_const_zero]
  | succ a' =>
    simp only [bivMul, bivMulY]
    rw [Finset.sum_range_succ, show a' + 1 - (a' + 1) = 0 from Nat.sub_self _, add_comm]
    have hz : ∑ j ∈ Finset.range (b + 1), f (a' + 1) j *
        (match (0 : ℕ), b - j with | 0, _ => 0 | k + 1, l => g k l) = 0 := by simp only [mul_zero,
          Finset.sum_const_zero]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hlt : i ≤ a' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show a' + 1 - i = (a' - i) + 1 by omega]
private lemma bivMul_mulY_left (f g : BivSeries) :
    bivMul (bivMulY f) g = bivMulY (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulY_right, bivMul_comm]
private lemma bivMul_mulT_right (f g : BivSeries) :
    bivMul f (bivMulT g) = bivMulT (bivMul f g) := by
  ext a b; cases b with
  | zero => simp only [bivMul, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
    Finset.sum_const_zero]
  | succ b' =>
    simp only [bivMul, bivMulT]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hz : f i (b' + 1) * (match a - i, (0 : ℕ) with | _, 0 => 0 | k, l + 1 => g k l) = 0 :=
      mul_zero _
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j ≤ b' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show b' + 1 - j = (b' - j) + 1 by omega]
private lemma bivMul_mulT_left (f g : BivSeries) :
    bivMul (bivMulT f) g = bivMulT (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulT_right, bivMul_comm]
private lemma bivMulT_mulY (f : BivSeries) : bivMulT (bivMulY f) = bivMulY (bivMulT f) := by
  ext a b; cases a <;> cases b <;> rfl
private lemma leibniz_range (n : ℕ) (A B : ℕ → ℚ) :
    ((n + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (n + 2), A i * B (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 1),
        (((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i) +
          A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i)) =
      ∑ i ∈ Finset.range (n + 2), (i : ℚ) * A i * B (n + 1 - i) := by
    rw [Finset.sum_range_succ' (fun i => (i : ℚ) * A i * B (n + 1 - i))]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    exact Finset.sum_congr rfl fun i _ => by rw [show n + 1 - (i + 1) = n - i by omega]
  have h2 : (∑ i ∈ Finset.range (n + 1), A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) =
      ∑ i ∈ Finset.range (n + 2), (((n + 1 : ℕ) : ℚ) - (i : ℚ)) * A i * B (n + 1 - i) := by
    symm; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, sub_self, zero_mul, zero_mul,
      add_zero]
    symm
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show n + 1 - i = n - i + 1 by omega, show ((n - i + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) - (i : ℚ) by rw [show n - i + 1 = n + 1 - i by omega,
        Nat.cast_sub (by omega)]]; push_cast; ring1
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring1
private lemma bivDerivY_mul (f g : BivSeries) :
    bivDerivY (bivMul f g) = bivAdd (bivMul (bivDerivY f) g) (bivMul f (bivDerivY g)) := by
  ext a b; simp only [bivDerivY, bivMul, bivAdd]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hl : ∀ j, ((a + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (a + 2), f i j * g (a + 1 - i) (b - j) =
      ∑ i ∈ Finset.range (a + 1), (((i + 1 : ℕ) : ℚ) * f (i + 1) j * g (a - i) (b - j) +
        f i j * (((a - i + 1 : ℕ) : ℚ) * g (a - i + 1) (b - j))) :=
    fun j => leibniz_range a (fun i => f i j) (fun k => g k (b - j))
  simp_rw [hl, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (b + 1))]
private lemma bivDerivT_mul (f g : BivSeries) :
    bivDerivT (bivMul f g) = bivAdd (bivMul (bivDerivT f) g) (bivMul f (bivDerivT g)) := by
  ext a b; simp only [bivDerivT, bivMul, bivAdd, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; exact leibniz_range b (f i) (g (a - i))
private lemma bivDerivY_add (f g : BivSeries) :
    bivDerivY (bivAdd f g) = bivAdd (bivDerivY f) (bivDerivY g) := by
  ext a b; simp only [bivDerivY, Nat.cast_add, Nat.cast_one, bivAdd, mul_add]
private lemma bivDerivY_pow (f : BivSeries) (k : ℕ) :
    bivDerivY (bivPow f k) = bivScale (k : ℚ) (bivMul (bivPow f (k - 1)) (bivDerivY f)) := by
  induction k with
  | zero => ext a b; simp only [bivDerivY, Nat.cast_add, Nat.cast_one, bivPow, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, false_and, ↓reduceIte, mul_zero, bivScale, CharP.cast_eq_zero,
    zero_tsub, zero_mul]
  | succ k ih =>
    simp only [bivPow, bivDerivY_mul, ih, Nat.add_sub_cancel]
    cases k with
    | zero =>
      rw [bivMul_scale_left, bivMul_one_left]
      ext a b; simp only [bivAdd, bivScale, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one,
        one_mul]
    | succ k' =>
      rw [bivMul_scale_left, bivMul_assoc (bivPow f (k' + 1 - 1)) (bivDerivY f) f,
        bivMul_comm (bivDerivY f) f, ← bivMul_assoc _ f (bivDerivY f), bivPow_succ_r]
      ext a b; simp only [bivAdd, bivScale]; push_cast; ring1
private lemma bivHeat_prod (f g : BivSeries) :
    bivHeat (bivMul f g) = bivAdd (bivAdd (bivMul (bivHeat f) g) (bivMul f (bivHeat g)))
      (bivMul (bivDerivY f) (bivDerivY g)) := by
  have hd2 : bivDerivY (bivDerivY (bivMul f g)) =
      bivAdd (bivAdd (bivMul (bivDerivY (bivDerivY f)) g) (bivMul f (bivDerivY (bivDerivY g))))
        (bivScale 2 (bivMul (bivDerivY f) (bivDerivY g))) := by
    rw [bivDerivY_mul, bivDerivY_add, bivDerivY_mul, bivDerivY_mul]
    ext a b; simp only [bivAdd, bivScale]; ring1
  ext a b
  have h1 := congrFun (congrFun (bivDerivT_mul f g) a) b
  have h2 := congrFun (congrFun hd2 a) b
  simp only [bivHeat] at *; rw [h1, h2]
  simp only [bivAdd, bivScale, bivMul, bivHeat, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring1

private lemma bivHeat_pow_zero {f : BivSeries} (hf : bivHeat f = bivZero) (k : ℕ) :
    bivHeat (bivPow f k) = bivScale ((k : ℚ) * ((k - 1 : ℕ) : ℚ) / 2)
      (bivMul (bivPow f (k - 2)) (bivMul (bivDerivY f) (bivDerivY f))) := by
  induction k with
  | zero => ext a b; simp only [bivHeat, bivDerivT, Nat.cast_add, Nat.cast_one, bivPow,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, one_div, bivDerivY, and_self,
    false_and, add_zero, bivScale, CharP.cast_eq_zero, zero_tsub, zero_div, zero_mul]
  | succ k ih =>
    cases k with
    | zero =>
      rw [show bivPow f 1 = f from bivMul_one_left f f, hf]; ext a b; simp only [bivZero, bivScale,
        zero_add, Nat.cast_one, tsub_self, CharP.cast_eq_zero, mul_zero, zero_div, Nat.one_le_ofNat,
        Nat.sub_eq_zero_of_le, zero_mul]
    | succ k' =>
      change bivHeat (bivMul (bivPow f (k' + 1)) f) = _
      rw [bivHeat_prod, hf, bivMul_zero_right, ih, bivDerivY_pow, bivMul_scale_left,
        bivMul_scale_left, Nat.add_sub_cancel, bivMul_assoc (bivPow f k') (bivDerivY f)]
      cases k' with
      | zero => ext a b; simp only [bivAdd, bivScale, zero_add, Nat.cast_one, CharP.cast_eq_zero,
        mul_zero, zero_div, Nat.one_le_ofNat, Nat.sub_eq_zero_of_le, zero_mul, bivZero, add_zero,
        one_mul, Nat.reduceAdd, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, div_self, tsub_self]
      | succ k'' =>
        rw [show k'' + 1 + 1 - 2 = k'' from rfl, show k'' + 1 + 1 + 1 - 2 = k'' + 1 from rfl,
          bivMul_assoc (bivPow f k''), bivMul_comm _ f, ← bivMul_assoc (bivPow f k''),
          bivPow_succ_r]
        ext a b; simp only [bivAdd, bivScale, bivZero]; push_cast; ring1

private lemma gaussExpect_add (f g : BivSeries) (n : ℕ) :
    gaussExpect (bivAdd f g) n = gaussExpect f n + gaussExpect g n := by
  simp only [gaussExpect, bivAdd, mul_add, Finset.sum_add_distrib]
private lemma gaussExpect_scale (s : ℚ) (f : BivSeries) (n : ℕ) :
    gaussExpect (bivScale s f) n = s * gaussExpect f n := by
  simp only [gaussExpect, bivScale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring1
private lemma gaussExpect_zero (n : ℕ) : gaussExpect bivZero n = 0 := by
  simp only [gaussExpect, bivZero, mul_zero, Finset.sum_const_zero]
private lemma gaussExpect_mulT_succ (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulT f) (n + 1) = gaussExpect f n := by
  rw [gaussExpect, Finset.sum_range_succ, Nat.sub_self]
  have hz : gaussMoment (n + 1) * bivMulT f (2 * (n + 1)) 0 = 0 := mul_zero _
  rw [hz, add_zero, gaussExpect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show n + 1 - k = (n - k) + 1 by omega]; rfl
private lemma gaussExpect_mulT_zero (f : BivSeries) : gaussExpect (bivMulT f) 0 = 0 := by
  simp only [gaussExpect, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
    Finset.sum_const_zero]
private lemma gaussExpect_mulY_sq (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulY (bivMulY f)) (n + 1) =
      gaussExpect f n + gaussExpect (bivMulY (bivMulT (bivDerivY f))) (n + 1) := by
  rw [(gaussExpect_ibp_and_ito (bivMulY f)).2.1]
  have hdy : bivDerivY (bivMulY f) = bivAdd f (bivMulY (bivDerivY f)) := by
    ext a b; cases a <;> (simp only [bivDerivY, zero_add, Nat.cast_one, bivMulY, one_mul, bivAdd,
      add_zero, Nat.cast_add]; try ring1)
  rw [hdy, gaussExpect_add]; congr 1
  rw [← bivMulT_mulY, gaussExpect_mulT_succ]
private lemma boMonomial_derivY_mulT (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivDerivY (boMonomial d a b)) =
      bivAdd (bivAdd
        (if 0 < d - a - b then
          bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)
        (if 0 < a then bivAdd
          (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
          (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero))
        (if 0 < b then bivAdd
          (bivScale (b : ℚ) (bivMulY (boMonomial d a b)))
          (bivScale (b : ℚ) (boMonomial d (a + 1) (b - 1))) else bivZero) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, _, _, _⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  unfold boMonomial
  rw [bivDerivY_mul, bivDerivY_mul, bivMul_add_left, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_
  · rw [bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left, bivMulT_scale]
    by_cases hc : 0 < c
    · rw [if_pos hc]; congr 2
      rw [bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_l,
        show d - (a + 1) - b = c - 1 by omega]
    · rw [if_neg hc, show d - a - b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
    by_cases ha : 0 < a
    · rw [if_pos ha, bivMul_add_right, bivMul_add_right, bivMul_add_left,
        bivMulT_add, bivMul_scale_right, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
      have e1 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - (b + 1)))
            (bivPow vFactor (a - 1))) (bivPow wFactor (b + 1)) := by
        rw [show d - (a - 1) - (b + 1) = c by omega,
          bivMul_assoc (bivPow uFactor c), bivMul_assoc (bivPow vFactor (a - 1)),
          bivPow_succ_l, ← bivMul_assoc (bivPow uFactor c)]
      have e2 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - b))
            (bivPow vFactor (a - 1))) (bivPow wFactor b) := by
        rw [show d - (a - 1) - b = c + 1 by omega, ← bivMul_assoc (bivPow uFactor c),
          bivMul_assoc (bivPow uFactor c), bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc (bivPow uFactor c) uFactor, bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd, bivMulT]; ring1
    · rw [if_neg ha, show a = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivMul_scale_right, bivMulT_scale]
    by_cases hb : 0 < b
    · rw [if_pos hb, ← bivMul_mulT_right, ← bivMul_mulT_right, hdw, bivMul_add_right,
        bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) wFactor) =
          bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a)) (bivPow wFactor b) := by
        rw [← bivPow_split wFactor hb]
      have e2 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) vFactor) =
          bivMul (bivMul (bivPow uFactor (d - (a + 1) - (b - 1))) (bivPow vFactor (a + 1)))
            (bivPow wFactor (b - 1)) := by
        rw [show d - (a + 1) - (b - 1) = c by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc, bivMul_assoc (bivPow uFactor c) (bivPow vFactor a) vFactor,
          bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd]; ring1
    · rw [if_neg hb, show b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
private lemma gaussExpect_ibp_monomial (d a b : ℕ) (hab : a + b ≤ d) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (boMonomial d a b)) n =
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) +
      (if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0) +
      (if 0 < b then (b : ℚ) * gaussExpect (boMonomial d (a + 1) (b - 1)) n else 0) := by
  have hlhs : gaussExpect (bivMulY (boMonomial d a b)) n =
      gaussExpect (bivMulT (bivDerivY (boMonomial d a b))) n := by
    cases n with
    | zero => rw [(gaussExpect_ibp_and_ito _).1, gaussExpect_mulT_zero]
    | succ n' => rw [(gaussExpect_ibp_and_ito _).2.1, gaussExpect_mulT_succ]
  have h := congrArg (fun f => gaussExpect f n) (boMonomial_derivY_mulT d a b hab)
  rw [← hlhs, gaussExpect_add, gaussExpect_add] at h
  have h1 : gaussExpect (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero) n =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_scale, gaussExpect_zero]
  have h2 : gaussExpect (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero) n =
      if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_add, gaussExpect_scale, gaussExpect_zero]
  rw [h1, h2] at h
  by_cases hb : 0 < b
  · simp only [if_pos hb, gaussExpect_add, gaussExpect_scale] at h ⊢; linarith
  · rw [if_neg hb, gaussExpect_zero, add_zero] at h
    rw [if_neg hb, add_zero,
      show (1 - (b : ℚ)) = 1 from by rw [show b = 0 by omega]; simp only [CharP.cast_eq_zero,
      sub_zero],
      one_mul, h]
private lemma gaussExpect_mulY2_monomial (d a b : ℕ) (hab : a + b ≤ d) (hb1 : 1 ≤ b) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n + 1) =
      gaussExpect (boMonomial d a b) n +
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0) +
      (if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0) +
      (b : ℚ) * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n + 1) := by
  have hsq := gaussExpect_mulY_sq (boMonomial d a b) n
  have hd := congrArg (fun f => gaussExpect (bivMulY f) (n + 1)) (boMonomial_derivY_mulT d a b hab)
  have h0 : gaussExpect (bivMulY bivZero) (n + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    cases h : 2 * k <;> simp only [bivMulY, mul_zero, bivZero]
  rw [bivMulY_add, bivMulY_add, gaussExpect_add, gaussExpect_add, if_pos (by omega : 0 < b),
    bivMulY_add, gaussExpect_add, bivMulY_scale, bivMulY_scale, gaussExpect_scale,
    gaussExpect_scale] at hd
  have h1 : gaussExpect (bivMulY (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)) (n + 1) =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_scale, ← bivMulT_mulY, gaussExpect_scale, h0]
  have h2 : gaussExpect (bivMulY (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero)) (n + 1) =
      if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_add, bivMulY_scale, ← bivMulT_mulY, gaussExpect_add,
      gaussExpect_scale, h0]
  rw [h1, h2] at hd; linarith
private noncomputable def boEvalVec (d n : ℕ) (v : Fin (boRank d) → ℚ) : ℚ :=
  ∑ j : Fin (boRank d), v j * boZCoeff d j n
private noncomputable def boEvalPencil (d n : ℕ) (u : BoPencil d) : ℚ :=
  boEvalVec d n u.1 + match n with | 0 => 0 | n' + 1 => boEvalVec d n' u.2
private lemma boEvalPencil_zero (d n : ℕ) : boEvalPencil d n (boPZero d) = 0 := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPZero, zero_mul, Finset.sum_const_zero,
    add_zero]
private lemma boEvalPencil_add (d n : ℕ) (u v : BoPencil d) :
    boEvalPencil d n (boPAdd d u v) = boEvalPencil d n u + boEvalPencil d n v := by
  cases n <;> (simp only [boEvalPencil, boEvalVec, boPAdd, add_mul, Finset.sum_add_distrib]; ring1)
private lemma boEvalPencil_scale (d n : ℕ) (s : ℚ) (u : BoPencil d) :
    boEvalPencil d n (boPScale d s u) = s * boEvalPencil d n u := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPScale, mul_assoc, ← Finset.mul_sum, add_zero,
    mul_add]
private lemma boEvalVec_bv_zero (d n : ℕ) :
    boEvalVec d n (boBasisVec d 0 0) = gaussExpect (boMonomial d 0 0) n := by
  let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
    List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
  simp only [boEvalVec, boBasisVec_eval]
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)]
  · simp only [boStateAt_zero, ↓reduceIte, boZCoeff, and_self, one_mul, i0]
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      zero_mul]
private lemma boEvalVec_bv_pos {d a b : ℕ} (ha : a % 2 = 0) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : boEvalVec d n (boBasisVec d a b) = gaussExpect (bivMulT (boMonomial d a b)) n := by
  rcases List.mem_iff_getElem.1 ((mem_boStates_iff d a b).2 (Or.inr ⟨ha, hb, hab⟩)) with
    ⟨k, hk, he⟩
  let ik : Fin (boRank d) := ⟨k, hk⟩
  have hst : boStateAt d ik = (a, b) := by rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
  simp only [boEvalVec, boBasisVec_eval]
  rw [Finset.sum_eq_single_of_mem ik (Finset.mem_univ _)]
  · rw [if_pos hst, one_mul]; unfold boZCoeff; rw [hst, if_neg (by omega)]
    cases n with
    | zero => exact (gaussExpect_mulT_zero _).symm
    | succ n' => exact (gaussExpect_mulT_succ _ n').symm
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans hst.symm))), zero_mul]
private lemma boEvalPencil_s0_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d n (boPSingle0 d a b s) = s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  have hs : ∀ k, boEvalVec d k (boPSingle0 d a b s).1 =
      s * boEvalVec d k (boBasisVec d a b) := fun k => by
    simp only [boPSingle0, boEvalVec, mul_assoc, ← Finset.mul_sum]
  cases n with
  | zero => rw [boEvalPencil, add_zero, hs, h]
  | succ n' => rw [boEvalPencil, hs, h]; simp only [boEvalVec, boPSingle0, zero_mul,
    Finset.sum_const_zero, add_zero]
private lemma boEvalPencil_s1_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d (n + 1) (boPSingle1 d a b s) =
      s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  simp only [boEvalPencil, boPSingle1, boEvalVec, zero_mul, Finset.sum_const_zero, zero_add,
    mul_assoc, ← Finset.mul_sum]
  exact congrArg (s * ·) h
private lemma boElimB0_sound {d a : ℕ} (ha : a % 2 = 0) (had : a ≤ d) (n : ℕ) :
    gaussExpect (boMonomial d a 0) n = boEvalVec d n (boElimB0 d a) := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [boElimB0, ↓reduceIte, boEvalVec_bv_zero]
  · have hkey := gaussExpect_ibp_monomial d (a - 1) 1 (by omega) n
    simp only [Nat.cast_one, sub_self, zero_mul, show d - (a - 1) - 1 = d - a by omega,
      show a - 1 + 1 = a by omega, show 0 < a - 1 by omega, Nat.one_pos,
      Nat.sub_self, ↓reduceIte, one_mul, show a - 1 - 1 = a - 2 by omega] at hkey
    have ht1 : (if 0 < d - a then ((d - a : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d a 1)) n else 0) =
        ((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1) := by
      by_cases hc : 0 < d - a
      · rw [if_pos hc, boEvalVec_bv_pos ha (by omega) (by omega)]
      · rw [if_neg hc, show d - a = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
    rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 2) (by omega) (by omega) (by omega),
      ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 1) (by omega) (by omega) (by omega)] at hkey
    have hrhs : boEvalVec d n (boElimB0 d a) =
        -(((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1)) -
        ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 2) -
        4 * ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 1) := by
      simp only [boElimB0, if_neg ha0, boEvalVec, sub_mul, Finset.sum_sub_distrib, neg_mul,
        Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hrhs]; linarith
private lemma boElimTM_sound {d a b : ℕ} (ha : a % 2 = 0) (hab : a + b ≤ d) (n : ℕ) :
    gaussExpect (bivMulT (boMonomial d a b)) n = boEvalPencil d n (boElimTM d a b) := by
  unfold boElimTM; by_cases hb : b = 0
  · subst hb; rw [if_pos rfl]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, boEvalPencil, boEvalVec, zero_mul,
      Finset.sum_const_zero, add_zero]
    | succ n' =>
      simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, Finset.sum_const_zero,
        zero_add]
      exact boElimB0_sound ha (by omega) n'
  · rw [if_neg hb, boEvalPencil_s0_pos 1 ha (by omega) hab, one_mul]
private lemma boElimYNoPole_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulY (boMonomial d a b)) n -
      ((b : ℚ) / (1 - (b : ℚ))) * gaussExpect (boMonomial d (a + 1) (b - 1)) n =
      boEvalVec d n (boElimYNoPole d a b) := by
  have hne : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  have hkey := gaussExpect_ibp_monomial d a b hab n
  rw [if_pos (by omega : 0 < a), if_pos (by omega : 0 < b)] at hkey
  have ht1 : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
      gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) =
      ((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) := by
    by_cases hc : 0 < d - a - b
    · rw [if_pos hc, boEvalVec_bv_pos (by omega) (by omega) (by omega)]
    · rw [if_neg hc, show d - a - b = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
  rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega),
    ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b) (by omega) (by omega) (by omega)] at hkey
  have hrhs : boEvalVec d n (boElimYNoPole d a b) = (1 - (b : ℚ))⁻¹ *
      (((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) +
        (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) (b + 1)) +
        4 * (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) b)) := by
    simp only [boElimYNoPole, boEvalVec, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  apply mul_left_cancel₀ hbm1
  rw [hrhs, ← mul_assoc, mul_inv_cancel₀ hbm1, one_mul, mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hbm1]
  linarith
private lemma boElimTYGe2_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n =
      boEvalPencil d n (boElimTYGe2 d a b) := by
  rw [boElimTYGe2, boEvalPencil_add, boEvalPencil_scale, ← boElimTM_sound (by omega) (by omega) n]
  cases n with
  | zero => simp only [gaussExpect_mulT_zero, mul_zero, boEvalPencil, boEvalVec, zero_mul,
    Finset.sum_const_zero, add_zero]
  | succ n' =>
    simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, Finset.sum_const_zero,
      zero_add]
    have h := boElimYNoPole_sound (d := d) ha hb hab n'
    change _ = _ + boEvalVec d n' (boElimYNoPole d a b); linarith
private lemma boElimTY1_sound (d r : ℕ) (hr : 2 * r + 1 < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d (2 * r + 1) 1))) n =
      boEvalPencil d n (boElimTY1 d r) := by
  induction r with
  | zero =>
    have hne : ((d - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [boElimTY1, boEvalPencil_scale, boEvalPencil_add, boEvalPencil_add,
      boEvalPencil_scale, boEvalPencil_scale,
      boEvalPencil_s0_pos 2 (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n]
    cases n with
    | zero => simp only [mul_zero, zero_add, gaussExpect_mulT_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d 0 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d 1 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_neg (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      simp only [Nat.cast_one, sub_self, zero_mul, Nat.sub_zero, Nat.zero_add, one_mul,
        add_zero, Nat.cast_zero, sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]; linarith
  | succ r' ih =>
    set c := 2 * (r' + 1)
    have hne : ((d - c - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [boElimTY1]
    simp only [boEvalPencil_scale, boEvalPencil_add]
    rw [boEvalPencil_s0_pos _ (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n,
      ← boElimTYGe2_sound (by omega) (by omega) (by omega) n, ← ih (by omega)]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, mul_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d c 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d (c + 1) 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_pos (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      rw [show d - (c + 1) - 0 = d - c - 1 by omega, show c + 1 - 1 = c from rfl,
        show c + 1 + 1 = c + 2 from rfl] at h2
      rw [show c - 1 = 2 * r' + 1 by omega] at h1
      simp only [Nat.cast_one, sub_self, zero_mul, Nat.zero_add, Nat.sub_self, one_mul,
        add_zero, Nat.cast_zero, sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) * _ + _ + _) + _)
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) *
        gaussExpect (boMonomial d c 1) n' +
        ((d - c - 1 : ℕ) : ℚ) * gaussExpect (boMonomial d (c + 2) 0) n' +
        4 * ((c + 1 : ℕ) : ℚ) * gaussExpect (boMonomial d c 0) n') +
        ((c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 2)) n' +
        4 * (c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 1)) n'))
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]
      push_cast at h2 ⊢; linarith

private lemma boElimTY_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (h1d : b = 1 → a < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n = boEvalPencil d n (boElimTY d a b) := by
  unfold boElimTY; split_ifs with h1
  · subst h1
    have h := boElimTY1_sound d (a / 2) (by have := h1d rfl; omega) n
    rwa [show 2 * (a / 2) + 1 = a by omega] at h
  · exact boElimTYGe2_sound ha (by omega) hab n
private lemma bivHeat_monomial_mulT2 (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivMulT (bivHeat (boMonomial d a b))) =
      bivAdd (bivAdd (bivAdd
        (if 2 ≤ b then bivScale ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2)
          (bivAdd (bivAdd (bivMulY (bivMulY (boMonomial d a b)))
            (bivScale 2 (bivMulY (boMonomial d (a + 1) (b - 1)))))
            (boMonomial d (a + 2) (b - 2))) else bivZero)
        (if 0 < d - a - b ∧ 0 < b then bivScale (((d - a - b) * b : ℕ) : ℚ)
          (bivAdd (bivMulT (bivMulY (boMonomial d (a + 1) b)))
            (bivMulT (boMonomial d (a + 2) (b - 1)))) else bivZero))
        (if 0 < a ∧ 0 < b then bivAdd
          (bivScale ((a * b : ℕ) : ℚ) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1))))
            (bivMulT (boMonomial d a b))))
          (bivScale (4 * ((a * b : ℕ) : ℚ)) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) b)))
            (bivMulT (boMonomial d a (b - 1))))) else bivZero))
        (bivMulT (bivMulT (bivAdd (bivAdd
          (if 2 ≤ d - a - b then
            bivScale (((d - a - b : ℕ) : ℚ) * ((d - a - b - 1 : ℕ) : ℚ) / 2)
              (boMonomial d (a + 2) b) else bivZero)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            bivAdd (bivAdd (bivScale ca2 (boMonomial d (a - 2) (b + 2)))
              (bivScale (8 * ca2) (boMonomial d (a - 2) (b + 1))))
              (bivScale (16 * ca2) (boMonomial d (a - 2) b)) else bivZero))
          (if 0 < d - a - b ∧ 0 < a then bivAdd
            (bivScale (((d - a - b) * a : ℕ) : ℚ) (boMonomial d a (b + 1)))
            (bivScale (4 * (((d - a - b) * a : ℕ) : ℚ)) (boMonomial d a b))
            else bivZero)))) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, hhu, hhv, hhw⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  let U := bivPow uFactor c; let V := bivPow vFactor a; let W := bivPow wFactor b
  have hU0 : bivHeat uFactor = bivZero := funext₂ hhu
  have hV0 : bivHeat vFactor = bivZero := funext₂ hhv
  have hW0 : bivHeat wFactor = bivZero := funext₂ hhw
  have hm : ∀ (c' a' b' : ℕ), c' = d - a' - b' →
      bivMul (bivMul (bivPow uFactor c') (bivPow vFactor a')) (bivPow wFactor b') =
      boMonomial d a' b' := fun _ _ _ h => by rw [h]; rfl
  have h6 : bivHeat (boMonomial d a b) = bivAdd (bivAdd (bivAdd
      (bivMul (bivMul U V) (bivHeat W))
      (bivMul (bivMul (bivDerivY U) V) (bivDerivY W)))
      (bivMul (bivMul U (bivDerivY V)) (bivDerivY W)))
      (bivAdd (bivAdd (bivMul (bivMul (bivHeat U) V) W) (bivMul (bivMul U (bivHeat V)) W))
        (bivMul (bivMul (bivDerivY U) (bivDerivY V)) W)) := by
    change bivHeat (bivMul (bivMul U V) W) = _
    rw [bivHeat_prod, bivHeat_prod, bivDerivY_mul, bivMul_add_left, bivMul_add_left,
      bivMul_add_left]
    ext x y; simp only [bivAdd]; ring1
  rw [h6, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_)
    (congrArg (fun f => bivMulT (bivMulT f)) (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_))
  · rw [bivHeat_pow_zero hW0, bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hb2 : 2 ≤ b
    · rw [if_pos hb2]; congr 1
      have hww : bivMulT (bivMulT (bivMul (bivDerivY wFactor) (bivDerivY wFactor))) =
          bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) := by
        rw [← bivMul_mulT_left, hdw, ← bivMul_mulT_right, hdw]
      have hww2 : bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) =
          bivAdd (bivAdd (bivMulY (bivMulY (bivMul wFactor wFactor)))
            (bivScale 2 (bivMulY (bivMul wFactor vFactor)))) (bivMul vFactor vFactor) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_mulY_left,
          bivMul_mulY_left, bivMul_mulY_right, bivMul_mulY_right, bivMul_comm vFactor wFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      rw [← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right,
        hww, hww2]
      simp only [bivMul_add_right, bivMul_scale_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor wFactor)) =
          boMonomial d a b := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivPow_succ_r, show b - 1 + 1 = b by omega]; rfl
      have e2 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor vFactor)) =
          boMonomial d (a + 1) (b - 1) := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc (bivMul U V), bivMul_assoc U V vFactor, bivPow_succ_r]
        exact hm c (a + 1) (b - 1) (by omega)
      have e4 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul vFactor vFactor)) =
          boMonomial d (a + 2) (b - 2) := by
        rw [bivMul_comm (bivPow wFactor (b - 2)), ← bivMul_assoc (bivMul U V),
          bivMul_assoc U V, ← bivMul_assoc V vFactor vFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm c (a + 2) (b - 2) (by omega)
      rw [e1, e2, e4]
    · rw [if_neg hb2, show ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp only [CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left,
      bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hcb : 0 < c ∧ 0 < b
    · rw [if_pos hcb]
      have hUV : bivMul (bivMul (bivPow uFactor (c - 1)) vFactor) V =
          bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)) := by
        rw [bivMul_assoc, bivPow_succ_l]
      rw [bivMulT_scale, bivMulT_scale, show ∀ s1 s2 f, bivScale s1 (bivScale s2 f) =
        bivScale (s1 * s2) f from fun _ _ _ => by ext x y; simp only [bivScale, mul_assoc],
        ← Nat.cast_mul]; congr 1
      rw [hUV, ← bivMul_mulT_right (bivMul _ _), ← bivMul_mulT_right (bivPow wFactor (b - 1)),
        hdw, bivMul_add_right, bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right,
        bivMulT_add]
      have e1 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a + 1) b := by
        rw [← bivPow_split wFactor hcb.2]; exact hm (c - 1) (a + 1) b (by omega)
      have e2 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d (a + 2) (b - 1) := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_r]
        exact hm (c - 1) (a + 2) (b - 1) (by omega)
      rw [e1, e2, bivMulT_mulY]
    · rw [if_neg hcb]
      by_cases hc0 : c = 0
      · have h0 : (c : ℚ) = 0 := by simp only [hc0, CharP.cast_eq_zero]
        rw [h0]; ext x y
        simp only [bivScale, zero_mul, bivZero]
      · have h0 : (b : ℚ) = 0 := by simp only [show b = 0 by omega, CharP.cast_eq_zero]
        have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
          bivZero]
        have hmz : bivMulT bivZero = bivZero := by ext _ y; cases y <;> rfl
        rw [h0, htz, hmz, hmz]; ext; simp only [bivScale, bivZero, mul_zero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_right,
      bivMul_scale_left, bivMulT_scale, bivMulT_scale, bivMulT_scale, bivMulT_scale]
    by_cases hab0 : 0 < a ∧ 0 < b
    · rw [if_pos hab0]
      rw [← bivMul_mulT_right (bivMul U _), ← bivMul_mulT_right (bivPow wFactor (b - 1)), hdw,
        bivMul_add_right (bivPow vFactor (a - 1)), bivMul_add_right U, bivMul_add_left,
        bivMul_add_right (bivPow wFactor (b - 1)), bivMul_add_right, bivMul_add_right,
        bivMul_scale_right (4 : ℚ), bivMul_scale_right (4 : ℚ), bivMul_scale_left (4 : ℚ),
        bivMul_scale_left (4 : ℚ), bivMul_mulY_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) (b + 1) := by
        rw [← bivPow_split wFactor hab0.2, bivMul_assoc U, bivMul_assoc, bivPow_succ_l,
          ← bivMul_assoc U]
        exact hm c (a - 1) (b + 1) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a b := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, bivMul_assoc U, bivMul_assoc,
          ← bivMul_assoc wFactor vFactor, bivMul_comm wFactor vFactor, bivMul_assoc vFactor,
          bivMul_comm wFactor, ← bivPow_split wFactor hab0.2,
          ← bivMul_assoc (bivPow vFactor (a - 1)) vFactor,
          ← bivPow_split vFactor hab0.1, ← bivMul_assoc U]
        exact hm c a b rfl
      have e3 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) b := by
        rw [← bivPow_split wFactor hab0.2, bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc U uFactor, bivPow_succ_r]
        exact hm (c + 1) (a - 1) b (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a (b - 1) := by
        rw [bivMul_comm (bivPow vFactor (a - 1)) uFactor, ← bivMul_assoc U uFactor,
          bivPow_succ_r, bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c + 1)), ← bivPow_split vFactor hab0.1]
        exact hm (c + 1) a (b - 1) (by omega)
      rw [e1, e2, e3, e4]; simp only [bivMulT_add, bivMulT_scale, bivMulT_mulY]
      ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hab0]
      by_cases ha0 : a = 0
      · have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
        bivZero]
        rw [show (a : ℚ) = 0 by simp only [ha0, CharP.cast_eq_zero],
          htz]; ext _ y; cases y <;> simp only [bivScale, bivZero, mul_zero]
      · rw [show (b : ℚ) = 0 by
        simp only [show b = 0 by omega,
        CharP.cast_eq_zero]]; ext; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hU0, hdu, bivMul_scale_left, bivMul_scale_left]
    by_cases hc2 : 2 ≤ c
    · rw [if_pos hc2]; congr 1
      rw [bivMul_assoc (bivPow uFactor (c - 2)), bivMul_assoc vFactor vFactor V,
        bivPow_succ_l, bivPow_succ_l]
      exact hm (c - 2) (a + 2) b (by omega)
    · rw [if_neg hc2, show ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show c = 0 ∨ c = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hV0, hdv, bivMul_scale_right, bivMul_scale_left]
    by_cases ha2 : 2 ≤ a
    · rw [if_pos ha2]
      have hsq : bivMul (bivAdd wFactor (bivScale 4 uFactor))
          (bivAdd wFactor (bivScale 4 uFactor)) =
          bivAdd (bivAdd (bivMul wFactor wFactor)
            (bivScale 8 (bivMul uFactor wFactor)))
            (bivScale 16 (bivMul uFactor uFactor)) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_scale_left,
          bivMul_scale_right, bivMul_scale_left, bivMul_scale_right,
          bivMul_comm wFactor uFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      have hlin : ∀ X Y Z : BivSeries,
          bivMul (bivMul U (bivMul (bivPow vFactor (a - 2))
            (bivAdd (bivAdd X (bivScale 8 Y)) (bivScale 16 Z)))) W =
          bivAdd (bivAdd (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) X)) W)
            (bivScale 8 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Y)) W)))
            (bivScale 16 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Z)) W)) := by
        intros; simp only [bivMul_add_right, bivMul_add_left, bivMul_scale_right,
          bivMul_scale_left]
      rw [hsq, hlin]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul wFactor wFactor))) W =
          boMonomial d (a - 2) (b + 2) := by
        rw [bivMul_assoc U, bivMul_assoc, ← bivMul_assoc U, bivMul_assoc wFactor wFactor W,
          bivPow_succ_l, bivPow_succ_l]
        exact hm c (a - 2) (b + 2) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor wFactor))) W =
          boMonomial d (a - 2) (b + 1) := by
        rw [← bivMul_assoc (bivPow vFactor (a - 2)) uFactor,
          bivMul_comm (bivPow vFactor (a - 2)) uFactor, ← bivMul_assoc U,
          ← bivMul_assoc U uFactor, bivPow_succ_r,
          bivMul_assoc (bivMul (bivPow uFactor (c + 1)) (bivPow vFactor (a - 2))),
          bivPow_succ_l]
        exact hm (c + 1) (a - 2) (b + 1) (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor uFactor))) W =
          boMonomial d (a - 2) b := by
        rw [bivMul_comm (bivPow vFactor (a - 2)), ← bivMul_assoc U,
          ← bivMul_assoc U uFactor uFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm (c + 2) (a - 2) b (by omega)
      rw [e1, e2, e4]; ext x y; simp only [bivAdd, bivScale]; ring1
    · rw [if_neg ha2, show ((a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show a = 0 ∨ a = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, hdv, bivMul_scale_left, bivMul_scale_right,
      bivMul_scale_left, bivMul_scale_left]
    by_cases hca : 0 < c ∧ 0 < a
    · rw [if_pos hca, bivMul_add_right (bivPow vFactor (a - 1)),
        bivMul_add_right (bivMul (bivPow uFactor (c - 1)) vFactor), bivMul_add_left,
        bivMul_scale_right, bivMul_scale_right, bivMul_scale_left]
      have e1 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) W = boMonomial d a (b + 1) := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          ← bivMul_assoc (bivPow uFactor (c - 1)),
          bivMul_assoc (bivMul (bivPow uFactor (c - 1)) _), bivPow_succ_l]
        exact hm (c - 1) a (b + 1) (by omega)
      have e2 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) W = boMonomial d a b := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          bivMul_comm (bivPow vFactor a) uFactor, ← bivMul_assoc (bivPow uFactor (c - 1)) uFactor,
          ← bivPow_split uFactor hca.1]
        exact hm c a b rfl
      rw [e1, e2]; ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hca]
      by_cases hc0 : c = 0
      · ext x y; simp only [bivScale, hc0, CharP.cast_eq_zero, zero_tsub, zero_mul, bivZero]
      · have ha0 : a = 0 := by omega
        ext x y; simp only [bivScale, ha0, CharP.cast_eq_zero, zero_tsub, zero_mul, mul_zero,
          bivZero]
private lemma boZCoeff_zero_pos {d : ℕ} {j : Fin (boRank d)} (h : boStateAt d j ≠ (0, 0)) :
    boZCoeff d j 0 = 0 := by
  simp only [boZCoeff]
  rw [if_neg (fun ⟨e1, e2⟩ => h (Prod.ext e1 e2))]
private lemma boEvalVec_zero_of_bv0 {d : ℕ} {v : Fin (boRank d) → ℚ}
    (hv : v ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
      zero_le]⟩ = 0) : boEvalVec d 0 v = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
    List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
  · subst hj; rw [hv, zero_mul]
  · rw [boZCoeff_zero_pos (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      mul_zero]
private lemma boZCoeff_recurrence (d : ℕ) (hd : 2 ≤ d) (i : Fin (boRank d)) (n : ℕ) :
    (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boA0 d i, boA1 d i) := by
  set a := (boStateAt d i).1; set b := (boStateAt d i).2
  have hmem : (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) :=
    (mem_boStates_iff d a b).1 (boStateAt_mem d i)
  have hhi : boStateAt d i = (a, b) := Prod.mk.eta.symm
  change (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boRowPencil d a b)
  rcases hmem with ⟨ha0, hb0⟩ | ⟨hev, hb1, hab⟩
  · rw [boRowPencil, if_pos ⟨ha0, hb0⟩, boEvalPencil_scale, ← boElimTM_sound (by omega) hd n]
    cases n with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, gaussExpect_mulT_zero, mul_zero]
    | succ n' =>
      rw [gaussExpect_mulT_succ]; unfold boZCoeff; rw [hhi, if_pos ⟨ha0, hb0⟩,
        (gaussExpect_ibp_and_ito _).2.2]
      rcases factor_differential_closure with ⟨hdu, _, _, hhu, _, _⟩
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
      have hm2 : bivMul (bivPow uFactor (d - 2)) (bivMul vFactor vFactor) = boMonomial d 2 0 := by
        unfold boMonomial; rw [Nat.sub_zero, bivMul_one_right]; congr 1
        rw [← bivPow_succ_l, ← bivPow_succ_l, bivMul_one_right]
      rw [hm0, bivHeat_pow_zero (funext₂ hhu), hdu, hm2, gaussExpect_scale]
  · have hn0 : ¬(a = 0 ∧ b = 0) := fun ⟨_, h⟩ => by omega
    have hb0 : 0 < b := by omega
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      rw [boEvalPencil, add_zero]; symm; refine boEvalVec_zero_of_bv0 ?_
      let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
        List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
        List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
        zero_le]⟩
      have hlt0 : ∀ a' b', 1 ≤ b' → boBasisVec d a' b' i0 = 0 := fun a' b' h1 => by
        rw [boBasisVec_eval, boStateAt_zero,
          if_neg (by intro e; have := congrArg Prod.snd e; omega)]
      have hty0 : ∀ a' b', a' % 2 = 1 → 1 ≤ b' → a' + b' ≤ d → (b' = 1 → a' < d) →
          (boElimTY d a' b').1 i0 = 0 := by
        intro a' b' ho h1 hle h1d
        have hs := boElimTY_sound (d := d) ho h1 hle h1d 0
        simp only [gaussExpect_mulT_zero, boEvalPencil, add_zero] at hs
        have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
          unfold boElimTM; split_ifs with hy; · rfl
          · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
        unfold boElimTY; split_ifs with he1
        · generalize a' / 2 = r; clear * - hlt0 htm0
          induction r with
          | zero => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, zero_add, neg_mul,
            Std.le_refl, hlt0, mul_zero, htm0, add_zero, neg_zero]
          | succ r ih => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, Nat.cast_add,
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zero_add, boElimTYGe2, Nat.add_one_sub_one,
            add_zero, neg_mul, Std.le_refl, hlt0, mul_zero, htm0, ih, neg_zero]
        · simp only [boElimTYGe2, boPAdd, boPScale, add_zero, htm0, mul_zero]
      have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
        unfold boElimTM; split_ifs with hy; · rfl
        · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
      unfold boRowPencil; rw [if_neg hn0]
      have hhd0 : 2 ≤ b → (if b = 2 then boElimB0 d (a + 2) else fun j =>
          ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j) i0 = 0 := by
        intro hb2; split_ifs with he2
        · dsimp only [boElimB0]; rw [if_neg (by omega), hlt0 _ _ (by omega),
            hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
        · dsimp only [boElimYNoPole]
          rw [hlt0 _ _ (by omega), hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
      repeat first
        | rw [show ∀ u v, (boPAdd d u v).1 i0 = u.1 i0 + v.1 i0 from fun _ _ => rfl]
        | rw [show ∀ s u, (boPScale d s u).1 i0 = s * u.1 i0 from fun _ _ => rfl]
      dsimp only
      have hz : ∀ x y : ℚ, x = 0 → y = 0 → x + y = 0 := fun _ _ hx hy => by rw [hx, hy, add_zero]
      refine hz _ _ (hz _ _ (hz _ _ (hz _ _ (by simp only [boPSingle0, one_mul,
        hlt0 a b hb1]) ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2]; dsimp only [boPAdd]; rw [hhd0 hb2, mul_zero]
          have q1 : (if 0 < d - a - b then boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d).1 i0 = 0 := by
            by_cases hc : 0 < d - a - b
            · rw [if_pos hc]; simp only [boPScale,
              hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero]
            · rw [if_neg hc]; rfl
          have q2 : (if 0 < a then boPAdd d (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
              (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 * (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ))
              (boElimTY d (a - 1) b)) else boPZero d).1 i0 = 0 := by
            by_cases ha : 0 < a
            · rw [if_pos ha]; simp only [boPAdd, boPScale,
              hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero,
              hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), add_zero]
            · rw [if_neg ha]; rfl
          dsimp only [boPAdd] at q2; rw [q1, q2]; simp only [boPSingle0, hlt0 a b hb1, mul_zero,
            add_zero]
        · rw [if_neg hb2]; rfl
      · by_cases hc : 0 < d - a - b
        · rw [if_pos hc]
          simp only [boPAdd, boPScale, Nat.cast_mul,
            hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero, htm0, add_zero]
        · rw [if_neg hc]; rfl
      · by_cases ha : 0 < a
        · rw [if_pos ha]; simp only [boPAdd, boPScale, Nat.cast_mul, boPSingle0, add_zero,
          hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero, hlt0 a b hb1,
          hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), htm0]
        · rw [if_neg ha]; rfl
      · have hz1 : ∀ x y z : ℚ, x = 0 → y = 0 → z = 0 → x + y + z = 0 :=
          fun _ _ _ h1 h2 h3 => by rw [h1, h2, h3, add_zero, add_zero]
        refine hz1 _ _ _ ?_ ?_ ?_ <;> (split_ifs <;> simp only [boPSingle1, boPZero, boPAdd,
          add_zero, Nat.cast_mul])
    | succ n' =>
      have hlhs : ((n' + 1 : ℕ) : ℚ) * boZCoeff d i (n' + 1) =
          boEvalPencil d (n' + 1) (boPSingle0 d a b 1) +
            gaussExpect (bivMulT (bivMulT (bivHeat (boMonomial d a b)))) (n' + 1) := by
        rw [boEvalPencil_s0_pos 1 hev hb1 hab, one_mul, gaussExpect_mulT_succ]
        unfold boZCoeff; rw [hhi, if_neg hn0]
        cases n' with
        | zero =>
          dsimp only; rw [gaussExpect_mulT_succ]
          have hz0 : gaussExpect (bivMulT (bivHeat (boMonomial d a b))) 0 = 0 := by
            simp only [gaussExpect, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
              Finset.sum_const_zero]
          rw [hz0, add_zero, Nat.zero_add, Nat.cast_one, one_mul]
        | succ n'' =>
          dsimp only; rw [gaussExpect_mulT_succ, gaussExpect_mulT_succ]
          have h := (gaussExpect_ibp_and_ito (boMonomial d a b)).2.2 n''
          push_cast at h ⊢; linarith
      rw [hlhs, bivHeat_monomial_mulT2 d a b hab, gaussExpect_add, gaussExpect_add,
        gaussExpect_add]
      unfold boRowPencil; rw [if_neg hn0]
      dsimp only; rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
      simp only [← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2, if_pos hb2, gaussExpect_scale, gaussExpect_add, gaussExpect_add,
            gaussExpect_scale]
          rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
          have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
            have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
            linarith
          have hsq := gaussExpect_mulY2_monomial d a b hab hb1 n'
          have hsc : ∀ q, q = (1 - (b : ℚ))⁻¹ * ((1 - (b : ℚ)) * q) :=
            fun q => by rw [← mul_assoc, inv_mul_cancel₀ hbm1, one_mul]
          have heq1 : gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1) +
              2 * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
              gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
              ((if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) +
                (1 - (b : ℚ))⁻¹ * gaussExpect (bivMulT (boMonomial d a b)) (n' + 1)) +
              ((if 0 < d - a - b then (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0) +
               (if 0 < a then (1 - (b : ℚ))⁻¹ * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                  (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0)) := by
            have hhead : ((b : ℚ) / (1 - (b : ℚ)) + 2) *
                gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
                gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
                if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1)) := by
              have hcoef : (b : ℚ) / (1 - (b : ℚ)) + 2 = (2 - (b : ℚ)) / (1 - (b : ℚ)) := by
                rw [div_add' _ _ _ hbm1, div_eq_div_iff hbm1 hbm1]; ring1
              rw [hcoef]; split_ifs with he2
              · rw [he2]; norm_num1; simp only [zero_mul, zero_add]
                exact boElimB0_sound (by omega) (by omega) (n' + 1)
              · rw [← boElimYNoPole_sound (by omega) (by omega) (by omega) (n' + 1),
                  show b - 1 - 1 = b - 2 by omega, show a + 1 + 1 = a + 2 by omega]
                have h2b : (1 : ℚ) - ((b - 1 : ℕ) : ℚ) = 2 - (b : ℚ) := by
                  rw [Nat.cast_sub (by omega)]; push_cast; ring1
                have h2b0 : (2 : ℚ) - (b : ℚ) ≠ 0 := by
                  have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (show 3 ≤ b by omega)
                  linarith
                have hbc : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
                  rw [Nat.cast_sub (by omega)]; simp only [Nat.cast_one]
                rw [h2b, hbc]; apply mul_left_cancel₀ hbm1
                simp only [div_eq_mul_inv, mul_add, mul_sub]
                have e1 := mul_inv_cancel₀ hbm1; have e2 := mul_inv_cancel₀ h2b0
                set X1 := gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1)
                set X2 := gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1)
                calc (1 - (b : ℚ)) * ((2 - (b : ℚ)) * (1 - (b : ℚ))⁻¹ * X1) + (1 - (b : ℚ)) * X2
                    = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1) +
                      (1 - (b : ℚ)) * X2 := by ring1
                  _ = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1 -
                      ((2 - (b : ℚ)) * (2 - (b : ℚ))⁻¹) * ((b : ℚ) - 1) * X2) := by
                      rw [e1, e2]; ring1
                  _ = _ := by ring1
            have hc_eq : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n' + 1) else 0) =
                if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0 := by
              split_ifs with hc; · rw [boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            have ha_eq : (if 0 < a then (a : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n' + 1) +
                4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n' + 1)
                else 0) = if 0 < a then (a : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                4 * (a : ℚ) * boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0 := by
              split_ifs with ha
              · rw [boElimTY_sound (by omega) (by omega) (by omega) (by omega),
                  boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            rw [hc_eq, ha_eq] at hsq
            rw [gaussExpect_mulT_succ, ← hhead,
              hsc (gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1)), hsq]
            split_ifs <;> (simp only [div_eq_mul_inv]; ring1)
          rw [heq1, boEvalPencil_s0_pos _ hev hb1 hab]
          set cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
          have hhd_ev : boEvalPencil d (n' + 1) (fun j => cb2 *
              (if b = 2 then boElimB0 d (a + 2) else fun k => ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                boElimYNoPole d (a + 1) (b - 1) k) j, fun _ => 0) =
              cb2 * (if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) := by
            split_ifs <;> simp only [boEvalPencil, boEvalVec, mul_assoc, ← Finset.mul_sum, zero_mul,
              Finset.sum_const_zero, add_zero]
          rw [hhd_ev]
          by_cases hc : 0 < d - a - b <;> by_cases ha : 0 < a <;>
            simp only [hc, ha, ↓reduceIte, boEvalPencil_add, boEvalPencil_scale,
              boEvalPencil_zero] <;> ring1
        · rw [if_neg hb2, if_neg hb2, gaussExpect_zero, boEvalPencil_zero]
      · by_cases hc : 0 < d - a - b
        · simp only [hc, hb0, and_self, ↓reduceIte, gaussExpect_scale, gaussExpect_add,
            boEvalPencil_add, boEvalPencil_scale,
            boElimTY_sound (d := d) (a := a + 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a + 2) (b := b - 1) (by omega) (by omega)]; ring1
        · simp only [hc, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · by_cases ha : 0 < a
        · simp only [ha, hb0, and_self, ↓reduceIte, gaussExpect_add, gaussExpect_scale,
            boEvalPencil_add, boEvalPencil_scale, boEvalPencil_s0_pos _ hev hb1 hab,
            boElimTY_sound (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega)
              (by omega),
            boElimTY_sound (d := d) (a := a - 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a) (b := b - 1) hev (by omega)]; ring1
        · simp only [ha, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · rw [gaussExpect_mulT_succ, bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
          boEvalPencil_add, boEvalPencil_add]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · by_cases hc2 : 2 ≤ d - a - b
          · rw [if_pos hc2, if_pos hc2, bivMulT_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg hc2, if_neg hc2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases ha2 : 2 ≤ a
          · rw [if_pos ha2, if_pos ha2]
            rw [bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
              boEvalPencil_add, boEvalPencil_add]
            simp only [bivMulT_scale, gaussExpect_scale]
            rw [boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg ha2, if_neg ha2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases hca : 0 < d - a - b ∧ 0 < a
          · rw [if_pos hca, if_pos hca, bivMulT_add, gaussExpect_add, boEvalPencil_add,
              bivMulT_scale, bivMulT_scale, gaussExpect_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ hev (by omega) (by omega),
              boEvalPencil_s1_pos _ hev hb1 hab]
          · rw [if_neg hca, if_neg hca, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
/-- All-dimension Birkhoff-Okubo differential system `t Z_d'(t) = (A_0^{(d)} + t A_1^{(d)}) Z_d(t)`
in `Q[[t]]^{m(d)}`, with initial vector `Z_d(0) = e_0` and first component `egfSeries d`. -/
private theorem boZ_birkhoff_okubo (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d),
      PowerSeries.constantCoeff (boZ d i) = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d),
      boStateAt d i = (0, 0) → boZ d i = egfSeries d) ∧
    (∀ i : Fin (boRank d),
      PowerSeries.X * PowerSeries.derivative ℚ (boZ d i) =
        ∑ j : Fin (boRank d),
          (PowerSeries.C (boA0 d i j) + PowerSeries.C (boA1 d i j) * PowerSeries.X) *
            boZ d j) := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i => ?_⟩
  · rw [boZ, PowerSeries.constantCoeff_mk]
    by_cases h0 : i.val = 0
    · have hie : i = ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ := Fin.ext h0
      rw [if_pos h0, hie, boZCoeff, boStateAt_zero, if_pos ⟨rfl, rfl⟩]
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
      have hs := hubbard_stratonovich_egf d 0
      rw [hm0, ← hs]
      have he0 : excursions d 0 = 1 := by
        rw [excursions, Fintype.card_eq_one_iff]
        exact ⟨⟨fun x => x.elim0, fun _ => rfl⟩,
          fun ⟨w, _⟩ => Subtype.ext (funext fun x => x.elim0)⟩
      simp only [he0, Nat.cast_one, Nat.factorial_zero, ne_eq, one_ne_zero, not_false_eq_true,
        div_self]
    · have hne : boStateAt d i ≠ (0, 0) := fun he =>
        h0 (congrArg Fin.val (boStateAt_inj d (he.trans (boStateAt_zero d).symm)))
      rw [if_neg h0, boZCoeff_zero_pos hne]
  · ext n; rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    unfold boZCoeff; rw [hi,
      if_pos ⟨rfl, rfl⟩, hubbard_stratonovich_egf]
    unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
  · ext n
    have hrec := boZCoeff_recurrence d hd i n
    have hlhs : (PowerSeries.coeff n) (PowerSeries.X * PowerSeries.derivative ℚ (boZ d i)) =
        (n : ℚ) * boZCoeff d i n := by
      cases n with
      | zero => simp only [PowerSeries.coeff_zero_X_mul, CharP.cast_eq_zero, zero_mul]
      | succ n' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, boZ, PowerSeries.coeff_mk]
        push_cast; ring1
    rw [hlhs, hrec, map_sum]
    cases n with
    | zero =>
      simp only [boEvalPencil, boEvalVec, add_zero, boZ, add_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
    | succ n' =>
      simp only [boEvalPencil, boEvalVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
        mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X, boZ, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
/-- All-dimension invertible first-order sparse matrix recurrence
`(n I - A_0^{(d)}) w_d(n) = n A_1^{(d)} w_d(n - 1)` with `w_d(0) = e_0` and
`w_{d, 0}(n) = a_d(n)`. -/
private theorem boVec_matrix_recurrence (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d), boVec d 0 i = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d), ∀ n : ℕ,
      boStateAt d i = (0, 0) → boVec d n i = (excursions d n : ℚ)) ∧
    (∀ n : ℕ, ∀ i : Fin (boRank d),
      ((n + 1 : ℕ) : ℚ) * boVec d (n + 1) i -
        ∑ j : Fin (boRank d), boA0 d i j * boVec d (n + 1) j =
      ((n + 1 : ℕ) : ℚ) * ∑ j : Fin (boRank d), boA1 d i j * boVec d n j) := by
  rcases boZ_birkhoff_okubo d hd with ⟨h0, hegf, _⟩
  refine ⟨fun i => ?_, fun i n hi => ?_, fun n i => ?_⟩
  · have := h0 i; rw [boZ, PowerSeries.constantCoeff_mk] at this
    simp only [boVec, Nat.factorial_zero, Nat.cast_one, this, mul_ite, mul_one, mul_zero]
  · have hc := congrArg (PowerSeries.coeff n) (hegf i hi)
    rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [boVec, hc, mul_div_cancel₀ _ hfn]
  · have hrec := boZCoeff_recurrence d hd i (n + 1)
    simp only [boEvalPencil, boEvalVec] at hrec
    have hf : (Nat.factorial (n + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (Nat.factorial n : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have hmul := congrArg ((Nat.factorial (n + 1) : ℚ) * ·) hrec
    simp only [boVec, Finset.mul_sum] at hmul ⊢
    have hs0 : (∑ j : Fin (boRank d), boA0 d i j *
        ((Nat.factorial (n + 1) : ℚ) * boZCoeff d j (n + 1))) =
        (Nat.factorial (n + 1) : ℚ) * ∑ j, boA0 d i j * boZCoeff d j (n + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring1
    have hs1 : (∑ j : Fin (boRank d), ((n + 1 : ℕ) : ℚ) *
        (boA1 d i j * ((Nat.factorial n : ℚ) * boZCoeff d j n))) =
        (Nat.factorial (n + 1) : ℚ) * ∑ j, boA1 d i j * boZCoeff d j n := by
      rw [hf, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring1
    rw [hs0, hs1]; linarith
/-- All-dimension formal Laplace Fuchsian system
`(I - (X / S_d) A_1^{(d)}) (X W_d'(X) + W_d(X)) = (A_0^{(d)} + I) W_d(X)` in `Q[[X]]^{m(d)}`,
with `W_d(0) = e_0` and `W_{d, 0}(X) = greenSeries d`. -/
private theorem boW_fuchsian_ode (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d),
      PowerSeries.constantCoeff (boW d i) = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d),
      boStateAt d i = (0, 0) → boW d i = greenSeries d) ∧
    (∀ i : Fin (boRank d),
      (PowerSeries.X * PowerSeries.derivative ℚ (boW d i) + boW d i) -
        PowerSeries.C ((stepCount d : ℚ)⁻¹) * PowerSeries.X *
          (∑ j : Fin (boRank d), PowerSeries.C (boA1 d i j) *
            (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j)) =
      ∑ j : Fin (boRank d),
        PowerSeries.C (boA0 d i j + if i = j then 1 else 0) * boW d j) := by
  rcases boVec_matrix_recurrence d hd with ⟨hw0, hwe, hwr⟩
  have hS : (stepCount d : ℚ) ≠ 0 := by
    have : 0 < stepCount d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact Nat.cast_ne_zero.2 (by omega)
  have hth : ∀ (j : Fin (boRank d)) (n : ℕ),
      (PowerSeries.coeff n) (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j) =
        ((n + 1 : ℕ) : ℚ) * boVec d n j / (stepCount d : ℚ) ^ n := by
    intro j n; rw [map_add, boW, PowerSeries.coeff_mk]
    cases n with
    | zero => simp only [PowerSeries.coeff_zero_X_mul, pow_zero, div_one, zero_add, Nat.cast_one,
      one_mul]
    | succ n' =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      rw [PowerSeries.coeff_mk]
      push_cast; ring1
  refine ⟨fun i => by rw [boW, PowerSeries.constantCoeff_mk]; simp only [hw0 i, pow_zero, div_one],
    fun i hi => by ext n; simp only [boW, PowerSeries.coeff_mk, hwe i n hi, greenSeries],
      fun i => ?_⟩
  ext n; rw [map_sub, map_sum, hth]
  cases n with
  | zero =>
    have hc0 : (PowerSeries.coeff 0) (PowerSeries.C ((stepCount d : ℚ)⁻¹) * PowerSeries.X *
        ∑ j, PowerSeries.C (boA1 d i j) *
          (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j)) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
    rw [hc0, sub_zero]
    have ha00 : boA0 d i ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ = 0 := by
      have hz := boZCoeff_recurrence d hd i 0
      rcases boZ_birkhoff_okubo d hd with ⟨hz0, _, _⟩
      simp only [Nat.cast_zero, zero_mul, boEvalPencil, add_zero, boEvalVec] at hz
      rw [Finset.sum_eq_single_of_mem ⟨0, by simp only [boRank, boStates, List.length_cons,
        List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
        List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
        zero_le]⟩ (Finset.mem_univ _)] at hz
      · have h1 := hz0 ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
        List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
        smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
        rw [boZ, PowerSeries.constantCoeff_mk, if_pos rfl] at h1
        rw [h1, mul_one] at hz; exact hz.symm
      · intro j _ hj
        have h1 := hz0 j
        rw [boZ, PowerSeries.constantCoeff_mk, if_neg (fun h => hj (Fin.ext h))] at h1
        rw [h1, mul_zero]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, div_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, boW, PowerSeries.constantCoeff_mk, hw0]
    let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
      List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
      List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)]
    · simp only [i0, ↓reduceIte, mul_one, ha00, zero_add]
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos (Fin.ext hi)]
      · rw [if_neg hi, if_neg (fun h => hi (congrArg Fin.val h))]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hne, ↓reduceIte, mul_zero]
  | succ n' =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [PowerSeries.coeff_C_mul, hth]
    simp only [boW, PowerSeries.coeff_mk]
    have hr := hwr n' i
    have hSn : (stepCount d : ℚ) ^ (n' + 1) = (stepCount d : ℚ) * (stepCount d : ℚ) ^ n' :=
      pow_succ' _ _
    have h1 : (∑ j : Fin (boRank d), (boA0 d i j + if i = j then 1 else 0) *
        (boVec d (n' + 1) j / (stepCount d : ℚ) ^ (n' + 1))) =
        ((∑ j, boA0 d i j * boVec d (n' + 1) j) + boVec d (n' + 1) i) /
          (stepCount d : ℚ) ^ (n' + 1) := by
      simp_rw [add_mul, div_eq_mul_inv]
      rw [Finset.sum_add_distrib]; simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [← add_mul]; congr 1; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have h2 : (stepCount d : ℚ)⁻¹ * (∑ j : Fin (boRank d),
        boA1 d i j * (((n' + 1 : ℕ) : ℚ) * boVec d n' j / (stepCount d : ℚ) ^ n')) =
        (((n' + 1 : ℕ) : ℚ) * ∑ j, boA1 d i j * boVec d n' j) /
          (stepCount d : ℚ) ^ (n' + 1) := by
      rw [hSn, div_eq_mul_inv, mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [div_eq_mul_inv]; ring1
    rw [h1, h2, ← sub_div]; congr 1
    have hrc : ((n' + 1 + 1 : ℕ) : ℚ) = ((n' + 1 : ℕ) : ℚ) + 1 := by push_cast; rfl
    rw [hrc]; linarith

private noncomputable def zL1 (q : Polynomial ℤ) : ℕ := ∑ i ∈ q.support, (q.coeff i).natAbs
private lemma zL1_le (q : Polynomial ℤ) (s : Finset ℕ) (h : q.support ⊆ s) :
    zL1 q = ∑ i ∈ s, (q.coeff i).natAbs :=
  Finset.sum_subset h fun _ _ hx => by simp only [Polynomial.notMem_support_iff.1 hx,
    Int.natAbs_zero]
private noncomputable def ipL1 (p : Polynomial ℚ) (B : ℕ) : Prop :=
  ∃ q : Polynomial ℤ, p = q.map (Int.castRingHom ℚ) ∧ zL1 q ≤ B
private lemma ip_zero : ipL1 0 0 := ⟨0, by simp only [Polynomial.map_zero], by simp only [zL1,
  Polynomial.support_zero, Polynomial.coeff_zero, Int.natAbs_zero, Finset.sum_const_zero,
  Std.le_refl]⟩
private lemma ip_one : ipL1 1 1 := ⟨1, by simp only [Polynomial.map_one], by
  simpa only [zL1, Polynomial.coeff_one, Finset.sum_singleton, ↓reduceIte, isUnit_one,
    Int.natAbs_of_isUnit] using (show ∑ i ∈ (1 : Polynomial ℤ).support,
    ((1 : Polynomial ℤ).coeff i).natAbs ≤ ∑ i ∈ ({0} : Finset ℕ),
    ((1 : Polynomial ℤ).coeff i).natAbs from Finset.sum_le_sum_of_subset fun i hi => by
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_one] at hi
      simp only [Finset.mem_singleton]; split_ifs at hi with h <;> [exact h; exact absurd rfl hi])⟩
private lemma ip_mono {p B₁ B₂} (h : ipL1 p B₁) (hle : B₁ ≤ B₂) : ipL1 p B₂ :=
  let ⟨q, hq, hb⟩ := h; ⟨q, hq, le_trans hb hle⟩
private lemma ip_C (z : ℤ) : ipL1 (Polynomial.C (z : ℚ)) z.natAbs :=
  ⟨Polynomial.C z, by simp only [map_intCast, eq_intCast, Polynomial.map_intCast], by
    have hs : (Polynomial.C z).support ⊆ {0} := fun i hi => by
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_C] at hi
      rw [Finset.mem_singleton]; split_ifs at hi with h
      · exact h
      · exact absurd rfl hi
    simpa only [zL1, eq_intCast, ge_iff_le, Finset.sum_singleton, Polynomial.intCast_coeff_zero,
      Int.cast_eq] using
      Finset.sum_le_sum_of_subset (f := fun i => ((Polynomial.C z).coeff i).natAbs) hs⟩
private lemma ip_X : ipL1 Polynomial.X 1 :=
  ⟨Polynomial.X, by simp only [Polynomial.map_X], by
    rw [zL1, Polynomial.support_X]
    simp only [Finset.sum_singleton, Polynomial.coeff_X_one, isUnit_one, Int.natAbs_of_isUnit,
      Std.le_refl]⟩
private lemma ip_neg {p B} (h : ipL1 p B) : ipL1 (-p) B :=
  let ⟨q, hq, hb⟩ := h; ⟨-q, by simp only [hq, Polynomial.map_neg], by
    simpa only [zL1,
    Polynomial.support_neg, Polynomial.coeff_neg, Int.natAbs_neg] using hb⟩
private lemma ip_add {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ + p₂) (B₁ + B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  let s := q₁.support ∪ q₂.support
  refine ⟨q₁ + q₂, by simp only [Polynomial.map_add], ?_⟩
  calc zL1 (q₁ + q₂) ≤ ∑ i ∈ s, ((q₁ + q₂).coeff i).natAbs :=
        Finset.sum_le_sum_of_subset Polynomial.support_add
    _ ≤ ∑ i ∈ s, ((q₁.coeff i).natAbs + (q₂.coeff i).natAbs) :=
        Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact Int.natAbs_add_le _ _
    _ = zL1 q₁ + zL1 q₂ := by
        rw [Finset.sum_add_distrib, ← zL1_le q₁ s Finset.subset_union_left,
          ← zL1_le q₂ s Finset.subset_union_right]
    _ ≤ B₁ + B₂ := Nat.add_le_add b₁ b₂
private lemma ip_sub {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ - p₂) (B₁ + B₂) := by rw [sub_eq_add_neg]; exact ip_add h₁ (ip_neg h₂)
private lemma ip_mul {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ * p₂) (B₁ * B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  refine ⟨q₁ * q₂, by simp only [Polynomial.map_mul], ?_⟩
  let N := q₁.natDegree + q₂.natDegree + 1
  have hs1 : q₁.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.2 (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  have hs2 : q₂.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.2 (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  have hsm : (q₁ * q₂).support ⊆ Finset.range N := fun i hi => Finset.mem_range.2 (by
    have := le_trans (Polynomial.le_natDegree_of_mem_supp i hi) Polynomial.natDegree_mul_le; omega)
  calc zL1 (q₁ * q₂) ≤ ∑ k ∈ Finset.range N, ((q₁ * q₂).coeff k).natAbs :=
        Finset.sum_le_sum_of_subset hsm
    _ ≤ ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1),
          (q₁.coeff i).natAbs * (q₂.coeff (k - i)).natAbs :=
        Finset.sum_le_sum fun k _ => by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have : ∀ (t : Finset ℕ) (g : ℕ → ℤ),
              (∑ x ∈ t, g x).natAbs ≤ ∑ x ∈ t, (g x).natAbs := fun t g =>
            Finset.induction_on t (by simp only [Finset.sum_empty, Int.natAbs_zero,
              Std.le_refl]) fun a u ha ih => by
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
          exact le_trans (this _ _) (Finset.sum_le_sum fun _ _ => by rw [Int.natAbs_mul])
    _ ≤ (∑ i ∈ Finset.range N, (q₁.coeff i).natAbs) *
          (∑ j ∈ Finset.range N, (q₂.coeff j).natAbs) := by
        rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
        refine le_trans (le_of_eq (Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1 - x.2))
          (fun ⟨k, a⟩ hx => by
            rcases Finset.mem_sigma.1 hx with ⟨hk, ha⟩
            have := Finset.mem_range.1 hk; have := Finset.mem_range.1 ha
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
              Finset.mem_range.2 (by omega)⟩, by omega⟩)
          (fun ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ he => by
            dsimp only at he; rcases Prod.mk.inj he with ⟨he1, he2⟩
            have h1' : a₁ < k₁ + 1 := Finset.mem_range.1 (Finset.mem_sigma.1 h₁).2
            have h2' : a₂ < k₂ + 1 := Finset.mem_range.1 (Finset.mem_sigma.1 h₂).2
            obtain rfl : a₁ = a₂ := he1
            obtain rfl : k₁ = k₂ := by omega
            rfl)
          (fun ⟨a, b⟩ hx => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
            exact ⟨⟨a + b, a⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hx.2,
              Finset.mem_range.2 (show a < a + b + 1 by omega)⟩,
              by simp only [add_tsub_cancel_left]⟩)
          (fun _ _ => rfl)))
          (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 < N) _))
    _ = zL1 q₁ * zL1 q₂ := by rw [← zL1_le q₁ _ hs1, ← zL1_le q₂ _ hs2]
    _ ≤ B₁ * B₂ := Nat.mul_le_mul b₁ b₂
private lemma ip_pow {p B} (h : ipL1 p B) : ∀ k, ipL1 (p ^ k) (B ^ k)
  | 0 => ip_one | k + 1 => by rw [pow_succ, pow_succ]; exact ip_mul (ip_pow h k) h
private lemma ip_sum {ι} (s : Finset ι) (f : ι → Polynomial ℚ) (b : ι → ℕ)
    (hf : ∀ i ∈ s, ipL1 (f i) (b i)) : ipL1 (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  revert hf; refine Finset.cons_induction_on s (fun _ => ip_zero) fun a t _ ih hf => ?_
  rw [Finset.sum_cons, Finset.sum_cons]
  exact ip_add (hf a (Finset.mem_cons_self a t))
    (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))
private lemma ip_foldr : ∀ (cs : List ℤ) (B : ℕ),
    cs.foldr (fun c s => c.natAbs + s) 0 ≤ B →
    ipL1 (cs.foldr (fun c acc => Polynomial.C (c : ℚ) + Polynomial.X * acc) 0) B
  | [], _, _ => ip_mono ip_zero (Nat.zero_le _)
  | c :: cs, B, h => ip_mono (ip_add (ip_C c)
      (ip_mono (ip_mul ip_X (ip_foldr cs _ (le_refl _))) (by rw [one_mul]))) h
private lemma ip_eq_zero {p B M m} (hp : ipL1 p B) (hlt : B < M ^ m)
    (hev : ∀ r < m, p.eval ((M + r : ℕ) : ℚ) = 0) : p = 0 := by
  rcases hp with ⟨q, rfl, hb⟩
  have hfac : ∀ k ≤ m, ∃ s : Polynomial ℤ,
      q = s * ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨q, by rw [Finset.prod_range_zero, mul_one]⟩
    | succ k ih =>
      intro hk; rcases ih (Nat.le_of_succ_le hk) with ⟨s, hs⟩
      have hqe : q.eval ((M + k : ℕ) : ℤ) = 0 := by
        have h0 : ((q.eval ((M + k : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
          simpa only [Polynomial.eval_natCast_map, eq_intCast] using hev k hk
        exact Int.cast_injective (h0.trans Int.cast_zero.symm)
      rw [hs, Polynomial.eval_mul, Polynomial.eval_prod] at hqe
      have hp0 : (∏ r ∈ Finset.range k,
          (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ)).eval ((M + k : ℕ) : ℤ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun r hr => by
          have hrk := Finset.mem_range.1 hr
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          intro he; have := Nat.cast_injective (R := ℤ) (sub_eq_zero.1 he); omega
      rcases Polynomial.dvd_iff_isRoot.2 ((mul_eq_zero.1 hqe).resolve_right hp0) with ⟨t, ht⟩
      exact ⟨t, by rw [hs, ht, Finset.prod_range_succ]; ring1⟩
  rcases hfac m (le_refl m) with ⟨s, hs⟩
  let P : Polynomial ℤ := ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ))
  have hp0_ge : M ^ m ≤ (P.coeff 0).natAbs := by
    have hpc : ∀ k, ((∏ r ∈ Finset.range k,
        (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ))).coeff 0).natAbs =
        ∏ r ∈ Finset.range k, (M + r) := fun k => by
      induction k with
      | zero => rw [Finset.prod_range_zero, Finset.prod_range_zero, Polynomial.coeff_one_zero]; rfl
      | succ k ih =>
        rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, Int.natAbs_mul, ih,
          Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Finset.prod_range_succ]
    dsimp only [P]; rw [hpc m]
    have hpl : ∀ k, M ^ k ≤ ∏ r ∈ Finset.range k, (M + r) := fun k => by
      induction k with
      | zero => exact le_refl 1
      | succ k ih =>
        rw [pow_succ, Finset.prod_range_succ]; exact Nat.mul_le_mul ih (Nat.le_add_right M k)
    exact hpl m
  have hs0 : ∀ i, s.coeff i = 0 := fun i => by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hqi : q.coeff i = s.coeff i * P.coeff 0 := by
        rw [hs]; change (s * P).coeff i = _
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Nat.sub_self, Finset.sum_eq_zero fun j hj => by
            rw [ih j (Finset.mem_range.1 hj), zero_mul], zero_add]
      have hca : (q.coeff i).natAbs < M ^ m := lt_of_le_of_lt
        (by by_cases hi : i ∈ q.support
            · exact Finset.single_le_sum (f := fun j => (q.coeff j).natAbs)
                (fun _ _ => Nat.zero_le _) hi
            · rw [Polynomial.notMem_support_iff.1 hi]; exact Nat.zero_le _)
        (lt_of_le_of_lt hb hlt)
      rw [hqi, Int.natAbs_mul] at hca
      rcases eq_or_ne (s.coeff i) 0 with h0 | h0
      · exact h0
      · exfalso
        have h1 : 1 ≤ (s.coeff i).natAbs := Int.natAbs_pos.2 h0
        have h2 : M ^ m ≤ (s.coeff i).natAbs * (P.coeff 0).natAbs :=
          le_trans (by rw [one_mul]; exact hp0_ge) (Nat.mul_le_mul h1 (le_refl _))
        omega
  have hse : s = 0 := Polynomial.ext fun i => by rw [hs0 i, Polynomial.coeff_zero]
  rw [hs, hse, zero_mul, Polynomial.map_zero]


/-! Packed integral-polynomial arithmetic. The only trusted input to the
certificate is the moment system above. All multipliers and all coefficients
can come from arbitrary integer computations: we independently check the
signed-digit bounds, the polynomial identities and the nonzero top terms. -/

private lemma rad_eq : rad = 2^3456 := by decide +kernel
private def ev (v : List ℤ) := v.foldr (fun z y => z + (rad : ℤ)*y) 0
private def normC (c : List ℤ) : ℕ := c.foldr (fun z v => z.natAbs + v) 0
private def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN f n && f n


/-- Simultaneous signed coefficient check. In each rad slot we reserve
the high bits as a guard; the bias puts both signs in the low 2701 bits. -/
private def bias : ℕ := 2 ^ 2700
private def off : ℕ → ℕ
  | 0 => 0
  | k+1 => bias + rad * off k
private def guards : ℕ → ℕ
  | 0 => 0
  | k+1 => (rad - 2^2701) ||| (guards k <<< 3456)
private def clean (k : ℕ) (z : ℤ) : Bool :=
  let v := z + (off k : ℤ)
  decide (0 ≤ v) && decide (v.toNat < rad^k) && decide (v.toNat &&& guards k = 0)
private def unpack : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k+1, y => (((y % rad : ℕ) : ℤ) - bias) :: unpack k (y / rad)


set_option maxRecDepth 5000 in
private lemma guards_ok (k y : ℕ) (h : y &&& guards (k+1) = 0) :
    y % rad < 2 ^ 2701 ∧ (y / rad) &&& guards k = 0 := by
  rw [guards, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at h
  constructor
  · have eq : y % rad = y % 2 ^ 2701 := by
      have hm : (rad - 2^2701) ||| (2^2701 - 1) = 2^3456 - 1 := by decide +kernel
      calc
        y % rad = y &&& ((rad - 2^2701) ||| (2^2701 - 1)) := by
          rw [hm, Nat.and_two_pow_sub_one_eq_mod, ← rad_eq]
        _ = y % 2^2701 := by
          rw [Nat.and_or_distrib_left, h.1, Nat.zero_or]
          exact Nat.and_two_pow_sub_one_eq_mod y 2701
    rw [eq]
    exact Nat.mod_lt _ (by positivity)
  · have ht := congrArg (· >>> 3456) h.2
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity), show (0 : ℕ) >>> 3456 = 0 by rfl] at ht
    rw [← rad_eq] at ht
    exact ht

set_option maxRecDepth 5000 in
private lemma unpack_ok (k y : ℕ) (hlt : y < rad ^ k) (hm : y &&& guards k = 0) :
    normC (unpack k y) ≤ k * bias ∧ ev (unpack k y) = (y : ℤ) - off k := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hlt
    have : y = 0 := by omega
    subst y
    rw [Nat.zero_mul]
    exact ⟨le_rfl, by change (0 : ℤ) = 0 - (0 : ℤ); simp⟩
  | succ k ih =>
    obtain ⟨hl, hh⟩ := guards_ok k y hm
    have hp : 0 < rad := by decide +kernel
    rw [pow_succ] at hlt
    obtain ⟨hn, he⟩ := ih (y/rad) ((Nat.div_lt_iff_lt_mul hp).2 hlt) hh
    rw [unpack]
    constructor
    · change (((y % rad : ℕ) : ℤ) - bias).natAbs + normC (unpack k (y/rad)) ≤ _
      have hbi : (2 : ℕ)^2701 = 2 * bias := by decide +kernel
      rw [hbi] at hl
      rw [Nat.succ_mul]
      omega
    · change ((y % rad : ℕ) : ℤ) - bias + (rad : ℤ) * ev (unpack k (y/rad)) = _
      rw [he, off, Nat.cast_add, Nat.cast_mul]
      have hdiv := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div y rad)
      rw [Nat.cast_add, Nat.cast_mul] at hdiv
      linear_combination hdiv


private lemma allN_ok {f : ℕ → Bool} {n : ℕ} (h : allN f n = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    intro k hk
    by_cases e : k = n
    · exact e.symm ▸ h.2
    · exact ih h.1 k (by omega)


private noncomputable def poly (cs : List ℤ) : Polynomial ℚ :=
  cs.foldr (fun z p => Polynomial.C (z : ℚ) + Polynomial.X * p) 0

private lemma ev_poly (cs : List ℤ) : (poly cs).eval (rad : ℚ) = (ev cs : ℚ) := by
  induction cs with
  | nil => change (0 : Polynomial ℚ).eval (rad : ℚ) = ((0 : ℤ) : ℚ)
           rw [Polynomial.eval_zero, Int.cast_zero]
  | cons c cs ih =>
    change (Polynomial.C (c : ℚ) + Polynomial.X * poly cs).eval (rad : ℚ) =
      ((c + (rad : ℤ) * ev cs : ℤ) : ℚ)
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ih,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]

private lemma deg_poly (cs : List ℤ) : (poly cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [poly]
    | cons d ds =>
      change (Polynomial.C (c : ℚ) + Polynomial.X * poly (d :: ds)).natDegree ≤ _
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_X]
        simp only [List.length_cons] at ih ⊢
        omega


private structure Tile where
  pl : Polynomial ℚ
  wt : ℕ
  z : ℤ
  hw : ipL1 pl wt
  hz : pl.eval (rad : ℚ) = (z : ℚ)

private noncomputable def lit (b : ℤ) : Tile :=
  ⟨Polynomial.C (b : ℚ), b.natAbs, b, ip_C b, Polynomial.eval_C⟩
private noncomputable def argT : Tile :=
  ⟨Polynomial.X, 1, (rad : ℤ), ip_X, by rw [Polynomial.eval_X, Int.cast_natCast]⟩
private noncomputable instance : Add Tile where
  add a b := ⟨a.pl + b.pl, a.wt + b.wt, a.z + b.z, ip_add a.hw b.hw, by
    rw [Polynomial.eval_add, a.hz, b.hz, Int.cast_add]⟩
private noncomputable instance : Sub Tile where
  sub a b := ⟨a.pl - b.pl, a.wt + b.wt, a.z - b.z, ip_sub a.hw b.hw, by
    rw [Polynomial.eval_sub, a.hz, b.hz, Int.cast_sub]⟩
private noncomputable instance : Mul Tile where
  mul a b := ⟨a.pl * b.pl, a.wt * b.wt, a.z * b.z, ip_mul a.hw b.hw, by
    rw [Polynomial.eval_mul, a.hz, b.hz, Int.cast_mul]⟩
private noncomputable instance : Pow Tile ℕ where
  pow a n := ⟨a.pl ^ n, a.wt ^ n, a.z ^ n, ip_pow a.hw n, by
    rw [Polynomial.eval_pow, a.hz, Int.cast_pow]⟩

private noncomputable def total (f : ℕ → Tile) : ℕ → Tile
  | 0 => lit 0
  | i+1 => total f i + f i

private lemma pl_add (a b : Tile) : (a + b).pl = a.pl + b.pl := rfl
private lemma pl_sub (a b : Tile) : (a - b).pl = a.pl - b.pl := rfl
private lemma pl_mul (a b : Tile) : (a * b).pl = a.pl * b.pl := rfl
private lemma pl_pow (a : Tile) (n : ℕ) : (a ^ n).pl = a.pl ^ n := rfl
private lemma pl_lit (z : ℤ) : (lit z).pl = Polynomial.C (z : ℚ) := rfl
private lemma pl_arg : argT.pl = Polynomial.X := rfl
private lemma pl_total (f : ℕ → Tile) (n : ℕ) :
    (total f n).pl = ∑ k : Fin n, (f k.val).pl := by
  rw [Fin.sum_univ_eq_sum_range fun k => (f k).pl]
  induction n with
  | zero => rw [total, pl_lit, Int.cast_zero, map_zero, Finset.sum_range_zero]
  | succ n ih => rw [total, pl_add, ih, Finset.sum_range_succ]

private noncomputable def matchesT (a b : Tile) : Bool :=
  decide (a.wt + b.wt < rad) && decide (a.z = b.z)

private lemma checked {a b : Tile} (h : matchesT a b = true) : a.pl = b.pl := by
  simp only [matchesT, Bool.and_eq_true, decide_eq_true_eq] at h
  apply sub_eq_zero.mp
  apply ip_eq_zero (M := rad) (m := 1) (ip_sub a.hw b.hw) (by rw [pow_one]; exact h.1)
  intro k hk
  have : k = 0 := by omega
  rw [this, Nat.add_zero, Polynomial.eval_sub, a.hz, b.hz, h.2, sub_self]

private lemma nonzero {a : Tile} (h : a.z ≠ 0) : a.pl ≠ 0 := by
  intro e
  have hh := a.hz
  rw [e, Polynomial.eval_zero] at hh
  exact h (Int.cast_injective (α := ℚ) (hh.symm.trans Int.cast_zero.symm))

/- If the simultaneous bounds fail, substitute the zero polynomial. -/
set_option maxRecDepth 5000 in
private noncomputable def pack (k : ℕ) (z : ℤ) : Tile :=
  if h : clean k z = true then
    let cs := unpack k ((z + (off k : ℤ)).toNat)
    ⟨poly cs, k * bias, z, by
      simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ip_foldr _ _ (unpack_ok k _ h.1.2 h.2).1,
      by
        simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at h
        have h' := (unpack_ok k _ h.1.2 h.2).2
        rw [Int.toNat_of_nonneg h.1.1, add_sub_cancel_right] at h'
        rw [ev_poly, h']⟩
  else lit 0

private lemma unpack_length (k n : ℕ) : (unpack k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [unpack, List.length_cons, ih]

set_option maxRecDepth 5000 in
private lemma pack_degree (k : ℕ) (z : ℤ) : (pack k z).pl.natDegree ≤ k - 1 := by
  unfold pack
  split
  · exact (deg_poly _).trans (by rw [unpack_length])
  · rw [pl_lit]; simp


/-! The two tables are the moment matrices scaled by 2520.
We prove the conversion using the definitions, not an external table. -/
private def a0s : List (List ℤ) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,-2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,-2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,-2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,-2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,-2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,-5160960,0,3225600,-1612800,302400,-22680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,-10080,-22680,0,0,0,0,-2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,-30240,-17640,0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,-50400,-12600,0,0,0,0,-7560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,-70560,-7560,0,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,-90720,-2520,0,0,0,0,-12600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,-15120,-15120,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,-30240,-11340,0,0,0,-7560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,-45360,-7560,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,-60480,-3780,0,0,0,-12600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,-75600,0,0,0,0,-15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,-20160,-11760,0,0,0,-7560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,-33600,-8400,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-47040,-5040,0,0,0,-12600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-60480,-1680,0,0,0,-15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-25200,-9450,0,0,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-37800,-6300,0,0,-12600,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-50400,-3150,0,0,-15120,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-63000,0,0,0,-17640,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30240,-7560,0,0,-12600,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-42336,-4536,0,0,-15120,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-54432,-1512,0,0,-17640,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-35280,-5880,0,-15120,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-47040,-2940,0,-17640,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-58800,0,0,-20160,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-40320,-4320,0,-17640,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-51840,-1440,0,-20160,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-45360,-2835,-20160,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-56700,0,-22680,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-50400,-1400,-22680,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-55440,-25200]]
private def a0 (i k : ℕ) : ℤ := ((a0s.getD i []).getD k 0)
private def a1s : List (List ℤ) := [[0,-554400,-1247400,0,0,0,0,-138600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [-10080,0,113400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,80640,252000,70560,0,0,0,30240,40320,0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,362880,312480,37800,0,0,0,151200,60480,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,806400,292320,15120,0,0,0,352800,60480,0,0,0,37800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,1411200,191520,2520,0,0,0,635040,40320,0,0,0,70560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [-10321920,-51609600,-38707200,12902400,-2419200,2419200,0,-38707200,45158400,-17740800,3024000,806400,-6451200,19353600,-12096000,2822400,-113400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,-90720,-90720,0,0,0,-22680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,-40320,-231840,-52920,0,0,-10080,-35280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,-241920,-292320,-25200,0,0,-60480,-37800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,-604800,-272160,-7560,0,0,-151200,-30240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,-1128960,-171360,0,0,0,-282240,-12600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,-60480,-35280,0,0,0,-15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,-20160,-120960,-18900,0,0,-5040,-18900,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,-120960,-141120,-7560,0,0,-30240,-17640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-302400,-120960,-1260,0,0,-75600,-11340,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-564480,-60480,0,0,0,-141120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-47040,-17640,0,0,-11760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,-80640,-8400,0,-3360,-12600,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-80640,-87360,-2520,0,-20160,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-201600,-67200,0,0,-50400,-4200,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-37800,-9450,0,0,-9450,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,-57960,-3780,0,-2520,-8820,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-60480,-57960,-630,0,-15120,-5670,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-151200,-37800,0,0,-37800,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30240,-5040,0,-7560,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8064,-42336,-1512,-2016,-6048,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-48384,-38304,0,-12096,-2520,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-23520,-2520,0,-5880,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,-30240,-420,-1680,-3780,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-40320,-23520,0,-10080,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-17280,-1080,-4320,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5760,-20160,-1440,-1800,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11340,-315,-2835,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5040,-11340,-1260,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5600,-1400],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def a1 (i k : ℕ) : ℤ := ((a1s.getD i []).getD k 0)
/-- Skip zero entries of a sparse column when computing a polynomial dot product. -/
private noncomputable def sparse (u : ℕ → Tile) (a : ℕ → ℤ) : ℕ → Tile
  | 0 => lit 0
  | k+1 =>
      if a k = 0 then sparse u a k else sparse u a k + u k * lit (a k)
private lemma pl_sparse (u : ℕ → Tile) (a : ℕ → ℤ) (n : ℕ) :
    (sparse u a n).pl = (total (fun k => u k * lit (a k)) n).pl := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sparse, total, pl_add]
    split
    · rename_i hz
      rw [ih, pl_mul, hz, pl_lit, Int.cast_zero, map_zero, mul_zero, add_zero]
    · rw [pl_add, ih]
private noncomputable def prodT (u : ℕ → Tile) (a : ℕ → ℕ → ℤ) (i : ℕ) : Tile :=
  sparse u (fun k => a k i) 37
private lemma pl_prod (u : ℕ → Tile) (a : ℕ → ℕ → ℤ) (i : ℕ) :
    (prodT u a i).pl = (total (fun k => u k * lit (a k i)) 37).pl :=
  pl_sparse u (fun k => a k i) 37
/-! The statement uses coordinate vectors; the moment lemmas use a signed pair of indices. -/
open OMA.S_oeis_a271674

private lemma step_mem (s : StepD 11) : stepVectorD 11 s ∈ steps := by
  rw [steps, Finset.mem_filter, Fintype.mem_piFinset]
  rcases s with ⟨⟨⟨i,j⟩, hij⟩, b, c⟩
  change i < j at hij
  constructor
  · intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, stepVectorD]
    split_ifs <;> omega
  · have hh (k : Fin 11) :
        (if k = i then if b then (1 : ℤ) else -1
         else if k = j then if c then 1 else -1 else 0)^2 =
        (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      by_cases h : k = i
      · subst k; cases b <;> simp [hij.ne]
      · by_cases g : k = j
        · subst k; cases c <;> simp [h]
        · simp [g,h]
    simp only [stepVectorD, hh, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num

private lemma step_injective : Function.Injective (stepVectorD 11) := by
  rintro ⟨⟨⟨i,j⟩,hij⟩,b,c⟩ ⟨⟨⟨k,l⟩,hkl⟩,d,e⟩ h
  change i < j at hij
  change k < l at hkl
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [stepVectorD, ↓reduceIte, hij.ne'] at hi hj
  have hik : i = k ∨ i = l := by
    by_contra! hne
    simp only [hne.1,hne.2, if_false] at hi
    cases b <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hjl : j = k ∨ j = l := by
    by_contra! hne
    simp only [hne.1,hne.2, if_false] at hj
    cases c <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have : i = k := by omega
  subst k
  have : j = l := by omega
  subst l
  have : b = d := by cases b <;> cases d <;> first | rfl | norm_num at hi
  subst d
  have : c = e := by cases c <;> cases e <;> first | rfl | norm_num [hij.ne'] at hj
  subst e
  rfl

private lemma step_onto {v : Fin 11 → ℤ} (h : v ∈ steps) : ∃ s : StepD 11, stepVectorD 11 s = v := by
  simp only [steps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at h
  let S := Finset.univ.filter fun k => v k ≠ 0
  have hs : S.card = 2 := by
    have hsq (k : Fin 11) : v k ^ 2 = if v k ≠ 0 then (1 : ℤ) else 0 := by
      have hh := h.1 k
      have ht : v k = -1 ∨ v k = 0 ∨ v k = 1 := by omega
      rcases ht with e | e | e <;> rw [e] <;> norm_num
    have ht := h.2
    rw [Finset.sum_congr rfl (fun k _ => hsq k), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one] at ht
    exact_mod_cast ht
  obtain ⟨i, j, hne, hS⟩ := Finset.card_eq_two.mp hs
  have hpair : ∃ i j : Fin 11, i < j ∧ S = {i,j} := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact ⟨i,j,lt,hS⟩
    · exact ⟨j,i,gt,by rw [hS, Finset.pair_comm]⟩
  obtain ⟨i,j,hij,he⟩ := hpair
  have mem (k : Fin 11) : v k ≠ 0 ↔ k = i ∨ k = j := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using (show k ∈ S ↔ k ∈ ({i,j} : Finset (Fin 11)) by rw [he])
  refine ⟨⟨⟨(i,j),hij⟩, decide (v i = 1), decide (v j = 1)⟩, ?_⟩
  funext k
  have hk := h.1 k
  have hm := mem k
  simp only [stepVectorD, decide_eq_true_eq]
  split_ifs <;> subst_vars <;> omega

private lemma count_eq (n : ℕ) : excursions 11 n = a n := by
  classical
  let T := {w : Fin n → StepD 11 // ∀ i, ∑ k, stepVectorD 11 (w k) i = 0}
  let S := (Fintype.piFinset fun _ : Fin n => steps).filter fun w => ∑ k, w k = 0
  let f : T → ↥S := fun w => ⟨fun k => stepVectorD 11 (w.val k), by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun _ => step_mem _, funext fun i => by
      simpa only [Finset.sum_apply, Pi.zero_apply] using w.property i⟩⟩
  change Fintype.card T = S.card
  rw [← Fintype.card_coe]
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro w z e
    exact Subtype.ext (funext fun k => step_injective (congrFun (congrArg Subtype.val e) k))
  · rintro ⟨w, hw⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hw
    choose z hz using fun k => step_onto (hw.1 k)
    refine ⟨⟨z, fun i => ?_⟩, Subtype.ext (funext hz)⟩
    simp_rw [hz]
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hw.2 i


private abbrev idx (i : Fin 37) : Fin (boRank 11) := i

private def index37 (i : ℕ) : Fin 37 := ⟨i % 37, Nat.mod_lt _ (by decide)⟩
private lemma index37_val (i : Fin 37) : index37 i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)
private noncomputable def testTable (i j : ℕ) : Bool :=
  decide ((a0 i j : ℚ) = 2520 * boA0 11 (idx (index37 i)) (idx (index37 j))) &&
  decide ((a1 i j : ℚ) = 2520 * boA1 11 (idx (index37 i)) (idx (index37 j)))

private noncomputable def testRow (i : ℕ) := allN (testTable i) 37
private lemma nextRow {n : ℕ} (h : allN testRow n = true) (h' : testRow n = true) :
    allN testRow (n+1) = true := by simp only [allN, h, h', Bool.and_true]
/- Check each row in a data declaration so large kernel reductions
are completed separately instead of accumulating as pending proofs. -/
private structure Passed (x : Bool) : Type where
  ok : x = true

private theorem firstRow : allN testRow 0 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass0 : Passed (testRow 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass1 : Passed (testRow 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass2 : Passed (testRow 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass3 : Passed (testRow 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass4 : Passed (testRow 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass5 : Passed (testRow 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass6 : Passed (testRow 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass7 : Passed (testRow 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass8 : Passed (testRow 8) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass9 : Passed (testRow 9) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass10 : Passed (testRow 10) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass11 : Passed (testRow 11) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass12 : Passed (testRow 12) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass13 : Passed (testRow 13) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass14 : Passed (testRow 14) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass15 : Passed (testRow 15) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass16 : Passed (testRow 16) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass17 : Passed (testRow 17) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass18 : Passed (testRow 18) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass19 : Passed (testRow 19) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass20 : Passed (testRow 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass21 : Passed (testRow 21) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass22 : Passed (testRow 22) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass23 : Passed (testRow 23) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass24 : Passed (testRow 24) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass25 : Passed (testRow 25) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass26 : Passed (testRow 26) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass27 : Passed (testRow 27) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass28 : Passed (testRow 28) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass29 : Passed (testRow 29) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass30 : Passed (testRow 30) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass31 : Passed (testRow 31) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass32 : Passed (testRow 32) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass33 : Passed (testRow 33) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass34 : Passed (testRow 34) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass35 : Passed (testRow 35) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def rowPass36 : Passed (testRow 36) := ⟨by decide +kernel⟩
private theorem tableBool : allN testRow 37 = true :=
  (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow (nextRow firstRow rowPass0.ok) rowPass1.ok) rowPass2.ok) rowPass3.ok) rowPass4.ok) rowPass5.ok) rowPass6.ok) rowPass7.ok) rowPass8.ok) rowPass9.ok) rowPass10.ok) rowPass11.ok) rowPass12.ok) rowPass13.ok) rowPass14.ok) rowPass15.ok) rowPass16.ok) rowPass17.ok) rowPass18.ok) rowPass19.ok) rowPass20.ok) rowPass21.ok) rowPass22.ok) rowPass23.ok) rowPass24.ok) rowPass25.ok) rowPass26.ok) rowPass27.ok) rowPass28.ok) rowPass29.ok) rowPass30.ok) rowPass31.ok) rowPass32.ok) rowPass33.ok) rowPass34.ok) rowPass35.ok) rowPass36.ok)
private theorem table :
    ∀ i j : Fin 37, (a0 i j : ℚ) = 2520 * boA0 11 (idx i) (idx j) ∧
                    (a1 i j : ℚ) = 2520 * boA1 11 (idx i) (idx j) := by
  intro i j
  have he := allN_ok (f := testTable i.val) (n := 37) (allN_ok tableBool i.val i.isLt) j.val j.isLt
  simp only [testTable, index37_val, Bool.and_eq_true, decide_eq_true_eq] at he
  exact he

private noncomputable abbrev MatA (k i : Fin 37) := boA0 11 (idx k) (idx i)
private noncomputable abbrev MatB (k i : Fin 37) := boA1 11 (idx k) (idx i)
private noncomputable abbrev W (n : ℕ) (i : Fin 37) := boVec 11 n (idx i)
private lemma W_zero (n : ℕ) : W n 0 = (a n : ℚ) := by
  rw [← count_eq n]
  exact (boVec_matrix_recurrence 11 (by decide)).2.1 (idx 0) n rfl



private def yv0 : List Int := [0, 12390400, 0, -7744000, 3872000, -726000, 48400]
private def yv1 : List Int := [-1013760, -3717120, -3801600, 422400, 184800, -55440, 4290, -3801600, 4435200, -1742400, 297000, -18810, -633600, 1900800, -1188000, 277200, -22275]
private noncomputable def xArg := lit 11 * argT
/-! The differential invariant and the differential telescoper. -/
private noncomputable def rrT (i : ℕ) :=
  lit (uv0.getD i 0) + xArg * lit (uv1.getD i 0)
private noncomputable def yyT (i : ℕ) :=
  lit (yv0.getD i 0) + xArg * lit (yv1.getD i 0)
private noncomputable def facT := lit 55 + lit 6 * xArg
private noncomputable def odeInv (i : ℕ) : Bool :=
  matchesT (lit 554400 * yyT i - xArg * prodT yyT a1 i)
    (lit 554400 * facT * rrT i) &&
  matchesT (lit 220 * prodT yyT a0 i + xArg * prodT yyT a1 i +
    lit 554400 * facT * xArg * lit (uv1.getD i 0) +
    lit 554400 * lit 495 * rrT i) (lit 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem OI_ok : allN odeInv 37 = true := by decide +kernel

private noncomputable def odeD := lit 68719476736 * (lit 6 * xArg + lit 55)^(18:ℕ)

/-! Pack the integers as integral polynomials.
If any integer does not pass its signed-digit test, pack gives zero.
The ensuing polynomial identities hold unconditionally: the kernel
checks every order and column, including the boundary and the top term. -/
private noncomputable def vv (j i : ℕ) : Tile :=
  if j < 27 then pack 430 ((zz j).getD i 0) else lit 0
private noncomputable def ff : Tile :=
  pack 430 (odeRhs 0 (zz 0) (zz 1) 0 / (554400 * xval * 2048))
private noncomputable def qc (j : ℕ) := pack 410 (qpack j)
private noncomputable def odeL (j i : ℕ) :=
  if j = 0 then lit 554400 * ff * rrT i else
    lit 554400 * vv (j-1) i - xArg * prodT (vv (j-1)) a1 i
private noncomputable def odeR (j i : ℕ) :=
  (if i = 0 then lit 554400 * odeD * xArg^(27-j) * qc j else lit 0) +
  lit 220 * prodT (vv j) a0 i - lit 554400 * lit j * vv j i +
  lit (2*(j:ℤ)+1) * xArg * prodT (vv j) a1 i +
  lit (((j:ℤ)+1)^2) * xArg * prodT (vv (j+1)) a1 i
private noncomputable def verifyO (j : ℕ) := allN (fun i => matchesT (odeL j i) (odeR j i)) 37
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified0 : Passed (verifyO 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified1 : Passed (verifyO 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified2 : Passed (verifyO 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified3 : Passed (verifyO 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified4 : Passed (verifyO 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified5 : Passed (verifyO 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified6 : Passed (verifyO 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified7 : Passed (verifyO 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified8 : Passed (verifyO 8) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified9 : Passed (verifyO 9) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified10 : Passed (verifyO 10) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified11 : Passed (verifyO 11) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified12 : Passed (verifyO 12) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified13 : Passed (verifyO 13) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified14 : Passed (verifyO 14) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified15 : Passed (verifyO 15) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified16 : Passed (verifyO 16) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified17 : Passed (verifyO 17) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified18 : Passed (verifyO 18) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified19 : Passed (verifyO 19) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified20 : Passed (verifyO 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified21 : Passed (verifyO 21) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified22 : Passed (verifyO 22) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified23 : Passed (verifyO 23) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified24 : Passed (verifyO 24) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified25 : Passed (verifyO 25) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified26 : Passed (verifyO 26) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 14000 in
private def verified27 : Passed (verifyO 27) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private theorem O_ok (j : ℕ) (hj : j < 28) : verifyO j = true := by
  interval_cases j
  · exact verified0.ok
  · exact verified1.ok
  · exact verified2.ok
  · exact verified3.ok
  · exact verified4.ok
  · exact verified5.ok
  · exact verified6.ok
  · exact verified7.ok
  · exact verified8.ok
  · exact verified9.ok
  · exact verified10.ok
  · exact verified11.ok
  · exact verified12.ok
  · exact verified13.ok
  · exact verified14.ok
  · exact verified15.ok
  · exact verified16.ok
  · exact verified17.ok
  · exact verified18.ok
  · exact verified19.ok
  · exact verified20.ok
  · exact verified21.ok
  · exact verified22.ok
  · exact verified23.ok
  · exact verified24.ok
  · exact verified25.ok
  · exact verified26.ok
  · exact verified27.ok
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem O_lead : (qc 27).z ≠ 0 := by decide +kernel
/-! Formal differentiation of the sparse system. Keep the matrices
scaled by 2520, so 554400 = 220 · 2520 is the scalar on the left. -/
open PowerSeries OMA.S_oeis_a271674
private abbrev PS := PowerSeries ℚ
private abbrev Vect := Fin 37 → PS
private abbrev Table := ℕ → ℕ → ℤ
private noncomputable def phi (j : ℕ) (k : Fin 37) : PS :=
  (derivative ℚ)^[j] (boW 11 (idx k))
private lemma phi_der (j : ℕ) (k : Fin 37) :
    derivative ℚ (phi j k) = phi (j+1) k := (Function.iterate_succ_apply' _ _ _).symm

private lemma phi0 (j : ℕ) : phi j 0 = (derivative ℚ)^[j] P := by
  have e : boW 11 (idx 0) = P := by
    ext n
    rw [boW, P, coeff_mk, coeff_mk]
    change W n 0 / ((stepCount 11 : ℚ)^n) = _
    rw [W_zero, show stepCount 11 = 220 from rfl, Nat.cast_ofNat]
  rw [phi, e]

private noncomputable def mat (m : Table) (k i : Fin 37) : PS := C (m k i : ℚ)
private noncomputable def act (m : Table) (j : ℕ) (k : Fin 37) : PS :=
  ∑ i : Fin 37, mat m k i * phi j i
private lemma der_act (m : Table) (j : ℕ) (k : Fin 37) :
    derivative ℚ (act m j k) = act m (j+1) k := by
  rw [act, map_sum, act]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Derivation.leibniz, mat, derivative_C, phi_der, smul_eq_mul, smul_zero, add_zero]

private lemma act_scale (m : Table) (M : Fin 37 → Fin 37 → ℚ)
    (j : ℕ) (k : Fin 37) (h : ∀ i : Fin 37, (m k i : ℚ) = 2520 * M k i) :
    act m j k = 2520 * ∑ i : Fin 37, C (M k i) * phi j i := by
  rw [act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mat, h i, map_mul, map_ofNat, mul_assoc]

private lemma order_zero (k : Fin 37) :
    X * (554400 * phi 1 k - X * act a1 1 k) =
      220 * act a0 0 k + X * act a1 0 k := by
  have h := (boW_fuchsian_ode 11 (by decide)).2.2 (idx k)
  change (X * phi 1 k + phi 0 k) - C ((stepCount 11 : ℚ)⁻¹) * X *
      (∑ i : Fin 37, C (MatB k i) * (X * phi 1 i + phi 0 i)) =
    ∑ i : Fin 37, C (MatA k i + if k = i then 1 else 0) * phi 0 i at h
  have sumB : (∑ i : Fin 37, C (MatB k i) * (X * phi 1 i + phi 0 i)) =
      X * (∑ i : Fin 37, C (MatB k i) * phi 1 i) + ∑ i : Fin 37, C (MatB k i) * phi 0 i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have sumA : (∑ i : Fin 37, C (MatA k i + if k = i then 1 else 0) * phi 0 i) =
      (∑ i : Fin 37, C (MatA k i) * phi 0 i) + phi 0 k := by
    simp only [map_add, apply_ite C, map_one, map_zero, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have e : (554400 : PS) * C ((stepCount 11 : ℚ)⁻¹) = 2520 := by
    rw [show stepCount 11 = 220 from rfl, Nat.cast_ofNat, ← map_ofNat C 554400, ← map_mul]
    norm_num
    rw [map_ofNat]
  rw [sumA, sumB] at h
  rw [act_scale a1 MatB 1 k (fun i => (table k i).2),
    act_scale a0 MatA 0 k (fun i => (table k i).1), act_scale a1 MatB 0 k (fun i => (table k i).2)]
  have he := congrArg ((554400 : PS) * ·) h
  rw [mul_sub, ← mul_assoc, ← mul_assoc, e] at he
  linear_combination he

private lemma dnum (m : ℕ) : derivative ℚ (m : PS) = 0 := Derivation.map_natCast _ _
private lemma dword (m : ℕ) [m.AtLeastTwo] : derivative ℚ (OfNat.ofNat m : PS) = 0 := by
  rw [← Nat.cast_ofNat]; exact dnum m

set_option maxHeartbeats 1500000 in
private lemma differentiated (j : ℕ) (k : Fin 37) :
    X * (554400 * phi (j+1) k - X * act a1 (j+1) k) =
      220 * act a0 j k - 554400 * (j : PS) * phi j k +
      (2*(j : PS)+1) * X * act a1 j k + (j : PS)^2 * act a1 (j-1) k := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_add, one_mul, sq, add_zero]
    exact order_zero k
  | succ j ih =>
    have h := congrArg (derivative ℚ) ih
    have e : (j : PS)^2 * act a1 (j-1+1) k = (j : PS)^2 * act a1 j k := by
      cases j <;> simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, derivative_X,
      derivative_one, dnum, dword 554400, dword 220, dword 2,
      phi_der, der_act, mul_zero, mul_one, add_zero, Derivation.leibniz_pow, smul_zero, e] at h
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linear_combination h

private noncomputable def pair (u : Vect) (j : ℕ) : PS :=
  ∑ i : Fin 37, u i * phi j i
private noncomputable def push (u : Vect) (m : Table) (i : Fin 37) : PS :=
  ∑ k : Fin 37, u k * mat m k i

private lemma push_pair (u : Vect) (m : Table) (j : ℕ) :
    pair (push u m) j = ∑ k : Fin 37, u k * act m j k := by
  simp only [pair, push, act, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

set_option maxHeartbeats 1000000 in
private lemma contract (u : Vect) (j : ℕ) :
    X * (554400 * pair u (j+1) - X * pair (push u a1) (j+1)) =
      220 * pair (push u a0) j - 554400 * (j : PS) * pair u j +
      (2*(j : PS)+1) * X * pair (push u a1) j + (j : PS)^2 * pair (push u a1) (j-1) := by
  simp only [push_pair]
  simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by linear_combination u k * differentiated j k


open PowerSeries OMA.S_oeis_a271674
/- The certificate variable is scaled so all its coefficients can be
integral. Undo the scaling uniformly, including in the invariant. -/
private noncomputable def scaleX : Polynomial ℚ := Polynomial.C (1/11:ℚ) * Polynomial.X
private noncomputable def outQ (i : Fin 28) : Polynomial ℚ := (qc i).pl.comp scaleX
private noncomputable def psT (u : Tile) : PS := (u.pl.comp scaleX : PS)
private noncomputable def sv (u : ℕ → Tile) (i : Fin 37) : PS := psT (u i)
private lemma ps_lit (z : ℤ) : psT (lit z) = C (z : ℚ) := by
  rw [psT, pl_lit, Polynomial.C_comp, Polynomial.coe_C]
private lemma ps_add (u v : Tile) : psT (u+v) = psT u + psT v := by
  rw [psT, pl_add, Polynomial.add_comp, Polynomial.coe_add]; rfl
private lemma ps_sub (u v : Tile) : psT (u-v) = psT u - psT v := by
  rw [psT, pl_sub, Polynomial.sub_comp, Polynomial.coe_sub]; rfl
private lemma ps_mul (u v : Tile) : psT (u*v) = psT u * psT v := by
  rw [psT, pl_mul, Polynomial.mul_comp, Polynomial.coe_mul]; rfl
private lemma ps_pow (u : Tile) (n : ℕ) : psT (u^n) = psT u ^ n := by
  rw [psT, pl_pow, Polynomial.pow_comp, Polynomial.coe_pow, psT]
private lemma ps_X : psT xArg = X := by
  rw [psT, xArg, pl_mul, pl_lit, pl_arg, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, scaleX, ← mul_assoc, ← map_mul]
  norm_num
private lemma ps_prod (u : ℕ → Tile) (m : Table) (i : Fin 37) :
    psT (prodT u m i) = push (sv u) m i := by
  rw [psT, pl_prod, pl_total, Polynomial.sum_comp,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, push]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.coeToPowerSeries.ringHom_apply, pl_mul, pl_lit,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coe_mul, Polynomial.coe_C]; rfl
private lemma ps_ok {u v : Tile} (h : matchesT u v = true) : psT u = psT v :=
  congrArg (fun p : Polynomial ℚ => (p.comp scaleX : PS)) (checked h)
private lemma outQ_ne : outQ 27 ≠ 0 := by
  intro e
  have h := congrArg (fun p : Polynomial ℚ => p.comp (Polynomial.C 11 * Polynomial.X)) e
  change (((qc 27).pl.comp scaleX).comp _) = (0 : Polynomial ℚ).comp _ at h
  rw [Polynomial.comp_assoc, scaleX, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← map_mul, show (1/11:ℚ) * 11 = 1 by norm_num, map_one, one_mul,
    Polynomial.comp_X, Polynomial.zero_comp] at h
  exact nonzero O_lead h
private lemma outQ_deg (i : Fin 28) : (outQ i).natDegree ≤ 409 := by
  rw [outQ, Polynomial.natDegree_comp, scaleX, Polynomial.natDegree_C_mul (by norm_num : (1/11:ℚ) ≠ 0),
    Polynomial.natDegree_X, mul_one]
  exact pack_degree 410 (qpack i)

private noncomputable abbrev rrS := sv rrT
private noncomputable abbrev yyS := sv yyT
private noncomputable def vS (i : Fin 37) : PS := C (uv1.getD i 0 : ℚ)
private noncomputable def fac : PS := 55 + 6*X

private lemma inv_left (i : Fin 37) :
    554400 * yyS i - X * push yyS a1 i = 554400 * fac * rrS i := by
  have h := allN_ok OI_ok i i.isLt
  rw [odeInv, Bool.and_eq_true] at h
  have e := ps_ok h.1
  rw [ps_sub, ps_mul, ps_mul, ps_X, ps_prod _ _ i, ps_mul, ps_mul] at e
  simp only [facT, ps_add, ps_mul, ps_lit, ps_X, Int.cast_ofNat, map_ofNat] at e
  exact e

private lemma inv_right (i : Fin 37) :
    220 * push yyS a0 i + X * push yyS a1 i + 554400 * fac * X * vS i +
      554400 * 495 * rrS i = 0 := by
  have h := allN_ok OI_ok i i.isLt
  rw [odeInv, Bool.and_eq_true] at h
  have e := ps_ok h.2
  simp only [facT, ps_add, ps_mul, ps_lit, ps_X, ps_prod _ _ i,
    Int.cast_ofNat, Int.cast_zero, map_zero, map_ofNat] at e
  exact e

private lemma der_inv :
    derivative ℚ (pair rrS 0) = pair rrS 1 + pair vS 0 := by
  have e (i : Fin 37) : derivative ℚ (rrS i) = vS i := by
    simp only [rrS, sv, rrT, ps_add, ps_lit, ps_mul, ps_X, map_add,
      Derivation.leibniz, derivative_C, derivative_X, smul_eq_mul, mul_zero,
      mul_one, zero_add, vS]
  rw [pair, map_sum, pair, pair, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Derivation.leibniz, phi_der, e, smul_eq_mul, smul_eq_mul, mul_comm (phi 0 i)]

private lemma formal_zero (y : PS) (h : fac * X * derivative ℚ y + 495 * y = 0) :
    y = 0 := by
  have hd (n : ℕ) : coeff n (X * derivative ℚ y) = (n : ℚ) * coeff n y := by
    cases n with
    | zero => rw [coeff_zero_X_mul, Nat.cast_zero, zero_mul]
    | succ k => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  have h' : C (55:ℚ) * (X * derivative ℚ y) + C (6:ℚ) * (X * (X * derivative ℚ y)) +
      C (495:ℚ) * y = 0 := by
    rw [map_ofNat, map_ofNat, map_ofNat, ← h, fac]
    ring
  have all (n : ℕ) : coeff n y = 0 := by
    induction n with
    | zero =>
      have hz := congrArg (coeff 0) h'
      simp only [map_add, coeff_C_mul, coeff_zero_X_mul, map_zero] at hz
      linarith
    | succ n ih =>
      have hs := congrArg (coeff (n+1)) h'
      simp only [map_add, coeff_C_mul, hd, coeff_succ_X_mul, ih, map_zero] at hs
      have hm : 55 * ((n+1 : ℕ) : ℚ) + 495 ≠ 0 := by positivity
      apply mul_left_cancel₀ hm
      linear_combination hs
  ext n
  rw [all, map_zero]

private lemma scalar_ne : (554400:PS) ≠ 0 := by
  intro h
  have he := congrArg (constantCoeff (R := ℚ)) h
  rw [map_ofNat, map_zero] at he
  norm_num at he

set_option maxHeartbeats 1000000 in
private lemma ode_invariant : pair rrS 0 = 0 := by
  have hl : 554400 * pair yyS 1 - X * pair (push yyS a1) 1 = 554400 * fac * pair rrS 1 := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by linear_combination phi 1 i * inv_left i
  have hr : 220 * pair (push yyS a0) 0 + X * pair (push yyS a1) 0 +
      554400 * fac * X * pair vS 0 + 554400 * 495 * pair rrS 0 = 0 := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by linear_combination phi 0 i * inv_right i
  have h := contract yyS 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, sq, sub_zero, add_zero, zero_add, one_mul, hl] at h
  apply formal_zero
  rw [der_inv]
  apply mul_left_cancel₀ scalar_ne
  linear_combination h + hr


/-! Each derivative-order row contributes one term of the scalar operator
and two terms into a boundary. The invariant kills the order-zero boundary. -/
open PowerSeries OMA.S_oeis_a271674
private noncomputable abbrev wS (j : ℕ) := sv (vv j)
private noncomputable def denS := psT odeD
private noncomputable def qS (j : ℕ) := psT (qc j)
private noncomputable def leadS (j : ℕ) : PS :=
  ∑ i : Fin 37, psT (odeL j i) * phi j i
private noncomputable def aaS (j : ℕ) : PS :=
  220 * pair (push (wS j) a0) j - 554400 * (j : PS) * pair (wS j) j +
  (2*(j : PS)+1) * X * pair (push (wS j) a1) j
private noncomputable def bbS (j : ℕ) : PS :=
  (j : PS)^2 * pair (push (wS j) a1) (j-1)

private lemma head_zero : leadS 0 = 0 := by
  have h : leadS 0 = 554400 * psT ff * pair rrS 0 := by
    rw [leadS, pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [odeL, ↓reduceIte, ps_mul, ps_lit, Int.cast_ofNat, map_ofNat, mul_assoc]
      rfl
  rw [h, ode_invariant, mul_zero]

private lemma head_succ (j : ℕ) :
    leadS (j+1) = 554400 * pair (wS j) (j+1) - X * pair (push (wS j) a1) (j+1) := by
  rw [leadS, pair, pair, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [odeL, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ps_sub, ps_mul,
      ps_prod _ _ i, ps_lit, ps_X, Int.cast_ofNat, map_ofNat, sub_mul, mul_assoc]
    rfl

private lemma head_shift (j : ℕ) : X * leadS (j+1) = aaS j + bbS j := by
  rw [head_succ]
  exact contract (wS j) j

set_option maxHeartbeats 1000000 in
private lemma ode_entry (j : ℕ) (hj : j < 28) (i : Fin 37) :
    psT (odeL j i) =
      (if i=0 then 554400 * denS * X^(27-j) * qS j else 0) +
      220 * push (wS j) a0 i - 554400 * (j : PS) * wS j i +
      (2*(j : PS)+1) * X * push (wS j) a1 i +
      ((j : PS)+1)^2 * X * push (wS (j+1)) a1 i := by
  have h := ps_ok (allN_ok (O_ok j hj) i i.isLt)
  have he :
      psT (if i.val = 0 then lit 554400 * odeD * xArg^(27-j) * qc j else lit 0) =
      (if i = 0 then 554400 * denS * X^(27-j) * qS j else 0) := by
    by_cases e : i = 0 <;>
      simp only [Fin.val_eq_zero_iff, e, ↓reduceIte, ps_mul, ps_pow, ps_lit, ps_X,
        Int.cast_ofNat, Int.cast_zero, map_ofNat, map_zero, denS, qS]
  rw [h, odeR]
  simp only [ps_add, ps_sub, ps_mul, ps_prod _ _ i, he, ps_X, ps_lit, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one, Int.cast_pow, Int.cast_add, Int.cast_mul, map_ofNat, map_one,
    map_natCast, map_add, map_mul, map_pow]
  rfl

set_option maxHeartbeats 1000000 in
private lemma ode_row (j : ℕ) (hj : j < 28) :
    leadS j =
      554400 * denS * X^(27-j) * qS j * phi j 0 + aaS j + X * bbS (j+1) := by
  rw [leadS]
  simp_rw [ode_entry j hj]
  simp only [add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, aaS, bbS, pair, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, mul_assoc, ← Finset.mul_sum]
  ring

private noncomputable def boundO (j : ℕ) : PS :=
  X^j * (leadS j + bbS j)
private lemma ode_teles (j : ℕ) (hj : j < 28) :
    (554400 * denS * X^27) * (qS j * phi j 0) = boundO j - boundO (j+1) := by
  rw [boundO, boundO, pow_succ X j, mul_assoc (X^j) X, mul_add X, head_shift, ode_row j hj]
  have hx : (X:PS)^j * X^(27-j) = X^27 := by rw [← pow_add, show j+(27-j)=27 by omega]
  linear_combination -(554400 * denS * qS j * phi j 0) * hx

private lemma boundO_zero : boundO 0 = 0 := by
  simp only [boundO, head_zero, bbS, Nat.cast_zero, sq, zero_mul, add_zero, mul_zero]
private lemma boundO_end : boundO 28 = 0 := by
  rw [boundO, show leadS 28 = _ from head_succ 27, bbS]
  have h (j : ℕ) (hj : 27 ≤ j) (i : Fin 37) : wS j i = 0 := by
    simp only [wS, sv, vv, not_lt.mpr hj, ↓reduceIte, ps_lit, Int.cast_zero, map_zero]
  simp only [pair, push, h 27 le_rfl, h 28 (by decide), zero_mul,
    Finset.sum_const_zero, mul_zero, sub_zero, add_zero]

private lemma denS_ne : denS ≠ 0 := by
  intro h
  have hz := congrArg (constantCoeff (R := ℚ)) h
  simp only [denS, odeD, ps_mul, ps_pow, ps_lit, ps_add, ps_X, map_mul, map_add, map_pow,
    constantCoeff_X, constantCoeff_C, map_zero] at hz
  norm_num at hz

private theorem differential :
    ∑ i : Fin 28, (outQ i : PS) * (derivative ℚ)^[i.val] P = 0 := by
  have h : (554400 * denS * X^27 : PS) ≠ 0 :=
    mul_ne_zero (mul_ne_zero scalar_ne denS_ne) (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ h
  rw [mul_zero]
  simp_rw [← phi0]
  change 554400 * denS * X^27 * (∑ i : Fin 28, qS i.val * phi i.val 0) = 0
  rw [Fin.sum_univ_eq_sum_range (fun j => qS j * phi j 0), Finset.mul_sum,
    Finset.sum_congr rfl (fun j hj => ode_teles j (Finset.mem_range.mp hj)),
    Finset.sum_range_sub', boundO_zero, boundO_end, sub_zero]
/-! Converting the ODE to a recurrence. For each coefficient indexed
by (j,d), the shift of a is 409-d+j. Before truncating to the largest
nonzero shift, show that one polynomial in the recurrence has degree
27: the contribution at (27,natDegree q₂₇) cannot cancel. -/
private noncomputable def rise (j d : ℕ) : Polynomial ℚ :=
  (ascPochhammer ℚ j).comp (Polynomial.X + Polynomial.C ((409 - d + 1 : ℕ) : ℚ))
private lemma rise_deg (j d : ℕ) : (rise j d).natDegree = j := by
  rw [rise, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, ascPochhammer_natDegree]
private lemma rise_eval (j d n : ℕ) :
    (rise j d).eval (n : ℚ) = ((n + (409-d)+1).ascFactorial j : ℚ) := by
  rw [rise, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    ← Nat.cast_add, ← add_assoc, ascPochhammer_nat_eq_natCast_ascFactorial]
private def shiftF (j d : ℕ) : ℕ := 409 - d + j
private noncomputable def contribution (q : Fin 28 → Polynomial ℚ) (j : Fin 28) (d : ℕ) :=
  Polynomial.C ((q j).coeff d / (220:ℚ) ^ shiftF j d) * rise j d
private noncomputable def recP (q : Fin 28 → Polynomial ℚ) (i : ℕ) :=
  ∑ j : Fin 28, ∑ d ∈ Finset.range 410,
    if shiftF j d = i then contribution q j d else 0
private lemma coeff_entry (q : Fin 28 → Polynomial ℚ) (j : Fin 28)
    (d n : ℕ) (hd : d < 410) :
    (contribution q j d).eval (n : ℚ) * (a (n + shiftF j d) : ℚ) =
      (220:ℚ)^n * ((q j).coeff d * coeff (n+409-d) ((derivative ℚ)^[j.val] P)) := by
  rw [contribution, Polynomial.eval_mul, Polynomial.eval_C, rise_eval, coeff_iterate_derivative,
    P, coeff_mk, show n+409-d = n+(409-d) by omega, add_assoc n (409-d) j.val, shiftF,
    pow_add (220:ℚ) n (409-d+j.val)]
  field_simp
private lemma coeff_block (q : Fin 28 → Polynomial ℚ) (j : Fin 28)
    (hd : (q j).natDegree ≤ 409) (n : ℕ) :
    ∑ d ∈ Finset.range 410,
      (contribution q j d).eval (n : ℚ) * (a (n + shiftF j d) : ℚ) =
    (220:ℚ)^n * coeff (n+409) ((q j : PS) * (derivative ℚ)^[j.val] P) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (by omega : 410 ≤ n+409+1)) ?_)
  · refine Finset.sum_congr rfl fun d h => ?_
    rw [Polynomial.coeff_coe]
    exact coeff_entry q j d n (Finset.mem_range.mp h)
  · intro d _ h
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by
      simp only [Finset.mem_range] at h; omega), zero_mul, mul_zero]

private lemma rec_all (q : Fin 28 → Polynomial ℚ) (hd : ∀ i, (q i).natDegree ≤ 409)
    (h : ∑ j : Fin 28, (q j : PS) * (derivative ℚ)^[j.val] P = 0) (n : ℕ) :
    ∑ i ∈ Finset.range 437, (recP q i).eval (n : ℚ) * (a (n+i) : ℚ) = 0 := by
  have he := congrArg (coeff (n+409)) h
  rw [map_sum, map_zero] at he
  simp only [recP, Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin 28, (220:ℚ)^n * coeff (n+409) ((q j : PS) * (derivative ℚ)^[j.val] P) := by
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_comm, ← coeff_block q j (hd j)]
        exact Finset.sum_congr rfl fun d _ => by
          have hs : shiftF j d ∈ Finset.range 437 := by
            rw [Finset.mem_range, shiftF]; omega
          simp only [apply_ite (Polynomial.eval (n:ℚ)), Polynomial.eval_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, hs, ↓reduceIte]
    _ = 0 := by rw [← Finset.mul_sum, he, mul_zero]

private lemma rec_ne (q : Fin 28 → Polynomial ℚ) (hq : q 27 ≠ 0)
    (hd : ∀ i, (q i).natDegree ≤ 409) :
    ∃ i ∈ Finset.range 437, recP q i ≠ 0 := by
  let d := (q 27).natDegree
  have hd' : d ≤ 409 := hd 27
  refine ⟨shiftF 27 d, by rw [Finset.mem_range, shiftF]; omega, ?_⟩
  intro hz
  have he := congrArg (fun p : Polynomial ℚ => p.coeff 27) hz
  simp only [recP, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at he
  rw [Finset.sum_eq_single (27 : Fin 28)] at he
  · rw [Finset.sum_eq_single d] at he
    · have hdeg : (rise 27 d).natDegree = 27 := rise_deg 27 d
      have hm : (rise 27 d).coeff 27 ≠ 0 := by
        nth_rw 2 [← hdeg]
        rw [Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (show 0 < (rise 27 d).natDegree by omega))
      have hc : (q 27).coeff d ≠ 0 := by
        rw [show d = (q 27).natDegree from rfl, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq
      have hk : shiftF (27:Fin 28) d = shiftF 27 d := rfl
      rw [if_pos hk, contribution, Polynomial.coeff_C_mul] at he
      exact mul_ne_zero (div_ne_zero hc (by positivity)) hm he
    · intro e he' hne
      have hlt : e < 410 := Finset.mem_range.mp he'
      have hs : shiftF (27:Fin 28) e ≠ shiftF 27 d := by
        change shiftF 27 e ≠ shiftF 27 d
        unfold shiftF; omega
      rw [if_neg hs, Polynomial.coeff_zero]
    · intro ht; exact False.elim (ht (Finset.mem_range.mpr (by omega)))
  · intro j _ hj
    refine Finset.sum_eq_zero fun e _ => ?_
    split
    · have hlt : j.val < 27 := by omega
      rw [contribution, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := rise j.val e) (n := 27) (by
          rw [rise_deg]; exact hlt), mul_zero]
    · rw [Polynomial.coeff_zero]
  · simp
private lemma trim_rec (q : Fin 28 → Polynomial ℚ) (hq : q 27 ≠ 0)
    (hd : ∀ i, (q i).natDegree ≤ 409)
    (h : ∑ j : Fin 28, (q j : PS) * (derivative ℚ)^[j.val] P = 0) :
    ∃ r : ℕ, ∃ p : Fin (r + 1) → Polynomial ℚ, p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0 := by
  let S := (Finset.range 437).filter (fun i => recP q i ≠ 0)
  have hn : S.Nonempty := by
    obtain ⟨i,hi,ne⟩ := rec_ne q hq hd
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,ne⟩⟩
  let r := S.max' hn
  have hr := Finset.mem_filter.mp (S.max'_mem hn)
  have hr' : r < 437 := Finset.mem_range.mp hr.1
  have hr2 : recP q r ≠ 0 := hr.2
  refine ⟨r, fun i => recP q i.val, ?_, fun n => ?_⟩
  · change recP q (Fin.last r).val ≠ 0
    rw [Fin.val_last]; exact hr2
  rw [Fin.sum_univ_eq_sum_range fun i => (recP q i).eval (n : ℚ) * (a (n+i) : ℚ)]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (by omega : r+1 ≤ 437)) ?_) (rec_all q hd h n)
  intro i hi hnot
  have hz : recP q i = 0 := by
    by_contra hb
    have le : i ≤ r := Finset.le_max' S i (Finset.mem_filter.mpr ⟨hi,hb⟩)
    exact hnot (Finset.mem_range.mpr (by omega))
  rw [hz, Polynomial.eval_zero, zero_mul]

private theorem full :
    (∃ q : Fin 28 → Polynomial ℚ, q 27 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 409) ∧
      ∑ i : Fin 28, (q i : PS) * (derivative ℚ)^[(i : ℕ)] P = 0) ∧
    (∃ r : ℕ, ∃ p : Fin (r + 1) → Polynomial ℚ, p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0) :=
  ⟨⟨outQ, outQ_ne, outQ_deg, differential⟩, trim_rec outQ outQ_ne outQ_deg differential⟩

end F11
theorem OMA.solution : type_of% @OMA.S_oeis_a271674.main := F11.full
