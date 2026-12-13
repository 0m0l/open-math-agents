import OMAStatements.S_mo_301581

/-!
Disproof of MathOverflow 301581 (OEIS A303540):
Not every integer `n > 1` can be written as `a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d`.

We exhibit an explicit 84-digit counterexample `N` satisfying `1 < N < Nat.centralBinom 141`.
By monotonicity of `Nat.centralBinom`, any representation must satisfy `c < 141` and `d < 141`.
For every unordered pair `(c, d)` with `c ≤ d < 141` and `cb c + cb d ≤ N`, the remainder
`m = N - (cb c + cb d)` either satisfies `m % 4 = 3` or is divisible by an odd power of an
explicit prime `q ≡ 3 (mod 4)` (from a list of 41 primes `≤ 1583`), hence cannot be written
as a sum of two squares.
-/

-- Credit: @DevinWatson

namespace OMA.Proof_mo_301581

private def targetN : ℕ :=
  272648072694179816926267492793763599593758066669709452569755866779700275863430919747

private def cbTable : List ℕ :=
[
  1,
  2,
  6,
  20,
  70,
  252,
  924,
  3432,
  12870,
  48620,
  184756,
  705432,
  2704156,
  10400600,
  40116600,
  155117520,
  601080390,
  2333606220,
  9075135300,
  35345263800,
  137846528820,
  538257874440,
  2104098963720,
  8233430727600,
  32247603683100,
  126410606437752,
  495918532948104,
  1946939425648112,
  7648690600760440,
  30067266499541040,
  118264581564861424,
  465428353255261088,
  1832624140942590534,
  7219428434016265740,
  28453041475240576740,
  112186277816662845432,
  442512540276836779204,
  1746130564335626209832,
  6892620648693261354600,
  27217014869199032015600,
  107507208733336176461620,
  424784580848791721628840,
  1678910486211891090247320,
  6637553085023755473070800,
  26248505381684851188961800,
  103827421287553411369671120,
  410795449442059149332177040,
  1625701140345170250548615520,
  6435067013866298908421603100,
  25477612258980856902730428600,
  100891344545564193334812497256,
  399608854866744452032002440112,
  1583065848125949175357548128136,
  6272525058612251449529907677520,
  24857784491537440929618523018320,
  98527218530093856775578873054432,
  390590044887157789360330532465784,
  1548655265692941410446222812934512,
  6141219157058215937976400809912720,
  24356699707654619143838606602026720,
  96614908840363322603893139521372656,
  383291933432261050330199012527412832,
  1520803477811874490019821888415218656,
  6034934435761406706427864636568328000,
  23951146041928082866135587776380551750,
  95067625827960698145584333020095113100,
  377389666165540953244592352291892721700,
  1498293301493043187508381577755872596600,
  5949105755928259715106809205795376486500,
  23623985175715118288974865541854103729000,
  93820969697840041204785894580506297666600,
  372641034574519600278163693967644731577200,
  1480212998448786189993816895482588794876100,
  5880298213015725960249409584793845897453000,
  23362265873332749085315221863910685052043000,
  92826069736708789698985814872605121940117520,
  368861487637974401172285738046404563498888040,
  1465865132691170996866486179768828525073503120,
  5825874245311064218315521996517139009907512400,
  23156006494021191956342707682359261381151378400,
  92045125813734238026462263037378063990076729140,
  365907784099042279561985786395502921046971688680,
  1454706556296192477283016662986999417820887445240,
  5783773055153536355462596370912166360010757312400,
  22997383338348585032434609379579328145757058837400,
  91448418451315549893681152591738975450186892788720,
  363666966399417651902778537050868948883301364345840,
  1446307705450557558142084756547133980616347954754720,
  5752360192132899378974200736267010150178656638229000,
  22880174247360071687155809670095748237789263482394000,
  91012248672832285155575331798825309656983959185522800,
  362048725489728431058442528694228154899210914562189600,
  1440324277491745714862934407631385920577295594888710800,
  5730322394321999080637480976597986995845154517299172000,
  22799367824217315491046998779230288685596678611381812000,
  90717484605833107953850163563674201296374152790550788800,
  360979990827377575399695442513786925991822149645733347100,
  1436477076900698392827654028972389210647869585188175999800,
  5716592448890534420436582360196242777068052430850904489000,
  22750883079422934966181954039568885395604168260154104734000,
  90548514656103281165404177077484163874504589675413336841320,
  360401018730232861668242368169788454233176683658575855546640,
  1434537388279162174875552955656216788418330721229233307371920,
  5710294458198606715524045745816008575257432967999860738082400,
  22731364477829069040643797488152187982274781237999445630443400,
  90492479540310008180848641429024900729436748166512078795479440,
  360262512886894560870925723424985925545493469115736766525399280,
  1434316172802028812439386525037794432545609512554241705979627040,
  5710703280600670271749409312650477833283445281465962347881848400,
  22738029575969641265497648088901902565550598643635116137437818400,
  90538699584315480675345180572173030215556020053747098801797858720,
  360523470416823805932455583900004318515997845619425384417969851840,
  1435655962552709084338171343030374339804777135234497512950129945720,
  5717214010165655645594487649236004008072121335004636113518216598000,
  22768554040484277746490328006606542277760904263965831539800616978000,
  90678241309059123546891915017615620549691253503446529088945065877600,
  361149547282632026540207454639124281844459992401657727923212245133200,
  1438424692595782259553304904801982182389045781702329070189888087453600,
  5729318690847607305000451739465522251888572181356734432112266111044000,
  22820983692956015651850538861400483591556161461874723704379950728024000,
  90903585043608129013204646464578592973032043156467649422446803733295600,
  362111801578670398217889583437412246388441692573697578691069085945855200,
  1442510947272408307654871619267068456924448054023090354457865375161357600,
  5746588326532358298787699946673687348723410946921254257596374258772888000,
  22893666397636975803234869142393560889269072643379835510101684547046828000,
  91208366928185711600087718663295946582847985411225264672245111235434562752,
  363385715856739898597174879118845755433251497432024467186246395557048813504,
  1447820253728428257402917234914456316923033525201609294458588001195800784512,
  5768658823449206338089748357862286887740211701975162032608436567264518750790,
  22985198722890636106807214387141205118592781510195606858610359655612113472140,
  91587176449671919256354900404147263472546621709856341175078202320054421373604,
  364950428295639250777230977182937950631063637653015344224357416878384793565048,
  1454272161238683681127450712107767894181359647011258114106151524833563647084964,
  5795219890650393616522923890354263036963312879067419552453085023772847616203240,
  23094383743338135755397323563053555684614993115089567470223488079811198709347240,
  92035395954932718788176000569798614506095305895690276288742493236580925226880112,
  366788122114511276346995531682579772516938645554883306974253171575197510830654564,
  1461797917332285816682186571523274129885025550897564128525125778686553583310491912,
  5826006192266356515762337785056527329251913427490291816585646219402930947976598200,
  23220197341838572012462842682887166477737842005968501197039194284526789533662125200,
  92549072262470879878244758693221706389840827423788740485341931505471061141310470440,
  368883536251834287174280527557380134688585425618221788317462166709749903272457336080
]

private def witPrimes : List ℕ :=
[
  3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103,
  107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239,
  251, 263, 283, 331, 359, 367, 379, 383, 487, 751, 887, 1439, 1583
]

private def witRows : List (List (ℕ × ℕ)) :=
[
  [(19, 0), (751, 0), (7, 0), (7, 0), (331, 0), (11, 0), (127, 0), (47, 0), (367, 0), (487, 0), (283, 0), (83, 0), (23, 0), (23, 0), (7, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (7, 0), (23, 0), (31, 0), (31, 0), (11, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (3, 0), (487, 0), (67, 0), (1439, 0), (11, 0), (23, 0), (3, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (103, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (11, 0), (31, 0), (19, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (379, 0), (23, 0), (23, 0), (23, 0), (131, 0), (131, 0), (131, 0), (131, 0), (131, 0), (59, 0), (71, 0), (131, 0), (131, 0), (31, 0), (31, 0), (31, 0), (23, 0), (23, 0), (23, 0), (23, 0), (3, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (3, 0), (31, 0), (3, 0), (131, 0), (131, 0), (131, 0), (131, 0), (7, 0), (131, 0), (43, 0), (43, 0), (131, 0), (131, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (3, 0), (23, 0), (3, 0), (23, 0), (23, 0), (7, 0), (7, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (3, 2), (7, 0), (31, 0), (131, 0), (59, 0), (131, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (23, 0), (179, 0), (179, 0), (31, 0)],
  [(11, 0), (23, 0), (887, 0), (359, 0), (7, 0), (3, 0), (23, 0), (3, 0), (19, 0), (19, 0), (19, 0), (19, 0), (19, 0), (223, 0), (283, 0), (263, 0), (7, 0), (383, 0), (47, 0), (47, 0), (47, 0), (47, 0), (3, 0), (19, 0), (3, 0), (19, 0), (11, 0), (19, 0), (19, 0), (3, 0), (19, 0), (47, 0), (59, 0), (3, 0), (47, 0), (47, 0), (47, 0), (47, 0), (47, 0), (47, 0), (59, 0), (19, 0), (19, 0), (59, 0), (7, 0), (7, 0), (19, 0), (19, 0), (19, 0), (11, 0), (59, 0), (59, 0), (79, 0), (79, 0), (79, 0), (79, 0), (7, 0), (131, 0), (79, 0), (19, 0), (19, 0), (19, 0), (7, 0), (19, 0), (19, 0), (19, 0), (47, 0), (19, 0), (47, 0), (47, 0), (47, 0), (47, 0), (47, 0), (47, 0), (3, 0), (47, 0), (3, 0), (47, 0), (19, 0), (19, 0), (19, 0), (19, 0), (3, 0), (19, 0), (19, 0), (19, 0), (3, 0), (59, 0), (59, 0), (23, 0), (43, 0), (7, 0), (59, 0), (59, 0), (59, 0), (23, 0), (59, 0), (19, 0), (19, 0), (19, 0), (3, 0), (19, 0), (19, 0), (19, 0), (3, 0), (19, 1), (59, 0), (23, 0), (59, 0), (59, 0), (3, 0), (23, 0), (3, 0), (47, 0), (47, 0), (47, 0), (19, 0), (19, 0), (11, 0), (47, 0), (19, 0), (19, 0), (19, 0), (19, 0), (47, 0), (31, 0), (31, 0), (47, 0), (47, 0), (31, 0), (47, 0), (47, 0)],
  [(367, 0), (3, 0), (199, 0), (3, 0), (191, 0), (151, 0), (3, 0), (31, 0), (139, 0), (3, 0), (3, 0), (3, 0), (227, 0), (3, 0), (3, 0), (3, 0), (43, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (43, 0), (3, 0), (43, 0), (43, 0), (3, 0), (43, 0), (3, 0), (43, 0), (43, 0), (43, 0), (43, 0), (43, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (107, 0), (3, 0), (3, 0), (3, 0), (107, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (43, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (43, 0), (43, 0), (3, 0), (19, 0), (43, 0), (3, 0), (3, 0), (3, 1), (3, 0), (107, 0), (107, 0), (107, 0), (107, 0), (107, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 1), (3, 0), (107, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (43, 0), (43, 0), (43, 0), (43, 0), (7, 0), (3, 0), (43, 0), (3, 0), (3, 0), (43, 0), (43, 0), (3, 0), (43, 0), (43, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)],
  [(3, 0), (211, 0), (7, 0), (179, 0), (487, 0), (163, 0)],
  [(7, 0), (7, 0), (83, 0), (3, 0), (223, 0), (7, 0), (7, 0), (3, 0), (11, 0), (23, 0), (23, 0), (7, 0), (23, 0), (7, 0), (23, 0), (23, 0), (751, 0), (59, 0), (7, 0), (7, 0), (3, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (71, 0), (7, 0), (7, 0), (3, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (11, 0), (71, 0), (71, 0), (71, 0), (7, 0), (71, 0), (7, 0), (71, 0), (71, 0), (23, 0), (11, 0), (7, 0), (7, 0), (23, 0), (23, 0), (23, 0), (23, 0), (7, 0), (7, 0), (7, 0), (71, 0), (139, 0), (139, 0), (139, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (3, 0), (7, 0), (7, 0), (7, 0), (3, 1), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (3, 0), (7, 1), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (139, 0), (43, 0), (139, 0), (139, 0), (7, 0), (7, 0), (7, 0), (23, 0), (23, 0), (23, 0), (23, 0), (3, 1), (7, 0), (7, 0), (23, 0), (23, 0), (23, 0), (71, 0), (7, 0), (3, 0), (71, 0), (71, 0), (71, 0), (3, 0), (19, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (23, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 0)],
  [(3, 0), (3, 0), (3, 0), (3, 0), (3, 0)],
  [(3, 0), (3, 0), (3, 0), (11, 0), (3, 0)],
  [(11, 0), (167, 0), (11, 0), (3, 0), (11, 0)],
  [(11, 0), (11, 0), (31, 0), (383, 0), (1583, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (19, 0), (151, 0), (11, 0), (11, 0), (11, 0), (163, 0), (3, 0), (3, 0), (383, 0), (251, 0), (3, 0), (83, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (23, 0), (3, 0), (227, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (3, 0), (3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (11, 0), (11, 0), (11, 0), (11, 0), (3, 0), (11, 0), (3, 0), (3, 0), (11, 0), (11, 0), (3, 0), (11, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (11, 0), (3, 0), (11, 0), (11, 0), (3, 0), (3, 0), (199, 0), (3, 0), (11, 0), (11, 0), (11, 0), (11, 0), (199, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)],
  [(83, 0), (11, 0), (11, 0), (11, 0)],
  [(239, 0), (11, 0), (11, 0), (11, 0)],
  [(11, 0), (7, 0), (3, 0), (227, 0)],
  [(167, 0), (7, 0), (103, 0), (7, 0)],
  [(43, 0), (7, 0), (887, 0), (7, 0)],
  [(3, 0), (3, 0), (3, 0), (3, 0)],
  [(3, 0), (3, 0), (3, 0), (3, 0)],
  [(3, 0), (3, 0), (19, 0), (3, 0), (7, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (167, 0), (199, 0), (67, 0), (191, 0), (887, 0), (211, 0), (3, 0), (3, 0), (71, 0), (71, 0), (3, 0), (71, 0), (71, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (71, 0), (3, 0), (71, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (71, 0), (3, 0), (3, 0), (71, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (103, 0), (103, 0), (103, 0), (103, 0), (103, 0), (3, 0), (103, 0), (3, 0), (3, 0), (103, 0), (103, 0), (3, 0), (103, 0), (103, 0), (3, 0), (3, 0), (3, 0), (3, 0), (103, 0), (3, 0), (3, 0), (3, 0), (179, 0), (3, 0), (3, 0), (3, 0), (3, 0), (71, 0), (179, 0), (3, 0), (71, 0), (71, 0), (3, 0), (3, 0), (7, 0), (3, 0), (71, 0), (71, 0), (71, 0), (23, 0), (7, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)],
  [(3, 0), (3, 0), (3, 0)],
  [(3, 0), (11, 0), (3, 0)],
  [(7, 0), (3, 0), (7, 0)],
  [(3, 0), (3, 0), (3, 0)],
  [(11, 0), (3, 0), (11, 0)],
  [(3, 0), (751, 0), (3, 0)],
  [(3, 0), (3, 0), (3, 0)],
  [(3, 0), (3, 0), (3, 0)],
  [(3, 0), (3, 0), (3, 0)],
  [(3, 0), (3, 0), (3, 0)],
  [(7, 0), (331, 0), (7, 0)],
  [(7, 0), (11, 0), (7, 0)],
  [(7, 0), (3, 0), (3, 1)],
  [(7, 0), (11, 0), (11, 0)],
  [(7, 0), (11, 0), (11, 0)],
  [(7, 0), (3, 0), (3, 0), (7, 0), (7, 0), (3, 0), (7, 0), (7, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (359, 0), (3, 0), (251, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (3, 0), (3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (7, 0), (7, 0), (7, 0), (7, 0), (7, 1), (3, 0), (7, 0), (3, 0), (3, 0), (7, 0), (7, 0), (3, 0), (7, 0), (7, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (7, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (7, 0), (3, 0), (7, 0), (11, 0), (3, 0), (3, 0), (11, 0), (3, 0), (11, 0), (7, 0), (11, 0), (11, 0), (59, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)],
  [(3, 0), (7, 0)],
  [(67, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(67, 0), (7, 0)],
  [(67, 0), (7, 0)],
  [(67, 0), (3, 0)],
  [(11, 0), (7, 0)],
  [(11, 0), (7, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(11, 0), (3, 0)],
  [(3, 0), (3, 1)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 1)],
  [(67, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (3, 0)],
  [(3, 0), (11, 0)],
  [(3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (263, 0), (11, 0), (3, 0), (11, 0), (11, 0), (3, 0), (3, 0), (3, 1), (3, 0), (11, 0), (11, 0), (23, 0), (11, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 1), (3, 0), (11, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (11, 0), (11, 0), (11, 0), (67, 0), (3, 0), (11, 0), (3, 0), (3, 0), (11, 0), (11, 0), (3, 0), (11, 0), (67, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(7, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(7, 0)],
  [(7, 0)],
  [(7, 0)],
  [(7, 0)],
  [(7, 0)],
  [(3, 0)],
  [(3, 1)],
  [(3, 0)],
  [(3, 0)],
  [(7, 0)],
  [(7, 0)],
  [(3, 0)],
  [(7, 0)],
  [(7, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(11, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 1)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(11, 0)],
  [(7, 0)],
  [(3, 0)],
  [(7, 0)],
  [(11, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 1)],
  [(3, 0)],
  [(7, 0)],
  [(7, 0)],
  [(11, 0)],
  [(11, 0)],
  [(67, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0)],
  [(3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

-- ============================================================================
-- Section 1: Sum-of-two-squares obstructions
-- ============================================================================

private lemma not_sum_two_sq_of_mod_four {m : ℕ} (hm : m % 4 = 3) (a b : ℕ) :
    a ^ 2 + b ^ 2 ≠ m := by
  intro h
  have ha : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  have hb : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  omega

private lemma prime_dvd_of_dvd_sq_add_sq {q a b : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3)
    (h : q ∣ a ^ 2 + b ^ 2) : q ∣ a ∧ q ∣ b := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((a : ZMod q) ^ 2 + (b : ZMod q) ^ 2) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) q).mpr h
    simpa [Nat.cast_add, Nat.cast_pow] using hz
  have hb : q ∣ b := by
    by_contra hnb
    have hbz : (b : ZMod q) ≠ 0 := by
      intro h0
      exact hnb ((ZMod.natCast_eq_zero_iff b q).mp h0)
    have hsq : IsSquare (-1 : ZMod q) := by
      refine ⟨(a : ZMod q) * (b : ZMod q)⁻¹, ?_⟩
      have h1 : (a : ZMod q) ^ 2 = -((b : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left hzero
      have hb2 : (b : ZMod q) ^ 2 ≠ 0 := pow_ne_zero 2 hbz
      calc
        (-1 : ZMod q) = -((b : ZMod q) ^ 2) * ((b : ZMod q) ^ 2)⁻¹ := by
          rw [neg_mul, mul_inv_cancel₀ hb2]
        _ = (a : ZMod q) ^ 2 * ((b : ZMod q) ^ 2)⁻¹ := by rw [← h1]
        _ = ((a : ZMod q) * (b : ZMod q)⁻¹) * ((a : ZMod q) * (b : ZMod q)⁻¹) := by
          rw [sq, sq, mul_inv]; ring
    have hne : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
    exact hne hq3
  have ha2 : q ∣ a ^ 2 := by
    have hb2 : q ∣ b ^ 2 := dvd_trans hb (dvd_pow_self b (by norm_num))
    exact (Nat.dvd_add_left hb2).mp h
  exact ⟨hq.dvd_of_dvd_pow ha2, hb⟩

private lemma not_sum_two_sq_of_odd_prime_pow {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) :
    ∀ {k m : ℕ}, q ^ (2 * k + 1) ∣ m → ¬ q ^ (2 * k + 2) ∣ m →
      ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m := by
  intro k
  induction k with
  | zero =>
    intro m hdvd hndvd a b heq
    subst heq
    have hq1 : q ∣ a ^ 2 + b ^ 2 := by simpa using hdvd
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := prime_dvd_of_dvd_sq_add_sq hq hq3 hq1
    apply hndvd
    refine ⟨a' ^ 2 + b' ^ 2, ?_⟩
    ring
  | succ k ih =>
    intro m hdvd hndvd a b heq
    subst heq
    have hq1 : q ∣ a ^ 2 + b ^ 2 := dvd_trans (dvd_pow_self q (by omega)) hdvd
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := prime_dvd_of_dvd_sq_add_sq hq hq3 hq1
    have hfac : (q * a') ^ 2 + (q * b') ^ 2 = q ^ 2 * (a' ^ 2 + b' ^ 2) := by ring
    have hq2pos : 0 < q ^ 2 := pow_pos hq.pos 2
    rw [hfac] at hdvd hndvd
    have h1 : q ^ (2 * k + 1) ∣ a' ^ 2 + b' ^ 2 := by
      have he1 : q ^ (2 * (k + 1) + 1) = q ^ 2 * q ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he1] at hdvd
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hq2pos)).mp hdvd
    have h2 : ¬ q ^ (2 * k + 2) ∣ a' ^ 2 + b' ^ 2 := by
      intro hc
      apply hndvd
      have he2 : q ^ (2 * (k + 1) + 2) = q ^ 2 * q ^ (2 * k + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [he2]
      exact mul_dvd_mul_left (q ^ 2) hc
    exact ih h1 h2 a' b' rfl

-- ============================================================================
-- Section 2: Certified primality of the 41 witness primes (q ≡ 3 mod 4)
-- ============================================================================

private def noDivisorsFrom : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | q, d, fuel + 1 =>
    if d * d > q then true
    else if q % d == 0 then false
    else noDivisorsFrom q (d + 1) fuel

private def isPrime3Mod4 (q : ℕ) : Bool :=
  (q ≥ 3) && (q % 4 == 3) && noDivisorsFrom q 2 q

private lemma noDivisorsFrom_sound {q : ℕ} :
    ∀ fuel d : ℕ, 2 ≤ d → noDivisorsFrom q d fuel = true →
      q ≤ d + fuel → ∀ m : ℕ, d ≤ m → m * m ≤ q → ¬ m ∣ q := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd _ hle m hdm hmq
    have : m ≥ 2 := by omega
    nlinarith
  | succ fuel ih =>
    intro d hd hcheck hle m hdm hmq
    unfold noDivisorsFrom at hcheck
    split at hcheck
    · next hgt => nlinarith
    · split at hcheck
      · simp at hcheck
      · next hnd =>
        rcases eq_or_lt_of_le hdm with rfl | hlt
        · intro hdiv
          apply hnd
          exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) (by omega) hcheck (by omega) m (by omega) hmq

private lemma isPrime3Mod4_sound {q : ℕ} (h : isPrime3Mod4 q = true) :
    q.Prime ∧ q % 4 = 3 := by
  unfold isPrime3Mod4 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hq3, hmod4⟩, hnd⟩ := h
  refine ⟨?_, hmod4⟩
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmq hdiv => ?_⟩
  by_cases hsq : m * m ≤ q
  · exact noDivisorsFrom_sound q 2 (by omega) hnd (by omega) m hm2 hsq hdiv
  · obtain ⟨r, hr⟩ := hdiv
    have hr2 : 2 ≤ r := by
      rcases r with _ | _ | r
      · simp at hr; omega
      · simp at hr; omega
      · omega
    have hrsq : r * r ≤ q := by nlinarith
    exact noDivisorsFrom_sound q 2 (by omega) hnd (by omega) r hr2 hrsq ⟨m, by linarith⟩

private lemma witPrimes_all_valid : ∀ q ∈ witPrimes, q.Prime ∧ q % 4 = 3 := by
  have hall : witPrimes.all isPrime3Mod4 = true := by decide
  intro q hq
  exact isPrime3Mod4_sound (List.all_eq_true.mp hall q hq)

-- ============================================================================
-- Section 3: Exact central binomial table and monotonicity bound
-- ============================================================================

private lemma centralBinom_le_succ (n : ℕ) :
    Nat.centralBinom n ≤ Nat.centralBinom (n + 1) := by
  have h := Nat.succ_mul_centralBinom_succ n
  nlinarith

private lemma centralBinom_mono {a b : ℕ} (hab : a ≤ b) :
    Nat.centralBinom a ≤ Nat.centralBinom b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (centralBinom_le_succ _)

private def checkCbRec : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | k, v, w :: rest => ((k + 1) * w == 2 * (2 * k + 1) * v) && checkCbRec (k + 1) w rest

private lemma checkCbRec_sound :
    ∀ (rest : List ℕ) (k v : ℕ), v = Nat.centralBinom k → checkCbRec k v rest = true →
      ∀ (j : ℕ) (hj : j < rest.length), rest[j] = Nat.centralBinom (k + 1 + j) := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ j hj; simp at hj
  | cons w rest ih =>
    intro k v hv hcheck j hj
    unfold checkCbRec at hcheck
    simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨hstep, hrest⟩ := hcheck
    have hw : w = Nat.centralBinom (k + 1) := by
      have hrec := Nat.succ_mul_centralBinom_succ k
      rw [← hv] at hrec
      have hmul : (k + 1) * w = (k + 1) * Nat.centralBinom (k + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul
    cases j with
    | zero => simpa using hw
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 := ih (k + 1) w hw hrest j' (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

set_option maxRecDepth 4000 in
private lemma cbTable_len : cbTable.length = 142 := by decide

private lemma cbTable_head : cbTable.head? = some 1 := rfl

set_option maxRecDepth 4000 in
private lemma cbTable_rec : checkCbRec 0 1 cbTable.tail = true := by decide

private lemma cbTable_eq_centralBinom (k : ℕ) (hk : k < cbTable.length) :
    cbTable[k] = Nat.centralBinom k := by
  cases k with
  | zero =>
    have h0 : cbTable[0]'(by omega) = 1 := by
      have h := cbTable_head
      rw [List.head?_eq_getElem?] at h
      rw [List.getElem?_eq_getElem hk] at h
      exact Option.some.inj h
    simpa [Nat.centralBinom_zero] using h0
  | succ j =>
    have hj : j < cbTable.tail.length := by
      rw [List.length_tail]; omega
    have htail : cbTable.tail[j]'hj = Nat.centralBinom (0 + 1 + j) :=
      checkCbRec_sound cbTable.tail 0 1 (by simp [Nat.centralBinom_zero]) cbTable_rec j hj
    rw [List.getElem_tail] at htail
    simpa [Nat.add_comm] using htail

set_option maxRecDepth 4000 in
private lemma cbTable_141_eq :
    cbTable[141]? = some 368883536251834287174280527557380134688585425618221788317462166709749903272457336080 := by
  decide

private lemma targetN_lt_centralBinom_141 : targetN < Nat.centralBinom 141 := by
  have h1 : cbTable[141]'(by rw [cbTable_len]; omega) = Nat.centralBinom 141 :=
    cbTable_eq_centralBinom 141 (by rw [cbTable_len]; omega)
  have h2 : cbTable[141]? = some (cbTable[141]'(by rw [cbTable_len]; omega)) :=
    List.getElem?_eq_getElem (by rw [cbTable_len]; omega)
  have h3 : Nat.centralBinom 141 =
      368883536251834287174280527557380134688585425618221788317462166709749903272457336080 := by
    rw [← h1]
    exact Option.some.inj (h2.symm.trans cbTable_141_eq)
  rw [h3]
  decide

private lemma index_lt_141 {c d a b : ℕ}
    (h : targetN = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d) :
    c < 141 ∧ d < 141 := by
  have hlt := targetN_lt_centralBinom_141
  constructor
  · by_contra hc
    have hle : Nat.centralBinom 141 ≤ Nat.centralBinom c := centralBinom_mono (by omega)
    omega
  · by_contra hd
    have hle : Nat.centralBinom 141 ≤ Nat.centralBinom d := centralBinom_mono (by omega)
    omega

-- ============================================================================
-- Section 4: Pairwise non-representability checker (pure kernel `decide`)
-- ============================================================================

private def checkRow (cbC : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | cbD :: restD, wits =>
    let s := cbC + cbD
    if targetN < s then
      checkRow cbC restD wits
    else
      let m := targetN - s
      if m % 4 == 3 then
        checkRow cbC restD wits
      else
        match wits with
        | [] => false
        | (q, k) :: restW =>
          witPrimes.contains q &&
          (m % (q ^ (2 * k + 1)) == 0) &&
          (m % (q ^ (2 * k + 2)) != 0) &&
          checkRow cbC restD restW

private def checkAll : List ℕ → List (List (ℕ × ℕ)) → Bool
  | [], _ => true
  | _, [] => false
  | cbC :: rest, row :: rows =>
    checkRow cbC (cbC :: rest) row && checkAll rest rows

private lemma checkRow_sound (cbC : ℕ) :
    ∀ (ds : List ℕ) (wits : List (ℕ × ℕ)), checkRow cbC ds wits = true →
      ∀ cbD ∈ ds, ∀ a b : ℕ, targetN ≠ a ^ 2 + b ^ 2 + cbC + cbD := by
  intro ds
  induction ds with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons cbD restD ih =>
    intro wits hcheck x hx a b heq
    unfold checkRow at hcheck
    simp only [List.mem_cons] at hx
    by_cases hgt : targetN < cbC + cbD
    · simp only [hgt, ite_true] at hcheck
      rcases hx with rfl | hx'
      · omega
      · exact ih wits hcheck x hx' a b heq
    · simp only [hgt, ite_false] at hcheck
      by_cases hm4 : (targetN - (cbC + cbD)) % 4 = 3
      · simp only [beq_iff_eq.mpr hm4, ite_true] at hcheck
        rcases hx with rfl | hx'
        · exact not_sum_two_sq_of_mod_four hm4 a b (by omega)
        · exact ih wits hcheck x hx' a b heq
      · have hbeq : ((targetN - (cbC + cbD)) % 4 == 3) = false := beq_false_of_ne hm4
        simp only [hbeq, Bool.false_eq_true, ite_false] at hcheck
        cases wits with
        | nil => simp at hcheck
        | cons w restW =>
          rcases w with ⟨q, k⟩
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcheck
          obtain ⟨⟨⟨hqmem, hdvd⟩, hndvd⟩, hrest⟩ := hcheck
          rcases hx with rfl | hx'
          · have hqin : q ∈ witPrimes := by simpa [List.contains_iff_mem] using hqmem
            obtain ⟨hqp, hq3⟩ := witPrimes_all_valid q hqin
            have hd1 : q ^ (2 * k + 1) ∣ targetN - (cbC + x) := Nat.dvd_of_mod_eq_zero hdvd
            have hd2 : ¬ q ^ (2 * k + 2) ∣ targetN - (cbC + x) := by
              intro hdiv
              exact hndvd (Nat.mod_eq_zero_of_dvd hdiv)
            exact not_sum_two_sq_of_odd_prime_pow hqp hq3 hd1 hd2 a b (by omega)
          · exact ih restW hrest x hx' a b heq

private lemma checkAll_sound :
    ∀ (cbs : List ℕ) (rows : List (List (ℕ × ℕ))), checkAll cbs rows = true →
      ∀ (i j : ℕ) (hi : i < cbs.length) (hj : j < cbs.length), i ≤ j →
        ∀ a b : ℕ, targetN ≠ a ^ 2 + b ^ 2 + cbs[i] + cbs[j] := by
  intro cbs
  induction cbs with
  | nil => intro _ _ _ _ hi; simp at hi
  | cons cbC rest ih =>
    intro rows hcheck i j hi hj hij a b
    cases rows with
    | nil => simp [checkAll] at hcheck
    | cons row restRows =>
      unfold checkAll at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨hrow, hrest⟩ := hcheck
      cases i with
      | zero =>
        have hmem : (cbC :: rest)[j]'hj ∈ cbC :: rest := List.getElem_mem hj
        exact checkRow_sound cbC (cbC :: rest) row hrow _ hmem a b
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih restRows hrest i' j' (by simpa using hi) (by simpa using hj) (by omega) a b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma checkAll_holds : checkAll (cbTable.take 141) witRows = true := by
  decide

private lemma targetN_not_rep :
    ¬ ∃ a b c d : ℕ, targetN = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d := by
  rintro ⟨a, b, c, d, h⟩
  obtain ⟨hc, hd⟩ := index_lt_141 h
  have hlen : (cbTable.take 141).length = 141 := by
    rw [List.length_take, cbTable_len]; omega
  have hget : ∀ k (hk : k < 141), (cbTable.take 141)[k]'(by rw [hlen]; exact hk) = Nat.centralBinom k := by
    intro k hk
    rw [List.getElem_take]
    exact cbTable_eq_centralBinom k (by rw [cbTable_len]; omega)
  rcases le_total c d with hcd | hdc
  · have hno := checkAll_sound (cbTable.take 141) witRows checkAll_holds c d
      (by rw [hlen]; exact hc) (by rw [hlen]; exact hd) hcd a b
    rw [hget c hc, hget d hd] at hno
    exact hno h
  · have hno := checkAll_sound (cbTable.take 141) witRows checkAll_holds d c
      (by rw [hlen]; exact hd) (by rw [hlen]; exact hc) hdc a b
    rw [hget d hd, hget c hc] at hno
    exact hno (by linarith)

end OMA.Proof_mo_301581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301581.main) := by
  intro hmain
  have h1 : 1 < OMA.Proof_mo_301581.targetN := by decide
  exact OMA.Proof_mo_301581.targetN_not_rep (hmain OMA.Proof_mo_301581.targetN h1)
