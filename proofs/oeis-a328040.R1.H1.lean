import OMAReductions.R_oeis_a328040_R1

private def smallProduct (B : ℕ) : ℕ :=
  ∏ k ∈ (Finset.range (B + 1)).filter Nat.Prime, k

private def testedPrime (B P n : ℕ) : Bool :=
  if n ≤ B then decide n.Prime else n.gcd P == 1

private theorem testedPrime_eq {B P n : ℕ} (hB : 0 < B) (hP : P = smallProduct B)
    (bound : n < (B + 1) ^ 2) : testedPrime B P n = decide n.Prime := by
  unfold testedPrime
  split
  · rfl
  next above =>
    subst P
    by_cases hp : n.Prime
    · have hc : n.Coprime (smallProduct B) := by
        unfold smallProduct
        apply Nat.Coprime.prod_right
        intro k hk
        have hle : k ≤ B := by
          simpa using (Finset.mem_filter.mp hk).1
        exact hp.coprime_iff_not_dvd.mpr fun h =>
          (not_le_of_gt (by omega : k < n))
            (Nat.le_of_dvd (Finset.mem_filter.mp hk).2.pos h)
      simp [hp, show n.gcd (smallProduct B) = 1 from hc]
    · have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hle : n.minFac ≤ B := by
        by_contra! h
        have hm : (B + 1) ^ 2 ≤ n.minFac ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
      have hprime := Nat.minFac_prime (by omega : n ≠ 1)
      have hd : n.minFac ∣ smallProduct B := by
        unfold smallProduct
        exact Finset.dvd_prod_of_mem id
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hprime⟩)
      have hn : n.gcd (smallProduct B) ≠ 1 := by
        intro e
        have h := Nat.dvd_gcd (Nat.minFac_dvd n) hd
        rw [e] at h
        exact hprime.ne_one (Nat.dvd_one.mp h)
      simp [hp, hn]

private def primeStep (B P p q : ℕ) : Bool :=
  (decide (p < q ∧ q < (B + 1) ^ 2) && testedPrime B P q) &&
    (List.range (q - p - 1)).all (fun j => !testedPrime B P (p + 1 + j))

private theorem primeStep_sound {B P i p q : ℕ} (hB : 0 < B) (hP : P = smallProduct B)
    (prev : Nat.nth Nat.Prime i = p) (checked : primeStep B P p q = true) :
    Nat.nth Nat.Prime (i + 1) = q := by
  obtain ⟨step, gap⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨bounds, hq⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨hpq, hbound⟩ := of_decide_eq_true bounds
  rw [testedPrime_eq hB hP hbound] at hq
  have hlt : p < Nat.nth Nat.Prime (i + 1) := by
    rw [← prev]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  apply le_antisymm
  · by_contra! h
    have bad := Nat.le_nth_of_lt_nth_succ h (of_decide_eq_true hq : q.Prime)
    omega
  · by_contra! h
    let j := Nat.nth Nat.Prime (i + 1) - p - 1
    have hj : j ∈ List.range (q - p - 1) := List.mem_range.mpr (by dsimp [j]; omega)
    have he : p + 1 + j = Nat.nth Nat.Prime (i + 1) := by dsimp [j]; omega
    have hh := List.all_eq_true.mp gap _ hj
    rw [he, testedPrime_eq hB hP (h.trans hbound)] at hh
    simp [Nat.prime_nth_prime] at hh


private def prefixProduct : ℕ := 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570

private def rotationProduct : ℕ := 3195174693610646186467512347408588880563505575865527011435948697510762485028701987318639775578220795353253837567838524659619131137296078789701832713509800611784822357589736944894509100858653686369737687776024793841687437852295788521679102798003684463663988199480149953419853269098049020202746678039009764850918823450439876137220809710279164573608976727258977348663414761542190791510474161895342451500516940904734285551949383247586374679008690757505007737788250394039436472724726311826220749030542335900365023573775795611578509607123372233798725004178426172694884826949022606134394069508838515326261453463396209515353222161490410191521945913693244959411511362770

private def replay (p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (gap, digit) :: rest =>
    let q := p + 2 * gap
    let b := q - digit
    let r := digit * b + 1
    primeStep 323 prefixProduct p q &&
      (decide (2 ≤ digit ∧ digit < b ∧ r < 1570 ^ 2) &&
        (testedPrime 1569 rotationProduct r && replay q rest))



private theorem twoDigits {b d : ℕ} (hb : 1 < b) (hd : d < b) :
    Nat.digits b (b + d) = [d, 1] := by
  have hv : Nat.ofDigits b [d, 1] = b + d := by
    simp [Nat.ofDigits, Nat.add_comm]
  rw [← hv]
  exact Nat.digits_ofDigits b hb [d, 1] (by simp [hd, hb]) (by simp)

private theorem rotationPrime {b d : ℕ} (hp : (b + d).Prime)
    (hr : (d * b + 1).Prime) (i : ℕ) (hi : i < ([d, 1] : List ℕ).length) :
    (Nat.ofDigits b (([d, 1] : List ℕ).rotate i)).Prime := by
  simp at hi
  interval_cases i
  · simpa [List.rotate, Nat.ofDigits, Nat.add_comm] using hp
  · simpa [List.rotate, Nat.ofDigits, Nat.add_comm, Nat.mul_comm] using hr

open OMA.S_oeis_a328040

private theorem goodBase {i q d : ℕ} (rank : Nat.nth Nat.Prime (i + 1) = q)
    (hd : 2 ≤ d) (hdb : d < q - d) (hr : (d * (q - d) + 1).Prime) :
    0 < a (i + 2) := by
  classical
  let b := q - d
  have hb : 1 < b := by omega
  have hsum : b + d = q := by omega
  have hq : q.Prime := rank ▸ Nat.prime_nth_prime (i + 1)
  have he : i + 2 - 1 = i + 1 := by omega
  unfold a
  rw [he, rank]
  apply Finset.card_pos.mpr
  use b
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  refine ⟨⟨hb, by omega⟩, ?_⟩
  have hdigs : Nat.digits b q = [d, 1] := hsum ▸ twoDigits hb hdb
  unfold IsGood
  rw [hdigs]
  refine ⟨by simp, ?_, ?_⟩
  · intro h
    have := h d (by simp)
    omega
  · intro k hk
    exact rotationPrime (hsum.symm ▸ hq) hr k hk

private def finalPrime (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => p
  | (gap, _) :: rest => finalPrime (p + 2 * gap) rest

private theorem replay_sound {rows : List (ℕ × ℕ)} {i p : ℕ}
    (hPrefix : prefixProduct = smallProduct 323) (hRotation : rotationProduct = smallProduct 1569)
    (rank : Nat.nth Nat.Prime i = p) (ok : replay p rows = true) :
    Nat.nth Nat.Prime (i + rows.length) = finalPrime p rows ∧
      ∀ j < rows.length, 0 < a (i + j + 2) := by
  induction rows generalizing i p with
  | nil => simpa [finalPrime] using rank
  | cons row rest ih =>
    obtain ⟨gap, d⟩ := row
    simp only [replay, Bool.and_eq_true] at ok
    obtain ⟨hstep, hbounds, hrot, hrest⟩ := ok
    obtain ⟨hd, hdb, hrBound⟩ := of_decide_eq_true hbounds
    have hrank := primeStep_sound (by decide : 0 < 323) hPrefix rank hstep
    rw [testedPrime_eq (by decide : 0 < 1569) hRotation hrBound] at hrot
    have hw := goodBase hrank hd hdb (of_decide_eq_true hrot)
    obtain ⟨hend, htail⟩ := ih hrank hrest
    constructor
    · simpa [finalPrime, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hend
    · intro j hj
      cases j with
      | zero => simpa using hw
      | succ j =>
        have hj' : j < rest.length := by simpa using hj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail j hj'

private def primeFactor (n : ℕ) : ℕ := if n.Prime then n else 1

private def intervalProduct (a b : ℕ) : ℕ := ∏ k ∈ Finset.Ico a b, primeFactor k

private theorem productStep {a b : ℕ} (h : a ≤ b) :
    intervalProduct 0 a * intervalProduct a b = intervalProduct 0 b :=
  Finset.prod_Ico_consecutive primeFactor (Nat.zero_le a) h

private theorem intervalProduct_eq (B : ℕ) : intervalProduct 0 (B + 1) = smallProduct B := by
  simp only [intervalProduct, Nat.Ico_zero_eq_range, smallProduct, Finset.prod_filter, primeFactor]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix0 : intervalProduct 0 0 = 1 := by simp [intervalProduct]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix64 : intervalProduct 0 64 = 117288381359406970983270 := by
  rw [← productStep (a := 0) (by decide : 0 ≤ 64), prefix0]
  have part : intervalProduct 0 64 = 117288381359406970983270 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix128 : intervalProduct 0 128 = 4014476939333036189094441199026045136645885247730 := by
  rw [← productStep (a := 64) (by decide : 64 ≤ 128), prefix64]
  have part : intervalProduct 64 128 = 34227405074603836560875299 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix192 : intervalProduct 0 192 = 1030893141925860008499560888835674370998623848299590975192766715520279329390 := by
  rw [← productStep (a := 128) (by decide : 128 ≤ 192), prefix128]
  have part : intervalProduct 128 192 = 256793888096697409033264943 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix256 : intervalProduct 0 256 = 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 := by
  rw [← productStep (a := 192) (by decide : 192 ≤ 256), prefix192]
  have part : intervalProduct 192 256 = 62340438891512738845905557 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix320 : intervalProduct 0 320 = 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570 := by
  rw [← productStep (a := 256) (by decide : 256 ≤ 320), prefix256]
  have part : intervalProduct 256 320 = 301267963553611276612954292159 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix324 : intervalProduct 0 324 = 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570 := by
  rw [← productStep (a := 320) (by decide : 320 ≤ 324), prefix320]
  have part : intervalProduct 320 324 = 1 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix388 : intervalProduct 0 388 = 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 := by
  rw [← productStep (a := 324) (by decide : 324 ≤ 388), prefix324]
  have part : intervalProduct 324 388 = 34016907601341606554861509 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix452 : intervalProduct 0 452 = 47952908052796135760256600170199578387740533448517890811411728517171138658867337095151452769077564443190074989606933241597341551376625294861617115261811011811910212652094403655944384810 := by
  rw [← productStep (a := 388) (by decide : 388 ≤ 452), prefix388]
  have part : intervalProduct 388 452 = 72808764496316496331190750437 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix516 : intervalProduct 0 516 = 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030 := by
  rw [← productStep (a := 452) (by decide : 452 ≤ 516), prefix452]
  have part : intervalProduct 452 516 = 666572322412739718027282163 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix580 : intervalProduct 0 580 = 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246548986185390 := by
  rw [← productStep (a := 516) (by decide : 516 ≤ 580), prefix516]
  have part : intervalProduct 516 580 = 4740364984002925064297113 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix644 : intervalProduct 0 644 = 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543108565790 := by
  rw [← productStep (a := 580) (by decide : 580 ≤ 644), prefix580]
  have part : intervalProduct 580 644 = 4631454793206773160728615476361 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix708 : intervalProduct 0 708 = 19467773070115377343221509599623925236459751278180415885837207534756855405403128279156705968461708578168638327032034542684864920135818987044810141311008655898015207220772515212093850725541003213054560185603695585660265284153421684796257245143362498012760214539505870197264858636122745485373430 := by
  rw [← productStep (a := 644) (by decide : 644 ≤ 708), prefix644]
  have part : intervalProduct 644 708 = 27741174101422007528034517 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix772 : intervalProduct 0 772 = 966072792968730392469808457293115512631823389063740729669105567800949116207463778390037151787554327449441727696753366072621399640939346621296908804873224246143119787456062236904853095635714696510216979282054140438332660563404160437741749275827301251463688094370917827835643040854008553610392106023754728254960143594960730 := by
  rw [← productStep (a := 708) (by decide : 708 ≤ 772), prefix708]
  have part : intervalProduct 708 772 = 49624206604900849265563157111 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix836 : intervalProduct 0 836 = 142362238228530100452472381012661049227615306041135602384311390729360372764398484807850162334772744087639904828171073665317251138229836528744776306701510012867123622953617400216516063525928797867671746561075462131223619055896753987425733020493817354699720874919856024320172639141643003249457566363448724516405175975846007180969981634156237646125410 := by
  rw [← productStep (a := 772) (by decide : 772 ≤ 836), prefix772]
  have part : intervalProduct 772 836 = 147361812965514335221364117 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix900 : intervalProduct 0 900 = 39169714497218269431095130947561967435960269058312086297124216378468556401875673289422977602743393018989252206069946262429068548750377847406362785661230847712883579282943383335594105218408472162260618301649599660338380871739304422828302182366939708610198584427426892521757483148943645233594796791296895074253280745956118906986594589785240514227036841641736224221103083496110 := by
  rw [← productStep (a := 836) (by decide : 836 ≤ 900), prefix836]
  have part : intervalProduct 836 900 = 275141181991956514984411271 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix964 : intervalProduct 0 964 = 21987679069715120173051557896360247236084372204218631407773974808442505901953687107098598878530664539781141339742797745272030758781910696924653544662351076522227674411153966304506110520864591629471575805610086891467289836951845585046509151209461881067211830673930265732584114675845393643541311975031839600713751209719095976026965339909632783834841172687338404928019355885491703626685991003545403590 := by
  rw [← productStep (a := 900) (by decide : 900 ≤ 964), prefix900]
  have part : intervalProduct 900 964 = 561343868648228916045269 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1028 : intervalProduct 0 1028 = 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530 := by
  rw [← productStep (a := 964) (by decide : 964 ≤ 1028), prefix964]
  have part : intervalProduct 964 1028 = 947464913227862193512902224467 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1092 : intervalProduct 0 1092 = 36339246034224056803842323734098694939972679205549718871207095852312972773378781218955807003940270415464985082597148094751832107940044371558514510315866276874047180522064441931054135396162587514075861863645292115004917330856445271395245241819530121111074316789679427606687998720176068393274782890704376869159335083665522295437312799262511301229445273459625201520924126905982825587221590280833751453857204405216912450976216426181394472003989083849457922885010 := by
  rw [← productStep (a := 1028) (by decide : 1028 ≤ 1092), prefix1028]
  have part : intervalProduct 1028 1092 = 1744349025253890849366301728817 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1156 : intervalProduct 0 1156 = 100170827783160516020927195602424238112707840245321201229994351438692207686493522184814569042682353315165372535425978052770006659336962837513908655230015615187851590374165921682662817413811024967900208589177781798882097306526208167134590426258581098103446716578895678704470876663423671526120467228690264303701683905754282528133598356001098742582509404821835698126231016091198518108222584410545865663528510926918463760431563328701700414587369967698290059957060208183805480959513058109390 := by
  rw [← productStep (a := 1092) (by decide : 1092 ≤ 1156), prefix1092]
  have part : intervalProduct 1092 1156 = 2756546673775793423869659439 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1220 : intervalProduct 0 1220 = 404495150498774242974114636823285085353100057038595374142868870794190156455209397040602668262436944137757695388874089681938721904277755827795986079050292022927976710834117286960991695651068535794983979551952206987525409229288445095159319562418205129390690385167827282218642099983332741133081506017641652876939003904172856065034141856824136016582951996318160906433210137118338450914397406534344400466726061571249901778945416217995055876281786408676185064304432292979863674529059619381517881463146405881200493770 := by
  rw [← productStep (a := 1156) (by decide : 1156 ≤ 1220), prefix1156]
  have part : intervalProduct 1156 1220 = 4038053387902350731161043 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1284 : intervalProduct 0 1284 = 3050673140142085673994666222303916671028193922207023840589988735768259889043976082404650545486818587674162164258726499512754600917177896342998318521071736700585906448420204345306591223599948930633364480649268861979969780578403531283252628824130736795023304731164904470542468684644753327286568006767851119156209130810191172737233125590752768804631527001423285367358213319912161455278753332609786058322106554166999837918661512507083495598608543006115897524963337523543399588938973389498292080354162465632408468700629489625993717793631156270 := by
  rw [← productStep (a := 1220) (by decide : 1220 ≤ 1284), prefix1220]
  have part : intervalProduct 1220 1284 = 7541927601308362891585986251 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1348 : intervalProduct 0 1348 = 33731111319845367285094918836559389560257419454971766766734033882292654927967549702443671746722888067193607899974322844197762036649040264235906070006171452634051195098337376906774481125774315340857409947541605772076925932868055035897765940067024000558482296770945081777733437774267889614250262119684197582891327637336656497870563953275782550327062228029171770945144856554001814187198437781892624865062409324463557572736842300098270262829415565765435386805774571770713938627099596589591505344315663263156505333482163750311212250205884898304927166396236415563196282730 := by
  rw [← productStep (a := 1284) (by decide : 1284 ≤ 1348), prefix1284]
  have part : intervalProduct 1284 1348 = 11056940475200936946446215699 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1412 : intervalProduct 0 1412 = 234557980113179085436275137081484342411764457054977003809596433288745224553619967192296775308204347420686029851364069288861589640001536927621431967230185999430033029702007393978659078558205152170198713092853410826825335962454437028131192648473178920856375715066237191717730840098202433061077621677282063343639492837390610264413870721015201153535504400091515712259158833371350326958098051364641400474137770449068676809090353794872805217888434388131185224703576082463827170228159824441158973810988871110917641239744795184136997041072909298892351383483898992739497799399689667285315184330 := by
  rw [← productStep (a := 1348) (by decide : 1348 ≤ 1412), prefix1348]
  have part : intervalProduct 1348 1412 = 6953757849513223921 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1476 : intervalProduct 0 1476 = 9189414087491039800880055609146522608640643105710865848524831931143932408765270813943136733480610427141427827168818980561173676774505553959155462375635200349289561211614264532001730364154844778738378568626947597222427066339686267023434687656281991821410303331300350025119702187952416937287517972284229291367191868188561306640463207376861638527435083849567105972953756885305836802485587419093231307441697083897783707881090616860003137399108322810240796894808935587729160656382418392094202940338440165153847121104809166464739518796564902972032381814182975606086119103246399044321497028008027937126480989340561536762110 := by
  rw [← productStep (a := 1412) (by decide : 1412 ≤ 1476), prefix1412]
  have part : intervalProduct 1412 1476 = 39177580242876226591758005096467 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1540 : intervalProduct 0 1540 = 352363322710529653218326154994896173961986614671046805423831808191336683844797702226115200532869512281656060096827919765041365273054719141812801211084454889726431406539580786094910361343945394398200550831147400016278606238092711885178174300178164167532233820178584548444075674359728163888376349809325842527515846477596172472804951094946429604615035630666409687638906808112096908222105986356132939864914424261094339492412847202825323966140365496092976384218887914827590235033377176648912297695804446372141552232772034904560700264968525791795788765048979344275818975542221282107779207817790067814197542324466570365676419343361771027712938555094790 := by
  rw [← productStep (a := 1476) (by decide : 1476 ≤ 1540), prefix1476]
  have part : intervalProduct 1476 1540 = 38344481961062049856380289789 := by decide +kernel
  rw [part]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix1570 : intervalProduct 0 1570 = 3195174693610646186467512347408588880563505575865527011435948697510762485028701987318639775578220795353253837567838524659619131137296078789701832713509800611784822357589736944894509100858653686369737687776024793841687437852295788521679102798003684463663988199480149953419853269098049020202746678039009764850918823450439876137220809710279164573608976727258977348663414761542190791510474161895342451500516940904734285551949383247586374679008690757505007737788250394039436472724726311826220749030542335900365023573775795611578509607123372233798725004178426172694884826949022606134394069508838515326261453463396209515353222161490410191521945913693244959411511362770 := by
  rw [← productStep (a := 1540) (by decide : 1540 ≤ 1570), prefix1540]
  have part : intervalProduct 1540 1570 = 9067841309452963 := by decide +kernel
  rw [part]

private theorem prefixProduct_eq : prefixProduct = smallProduct 323 :=
  prefix324.symm.trans (intervalProduct_eq 323)
private theorem rotationProduct_eq : rotationProduct = smallProduct 1569 :=
  prefix1570.symm.trans (intervalProduct_eq 1569)

private theorem rank1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three

private def block0 : List (ℕ × ℕ) := [
  (1, 2), (1, 2), (2, 5), (1, 3), (2, 2), (1, 4), (2, 2), (3, 14), (1, 10), (3, 7), (2, 6), (1, 10),
  (2, 5), (3, 11), (3, 14), (1, 6), (3, 28), (2, 5), (1, 3), (3, 9), (2, 6), (3, 20), (4, 42), (2, 35),
  (1, 33), (2, 30), (1, 39), (2, 35), (7, 42), (2, 21), (3, 35), (1, 34), (5, 30), (1, 46), (3, 42), (3, 58),
  (2, 35), (3, 33), (3, 14), (1, 11), (5, 21), (1, 28), (2, 15), (1, 35), (6, 46), (6, 13), (2, 17), (1, 39),
  (2, 23), (3, 29), (1, 21), (5, 20), (3, 47), (3, 33), (3, 14), (1, 40), (3, 39), (2, 50), (1, 10), (5, 33),
  (7, 34), (2, 21), (1, 33), (2, 42), (7, 51), (3, 15), (5, 7), (1, 19), (2, 23), (3, 14), (4, 10), (3, 63),
  (3, 60), (2, 26), (3, 35), (4, 12), (2, 30), (4, 19), (5, 39), (1, 15), (5, 11), (1, 15), (3, 21), (2, 35),
  (3, 14), (4, 58), (2, 6), (1, 21), (2, 5), (6, 45), (4, 25), (2, 21), (4, 44), (2, 48), (3, 15), (6, 15),
  (1, 55), (9, 7), (3, 22), (5, 47), (3, 17), (3, 35), (1, 21), (3, 5), (5, 15), (3, 42), (3, 39), (1, 6),
  (3, 35), (3, 28), (2, 45), (1, 10), (6, 15), (5, 14), (1, 55), (2, 38), (3, 3), (3, 35), (1, 31), (6, 15),
  (2, 14), (3, 12), (4, 55), (5, 11), (4, 49), (5, 5), (4, 13), (3, 15)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked0 : replay 3 block0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound0 : Nat.nth Nat.Prime 129 = 733 ∧
    ∀ j < 128, 0 < a (1 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq rank1 blockChecked0

private def block1 : List (ℕ × ℕ) := [
  (3, 34), (2, 28), (4, 10), (3, 15), (2, 20), (4, 10), (2, 3), (7, 22), (5, 38), (6, 14), (1, 6), (5, 42),
  (1, 20), (2, 57), (1, 30), (5, 14), (7, 55), (2, 17), (1, 55), (2, 2), (7, 7), (2, 35), (1, 13), (2, 42),
  (10, 33), (2, 57), (4, 51), (5, 5), (4, 42), (2, 10), (3, 44), (3, 15), (7, 42), (2, 5), (3, 35), (3, 38),
  (4, 61), (3, 10), (6, 21), (2, 33), (3, 14), (1, 6), (5, 21), (1, 30), (3, 19), (5, 35), (1, 6), (5, 11),
  (1, 51), (3, 46), (9, 42), (2, 24), (1, 33), (2, 15), (3, 18), (3, 35), (4, 60), (3, 21), (3, 30), (11, 20),
  (1, 13), (5, 8), (4, 55), (5, 35), (3, 42), (3, 38), (4, 21), (6, 30), (2, 44), (3, 5), (3, 39), (1, 21),
  (3, 19), (6, 10), (5, 5), (9, 42), (1, 6), (2, 30), (3, 35), (1, 15), (3, 42), (2, 55), (1, 45), (2, 20),
  (6, 38), (1, 34), (3, 7), (17, 35), (3, 2), (3, 33), (4, 16), (9, 34), (5, 14), (7, 45), (2, 17), (1, 15),
  (2, 53), (3, 44), (4, 28), (2, 56), (1, 33), (3, 31), (6, 15), (5, 51), (1, 21), (2, 5), (1, 26), (2, 30),
  (3, 30), (6, 62), (6, 5), (4, 42), (6, 3), (3, 31), (2, 6), (3, 11), (4, 37), (2, 31), (4, 25), (2, 38),
  (7, 7), (2, 11), (3, 60), (1, 10), (2, 3), (3, 20), (1, 55), (3, 45)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked1 : replay 733 block1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound1 : Nat.nth Nat.Prime 257 = 1627 ∧
    ∀ j < 128, 0 < a (129 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound0.1 blockChecked1

private def block2 : List (ℕ × ℕ) := [
  (5, 20), (10, 7), (3, 18), (2, 14), (1, 3), (12, 13), (2, 14), (1, 33), (5, 15), (6, 60), (1, 15), (5, 28),
  (4, 36), (3, 60), (3, 13), (3, 30), (9, 7), (3, 43), (2, 2), (1, 34), (6, 6), (5, 26), (6, 17), (4, 11),
  (8, 35), (7, 6), (3, 55), (2, 21), (1, 13), (2, 47), (1, 10), (5, 35), (6, 42), (3, 45), (3, 21), (9, 6),
  (1, 15), (8, 14), (1, 21), (11, 23), (3, 5), (4, 30), (3, 13), (2, 23), (1, 10), (2, 50), (4, 31), (3, 22),
  (5, 12), (1, 39), (5, 35), (7, 51), (5, 26), (3, 35), (6, 2), (1, 18), (2, 47), (1, 49), (5, 39), (6, 21),
  (1, 46), (8, 21), (1, 10), (3, 42), (2, 11), (1, 22), (5, 30), (4, 22), (9, 9), (12, 7), (2, 14), (3, 15),
  (4, 30), (8, 14), (1, 6), (2, 33), (4, 21), (8, 12), (1, 15), (2, 18), (4, 45), (3, 42), (3, 28), (2, 15),
  (6, 44), (1, 10), (11, 2), (3, 21), (1, 7), (3, 7), (2, 11), (3, 39), (7, 40), (3, 39), (2, 15), (1, 43),
  (3, 34), (2, 28), (3, 33), (6, 26), (3, 2), (3, 36), (7, 40), (2, 11), (3, 5), (6, 14), (4, 2), (3, 3),
  (2, 7), (13, 35), (9, 15), (5, 21), (4, 40), (2, 21), (3, 14), (1, 10), (3, 27), (11, 14), (6, 6), (1, 28),
  (8, 29), (4, 30), (2, 17), (6, 11), (7, 7), (5, 35), (1, 39), (2, 11)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked2 : replay 1627 block2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound2 : Nat.nth Nat.Prime 385 = 2663 ∧
    ∀ j < 128, 0 < a (257 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound1.1 blockChecked2

private def block3 : List (ℕ × ℕ) := [
  (4, 6), (3, 7), (3, 21), (2, 35), (1, 15), (2, 5), (3, 14), (4, 12), (2, 6), (1, 30), (3, 10), (5, 14),
  (1, 14), (5, 20), (4, 19), (2, 23), (7, 2), (5, 12), (6, 14), (1, 5), (3, 7), (2, 14), (1, 31), (8, 5),
  (7, 21), (2, 9), (3, 21), (4, 31), (3, 19), (2, 5), (9, 14), (4, 22), (5, 2), (3, 12), (3, 14), (4, 22),
  (5, 12), (6, 35), (7, 15), (2, 20), (3, 30), (3, 5), (1, 7), (14, 29), (1, 26), (5, 26), (4, 9), (2, 2),
  (7, 34), (2, 21), (4, 19), (6, 30), (3, 28), (6, 11), (2, 3), (3, 20), (10, 15), (5, 25), (1, 6), (8, 2),
  (13, 18), (2, 12), (1, 14), (6, 30), (3, 15), (2, 20), (6, 5), (3, 3), (4, 27), (2, 15), (4, 10), (11, 17),
  (1, 6), (2, 14), (1, 28), (6, 30), (14, 9), (1, 21), (3, 10), (3, 7), (3, 19), (2, 12), (3, 14), (1, 20),
  (6, 28), (2, 14), (6, 4), (1, 21), (5, 4), (1, 7), (8, 21), (1, 10), (8, 5), (3, 11), (10, 10), (8, 14),
  (4, 7), (2, 10), (1, 18), (2, 9), (1, 18), (11, 14), (4, 13), (6, 21), (3, 19), (5, 20), (1, 15), (2, 26),
  (3, 20), (1, 6), (3, 7), (5, 23), (1, 10), (6, 22), (5, 14), (1, 13), (5, 21), (7, 28), (3, 26), (2, 29),
  (3, 11), (4, 5), (3, 7), (3, 28), (8, 14), (6, 17), (1, 13), (2, 14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked3 : replay 2663 block3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound3 : Nat.nth Nat.Prime 513 = 3677 ∧
    ∀ j < 128, 0 < a (385 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound2.1 blockChecked3

private def block4 : List (ℕ × ℕ) := [
  (7, 6), (3, 12), (2, 11), (4, 4), (5, 14), (4, 10), (3, 23), (3, 21), (11, 20), (3, 10), (1, 10), (5, 14),
  (7, 10), (2, 2), (3, 2), (9, 2), (1, 7), (5, 5), (7, 4), (2, 14), (1, 3), (5, 6), (7, 7), (2, 5),
  (4, 4), (9, 14), (2, 5), (3, 12), (1, 24), (2, 8), (3, 15), (1, 25), (6, 6), (2, 20), (10, 19), (11, 11),
  (6, 11), (1, 13), (2, 14), (3, 23), (3, 24), (1, 10), (3, 13), (11, 24), (1, 21), (3, 7), (8, 3), (3, 19),
  (6, 17), (1, 5), (3, 4), (6, 6), (8, 4), (1, 21), (2, 3), (3, 9), (7, 7), (2, 17), (1, 14), (9, 13),
  (12, 22), (5, 21), (3, 15), (1, 19), (5, 5), (1, 21), (5, 6), (1, 15), (5, 11), (3, 24), (1, 15), (5, 11),
  (1, 22), (5, 13), (3, 11), (4, 19), (15, 4), (5, 5), (1, 6), (5, 15), (4, 3), (3, 21), (5, 5), (9, 21),
  (3, 15), (6, 10), (6, 21), (1, 13), (9, 21), (3, 7), (2, 14), (3, 20), (3, 5), (9, 14), (1, 3), (5, 23),
  (7, 2), (3, 18), (2, 15), (1, 9), (2, 12), (12, 23), (1, 4), (6, 11), (3, 17), (8, 15), (4, 21), (3, 12),
  (3, 13), (9, 6), (8, 17), (1, 13), (2, 2), (3, 14), (1, 10), (3, 2), (3, 22), (5, 18), (3, 5), (6, 15),
  (6, 11), (9, 2), (1, 13), (3, 19), (2, 18), (9, 20), (4, 9), (12, 13)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked4 : replay 3677 block4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound4 : Nat.nth Nat.Prime 641 = 4783 ∧
    ∀ j < 128, 0 < a (513 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound3.1 blockChecked4

private def block5 : List (ℕ × ℕ) := [
  (2, 7), (1, 4), (2, 8), (3, 5), (1, 6), (6, 6), (2, 5), (7, 7), (15, 21), (5, 9), (3, 15), (6, 5),
  (7, 21), (3, 14), (5, 5), (6, 11), (1, 12), (2, 2), (3, 3), (4, 6), (3, 4), (5, 11), (1, 14), (2, 21),
  (7, 13), (3, 10), (3, 8), (2, 20), (3, 4), (1, 14), (5, 6), (1, 3), (8, 5), (6, 11), (4, 13), (9, 7),
  (2, 20), (3, 5), (6, 14), (1, 4), (3, 10), (3, 3), (3, 15), (14, 17), (3, 5), (7, 19), (2, 12), (4, 10),
  (5, 15), (4, 10), (6, 3), (9, 7), (2, 2), (1, 18), (2, 12), (12, 14), (6, 10), (3, 5), (1, 10), (8, 12),
  (3, 12), (3, 3), (7, 13), (5, 3), (7, 18), (2, 5), (15, 15), (3, 2), (3, 15), (3, 10), (4, 17), (3, 3),
  (2, 5), (1, 4), (6, 19), (3, 7), (2, 7), (1, 18), (3, 3), (11, 2), (3, 17), (1, 6), (2, 15), (9, 6),
  (1, 18), (2, 7), (6, 8), (1, 5), (3, 5), (2, 17), (13, 7), (3, 15), (3, 3), (2, 18), (4, 7), (5, 11),
  (16, 13), (8, 11), (1, 6), (3, 15), (2, 2), (1, 10), (2, 17), (1, 4), (5, 15), (7, 7), (3, 4), (2, 17),
  (4, 6), (5, 6), (3, 15), (10, 7), (2, 11), (1, 10), (3, 15), (15, 5), (2, 11), (4, 16), (5, 11), (3, 9),
  (3, 3), (4, 4), (3, 10), (6, 3), (2, 15), (3, 5), (1, 10), (3, 12)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked5 : replay 4783 block5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound5 : Nat.nth Nat.Prime 769 = 5857 ∧
    ∀ j < 128, 0 < a (641 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound4.1 blockChecked5

private def block6 : List (ℕ × ℕ) := [
  (2, 2), (3, 2), (1, 3), (5, 15), (1, 15), (8, 17), (3, 15), (10, 7), (2, 5), (6, 5), (7, 3), (14, 15),
  (3, 2), (10, 12), (2, 4), (9, 9), (4, 10), (3, 10), (2, 5), (3, 11), (7, 12), (3, 13), (3, 3), (5, 13),
  (1, 15), (5, 6), (6, 10), (4, 15), (5, 14), (1, 15), (5, 7), (4, 15), (6, 3), (5, 11), (12, 2), (1, 4),
  (2, 15), (4, 10), (3, 10), (2, 11), (4, 13), (9, 12), (5, 13), (3, 12), (3, 5), (1, 6), (3, 7), (5, 7),
  (6, 14), (1, 15), (5, 6), (3, 15), (3, 15), (3, 14), (4, 2), (3, 10), (5, 11), (3, 5), (1, 15), (3, 4),
  (3, 7), (3, 10), (5, 4), (4, 3), (12, 9), (3, 15), (11, 16), (1, 6), (9, 10), (2, 5), (4, 6), (5, 2),
  (15, 10), (4, 6), (9, 10), (2, 11), (1, 8), (5, 3), (3, 14), (1, 11), (3, 12), (2, 14), (9, 5), (4, 3),
  (6, 6), (9, 7), (8, 10), (3, 15), (1, 14), (6, 7), (3, 15), (5, 11), (1, 6), (5, 2), (1, 3), (3, 4),
  (5, 14), (7, 10), (2, 7), (12, 6), (1, 15), (8, 5), (1, 11), (5, 15), (1, 12), (5, 11), (10, 6), (2, 7),
  (1, 9), (2, 5), (4, 10), (8, 14), (3, 10), (3, 15), (1, 7), (6, 6), (8, 9), (4, 5), (2, 9), (3, 2),
  (15, 12), (1, 5), (5, 14), (1, 7), (3, 13), (2, 11), (3, 4), (3, 2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked6 : replay 5857 block6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound6 : Nat.nth Nat.Prime 897 = 6983 ∧
    ∀ j < 128, 0 < a (769 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound5.1 blockChecked6

private def block7 : List (ℕ × ℕ) := [
  (4, 6), (3, 3), (2, 5), (6, 6), (3, 13), (4, 13), (6, 5), (2, 3), (7, 8), (6, 6), (5, 14), (12, 5),
  (3, 11), (6, 15), (3, 2), (1, 10), (11, 11), (4, 4), (9, 10), (5, 5), (3, 30), (7, 2), (2, 12), (1, 10),
  (3, 9), (5, 11), (4, 10), (3, 5), (2, 20), (3, 3), (15, 3), (7, 12), (5, 14), (1, 4), (6, 6), (5, 6),
  (1, 7), (8, 6), (1, 6), (9, 5), (12, 3), (9, 4), (3, 7), (8, 6), (9, 14), (3, 10), (1, 13), (9, 2),
  (2, 6), (3, 14), (1, 14), (5, 6), (4, 4), (5, 2), (3, 5), (3, 11), (4, 7), (2, 9), (3, 2), (1, 3),
  (5, 6), (1, 7), (6, 6), (2, 5), (3, 3), (3, 8), (1, 7), (6, 8), (2, 5), (7, 6), (9, 13), (2, 13),
  (3, 8), (10, 4), (2, 3), (4, 7), (3, 3), (2, 5), (4, 4), (2, 8), (7, 3), (3, 9), (2, 5), (7, 6),
  (6, 13), (2, 2), (1, 3), (15, 5), (2, 3), (12, 4), (3, 13), (3, 9), (6, 11), (6, 11), (7, 13), (3, 13),
  (2, 3), (1, 5), (2, 4), (9, 7), (3, 11), (6, 9), (4, 7), (3, 10), (2, 7), (6, 6), (1, 7), (6, 5),
  (15, 3), (8, 3), (1, 9), (3, 13), (11, 9), (7, 3), (3, 10), (5, 13), (6, 11), (3, 6), (1, 4), (2, 11),
  (4, 10), (5, 5), (3, 2), (3, 5), (12, 9), (7, 2), (3, 12), (2, 9)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked7 : replay 6983 block7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound7 : Nat.nth Nat.Prime 1025 = 8171 ∧
    ∀ j < 128, 0 < a (897 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound6.1 blockChecked7

private def block8 : List (ℕ × ℕ) := [
  (4, 11), (6, 4), (9, 8), (5, 11), (1, 4), (5, 9), (1, 3), (2, 5), (3, 7), (10, 3), (3, 3), (2, 6),
  (7, 5), (2, 12), (1, 33), (2, 7), (7, 6), (3, 12), (6, 6), (12, 2), (5, 12), (3, 11), (4, 4), (5, 5),
  (1, 10), (15, 5), (2, 2), (3, 8), (1, 10), (6, 7), (2, 12), (7, 5), (3, 7), (17, 6), (6, 11), (4, 55),
  (3, 12), (5, 3), (1, 6), (2, 10), (10, 6), (5, 5), (4, 12), (8, 8), (1, 4), (5, 3), (7, 10), (2, 3),
  (1, 4), (6, 10), (3, 2), (8, 5), (3, 3), (4, 4), (2, 10), (4, 9), (2, 5), (3, 4), (4, 7), (3, 5),
  (3, 11), (6, 10), (3, 3), (2, 4), (3, 2), (3, 3), (4, 10), (9, 10), (2, 5), (10, 6), (2, 8), (6, 5),
  (1, 9), (5, 5), (3, 33), (1, 5), (5, 5), (6, 7), (1, 8), (2, 12), (10, 9), (3, 2), (15, 6), (3, 5),
  (2, 5), (4, 7), (5, 21), (6, 3), (3, 10), (1, 6), (14, 9), (1, 9), (3, 4), (2, 9), (1, 3), (8, 6),
  (6, 5), (1, 5), (3, 19), (5, 11), (4, 7), (12, 7), (6, 10), (3, 9), (9, 7), (3, 5), (2, 9), (7, 10),
  (3, 2), (2, 4), (6, 10), (4, 4), (3, 10), (6, 4), (2, 8), (3, 5), (6, 6), (3, 2), (6, 6), (1, 11),
  (8, 3), (10, 7), (2, 5), (1, 8), (5, 11), (9, 11), (4, 9), (2, 6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked8 : replay 8171 block8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound8 : Nat.nth Nat.Prime 1153 = 9323 ∧
    ∀ j < 128, 0 < a (1025 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound7.1 blockChecked8

private def block9 : List (ℕ × ℕ) := [
  (7, 2), (2, 2), (1, 5), (3, 9), (11, 5), (3, 5), (7, 6), (3, 3), (3, 2), (5, 11), (3, 9), (1, 7),
  (5, 2), (1, 7), (2, 5), (1, 9), (11, 6), (1, 10), (2, 7), (3, 3), (3, 3), (6, 11), (3, 7), (7, 7),
  (5, 5), (6, 7), (3, 8), (4, 9), (2, 6), (18, 5), (7, 6), (6, 30), (3, 4), (2, 5), (3, 4), (1, 6),
  (6, 3), (3, 6), (6, 2), (8, 3), (1, 5), (5, 3), (4, 2), (11, 5), (1, 36), (6, 10), (3, 3), (2, 3),
  (3, 8), (9, 2), (1, 6), (6, 2), (3, 2), (2, 6), (6, 5), (4, 4), (3, 3), (6, 4), (2, 6), (3, 4),
  (6, 10), (3, 5), (1, 3), (6, 5), (6, 6), (2, 9), (7, 7), (3, 9), (8, 3), (3, 10), (1, 4), (5, 6),
  (4, 6), (9, 10), (3, 7), (17, 2), (1, 10), (14, 2), (1, 10), (11, 9), (3, 8), (1, 10), (5, 9), (6, 7),
  (1, 3), (3, 34), (2, 8), (4, 7), (11, 6), (3, 5), (1, 6), (5, 10), (4, 6), (2, 10), (3, 5), (4, 7),
  (2, 2), (6, 15), (9, 6), (6, 3), (10, 2), (2, 9), (3, 5), (3, 6), (4, 7), (2, 10), (1, 5), (8, 4),
  (6, 5), (1, 7), (5, 3), (4, 2), (5, 9), (1, 8), (2, 8), (3, 5), (7, 4), (6, 9), (11, 7), (4, 3),
  (14, 9), (1, 6), (2, 8), (10, 6), (2, 10), (1, 10), (2, 8), (7, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked9 : replay 9323 block9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound9 : Nat.nth Nat.Prime 1281 = 10477 ∧
    ∀ j < 128, 0 < a (1153 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound8.1 blockChecked9

private def block10 : List (ℕ × ℕ) := [
  (5, 8), (6, 3), (1, 7), (6, 3), (8, 4), (1, 5), (14, 9), (4, 6), (11, 6), (4, 7), (2, 5), (3, 2),
  (3, 4), (7, 6), (2, 4), (4, 6), (6, 4), (3, 3), (3, 3), (2, 9), (10, 7), (2, 2), (9, 3), (1, 4),
  (6, 7), (3, 4), (2, 3), (3, 6), (7, 2), (9, 6), (5, 5), (4, 9), (5, 14), (16, 6), (3, 3), (5, 3),
  (3, 4), (3, 9), (1, 7), (3, 5), (8, 4), (3, 5), (1, 55), (6, 2), (3, 3), (14, 3), (1, 6), (5, 3),
  (4, 7), (8, 2), (3, 9), (4, 4), (3, 3), (5, 6), (12, 7), (10, 2), (5, 7), (1, 4), (5, 3), (1, 4),
  (6, 6), (2, 2), (3, 5), (10, 3), (2, 8), (1, 9), (6, 5), (9, 5), (5, 6), (1, 7), (5, 9), (1, 6),
  (2, 7), (10, 4), (8, 5), (13, 6), (2, 3), (4, 31), (3, 2), (2, 6), (6, 3), (3, 3), (4, 2), (6, 4),
  (6, 2), (3, 6), (2, 2), (4, 6), (11, 5), (1, 7), (8, 5), (7, 3), (5, 3), (3, 8), (6, 7), (6, 3),
  (7, 2), (3, 5), (2, 8), (10, 4), (2, 5), (6, 2), (3, 6), (1, 4), (3, 3), (3, 2), (8, 5), (4, 4),
  (11, 6), (1, 7), (14, 8), (4, 30), (3, 8), (2, 7), (10, 3), (2, 6), (6, 6), (12, 2), (10, 3), (2, 6),
  (4, 6), (5, 3), (1, 5), (8, 2), (1, 4), (6, 5), (6, 7), (17, 8)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked10 : replay 10477 block10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound10 : Nat.nth Nat.Prime 1409 = 11777 ∧
    ∀ j < 128, 0 < a (1281 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound9.1 blockChecked10

private def block11 : List (ℕ × ℕ) := [
  (1, 6), (2, 2), (3, 5), (6, 2), (3, 5), (3, 2), (4, 7), (3, 4), (2, 6), (1, 3), (3, 3), (12, 8),
  (2, 8), (10, 4), (5, 7), (3, 7), (3, 6), (7, 6), (2, 5), (3, 6), (3, 4), (1, 2), (6, 3), (3, 3),
  (5, 3), (1, 4), (5, 11), (3, 2), (10, 3), (2, 6), (13, 7), (2, 6), (1, 6), (3, 8), (11, 5), (1, 7),
  (12, 7), (2, 7), (3, 3), (1, 5), (2, 2), (3, 6), (12, 8), (3, 6), (4, 5), (2, 6), (1, 7), (17, 7),
  (3, 8), (4, 5), (8, 6), (6, 3), (1, 7), (5, 5), (1, 8), (5, 3), (3, 14), (4, 2), (2, 5), (4, 6),
  (6, 6), (11, 4), (3, 3), (7, 2), (2, 2), (13, 4), (2, 8), (1, 5), (6, 6), (5, 5), (4, 6), (2, 8),
  (4, 4), (6, 8), (2, 7), (7, 4), (3, 3), (8, 2), (3, 54), (4, 2), (2, 2), (3, 3), (3, 8), (4, 51),
  (3, 2), (5, 7), (6, 9), (1, 6), (3, 3), (3, 8), (8, 4), (4, 7), (3, 2), (3, 5), (6, 6), (5, 5),
  (1, 3), (3, 4), (9, 7), (2, 4), (3, 5), (3, 3), (3, 8), (6, 5), (9, 5), (4, 3), (3, 7), (5, 8),
  (4, 2), (9, 5), (2, 5), (7, 5), (3, 3), (9, 6), (5, 2), (4, 8), (5, 6), (6, 5), (1, 3), (3, 28),
  (6, 7), (6, 8), (18, 8), (2, 3), (3, 4), (4, 4), (2, 2), (3, 7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked11 : replay 11777 block11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound11 : Nat.nth Nat.Prime 1537 = 12917 ∧
    ∀ j < 128, 0 < a (1409 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound10.1 blockChecked11

private def block12 : List (ℕ × ℕ) := [
  (1, 6), (2, 5), (9, 6), (6, 3), (3, 6), (4, 5), (3, 2), (3, 5), (2, 5), (9, 2), (1, 6), (2, 5),
  (1, 3), (12, 7), (2, 3), (3, 8), (3, 3), (7, 7), (15, 2), (3, 8), (2, 2), (3, 5), (6, 5), (3, 2),
  (10, 22), (2, 5), (4, 6), (2, 33), (4, 2), (3, 10), (3, 3), (2, 2), (15, 2), (1, 4), (5, 3), (6, 6),
  (4, 5), (5, 5), (4, 7), (12, 5), (3, 4), (6, 9), (2, 5), (7, 7), (2, 4), (3, 6), (1, 3), (14, 2),
  (7, 2), (8, 6), (1, 3), (6, 4), (3, 7), (2, 6), (10, 6), (5, 6), (3, 5), (3, 8), (3, 4), (4, 7),
  (5, 5), (6, 14), (7, 3), (5, 7), (7, 4), (8, 6), (7, 3), (5, 4), (7, 7), (3, 7), (8, 5), (3, 5),
  (4, 4), (3, 4), (8, 3), (10, 40), (5, 5), (1, 6), (3, 13), (2, 7), (1, 7), (2, 4), (6, 5), (1, 5),
  (5, 4), (1, 3), (3, 3), (11, 6), (3, 3), (1, 4), (2, 7), (9, 5), (4, 6), (5, 6), (4, 3), (11, 3),
  (1, 7), (5, 30), (9, 13), (7, 3), (2, 2), (1, 5), (2, 2), (9, 2), (1, 5), (2, 7), (3, 2), (4, 21),
  (5, 42), (1, 6), (15, 4), (2, 3), (15, 7), (1, 10), (5, 3), (1, 2), (9, 4), (2, 5), (9, 2), (3, 2),
  (7, 6), (5, 5), (1, 7), (2, 7), (10, 2), (18, 7), (3, 6), (2, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked12 : replay 12917 block12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound12 : Nat.nth Nat.Prime 1665 = 14153 ∧
    ∀ j < 128, 0 < a (1537 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound11.1 blockChecked12

private def block13 : List (ℕ × ℕ) := [
  (3, 6), (7, 5), (2, 7), (10, 4), (5, 2), (7, 2), (11, 5), (3, 11), (1, 4), (15, 2), (6, 7), (5, 3),
  (9, 4), (1, 7), (2, 14), (7, 6), (3, 4), (11, 5), (9, 2), (1, 3), (6, 6), (3, 7), (2, 5), (4, 28),
  (2, 2), (4, 4), (3, 5), (5, 5), (1, 5), (6, 4), (9, 4), (5, 5), (7, 55), (8, 4), (7, 3), (2, 5),
  (3, 6), (3, 26), (1, 4), (3, 35), (2, 7), (1, 2), (14, 5), (1, 7), (14, 6), (3, 2), (1, 6), (2, 3),
  (3, 9), (7, 2), (2, 3), (6, 4), (7, 2), (8, 3), (7, 3), (2, 5), (3, 2), (4, 7), (3, 3), (2, 6),
  (3, 18), (3, 4), (3, 3), (4, 4), (2, 7), (4, 16), (2, 6), (7, 3), (8, 7), (4, 7), (3, 10), (2, 5),
  (6, 2), (4, 6), (8, 5), (1, 39), (5, 44), (4, 7), (2, 14), (3, 3), (13, 18), (3, 15), (5, 3), (4, 42),
  (2, 6), (3, 5), (6, 5), (7, 5), (15, 5), (2, 6), (7, 2), (11, 2), (4, 2), (6, 6), (2, 4), (3, 5),
  (4, 5), (5, 21), (3, 2), (7, 36), (5, 2), (3, 3), (1, 19), (5, 5), (6, 6), (6, 11), (7, 3), (3, 4),
  (3, 3), (9, 2), (5, 3), (3, 3), (4, 6), (9, 24), (2, 44), (3, 20), (1, 6), (3, 3), (5, 3), (1, 4),
  (5, 5), (4, 5), (3, 5), (3, 3), (5, 6), (1, 5), (9, 4), (5, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked13 : replay 14153 block13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound13 : Nat.nth Nat.Prime 1793 = 15359 ∧
    ∀ j < 128, 0 < a (1665 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound12.1 blockChecked13

private def block14 : List (ℕ × ℕ) := [
  (1, 5), (6, 6), (2, 4), (3, 3), (4, 6), (5, 35), (6, 5), (7, 2), (6, 3), (2, 5), (4, 6), (5, 11),
  (3, 2), (3, 3), (10, 3), (2, 20), (7, 2), (8, 5), (7, 5), (5, 5), (4, 6), (5, 14), (6, 2), (1, 6),
  (9, 12), (3, 6), (6, 30), (5, 5), (6, 6), (1, 5), (2, 3), (1, 4), (6, 2), (3, 5), (2, 21), (4, 4),
  (2, 3), (22, 6), (2, 6), (1, 42), (2, 33), (1, 6), (5, 4), (6, 5), (3, 2), (3, 2), (7, 3), (2, 4),
  (3, 6), (3, 4), (3, 3), (4, 12), (3, 2), (18, 4), (9, 4), (2, 11), (3, 2), (1, 3), (6, 2), (3, 3),
  (3, 6), (3, 6), (2, 63), (7, 19), (11, 3), (6, 6), (1, 3), (9, 6), (5, 6), (3, 4), (13, 3), (12, 3),
  (2, 2), (1, 4), (2, 3), (1, 9), (2, 5), (7, 4), (2, 26), (3, 2), (3, 5), (4, 11), (8, 2), (6, 5),
  (1, 5), (21, 3), (2, 5), (1, 33), (2, 3), (12, 4), (3, 2), (3, 3), (1, 5), (9, 6), (2, 3), (7, 4),
  (3, 55), (14, 6), (9, 6), (7, 3), (3, 3), (5, 4), (6, 2), (1, 4), (3, 6), (6, 6), (15, 5), (3, 2),
  (2, 2), (3, 60), (3, 5), (7, 3), (2, 5), (1, 5), (12, 5), (2, 14), (3, 2), (3, 4), (13, 3), (5, 6),
  (9, 2), (3, 20), (4, 2), (3, 5), (3, 3), (15, 3), (2, 2), (6, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked14 : replay 15359 block14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound14 : Nat.nth Nat.Prime 1921 = 16619 ∧
    ∀ j < 128, 0 < a (1793 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound13.1 blockChecked14

private def block15 : List (ℕ × ℕ) := [
  (6, 4), (1, 3), (8, 3), (1, 6), (3, 2), (2, 4), (6, 6), (9, 4), (1, 18), (3, 5), (2, 2), (13, 5),
  (6, 4), (3, 4), (6, 4), (2, 5), (12, 5), (12, 2), (6, 3), (3, 5), (1, 5), (6, 5), (14, 2), (4, 49),
  (2, 5), (3, 5), (6, 5), (1, 6), (9, 14), (3, 3), (2, 5), (3, 2), (3, 3), (10, 2), (8, 5), (1, 55),
  (3, 4), (3, 3), (9, 6), (5, 2), (3, 30), (1, 5), (2, 35), (4, 21), (3, 3), (3, 3), (12, 5), (8, 6),
  (3, 6), (4, 2), (5, 2), (3, 3), (7, 5), (11, 24), (4, 6), (8, 13), (3, 6), (1, 4), (6, 5), (2, 3),
  (1, 4), (11, 5), (4, 6), (9, 2), (17, 4), (1, 3), (3, 29), (9, 6), (2, 31), (3, 2), (3, 3), (4, 2),
  (5, 4), (4, 6), (9, 5), (3, 2), (2, 6), (1, 24), (2, 6), (4, 5), (8, 4), (1, 4), (6, 6), (6, 6),
  (3, 5), (9, 10), (2, 2), (3, 18), (3, 2), (3, 5), (1, 6), (3, 12), (6, 8), (5, 4), (10, 4), (6, 2),
  (9, 6), (2, 3), (3, 35), (1, 5), (8, 3), (1, 4), (5, 53), (7, 3), (2, 2), (15, 3), (1, 4), (5, 5),
  (6, 4), (1, 2), (12, 3), (3, 2), (8, 4), (4, 5), (5, 2), (1, 4), (6, 51), (11, 12), (3, 3), (1, 26),
  (8, 13), (10, 4), (5, 2), (1, 4), (6, 5), (6, 4), (9, 5), (5, 4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked15 : replay 16619 block15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound15 : Nat.nth Nat.Prime 2049 = 17891 ∧
    ∀ j < 128, 0 < a (1921 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound14.1 blockChecked15

private def block16 : List (ℕ × ℕ) := [
  (6, 5), (3, 3), (1, 61), (5, 2), (1, 5), (3, 31), (5, 5), (9, 2), (1, 4), (6, 6), (3, 3), (2, 4),
  (3, 4), (1, 3), (12, 17), (14, 6), (1, 3), (2, 3), (1, 3), (5, 4), (1, 5), (8, 2), (6, 4), (4, 2),
  (11, 4), (1, 4), (3, 2), (2, 5), (1, 2), (5, 3), (3, 35), (10, 4), (6, 7), (5, 5), (4, 5), (6, 21),
  (3, 12), (3, 30), (3, 3), (2, 5), (9, 30), (1, 3), (2, 4), (6, 4), (9, 5), (1, 4), (6, 2), (3, 42),
  (2, 6), (1, 5), (8, 3), (6, 14), (6, 3), (7, 4), (2, 2), (4, 9), (9, 5), (2, 4), (6, 5), (7, 5),
  (3, 3), (3, 19), (2, 4), (4, 2), (3, 33), (2, 2), (10, 5), (6, 6), (5, 2), (7, 15), (2, 5), (1, 4),
  (8, 5), (1, 5), (6, 4), (15, 4), (2, 2), (3, 5), (12, 4), (10, 3), (12, 5), (5, 2), (4, 5), (6, 2),
  (5, 5), (6, 2), (3, 3), (6, 9), (6, 2), (3, 3), (4, 4), (8, 3), (7, 2), (3, 5), (2, 2), (3, 3),
  (18, 3), (10, 3), (5, 3), (15, 20), (6, 5), (1, 3), (2, 2), (1, 19), (14, 4), (6, 5), (7, 3), (3, 3),
  (11, 4), (4, 5), (2, 33), (9, 5), (3, 18), (7, 5), (9, 4), (2, 21), (3, 34), (1, 7), (3, 4), (17, 5),
  (9, 4), (1, 51), (8, 35), (3, 5), (9, 5), (1, 5), (12, 12), (2, 4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked16 : replay 17891 block16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound16 : Nat.nth Nat.Prime 2177 = 19211 ∧
    ∀ j < 128, 0 < a (2049 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound15.1 blockChecked16

private def block17 : List (ℕ × ℕ) := [
  (1, 4), (3, 3), (6, 2), (3, 10), (6, 5), (5, 15), (4, 3), (3, 2), (8, 4), (6, 6), (4, 10), (5, 4),
  (7, 3), (20, 3), (3, 3), (1, 4), (3, 3), (2, 5), (6, 2), (7, 3), (2, 5), (1, 25), (2, 2), (1, 49),
  (2, 15), (4, 21), (3, 2), (5, 3), (3, 2), (3, 10), (1, 6), (3, 4), (3, 3), (3, 14), (6, 42), (3, 5),
  (12, 57), (5, 2), (1, 4), (5, 2), (3, 5), (6, 2), (3, 5), (3, 3), (7, 5), (3, 10), (3, 44), (26, 14),
  (10, 2), (3, 3), (5, 3), (1, 4), (5, 3), (4, 5), (5, 2), (6, 4), (6, 5), (1, 2), (3, 25), (2, 3),
  (7, 2), (8, 33), (4, 5), (6, 2), (3, 10), (11, 2), (1, 5), (5, 5), (4, 2), (3, 7), (11, 3), (1, 2),
  (11, 11), (3, 5), (4, 4), (5, 5), (6, 5), (6, 4), (1, 35), (5, 15), (3, 5), (6, 2), (1, 3), (2, 5),
  (7, 61), (5, 2), (1, 4), (3, 9), (9, 3), (2, 2), (6, 5), (4, 7), (9, 4), (6, 7), (3, 5), (3, 3),
  (2, 2), (3, 5), (3, 5), (7, 2), (2, 17), (1, 23), (6, 4), (6, 2), (2, 2), (3, 20), (9, 5), (9, 3),
  (6, 2), (1, 5), (8, 5), (6, 2), (4, 9), (9, 5), (5, 2), (13, 3), (2, 5), (3, 5), (4, 4), (3, 4),
  (3, 3), (2, 15), (1, 4), (5, 3), (10, 5), (2, 35), (3, 8), (4, 37)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked17 : replay 19211 block17 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound17 : Nat.nth Nat.Prime 2305 = 20407 ∧
    ∀ j < 128, 0 < a (2177 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound16.1 blockChecked17

private def block18 : List (ℕ × ℕ) := [
  (2, 5), (10, 7), (5, 5), (1, 5), (17, 17), (1, 4), (2, 3), (12, 2), (1, 4), (6, 2), (6, 51), (5, 42),
  (3, 14), (1, 4), (6, 4), (15, 2), (3, 40), (6, 6), (8, 4), (6, 3), (1, 4), (11, 3), (9, 35), (6, 3),
  (7, 2), (5, 5), (1, 39), (6, 42), (6, 63), (2, 2), (1, 4), (2, 4), (3, 35), (6, 2), (1, 3), (8, 35),
  (9, 2), (1, 4), (20, 3), (4, 3), (8, 4), (3, 11), (4, 3), (5, 3), (1, 5), (2, 3), (9, 60), (4, 4),
  (5, 44), (4, 4), (6, 3), (2, 6), (9, 2), (1, 18), (9, 2), (5, 2), (1, 3), (2, 4), (1, 4), (2, 2),
  (4, 9), (14, 4), (1, 4), (3, 2), (11, 26), (6, 4), (3, 3), (7, 2), (9, 3), (2, 3), (3, 3), (4, 3),
  (3, 2), (3, 3), (5, 4), (4, 22), (2, 2), (1, 7), (9, 46), (5, 4), (3, 2), (10, 2), (11, 3), (4, 4),
  (3, 3), (15, 4), (2, 38), (1, 3), (2, 2), (9, 5), (3, 3), (15, 2), (1, 6), (2, 4), (4, 4), (3, 7),
  (2, 51), (3, 22), (6, 4), (7, 4), (17, 4), (7, 4), (3, 4), (2, 2), (1, 10), (3, 3), (2, 2), (7, 7),
  (2, 4), (1, 4), (3, 3), (14, 3), (1, 34), (2, 5), (3, 35), (4, 2), (5, 13), (1, 4), (5, 4), (1, 4),
  (5, 6), (1, 2), (2, 4), (15, 2), (1, 34), (6, 4), (6, 3), (5, 53)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked18 : replay 20407 block18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound18 : Nat.nth Nat.Prime 2433 = 21683 ∧
    ∀ j < 128, 0 < a (2305 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound17.1 blockChecked18

private def block19 : List (ℕ × ℕ) := [
  (9, 2), (6, 4), (7, 2), (5, 3), (1, 13), (6, 2), (3, 4), (5, 3), (3, 2), (7, 3), (6, 4), (2, 5),
  (7, 4), (2, 51), (9, 11), (1, 11), (5, 6), (4, 4), (2, 3), (4, 10), (5, 2), (6, 4), (9, 4), (9, 4),
  (4, 7), (3, 13), (9, 6), (8, 2), (7, 11), (3, 3), (3, 58), (5, 4), (7, 4), (2, 2), (3, 2), (1, 3),
  (6, 10), (6, 2), (2, 2), (3, 23), (3, 4), (6, 2), (1, 3), (8, 35), (1, 21), (6, 3), (3, 15), (2, 2),
  (7, 7), (3, 27), (2, 3), (1, 5), (6, 37), (9, 4), (2, 3), (18, 11), (9, 3), (6, 4), (6, 4), (1, 2),
  (2, 24), (1, 4), (2, 2), (4, 2), (6, 33), (2, 4), (18, 2), (3, 4), (9, 57), (1, 39), (6, 51), (5, 26),
  (3, 11), (6, 3), (12, 11), (4, 2), (3, 7), (3, 4), (8, 3), (6, 2), (1, 4), (9, 4), (5, 11), (10, 6),
  (5, 4), (1, 2), (3, 13), (9, 2), (2, 2), (1, 18), (20, 4), (3, 14), (1, 4), (8, 4), (1, 45), (2, 12),
  (4, 55), (9, 13), (5, 20), (6, 4), (3, 19), (1, 14), (5, 4), (4, 13), (2, 2), (3, 12), (6, 3), (1, 35),
  (5, 4), (9, 54), (4, 42), (3, 13), (2, 22), (10, 18), (2, 4), (3, 4), (18, 4), (3, 21), (1, 6), (5, 51),
  (3, 2), (12, 11), (3, 3), (7, 15), (8, 4), (3, 3), (9, 29), (1, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked19 : replay 21683 block19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound19 : Nat.nth Nat.Prime 2561 = 22963 ∧
    ∀ j < 128, 0 < a (2433 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound18.1 blockChecked19

private def block20 : List (ℕ × ℕ) := [
  (5, 2), (10, 4), (5, 3), (4, 22), (3, 7), (2, 35), (3, 2), (1, 6), (5, 3), (1, 51), (6, 2), (2, 3),
  (1, 4), (2, 4), (4, 4), (5, 6), (3, 2), (6, 4), (9, 7), (7, 21), (6, 4), (8, 14), (4, 3), (3, 33),
  (8, 35), (4, 55), (2, 2), (1, 15), (3, 4), (9, 4), (12, 2), (9, 15), (5, 3), (6, 35), (1, 7), (2, 2),
  (7, 4), (5, 2), (3, 22), (3, 2), (3, 3), (9, 35), (6, 3), (1, 19), (14, 4), (9, 2), (7, 21), (8, 17),
  (6, 20), (7, 13), (12, 7), (6, 15), (11, 2), (3, 15), (1, 5), (5, 3), (4, 2), (2, 2), (1, 2), (2, 4),
  (7, 4), (6, 52), (3, 30), (2, 4), (3, 4), (7, 4), (2, 2), (1, 3), (2, 3), (15, 3), (3, 3), (1, 2),
  (3, 3), (5, 14), (1, 3), (15, 14), (11, 4), (1, 13), (2, 2), (3, 23), (4, 12), (3, 3), (3, 2), (8, 3),
  (6, 2), (6, 2), (3, 4), (4, 3), (2, 2), (1, 4), (12, 2), (6, 4), (2, 2), (3, 9), (4, 42), (3, 3),
  (3, 4), (5, 4), (1, 4), (3, 15), (6, 4), (14, 2), (7, 4), (3, 2), (2, 20), (6, 3), (4, 4), (3, 4),
  (6, 34), (2, 10), (3, 5), (7, 4), (3, 4), (6, 2), (5, 4), (3, 4), (3, 2), (4, 2), (3, 7), (3, 31),
  (2, 3), (1, 19), (2, 33), (4, 4), (6, 4), (2, 2), (7, 4), (9, 4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked20 : replay 22963 block20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound20 : Nat.nth Nat.Prime 2689 = 24169 ∧
    ∀ j < 128, 0 < a (2561 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound19.1 blockChecked20

private def block21 : List (ℕ × ℕ) := [
  (5, 5), (1, 7), (8, 48), (3, 4), (10, 3), (3, 3), (5, 14), (4, 3), (2, 4), (15, 11), (18, 20), (6, 4),
  (4, 5), (11, 20), (6, 6), (1, 13), (3, 4), (6, 2), (8, 4), (3, 2), (3, 10), (1, 7), (9, 3), (2, 2),
  (13, 4), (2, 33), (4, 10), (9, 13), (5, 34), (4, 2), (5, 30), (3, 15), (7, 29), (2, 10), (10, 2), (11, 3),
  (9, 4), (6, 5), (4, 21), (14, 4), (6, 4), (3, 35), (3, 2), (4, 10), (3, 2), (6, 30), (12, 2), (8, 4),
  (7, 2), (2, 2), (7, 4), (6, 21), (3, 4), (5, 3), (6, 2), (10, 4), (3, 10), (2, 29), (4, 45), (9, 3),
  (6, 9), (9, 3), (5, 2), (1, 4), (2, 3), (10, 3), (5, 33), (7, 7), (2, 2), (3, 3), (1, 3), (5, 3),
  (12, 2), (9, 4), (1, 8), (2, 12), (10, 4), (8, 3), (7, 3), (5, 7), (7, 30), (3, 2), (2, 4), (3, 4),
  (10, 2), (3, 30), (5, 5), (3, 39), (1, 4), (6, 3), (3, 4), (15, 40), (5, 3), (4, 3), (3, 3), (2, 57),
  (3, 2), (4, 15), (20, 2), (1, 4), (2, 3), (1, 4), (6, 30), (9, 4), (2, 2), (3, 3), (4, 24), (5, 20),
  (3, 4), (9, 6), (9, 20), (1, 9), (6, 3), (8, 4), (4, 2), (3, 4), (2, 5), (3, 2), (3, 24), (1, 4),
  (26, 3), (7, 3), (2, 4), (10, 4), (8, 2), (1, 4), (2, 4), (3, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked21 : replay 24169 block21 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound21 : Nat.nth Nat.Prime 2817 = 25589 ∧
    ∀ j < 128, 0 < a (2689 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound20.1 blockChecked21

private def block22 : List (ℕ × ℕ) := [
  (6, 2), (1, 2), (3, 3), (6, 2), (6, 2), (3, 19), (2, 2), (7, 3), (5, 4), (3, 2), (3, 4), (7, 2),
  (5, 3), (7, 2), (8, 3), (4, 2), (3, 7), (6, 3), (2, 6), (4, 4), (11, 33), (3, 11), (1, 2), (9, 14),
  (11, 2), (3, 2), (1, 19), (9, 37), (3, 3), (8, 3), (7, 2), (5, 3), (3, 11), (6, 2), (1, 28), (3, 14),
  (2, 8), (4, 2), (9, 3), (6, 21), (8, 2), (1, 4), (2, 4), (7, 4), (2, 21), (4, 3), (6, 4), (6, 2),
  (15, 3), (8, 4), (4, 7), (2, 50), (1, 2), (3, 34), (11, 4), (6, 4), (4, 16), (5, 12), (3, 4), (3, 3),
  (3, 9), (7, 23), (3, 15), (9, 12), (5, 17), (6, 39), (1, 15), (5, 11), (1, 3), (2, 9), (13, 2), (2, 7),
  (6, 3), (4, 2), (2, 2), (9, 5), (4, 2), (5, 2), (7, 21), (8, 3), (3, 2), (3, 8), (4, 17), (5, 27),
  (3, 33), (4, 2), (3, 40), (6, 10), (5, 13), (10, 46), (5, 44), (4, 30), (2, 2), (6, 3), (13, 3), (9, 4),
  (2, 56), (6, 33), (9, 11), (3, 32), (15, 3), (3, 35), (4, 2), (3, 7), (11, 3), (6, 2), (1, 13), (2, 7),
  (3, 3), (3, 15), (1, 15), (5, 2), (1, 60), (2, 33), (3, 26), (3, 38), (1, 7), (3, 7), (11, 26), (9, 2),
  (3, 3), (9, 5), (6, 2), (4, 2), (6, 3), (3, 10), (5, 9), (6, 2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked22 : replay 25589 block22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound22 : Nat.nth Nat.Prime 2945 = 26861 ∧
    ∀ j < 128, 0 < a (2817 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound21.1 blockChecked22

private def block23 : List (ℕ × ℕ) := [
  (1, 25), (8, 3), (1, 2), (5, 51), (1, 3), (5, 3), (9, 11), (3, 26), (10, 2), (2, 2), (1, 10), (3, 55),
  (11, 2), (3, 3), (3, 23), (9, 26), (3, 3), (7, 2), (6, 2), (8, 60), (1, 31), (3, 7), (3, 11), (2, 2),
  (7, 11), (6, 10), (2, 15), (1, 4), (9, 2), (8, 3), (18, 35), (6, 10), (3, 14), (7, 2), (14, 30), (1, 6),
  (6, 2), (3, 3), (6, 2), (3, 22), (2, 2), (1, 2), (8, 14), (15, 39), (4, 3), (12, 19), (3, 4), (15, 3),
  (5, 17), (1, 3), (9, 2), (2, 5), (3, 14), (6, 3), (4, 10), (11, 6), (1, 2), (3, 57), (11, 9), (9, 2),
  (1, 18), (5, 3), (1, 2), (5, 20), (15, 11), (1, 2), (14, 2), (3, 9), (7, 2), (8, 2), (3, 63), (10, 2),
  (8, 3), (1, 15), (3, 12), (2, 2), (16, 6), (2, 3), (1, 15), (2, 3), (3, 15), (1, 31), (6, 10), (2, 47),
  (3, 3), (3, 11), (6, 2), (1, 28), (3, 3), (2, 3), (3, 5), (4, 2), (3, 7), (2, 15), (10, 2), (2, 26),
  (16, 3), (5, 33), (4, 2), (8, 12), (1, 34), (11, 10), (1, 6), (2, 3), (3, 2), (4, 11), (3, 2), (8, 35),
  (7, 3), (2, 5), (9, 5), (4, 13), (2, 6), (10, 2), (3, 3), (6, 3), (6, 31), (3, 2), (5, 62), (1, 55),
  (5, 3), (1, 6), (6, 25), (14, 2), (6, 3), (9, 2), (1, 22), (9, 46)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked23 : replay 26861 block23 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound23 : Nat.nth Nat.Prime 3073 = 28201 ∧
    ∀ j < 128, 0 < a (2945 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound22.1 blockChecked23

private def block24 : List (ℕ × ℕ) := [
  (5, 29), (4, 3), (5, 19), (24, 7), (1, 34), (2, 38), (3, 3), (4, 2), (5, 2), (1, 3), (5, 29), (15, 44),
  (1, 21), (18, 30), (3, 2), (5, 3), (3, 44), (1, 55), (9, 30), (2, 23), (3, 11), (4, 3), (8, 3), (7, 2),
  (8, 2), (3, 20), (7, 3), (2, 39), (10, 13), (2, 30), (3, 57), (1, 3), (5, 3), (6, 2), (1, 3), (3, 5),
  (6, 2), (3, 2), (3, 2), (2, 7), (6, 30), (1, 21), (3, 2), (2, 2), (6, 2), (3, 26), (4, 48), (2, 17),
  (1, 5), (3, 3), (9, 52), (5, 3), (3, 12), (4, 11), (6, 3), (3, 3), (11, 42), (1, 2), (3, 3), (6, 5),
  (9, 13), (2, 3), (7, 3), (3, 4), (2, 5), (10, 22), (3, 28), (8, 33), (4, 2), (2, 39), (4, 3), (11, 15),
  (4, 3), (6, 2), (3, 7), (3, 21), (8, 11), (6, 20), (9, 3), (15, 6), (4, 2), (2, 6), (1, 2), (2, 7),
  (3, 58), (13, 30), (2, 3), (7, 2), (12, 2), (11, 2), (3, 34), (1, 61), (3, 3), (5, 3), (3, 8), (7, 21),
  (3, 3), (3, 14), (6, 2), (5, 11), (3, 2), (1, 19), (6, 2), (5, 59), (6, 3), (4, 12), (9, 51), (9, 3),
  (5, 30), (3, 2), (4, 51), (8, 3), (3, 3), (3, 14), (4, 17), (8, 15), (10, 2), (2, 2), (1, 4), (5, 51),
  (1, 7), (5, 5), (6, 3), (3, 4), (4, 22), (3, 3), (5, 33), (10, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked24 : replay 28201 block24 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound24 : Nat.nth Nat.Prime 3201 = 29473 ∧
    ∀ j < 128, 0 < a (3073 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound23.1 blockChecked24

private def block25 : List (ℕ × ℕ) := [
  (5, 2), (9, 30), (13, 2), (2, 26), (3, 5), (15, 5), (1, 6), (2, 33), (4, 2), (3, 7), (6, 3), (6, 2),
  (9, 40), (2, 2), (4, 6), (11, 62), (3, 29), (1, 40), (6, 3), (17, 38), (3, 2), (9, 26), (6, 17), (3, 3),
  (1, 6), (14, 14), (7, 25), (8, 3), (7, 3), (2, 2), (7, 2), (6, 2), (2, 7), (3, 3), (3, 5), (1, 12),
  (18, 7), (2, 21), (3, 7), (10, 3), (6, 6), (12, 58), (3, 3), (11, 14), (1, 3), (8, 21), (9, 2), (6, 29),
  (6, 2), (9, 24), (1, 6), (3, 7), (3, 30), (3, 13), (2, 2), (3, 5), (7, 15), (2, 3), (1, 19), (11, 21),
  (4, 3), (6, 4), (3, 22), (5, 3), (3, 5), (4, 21), (6, 2), (9, 7), (6, 48), (3, 14), (5, 26), (1, 2),
  (11, 27), (7, 2), (3, 3), (3, 14), (2, 63), (9, 2), (3, 3), (10, 10), (11, 3), (1, 2), (6, 21), (12, 33),
  (2, 2), (9, 6), (9, 3), (1, 34), (11, 11), (1, 22), (2, 5), (6, 14), (4, 2), (6, 15), (5, 5), (7, 33),
  (2, 23), (1, 55), (9, 2), (8, 3), (19, 51), (3, 13), (3, 2), (3, 3), (6, 15), (5, 2), (3, 45), (6, 5),
  (4, 3), (3, 2), (2, 5), (3, 23), (7, 3), (15, 2), (3, 21), (5, 3), (4, 2), (11, 3), (3, 3), (4, 2),
  (6, 3), (5, 39), (1, 19), (5, 6), (1, 3), (3, 3), (5, 48), (1, 21)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked25 : replay 29473 block25 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound25 : Nat.nth Nat.Prime 3329 = 30871 ∧
    ∀ j < 128, 0 < a (3201 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound24.1 blockChecked25

private def block26 : List (ℕ × ℕ) := [
  (5, 26), (6, 3), (9, 2), (10, 15), (3, 2), (2, 2), (4, 10), (11, 35), (3, 22), (3, 3), (15, 33), (3, 50),
  (7, 13), (3, 5), (6, 2), (6, 33), (3, 3), (5, 3), (1, 21), (5, 60), (15, 11), (1, 13), (8, 29), (4, 12),
  (2, 2), (1, 2), (3, 9), (9, 3), (2, 10), (1, 42), (3, 3), (2, 2), (13, 39), (2, 6), (4, 2), (3, 3),
  (5, 14), (1, 3), (2, 5), (3, 34), (4, 15), (2, 2), (3, 4), (15, 3), (6, 3), (1, 2), (3, 13), (3, 43),
  (2, 20), (10, 3), (11, 29), (4, 3), (2, 26), (1, 5), (2, 2), (36, 3), (4, 12), (2, 21), (4, 15), (11, 11),
  (1, 3), (2, 2), (7, 2), (5, 2), (1, 3), (2, 35), (10, 3), (3, 22), (5, 13), (9, 2), (3, 2), (10, 3),
  (8, 33), (3, 35), (4, 2), (3, 43), (2, 2), (10, 33), (6, 3), (11, 2), (1, 2), (2, 7), (1, 5), (6, 30),
  (5, 2), (9, 10), (1, 6), (11, 20), (3, 35), (9, 3), (15, 2), (1, 3), (5, 3), (7, 2), (5, 33), (4, 55),
  (8, 3), (25, 13), (3, 3), (5, 3), (4, 21), (5, 6), (6, 3), (3, 4), (9, 17), (1, 3), (11, 6), (3, 18),
  (1, 6), (2, 3), (3, 3), (4, 3), (3, 51), (3, 3), (5, 3), (9, 2), (1, 10), (11, 2), (1, 2), (8, 3),
  (7, 15), (5, 8), (3, 14), (1, 14), (6, 3), (5, 23), (10, 5), (2, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked26 : replay 30871 block26 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound26 : Nat.nth Nat.Prime 3457 = 32237 ∧
    ∀ j < 128, 0 < a (3329 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound25.1 blockChecked26

private def block27 : List (ℕ × ℕ) := [
  (7, 2), (3, 3), (2, 21), (18, 2), (1, 39), (2, 26), (3, 39), (6, 6), (1, 18), (2, 3), (7, 2), (6, 13),
  (3, 34), (2, 3), (3, 15), (1, 7), (3, 22), (2, 41), (10, 6), (5, 15), (1, 3), (5, 11), (3, 20), (6, 2),
  (1, 7), (12, 15), (6, 3), (6, 11), (3, 10), (3, 2), (2, 2), (12, 15), (1, 2), (2, 2), (12, 2), (1, 2),
  (3, 4), (2, 3), (3, 3), (4, 2), (8, 2), (3, 5), (1, 40), (5, 2), (6, 20), (7, 42), (3, 55), (17, 2),
  (3, 10), (7, 7), (3, 2), (2, 3), (1, 19), (15, 31), (11, 2), (4, 5), (2, 2), (3, 15), (4, 37), (2, 2),
  (1, 18), (14, 29), (1, 3), (3, 45), (2, 30), (13, 5), (9, 22), (11, 6), (1, 34), (3, 2), (8, 20), (3, 3),
  (1, 7), (8, 10), (6, 3), (1, 15), (6, 2), (2, 3), (3, 2), (3, 15), (7, 28), (5, 20), (3, 3), (4, 2),
  (6, 3), (2, 2), (9, 5), (1, 12), (5, 3), (4, 2), (8, 5), (3, 5), (3, 3), (15, 3), (1, 52), (5, 44),
  (9, 3), (1, 2), (5, 25), (4, 49), (2, 2), (4, 10), (6, 3), (12, 2), (20, 2), (1, 3), (6, 51), (5, 6),
  (3, 42), (6, 9), (1, 11), (6, 2), (2, 62), (1, 19), (2, 12), (3, 3), (9, 2), (7, 7), (6, 6), (3, 5),
  (2, 30), (7, 2), (15, 3), (2, 2), (4, 9), (5, 61), (4, 7), (3, 15)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked27 : replay 32237 block27 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound27 : Nat.nth Nat.Prime 3585 = 33493 ∧
    ∀ j < 128, 0 < a (3457 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound26.1 blockChecked27

private def block28 : List (ℕ × ℕ) := [
  (5, 2), (9, 26), (4, 34), (2, 3), (7, 52), (8, 33), (3, 3), (4, 19), (2, 6), (3, 34), (1, 9), (5, 20),
  (1, 7), (6, 8), (2, 2), (1, 14), (2, 21), (3, 24), (4, 2), (2, 30), (3, 42), (16, 35), (12, 5), (5, 5),
  (4, 6), (9, 3), (5, 35), (1, 2), (3, 2), (5, 2), (1, 11), (2, 11), (9, 2), (3, 3), (6, 3), (1, 2),
  (8, 2), (1, 4), (11, 2), (3, 15), (3, 3), (4, 57), (9, 24), (2, 2), (9, 2), (6, 2), (4, 51), (3, 28),
  (2, 11), (10, 60), (3, 2), (15, 12), (11, 11), (6, 2), (1, 6), (3, 39), (9, 2), (2, 6), (31, 12), (2, 30),
  (1, 4), (6, 2), (3, 3), (5, 2), (1, 13), (6, 21), (6, 6), (14, 51), (1, 58), (2, 3), (7, 10), (11, 35),
  (3, 3), (1, 40), (3, 2), (3, 3), (5, 3), (7, 27), (2, 14), (1, 5), (5, 3), (3, 5), (4, 20), (5, 22),
  (7, 2), (5, 11), (3, 3), (1, 3), (6, 21), (11, 6), (9, 17), (4, 31), (5, 35), (9, 38), (6, 3), (1, 10),
  (6, 2), (2, 47), (6, 15), (1, 12), (5, 2), (1, 5), (3, 3), (9, 15), (3, 33), (3, 34), (17, 2), (3, 15),
  (1, 26), (6, 3), (2, 3), (3, 7), (9, 2), (9, 20), (1, 7), (8, 3), (3, 23), (3, 14), (4, 3), (3, 2),
  (5, 2), (9, 2), (4, 3), (5, 5), (4, 2), (5, 24), (1, 4), (2, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked28 : replay 33493 block28 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound28 : Nat.nth Nat.Prime 3713 = 34763 ∧
    ∀ j < 128, 0 < a (3585 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound27.1 blockChecked28

private def block29 : List (ℕ × ℕ) := [
  (9, 39), (13, 12), (6, 15), (11, 15), (1, 28), (2, 2), (1, 9), (11, 2), (3, 3), (3, 2), (7, 3), (8, 11),
  (3, 5), (10, 13), (5, 26), (6, 35), (1, 28), (9, 2), (21, 21), (2, 2), (12, 2), (1, 39), (3, 24), (5, 14),
  (6, 11), (1, 2), (3, 13), (5, 38), (4, 9), (2, 6), (3, 33), (6, 3), (6, 11), (4, 10), (2, 13), (3, 11),
  (6, 32), (15, 34), (10, 2), (3, 2), (12, 10), (3, 13), (5, 17), (6, 6), (1, 15), (5, 9), (10, 2), (3, 9),
  (3, 13), (2, 5), (6, 29), (7, 13), (5, 55), (9, 17), (6, 2), (4, 7), (3, 3), (6, 10), (2, 2), (7, 17),
  (5, 2), (1, 29), (6, 2), (15, 2), (8, 2), (1, 39), (6, 2), (3, 30), (2, 2), (1, 3), (2, 8), (3, 13),
  (13, 14), (2, 2), (9, 10), (1, 12), (2, 2), (3, 22), (7, 19), (27, 2), (3, 14), (26, 5), (1, 6), (8, 19),
  (3, 2), (3, 44), (6, 11), (13, 27), (2, 45), (1, 13), (3, 34), (11, 26), (3, 2), (1, 24), (6, 2), (6, 3),
  (3, 15), (5, 11), (9, 44), (1, 39), (6, 21), (6, 2), (5, 3), (9, 2), (6, 18), (3, 5), (4, 7), (3, 2),
  (5, 2), (3, 29), (4, 15), (2, 2), (1, 22), (2, 2), (10, 14), (12, 39), (3, 5), (3, 3), (5, 5), (7, 15),
  (5, 2), (1, 18), (11, 7), (3, 2), (7, 10), (5, 26), (13, 30), (2, 2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked29 : replay 34763 block29 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound29 : Nat.nth Nat.Prime 3841 = 36191 ∧
    ∀ j < 128, 0 < a (3713 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound28.1 blockChecked29

private def block30 : List (ℕ × ℕ) := [
  (9, 14), (4, 2), (6, 39), (6, 7), (5, 20), (6, 8), (3, 23), (4, 2), (8, 15), (3, 35), (4, 4), (3, 2),
  (3, 3), (11, 2), (1, 48), (5, 23), (10, 15), (5, 2), (3, 24), (22, 33), (9, 9), (3, 2), (5, 2), (1, 4),
  (2, 17), (3, 15), (7, 6), (2, 42), (13, 2), (2, 7), (1, 3), (6, 2), (5, 21), (4, 4), (2, 13), (4, 10),
  (6, 3), (2, 35), (6, 59), (4, 12), (11, 35), (4, 3), (3, 5), (5, 2), (9, 11), (3, 2), (3, 2), (4, 2),
  (3, 12), (6, 23), (2, 28), (4, 6), (9, 54), (5, 9), (6, 4), (3, 7), (6, 14), (1, 21), (3, 2), (2, 20),
  (1, 2), (8, 44), (6, 15), (6, 38), (7, 13), (5, 30), (7, 30), (3, 2), (5, 2), (6, 9), (1, 62), (6, 2),
  (3, 3), (2, 28), (3, 14), (1, 2), (6, 2), (2, 5), (13, 2), (3, 21), (9, 15), (3, 28), (5, 20), (3, 3),
  (1, 7), (9, 16), (5, 5), (4, 10), (2, 10), (13, 22), (5, 12), (10, 2), (3, 10), (8, 35), (10, 10), (6, 22),
  (5, 14), (4, 14), (5, 5), (1, 24), (8, 47), (3, 11), (10, 3), (5, 18), (10, 28), (2, 2), (15, 2), (1, 30),
  (2, 2), (4, 46), (8, 14), (1, 4), (9, 12), (2, 2), (1, 15), (3, 19), (5, 34), (9, 17), (6, 44), (7, 2),
  (9, 6), (3, 2), (8, 2), (10, 12), (3, 55), (2, 8), (4, 51), (3, 2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked30 : replay 36191 block30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound30 : Nat.nth Nat.Prime 3969 = 37507 ∧
    ∀ j < 128, 0 < a (3841 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound29.1 blockChecked30

private def block31 : List (ℕ × ℕ) := [
  (2, 5), (3, 4), (6, 9), (4, 5), (5, 7), (1, 10), (6, 10), (3, 13), (2, 16), (1, 10), (3, 4), (5, 6),
  (1, 36), (8, 2), (6, 15), (7, 15), (5, 23), (3, 3), (4, 19), (3, 2), (14, 30), (1, 33), (3, 39), (9, 2),
  (15, 10), (17, 29), (1, 25), (8, 14), (6, 2), (1, 6), (9, 2), (8, 7), (3, 2), (4, 21), (5, 29), (4, 10),
  (5, 5), (4, 7), (5, 9), (22, 12), (3, 28), (3, 13), (2, 2), (10, 7), (2, 2), (1, 2), (2, 2), (7, 61),
  (14, 44), (4, 2), (3, 2), (8, 5), (7, 2), (15, 20), (3, 4), (15, 9), (2, 2), (7, 15), (5, 20), (3, 12),
  (3, 5), (4, 33), (2, 20), (9, 39), (6, 11), (3, 2), (1, 4), (11, 2), (6, 2), (4, 55), (3, 7), (6, 14),
  (2, 2), (7, 2), (2, 30), (3, 2), (1, 5), (2, 21), (9, 11), (10, 4), (3, 3), (8, 11), (19, 22), (8, 17),
  (1, 13), (2, 38), (3, 5), (1, 2), (20, 21), (21, 35), (7, 15), (2, 6), (3, 42), (1, 30), (12, 3), (5, 33),
  (3, 39), (1, 21), (9, 3), (5, 20), (6, 6), (1, 13), (8, 8), (1, 2), (3, 2), (8, 2), (3, 3), (4, 42),
  (2, 2), (1, 10), (5, 14), (3, 26), (4, 2), (5, 2), (1, 4), (9, 3), (8, 2), (4, 21), (6, 7), (9, 6),
  (6, 11), (3, 9), (6, 2), (5, 2), (3, 2), (3, 2), (9, 21), (6, 20)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked31 : replay 37507 block31 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound31 : Nat.nth Nat.Prime 4097 = 38903 ∧
    ∀ j < 128, 0 < a (3969 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound30.1 blockChecked31

private def block32 : List (ℕ × ℕ) := [
  (7, 4), (2, 2), (1, 5), (5, 2), (10, 6), (3, 19), (6, 21), (3, 2), (8, 2), (13, 21), (2, 6), (9, 2),
  (1, 18), (2, 8), (16, 25), (5, 39), (4, 2), (3, 2), (2, 35), (3, 30), (3, 14), (7, 10), (3, 16), (9, 2),
  (2, 21), (1, 7), (9, 21), (5, 5), (4, 6), (5, 30), (4, 7), (5, 42), (1, 14), (2, 18), (3, 4), (1, 2),
  (5, 30), (21, 2), (4, 10), (6, 2), (2, 5), (3, 2), (9, 5), (1, 10), (8, 14), (4, 7), (2, 11), (1, 21),
  (5, 11), (7, 2), (6, 3), (5, 14), (10, 14), (2, 18), (4, 45), (5, 2), (19, 19), (2, 35), (3, 19), (1, 4),
  (5, 2), (10, 7), (5, 36), (6, 3), (3, 11), (6, 2), (13, 22), (6, 16), (2, 38), (4, 2), (14, 4), (4, 33),
  (2, 27), (4, 45), (12, 25), (3, 46), (5, 21), (4, 2), (3, 3), (8, 9), (6, 7), (4, 3), (5, 33), (6, 2),
  (4, 6), (11, 5), (3, 18), (1, 20), (5, 35), (1, 11), (3, 2), (5, 14), (3, 8), (3, 5), (4, 13), (3, 27),
  (2, 5), (7, 4), (14, 5), (4, 7), (8, 2), (9, 2), (4, 9), (2, 21), (3, 26), (10, 18), (2, 11), (9, 5),
  (3, 2), (1, 10), (12, 23), (12, 7), (3, 7), (3, 33), (6, 6), (6, 5), (2, 2), (1, 39), (11, 5), (1, 31),
  (5, 18), (3, 15), (4, 7), (6, 51), (2, 20), (10, 33), (9, 35), (3, 2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked32 : replay 38903 block32 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound32 : Nat.nth Nat.Prime 4225 = 40237 ∧
    ∀ j < 128, 0 < a (4097 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound31.1 blockChecked32

private def block33 : List (ℕ × ℕ) := [
  (2, 11), (6, 26), (12, 3), (3, 13), (3, 4), (27, 2), (4, 17), (3, 38), (2, 35), (13, 7), (18, 15), (2, 23),
  (1, 18), (2, 2), (13, 3), (6, 4), (6, 2), (2, 3), (3, 5), (3, 5), (4, 12), (6, 10), (5, 5), (1, 7),
  (6, 2), (8, 14), (9, 12), (3, 2), (4, 12), (3, 7), (6, 10), (9, 13), (5, 14), (1, 19), (27, 55), (2, 20),
  (1, 9), (5, 6), (15, 6), (6, 11), (4, 4), (2, 35), (4, 16), (8, 5), (7, 7), (6, 6), (3, 45), (2, 13),
  (3, 21), (6, 10), (3, 15), (1, 18), (2, 2), (7, 42), (6, 9), (2, 33), (7, 19), (3, 30), (12, 11), (3, 7),
  (3, 28), (5, 3), (6, 2), (6, 2), (10, 10), (9, 5), (3, 2), (3, 8), (8, 5), (4, 6), (2, 17), (3, 23),
  (10, 22), (2, 11), (16, 2), (2, 2), (7, 15), (5, 2), (1, 11), (3, 4), (6, 15), (8, 2), (1, 39), (2, 38),
  (3, 19), (6, 17), (1, 30), (5, 3), (4, 11), (3, 4), (2, 36), (1, 2), (5, 2), (7, 7), (3, 26), (3, 46),
  (6, 2), (9, 6), (17, 5), (4, 16), (5, 2), (3, 22), (12, 2), (3, 5), (1, 4), (5, 11), (6, 6), (1, 10),
  (15, 2), (5, 2), (7, 55), (6, 9), (6, 21), (8, 11), (3, 2), (3, 14), (1, 51), (9, 5), (2, 18), (3, 14),
  (15, 31), (7, 28), (2, 12), (3, 2), (3, 3), (1, 2), (3, 2), (2, 11)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked33 : replay 40237 block33 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound33 : Nat.nth Nat.Prime 4353 = 41621 ∧
    ∀ j < 128, 0 < a (4225 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound32.1 blockChecked33

private def block34 : List (ℕ × ℕ) := [
  (3, 5), (7, 6), (3, 7), (2, 2), (4, 14), (5, 11), (6, 14), (3, 35), (16, 9), (5, 30), (4, 2), (11, 3),
  (1, 16), (5, 15), (3, 17), (12, 11), (4, 19), (2, 9), (15, 23), (3, 5), (1, 26), (6, 6), (8, 5), (4, 34),
  (3, 33), (2, 2), (3, 8), (4, 6), (8, 39), (7, 31), (3, 2), (3, 2), (2, 2), (1, 21), (5, 4), (6, 30),
  (1, 40), (8, 9), (7, 13), (2, 14), (1, 5), (2, 20), (10, 22), (9, 19), (5, 15), (1, 2), (5, 2), (3, 5),
  (6, 2), (15, 5), (4, 13), (9, 52), (6, 3), (5, 20), (1, 7), (3, 12), (3, 11), (2, 2), (6, 20), (6, 11),
  (1, 2), (2, 7), (6, 44), (9, 12), (12, 2), (1, 21), (5, 9), (3, 4), (4, 34), (8, 17), (4, 2), (3, 22),
  (6, 9), (5, 44), (7, 7), (3, 15), (6, 11), (3, 7), (3, 7), (2, 2), (1, 3), (12, 3), (2, 2), (3, 35),
  (4, 57), (3, 30), (2, 2), (1, 22), (2, 11), (3, 11), (7, 3), (2, 2), (4, 6), (5, 14), (12, 11), (12, 21),
  (6, 9), (1, 54), (3, 7), (6, 4), (11, 9), (15, 5), (1, 3), (3, 13), (9, 2), (5, 5), (3, 2), (3, 14),
  (4, 10), (2, 21), (1, 10), (3, 9), (5, 26), (4, 2), (5, 14), (3, 26), (4, 6), (8, 2), (3, 3), (7, 2),
  (3, 36), (2, 14), (12, 2), (4, 6), (5, 14), (1, 31), (6, 2), (3, 19)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked34 : replay 41621 block34 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound34 : Nat.nth Nat.Prime 4481 = 42859 ∧
    ∀ j < 128, 0 < a (4353 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound33.1 blockChecked34

private def block35 : List (ℕ × ℕ) := [
  (2, 7), (18, 11), (1, 6), (11, 2), (3, 19), (4, 4), (3, 33), (5, 2), (4, 51), (3, 2), (6, 9), (5, 23),
  (7, 10), (5, 35), (3, 26), (9, 5), (6, 20), (1, 36), (6, 20), (2, 2), (13, 2), (5, 18), (7, 22), (8, 2),
  (9, 22), (4, 14), (9, 2), (6, 6), (6, 2), (3, 22), (8, 11), (7, 40), (12, 22), (5, 2), (6, 20), (4, 2),
  (11, 21), (3, 9), (1, 39), (5, 26), (30, 36), (3, 18), (1, 15), (2, 3), (4, 4), (8, 2), (7, 7), (5, 17),
  (3, 42), (12, 2), (3, 15), (6, 15), (9, 12), (12, 11), (1, 2), (15, 40), (2, 2), (1, 25), (6, 2), (3, 7),
  (5, 2), (1, 6), (2, 2), (7, 2), (3, 10), (8, 11), (1, 2), (5, 24), (4, 45), (11, 4), (10, 5), (3, 3),
  (2, 7), (16, 3), (3, 13), (9, 30), (2, 2), (1, 25), (2, 14), (1, 4), (2, 2), (4, 21), (26, 18), (7, 5),
  (11, 11), (1, 31), (11, 3), (10, 8), (5, 18), (4, 7), (5, 14), (1, 7), (3, 3), (2, 2), (7, 25), (2, 21),
  (3, 2), (10, 4), (2, 11), (3, 7), (1, 34), (6, 2), (6, 7), (3, 15), (6, 6), (8, 5), (1, 31), (6, 10),
  (5, 11), (4, 4), (2, 23), (3, 38), (1, 2), (14, 3), (6, 2), (4, 44), (5, 11), (6, 14), (1, 28), (2, 2),
  (7, 42), (14, 23), (4, 3), (3, 2), (2, 14), (1, 9), (2, 8), (3, 4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked35 : replay 42859 block35 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound35 : Nat.nth Nat.Prime 4609 = 44279 ∧
    ∀ j < 128, 0 < a (4481 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound34.1 blockChecked35

private def block36 : List (ℕ × ℕ) := [
  (1, 11), (6, 28), (29, 21), (3, 12), (7, 5), (5, 14), (1, 10), (3, 13), (14, 30), (16, 28), (2, 2), (15, 21),
  (4, 34), (3, 12), (2, 6), (3, 17), (6, 14), (6, 26), (1, 21), (2, 2), (3, 2), (3, 35), (7, 2), (8, 6),
  (4, 4), (15, 2), (2, 10), (1, 7), (5, 15), (4, 30), (3, 5), (2, 21), (3, 7), (13, 2), (2, 2), (6, 39),
  (1, 2), (5, 51), (9, 14), (6, 21), (6, 27), (9, 10), (1, 55), (2, 12), (6, 5), (4, 2), (6, 14), (5, 5),
  (10, 5), (2, 8), (4, 7), (8, 7), (6, 9), (4, 7), (3, 2), (8, 20), (4, 13), (5, 14), (6, 44), (7, 3),
  (3, 5), (2, 2), (4, 2), (6, 2), (2, 5), (10, 2), (3, 2), (20, 3), (4, 27), (8, 27), (3, 2), (18, 9),
  (1, 2), (3, 5), (2, 35), (3, 2), (1, 24), (11, 6), (9, 15), (1, 2), (5, 2), (3, 5), (18, 6), (7, 7),
  (6, 19), (2, 2), (9, 5), (4, 4), (2, 2), (7, 22), (5, 2), (1, 21), (5, 5), (4, 19), (2, 2), (1, 13),
  (9, 39), (8, 7), (6, 33), (7, 2), (5, 2), (7, 5), (3, 2), (3, 15), (21, 7), (5, 5), (3, 23), (3, 3),
  (10, 30), (5, 7), (4, 2), (6, 27), (2, 14), (6, 4), (9, 3), (1, 4), (5, 18), (7, 22), (9, 21), (5, 11),
  (9, 50), (4, 2), (3, 33), (2, 30), (7, 10), (3, 7), (5, 2), (15, 10)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked36 : replay 44279 block36 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound36 : Nat.nth Nat.Prime 4737 = 45737 ∧
    ∀ j < 128, 0 < a (4609 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound35.1 blockChecked36

private def block37 : List (ℕ × ℕ) := [
  (7, 2), (3, 33), (3, 7), (2, 22), (6, 20), (19, 2), (2, 2), (1, 8), (2, 7), (3, 18), (4, 26), (6, 2),
  (5, 21), (3, 35), (9, 2), (3, 33), (25, 7), (3, 46), (2, 8), (3, 14), (6, 2), (4, 10), (5, 20), (16, 22),
  (3, 2), (11, 3), (1, 15), (5, 2), (6, 2), (9, 2), (1, 27), (3, 20), (2, 2), (15, 52), (4, 11), (3, 17),
  (3, 3), (9, 4), (5, 6), (1, 2), (2, 15), (6, 10), (10, 34), (5, 14), (4, 10), (12, 6), (5, 5), (1, 45),
  (3, 15), (11, 5), (3, 15), (1, 4), (9, 5), (5, 2), (6, 50), (1, 2), (15, 21), (9, 10), (6, 10), (14, 3),
  (1, 10), (3, 7), (2, 2), (3, 47), (7, 34), (3, 2), (6, 9), (5, 13), (4, 6), (2, 10), (6, 8), (13, 9),
  (5, 30), (4, 2), (3, 10), (8, 26), (1, 2), (5, 2), (9, 6), (7, 2), (3, 33), (2, 2), (3, 5), (7, 2),
  (8, 14), (1, 11), (3, 2), (2, 21), (6, 38), (10, 28), (2, 17), (10, 2), (2, 12), (3, 7), (6, 8), (1, 4),
  (18, 33), (2, 10), (3, 11), (1, 3), (5, 13), (1, 19), (11, 2), (4, 2), (3, 3), (5, 5), (6, 3), (6, 17),
  (9, 33), (7, 42), (12, 2), (18, 2), (2, 5), (10, 12), (12, 2), (5, 2), (3, 2), (1, 28), (14, 14), (3, 35),
  (9, 2), (4, 9), (2, 11), (3, 5), (4, 13), (3, 19), (2, 2), (1, 9)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked37 : replay 45737 block37 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound37 : Nat.nth Nat.Prime 4865 = 47149 ∧
    ∀ j < 128, 0 < a (4737 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound36.1 blockChecked37

private def block38 : List (ℕ × ℕ) := [
  (6, 15), (14, 38), (9, 17), (7, 2), (8, 7), (7, 22), (9, 4), (5, 3), (4, 17), (3, 2), (2, 5), (3, 2),
  (3, 9), (4, 7), (11, 11), (6, 51), (1, 7), (5, 2), (9, 5), (3, 2), (1, 3), (9, 2), (5, 7), (1, 4),
  (6, 21), (5, 35), (9, 16), (16, 10), (3, 37), (2, 2), (3, 42), (3, 11), (4, 6), (3, 7), (3, 2), (5, 2),
  (10, 22), (3, 4), (6, 15), (5, 34), (4, 6), (5, 29), (7, 35), (3, 49), (5, 5), (7, 33), (2, 2), (1, 3),
  (11, 21), (9, 5), (1, 19), (5, 2), (1, 6), (2, 12), (10, 2), (2, 2), (1, 2), (17, 30), (1, 39), (6, 6),
  (3, 22), (5, 17), (1, 3), (5, 14), (9, 20), (3, 22), (7, 4), (6, 19), (6, 11), (11, 2), (4, 2), (3, 9),
  (8, 3), (3, 14), (4, 2), (2, 21), (6, 2), (3, 4), (4, 27), (2, 2), (18, 20), (3, 2), (3, 38), (10, 40),
  (12, 25), (3, 9), (6, 2), (9, 50), (5, 15), (1, 7), (5, 2), (13, 4), (3, 2), (8, 33), (4, 7), (3, 13),
  (2, 17), (12, 20), (9, 14), (4, 10), (6, 15), (6, 36), (5, 51), (9, 9), (6, 32), (1, 28), (12, 2), (2, 6),
  (6, 2), (9, 2), (6, 2), (7, 4), (5, 3), (1, 20), (2, 2), (12, 15), (6, 29), (7, 10), (5, 7), (3, 9),
  (1, 2), (3, 11), (2, 2), (3, 8), (13, 6), (2, 17), (3, 17), (3, 4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked38 : replay 47149 block38 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound38 : Nat.nth Nat.Prime 4993 = 48539 ∧
    ∀ j < 128, 0 < a (4865 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound37.1 blockChecked38

private def block39 : List (ℕ × ℕ) := [
  (1, 10), (11, 11), (4, 25), (9, 3), (2, 47), (9, 5), (4, 10), (2, 3), (12, 12), (1, 10), (6, 39), (6, 3),
  (2, 6), (1, 46), (26, 2), (1, 2), (9, 2), (3, 2), (2, 20), (3, 4), (6, 39), (1, 42), (3, 2), (6, 3),
  (5, 5), (4, 20), (2, 14), (1, 5), (12, 11), (5, 2), (1, 19), (5, 8), (1, 4), (6, 43), (3, 4), (9, 12),
  (20, 17), (3, 17), (10, 2), (8, 9), (1, 19), (6, 42), (3, 15), (5, 5), (6, 35), (1, 19), (2, 10), (3, 7),
  (7, 18), (6, 33), (6, 39), (11, 21), (3, 5), (4, 40), (2, 20), (1, 41), (8, 34), (9, 4), (6, 5), (1, 10),
  (3, 42), (8, 5), (3, 14), (1, 46), (3, 2), (2, 2), (6, 2), (15, 5), (4, 2), (8, 11), (1, 21), (9, 14),
  (5, 17), (12, 9), (1, 2), (3, 15), (12, 28), (2, 2), (1, 11), (11, 2), (1, 3), (8, 24), (1, 5), (3, 12),
  (6, 10), (2, 6), (9, 2), (4, 6), (2, 15), (7, 10), (2, 5), (9, 21), (12, 28), (3, 11), (1, 7), (3, 7),
  (5, 5), (1, 30), (5, 4), (19, 2), (3, 10), (5, 2), (7, 2), (3, 3), (3, 10), (12, 40), (2, 7), (1, 11),
  (6, 16), (8, 2), (7, 4), (8, 20), (6, 26), (1, 16), (3, 22), (5, 12), (13, 2), (2, 2), (1, 19), (6, 15),
  (3, 2), (2, 35), (6, 2), (4, 5), (6, 21), (5, 33), (9, 10), (3, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked39 : replay 48539 block39 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound39 : Nat.nth Nat.Prime 5121 = 49877 ∧
    ∀ j < 128, 0 < a (4993 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound38.1 blockChecked39

private def block40 : List (ℕ × ℕ) := [
  (7, 6), (14, 3), (1, 2), (3, 9), (5, 2), (1, 4), (2, 33), (7, 12), (17, 15), (1, 21), (3, 19), (11, 11),
  (1, 2), (5, 6), (7, 7), (2, 11), (1, 2), (8, 26), (4, 2), (5, 22), (3, 2), (4, 9), (5, 12), (4, 9),
  (2, 17), (3, 14), (1, 7), (8, 2), (3, 8), (3, 21), (9, 15), (15, 2), (7, 4), (3, 10), (2, 2), (15, 2),
  (1, 2), (5, 11), (7, 28), (2, 5), (10, 37), (5, 26), (4, 19), (2, 3), (4, 21), (9, 34), (2, 5), (7, 33),
  (3, 3), (2, 7), (12, 4), (3, 3), (3, 21), (9, 11), (9, 45), (1, 7), (18, 3), (3, 4), (5, 5), (7, 2),
  (6, 18), (2, 13), (3, 23), (1, 6), (15, 2), (3, 5), (2, 37), (1, 2), (3, 4), (14, 38), (10, 42), (2, 6),
  (10, 11), (6, 2), (12, 2), (8, 15), (9, 5), (6, 2), (7, 2), (3, 3), (2, 14), (6, 4), (16, 22), (6, 2),
  (3, 26), (5, 14), (4, 22), (5, 26), (3, 33), (9, 15), (1, 3), (8, 14), (7, 15), (3, 13), (11, 5), (3, 35),
  (6, 3), (1, 2), (9, 15), (2, 5), (4, 2), (15, 2), (6, 10), (2, 7), (6, 11), (1, 21), (5, 2), (19, 3),
  (11, 2), (1, 5), (2, 20), (7, 2), (3, 15), (6, 19), (12, 23), (2, 7), (1, 4), (2, 26), (7, 7), (6, 14),
  (5, 14), (1, 25), (8, 19), (3, 2), (10, 2), (2, 15), (10, 2), (11, 6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked40 : replay 49877 block40 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound40 : Nat.nth Nat.Prime 5249 = 51329 ∧
    ∀ j < 128, 0 < a (5121 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound39.1 blockChecked40

private def block41 : List (ℕ × ℕ) := [
  (6, 2), (1, 7), (2, 10), (1, 14), (6, 15), (11, 2), (12, 2), (3, 8), (3, 4), (1, 6), (3, 40), (2, 2),
  (3, 2), (1, 9), (5, 3), (6, 47), (6, 8), (3, 5), (1, 10), (3, 9), (8, 11), (4, 21), (3, 37), (2, 15),
  (9, 26), (6, 2), (6, 2), (7, 42), (2, 21), (6, 2), (3, 9), (4, 45), (3, 35), (9, 25), (3, 7), (5, 2),
  (6, 14), (7, 13), (3, 43), (2, 37), (4, 10), (11, 2), (3, 19), (1, 19), (14, 5), (9, 20), (1, 4), (9, 22),
  (5, 2), (3, 38), (7, 3), (5, 2), (1, 19), (5, 11), (7, 2), (3, 15), (5, 26), (1, 21), (11, 23), (3, 29),
  (4, 2), (3, 3), (8, 11), (6, 5), (4, 10), (11, 14), (1, 13), (2, 2), (7, 2), (9, 23), (6, 34), (3, 5),
  (12, 10), (3, 12), (5, 30), (1, 4), (6, 15), (11, 8), (9, 2), (3, 15), (10, 25), (3, 23), (5, 2), (7, 10),
  (2, 11), (1, 28), (3, 34), (6, 2), (11, 30), (7, 2), (6, 10), (2, 5), (3, 4), (4, 15), (11, 14), (1, 2),
  (5, 4), (6, 2), (4, 2), (20, 10), (1, 2), (3, 9), (5, 14), (4, 10), (2, 15), (21, 3), (10, 7), (2, 2),
  (16, 30), (6, 2), (5, 14), (3, 2), (6, 5), (6, 5), (1, 33), (5, 18), (4, 5), (3, 17), (2, 17), (4, 24),
  (2, 10), (13, 4), (9, 29), (2, 20), (4, 10), (14, 10), (3, 11), (9, 2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked41 : replay 51329 block41 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound41 : Nat.nth Nat.Prime 5377 = 52691 ∧
    ∀ j < 128, 0 < a (5249 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound40.1 blockChecked41

private def block42 : List (ℕ × ℕ) := [
  (3, 10), (6, 34), (1, 21), (5, 4), (3, 5), (3, 8), (7, 2), (5, 12), (6, 5), (7, 3), (12, 4), (3, 33),
  (2, 9), (10, 22), (11, 35), (1, 11), (9, 21), (2, 5), (3, 23), (6, 9), (1, 25), (8, 14), (9, 3), (7, 10),
  (3, 3), (3, 10), (2, 12), (3, 18), (4, 5), (9, 9), (2, 5), (7, 7), (15, 7), (2, 5), (9, 3), (4, 7),
  (5, 17), (1, 19), (2, 33), (4, 15), (6, 18), (2, 5), (6, 21), (9, 17), (1, 39), (6, 31), (5, 14), (1, 10),
  (8, 15), (4, 38), (2, 36), (15, 35), (1, 11), (3, 21), (14, 2), (1, 18), (5, 6), (1, 19), (9, 4), (5, 5),
  (7, 28), (2, 8), (13, 39), (3, 35), (9, 22), (2, 10), (10, 19), (3, 13), (2, 6), (4, 30), (9, 13), (2, 11),
  (6, 15), (13, 13), (12, 10), (2, 17), (10, 7), (11, 9), (1, 36), (9, 11), (11, 44), (1, 7), (2, 5), (6, 10),
  (1, 21), (3, 18), (3, 3), (3, 10), (2, 31), (3, 5), (7, 15), (2, 21), (12, 6), (6, 3), (3, 8), (9, 15),
  (1, 3), (6, 6), (14, 14), (7, 5), (2, 3), (3, 15), (4, 10), (11, 5), (3, 26), (6, 36), (9, 14), (4, 10),
  (2, 11), (10, 10), (3, 15), (2, 5), (3, 2), (1, 6), (9, 7), (3, 13), (2, 3), (6, 11), (6, 15), (4, 3),
  (14, 2), (3, 8), (4, 31), (5, 6), (1, 33), (12, 13), (6, 10), (5, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked42 : replay 52691 block42 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound42 : Nat.nth Nat.Prime 5505 = 54059 ∧
    ∀ j < 128, 0 < a (5377 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound41.1 blockChecked42

private def block43 : List (ℕ × ℕ) := [
  (12, 7), (4, 2), (5, 40), (10, 16), (6, 2), (3, 8), (6, 6), (6, 10), (2, 3), (7, 15), (6, 18), (12, 10),
  (17, 21), (9, 39), (4, 3), (5, 2), (3, 15), (9, 26), (4, 16), (2, 17), (4, 4), (8, 21), (7, 4), (3, 12),
  (2, 15), (3, 15), (12, 5), (1, 13), (3, 14), (2, 23), (3, 14), (1, 15), (8, 33), (3, 23), (3, 45), (10, 13),
  (12, 8), (2, 2), (1, 4), (2, 20), (7, 25), (2, 5), (9, 9), (1, 6), (3, 10), (6, 6), (2, 11), (7, 7),
  (2, 2), (1, 18), (9, 6), (8, 5), (3, 3), (3, 14), (1, 5), (8, 8), (10, 15), (3, 3), (3, 10), (15, 15),
  (2, 8), (4, 9), (3, 10), (12, 11), (8, 7), (3, 11), (3, 21), (4, 40), (6, 19), (15, 5), (2, 8), (9, 21),
  (9, 44), (4, 5), (2, 42), (13, 7), (5, 2), (1, 18), (11, 14), (4, 13), (5, 14), (7, 3), (3, 10), (2, 20),
  (9, 20), (4, 4), (6, 10), (14, 8), (1, 22), (3, 7), (2, 6), (6, 30), (3, 35), (12, 18), (3, 5), (4, 7),
  (5, 8), (10, 4), (8, 20), (4, 12), (15, 6), (3, 7), (3, 5), (2, 2), (1, 10), (5, 4), (7, 6), (3, 21),
  (5, 8), (16, 6), (11, 23), (9, 7), (1, 28), (2, 28), (1, 11), (2, 35), (4, 10), (11, 26), (4, 31), (9, 19),
  (6, 27), (14, 11), (1, 21), (8, 3), (6, 15), (9, 27), (7, 21), (5, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked43 : replay 54059 block43 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound43 : Nat.nth Nat.Prime 5633 = 55511 ∧
    ∀ j < 128, 0 < a (5505 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound42.1 blockChecked43

private def block44 : List (ℕ × ℕ) := [
  (9, 11), (6, 21), (3, 2), (16, 10), (5, 14), (7, 15), (3, 21), (5, 5), (1, 7), (5, 7), (1, 16), (3, 9),
  (11, 20), (1, 13), (2, 7), (3, 8), (4, 31), (5, 20), (3, 12), (7, 6), (3, 2), (2, 15), (6, 3), (15, 8),
  (12, 17), (3, 10), (3, 30), (4, 15), (3, 17), (2, 3), (1, 3), (2, 27), (3, 11), (4, 12), (3, 11), (3, 5),
  (11, 4), (9, 9), (4, 7), (2, 21), (1, 10), (9, 34), (3, 14), (2, 14), (1, 9), (8, 33), (9, 20), (10, 22),
  (5, 42), (3, 5), (3, 14), (15, 41), (1, 7), (6, 3), (14, 4), (3, 17), (3, 14), (3, 10), (1, 31), (6, 3),
  (5, 35), (4, 12), (9, 8), (9, 22), (2, 11), (4, 39), (9, 7), (5, 4), (1, 6), (14, 35), (1, 18), (5, 11),
  (7, 4), (2, 15), (1, 10), (15, 21), (6, 7), (11, 11), (13, 9), (5, 14), (4, 4), (3, 28), (5, 20), (4, 21),
  (8, 12), (7, 7), (3, 10), (3, 13), (5, 33), (7, 12), (3, 28), (2, 15), (1, 15), (5, 4), (6, 14), (1, 18),
  (3, 19), (5, 24), (4, 2), (2, 6), (1, 3), (5, 6), (13, 20), (11, 9), (3, 9), (1, 4), (6, 31), (9, 9),
  (2, 3), (13, 4), (2, 15), (4, 4), (5, 2), (3, 15), (7, 4), (5, 21), (1, 5), (9, 21), (3, 13), (5, 35),
  (10, 4), (3, 10), (3, 9), (2, 3), (12, 3), (1, 19), (2, 15), (4, 30)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked44 : replay 55511 block44 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound44 : Nat.nth Nat.Prime 5761 = 56821 ∧
    ∀ j < 128, 0 < a (5633 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound43.1 blockChecked44

private def block45 : List (ℕ × ℕ) := [
  (3, 12), (8, 20), (7, 9), (8, 8), (9, 2), (1, 10), (2, 42), (6, 14), (1, 10), (5, 11), (1, 3), (3, 19),
  (6, 5), (5, 11), (3, 33), (3, 14), (10, 10), (3, 9), (2, 3), (3, 19), (19, 15), (2, 6), (3, 7), (6, 24),
  (7, 13), (2, 7), (6, 5), (4, 11), (5, 29), (6, 11), (6, 5), (4, 6), (2, 10), (3, 15), (7, 7), (5, 11),
  (3, 5), (6, 17), (1, 3), (5, 20), (9, 21), (1, 13), (9, 2), (5, 36), (4, 13), (5, 14), (1, 6), (6, 17),
  (2, 17), (7, 6), (14, 6), (1, 11), (8, 5), (1, 39), (9, 9), (3, 30), (5, 18), (3, 9), (4, 10), (8, 26),
  (7, 18), (15, 4), (5, 7), (10, 7), (3, 7), (5, 5), (12, 22), (1, 4), (14, 17), (1, 40), (6, 7), (8, 7),
  (3, 13), (4, 6), (18, 39), (2, 21), (4, 9), (2, 33), (7, 2), (6, 9), (5, 9), (4, 7), (6, 11), (2, 28),
  (3, 9), (4, 12), (2, 9), (3, 5), (7, 21), (11, 35), (4, 7), (3, 15), (2, 6), (1, 21), (5, 5), (3, 5),
  (10, 31), (5, 5), (4, 10), (3, 15), (3, 24), (11, 26), (9, 14), (1, 4), (8, 2), (3, 8), (10, 28), (2, 8),
  (13, 42), (2, 3), (7, 22), (11, 11), (7, 13), (2, 17), (6, 7), (3, 14), (4, 10), (2, 9), (3, 9), (3, 15),
  (13, 4), (5, 20), (1, 5), (9, 5), (9, 7), (2, 30), (1, 7), (8, 14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked45 : replay 56821 block45 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound45 : Nat.nth Nat.Prime 5889 = 58169 ∧
    ∀ j < 128, 0 < a (5761 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound44.1 blockChecked45

private def block46 : List (ℕ × ℕ) := [
  (1, 14), (9, 19), (2, 3), (3, 15), (4, 17), (2, 20), (3, 39), (6, 38), (1, 21), (3, 3), (3, 18), (14, 14),
  (19, 4), (2, 3), (4, 11), (8, 7), (13, 13), (2, 17), (1, 9), (5, 11), (6, 14), (1, 7), (5, 15), (4, 12),
  (3, 37), (5, 35), (6, 14), (1, 19), (5, 5), (1, 31), (12, 7), (2, 5), (15, 14), (13, 2), (3, 21), (3, 10),
  (9, 13), (3, 42), (3, 10), (11, 26), (1, 21), (5, 35), (9, 2), (13, 7), (2, 15), (9, 29), (4, 3), (3, 33),
  (3, 4), (6, 16), (8, 17), (3, 23), (4, 6), (8, 39), (3, 5), (4, 17), (8, 22), (1, 19), (21, 6), (29, 11),
  (4, 20), (2, 10), (3, 2), (1, 4), (2, 8), (4, 21), (8, 38), (3, 17), (10, 8), (2, 29), (6, 41), (6, 20),
  (3, 2), (6, 34), (1, 6), (5, 6), (1, 13), (3, 19), (11, 6), (1, 31), (5, 5), (3, 11), (4, 22), (3, 24),
  (5, 20), (7, 15), (3, 13), (3, 4), (2, 8), (9, 15), (4, 9), (5, 35), (4, 4), (8, 6), (7, 12), (5, 5),
  (1, 20), (5, 20), (1, 15), (6, 31), (3, 14), (2, 20), (10, 21), (5, 3), (4, 40), (26, 33), (4, 9), (5, 11),
  (3, 35), (1, 3), (5, 9), (4, 19), (5, 6), (3, 26), (3, 5), (4, 7), (5, 5), (1, 6), (11, 9), (1, 13),
  (2, 3), (3, 2), (7, 9), (2, 35), (1, 7), (12, 4), (6, 8), (2, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked46 : replay 58169 block46 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound46 : Nat.nth Nat.Prime 6017 = 59513 ∧
    ∀ j < 128, 0 < a (5889 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound45.1 blockChecked46

private def block47 : List (ℕ × ℕ) := [
  (13, 4), (9, 7), (2, 14), (3, 2), (7, 5), (15, 16), (3, 7), (2, 9), (3, 15), (1, 24), (11, 7), (4, 39),
  (2, 21), (3, 15), (1, 31), (11, 23), (3, 14), (4, 11), (8, 3), (3, 5), (7, 5), (2, 7), (3, 35), (9, 11),
  (4, 18), (6, 6), (3, 3), (6, 11), (12, 13), (15, 6), (8, 5), (4, 2), (17, 36), (4, 3), (11, 21), (3, 14),
  (7, 10), (5, 5), (9, 30), (7, 15), (2, 3), (6, 11), (4, 22), (2, 2), (18, 35), (3, 23), (3, 29), (1, 31),
  (5, 2), (1, 8), (2, 12), (10, 12), (3, 3), (3, 14), (5, 5), (6, 15), (3, 2), (1, 10), (20, 6), (4, 7),
  (3, 9), (14, 15), (3, 2), (1, 34), (6, 17), (9, 4), (2, 3), (12, 12), (7, 21), (3, 4), (3, 17), (5, 18),
  (10, 7), (5, 3), (7, 3), (8, 2), (7, 3), (8, 5), (3, 5), (4, 12), (18, 7), (2, 7), (6, 20), (6, 20),
  (3, 12), (6, 3), (25, 34), (6, 31), (3, 15), (2, 12), (3, 7), (3, 18), (4, 21), (3, 3), (5, 2), (1, 11),
  (5, 5), (1, 4), (9, 24), (5, 3), (7, 6), (8, 5), (4, 17), (3, 15), (2, 12), (10, 34), (2, 21), (1, 10),
  (5, 7), (3, 4), (7, 18), (9, 30), (5, 20), (19, 14), (5, 14), (9, 3), (1, 3), (5, 21), (1, 5), (6, 21),
  (2, 17), (1, 34), (2, 23), (7, 6), (3, 25), (5, 11), (4, 19), (20, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked47 : replay 59513 block47 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound47 : Nat.nth Nat.Prime 6145 = 61001 ∧
    ∀ j < 128, 0 < a (6017 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound46.1 blockChecked47

private def block48 : List (ℕ × ℕ) := [
  (3, 2), (10, 15), (2, 5), (6, 4), (4, 16), (3, 7), (17, 21), (4, 10), (11, 5), (4, 13), (6, 7), (5, 2),
  (1, 8), (8, 9), (21, 7), (6, 3), (4, 7), (11, 8), (4, 4), (11, 15), (4, 6), (3, 22), (17, 36), (1, 27),
  (3, 19), (2, 22), (7, 21), (3, 3), (8, 5), (1, 11), (11, 33), (3, 29), (4, 4), (12, 36), (11, 17), (3, 9),
  (1, 6), (6, 3), (2, 2), (3, 35), (7, 5), (2, 27), (4, 29), (12, 13), (2, 2), (3, 3), (3, 8), (1, 6),
  (11, 5), (10, 7), (3, 14), (2, 5), (7, 10), (2, 35), (3, 23), (3, 15), (4, 21), (3, 4), (5, 12), (3, 18),
  (4, 4), (3, 15), (8, 5), (7, 12), (3, 13), (3, 10), (11, 6), (3, 5), (12, 26), (16, 8), (3, 30), (9, 10),
  (3, 33), (9, 7), (5, 7), (4, 4), (15, 10), (9, 12), (3, 18), (8, 4), (6, 11), (3, 35), (6, 8), (1, 10),
  (3, 9), (2, 11), (6, 11), (4, 15), (3, 8), (11, 39), (4, 15), (3, 13), (2, 3), (7, 21), (5, 27), (9, 13),
  (10, 4), (5, 11), (1, 16), (3, 19), (2, 14), (1, 15), (14, 2), (9, 39), (1, 5), (5, 6), (3, 20), (3, 38),
  (3, 14), (7, 28), (20, 2), (12, 14), (1, 3), (2, 21), (4, 4), (6, 2), (2, 35), (10, 5), (2, 30), (16, 3),
  (9, 5), (8, 12), (3, 20), (18, 20), (4, 17), (3, 7), (2, 2), (3, 3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked48 : replay 61001 block48 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound48 : Nat.nth Nat.Prime 6273 = 62483 ∧
    ∀ j < 128, 0 < a (6145 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound47.1 blockChecked48

private def block49 : List (ℕ × ℕ) := [
  (7, 15), (2, 26), (3, 3), (13, 13), (3, 8), (5, 6), (7, 28), (9, 15), (5, 35), (3, 7), (3, 20), (7, 6),
  (5, 7), (3, 21), (3, 3), (7, 2), (3, 9), (12, 33), (2, 2), (7, 2), (11, 10), (4, 6), (6, 13), (5, 5),
  (4, 6), (6, 3), (9, 15), (5, 5), (9, 15), (4, 37), (12, 6), (5, 14), (4, 10), (2, 2), (12, 2), (3, 3),
  (9, 5), (3, 7), (1, 20), (5, 6), (15, 4), (1, 21), (5, 6), (1, 3), (2, 3), (1, 4), (20, 9), (1, 14),
  (14, 3), (4, 4), (3, 13), (3, 9), (9, 10), (3, 33), (5, 11), (7, 7), (2, 5), (9, 20), (15, 6), (9, 8),
  (1, 14), (6, 5), (15, 15), (3, 2), (15, 12), (2, 29), (9, 5), (6, 5), (1, 13), (2, 2), (7, 16), (3, 10),
  (5, 2), (3, 3), (4, 6), (3, 3), (5, 5), (6, 9), (1, 7), (3, 4), (6, 10), (5, 14), (1, 7), (9, 4),
  (2, 3), (10, 8), (2, 15), (3, 11), (7, 5), (3, 3), (3, 10), (11, 17), (3, 2), (3, 15), (4, 24), (9, 3),
  (9, 22), (5, 37), (1, 3), (5, 5), (1, 4), (3, 12), (2, 2), (3, 3), (6, 38), (9, 2), (1, 18), (5, 29),
  (4, 2), (2, 6), (9, 20), (1, 5), (3, 4), (3, 2), (3, 3), (5, 11), (4, 7), (5, 7), (3, 20), (9, 5),
  (6, 5), (4, 12), (6, 2), (3, 21), (2, 8), (3, 13), (7, 21), (8, 6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked49 : replay 62483 block49 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound49 : Nat.nth Nat.Prime 6401 = 63839 ∧
    ∀ j < 128, 0 < a (6273 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound48.1 blockChecked49

private def block50 : List (ℕ × ℕ) := [
  (1, 6), (6, 28), (2, 2), (3, 20), (19, 7), (3, 4), (3, 5), (8, 14), (10, 19), (14, 7), (10, 9), (5, 23),
  (3, 5), (3, 33), (7, 11), (2, 12), (13, 10), (2, 3), (7, 7), (5, 5), (9, 3), (7, 33), (14, 10), (1, 5),
  (2, 2), (7, 16), (8, 17), (1, 34), (14, 23), (3, 5), (4, 6), (3, 33), (17, 20), (4, 6), (2, 15), (9, 6),
  (1, 8), (8, 24), (4, 12), (3, 3), (20, 11), (4, 15), (9, 34), (2, 3), (15, 8), (3, 21), (6, 14), (1, 13),
  (15, 3), (3, 25), (5, 29), (7, 21), (20, 8), (7, 13), (5, 15), (1, 18), (6, 37), (5, 11), (4, 28), (2, 23),
  (4, 4), (3, 15), (3, 3), (14, 7), (1, 11), (2, 17), (6, 9), (7, 13), (8, 8), (4, 37), (15, 2), (8, 23),
  (9, 15), (1, 15), (5, 3), (9, 5), (3, 2), (16, 21), (2, 35), (9, 14), (3, 8), (1, 21), (6, 21), (5, 35),
  (9, 15), (1, 15), (3, 21), (5, 5), (7, 15), (9, 14), (14, 23), (3, 15), (4, 21), (8, 2), (1, 19), (2, 23),
  (10, 8), (5, 33), (4, 6), (9, 3), (5, 23), (1, 7), (5, 35), (4, 19), (2, 8), (3, 11), (6, 21), (3, 19),
  (10, 25), (2, 6), (1, 31), (3, 35), (2, 3), (10, 11), (5, 8), (13, 10), (9, 13), (5, 7), (1, 4), (9, 22),
  (3, 28), (8, 14), (7, 21), (2, 7), (13, 15), (2, 19), (7, 5), (5, 30)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked50 : replay 63839 block50 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound50 : Nat.nth Nat.Prime 6529 = 65381 ∧
    ∀ j < 128, 0 < a (6401 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound49.1 blockChecked50

private def block51 : List (ℕ × ℕ) := [
  (6, 20), (7, 28), (3, 21), (3, 5), (2, 7), (7, 8), (5, 5), (1, 20), (15, 19), (9, 13), (11, 5), (1, 5),
  (8, 2), (1, 28), (2, 35), (4, 31), (3, 2), (3, 3), (8, 5), (1, 5), (3, 18), (6, 30), (5, 13), (4, 2),
  (6, 3), (2, 7), (7, 10), (2, 6), (3, 2), (10, 7), (5, 2), (6, 4), (1, 16), (3, 5), (3, 11), (2, 2),
  (1, 9), (5, 14), (1, 11), (15, 24), (8, 19), (6, 31), (10, 3), (9, 4), (2, 12), (3, 2), (1, 13), (2, 8),
  (4, 15), (8, 2), (7, 2), (9, 5), (11, 2), (3, 8), (1, 3), (11, 11), (3, 14), (3, 7), (9, 6), (1, 5),
  (5, 18), (18, 4), (4, 4), (2, 11), (3, 14), (10, 22), (2, 5), (6, 10), (3, 9), (7, 7), (2, 25), (1, 11),
  (14, 5), (12, 17), (4, 5), (2, 15), (3, 21), (6, 26), (15, 12), (9, 5), (16, 15), (11, 30), (4, 11), (18, 7),
  (3, 33), (2, 5), (6, 6), (1, 21), (6, 10), (2, 2), (3, 2), (10, 22), (5, 35), (9, 2), (9, 5), (4, 7),
  (3, 11), (2, 9), (12, 29), (4, 34), (5, 14), (7, 28), (3, 9), (2, 5), (4, 7), (6, 15), (8, 6), (1, 21),
  (8, 3), (3, 23), (4, 31), (8, 6), (6, 10), (7, 3), (5, 2), (15, 3), (7, 12), (2, 11), (6, 3), (4, 6),
  (6, 7), (3, 15), (5, 14), (1, 6), (6, 7), (14, 6), (3, 3), (6, 29)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked51 : replay 65381 block51 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound51 : Nat.nth Nat.Prime 6657 = 66809 ∧
    ∀ j < 128, 0 < a (6529 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound50.1 blockChecked51

private def block52 : List (ℕ × ℕ) := [
  (6, 11), (10, 12), (5, 5), (1, 11), (5, 2), (7, 10), (3, 25), (3, 4), (15, 21), (2, 12), (4, 6), (6, 30),
  (2, 17), (1, 19), (5, 14), (7, 16), (2, 5), (13, 13), (9, 7), (6, 10), (5, 8), (3, 14), (4, 12), (2, 5),
  (6, 6), (3, 33), (12, 23), (9, 11), (4, 14), (5, 9), (1, 19), (6, 3), (2, 17), (6, 3), (6, 35), (3, 2),
  (1, 10), (11, 14), (1, 7), (2, 7), (1, 4), (6, 21), (8, 25), (7, 7), (5, 11), (1, 7), (8, 4), (9, 21),
  (16, 4), (2, 3), (3, 14), (10, 3), (11, 17), (4, 10), (5, 5), (1, 6), (5, 2), (3, 2), (1, 19), (2, 3),
  (7, 10), (3, 10), (12, 27), (2, 36), (4, 14), (2, 3), (3, 35), (6, 29), (6, 8), (4, 2), (3, 7), (5, 6),
  (6, 14), (4, 7), (5, 2), (1, 5), (5, 6), (6, 27), (3, 33), (6, 20), (6, 22), (10, 6), (14, 21), (10, 10),
  (5, 4), (7, 18), (5, 16), (4, 9), (5, 11), (3, 2), (1, 13), (2, 28), (7, 3), (3, 21), (3, 10), (6, 14),
  (3, 12), (6, 15), (5, 20), (7, 6), (5, 6), (7, 15), (8, 23), (4, 21), (5, 11), (13, 2), (2, 21), (1, 13),
  (3, 3), (2, 3), (7, 12), (2, 14), (3, 7), (6, 10), (4, 22), (3, 3), (15, 13), (9, 36), (6, 3), (3, 25),
  (6, 10), (8, 14), (6, 14), (6, 10), (1, 3), (14, 21), (3, 7), (7, 15)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked52 : replay 66809 block52 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound52 : Nat.nth Nat.Prime 6785 = 68161 ∧
    ∀ j < 128, 0 < a (6657 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound51.1 blockChecked52

private def block53 : List (ℕ × ℕ) := [
  (5, 15), (18, 3), (1, 15), (2, 5), (3, 14), (4, 22), (6, 28), (11, 35), (9, 14), (1, 15), (15, 6), (9, 9),
  (11, 24), (10, 9), (9, 6), (5, 6), (19, 6), (3, 5), (2, 5), (1, 29), (12, 16), (2, 17), (3, 13), (3, 5),
  (1, 25), (5, 2), (3, 12), (7, 7), (5, 11), (4, 14), (2, 20), (12, 2), (7, 7), (8, 2), (7, 25), (11, 5),
  (3, 15), (10, 25), (5, 20), (7, 10), (2, 7), (6, 13), (6, 26), (1, 8), (8, 3), (4, 6), (3, 3), (3, 35),
  (9, 25), (2, 5), (3, 9), (7, 7), (11, 8), (3, 30), (1, 4), (21, 25), (8, 5), (1, 31), (5, 4), (3, 2),
  (1, 4), (2, 2), (3, 34), (4, 7), (5, 5), (10, 4), (8, 15), (15, 2), (4, 15), (5, 6), (4, 11), (5, 15),
  (1, 25), (15, 6), (3, 21), (3, 13), (18, 21), (5, 5), (4, 14), (8, 2), (3, 11), (1, 5), (6, 3), (14, 6),
  (1, 28), (2, 17), (3, 8), (9, 21), (6, 5), (3, 9), (4, 22), (5, 5), (1, 14), (2, 11), (25, 3), (2, 7),
  (10, 7), (2, 6), (15, 5), (4, 10), (2, 6), (3, 14), (6, 14), (1, 4), (12, 7), (2, 5), (4, 4), (9, 19),
  (3, 7), (2, 20), (3, 5), (4, 6), (5, 15), (1, 10), (2, 12), (1, 3), (20, 15), (9, 15), (18, 20), (15, 25),
  (15, 17), (4, 6), (8, 20), (7, 17), (3, 7), (6, 10), (14, 17), (1, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked53 : replay 68161 block53 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound53 : Nat.nth Nat.Prime 6913 = 69739 ∧
    ∀ j < 128, 0 < a (6785 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound52.1 blockChecked53

private def block54 : List (ℕ × ℕ) := [
  (11, 10), (1, 17), (2, 5), (6, 31), (15, 4), (6, 19), (3, 9), (1, 6), (2, 15), (7, 3), (5, 4), (1, 13),
  (9, 3), (11, 5), (6, 21), (9, 24), (1, 4), (5, 11), (9, 19), (16, 4), (3, 22), (2, 5), (1, 10), (3, 3),
  (5, 14), (10, 11), (6, 7), (5, 5), (3, 10), (6, 15), (10, 18), (6, 30), (3, 7), (2, 17), (1, 18), (8, 6),
  (1, 19), (8, 12), (3, 15), (7, 27), (2, 14), (1, 22), (8, 26), (1, 34), (3, 2), (8, 10), (3, 5), (4, 7),
  (2, 10), (4, 3), (11, 4), (9, 30), (4, 8), (6, 31), (2, 35), (4, 2), (3, 12), (12, 7), (11, 23), (3, 3),
  (1, 10), (6, 15), (15, 10), (3, 9), (5, 13), (6, 21), (3, 20), (1, 11), (11, 26), (3, 5), (1, 13), (6, 4),
  (3, 9), (11, 30), (4, 5), (6, 3), (11, 5), (1, 6), (5, 3), (3, 14), (9, 5), (6, 4), (1, 5), (3, 7),
  (6, 10), (9, 22), (3, 22), (2, 7), (10, 7), (11, 29), (4, 10), (6, 10), (12, 11), (8, 15), (7, 13), (5, 22),
  (15, 5), (9, 11), (1, 8), (3, 28), (2, 13), (7, 12), (5, 15), (1, 9), (6, 30), (5, 11), (6, 6), (3, 16),
  (1, 4), (8, 2), (6, 8), (1, 21), (3, 33), (6, 15), (5, 21), (1, 11), (5, 7), (3, 5), (1, 19), (6, 2),
  (6, 33), (8, 18), (10, 9), (5, 5), (6, 2), (4, 19), (15, 15), (5, 14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked54 : replay 69739 block54 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound54 : Nat.nth Nat.Prime 7041 = 71129 ∧
    ∀ j < 128, 0 < a (6913 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound53.1 blockChecked54

private def block55 : List (ℕ × ℕ) := [
  (7, 23), (2, 20), (3, 27), (4, 6), (3, 5), (2, 21), (10, 4), (9, 33), (12, 15), (2, 7), (6, 19), (4, 22),
  (2, 26), (1, 10), (12, 25), (3, 5), (12, 19), (5, 12), (1, 6), (2, 7), (3, 3), (1, 10), (3, 3), (3, 7),
  (3, 4), (2, 6), (12, 2), (1, 24), (5, 30), (6, 20), (1, 11), (3, 4), (5, 8), (4, 2), (3, 33), (5, 3),
  (9, 11), (1, 18), (3, 9), (2, 2), (10, 14), (12, 10), (5, 5), (6, 14), (1, 7), (6, 15), (3, 15), (12, 23),
  (2, 7), (18, 3), (7, 2), (8, 5), (4, 5), (11, 5), (3, 5), (4, 4), (2, 5), (1, 13), (3, 11), (11, 5),
  (10, 19), (8, 20), (6, 26), (9, 8), (1, 13), (6, 22), (8, 3), (3, 23), (3, 11), (6, 2), (3, 5), (6, 9),
  (1, 6), (3, 3), (6, 9), (5, 14), (4, 2), (8, 8), (4, 21), (3, 3), (8, 17), (4, 11), (6, 30), (2, 2),
  (3, 11), (3, 21), (10, 24), (6, 19), (6, 33), (2, 18), (3, 7), (10, 12), (2, 12), (6, 5), (1, 6), (5, 15),
  (1, 10), (3, 10), (15, 6), (11, 5), (3, 4), (1, 4), (2, 23), (19, 7), (5, 6), (1, 7), (2, 12), (1, 3),
  (11, 11), (1, 10), (8, 26), (1, 10), (3, 6), (5, 5), (10, 7), (3, 10), (12, 2), (2, 6), (6, 7), (7, 4),
  (6, 13), (2, 17), (19, 4), (5, 14), (15, 14), (3, 2), (1, 33), (6, 15)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked55 : replay 71129 block55 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound55 : Nat.nth Nat.Prime 7169 = 72481 ∧
    ∀ j < 128, 0 < a (7041 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound54.1 blockChecked55

private def block56 : List (ℕ × ℕ) := [
  (6, 8), (2, 7), (3, 13), (15, 11), (7, 7), (2, 17), (4, 18), (9, 22), (18, 23), (2, 7), (3, 28), (10, 10),
  (2, 3), (1, 10), (6, 7), (5, 14), (1, 28), (3, 4), (5, 29), (6, 6), (3, 15), (6, 3), (4, 5), (3, 3),
  (3, 30), (12, 7), (2, 2), (15, 4), (10, 4), (3, 3), (18, 9), (5, 23), (1, 25), (6, 6), (3, 15), (2, 7),
  (4, 22), (3, 10), (2, 20), (6, 4), (4, 21), (3, 18), (6, 16), (2, 2), (3, 29), (7, 4), (2, 3), (10, 7),
  (6, 11), (2, 3), (3, 9), (9, 20), (1, 4), (2, 18), (9, 21), (1, 13), (8, 6), (6, 25), (15, 4), (3, 5),
  (3, 5), (4, 19), (20, 17), (4, 26), (24, 10), (3, 16), (8, 33), (9, 17), (7, 20), (6, 13), (3, 5), (9, 9),
  (2, 11), (10, 15), (5, 2), (1, 13), (3, 9), (5, 6), (4, 20), (15, 7), (2, 11), (6, 3), (10, 3), (3, 3),
  (6, 21), (3, 15), (3, 25), (17, 2), (3, 21), (3, 5), (9, 5), (3, 7), (4, 21), (5, 5), (6, 2), (3, 26),
  (4, 10), (5, 2), (1, 19), (2, 12), (12, 14), (3, 16), (4, 5), (11, 6), (3, 11), (1, 9), (6, 4), (3, 21),
  (5, 31), (6, 6), (3, 9), (12, 21), (3, 8), (7, 22), (6, 8), (18, 5), (2, 3), (12, 5), (1, 6), (5, 29),
  (4, 15), (5, 12), (3, 26), (7, 13), (5, 2), (16, 29), (2, 14), (4, 7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked56 : replay 72481 block56 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound56 : Nat.nth Nat.Prime 7297 = 73951 ∧
    ∀ j < 128, 0 < a (7169 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound55.1 blockChecked56

private def block57 : List (ℕ × ℕ) := [
  (5, 6), (6, 5), (13, 16), (9, 3), (2, 5), (3, 3), (10, 10), (2, 6), (10, 2), (3, 10), (8, 6), (3, 5),
  (1, 11), (15, 15), (6, 7), (3, 20), (5, 8), (1, 16), (3, 2), (5, 8), (6, 15), (4, 4), (2, 11), (1, 3),
  (3, 9), (5, 5), (6, 14), (13, 22), (11, 15), (4, 27), (3, 8), (2, 7), (7, 20), (3, 5), (3, 7), (15, 4),
  (2, 2), (3, 2), (7, 30), (2, 10), (1, 10), (14, 15), (1, 9), (3, 14), (11, 7), (4, 16), (2, 15), (9, 11),
  (9, 9), (9, 4), (1, 28), (6, 21), (3, 12), (2, 30), (10, 15), (5, 19), (3, 22), (3, 15), (7, 7), (5, 18),
  (6, 15), (1, 15), (6, 6), (15, 7), (17, 2), (6, 20), (4, 17), (3, 3), (2, 5), (1, 4), (5, 5), (1, 6),
  (8, 14), (6, 6), (1, 15), (5, 11), (4, 13), (9, 31), (12, 12), (3, 5), (2, 9), (6, 17), (7, 2), (2, 6),
  (4, 14), (2, 3), (7, 22), (2, 6), (3, 5), (3, 24), (10, 7), (3, 11), (2, 5), (4, 24), (9, 3), (26, 17),
  (1, 22), (2, 19), (6, 3), (4, 11), (2, 10), (19, 4), (2, 8), (13, 20), (12, 13), (8, 21), (6, 21), (3, 3),
  (1, 3), (6, 21), (6, 2), (8, 15), (1, 19), (3, 2), (3, 26), (2, 4), (6, 5), (7, 10), (8, 14), (4, 2),
  (6, 4), (9, 12), (8, 3), (3, 23), (4, 15), (5, 8), (3, 19), (7, 12)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked57 : replay 73951 block57 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound57 : Nat.nth Nat.Prime 7425 = 75367 ∧
    ∀ j < 128, 0 < a (7297 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound56.1 blockChecked57

private def block58 : List (ℕ × ℕ) := [
  (5, 7), (6, 5), (1, 22), (5, 30), (1, 13), (2, 5), (12, 26), (3, 19), (21, 5), (12, 5), (4, 14), (5, 5),
  (3, 2), (3, 11), (3, 15), (1, 24), (6, 13), (2, 3), (7, 20), (3, 7), (3, 18), (14, 20), (3, 3), (1, 5),
  (5, 11), (6, 2), (6, 11), (3, 21), (10, 21), (2, 6), (3, 20), (7, 6), (2, 30), (1, 23), (6, 7), (5, 6),
  (6, 5), (12, 2), (3, 8), (4, 17), (3, 25), (3, 3), (2, 7), (12, 6), (6, 10), (10, 27), (8, 15), (7, 10),
  (15, 7), (9, 9), (3, 15), (2, 5), (13, 10), (6, 10), (2, 6), (3, 9), (1, 20), (3, 22), (2, 29), (1, 4),
  (14, 21), (4, 20), (20, 14), (1, 14), (5, 11), (4, 10), (2, 3), (10, 5), (3, 9), (9, 7), (5, 2), (1, 3),
  (2, 8), (22, 13), (3, 2), (9, 11), (6, 21), (3, 4), (2, 23), (3, 15), (1, 9), (11, 17), (3, 10), (7, 7),
  (15, 7), (5, 8), (12, 12), (1, 6), (5, 9), (4, 3), (8, 5), (9, 15), (1, 3), (9, 15), (11, 13), (4, 10),
  (5, 2), (3, 4), (3, 27), (7, 5), (2, 6), (4, 9), (9, 13), (2, 21), (1, 4), (9, 17), (9, 4), (9, 12),
  (3, 10), (2, 3), (12, 2), (9, 3), (1, 4), (8, 17), (3, 2), (3, 14), (9, 27), (10, 4), (8, 22), (10, 11),
  (2, 2), (7, 24), (3, 15), (2, 32), (10, 4), (9, 21), (5, 11), (1, 6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked58 : replay 75367 block58 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound58 : Nat.nth Nat.Prime 7553 = 76831 ∧
    ∀ j < 128, 0 < a (7425 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound57.1 blockChecked58

private def block59 : List (ℕ × ℕ) := [
  (3, 7), (5, 12), (12, 2), (1, 13), (5, 2), (12, 12), (3, 12), (3, 11), (12, 20), (3, 19), (6, 17), (1, 15),
  (14, 32), (6, 3), (7, 22), (3, 28), (3, 10), (6, 31), (3, 12), (11, 5), (6, 21), (6, 15), (4, 21), (18, 5),
  (2, 20), (6, 20), (7, 13), (2, 17), (10, 21), (5, 19), (6, 3), (12, 5), (1, 15), (2, 27), (3, 14), (6, 21),
  (1, 4), (2, 25), (1, 10), (5, 14), (6, 5), (13, 3), (3, 3), (8, 15), (4, 7), (2, 21), (4, 10), (5, 20),
  (4, 14), (3, 21), (17, 10), (1, 13), (6, 30), (8, 20), (12, 30), (3, 8), (1, 10), (5, 3), (1, 10), (9, 4),
  (2, 23), (4, 7), (3, 13), (8, 13), (3, 5), (1, 6), (3, 11), (3, 3), (3, 15), (2, 3), (7, 7), (2, 15),
  (10, 6), (3, 25), (2, 5), (10, 5), (3, 13), (6, 21), (11, 16), (3, 12), (1, 14), (5, 9), (6, 20), (1, 22),
  (3, 4), (2, 3), (4, 17), (6, 3), (2, 5), (7, 7), (6, 6), (5, 20), (7, 22), (2, 9), (6, 21), (13, 3),
  (5, 23), (7, 2), (2, 2), (13, 28), (3, 3), (15, 5), (2, 2), (9, 6), (9, 10), (4, 7), (3, 3), (8, 20),
  (4, 7), (5, 7), (7, 17), (5, 7), (4, 16), (5, 9), (10, 11), (11, 16), (10, 5), (8, 14), (1, 19), (9, 22),
  (3, 7), (2, 7), (3, 17), (3, 9), (6, 11), (1, 3), (5, 5), (13, 11)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked59 : replay 76831 block59 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound59 : Nat.nth Nat.Prime 7681 = 78229 ∧
    ∀ j < 128, 0 < a (7553 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound58.1 blockChecked59

private def block60 : List (ℕ × ℕ) := [
  (2, 10), (4, 7), (9, 13), (9, 10), (3, 8), (9, 7), (3, 8), (2, 2), (3, 15), (12, 2), (3, 5), (10, 7),
  (17, 14), (13, 9), (5, 7), (1, 9), (14, 11), (6, 23), (4, 17), (5, 20), (6, 4), (1, 21), (3, 12), (11, 20),
  (1, 7), (6, 2), (8, 29), (1, 7), (3, 3), (3, 15), (5, 20), (7, 22), (8, 6), (10, 15), (3, 4), (2, 3),
  (19, 6), (3, 7), (5, 2), (3, 5), (4, 5), (8, 12), (21, 5), (1, 10), (3, 7), (2, 11), (3, 5), (3, 11),
  (3, 9), (7, 3), (8, 21), (7, 21), (2, 7), (10, 7), (5, 3), (1, 9), (2, 23), (4, 4), (9, 15), (5, 3),
  (6, 6), (18, 2), (1, 15), (5, 20), (21, 15), (4, 10), (2, 20), (10, 15), (12, 7), (8, 15), (4, 30), (11, 21),
  (3, 5), (4, 12), (2, 9), (1, 5), (3, 19), (11, 11), (3, 9), (3, 3), (4, 21), (14, 9), (1, 7), (5, 5),
  (9, 14), (7, 25), (3, 18), (2, 2), (9, 14), (4, 10), (5, 14), (7, 13), (2, 17), (6, 23), (4, 12), (5, 2),
  (6, 25), (7, 3), (2, 2), (1, 5), (6, 10), (6, 3), (2, 7), (3, 2), (9, 21), (15, 17), (6, 3), (19, 11),
  (3, 19), (6, 15), (5, 15), (1, 27), (9, 6), (5, 3), (6, 11), (4, 6), (2, 2), (4, 11), (3, 9), (2, 11),
  (1, 22), (12, 18), (6, 10), (9, 13), (2, 21), (1, 7), (2, 7), (1, 4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked60 : replay 78229 block60 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound60 : Nat.nth Nat.Prime 7809 = 79699 ∧
    ∀ j < 128, 0 < a (7681 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound59.1 blockChecked60

private def block61 : List (ℕ × ℕ) := [
  (29, 3), (6, 4), (4, 12), (12, 10), (5, 6), (1, 6), (2, 2), (3, 3), (3, 15), (6, 14), (1, 10), (2, 12),
  (7, 5), (3, 18), (3, 3), (8, 4), (6, 6), (1, 5), (2, 2), (16, 13), (2, 6), (12, 14), (3, 22), (3, 20),
  (4, 5), (5, 17), (1, 10), (11, 6), (9, 3), (6, 26), (10, 4), (3, 4), (15, 7), (2, 21), (15, 5), (3, 5),
  (1, 9), (2, 30), (7, 10), (3, 2), (2, 7), (7, 10), (8, 15), (1, 4), (6, 9), (5, 25), (1, 13), (3, 4),
  (6, 14), (6, 18), (5, 3), (3, 3), (4, 7), (11, 14), (4, 3), (6, 4), (6, 10), (3, 12), (8, 7), (3, 10),
  (9, 17), (10, 22), (11, 19), (9, 3), (1, 5), (11, 20), (1, 11), (8, 6), (1, 12), (11, 4), (7, 4), (5, 2),
  (10, 7), (5, 6), (16, 19), (2, 5), (4, 4), (5, 7), (3, 14), (1, 19), (11, 4), (3, 5), (6, 15), (1, 6),
  (3, 9), (2, 26), (1, 15), (2, 7), (7, 21), (6, 16), (12, 13), (5, 17), (1, 19), (6, 6), (8, 5), (1, 6),
  (2, 10), (3, 9), (7, 10), (3, 14), (5, 15), (6, 6), (1, 11), (8, 9), (7, 13), (17, 11), (6, 11), (1, 5),
  (3, 12), (3, 7), (3, 9), (2, 20), (10, 13), (5, 8), (13, 6), (6, 16), (6, 3), (2, 20), (1, 10), (2, 5),
  (4, 2), (5, 2), (1, 6), (2, 5), (1, 10), (11, 6), (3, 22), (3, 15)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked61 : replay 79699 block61 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound61 : Nat.nth Nat.Prime 7937 = 81083 ∧
    ∀ j < 128, 0 < a (7809 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound60.1 blockChecked61

private def block62 : List (ℕ × ℕ) := [
  (7, 7), (2, 11), (9, 8), (6, 11), (13, 15), (3, 13), (5, 8), (4, 6), (8, 2), (1, 19), (2, 5), (10, 13),
  (5, 8), (3, 26), (21, 5), (1, 26), (5, 3), (3, 20), (4, 28), (12, 5), (6, 3), (3, 23), (2, 8), (3, 14),
  (6, 26), (1, 28), (14, 5), (4, 3), (6, 19), (9, 19), (9, 13), (3, 3), (23, 15), (4, 22), (5, 12), (3, 14),
  (7, 19), (2, 26), (1, 10), (3, 10), (2, 5), (3, 5), (21, 6), (4, 10), (5, 8), (4, 10), (5, 5), (1, 4),
  (9, 5), (2, 21), (3, 21), (6, 23), (6, 14), (1, 6), (2, 2), (10, 7), (5, 19), (6, 19), (6, 15), (4, 16),
  (2, 13), (13, 19), (9, 13), (11, 9), (4, 12), (3, 13), (8, 14), (7, 13), (8, 14), (1, 15), (9, 4), (5, 6),
  (1, 19), (3, 2), (3, 3), (5, 3), (7, 12), (2, 5), (1, 3), (15, 18), (2, 2), (1, 14), (2, 30), (4, 30),
  (5, 15), (3, 2), (1, 13), (6, 9), (8, 20), (3, 5), (28, 5), (5, 29), (1, 10), (6, 5), (5, 11), (4, 21),
  (6, 2), (3, 16), (2, 7), (7, 4), (5, 3), (1, 19), (2, 20), (4, 6), (3, 7), (2, 11), (10, 6), (3, 7),
  (6, 10), (11, 21), (3, 12), (16, 19), (5, 5), (1, 16), (5, 15), (6, 23), (7, 6), (3, 7), (14, 2), (18, 2),
  (3, 3), (3, 23), (1, 7), (6, 7), (2, 13), (3, 8), (3, 21), (4, 11)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked62 : replay 81083 block62 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound62 : Nat.nth Nat.Prime 8065 = 82507 ∧
    ∀ j < 128, 0 < a (7937 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound61.1 blockChecked62

private def block63 : List (ℕ × ℕ) := [
  (11, 6), (1, 20), (9, 8), (5, 8), (1, 14), (3, 3), (2, 5), (10, 6), (5, 6), (4, 9), (2, 20), (3, 20),
  (7, 5), (9, 16), (3, 28), (21, 3), (11, 14), (1, 25), (2, 29), (1, 24), (14, 2), (1, 13), (2, 17), (9, 11),
  (3, 13), (3, 3), (3, 24), (6, 5), (1, 3), (12, 14), (5, 7), (18, 22), (3, 14), (1, 16), (6, 8), (5, 12),
  (13, 24), (12, 7), (9, 21), (8, 22), (3, 5), (3, 14), (7, 10), (12, 19), (6, 4), (2, 15), (4, 20), (3, 7),
  (6, 21), (2, 6), (4, 9), (8, 23), (10, 5), (20, 5), (13, 2), (2, 5), (6, 15), (1, 7), (3, 7), (2, 15),
  (1, 20), (5, 6), (7, 18), (5, 15), (1, 10), (2, 3), (13, 20), (6, 5), (14, 4), (1, 7), (8, 5), (13, 11),
  (3, 14), (5, 8), (1, 21), (3, 17), (5, 12), (3, 2), (4, 19), (3, 2), (3, 22), (3, 13), (5, 5), (6, 5),
  (3, 10), (10, 22), (20, 14), (10, 14), (2, 2), (1, 18), (8, 23), (6, 11), (3, 2), (6, 4), (4, 22), (2, 6),
  (9, 4), (1, 5), (6, 24), (5, 13), (13, 13), (6, 6), (8, 3), (1, 4), (9, 7), (12, 19), (6, 2), (2, 5),
  (7, 11), (11, 2), (10, 13), (5, 2), (7, 2), (6, 13), (2, 3), (9, 15), (6, 8), (4, 6), (5, 26), (6, 3),
  (3, 9), (15, 14), (7, 3), (2, 2), (12, 4), (3, 8), (15, 15), (3, 11)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked63 : replay 82507 block63 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound63 : Nat.nth Nat.Prime 8193 = 84053 ∧
    ∀ j < 128, 0 < a (8065 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound62.1 blockChecked63

private def block64 : List (ℕ × ℕ) := [
  (3, 14), (1, 11), (3, 25), (11, 5), (16, 22), (3, 8), (2, 25), (3, 4), (3, 5), (10, 13), (8, 11), (1, 6),
  (5, 6), (4, 3), (6, 6), (5, 5), (1, 15), (3, 13), (5, 13), (4, 2), (8, 2), (18, 5), (4, 4), (3, 27),
  (2, 2), (1, 4), (14, 5), (1, 14), (14, 23), (6, 18), (1, 10), (5, 21), (3, 16), (7, 4), (5, 6), (3, 17),
  (3, 8), (3, 15), (4, 28), (3, 3), (2, 5), (7, 7), (9, 9), (2, 12), (3, 8), (6, 5), (1, 13), (5, 27),
  (9, 11), (4, 9), (15, 4), (20, 3), (1, 7), (9, 4), (2, 3), (3, 3), (7, 5), (9, 5), (3, 5), (2, 6),
  (6, 6), (3, 11), (6, 29), (3, 2), (7, 7), (5, 5), (13, 13), (3, 15), (8, 10), (1, 7), (8, 12), (15, 5),
  (1, 5), (5, 15), (1, 5), (21, 3), (3, 13), (14, 2), (7, 6), (3, 7), (5, 2), (1, 15), (6, 6), (9, 10),
  (6, 9), (3, 7), (5, 12), (6, 14), (6, 6), (10, 10), (3, 17), (2, 14), (1, 8), (5, 25), (3, 23), (6, 6),
  (6, 15), (7, 7), (6, 19), (17, 10), (3, 3), (1, 4), (6, 10), (5, 25), (3, 14), (4, 5), (3, 2), (2, 8),
  (6, 6), (19, 7), (3, 8), (5, 6), (9, 5), (1, 23), (14, 12), (1, 15), (3, 4), (6, 2), (15, 19), (8, 2),
  (1, 15), (5, 13), (4, 13), (2, 2), (1, 7), (8, 6), (9, 17), (13, 15)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked64 : replay 84053 block64 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound64 : Nat.nth Nat.Prime 8321 = 85513 ∧
    ∀ j < 128, 0 < a (8193 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound63.1 blockChecked64

private def block65 : List (ℕ × ℕ) := [
  (2, 7), (3, 2), (4, 12), (9, 24), (11, 14), (3, 3), (10, 15), (2, 21), (3, 17), (6, 6), (1, 6), (3, 3),
  (6, 14), (2, 8), (9, 15), (3, 10), (1, 24), (11, 21), (6, 2), (4, 10), (3, 22), (8, 11), (9, 5), (15, 11),
  (6, 3), (12, 4), (1, 4), (5, 9), (1, 4), (3, 3), (3, 16), (2, 7), (3, 5), (18, 11), (7, 13), (3, 5),
  (11, 5), (1, 3), (29, 5), (4, 5), (6, 7), (3, 4), (5, 7), (1, 9), (20, 26), (4, 4), (3, 13), (14, 4),
  (1, 6), (2, 4), (7, 2), (3, 8), (3, 2), (9, 20), (5, 14), (4, 9), (2, 18), (7, 12), (2, 5), (4, 4),
  (15, 4), (2, 3), (3, 8), (4, 3), (3, 21), (3, 11), (9, 12), (2, 7), (1, 3), (2, 7), (7, 6), (6, 16),
  (9, 21), (5, 5), (1, 15), (2, 15), (6, 3), (1, 5), (5, 5), (4, 9), (5, 4), (7, 8), (5, 26), (9, 6),
  (6, 23), (4, 27), (3, 7), (5, 20), (7, 6), (5, 2), (4, 13), (11, 5), (1, 10), (3, 4), (11, 7), (6, 8),
  (3, 9), (4, 6), (6, 8), (14, 9), (1, 4), (24, 3), (6, 5), (2, 6), (9, 14), (4, 10), (5, 6), (7, 7),
  (5, 8), (7, 13), (2, 2), (6, 8), (15, 21), (12, 2), (3, 5), (4, 21), (3, 12), (2, 20), (4, 9), (27, 13),
  (2, 5), (1, 19), (5, 14), (6, 11), (4, 4), (5, 8), (6, 24), (6, 7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked65 : replay 85513 block65 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound65 : Nat.nth Nat.Prime 8449 = 86993 ∧
    ∀ j < 128, 0 < a (8321 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound64.1 blockChecked65

private def block66 : List (ℕ × ℕ) := [
  (9, 2), (1, 3), (12, 2), (2, 17), (4, 4), (11, 6), (6, 3), (10, 3), (2, 20), (6, 4), (1, 9), (6, 9),
  (8, 11), (1, 6), (14, 15), (1, 5), (3, 9), (12, 25), (5, 15), (1, 13), (14, 5), (1, 25), (2, 27), (10, 7),
  (2, 26), (6, 26), (3, 8), (7, 22), (2, 2), (3, 5), (7, 28), (11, 3), (12, 2), (10, 22), (2, 5), (7, 21),
  (3, 2), (3, 13), (5, 5), (15, 3), (4, 7), (5, 19), (9, 15), (1, 17), (3, 3), (3, 7), (8, 9), (1, 27),
  (3, 12), (3, 3), (2, 24), (1, 10), (12, 13), (2, 7), (1, 25), (12, 7), (5, 5), (3, 14), (1, 5), (5, 14),
  (1, 10), (3, 9), (11, 17), (4, 9), (2, 5), (4, 21), (3, 12), (2, 12), (9, 20), (1, 4), (9, 3), (2, 6),
  (4, 10), (8, 13), (13, 7), (2, 14), (3, 3), (4, 10), (11, 18), (10, 22), (8, 6), (4, 13), (2, 2), (3, 14),
  (12, 15), (3, 16), (7, 2), (6, 3), (8, 14), (1, 7), (6, 3), (2, 8), (7, 11), (5, 5), (1, 6), (2, 17),
  (6, 11), (9, 15), (16, 14), (5, 5), (7, 5), (12, 3), (6, 13), (20, 4), (4, 7), (17, 20), (6, 13), (7, 8),
  (2, 6), (9, 3), (1, 6), (14, 5), (6, 2), (10, 7), (3, 15), (5, 9), (1, 6), (20, 3), (9, 12), (7, 4),
  (6, 10), (2, 3), (18, 5), (3, 19), (1, 4), (11, 2), (3, 8), (7, 7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked66 : replay 86993 block66 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound66 : Nat.nth Nat.Prime 8577 = 88513 ∧
    ∀ j < 128, 0 < a (8449 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound65.1 blockChecked66

private def block67 : List (ℕ × ℕ) := [
  (5, 3), (12, 2), (21, 11), (1, 10), (8, 17), (1, 10), (17, 3), (4, 22), (3, 10), (2, 5), (1, 9), (2, 8),
  (7, 21), (20, 7), (4, 9), (6, 7), (3, 22), (12, 2), (9, 15), (2, 5), (3, 11), (1, 6), (3, 27), (2, 16),
  (1, 13), (2, 26), (1, 10), (12, 3), (5, 15), (4, 19), (3, 9), (3, 5), (5, 2), (7, 2), (3, 10), (8, 21),
  (9, 13), (7, 6), (9, 13), (12, 3), (2, 10), (3, 12), (3, 5), (4, 7), (2, 10), (10, 15), (5, 21), (3, 5),
  (6, 5), (1, 12), (6, 8), (2, 20), (7, 22), (3, 6), (3, 17), (3, 10), (2, 20), (7, 4), (8, 5), (18, 14),
  (7, 3), (3, 10), (2, 5), (7, 7), (2, 17), (3, 15), (12, 9), (4, 19), (2, 15), (10, 18), (5, 8), (7, 7),
  (6, 6), (17, 8), (4, 9), (5, 26), (3, 3), (3, 3), (3, 9), (7, 21), (2, 2), (7, 10), (6, 22), (3, 5),
  (5, 6), (9, 14), (7, 10), (5, 11), (6, 5), (3, 14), (1, 7), (3, 2), (3, 7), (14, 2), (1, 5), (2, 9),
  (12, 21), (3, 7), (1, 16), (2, 5), (4, 4), (8, 5), (3, 5), (10, 25), (2, 18), (1, 3), (5, 11), (1, 17),
  (5, 6), (4, 19), (32, 12), (3, 6), (4, 22), (6, 4), (2, 3), (7, 3), (6, 13), (5, 23), (1, 11), (6, 7),
  (3, 5), (5, 11), (9, 5), (12, 11), (3, 15), (1, 4), (5, 14), (4, 9)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked67 : replay 88513 block67 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound67 : Nat.nth Nat.Prime 8705 = 89917 ∧
    ∀ j < 128, 0 < a (8577 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound66.1 blockChecked67

private def block68 : List (ℕ × ℕ) := [
  (3, 15), (8, 5), (10, 10), (2, 6), (7, 19), (3, 8), (3, 9), (6, 2), (3, 5), (2, 26), (3, 18), (1, 6),
  (2, 2), (4, 7), (11, 6), (3, 11), (4, 22), (2, 6), (1, 13), (8, 5), (9, 7), (7, 5), (3, 7), (11, 14),
  (7, 4), (5, 5), (7, 2), (2, 2), (3, 2), (1, 4), (2, 8), (7, 7), (5, 22), (6, 8), (4, 25), (8, 22),
  (4, 2), (5, 27), (4, 3), (12, 3), (20, 11), (3, 5), (6, 11), (1, 8), (3, 3), (9, 5), (2, 12), (1, 13),
  (2, 2), (15, 2), (1, 11), (15, 19), (2, 8), (4, 21), (9, 3), (6, 5), (6, 13), (2, 3), (1, 11), (2, 2),
  (7, 7), (18, 8), (8, 25), (9, 21), (1, 9), (6, 9), (5, 5), (3, 17), (6, 15), (9, 4), (1, 10), (9, 19),
  (3, 10), (3, 14), (11, 2), (9, 8), (19, 7), (3, 10), (5, 2), (9, 2), (1, 8), (5, 6), (4, 16), (3, 3),
  (8, 3), (12, 4), (7, 6), (3, 7), (2, 14), (3, 8), (7, 21), (8, 2), (12, 6), (3, 12), (6, 5), (4, 7),
  (6, 6), (5, 14), (7, 13), (23, 10), (1, 12), (8, 27), (1, 21), (11, 2), (3, 17), (1, 11), (5, 4), (1, 7),
  (5, 9), (1, 7), (3, 4), (2, 23), (10, 15), (5, 11), (3, 20), (15, 14), (4, 15), (3, 25), (3, 11), (2, 2),
  (15, 7), (4, 25), (3, 10), (3, 3), (3, 15), (11, 2), (18, 3), (1, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked68 : replay 89917 block68 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound68 : Nat.nth Nat.Prime 8833 = 91369 ∧
    ∀ j < 128, 0 < a (8705 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound67.1 blockChecked68

private def block69 : List (ℕ × ℕ) := [
  (2, 23), (4, 11), (3, 8), (3, 3), (2, 7), (7, 22), (6, 10), (5, 23), (10, 5), (2, 7), (1, 5), (2, 13),
  (15, 3), (3, 14), (7, 2), (8, 5), (6, 10), (15, 11), (1, 3), (2, 2), (3, 15), (4, 17), (15, 6), (5, 21),
  (4, 9), (17, 21), (9, 6), (6, 7), (4, 4), (11, 26), (10, 2), (2, 17), (7, 4), (5, 6), (10, 16), (3, 2),
  (2, 6), (1, 22), (5, 6), (7, 3), (2, 5), (13, 4), (3, 5), (18, 4), (6, 19), (9, 5), (2, 5), (4, 6),
  (3, 7), (2, 2), (3, 14), (1, 10), (14, 10), (3, 2), (3, 11), (12, 25), (4, 5), (5, 5), (13, 22), (3, 13),
  (12, 15), (2, 5), (4, 5), (12, 10), (5, 6), (10, 13), (2, 8), (1, 5), (5, 6), (7, 11), (8, 25), (1, 7),
  (3, 3), (3, 7), (2, 15), (3, 13), (4, 6), (9, 9), (14, 14), (7, 9), (3, 5), (8, 6), (7, 10), (3, 3),
  (2, 2), (3, 14), (3, 8), (4, 22), (2, 17), (1, 5), (2, 17), (6, 5), (1, 22), (6, 13), (3, 4), (6, 9),
  (14, 5), (1, 6), (3, 25), (6, 6), (5, 14), (7, 5), (2, 23), (22, 15), (3, 7), (5, 2), (1, 4), (6, 7),
  (6, 6), (15, 25), (2, 10), (6, 24), (1, 11), (3, 2), (5, 12), (6, 3), (1, 11), (5, 22), (1, 3), (5, 3),
  (3, 6), (4, 10), (5, 3), (3, 8), (7, 22), (8, 5), (4, 2), (3, 7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked69 : replay 91369 block69 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound69 : Nat.nth Nat.Prime 8961 = 92767 ∧
    ∀ j < 128, 0 < a (8833 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound68.1 blockChecked69

private def block70 : List (ℕ × ℕ) := [
  (6, 15), (5, 4), (1, 20), (5, 7), (4, 6), (6, 22), (5, 17), (9, 20), (4, 9), (2, 20), (1, 3), (2, 5),
  (13, 3), (3, 14), (11, 11), (3, 10), (7, 6), (5, 11), (3, 20), (1, 13), (14, 2), (3, 8), (4, 11), (23, 5),
  (3, 2), (3, 5), (9, 6), (3, 2), (3, 14), (4, 2), (3, 10), (5, 20), (9, 5), (1, 14), (3, 13), (6, 16),
  (9, 4), (5, 8), (4, 7), (6, 15), (15, 3), (5, 3), (1, 5), (5, 26), (1, 6), (2, 12), (3, 8), (9, 20),
  (1, 18), (2, 8), (10, 4), (6, 3), (2, 15), (3, 14), (4, 7), (17, 6), (3, 11), (3, 2), (12, 7), (6, 14),
  (4, 4), (18, 15), (8, 11), (1, 21), (3, 10), (2, 5), (1, 22), (2, 15), (3, 2), (10, 3), (3, 8), (12, 13),
  (2, 2), (1, 25), (2, 2), (9, 14), (10, 19), (3, 22), (11, 5), (4, 13), (23, 8), (9, 14), (1, 5), (8, 15),
  (10, 16), (11, 5), (1, 12), (12, 3), (11, 3), (1, 5), (8, 2), (12, 21), (10, 7), (8, 5), (1, 15), (2, 9),
  (4, 16), (5, 11), (1, 14), (5, 11), (7, 2), (2, 7), (4, 16), (9, 12), (2, 10), (4, 4), (2, 11), (7, 22),
  (5, 2), (1, 19), (12, 23), (8, 11), (4, 7), (3, 13), (8, 20), (10, 5), (5, 15), (1, 10), (3, 22), (2, 16),
  (15, 5), (1, 7), (8, 6), (16, 6), (3, 10), (6, 8), (5, 3), (12, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked70 : replay 92767 block70 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound70 : Nat.nth Nat.Prime 9089 = 94253 ∧
    ∀ j < 128, 0 < a (8961 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound69.1 blockChecked70

private def block71 : List (ℕ × ℕ) := [
  (4, 2), (6, 7), (9, 10), (8, 15), (1, 5), (6, 19), (3, 7), (2, 17), (6, 11), (3, 9), (1, 7), (14, 5),
  (9, 2), (1, 4), (11, 7), (3, 5), (3, 14), (3, 14), (1, 4), (3, 2), (8, 14), (7, 19), (3, 12), (15, 10),
  (8, 4), (1, 25), (5, 21), (1, 8), (2, 5), (6, 3), (1, 11), (6, 10), (5, 3), (7, 9), (3, 19), (5, 2),
  (4, 10), (14, 9), (1, 6), (18, 4), (3, 5), (8, 4), (7, 13), (2, 3), (10, 2), (12, 7), (3, 20), (2, 21),
  (4, 6), (2, 6), (9, 2), (4, 10), (2, 8), (7, 4), (2, 11), (3, 5), (1, 20), (12, 13), (8, 3), (7, 3),
  (2, 8), (13, 23), (8, 3), (1, 12), (5, 6), (16, 2), (3, 3), (2, 20), (3, 15), (6, 5), (3, 2), (18, 20),
  (4, 4), (6, 6), (2, 23), (1, 15), (2, 11), (4, 21), (3, 5), (2, 9), (10, 17), (6, 4), (5, 3), (12, 7),
  (6, 3), (1, 19), (6, 13), (5, 3), (3, 11), (6, 19), (1, 4), (3, 14), (9, 15), (2, 6), (3, 7), (3, 2),
  (3, 9), (4, 10), (12, 7), (3, 12), (5, 17), (6, 20), (15, 19), (7, 2), (5, 6), (4, 5), (6, 2), (3, 16),
  (5, 15), (6, 17), (1, 22), (9, 7), (3, 7), (2, 12), (4, 13), (2, 8), (12, 5), (10, 22), (2, 10), (4, 3),
  (5, 5), (6, 4), (4, 5), (6, 10), (8, 21), (3, 5), (7, 7), (2, 6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked71 : replay 94253 block71 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound71 : Nat.nth Nat.Prime 9217 = 95621 ∧
    ∀ j < 128, 0 < a (9089 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound70.1 blockChecked71

private def block72 : List (ℕ × ℕ) := [
  (4, 9), (2, 6), (9, 6), (25, 5), (3, 7), (3, 7), (2, 14), (3, 20), (4, 9), (3, 15), (5, 2), (13, 7),
  (5, 2), (3, 21), (1, 7), (5, 11), (1, 25), (5, 5), (3, 3), (19, 7), (6, 19), (2, 3), (4, 16), (5, 5),
  (10, 6), (3, 2), (3, 6), (3, 16), (9, 7), (5, 2), (1, 4), (6, 21), (8, 17), (1, 19), (6, 22), (6, 10),
  (2, 5), (13, 10), (5, 2), (3, 19), (10, 4), (9, 12), (20, 2), (6, 9), (4, 22), (5, 8), (6, 14), (1, 12),
  (9, 19), (6, 7), (5, 7), (1, 3), (5, 11), (13, 20), (2, 11), (3, 11), (6, 4), (4, 11), (2, 2), (15, 12),
  (3, 3), (1, 7), (3, 20), (8, 14), (12, 5), (12, 6), (9, 8), (6, 11), (6, 18), (4, 7), (3, 7), (2, 5),
  (4, 6), (5, 5), (4, 3), (3, 12), (2, 2), (10, 3), (5, 2), (13, 6), (2, 12), (12, 16), (3, 7), (1, 10),
  (6, 6), (21, 8), (9, 4), (3, 12), (2, 15), (13, 3), (3, 5), (14, 11), (3, 7), (1, 19), (5, 14), (4, 12),
  (3, 23), (3, 13), (5, 6), (4, 7), (5, 7), (1, 5), (11, 11), (1, 13), (2, 3), (10, 3), (2, 20), (3, 13),
  (18, 3), (7, 2), (2, 5), (10, 2), (11, 10), (3, 3), (7, 7), (3, 25), (5, 14), (4, 12), (2, 10), (1, 16),
  (2, 20), (7, 5), (9, 5), (17, 18), (4, 6), (11, 17), (7, 20), (5, 6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked72 : replay 95621 block72 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound72 : Nat.nth Nat.Prime 9345 = 97127 ∧
    ∀ j < 128, 0 < a (9217 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound71.1 blockChecked72

private def block73 : List (ℕ × ℕ) := [
  (12, 21), (3, 18), (1, 4), (5, 14), (1, 5), (3, 22), (5, 2), (13, 7), (9, 6), (5, 5), (9, 14), (12, 5),
  (9, 9), (1, 3), (12, 13), (20, 7), (1, 10), (2, 14), (3, 9), (1, 9), (3, 12), (5, 3), (13, 7), (3, 20),
  (6, 14), (6, 3), (3, 15), (2, 3), (18, 14), (1, 5), (5, 6), (6, 3), (12, 22), (1, 11), (2, 5), (4, 14),
  (5, 6), (3, 12), (1, 9), (2, 2), (12, 7), (1, 6), (2, 4), (18, 4), (1, 21), (11, 2), (7, 8), (12, 11),
  (9, 13), (21, 7), (3, 10), (5, 4), (1, 9), (12, 3), (8, 14), (6, 15), (1, 5), (2, 2), (1, 15), (5, 14),
  (1, 15), (5, 2), (4, 14), (2, 6), (18, 3), (4, 19), (2, 5), (6, 6), (9, 7), (3, 2), (3, 8), (7, 15),
  (11, 6), (1, 9), (3, 10), (12, 11), (3, 12), (5, 2), (12, 2), (10, 5), (11, 5), (3, 14), (7, 13), (18, 3),
  (14, 17), (3, 5), (4, 6), (3, 17), (12, 2), (3, 5), (6, 6), (14, 12), (1, 6), (9, 23), (2, 5), (1, 5),
  (2, 5), (10, 3), (11, 11), (4, 7), (5, 2), (1, 4), (9, 22), (2, 6), (4, 10), (5, 24), (7, 14), (5, 14),
  (3, 14), (4, 12), (3, 11), (3, 4), (6, 5), (8, 3), (6, 6), (7, 18), (5, 4), (9, 5), (1, 7), (5, 7),
  (12, 14), (12, 11), (3, 7), (6, 9), (1, 4), (11, 12), (3, 9), (10, 16)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked73 : replay 97127 block73 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound73 : Nat.nth Nat.Prime 9473 = 98689 ∧
    ∀ j < 128, 0 < a (9345 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound72.1 blockChecked73

private def block74 : List (ℕ × ℕ) := [
  (11, 2), (1, 4), (2, 12), (6, 5), (1, 6), (3, 6), (18, 7), (3, 9), (11, 10), (3, 15), (1, 19), (14, 18),
  (6, 14), (9, 10), (1, 10), (2, 5), (7, 19), (3, 5), (2, 12), (1, 4), (5, 3), (1, 22), (8, 3), (1, 6),
  (5, 5), (4, 7), (3, 8), (5, 15), (9, 12), (6, 3), (3, 8), (7, 5), (2, 2), (3, 3), (9, 5), (6, 15),
  (13, 4), (2, 8), (3, 13), (7, 18), (3, 16), (5, 9), (6, 6), (1, 3), (2, 3), (1, 4), (5, 9), (12, 11),
  (4, 4), (5, 5), (16, 7), (5, 2), (4, 6), (5, 5), (3, 4), (1, 6), (9, 17), (6, 14), (14, 15), (15, 5),
  (1, 13), (9, 3), (2, 11), (3, 8), (7, 7), (3, 14), (2, 4), (4, 13), (11, 2), (4, 6), (15, 6), (9, 7),
  (5, 5), (13, 18), (2, 6), (1, 3), (11, 21), (4, 18), (2, 3), (4, 10), (3, 7), (2, 14), (13, 2), (2, 22),
  (6, 3), (10, 12), (9, 7), (3, 8), (6, 24), (5, 21), (9, 2), (1, 4), (2, 13), (3, 14), (1, 7), (6, 7),
  (14, 5), (3, 17), (10, 13), (3, 3), (8, 5), (4, 10), (3, 7), (3, 15), (2, 5), (3, 14), (10, 16), (6, 2),
  (3, 2), (2, 6), (10, 5), (3, 2), (8, 5), (3, 5), (16, 21), (5, 9), (9, 6), (1, 14), (6, 8), (8, 8),
  (12, 8), (3, 15), (4, 3), (6, 4), (17, 3), (3, 13), (10, 10), (11, 9)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked74 : replay 98689 block74 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound74 : Nat.nth Nat.Prime 9601 = 100151 ∧
    ∀ j < 128, 0 < a (9473 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound73.1 blockChecked74

private def block75 : List (ℕ × ℕ) := [
  (1, 6), (8, 3), (7, 21), (3, 5), (2, 2), (7, 7), (3, 3), (12, 7), (15, 15), (2, 6), (4, 4), (6, 2),
  (3, 15), (8, 3), (10, 7), (5, 5), (7, 7), (2, 14), (1, 13), (8, 8), (6, 5), (1, 11), (5, 6), (4, 6),
  (3, 9), (15, 7), (6, 14), (5, 5), (7, 12), (5, 2), (4, 6), (5, 4), (3, 10), (1, 11), (2, 5), (7, 7),
  (5, 18), (1, 11), (5, 4), (16, 11), (9, 19), (2, 7), (4, 7), (14, 10), (10, 13), (2, 23), (10, 5), (3, 9),
  (2, 15), (15, 3), (4, 4), (3, 7), (11, 4), (9, 11), (6, 6), (1, 15), (5, 14), (6, 8), (3, 14), (9, 12),
  (3, 3), (27, 15), (3, 8), (7, 24), (2, 6), (3, 5), (3, 14), (7, 2), (12, 12), (3, 22), (6, 3), (5, 11),
  (6, 19), (3, 3), (12, 5), (6, 13), (9, 4), (4, 10), (9, 3), (2, 17), (1, 12), (2, 2), (1, 4), (11, 14),
  (4, 13), (5, 6), (1, 11), (6, 6), (5, 8), (7, 5), (3, 2), (2, 15), (1, 3), (6, 9), (23, 14), (3, 10),
  (3, 10), (1, 5), (3, 10), (3, 10), (15, 13), (5, 12), (4, 2), (3, 12), (6, 16), (2, 15), (7, 10), (3, 22),
  (8, 11), (6, 6), (4, 16), (5, 3), (10, 4), (9, 7), (5, 14), (3, 10), (3, 3), (6, 21), (1, 3), (5, 6),
  (7, 2), (2, 5), (1, 7), (2, 9), (12, 5), (6, 17), (4, 7), (9, 4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked75 : replay 100151 block75 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound75 : Nat.nth Nat.Prime 9729 = 101599 ∧
    ∀ j < 128, 0 < a (9601 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound74.1 blockChecked75

private def block76 : List (ℕ × ℕ) := [
  (2, 8), (4, 10), (8, 13), (7, 2), (6, 20), (5, 3), (9, 11), (6, 9), (4, 4), (9, 9), (2, 20), (7, 5),
  (2, 9), (3, 13), (1, 4), (11, 15), (9, 6), (4, 7), (5, 17), (13, 12), (2, 10), (1, 10), (12, 3), (3, 15),
  (2, 3), (3, 11), (6, 7), (13, 13), (2, 5), (4, 14), (5, 4), (9, 2), (3, 13), (7, 18), (5, 5), (6, 15),
  (1, 20), (6, 2), (3, 11), (2, 12), (4, 7), (6, 18), (8, 6), (1, 11), (5, 5), (3, 2), (1, 13), (11, 16),
  (1, 3), (2, 19), (7, 15), (9, 8), (5, 13), (6, 2), (10, 2), (5, 5), (3, 4), (1, 3), (2, 7), (7, 13),
  (6, 10), (2, 13), (4, 7), (5, 6), (1, 14), (3, 4), (17, 3), (3, 10), (1, 10), (8, 7), (6, 14), (4, 4),
  (11, 13), (4, 13), (15, 7), (5, 14), (1, 10), (12, 6), (2, 7), (7, 6), (5, 9), (10, 15), (8, 17), (1, 13),
  (2, 21), (10, 5), (5, 2), (3, 3), (4, 4), (2, 20), (4, 16), (2, 6), (12, 2), (3, 8), (7, 2), (2, 5),
  (16, 7), (2, 11), (3, 18), (7, 7), (3, 16), (2, 14), (1, 5), (11, 6), (30, 5), (1, 17), (3, 10), (12, 7),
  (2, 14), (7, 21), (9, 16), (6, 7), (9, 15), (6, 6), (3, 5), (2, 2), (15, 5), (1, 18), (8, 14), (1, 15),
  (11, 3), (7, 6), (8, 10), (9, 21), (3, 3), (18, 5), (3, 9), (9, 5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked76 : replay 101599 block76 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound76 : Nat.nth Nat.Prime 9857 = 103067 ∧
    ∀ j < 128, 0 < a (9729 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound75.1 blockChecked76

private def block77 : List (ℕ × ℕ) := [
  (1, 15), (5, 5), (4, 7), (2, 2), (1, 3), (3, 3), (12, 6), (9, 2), (15, 6), (3, 9), (3, 3), (17, 10),
  (7, 10), (3, 7), (26, 4), (1, 6), (8, 8), (6, 9), (7, 13), (8, 8), (4, 7), (15, 7), (2, 6), (1, 13),
  (3, 21), (5, 18), (6, 5), (1, 5), (14, 6), (3, 2), (7, 4), (6, 16), (14, 6), (9, 6), (10, 19), (2, 23),
  (4, 7), (3, 3), (3, 10), (2, 12), (3, 14), (4, 22), (11, 3), (3, 4), (12, 5), (4, 9), (3, 12), (6, 9),
  (6, 6), (3, 2), (6, 13), (2, 8), (10, 7), (23, 4), (9, 5), (7, 5), (5, 5), (1, 13), (12, 2), (2, 21),
  (1, 7), (12, 7), (11, 3), (7, 7), (5, 18), (3, 4), (16, 6), (6, 2), (2, 2), (1, 4), (5, 4), (1, 5),
  (5, 17), (1, 6), (2, 8), (3, 2), (3, 5), (6, 21), (6, 20), (7, 7), (3, 12), (3, 19), (14, 5), (1, 15),
  (9, 3), (3, 22), (3, 21), (2, 12), (12, 2), (1, 6), (6, 15), (6, 13), (3, 21), (2, 6), (12, 8), (12, 21),
  (1, 8), (3, 3), (2, 9), (19, 21), (3, 15), (5, 2), (6, 15), (1, 6), (6, 10), (2, 17), (10, 12), (11, 18),
  (6, 4), (1, 7), (5, 22), (3, 9), (9, 5), (21, 8), (6, 11), (1, 8), (3, 13), (6, 7), (11, 5), (7, 8),
  (5, 2), (3, 12), (3, 4), (1, 6), (5, 20), (9, 5), (7, 4), (2, 12)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked77 : replay 103067 block77 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound77 : Nat.nth Nat.Prime 9985 = 104597 ∧
    ∀ j < 128, 0 < a (9857 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound76.1 blockChecked77

private def block78 : List (ℕ × ℕ) := [
  (13, 8), (8, 3), (6, 15), (4, 3), (9, 9), (2, 6), (1, 14), (5, 19), (4, 15), (3, 5), (2, 6), (3, 2),
  (3, 3), (3, 23)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockChecked78 : replay 104597 block78 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockSound78 : Nat.nth Nat.Prime 9999 = 104729 ∧
    ∀ j < 14, 0 < a (9985 + j + 2) :=
  replay_sound prefixProduct_eq rotationProduct_eq blockSound77.1 blockChecked78

theorem OMA.solution : OMA.R_oeis_a328040_R1.H1 := by
  intro n hn hmax
  by_cases h4994 : n ≤ 4994
  · by_cases h2434 : n ≤ 2434
    · by_cases h1154 : n ≤ 1154
      · by_cases h514 : n ≤ 514
        · by_cases h258 : n ≤ 258
          · by_cases h130 : n ≤ 130
            · have h := blockSound0.2 (n - 3) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound1.2 (n - 131) (by omega)
              convert h using 2 <;> omega
          · by_cases h386 : n ≤ 386
            · have h := blockSound2.2 (n - 259) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound3.2 (n - 387) (by omega)
              convert h using 2 <;> omega
        · by_cases h770 : n ≤ 770
          · by_cases h642 : n ≤ 642
            · have h := blockSound4.2 (n - 515) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound5.2 (n - 643) (by omega)
              convert h using 2 <;> omega
          · by_cases h898 : n ≤ 898
            · have h := blockSound6.2 (n - 771) (by omega)
              convert h using 2 <;> omega
            · by_cases h1026 : n ≤ 1026
              · have h := blockSound7.2 (n - 899) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound8.2 (n - 1027) (by omega)
                convert h using 2 <;> omega
      · by_cases h1794 : n ≤ 1794
        · by_cases h1410 : n ≤ 1410
          · by_cases h1282 : n ≤ 1282
            · have h := blockSound9.2 (n - 1155) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound10.2 (n - 1283) (by omega)
              convert h using 2 <;> omega
          · by_cases h1538 : n ≤ 1538
            · have h := blockSound11.2 (n - 1411) (by omega)
              convert h using 2 <;> omega
            · by_cases h1666 : n ≤ 1666
              · have h := blockSound12.2 (n - 1539) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound13.2 (n - 1667) (by omega)
                convert h using 2 <;> omega
        · by_cases h2050 : n ≤ 2050
          · by_cases h1922 : n ≤ 1922
            · have h := blockSound14.2 (n - 1795) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound15.2 (n - 1923) (by omega)
              convert h using 2 <;> omega
          · by_cases h2178 : n ≤ 2178
            · have h := blockSound16.2 (n - 2051) (by omega)
              convert h using 2 <;> omega
            · by_cases h2306 : n ≤ 2306
              · have h := blockSound17.2 (n - 2179) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound18.2 (n - 2307) (by omega)
                convert h using 2 <;> omega
    · by_cases h3714 : n ≤ 3714
      · by_cases h3074 : n ≤ 3074
        · by_cases h2690 : n ≤ 2690
          · by_cases h2562 : n ≤ 2562
            · have h := blockSound19.2 (n - 2435) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound20.2 (n - 2563) (by omega)
              convert h using 2 <;> omega
          · by_cases h2818 : n ≤ 2818
            · have h := blockSound21.2 (n - 2691) (by omega)
              convert h using 2 <;> omega
            · by_cases h2946 : n ≤ 2946
              · have h := blockSound22.2 (n - 2819) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound23.2 (n - 2947) (by omega)
                convert h using 2 <;> omega
        · by_cases h3330 : n ≤ 3330
          · by_cases h3202 : n ≤ 3202
            · have h := blockSound24.2 (n - 3075) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound25.2 (n - 3203) (by omega)
              convert h using 2 <;> omega
          · by_cases h3458 : n ≤ 3458
            · have h := blockSound26.2 (n - 3331) (by omega)
              convert h using 2 <;> omega
            · by_cases h3586 : n ≤ 3586
              · have h := blockSound27.2 (n - 3459) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound28.2 (n - 3587) (by omega)
                convert h using 2 <;> omega
      · by_cases h4354 : n ≤ 4354
        · by_cases h3970 : n ≤ 3970
          · by_cases h3842 : n ≤ 3842
            · have h := blockSound29.2 (n - 3715) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound30.2 (n - 3843) (by omega)
              convert h using 2 <;> omega
          · by_cases h4098 : n ≤ 4098
            · have h := blockSound31.2 (n - 3971) (by omega)
              convert h using 2 <;> omega
            · by_cases h4226 : n ≤ 4226
              · have h := blockSound32.2 (n - 4099) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound33.2 (n - 4227) (by omega)
                convert h using 2 <;> omega
        · by_cases h4610 : n ≤ 4610
          · by_cases h4482 : n ≤ 4482
            · have h := blockSound34.2 (n - 4355) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound35.2 (n - 4483) (by omega)
              convert h using 2 <;> omega
          · by_cases h4738 : n ≤ 4738
            · have h := blockSound36.2 (n - 4611) (by omega)
              convert h using 2 <;> omega
            · by_cases h4866 : n ≤ 4866
              · have h := blockSound37.2 (n - 4739) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound38.2 (n - 4867) (by omega)
                convert h using 2 <;> omega
  · by_cases h7554 : n ≤ 7554
    · by_cases h6274 : n ≤ 6274
      · by_cases h5634 : n ≤ 5634
        · by_cases h5250 : n ≤ 5250
          · by_cases h5122 : n ≤ 5122
            · have h := blockSound39.2 (n - 4995) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound40.2 (n - 5123) (by omega)
              convert h using 2 <;> omega
          · by_cases h5378 : n ≤ 5378
            · have h := blockSound41.2 (n - 5251) (by omega)
              convert h using 2 <;> omega
            · by_cases h5506 : n ≤ 5506
              · have h := blockSound42.2 (n - 5379) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound43.2 (n - 5507) (by omega)
                convert h using 2 <;> omega
        · by_cases h5890 : n ≤ 5890
          · by_cases h5762 : n ≤ 5762
            · have h := blockSound44.2 (n - 5635) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound45.2 (n - 5763) (by omega)
              convert h using 2 <;> omega
          · by_cases h6018 : n ≤ 6018
            · have h := blockSound46.2 (n - 5891) (by omega)
              convert h using 2 <;> omega
            · by_cases h6146 : n ≤ 6146
              · have h := blockSound47.2 (n - 6019) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound48.2 (n - 6147) (by omega)
                convert h using 2 <;> omega
      · by_cases h6914 : n ≤ 6914
        · by_cases h6530 : n ≤ 6530
          · by_cases h6402 : n ≤ 6402
            · have h := blockSound49.2 (n - 6275) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound50.2 (n - 6403) (by omega)
              convert h using 2 <;> omega
          · by_cases h6658 : n ≤ 6658
            · have h := blockSound51.2 (n - 6531) (by omega)
              convert h using 2 <;> omega
            · by_cases h6786 : n ≤ 6786
              · have h := blockSound52.2 (n - 6659) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound53.2 (n - 6787) (by omega)
                convert h using 2 <;> omega
        · by_cases h7170 : n ≤ 7170
          · by_cases h7042 : n ≤ 7042
            · have h := blockSound54.2 (n - 6915) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound55.2 (n - 7043) (by omega)
              convert h using 2 <;> omega
          · by_cases h7298 : n ≤ 7298
            · have h := blockSound56.2 (n - 7171) (by omega)
              convert h using 2 <;> omega
            · by_cases h7426 : n ≤ 7426
              · have h := blockSound57.2 (n - 7299) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound58.2 (n - 7427) (by omega)
                convert h using 2 <;> omega
    · by_cases h8834 : n ≤ 8834
      · by_cases h8194 : n ≤ 8194
        · by_cases h7810 : n ≤ 7810
          · by_cases h7682 : n ≤ 7682
            · have h := blockSound59.2 (n - 7555) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound60.2 (n - 7683) (by omega)
              convert h using 2 <;> omega
          · by_cases h7938 : n ≤ 7938
            · have h := blockSound61.2 (n - 7811) (by omega)
              convert h using 2 <;> omega
            · by_cases h8066 : n ≤ 8066
              · have h := blockSound62.2 (n - 7939) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound63.2 (n - 8067) (by omega)
                convert h using 2 <;> omega
        · by_cases h8450 : n ≤ 8450
          · by_cases h8322 : n ≤ 8322
            · have h := blockSound64.2 (n - 8195) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound65.2 (n - 8323) (by omega)
              convert h using 2 <;> omega
          · by_cases h8578 : n ≤ 8578
            · have h := blockSound66.2 (n - 8451) (by omega)
              convert h using 2 <;> omega
            · by_cases h8706 : n ≤ 8706
              · have h := blockSound67.2 (n - 8579) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound68.2 (n - 8707) (by omega)
                convert h using 2 <;> omega
      · by_cases h9474 : n ≤ 9474
        · by_cases h9090 : n ≤ 9090
          · by_cases h8962 : n ≤ 8962
            · have h := blockSound69.2 (n - 8835) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound70.2 (n - 8963) (by omega)
              convert h using 2 <;> omega
          · by_cases h9218 : n ≤ 9218
            · have h := blockSound71.2 (n - 9091) (by omega)
              convert h using 2 <;> omega
            · by_cases h9346 : n ≤ 9346
              · have h := blockSound72.2 (n - 9219) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound73.2 (n - 9347) (by omega)
                convert h using 2 <;> omega
        · by_cases h9730 : n ≤ 9730
          · by_cases h9602 : n ≤ 9602
            · have h := blockSound74.2 (n - 9475) (by omega)
              convert h using 2 <;> omega
            · have h := blockSound75.2 (n - 9603) (by omega)
              convert h using 2 <;> omega
          · by_cases h9858 : n ≤ 9858
            · have h := blockSound76.2 (n - 9731) (by omega)
              convert h using 2 <;> omega
            · by_cases h9986 : n ≤ 9986
              · have h := blockSound77.2 (n - 9859) (by omega)
                convert h using 2 <;> omega
              · have h := blockSound78.2 (n - 9987) (by omega)
                convert h using 2 <;> omega
