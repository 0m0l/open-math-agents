import OMAReductions.R_oeis_a293833_R1
import Mathlib

namespace OeisA293833R1H1
private def maskS1 : ℕ := 585619824295159980
private def primS1 : ℕ := 1922760350154212639070

private def isPrimeS1 (n : ℕ) : Bool :=
  if n ≤ 59 then Nat.testBit maskS1 n else (Nat.gcd n primS1 == 1)

private lemma isPrimeS1_le : (List.range 60).all (fun n => isPrimeS1 n == decide n.Prime) = true := by
  decide +kernel

private lemma primS1_eq : primS1 = ∏ p ∈ (Finset.range 60).filter Nat.Prime, p := by
  decide +kernel

private lemma primS1_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 59) : p ∣ primS1 := by
  rw [primS1_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrimeS1_iff (n : ℕ) (hn : n ≤ 3720) : isPrimeS1 n = true ↔ n.Prime := by
  by_cases hle : n ≤ 59
  · have h := List.all_eq_true.mp isPrimeS1_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrimeS1, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 59 := by
        by_contra hgt
        have hnext : 61 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (60 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 60) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 60 + (n.minFac - 60) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primS1 := primS1_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primS1 := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primS1_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 60 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def maskB : ℕ := 17833094291170076534140756706216852495681478748425217651329484235112450204894100683861409335443215398592112117812626686746455971798879247489818186296940988170123900394685588438022489570081450943595713196872159117710480584591126523204197803331003105952534895196345216063267687535863912002137030296616266587719973945003746160806345105035387639724191897734592697139706592182942162374249588205862162511524673213987000276987927537483076714589006371121408172
private def primB : ℕ := 100011775713705647342085876224360975961797385167350897112376838062839491706403647724797055114806863470526629265119013875729405872094348125336381177862315327337756031471587052331292418383036726372482033490351693487501409230172344128596112472095563271632363268545398961225854310999688208619313591547489806687667965084046501989049434026219938309572724551027466561881176834038780124568086124532342939117388224911695272555071630768591659766497862348377588582570253697963217670223561610427535259257647559986077636129283752115320063847932948216884266137873300503611682909412640192452523004992140524801473407384694287272469624328179700053211530

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 1499 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma maskB_ok : (List.range 1500).all (fun n => Nat.testBit maskB n == isPrimeS1 n) = true := by
  decide +kernel

private lemma primB_ok : (List.range 1500).all (fun p => !isPrimeS1 p || decide (primB % p = 0)) = true := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 1499) : p ∣ primB := by
  have h := List.all_eq_true.mp primB_ok p (List.mem_range.mpr (by omega))
  have hps : isPrimeS1 p = true := (isPrimeS1_iff p (by omega)).mpr hp
  simp only [hps, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

private lemma isPrime_small_prime (n : ℕ) (hn : n ≤ 2283120) (h : isPrime_small n = true) : n.Prime := by
  by_cases hle : n ≤ 1499
  · simp only [isPrime_small, hle, ↓reduceIte] at h
    have hm := List.all_eq_true.mp maskB_ok n (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hm
    rw [h] at hm
    exact (isPrimeS1_iff n (by omega)).mp hm.symm
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq] at h
    by_contra hnp
    set m := n.minFac
    have hm : m.Prime := Nat.minFac_prime (by omega)
    have hmdvd : m ∣ n := Nat.minFac_dvd n
    have hmsq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmlt : m < 1511 := by nlinarith
    have hmle : m ≤ 1499 := by
      have hne1500 : m ≠ 1500 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1501 : m ≠ 1501 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1502 : m ≠ 1502 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1503 : m ≠ 1503 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1504 : m ≠ 1504 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1505 : m ≠ 1505 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1506 : m ≠ 1506 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1507 : m ≠ 1507 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1508 : m ≠ 1508 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1509 : m ≠ 1509 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1510 : m ≠ 1510 := fun h => absurd (h ▸ hm) (by norm_num)
      omega
    have hmprim : m ∣ primB := primB_dvd_of_prime m hm hmle
    have hd1 : m ∣ 1 := by rw [← h]; exact Nat.dvd_gcd hmdvd hmprim
    exact hm.not_dvd_one hd1


private def bFast (n : ℕ) : ℕ := n * (2 ^ Nat.size n + 1)

private def okOne (n v : ℕ) : Bool :=
  if n < 16 || 1024 ≤ n then true
  else
    let d1 := v % 128
    let d2 := v >>> 7
    let bn := bFast n
    let bn1 := bFast (n + 1)
    let p1 := bn + d1
    let p2 := bn + d2
    decide (0 < d1) && decide (d1 < d2) && decide (p2 < bn1) &&
      decide (p2 ≤ 2283120) && isPrime_small p1 && isPrime_small p2

private def checkWord : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | base, w, k + 1 => okOne base (w % 16384) && checkWord (base + 1) (w >>> 14) k

private lemma checkWord_spec : ∀ k base w, checkWord base w k = true →
    ∀ i, base ≤ i → i < base + k → ∃ v, okOne i v = true
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, base, w, h, i, h1, h2 => by
    simp only [checkWord, Bool.and_eq_true] at h
    by_cases hi : i = base
    · subst hi; exact ⟨w % 16384, h.1⟩
    · exact checkWord_spec k (base + 1) (w >>> 14) h.2 i (by omega) (by omega)

private def checkWords : ℕ → List ℕ → Bool
  | _, [] => true
  | base, w :: ws => checkWord base w 64 && checkWords (base + 64) ws

private lemma checkWords_spec : ∀ base ws, checkWords base ws = true →
    ∀ i, base ≤ i → i < base + 64 * ws.length → ∃ v, okOne i v = true
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | base, w :: ws, h, i, h1, h2 => by
    simp only [checkWords, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.mul_add, mul_one] at h2
    by_cases hi : i < base + 64
    · exact checkWord_spec 64 base w h.1 i h1 hi
    · exact checkWords_spec (base + 64) ws h.2 i (by omega) (by omega)

private def cw0 : List ℕ := [66171122430914462328924383168024400986951772892523207058589303606002031196532039794692426174592457273476969515338063923454848920858160147984281160546138099175480510704799854502653209804654113365248185109426054635627218019090782930385391306922001091007978117987483779072, 141235894030977896415915467120205530434141567920169061760933783920660095581058517512554855280907047314508135204401974751513323736389034388629718583818023486620304225268508372833308980068352617279544639725277781759451111897735973736916142345772073876920238911534265304711, 91323370515815290262484590991724235860464733867670165520421397900845657674010343897542587412684982783266775615603053430363813361167531310030994094207806473845313024443264612896140973623809839678778296344762606332422910696222096756689201689238840627546698808928919226253, 16577489669637384426215217211510663128663389066128748481003784079427150421966779797167931297383245145203591878356020013758402712672580017482342733311058302638249378767922012622162489493860200524792322807521142358276974477724073385047868084501160275746229512715288742803, 107765558372266179090641656897086149311021059921303594936751774630055764071256057977723502476813792437119726418791053497568359629528877252110698894962793694723824003026076166706614361241639816796353158145856994835194318958347708913543276485995327895435826675617326305693, 91446775090906961399777971002287814716213105203123999178044742643051754666973392959846466685616000972486877356690349085694555422048351100401807266237913831887795726856862864504320209344203148785973070139955675200634899320424251969810906449228933664990997820158087596941, 132403889616567793918758715640355097002960756931753824132431658063114108503123840396913944780453622034281962376323691980276344663342575663698900780615972358310212857665184155801033077594226514310023249253380201001310989512640494557149667746188961297390187290021593122177, 33149152464279985874835292971076867550336150201489095587295471095909142390459291427998116968729094149887103901301164010083129011800262199342071615037889814862842975364170726618242063773997207669068417084167715095966864469403666202810293070092961068096259014627898198157]
private def cw1 : List ℕ := [140717958740702789635336492710081712744075585240553219604221612213119888349098823991042184819518654121562690798641789422615918088043941807115402714920949229395548715005906411544471023856376623892163740424501709567378350307181902660858482955998859653757122581480238973313, 107829016192798727413015092999706507312319662331695639145112642676598667182345436790247489435787201479126038020515655501453560077457733371180761095250948109500931857571475028394987640084383660514406074100937736293722475466067824034072253850071329371260884912717869191047, 149618958732459315715650321924983951178753180167201568788295348903335755693446970597478620787850247888651052656635788916348270358853014766844312314088153193674744471584978659365266483909784650953241641259558448559265639961728839524315949933298456043162989761270432994199, 90931874225287144377261510553248048835667325525232439060832931006868188011938686794282104359846960387326820687268217640008960383656850687992261624596657634842902014871925889766966514667252374158321373161060171373924937429916446331346450034759836991974573735419089914253, 108027021721524375405875267487755848032351777766813502418860536078380306070297793089828024840482441352404143455095073193792221160163660986656835728447803255659181198313225321124514287411287569906532595293016846117500051846478236481637490884592287360807298469824479463559, 132271404795020119346964143210007045990015129283770413079508425652650693815638481603423978096808658186707644373129922069205249164979520586728244906169491581421744201895131745896624276142162247769878512537686829585410007914461001931418925892539974817766221801864271433097, 363403285031400009365666055739457205347429793387979836903492762378821700348675870999213789834496684248512664687467602554523302760316821774285073060495172166462143202102426952916106532279504742546727910607710943144001157252040413577397940084700998683519269616497853501599, 58042440311485754094793436332491553283756316274775094386714935878315296654245563297355746136127882437429165687005050122365205481814408291073928001258746762306446279015591367816366949960851516083931550653717640896771035335015332311256783381748877562866374658361871337607]
private lemma cwl0 : checkWords 0 cw0 = true := by decide +kernel
private lemma cwl1 : checkWords 512 cw1 = true := by decide +kernel

private lemma exists_ok (n : ℕ) (hhi : n < 1024) : ∃ v, okOne n v = true := by
  by_cases h0 : n < 512
  · exact checkWords_spec 0 cw0 cwl0 n (by omega) (by simp only [cw0, List.length_cons, List.length_nil]; omega)
  · exact checkWords_spec 512 cw1 cwl1 n (by omega) (by simp only [cw1, List.length_cons, List.length_nil]; omega)

end OeisA293833R1H1

theorem OMA.solution : OMA.R_oeis_a293833_R1.H1 := by
  intro n h1 h2
  obtain ⟨v, hv⟩ := OeisA293833R1H1.exists_ok n (by omega)
  unfold OeisA293833R1H1.okOne at hv
  have hcond : (n < 16 || 1024 ≤ n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond] at hv
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hd1, hd12⟩, hp2lt⟩, hp2s⟩, hp1⟩, hp2⟩
  set d1 := v % 128
  set d2 := v >>> 7
  set p1 := OMA.S_oeis_a293833.b n + d1
  set p2 := OMA.S_oeis_a293833.b n + d2
  have hbf : ∀ m, OeisA293833R1H1.bFast m = OMA.S_oeis_a293833.b m := fun _ => rfl
  simp only [hbf] at hp2lt hp2s hp1 hp2
  have hpr1 : p1.Prime := OeisA293833R1H1.isPrime_small_prime p1 (by omega) hp1
  have hpr2 : p2.Prime := OeisA293833R1H1.isPrime_small_prime p2 hp2s hp2
  have hm1 : p1 ∈ (Finset.Ioo (OMA.S_oeis_a293833.b n) (OMA.S_oeis_a293833.b (n + 1))).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hpr1⟩
  have hm2 : p2 ∈ (Finset.Ioo (OMA.S_oeis_a293833.b n) (OMA.S_oeis_a293833.b (n + 1))).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hp2lt⟩, hpr2⟩
  have hsub : ({p1, p2} : Finset ℕ) ⊆ (Finset.Ioo (OMA.S_oeis_a293833.b n) (OMA.S_oeis_a293833.b (n + 1))).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({p1, p2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  calc 2 = ({p1, p2} : Finset ℕ).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub
