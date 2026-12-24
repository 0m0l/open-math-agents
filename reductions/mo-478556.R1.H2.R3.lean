import OMAReductions.R_mo_478556_R1

/-!
# A cube threshold and a residual family of repeated pairs

Reduction of mo-478556.R1.H2. Credit to @jmillertasirio.

If a nonnegative exceptional target k has finitely many representations,
choose a largest possible first base p. The threshold here is p³ ≥ k.
Reaching it forces the tuple to be p, p, −q, −q up to permutation.
Otherwise there is a nonconstant mixed pairing and Mordell's argument
applies. Thus it suffices to cross a cube threshold once (H1), and then
to increase p once in a particular family of binary cubics (H2).

The finite computation proves the mixed-pair condition directly through
10,000,000 for both residues. The kernel checks four shifts of a bit set
plus explicit witnesses for the gaps. No numerical conjecture is used.
Least-counterexample descent removes every common factor. H2 needs only
0 < q < p with p³ ≤ 2q³. A Pythagorean rotation excludes every prime
divisor of p+q congruent to one modulo four. Explicit linear substitutions
exclude multiples of five and eight further congruences. Both H1 and H2
remain open. The theorem allExceptional does not assume the absence of
a Pell seed in the input.

We use @mariebks's formalization of Mordell's criterion from the parent.
See the question https://mathoverflow.net/questions/478556, the correction
https://doi.org/10.1112/jlms/s1-32.3.383-t concerning repeated bases, and
Mordell's common residue calculation in Lemma 1 of
https://matwbn.icm.edu.pl/ksiazki/aa/aa16/aa1643.pdf.
The other proposed reductions in PRs 246852 and 253911 use primitive
descent and a finite box, respectively. This file does not import them.
-/

namespace OMA.R_mo_478556_R1_H2_R3

private theorem pairSign (x y : ℤ) (h : x^3+y^3<0) : x+y<0 := by
  by_contra! le
  have q : 0≤x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have z := mul_nonneg le q
  linarith

private theorem seedOfCubes {n a b c d : ℤ} (hn : 0≤n) (h : n=a^3+b^3+c^3+d^3)
    (ab : a^3+b^3<0) (ne : a≠b) :
    ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ a+b<0 ∧ a≠b ∧ 0<c+d := by
  refine ⟨a,b,c,d,h,pairSign _ _ ab,ne,?_⟩
  have := pairSign (-c) (-d) (by linarith)
  omega

private theorem moved (m s i : ℕ) (hit : (m <<< s).testBit i=true) :
    ∃ j : ℕ, m.testBit j=true ∧ s+j=i := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨i-s,hit.2,by omega⟩

private theorem unitBit {i : ℕ} (h : (1:ℕ).testBit i=true) : i=0 := by
  rw [← Nat.pow_zero 2,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.symm

/- A set bit after four stages certifies a mixed pair. Working backwards,
bit i represents the target 9(W-i)-4s. The second stage discards equal
bases and all pairs whose sum of cubes might be nonnegative. Remaining
gaps have witnesses, each packed as four base-4096 digits. -/
set_option maxHeartbeats 1800000 in
private theorem finiteMask (s k₁ k₂ h₁ h₂ h₃ h₄ : ℤ) (w₁ w₂ w₃ W : ℕ) (rows : List ℕ)
    (cut : 9*k₂-2*s<0) :
    let collect (f : ℕ → ℕ) (xs : List ℕ) :=
      xs.foldr (fun i acc => let v := f i; if v=0 then acc else v ||| acc) 0
    let shift (m : ℕ) (e : ℤ) :=
      if 0 ≤ e then m <<< e.toNat else m >>> (-e).toNat
    let dropAt (m : ℕ) (k : ℤ) :=
      if 0≤k then m ^^^ (m &&& (1 <<< k.toNat)) else m
    let step (m : ℕ) (lo hi delta : ℤ) (ban : Bool) (prev : ℤ) (i : ℕ) :=
      let x := 3*((i:ℤ)-200)-s
      let e := (x^3+s)/9
      if lo≤x ∧ x≤hi ∧ x^3+s=9*e then
        shift (if ban then dropAt m (prev-e) else m) (delta-e)
      else 0
    let stage (m : ℕ) (lo hi delta : ℤ) (width : ℕ) (ban : Bool) (prev : ℤ) :=
      collect (step m lo hi delta ban prev) (List.range 401) &&& ((1 <<< width)-1)
    let dense :=
      let one := stage 1 (-h₁) h₁ k₁ w₁ false 0
      let two := stage one (-h₂) h₂ (k₂-k₁) w₂ true k₁
      let three := stage two (-h₃) h₃ ((W:ℤ)-k₂) w₃ false 0
      stage three 1 h₄ 0 (W+1) false 0
    let extraBase (w k : ℕ) := (((w >>> (12*k)) % 4096:ℕ):ℤ)-2048
    let extra (w : ℕ) :=
      let a := extraBase w 0
      let b := extraBase w 1
      let c := extraBase w 2
      let d := extraBase w 3
      let n := a^3+b^3+c^3+d^3
      let i := ((W:ℤ) - (n+4*s)/9).toNat
      if 9*((W:ℤ)-i)-4*s=n ∧ a+b<0 ∧ a≠b ∧ 0<c+d then 1 <<< i else 0
    dense ||| collect extra rows = (1 <<< (W+1))-1 →
      ∀ i : ℕ, i≤W → 0≤9*((W:ℤ)-i)-4*s →
        ∃ a b c d : ℤ, 9*((W:ℤ)-i)-4*s=a^3+b^3+c^3+d^3 ∧ a+b<0 ∧ a≠b ∧ 0<c+d := by
  intro collect shift dropAt step stage dense extraBase extra all i hi hn
  have hasTerm (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ)
      (h : (collect f xs).testBit i=true) : ∃ x ∈ xs, (f x).testBit i=true := by
    induction xs with
    | nil => simp [collect] at h
    | cons a as ih =>
      simp only [collect,List.foldr_cons] at h
      have ok : (f a).testBit i=true ∨ (collect f as).testBit i=true := by
        split at h
        · exact .inr h
        · rwa [Nat.testBit_or,Bool.or_eq_true] at h
      rcases ok with yes|tail
      · exact ⟨a,List.mem_cons_self ..,yes⟩
      obtain ⟨x,hx,tx⟩ := ih tail
      exact ⟨x,List.mem_cons_of_mem a hx,tx⟩
  have shifted {m i : ℕ} {e : ℤ} (hit : (shift m e).testBit i=true) :
      ∃ j, m.testBit j=true ∧ (i:ℤ)=j+e := by
    unfold shift at hit
    split at hit
    · obtain ⟨j,hj,eq⟩ := moved _ _ _ hit
      exact ⟨j,hj,by omega⟩
    · rw [Nat.testBit_shiftRight] at hit
      exact ⟨_,hit,by omega⟩
  have dropped {m i : ℕ} {k : ℤ} (hit : (dropAt m k).testBit i=true) :
      m.testBit i=true ∧ (i:ℤ)≠k := by
    unfold dropAt at hit
    split at hit
    · rw [Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow] at hit
      by_cases h : k.toNat=i
      · simp [h] at hit
      · exact ⟨by simpa [h] using hit,by omega⟩
    · exact ⟨hit,by omega⟩
  have peel {m i width : ℕ} {lo hi delta prev : ℤ} {ban : Bool}
      (hit : (stage m lo hi delta width ban prev).testBit i=true) :
      ∃ (x : ℤ) (j : ℕ), m.testBit j=true ∧
        x^3+s=9*((x^3+s)/9) ∧ (i:ℤ)=j+delta-(x^3+s)/9 ∧
        (ban=true → (j:ℤ)≠prev-(x^3+s)/9) := by
    unfold stage at hit
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    obtain ⟨a,_,ha⟩ := hasTerm _ _ _ hit.1
    unfold step at ha
    dsimp only at ha
    split at ha
    · rename_i yes
      obtain ⟨j,hj,ej⟩ := shifted ha
      refine ⟨3*((a:ℤ)-200)-s,j,?_,yes.2.2,by omega,?_⟩
      · split at hj
        · exact (dropped hj).1
        · exact hj
      · intro hban
        rw [if_pos hban] at hj
        exact (dropped hj).2
    · simp at ha
  have hit : (dense ||| collect extra rows).testBit i=true := by
    rw [all,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h|h
  · unfold dense at h
    dsimp only at h
    obtain ⟨t,j,hj,et,ft,_⟩ := peel h
    obtain ⟨z,k,hk,ez,fz,_⟩ := peel hj
    obtain ⟨y,l,hl,ey,fy,ny⟩ := peel hk
    obtain ⟨x,p,hp,ex,fx,_⟩ := peel hl
    have zero := unitBit hp
    apply seedOfCubes (a:=x) (b:=y) (c:=z) (d:=t) hn
    · omega
    · omega
    · intro he
      subst x
      exact ny rfl (by omega)
  obtain ⟨w,_,hw⟩ := hasTerm _ _ _ h
  unfold extra at hw
  dsimp only at hw
  split at hw
  · rename_i good
    obtain ⟨j,hj,eq⟩ := moved _ _ _ hw
    rw [unitBit hj,Nat.add_zero] at eq
    rw [← eq]
    exact ⟨extraBase w 0,extraBase w 1,extraBase w 2,extraBase w 3,good⟩
  · simp at hw

-- 382 direct witnesses complete this class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem through5 (n : ℤ) (lo : 0≤n) (hi : n≤10000000) (res : n%9=5) :
    ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ a+b<0 ∧ a≠b ∧ 0<c+d := by
  let rows : List ℕ := [
    99688061720314,115559592937129,113497757222650,113497757837032,116176910403415,104222239029085,
    116589227325244,89382404544334,112878929844100,97420873434817,97833088538350,107314011195202,
    90412995282736,112466663659366,103604466747133,104016281863963,110199424120711,112878879229900,
    115146118817746,114940010387407,113085288974125,113497455503158,102161107122160,113703411955582,
    104016130488196,102573373921135,101748991072093,112262013384373,114115577919397,106695938410225,
    115765097510644,147926064453205,105459037558591,114527794681750,107313860028373,112260957415177,
    116383320528655,104840562943882,114734505580327,102367569040996,105252930909925,101336675403604,
    111023856084973,159056353273585,104222742062791,115764442953709,106695938029297,92267918366539,
    121330719659788,95978016044761,101954998998958,86703554127439,111023856293812,94947324041044,
    97008808171168,98863477864243,113085038090092,107726276962108,99275593828225,97008908834443,
    115352528181061,113085390755566,114321887246146,107107751929771,112466663524213,99069485262736,
    112260755818306,115970551715677,117826631333581,106696340166328,107726076237754,104016130389880,
    104222741890759,92061810612034,91649694156565,116795335976752,96183922055119,94947323230057,
    110199423481756,109581099652996,101542782506920,112467015661327,113909470078852,115765298616022,
    159263972722273,116795335804720,91237780797079,112878979401592,108962825824081,86084675901211,
    114321686128522,108756666754945,113291195660146,107932334667607,104841618446011,103192251594421,
    115764594059095,152872859309710,88970189084464,104223646950988,114115779639094,104428296144874,
    108550508619709,115764594194260,168955181864332,98863780026052,103191899936500,115764443088799,
    97832836794220,82992953526205,116795486209825,100718552520427,113703312066433,83405169514459,
    105871505450731,112260655511377,104840512366561,109375394428651,112672821917530,111642532321045,
    110817898981186,164004810413671,158851253454451,101542833182551,110405531506576,103810122487609,
    113085037918057,84641818032109,104428296796009,88351914936073,102986294576791,98657269446505,
    115764493420405,104840512268218,115764644304706,105252879730489,108962724792232,85260142327774,
    112054396467103,119475445864159,84641818523533,103191647418259,103397856081733,105871052748742,
    100718602802911,105252728661934,110611589617612,104840512501669,105871052969917,93710826088177,
    113909369796511,84641817872314,104222289237817,95771755710295,105252728981392,114735160837786,
    86290682857435,86084575336309,91031320352530,110199876466414,104840612857675,86084574648259,
    116589027288829,94329049179955,85466251040623,106283269044151,87321223362544,85466250610606,
    115970551334782,87115416209149,86290682857402,113085994059436,107726126225248,109375041984328,
    164211169359532,117413860677418,102985590081364,106901744654140,102779431835500,121330719758065,
    109787359299319,115970551482220,101748941711167,99481702025056,102985589921620,114940414023397,
    113291045525377,115352528500513,107726026188697,111023956219738,94122891020098,99481701767008,
    104016482195173,115765197792988,107313809414077,111230115043129,109993265309587,100718501168917,
    112260606039838,89176196704144,115764745459477,104840512956256,107726277748507,112260604958551,
    115558535591761,98245103212345,88763980421020,112672670357452,106283872507597,113909419624309,
    116382818158405,113497102850014,106077966558880,102986444256964,115970802857770,113085288986389,
    107932386424552,95565697636162,97626980832988,113291045353342,103397755762543,111024610948798,
    96390080681791,89176196593552,91237277444014,115558284793720,119062826755843,116383169595154,
    114527996450560,104222188107634,88970088187801,88557972014899,114321535379389,93298358491066,
    114321686447959,112466966189746,100512292185925,94122790664152,110611589764984,87527331215245,
    87527482726135,98451313018603,107726427932410,90412845307768,108757018474258,89176196052883,
    105871103031127,112054346024842,93504466122685,93710674614076,106283620763398,111642280662850,
    113497102591903,91649493714832,115764442486645,96183871563748,111848591427274,109374890682256,
    113084836333552,112878728591272,107726026520377,88970440914601,95565547145155,113084836284373,
    152666651309701,115764996171508,97008304031710,95771858081419,98863527765799,96183872042893,
    86084575176547,120711189444316,113703663343384,117207351351064,97420872660694,107726730180280,
    113085038298919,91649493751681,101542882826047,97008303871927,102573575186161,113703664068355,
    95359439157151,111230014932790,89794520840053,99687709239277,96596087687080,94741619578450,
    114527643084691,153491637769825,113085640730368,111023755224973,99687859853104,95565798446836,
    84847925860201,109581551765221,87321474160360,115145917441978,109168832300917,108550508324695,
    93711127586449,110199877473982,97008304117657,90000931223221,107107752273727,95565547403149,
    97832736130981,112054295730058,89794821625573,99069384697780,87321223190374,104428749215434,
    88145808139900,113497102628725,147513495799387,97832736044965,113085289993966,91649493518194,
    93298458662689,105046520010709,115764794808076,94535006541697,106077060478933,118032335820565,
    115764594710272,103603763578759,98451714786961,106077665060533,116589529044718,89382404765455,
    113497655932663,98657470023424,104634303408049,113085037242172,158438986372717,116176507836286,
    106489728800512,107726628779767,114321484789633,109375091210047,114939809159044,98863780529839,
    97833089423038,104840563742434,94741265856262,106077763966699,111642079766377,83405119317973,
    110611438856095,106283168749453,108962573821864,116588826134233,115970551641895,98657370183424,
    96184023430882,110612295181966,113085037844266,115558033418104,97626628044655,102573825726163,
    114733600581562,113704418662039,116177312761579,100924458112825,116176708966207,98657118648262,
    97008303957859,97008253798339,98244902180812,85672308352924,114115528054582,106077412505332,
    102161106839347,93298459240204,116795235288844,156996934719031,107107550590900,113084685510592,
    113085189035776,107108053145332,102779431663405,110611438167946]
  let i := (1111112-(n+4*1)/9).toNat
  have lt : i≤1111112 := by unfold i; omega
  have eq : 9*((1111112:ℤ)-i)-4*1=n := by unfold i; omega
  rw [← eq]
  exact finiteMask 1 1634014 0 247 360 384 470 3308373 5220001 6331113 1111112 rows
    (by decide) (by decide +kernel) i lt (by omega)

-- 380 direct witnesses complete this class.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem through4 (n : ℤ) (lo : 0≤n) (hi : n≤10000000) (res : n%9=4) :
    ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ a+b<0 ∧ a≠b ∧ 0<c+d := by
  let rows : List ℕ := [
    117551182444341,117757592151855,104360113018590,86428206405381,99413016282993,93848046700437,
    114665719813890,100032044115612,110543054575455,83954807687097,113016301598640,115902217729833,
    113634625734651,104772127938324,82924318103349,99619275216663,97351884683241,128890499839617,
    111985811191662,115283540596674,111780105082647,113840734545741,100031440344900,85397564524479,
    86015888943063,107451936966330,116726700406566,109718622537546,99619324626723,85397564671929,
    111161278257078,117551333611278,89313869305593,105184143570774,98588583188340,89726288254608,
    111779753547600,87046530418458,162492612466335,105596812383951,99000900146985,85810233964164,
    111985710614481,113634625992606,109512463308663,111779602454463,103535328290634,114459259971381,
    108069657147234,89932193502987,97557993150342,115489900304187,107039721039525,98382475679586,
    111779602528182,100031341082394,110130738083709,90550316939121,107039217403686,90138101024607,
    106215035279130,87664753731543,106833008088930,113634625955736,86840321324982,113222711478048,
    96321394509651,97764101212041,115696159201059,98794691667813,109512614143806,88283078580066,
    98176317052842,102710745663369,90962533259109,105184748336775,88695294187491,111985711007625,
    88695344162646,95703170275101,111985811093343,111780306998994,104359610353566,111573494773638,
    148270097868345,116314182575943,115077533431641,112397926922154,117139167254307,116932708210464,
    83130375219075,104771927041866,110543658825414,110749465413345,110131089704709,102917004953376,
    115695706953657,95496963049197,99619073570742,115077634402101,114871324411779,99825736693353,
    93437945525658,88695294482331,115901814695895,111367537350465,158164595013216,113634777405216,
    112604085450615,108894089676621,107657440802652,111161329092426,113840683538400,108688333346550,
    104359711557417,114871677200148,83130375194493,108275864938317,103122961823616,97145827444530,
    102916853344131,110955774494421,103741286143878,90550267049946,103329673705137,89107510421421,
    106216194541107,98588735583936,83542591367040,108070764062331,107039015733183,106627000702761,
    116726448183132,161462324627058,86222248552134,155072067012219,104977934514066,107451534386940,
    85397564856186,106626950321979,101061830432697,114665971939023,91168591370190,106420691621778,
    85397564254089,91786915973031,94672629634848,108069556127727,111986566952619,113222510139213,
    111779602282377,111161227777971,85397565126486,89932243834602,84985348069248,113428920301317,
    88283078186892,91786915641285,107451231991722,114871224240051,103122961344384,97558143444756,
    110336997312291,118994291615478,108481772214219,102092924929719,96527652804375,111367486846794,
    113428467132312,113223264241383,88695394359075,102917005690566,103535127738321,114459711543060,
    104566019987196,92817707017983,109100197197663,117344872884057,90756676351710,105390301730604,
    83336533796649,117344923731759,93435780380610,99000749201283,106833058592565,115077533591367,
    99619073423244,103122961860459,113016251524974,106833109735140,104565718808421,93023564674944,
    100855873758999,104566020429558,92611347949476,110336745175032,93023564072874,110543054341950,
    116932708898472,110749262624586,117963448665918,105390352221975,87870861731703,109306355332935,
    104977934858094,93435830392665,110131139532570,113016251414385,112191868884825,121468494030567,
    106008424970175,109512865666809,96321293895618,100237397583759,95291859519057,115489548412821,
    117550981105473,104153502390117,111573493913475,112398178285341,95084645144484,106009482880593,
    85397565028176,94878536812461,114046841993061,99206907324249,117138915743532,113840683538298,
    104565667788708,89313617979279,114871223736201,104771775985563,106420690859910,111573394110354,
    85397565556470,92199232022313,98794642208523,96321293551527,111985811117886,104153501714295,
    114047144068881,106626900027195,92817656833791,97351834142634,93229722785607,98794640856951,
    111573494589276,114871374632778,113635178780400,98794792060686,90139156538991,114665367934755,
    88489287648981,97558295226060,96939618817857,115489549100838,106832857044897,105391005759129,
    97351834068897,108275613710259,92817656809215,101267888777061,98794590783402,105802366613358,
    111573393926034,113840683452267,96321344976651,94672428910467,98794591004577,112397926504290,
    115901764450173,108687880619889,110955069876081,102092723123934,109924528572303,104565718587222,
    109306154215335,97351885199157,116726297458521,115695555762120,103122961553229,99208114386552,
    108893988153207,82718109034458,102298528790364,115077532817226,83954808252225,104772278798043,
    88077170530020,108687880030065,96939718104906,85397514180564,102092371244889,84985297872849,
    114459108718398,104153401554858,108275614594869,106214482577349,86428054550481,115901764646760,
    117138563766090,108275614287723,113634625746759,97764151396137,98382374537088,114665317885707,
    115696108611366,113840582801286,116108124649248,90344159123286,89725834446678,98382474794829,
    116726348588823,103328968988562,114665015588727,112191869351733,100031441168133,117344873768730,
    115489397098431,89107610408724,114871072815021,107245123561299,85191406610292,111779501778795,
    107863347734403,94054054995813,106214834087706,122703383078652,88076919326622,113222561158914,
    96733459699698,87458595583875,117345124468491,112398127449903,111573394319172,119818573481718,
    117345478067904,109099996092312,114664914692052,97352035051266,94260162209712,114871022667720,
    83748649944927,109924428425109,118169456174883,107451483416316,97557891934119,115695555331968,
    88077371586216,101061729486777,105596107790280,99618973079460,108894089492259,114665116215105,
    106420992517893,113428266162066,114871224522546,116726801020650,82718108493702,111573242759142,
    114252698470293,109306103588754,110336845936428,103328918558631,111367134685119,114046640973669,
    111367134721977,108687729428397,105596157839223,147444155500155,104771675174823,100443405399945,
    147237996725883,112810042492752,164761060812351,106010486920773,110130837665583,107863346874237,
    109512212338539,108893987845986]
  let i := (1111112-(n+4*(-1))/9).toNat
  have lt : i≤1111112 := by unfold i; omega
  have eq : 9*((1111112:ℤ)-i)-4*(-1)=n := by unfold i; omega
  rw [← eq]
  exact finiteMask (-1) 1674358 (-1) 247 360 384 470 3308373 5220000 6331113 1111112 rows
    (by decide) (by decide +kernel) i lt (by omega)

private theorem through (n : ℤ) (lo : 0≤n) (hi : n≤10000000) (res : n%9=4 ∨ n%9=5) :
    ∃ a b c d : ℤ, n=a^3+b^3+c^3+d^3 ∧ a+b<0 ∧ a≠b ∧ 0<c+d :=
  res.elim (through4 n lo hi) (through5 n lo hi)

private theorem cubic (x : ℤ) : x^3%9=0 ∨ (x%3=1 ∧ x^3%9=1) ∨ (x%3=2 ∧ x^3%9=8) := by
  have he : x^3%9=(x%9)^3%9 := by simp only [pow_succ,pow_zero,Int.mul_emod,Int.emod_emod]
  rw [he]
  rcases show x%9=0 ∨ x%9=1 ∨ x%9=2 ∨ x%9=3 ∨ x%9=4 ∨ x%9=5 ∨ x%9=6 ∨ x%9=7 ∨ x%9=8
      by omega with u|u|u|u|u|u|u|u|u <;> rw [u] <;> norm_num <;> omega

private theorem rangeCube (x : ℤ) :
    (x^3+1)%9≤2 ∧ ((x^3+1)%9=2 → x%3=1) ∧ ((x^3+1)%9=0 → x%3=2) := by
  have h := cubic x
  omega

theorem nonsquare (a b c d n : ℤ) (eq : n=a^3+b^3+c^3+d^3) (res : n%9=4 ∨ n%9=5) :
    ¬ IsSquare ((a+b)*(-(c+d))) := by
  have pair : ((a+b)%3=1 ∧ (c+d)%3=1) ∨ ((a+b)%3=2 ∧ (c+d)%3=2) := by
    obtain ⟨ha,ra,sa⟩ := rangeCube a
    obtain ⟨hb,rb,sb⟩ := rangeCube b
    obtain ⟨hc,rc,sc⟩ := rangeCube c
    obtain ⟨hd,rd,sd⟩ := rangeCube d
    rcases res with h|h
    · have e := ra (by omega)
      have f := rb (by omega)
      have g := rc (by omega)
      have k := rd (by omega)
      exact .inr ⟨by omega,by omega⟩
    · have e := sa (by omega)
      have f := sb (by omega)
      have g := sc (by omega)
      have k := sd (by omega)
      exact .inl ⟨by omega,by omega⟩
  rintro ⟨x,hx⟩
  have e := congrArg (fun z : ℤ => z%3) hx
  rw [Int.mul_emod,Int.mul_emod x] at e
  rcases pair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,show (-(c+d))%3=2 by omega] at e
    rcases show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega with hi|hi|hi <;> rw [hi] at e <;> contradiction
  · rw [h₁,show (-(c+d))%3=1 by omega] at e
    rcases show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega with hi|hi|hi <;> rw [hi] at e <;> contradiction

private theorem primeLegs {l : ℕ} (pr : l.Prime) (m : l%4=1) :
    ∃ r s : ℤ, 0<s ∧ s<r ∧ (l:ℤ)=r^2+s^2 := by
  have : Fact l.Prime := ⟨pr⟩
  obtain ⟨a,b,ab⟩ := Nat.Prime.sq_add_sq (show l%4≠3 by omega)
  have ns (x : ℕ) (e : x^2=l) : False := by
    have dvd : x ∣ l := ⟨x,by rw [← e,pow_two]⟩
    have lt := pr.two_le
    rcases (Nat.dvd_prime pr).mp dvd with h|h <;> subst x <;> nlinarith
  have ha : 0<a := by
    by_contra! h
    exact ns b (by simpa [show a=0 by omega] using ab)
  have hb : 0<b := by
    by_contra! h
    exact ns a (by simpa [show b=0 by omega] using ab)
  have ne : a≠b := by
    intro e
    rw [e] at ab
    omega
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨b,a,by omega,by omega,by rw [add_comm]; exact_mod_cast ab.symm⟩
  · exact ⟨a,b,by omega,by omega,by exact_mod_cast ab.symm⟩

/-- Two pairs with sum p−q start with the same difference p+q. A nontrivial
Pythagorean rotation gives a representation with a larger first base. -/
theorem climbPrime (p q : ℤ) (hp : 0<p) (hq : 0<q) (l : ℕ) (pr : l.Prime)
    (m : l%4=1) (dv : (l:ℤ) ∣ p+q) :
    ∃ x y z w : ℤ, p<x ∧ x^3+y^3+z^3+w^3=2*(p^3-q^3) := by
  obtain ⟨r,s,hs,lt,eq⟩ := primeLegs pr m
  obtain ⟨h,e⟩ := dv
  have hh : 0<h := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(l:ℤ) by omega) bad
    omega
  rw [eq] at e
  let v := s*(r-s)*h
  let u := s*(r+s)*h
  have hv : 0<v := mul_pos (mul_pos hs (by omega)) hh
  refine ⟨p+v,-q-v,p-u,-q+u,by omega,?_⟩
  dsimp only [v,u]
  linear_combination (-6*(p-q)*s^2*h)*e

/-- Two integral linear substitutions apply when either base is a
multiple of five. No factor condition on the other base is needed. -/
theorem climbFive (p q : ℤ) (hp : 0<p) (hq : 0<q) (dv : 5 ∣ p ∨ 5 ∣ q) :
    ∃ x y z w : ℤ, p<x ∧ x^3+y^3+z^3+w^3=2*(p^3-q^3) := by
  rcases dv with ⟨r,he⟩ | ⟨r,he⟩
  · subst p
    exact ⟨26*r+3*q,-25*r-3*q,-12*r-q,3*r-q,by omega,by ring⟩
  · subst q
    exact ⟨3*p+25*r,p+12*r,p-3*r,-3*p-26*r,by omega,by ring⟩

private theorem tuples (a b c d k : ℤ) (e : a^3+b^3+c^3+d^3=k) :
    ![a,b,c,d] ∈ {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k} := by
  simpa [Fin.sum_univ_four,add_assoc] using e

private theorem whenMixed (a b c d k : ℤ) (res : k%9=4 ∨ k%9=5)
    (finite : {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}.Finite)
    (eq : a^3+b^3+c^3+d^3=k) (u : 0<a+b) (v : c+d<0) : a=b ∧ c=d := by
  by_contra bad
  have he : (max a b)^3+(min a b)^3+(max c d)^3+(min c d)^3=k := by
    rcases le_total a b with ha|ha <;> rcases le_total c d with hc|hc <;>
      simp only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,ha,hc] <;> linarith only [eq]
  have ns := nonsquare _ _ _ _ _ he.symm res
  rw [mul_neg,← neg_mul] at ns
  exact OMA.R_mo_478556_R1.pell_seed _ _ _ _ _ he (by omega) (by omega) (by omega) (by omega)
    (by omega) ns finite

/-- If one cube reaches the target, finiteness forces two repeated
pairs. The three remaining cubes have nonpositive sum, forcing a
negative pair. An unequal pair would immediately give a Pell orbit. -/
theorem repeated (k p a b c : ℤ) (pos : 0<k) (res : k%9=4 ∨ k%9=5)
    (finite : {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}.Finite)
    (eq : p^3+a^3+b^3+c^3=k) (large : k≤p^3) :
    ∃ q : ℤ, 0<q ∧ q<p ∧ p^3≤2*q^3 ∧ k=2*(p^3-q^3) := by
  have step (x y z : ℤ) (h : p^3+x^3+y^3+z^3=k) (neg : y^3+z^3<0) :
      ∃ q : ℤ, 0<q ∧ q<p ∧ p^3≤2*q^3 ∧ k=2*(p^3-q^3) := by
    have hy := pairSign _ _ neg
    have hz := pairSign (-p) (-x) (by linarith only [pos,h,neg])
    obtain ⟨hx,hyz⟩ := whenMixed p x y z k res finite h (by omega) hy
    subst x z
    have mono : StrictMono (fun i : ℤ => i^3) := Odd.strictMono_pow (by decide)
    refine ⟨-y,by omega,?_,?_,?_⟩
    · apply mono.lt_iff_lt.mp
      linarith only [h,pos]
    · linarith only [large,h]
    · linarith only [h]
  have ne : k≠p^3 := by
    intro h
    exact nonsquare p 0 0 0 k (by simpa using h) res ⟨0,by simp⟩
  rcases show b^3+c^3<0 ∨ a^3+c^3<0 ∨ a^3+b^3<0 by omega with h|h|h
  · exact step a b c eq h
  · exact step b a c (by linarith only [eq]) h
  · exact step c a b (by linarith only [eq]) h


/- These four rational substitutions were found by searching for
columns A and B with both sums of cubes equal to 2m³ and with
Σ Aᵢ²Bᵢ = Σ AᵢBᵢ² = 0. If p = rq + mh and B = rA modulo m,
the four forms (Aᵢp−Bᵢq)/m are integral. Swapping p and q and
negating the forms gives the other residue. At m=77 the output
has mixed pair sums. The other substitutions increase p. -/
set_option maxHeartbeats 1600000 in
theorem columnTest (p q k : ℤ) (hq : 0<q) (lt : q<p) (eq : k=2*(p^3-q^3))
    (res : k%9=4 ∨ k%9=5)
    (fin : {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}.Finite)
    (cap : ∀ a b c d : ℤ, a^3+b^3+c^3+d^3=k → a≤p) :
    ¬ ((77 ∣ p-36*q ∨ 77 ∣ q-36*p) ∨
      (133 ∣ p-30*q ∨ 133 ∣ q-30*p) ∨
      (157 ∣ p-24*q ∨ 157 ∣ q-24*p) ∨
      (229 ∣ p+70*q ∨ 229 ∣ q+70*p)) := by
  intro h
  rcases h with (⟨u,e⟩|⟨u,e⟩)|(⟨u,e⟩|⟨u,e⟩)|(⟨u,e⟩|⟨u,e⟩)|(⟨u,e⟩|⟨u,e⟩)
  · have hw : p=36*q+77*u := by omega
    have := whenMixed (41*u+18*q) (1290*u+587*q) (-1551*u-706*q) (1166*u+531*q) k res
      fin (by rw [eq,hw]; ring) (by omega) (by omega)
    omega
  · have hw : q=36*p+77*u := by omega
    have := whenMixed (-41*u-18*p) (-1290*u-587*p) (1551*u+706*p) (-1166*u-531*p) k res
      fin (by rw [eq,hw]; ring) (by omega) (by omega)
    omega
  · have hw : p=30*q+133*u := by omega
    have := cap (229*u+51*q) (-195*u-43*q) (24*u+5*q) (46*u+9*q)
      (by rw [eq,hw]; ring)
    omega
  · have hw : q=30*p+133*u := by omega
    have := cap (-46*u-9*p) (195*u+43*p) (-24*u-5*p) (-229*u-51*p)
      (by rw [eq,hw]; ring)
    omega
  · have hw : p=24*q+157*u := by omega
    have := cap (367*u+57*q) (-333*u-52*q) (-179*u-27*q) (99*u+14*q)
      (by rw [eq,hw]; ring)
    omega
  · have hw : q=24*p+157*u := by omega
    have := cap (333*u+52*p) (179*u+27*p) (-99*u-14*p) (-367*u-57*p)
      (by rw [eq,hw]; ring)
    omega
  · have hw : p=-70*q+229*u := by omega
    have := cap (699*u-211*q) (-683*u+206*q) (57*u-16*q) (97*u-31*q)
      (by rw [eq,hw]; ring)
    omega
  · have hw : q=-70*p+229*u := by omega
    have := cap (683*u-206*p) (-57*u+16*p) (-97*u+31*p) (-699*u+211*p)
      (by rw [eq,hw]; ring)
    omega

private theorem resDown (d a : ℤ)
    (res : (d^3*a)%9=4 ∨ (d^3*a)%9=5) : a%9=4 ∨ a%9=5 := by
  rw [Int.mul_emod] at res
  rcases cubic d with h|⟨_,h⟩|⟨_,h⟩ <;> rw [h] at res <;> omega

private theorem scale (d a : ℤ) (hd : 0<d)
    (h : {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = a}.Infinite) :
    {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = d^3*a}.Infinite := by
  let f (v : Fin 4 → ℤ) (i : Fin 4) := d*v i
  have inj : Function.Injective f := by
    intro v w eq
    funext i
    exact mul_left_cancel₀ hd.ne' (congrFun eq i)
  apply (h.image inj.injOn).mono
  rintro _ ⟨v,he,rfl⟩
  have hv : ∑ i, v i ^ 3 = a := he
  change ∑ i, (d*v i)^3 = d^3*a
  simp only [mul_pow,← Finset.mul_sum,hv]

/-- Choosing the least counterexample ensures that it has no
representation with a nontrivial common factor, in any ordering. -/
private theorem minimalBad (n : ℤ) (pos : 0<n) (res : n%9=4 ∨ n%9=5)
    (rep : {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = n}.Nonempty)
    (fin : {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = n}.Finite) :
    ∃ k : ℤ, 0<k ∧ (k%9=4 ∨ k%9=5) ∧
      {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}.Nonempty ∧
      {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}.Finite ∧
      ∀ d a b c e : ℤ, 1<d → k≠d^3*(a^3+b^3+c^3+e^3) := by
  classical
  let P (j : ℕ) := 0<(j:ℤ) ∧ ((j:ℤ)%9=4 ∨ (j:ℤ)%9=5) ∧
    {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (j:ℤ)}.Nonempty ∧
    {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (j:ℤ)}.Finite
  have ex : ∃ j, P j := by
    refine ⟨n.toNat,?_⟩
    dsimp only [P]
    rw [Int.toNat_of_nonneg pos.le]
    exact ⟨pos,res,rep,fin⟩
  let k : ℤ := Nat.find ex
  obtain ⟨hk,r,u,v⟩ := Nat.find_spec ex
  refine ⟨k,hk,r,u,v,?_⟩
  intro d a b c e hd eq
  let t := a^3+b^3+c^3+e^3
  have eq' : k=d^3*t := eq
  have pow : 1<d^3 := one_lt_pow₀ hd (by decide)
  have ht : 0<t := by
    by_contra! bad
    have neg := mul_nonpos_of_nonneg_of_nonpos (show 0≤d^3 by omega) bad
    omega
  have lt : t<k := by
    rw [eq']
    exact lt_mul_of_one_lt_left ht pow
  have small : P t.toNat := by
    dsimp only [P]
    rw [Int.toNat_of_nonneg ht.le]
    refine ⟨ht,resDown d t (by rw [← eq']; exact r),⟨_,tuples a b c e t rfl⟩,?_⟩
    by_contra inf
    have h := scale d t (by omega) inf
    rw [← eq'] at h
    exact h v
  have h := Nat.find_min' ex small
  omega

/-- In the absence of a repeated pair already crossing the threshold,
find one nonnegative difference x³−k that is a sum of three cubes. -/
def H1 : Prop := ∀ k : ℤ, 10000000<k → (k%9=4 ∨ k%9=5) →
    (∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k) →
    (∀ d a b c e : ℤ, 1<d → k≠d^3*(a^3+b^3+c^3+e^3)) →
    (¬ ∃ p q : ℤ, 0<q ∧ q<p ∧ p^3≤2*q^3 ∧ k=2*(p^3-q^3)) →
    ∃ x y z w : ℤ, k≤x^3 ∧ x^3-k=y^3+z^3+w^3

/-- In the residual repeated case, increase the first base once.
The inequality p³≤2q³ forces q/p to be at least 2^(-1/3). -/
def H2 : Prop := ∀ p q : ℤ, 0<q → q<p → p^3≤2*q^3 →
    10000000<2*(p^3-q^3) → (2*(p^3-q^3)%9=4 ∨ 2*(p^3-q^3)%9=5) →
    (∀ d : ℤ, 1<d → d ∣ p → ¬ d ∣ q) →
    (∀ l : ℕ, l.Prime → l%4=1 → ¬ (l:ℤ) ∣ p+q) →
    ¬ (5 ∣ p ∨ 5 ∣ q) →
    ¬ ((77 ∣ p-36*q ∨ 77 ∣ q-36*p) ∨
      (133 ∣ p-30*q ∨ 133 ∣ q-30*p) ∨
      (157 ∣ p-24*q ∨ 157 ∣ q-24*p) ∨
      (229 ∣ p+70*q ∨ 229 ∣ q+70*p)) →
    ∃ x y z w : ℤ, p<x ∧ x^3-2*(p^3-q^3)=y^3+z^3+w^3

theorem overThreshold (h₁ : H1) (k : ℤ) (large : 10000000<k)
    (res : k%9=4 ∨ k%9=5) (rep : {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}.Nonempty)
    (prim : ∀ d a b c e : ℤ, 1<d → k≠d^3*(a^3+b^3+c^3+e^3))
    (p : ℤ) (cap : ∀ a b c d : ℤ, a^3+b^3+c^3+d^3=k → a≤p) : k≤p^3 := by
  have mono : StrictMono (fun a : ℤ => a^3) := Odd.strictMono_pow (by decide)
  by_cases h : ∃ r s : ℤ, 0<s ∧ s<r ∧ r^3≤2*s^3 ∧ k=2*(r^3-s^3)
  · obtain ⟨r,s,_,_,hrs,he⟩ := h
    have ge := cap r r (-s) (-s) (by linarith only [he])
    exact le_trans (show k≤r^3 by omega) (mono.monotone ge)
  obtain ⟨v,hv⟩ := rep
  have hv' : v 0^3+v 1^3+v 2^3+v 3^3=k := by
    simpa only [Set.mem_ofPred_eq,Fin.sum_univ_four,add_assoc] using hv
  obtain ⟨x,y,z,w,hx,eq⟩ := h₁ k large res ⟨_,_,_,_,hv'⟩ prim h
  have ge := cap x (-y) (-z) (-w) (by linarith only [eq])
  exact le_trans hx (mono.monotone ge)

set_option maxHeartbeats 1400000 in
theorem allExceptional (h₁ : H1) (h₂ : H2) (n : ℤ) (lo : 0≤n) (r : n%9=4 ∨ n%9=5)
    (h : {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = n}.Nonempty) :
    {v : Fin 4 → ℤ | ∑ i, v i ^ 3 = n}.Infinite := by
  intro bad
  obtain ⟨k,pos,res,rep,fin,prim⟩ := minimalBad n (by omega) r h bad
  have large : 10000000<k := by
    by_contra! sm
    obtain ⟨a,b,c,d,e,ab,ne,cd⟩ := through k pos.le sm res
    exact ne (whenMixed c d a b _ res fin (by linarith only [e]) cd ab).2
  obtain ⟨v,hv,hmax⟩ := Set.exists_max_image _ (fun v : Fin 4 → ℤ => v 0) fin rep
  let p := v 0
  have cap (a b c d : ℤ) (he : a^3+b^3+c^3+d^3=k) : a≤p :=
    hmax _ (tuples a b c d k he)
  have he : p^3+v 1^3+v 2^3+v 3^3=k := by
    simpa only [p,Set.mem_ofPred_eq,Fin.sum_univ_four,add_assoc] using hv
  have ge := overThreshold h₁ k large res rep prim p cap
  obtain ⟨q,hq,lt,close,eq⟩ := repeated k p _ _ _ pos res fin he ge
  have cp (d : ℤ) (hd : 1<d) (hp : d ∣ p) (hq : d ∣ q) : False := by
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    apply prim d a a (-b) (-b) hd
    rw [eq,ha,hb]
    ring
  have stop (hh : ∃ x y z w : ℤ, p<x ∧ x^3+y^3+z^3+w^3=2*(p^3-q^3)) : False := by
    obtain ⟨x,y,z,w,g,e⟩ := hh
    exact g.not_ge (cap x y z w (e.trans eq.symm))
  have primes (l : ℕ) (pr : l.Prime) (m : l%4=1) (dv : (l:ℤ) ∣ p+q) : False :=
    stop (climbPrime p q (by omega) hq l pr m dv)
  have five (dv : 5 ∣ p ∨ 5 ∣ q) : False :=
    stop (climbFive p q (by omega) hq dv)
  have more := columnTest p q k hq lt eq res fin cap
  obtain ⟨x,y,z,w,g,e⟩ := h₂ p q hq lt close (by omega) (by omega) cp primes five more
  exact g.not_ge (cap x (-y) (-z) (-w) (by linarith only [eq,e]))

theorem main : H1 → H2 → OMA.R_mo_478556_R1.H2 := by
  intro h₁ h₂ n lo r h _
  exact allExceptional h₁ h₂ n lo r h

end OMA.R_mo_478556_R1_H2_R3
