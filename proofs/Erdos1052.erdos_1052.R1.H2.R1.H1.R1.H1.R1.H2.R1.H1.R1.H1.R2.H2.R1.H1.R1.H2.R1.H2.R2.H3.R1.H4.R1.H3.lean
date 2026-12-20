import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

/-!
Exclude the exact supports in the specified child of the H4 reduction. The
checked arithmetic blocks use the soundness theorem from the public parent.
-/

open Finset
open scoped BigOperators

namespace H4Without23
noncomputable section

private def support : Finset ℕ := {5, 11, 19, 31, 37}

private theorem sieve : ∀ r ∈ range 38, r.Prime → 3 < r →
    r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) →
    r ≠ 13 → r ≠ 23 → r ≠ 29 → r ∈ support := by decide +kernel

private theorem support_bound : ∀ r ∈ support, r ≤ 37 := by decide +kernel

private theorem exact_support {T : Finset ℕ}
    (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (closed : ∀ r ∈ T, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ T ∧ ¬ t*t ∣ r+1)
    (unique : ∀ t ∈ T, ∀ r ∈ T, ∀ u ∈ T, t ∣ r+1 → t ∣ u+1 → r = u)
    (h5 : 5 ∈ T) (h11 : 11 ∈ T) (h19 : 19 ∈ T) (no23 : 23 ∉ T)
    (h31 : 31 ∈ T) (h37 : 37 ∈ T) : T.filter (· ≤ 37) = support := by
  have no7 : 7 ∉ T := fun h ↦ (allowed 7 h).2.2 (by decide)
  have no13 : 13 ∉ T := fun h ↦
    no7 (closed 13 h 7 (by decide) (by decide) (by decide) (by decide)).1
  have no29 : 29 ∉ T := fun h ↦
    (by decide : (29 : ℕ) ≠ 19) (unique 5 h5 29 h 19 h19 (by decide) (by decide))
  have included : support ⊆ T := by
    intro r hr
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
  ext r
  constructor
  · intro hr
    obtain ⟨inT, small⟩ := mem_filter.mp hr
    obtain ⟨prime, large, excluded⟩ := allowed r inT
    exact sieve r (mem_range.mpr (by omega)) prime large excluded
      (fun e ↦ no13 (e ▸ inT)) (fun e ↦ no23 (e ▸ inT)) (fun e ↦ no29 (e ▸ inT))
  · intro hr
    exact mem_filter.mpr ⟨included hr, support_bound r hr⟩

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private def initial : State := (1751040, 1198615, [37, 31, 11], 37, 2)

private def Matches (T : Finset ℕ) (s : State) : Prop :=
  let prefixSet := T.filter (· ≤ s.2.2.2.1)
  0 < s.2.1 ∧ (s.1 : ℚ) / s.2.1 = (∏ r ∈ prefixSet, (1+1/(r:ℚ))) ∧
    s.2.2.1.Nodup ∧ s.2.2.1.toFinset =
      prefixSet.filter (fun t ↦ ∀ r ∈ prefixSet, ¬ t ∣ r+1) ∧
    s.2.2.2.2 = ∑ r ∈ prefixSet, (r+1).factorization 3

private def Dead (s : State) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) → Matches T s → False

private abbrev Branch := {s : State // Dead s}
private abbrev value {α : Type} {a b : α} (_ : a = b) : α := a
private abbrev choose {α : Type} (c : Bool) (yes no : α) : α :=
  Bool.rec (motive := fun _ ↦ α) no yes c

private theorem choose_cond {α : Type} (c : Bool) (yes no : α) :
    choose c yes no = cond c yes no := by cases c <;> rfl

private inductive Packed where
  | block (base width bits : Nat)
  | fork (pivot : Nat) (left right : Packed)

private def getPacked (data : Packed) (i : Nat) : Nat :=
  Packed.rec (motive := fun _ ↦ Nat → Nat)
    (fun base width bits j ↦
      Nat.add base (Nat.land (Nat.shiftRight bits (Nat.mul width (Nat.mod j 32))) (Nat.sub (Nat.pow 2 width) 1)))
    (fun pivot _ _ left right j ↦ choose (Nat.blt j pivot) (left j) (right j)) data i

private def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ ↦ α) (k 0) (fun t _ ↦ k (Nat.add t 1)) n

private def forceLabels {α : Type} (xs : List Nat) (k : List Nat → α) : α :=
  List.rec (motive := fun _ ↦ (List Nat → α) → α) (fun f ↦ f [])
    (fun x _ rest f ↦ forceNat x (fun t ↦ rest (fun ts ↦ f (t :: ts)))) xs k

private def forceState {α : Type} (s : State) (k : State → α) : α :=
  forceNat s.1 fun n ↦ forceNat s.2.1 fun d ↦ forceLabels s.2.2.1 fun ts ↦
    forceNat s.2.2.2.1 fun h ↦ forceNat s.2.2.2.2 fun sp ↦ k (n,d,ts,h,sp)

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

private theorem forceLabels_eq {α : Type} (xs : List Nat) (k : List Nat → α) :
    forceLabels xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change forceNat x (fun t ↦ forceLabels xs (fun ts ↦ k (t :: ts))) = _
    rw [forceNat_eq, ih]

private theorem forceState_eq {α : Type} (s : State) (k : State → α) : forceState s k = k s := by
  rcases s with ⟨n,d,ts,h,sp⟩
  simp only [forceState, forceLabels_eq, forceNat_eq]

private def leafTable : List (List (ℕ × ℕ) × ℕ) := [
  ([(5, 174767276562336014689105381549535006850), (11, 92348576734803156910437720073584357484), (23, 57611418444957355431884895564924685896), (31, 43931857243891850843581024386533386654), (47, 26917738897844927670412294014944976080), (53, 20379906385243563673315050399936466461), (71, 15338686134562993844228019178725085551), (107, 10569670444130353546521134866308769034), (127, 7812753119539416921239164667208795098), (191, 4622605929655618826270027722535968113), (383, 2809481507627397931116208184601096862), (431, 1567227689344458035081415660363787174), (647, 1086408179758062540314976810163613150), (863, 1000869896695977676271629966932609496), (971, 613793781256759118838067633175046190), (1151, 613793781256759118838067633175046190), (2591, 300672639714968100108648924294288130), (6143, 207230526990446887341872325539916105), (6911, 146922960515020148663829227434604175), (8191, 97391012581811984360551270476723085), (15551, 30929612792566190715360917462705855), (23327, 27442440581402059567310806347772855), (27647, 27442440581402059567310806347772855), (62207, 12359138719510146715542586764248301), (73727, 12359138719510146715542586764248301), (131071, 8205301232682284612718189700872224), (165887, 5089923117561388035599891903340166), (294911, 3865566697832805224427885978795676), (442367, 2504391653321070898198537114711937), (497663, 2378390313659866940700632709191895), (524287, 1968134759405263276224149048611541), (786431, 929675387698297750518049782767520), (995327, 410453624661066414098759504240543), (10616831, 62089056899133458111970322819518), (18874367, 26231759920825813609387034126216), (63700991, 6608313441690931879720900856758), (95551487, 4819767560098343707782363907122), (169869311, 2802726815539912816472857795986), (2147483647, 306577124506976665696137597112), (4076863487, 116429534472742255471632116304), (6115295231, 66773365127382343473703130146), (7247757311, 64773493371530627036809766143), (10871635967, 45978010228769494576014961083), (32614907903, 22529490011391929434839286276), (51539607551, 8543505809323576328058434724), (824633720831, 620693335790328864420210648), (3710851743743, 165058848993495661970334246), (7421703487487, 76081908669858954711959694), (16698832846847, 39927564158322192825438202), (26388279066623, 21587711724464707271377102), (66795331387391, 6117239126583749551309006), (79164837199871, 5591891068234922802742711), (4274901208793087, 99475046724262103882707), (108086391056891903, 3978302292898167339077), (2305843009213693951, 207787804231934988767), (17509995351216488447, 30699061124323293252), (55340232221128654847, 13208814891472755424), (70039981404865953791, 5831918701839882976), (83010348331692982271, 4933778616152326875), (1120639702477855260671, 366216754074089905), (31875973759370105192447, 14646863163113110), (226673591177742970257407, 1838709222864519), (195845982777569926302400511, 37269371916319)], 35184372088832),
  ([(5, 170723797819602640972025154192808533973), (11, 89696684832101398823261725293546442880), (23, 55484653651701490035238799870429623470), (31, 39888378501158477126500797029806913777), (47, 22874260155111553953332066658218503203), (53, 18253141591987698276668954705441404035), (71, 13211921341307128447581923484230023125), (107, 10497670594358670603405507585830405930), (127, 7740753269767733978123537386730431994), (191, 4550606079883935883154400442057605009), (383, 2495841136399753429623932028040905687), (431, 1480253511842482058212396726274241180), (647, 928870046924294733156002686454246392), (863, 928870046924294733156002686454246392), (971, 533793948177111404265148921315366201), (1151, 533793948177111404265148921315366201), (2591, 300153410029114617345791476614855015), (6143, 202211306693863220634288447708492242), (6911, 135230677218763944226245045061553001), (8191, 96871782895958501597693822797289970), (15551, 30410383106712707952503469783272740), (27647, 26923210895548576804453358668339740), (62207, 11596319798317993026902226911345604), (73727, 11596319798317993026902226911345604), (131071, 7339918422926480007958708932824438), (165887, 4224540307805583430840411135292380), (294911, 3346337011979322461570438299362561), (442367, 2480962125039769283249114932220913), (497663, 1859160627806384177843185029758780), (524287, 1596340663362028705287937684699492), (786431, 557881291655063179581838418855471), (995327, 410445701844814987660602103334405), (10616831, 38659528617831843162548140328494), (18874367, 23683938714441174758524008827023), (63700991, 6600390625439505441563499950620), (169869311, 2802231639524198659964851635192), (2147483647, 298654308255550227538736690974), (4076863487, 108506718221315817314231210166), (7247757311, 64758019121039555385327015985), (10871635967, 45482834213055338068008800289), (32614907903, 14606673759965491277438380138), (51539607551, 8528031558832504676575684566), (824633720831, 620689557897138170657528586), (3710851743743, 125517320076172356414049854), (7421703487487, 70497762774599899751866555), (16698832846847, 24453313667250541342688044), (26388279066623, 21066136640166025203256896), (66795331387391, 6113461233393055788626944), (79164837199871, 5591886150900211617966042), (4274901208793087, 95697153533568341200645), (108086391056891903, 3967281591011977426814), (2305843009213693951, 200409102204404657015), (17509995351216488447, 23320359096792961500), (55340232221128654847, 12299661608649560341), (70039981404865953791, 5830112863942423672), (83010348331692982271, 4931972778254867571), (1120639702477855260671, 364410916176630601), (31875973759370105192447, 14642465116602006), (226673591177742970257407, 1834311176353415), (195845982777569926302400511, 32871325405215)], 30786325577728),
  ([(5, 168597033026346775575379058498313471547), (11, 85653206089368025106181497936819970003), (23, 52832761748999731948062805090391708866), (31, 37761613707902611729854701335311851351), (47, 20747495361855688556685970963723440777), (53, 14209662849254324559588727348714931158), (71, 12886998942337482345316544027003872236), (107, 9168442598573754730501696127503550248), (127, 7102395627347570676198124412820891212), (191, 3912248437463772581228987468148064227), (383, 2423841286628070486508304747562542583), (431, 1166613140614837556720120569714050005), (647, 700767958758735095707073373125058871), (863, 615229675696650231663726529894055217), (1151, 528774727880527737557565043483942338), (2591, 228153560257431674230164196136491911), (6143, 201692077008009737871431000029059127), (6911, 130211456922180277518661167230129138), (8191, 88365390388210703742059833850933107), (27647, 21903990598964910096869480836915877), (73727, 11077090112464510264044779231912489), (131071, 6820688737072997245101261253391323), (165887, 3705310621952100667982963455859265), (294911, 2942499623576198405780761003862706), (442367, 2480954202223517856810957531314775), (524287, 1581324579064464079551412139778967), (786431, 542865207357498553845312873934946), (10616831, 38651605801580416724390739422356), (18874367, 23636016680031505144373200662625), (169869311, 2794308823272772221807450729054), (2147483647, 254410433139559809101826335999), (7247757311, 64262843105325398877320855191), (10871635967, 37560017961628899910607894151), (51539607551, 8433470472613608914357216875), (824633720831, 605215307406066519174778428), (3710851743743, 125513542182981662651367792), (7421703487487, 70493984881409205989184493), (26388279066623, 21066129261463997672925144), (79164837199871, 5591886149094373720506738), (108086391056891903, 3967279785174079967510), (2305843009213693951, 189388400318214744752), (55340232221128654847, 12299657210603049237), (83010348331692982271, 4920959581119228589), (31875973759370105192447, 14638067070090902), (226673591177742970257407, 1827828130014824), (195845982777569926302400511, 28473278894111)], 26388279066624),
  ([(5, 159932435720489546181635719188809899502), (11, 83526441296112159709535402242324907577), (23, 48789283006266358230982577733665235989), (31, 35109721805200853642678706555273936747), (47, 18095603459153930469509976183685526173), (53, 12082898055998459162942631654219868732), (71, 11557770946552566472412732568677016554), (107, 7041677805317889333855600433008487822), (127, 6788755256119926174705848256260700037), (191, 3598608066236128079736711311587873052), (383, 1785483644207907184582891773653001801), (431, 1094613290843154613604493289235686901), (863, 543229825924967288548099249415692113), (1151, 528255498194674254794707595804509223), (6143, 148153727177783959657245484276811922), (6911, 129692227236326794755803719550696023), (8191, 87846160702357220979202386171499992), (27647, 21384760913111427334012033157482762), (73727, 10211707302708705659285298463864703), (131071, 6057869815880843556460901400488626), (294911, 2942491700759946979342603602956568), (442367, 1961724516370035093953509851881660), (524287, 1581316656248212653113254738872829), (786431, 542857284541247127407155473028808), (18874367, 23635521504015790987865194501831), (2147483647, 246487616888133370944425429861), (7247757311, 56340026853898960719919949053), (51539607551, 8433466694720418220594534813), (824633720831, 510654221187170756956310737), (3710851743743, 110039291691910011168617634), (7421703487487, 55019734390337554506434335), (26388279066623, 21062351368273303910243082), (79164837199871, 5591878770392346190174986), (108086391056891903, 3962362450462895190841), (2305843009213693951, 189386594480317285448), (55340232221128654847, 12297851372705589933), (83010348331692982271, 4920955183072717485), (31875973759370105192447, 12832229172631598), (226673591177742970257407, 1823430083503720)], 21990232555520),
  ([(5, 142209395776690667876251620653692127383), (11, 74861843990254930315792062932821335532), (23, 46662518213010492834336482039170173563), (31, 31066243062467479925598479198547463870), (47, 14052124716420556752429748826959053296), (71, 9431006153296701075766636874181954128), (127, 6716755406348243231590220975782336933), (191, 3526608216464445136621084031109509948), (383, 1471843272980262683090615617092810626), (1151, 456255648422991311679080315326146119), (6143, 143134506881200292949661606445388059), (8191, 76153877406101016541618203798448818), (73727, 9692477616855222896427850784431588), (131071, 5538640130027360793603453721055511), (294911, 2423262014906464216485155923523453), (524287, 1557887127966911038163832556381805), (786431, 519427756259945512457733290537784), (18874367, 23627598687764364549707793595693), (2147483647, 198565582478463756793617265463), (51539607551, 8417992444229346569111784655), (824633720831, 510650443293980063193628675), (26388279066623, 15478205473014248950149943), (79164837199871, 5588100877201652427492924), (108086391056891903, 3962360644624997731537), (2305843009213693951, 184469259769132508779), (55340232221128654847, 7380516661520813264), (83010348331692982271, 4919149345175258181), (226673591177742970257407, 1819032036992616)], 17592186044416),
  ([(5, 105345472693589001001052700450537393369), (11, 57138804046456052010407964397703563413), (23, 37997920907153263440593142729666601518), (31, 28939478269211614528952383504052401444), (47, 11925359923164691355783653132463990870), (127, 5387527410563327358686409517455481251), (191, 2197380220679529263717272572782654266), (383, 1399843423208579739974988336614447522), (6143, 142615277195346810186804158765954944), (8191, 71134657109517349834034325967024955), (131071, 4673257320271556188843972953007725), (524287, 1557879205150659611725675155475667), (786431, 519419833443694086019575889631646), (2147483647, 198070406462749600285611104669), (51539607551, 7922816428515190061105623861), (824633720831, 495176192802908411710878517), (26388279066623, 15474427579823555187467881), (108086391056891903, 3954981942597467399785), (2305843009213693951, 184467453931235049475), (55340232221128654847, 7378710823623353960), (226673591177742970257407, 1814633990481512)], 13194139533312),
  ([(31, 20274880963354385135209044194548829399), (127, 3260762617307461962040313822960418825), (8191, 70615427423663867071176878287591840), (131071, 4154027634418073425986525273574610), (524287, 1038649519297176848868227476042552), (2147483647, 190147590211323162128210198531), (2305843009213693951, 177088751903704717723)], 8796093022208)
]

private abbrev publishedCount (rows : List (List (ℕ × ℕ) × ℕ)) (fr : List State) (s : State) :=
  value (FastSharp.runOf_eq 12 8 88 rows fr s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)

private abbrev checkedCount (fr : List State) (s : State) := publishedCount leafTable fr s

private theorem checked_of_count {fr : List State} {s : State} (h : checkedCount fr s ≠ 0)
    (rows : List (List (ℕ × ℕ) × ℕ)) (equal : rows = leafTable) :
    publishedCount rows fr s ≠ 0 := by
  subst rows
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certify (s : State) (fr : List State) (checked : checkedCount fr s ≠ 0)
    (children : ∀ child ∈ fr, Dead child) : Dead s := by
  intro p hp h400 hp3 far T allowed balance invariant
  have normalized : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-12)*3^8*(∏ r ∈ T, r) := by
    simpa only [show 3*4 = 12 by decide, show (9:ℕ)^4 = 3^8 by decide] using balance
  have data := BalanceProfile.extract (s := 12) (v := 8) (B := 2^88)
    hp h400 hp3 (by omega) far allowed normalized
  have cut := BalanceProfile.sharp_cuts (s := 12) (v := 8) (bits := 88) data (by decide)
  refine SharpCheck.run_sound data (by decide) cut fr ?_ 96
    s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ?_ invariant
  · intro state listed invariantChild
    exact children state listed p hp h400 hp3 far T allowed balance invariantChild
  · rw [← FastSharp.runOf_eq]
    have proof := checked_of_count checked
    unfold publishedCount value at proof
    apply proof
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def parents : Packed :=
  (.fork 384
  (.fork 192
  (.fork 96
  (.fork 32
  (.block 0 4 0x111117111111b8111131111111311110)
  (.fork 64
  (.block 1 6 0x100000000800001c30000000000000008c5000000007000)
  (.block 1 5 0x36d0800930000000000000a01c030000000040)))
  (.fork 128
  (.block 1 7 0x200000000004a00019802a4c2800008000002c2010000000000c000)
  (.fork 160
  (.block 1 7 0x6000000400000003420000000000010000000000608000000002983)
  (.block 1 8 0x3000000000000860029000002000000140600040201000000000009))))
  (.fork 288
  (.fork 224
  (.block 1 8 0x4000000000806040000000000000000070200000000000099000096000a08)
  (.fork 256
  (.block 1 5 0xa8412818a40080040c0000040001e50004002040)
  (.block 1 7 0x992a485040000001080407cf59b200c0f9e0e182030000000)))
  (.fork 320
  (.block 1 7 0x60000018142000000005000000000000040400000a808000)
  (.fork 352
  (.block 1 8 0x8f39001311100d00000000000702000000000000000000231d1b1a00170900)
  (.block 1 9 0x1801000000a00018000000000000000000000000004f40200000000003000000000)))))
  (.fork 576
  (.fork 480
  (.fork 416
  (.block 1 9 0x800000000000005ac0000000000000b18000000000000000000000018000480200)
  (.fork 448
  (.block 1 4 0x4000000b80000200000b0000300000)
  (.block 1 5 0x6080600006100000c5840048800000b10000)))
  (.fork 512
  (.block 1 5 0xcc9400000508040018830000028002001e701440)
  (.fork 544
  (.block 1 6 0x1430800000c000030a20708000008000002210000001c040)
  (.block 1 7 0x980000800000000000c002020200002000000082741810000017))))
  (.fork 672
  (.fork 608
  (.block 1 8 0x8908000000030000000000006d0000000300000000222000001d1b0000000002)
  (.fork 640
  (.block 1 8 0xc0000090000050000000000000b0300000000000400020000948f0200008b00)
  (.block 1 8 0x3000000c20100bf1d001b0200000009020000000000000000)))
  (.fork 736
  (.fork 704
  (.block 1 8 0xeb00040201000000e30000df00dd050200000000d5110000000d0700)
  (.block 1 9 0x1350080000009245c0000000000000050200000000000601))
  (.fork 768
  (.block 1 10 0xbd4080000000800000000000000000000005441100c00000000240001800)
  (.block 1 1 0x0))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def steps : Packed :=
  (.fork 384
  (.fork 192
  (.fork 96
  (.fork 32
  (.block 0 17 0x20082004001a080140038100400260011200380035000e200502010801e001a00110200c800c08020401a001000348008008720008040c4002400100c08021020040000)
  (.fork 64
  (.block 7 18 0x211000000fe8000c0002a7ffc03ff8000a200000006041f0000a07ff8000a080040ffe00019007e0fff00080001fc000007fe887fa00fe81ffa47fec10000001803fa03ff8000a)
  (.block 13 19 0x2ffec01fd007fc0000600fe81ffe800032fff78ffe847fd403fd003f603ff007fe801fa0000603ff0000100ffc2fff507ff6081e001fa01ff88ffe80001803fa80004100f23ffe8000000ff8)))
  (.fork 128
  (.block 13 19 0x8000203fe000030000401fea1ffe8000000475100f25ffd001fa03ffb2ffe800010bffb803f40000c9ffdc00031fffe0000807fec00034000100fe800018bffb807f500008021d0000300004)
  (.fork 160
  (.block 13 20 0x7f803ffa00ff84000100006000060bff700ff5007f400ff82fff70fffa03ff880001000060000403ffb00ff508003003f400006007f40fffa00000003f400ffa00006000040000027ff40007e17ff7)
  (.block 13 19 0xfe85ffdc1ffc0000403ff607fe000020047401ff001fd0000013ff400fea00fd17ffb8000407ff65ffdc01fa4fff601feb0000403fa07ffa00fe83fffc3ffd00ff80000c000100ffa97ff4))))
  (.fork 288
  (.fork 224
  (.block 13 19 0x1000000214400400012100013ffe8000301ffe03ffc03fd807fa0400000ff000fd85ffb800040fff001fd53ffb000045ffec0000003fa807f6040ea1ffdc000007ff8100ea041e003fa0807a)
  (.fork 256
  (.block 1025 19 0x808030101e0600c0a009001f2361e0313c04000013f02802013fc8f078187f0481e08000008f81600008060247c0b0381407028000003c0a008041f030060207c0c038149f014060200c04)
  (.block 13 19 0x803fe003fb80000100ee27fdc01fd007fa007e81000003fa000060bfee01fe8000307ffe4fff417fd4803f0107a03ffc27fd6803d04ff4300f3801f27fff5fffe8fffe03fd8083a04000)))
  (.fork 320
  (.block 13 18 0x7fe07ffe00fd0000600fd003f8000181ff901fe00ff8800001ff801fd01ffa000183ffa00fd81ff83fff800063fff80004000000ff60000000041ffe8fffa041da7ff700fd01ff8)
  (.fork 352
  (.block 13 19 0x4ffe8001f89ffa0bff4007e8bffd8bffa17ff400fec01fe10000000064000007fe407fc1ffff800084000007fc0000607ff40001003fa07ffa000000ffe83fff00ff74000007fe5000007fff)
  (.block 13 18 0x100ff40ffd807f43ffec0006bffdc000607fe07ffa000187ffa0001003f403fd0fffa0000003f403fd100770ffe003f5bffdc03f407fe0000407fe00ff50ffe8000400fd00000)))))
  (.fork 576
  (.fork 480
  (.fork 416
  (.block 13 18 0x41d403f401fd4000007fdc0ff5081d43ff6001e8407403fe403f403fdc0000201d8407507fd81ff8000101ff41ffd80ff43ffe8000003fd0fffa041d807f4bffd407f4000180ff8)
  (.fork 448
  (.block 13 19 0x807fd807fa003f401ff0000107ffd00000000fc01fd007fa400010000c0001007fa803f401fee01fd0000000ff4020ea03fdc0ffc0000400fe807fe003fa0000401fe81ffe80000007f4)
  (.block 13 20 0x1ffc00ffa00004007f6003f5000040047407ffa000060bff601ff801ff80000417ff500ff400ff400000007f407ffa00ff501ff800ff417ff4000061fffe0000400ff503ff880001003f403ffa00006)))
  (.fork 512
  (.block 17 19 0x100f00ffd03ffb003f207fe80ffd81ffb003f09ffe21ffd87ffb03ff67fffa0000801f803ff607fe80ffd83ffb01ff41fff41ffd800010107100004801e4000000ff4007e007fd003fa01ff8)
  (.fork 544
  (.block 19 18 0xfffec3ff41ffd07ff601fb807ee000003ff40000007ee07fc807ee0ffd07ff400fca07ee07fd807f000fb80ff2fffec00000ffc83ff207fc8fff401fbbfffb000004070000001ff2)
  (.block 19 19 0xffe801fb83ffa01ff28ffea03fc807f92000000fe007fc01ff901ff007fe803fc003f70106e07fe407fc03ffa007ee1ffe8fffec000001ff203fe40000001f70007f00fdcfffec0000003ee))))
  (.fork 672
  (.fork 608
  (.block 19 18 0x401de00783ffd0fff407fb8fff40ffb9fff4001fc0feefffec000003fc8fff43ffd00fee3ffd01fee7ffd0007ffffec000000fb87ff401fb9fffb401e03ff21ffc83ff001fb87ff4)
  (.fork 640
  (.block 17 18 0x3ffe8000207fd0107101fc0000207fd03ffa01fc803f0000083ff4801e40000ffff43ffa0ffd803f000008000001fc80000081d40ff42ffc80ff0101e01ff40ffd03ff41ffe81ff4)
  (.block 17 19 0x7ff001fc801f80000207fe80ffd00000007f207fe800000203a8bff000fe400000803b0807827fe407fd1fffe807f000fe0000080ffa0207800fe90ffdc01f901ff400fe400fc0000103ff4)))
  (.fork 736
  (.fork 704
  (.block 17 17 0x20392ffc01fe01ff403f807fc81fe040710238201d87fe80ff03ffb101d81fe01ff41ffa5ffc480ec3ff40ffa01fc40000207401f8101d0ffe87ff4803c8000200f23ff8)
  (.block 13 20 0x7ffa80001000060000400ff401ff403ff801ff40fffa000000007e003f403ff80fffa00ff4000000007e007f4003f40000607ff80000403ff600ff40bff40807a10ff6003f80000401ff600ff401074))
  (.fork 768
  (.block 7 15 0x1ff6fff03fd00803ff60000ffd1ffa02f41fe8fff000a3ff400280031ffa3ff67ff0ffe83fa1ff681efffe8ffa1ff4fff80057ffbfffe0029ffd9ffe)
  (.block 13 12 0xff8000))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def jobs : Packed :=
  (.fork 224
  (.fork 96
  (.fork 32
  (.block 4 7 0xa519fc78b0a1bc66d9cb458c16af083cb1e488119b3a44a871c34400)
  (.fork 64
  (.block 66 6 0x2806f5c5cca8c1daafb2eae18a79a57cb31a59960e54f493)
  (.block 63 7 0xc9af4ead19f359b982edfb73e852ad4eacc9b3a4468eedebe8301f80)))
  (.fork 160
  (.fork 128
  (.block 46 8 0xb2adafaaa5a9a89b9f9e9697100086075389948a928e918c5a8485697f838074)
  (.block 223 6 0xa278629a58e47de71438c6d769565858f4d2346247205002))
  (.fork 192
  (.block 208 7 0xaf5a6d0a5465408524048871e3417e240be24e8cbd1c29e3b5e69cb8)
  (.block 298 6 0xc2f821ba9b2d8a49e599c6c068d1995d15163d030b282105))))
  (.fork 352
  (.fork 288
  (.fork 256
  (.block 45 9 0xbbdbec9689e802b161a1d5aa953a352a8f4fa752e92a2773da65379d4f277367dcc2372f)
  (.block 417 7 0x80fdd396cdd9b22eb562b4660e284a9cf224084d8b283c6931c00308))
  (.fork 320
  (.block 477 6 0xd71cb4cef9aaa648cf8556e061c7da65751348c34a1401c6)
  (.block 521 6 0xda4a2abafcf0a679a588074c7196da3515925544cf04b284)))
  (.fork 416
  (.fork 384
  (.block 470 8 0x8903008e8c8d8a297d2c103215517f888187835279767c787372676f5456686e)
  (.block 476 8 0x8f968bb4a397b2b3ada4b1b0a6a9acaba29d9f999c90919592948e8c89090085))
  (.fork 448
  (.block 466 8 0xeeede3e7e8e6e5e4dee0ddbfc2000394dbd6dad9d4c6d1d3cfc8cacec4c5c1c0)
  (.block 413 9 0x164acd4aad58aa8026f4ba352a9345a050c33369acc434338f47e412e984a64b28)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets : Packed :=
  (.fork 224
  (.fork 96
  (.fork 32
  (.block 0 5 0xbda94a4e73946317bdce520c420c621042000000)
  (.fork 64
  (.block 23 5 0xf735acd6b2946107bdee5ad6b5a8e7294a318820)
  (.block 54 5 0xa52739ce717bdce7356a5252839ce63146108420)))
  (.fork 160
  (.fork 128
  (.block 79 6 0x8a186182081e79e75d61755340d34c30b2cb1030c2041040)
  (.block 113 5 0x9ce0f7bdce739c941ce6314a528c631884108400))
  (.fork 192
  (.block 132 6 0xaaaa279e79e692482079e79e79751445028a2071c7100000)
  (.block 174 5 0xce6d5ad2739420f7bdeb5a0a5290631084210400))))
  (.fork 352
  (.fork 288
  (.fork 256
  (.block 199 6 0xb2caeba2286179e79e69961861861348c2891c71c70c3000)
  (.block 243 5 0xa52949ce73842107358c5ad29421052906318400))
  (.fork 320
  (.block 263 5 0x9c610841ef7bdec620e7290842108420c6310000)
  (.block 282 5 0xcdab4946318c6318bdec6294a498c5294a508420)))
  (.fork 416
  (.fork 384
  (.block 307 6 0xa2696592492285f7995934103cf3c92071c71c7145101000)
  (.block 348 6 0x91f79e71a6595d65965534d34d249145038e34d34d345080))
  (.fork 448
  (.block 385 6 0x82075c71c71c6db6d95533082061861840c30c2041000000)
  (.block 417 6 0xb2cb2aa69a637df75d75d71c596596489206081041000)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def edges : Packed :=
  (.fork 224
  (.fork 96
  (.fork 32
  (.block 1 4 0x10101000112020010cab07040100002)
  (.fork 64
  (.block 1 6 0x410a751f80108124108308310a0c0001080004)
  (.block 1 5 0x38c2218354310620016100c85004040002000021)))
  (.fork 160
  (.fork 128
  (.block 1 7 0x81840a1840a0608080020008002040006ccda356578182b361325)
  (.block 1 6 0x105187231cb0a249454521461c89669c310530d38f001082))
  (.fork 192
  (.block 1 4 0x10d3126239780000001172356781023)
  (.block 1 6 0xf2cf4d76b6ba892061c40000014524d00c1082001100000))))
  (.fork 352
  (.fork 288
  (.fork 256
  (.block 1 8 0x300000100010200010102000000010403b3868788898a000301020203000103)
  (.block 1 4 0x2812310111cab7012223002320345328))
  (.fork 320
  (.block 1 4 0x78941143f345178950101ef564016123)
  (.block 1 7 0xbd7c1840b830e1010610578f68244a851237cfe0060e141010004286)))
  (.fork 416
  (.fork 384
  (.block 1 7 0x1c0410308601841a2c00202080010000000000405b122858c1a387dd)
  (.block 1 8 0x304000012130f09070898992d2e2f303132332a101112010002030000000014))
  (.fork 448
  (.block 1 8 0x100000f1004050203b4b3b1b212181913141516171000010003050602000002)
  (.block 1 8 0x20000d3cd090a080004050100)))))

private def splitLabels (labels : List Nat) (mask : Nat) : Nat × List Nat :=
  List.rec (motive := fun _ ↦ Nat → Nat × List Nat) (fun _ ↦ (1, []))
    (fun t _ rest m ↦ (fun p ↦ choose (Nat.testBit m 0) (Nat.mul t p.1, p.2) (p.1, t :: p.2))
      (rest (Nat.shiftRight m 1))) labels mask

private def nextState (s : State) (code : Nat) : State :=
  let ternary := Nat.land (Nat.shiftRight code 7) 7
  let parts := splitLabels s.2.2.1 (Nat.shiftRight code 10)
  let w := Nat.shiftLeft (Nat.mul (Nat.pow 3 ternary) parts.1) (Nat.land code 127)
  let q := Nat.sub w 1
  (Nat.mul s.1 w, Nat.mul s.2.1 q, q :: parts.2, q, Nat.add s.2.2.2.2 ternary)

private def pathAux (fuel i : Nat) : State :=
  Nat.rec (motive := fun _ ↦ Nat → State) (fun _ ↦ initial)
    (fun _ rest j ↦ choose (Nat.beq j 0) initial
      (nextState (rest (Nat.sub j (getPacked parents j))) (getPacked steps j))) fuel i

private def stateAt (i : Nat) : State := pathAux 64 (getPacked jobs i)

private def children (i : Nat) : List Nat :=
  let start := getPacked offsets i
  (List.range (Nat.sub (getPacked offsets (Nat.add i 1)) start)).map
    (fun k ↦ Nat.sub i (getPacked edges (Nat.add start k)))

private def orderedChildren (i : Nat) : Bool :=
  (children i).all (fun child ↦ Nat.blt child i)

private def frontier (i : Nat) : List State := (children i).map stateAt

private def forceFrontier {α : Type} (xs : List State) (k : List State → α) : α :=
  List.rec (motive := fun _ ↦ (List State → α) → α) (fun f ↦ f [])
    (fun x _ rest f ↦ forceState x (fun t ↦ rest (fun ts ↦ f (t :: ts)))) xs k

private theorem forceFrontier_eq {α : Type} (xs : List State) (k : List State → α) :
    forceFrontier xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change forceState x (fun t ↦ forceFrontier xs (fun ts ↦ k (t :: ts))) = _
    rw [forceState_eq, ih]

private abbrev evaluated (i : Nat) : Nat :=
  forceFrontier (frontier i) fun states ↦ forceState (stateAt i) fun s ↦ checkedCount states s

private theorem evaluated_eq (i : Nat) : evaluated i = checkedCount (frontier i) (stateAt i) := by
  rw [evaluated, forceFrontier_eq, forceState_eq]

private abbrev Valid (i : Nat) : Prop := evaluated i ≠ 0

private def CheckedRange (start size : Nat) : Prop :=
  Nat.rec (motive := fun _ ↦ Nat → Prop) (fun _ ↦ True)
    (fun _ rest i ↦ Valid i ∧ rest (i+1)) size start

private theorem range_zero (i : Nat) : CheckedRange i 0 := True.intro

private theorem range_succ {i n : Nat} (head : Valid i) (tail : CheckedRange (i+1) n) :
    CheckedRange i (n+1) := ⟨head, tail⟩

private theorem range_get {start size i : Nat} (facts : CheckedRange start size)
    (lo : start ≤ i) (hi : i < start+size) : Valid i := by
  induction size generalizing start with
  | zero => omega
  | succ n ih =>
    obtain ⟨head,tail⟩ := facts
    by_cases h : start = i
    · exact h ▸ head
    · exact ih tail (by omega) (by omega)

private theorem range_join {start left right : Nat} (first : CheckedRange start left)
    (rest : CheckedRange (start+left) right) : CheckedRange start (left+right) := by
  induction left generalizing start with
  | zero => simpa only [Nat.zero_add, Nat.add_zero] using rest
  | succ n ih =>
    obtain ⟨head,tail⟩ := first
    have h : start+(n+1) = start+1+n := by omega
    have next := ih tail (h ▸ rest)
    rw [show n+1+right = (n+right)+1 by omega]
    exact range_succ head next

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_links : (List.range 477).all orderedChildren = true := by decide +kernel

private theorem child_lt {i j : Nat} (hi : i < 477) (hj : j ∈ children i) : j < i :=
  TernaryCheck.blt_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp all_links i
    (List.mem_range.mpr hi)) j hj)

private theorem close_search (checked : CheckedRange 0 477) (i : Nat) (hi : i < 477) :
    Dead (stateAt i) := by
  induction i using Nat.strong_induction_on with
  | h i smaller =>
    have valid := range_get checked (Nat.zero_le i) hi
    change evaluated i ≠ 0 at valid
    rw [evaluated_eq] at valid
    apply certify (stateAt i) (frontier i) valid
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    exact smaller j (child_lt hi hj) ((child_lt hi hj).trans hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange0 : CheckedRange 0 24 := by
  refine (range_succ (i := 0) (n := 23) ?_
    (range_succ (i := 1) (n := 22) ?_
    (range_succ (i := 2) (n := 21) ?_
    (range_succ (i := 3) (n := 20) ?_
    (range_succ (i := 4) (n := 19) ?_
    (range_succ (i := 5) (n := 18) ?_
    (range_succ (i := 6) (n := 17) ?_
    (range_succ (i := 7) (n := 16) ?_
    (range_succ (i := 8) (n := 15) ?_
    (range_succ (i := 9) (n := 14) ?_
    (range_succ (i := 10) (n := 13) ?_
    (range_succ (i := 11) (n := 12) ?_
    (range_succ (i := 12) (n := 11) ?_
    (range_succ (i := 13) (n := 10) ?_
    (range_succ (i := 14) (n := 9) ?_
    (range_succ (i := 15) (n := 8) ?_
    (range_succ (i := 16) (n := 7) ?_
    (range_succ (i := 17) (n := 6) ?_
    (range_succ (i := 18) (n := 5) ?_
    (range_succ (i := 19) (n := 4) ?_
    (range_succ (i := 20) (n := 3) ?_
    (range_succ (i := 21) (n := 2) ?_
    (range_succ (i := 22) (n := 1) ?_
    (range_succ (i := 23) (n := 0) ?_
    (range_zero 24)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange24 : CheckedRange 24 24 := by
  refine (range_succ (i := 24) (n := 23) ?_
    (range_succ (i := 25) (n := 22) ?_
    (range_succ (i := 26) (n := 21) ?_
    (range_succ (i := 27) (n := 20) ?_
    (range_succ (i := 28) (n := 19) ?_
    (range_succ (i := 29) (n := 18) ?_
    (range_succ (i := 30) (n := 17) ?_
    (range_succ (i := 31) (n := 16) ?_
    (range_succ (i := 32) (n := 15) ?_
    (range_succ (i := 33) (n := 14) ?_
    (range_succ (i := 34) (n := 13) ?_
    (range_succ (i := 35) (n := 12) ?_
    (range_succ (i := 36) (n := 11) ?_
    (range_succ (i := 37) (n := 10) ?_
    (range_succ (i := 38) (n := 9) ?_
    (range_succ (i := 39) (n := 8) ?_
    (range_succ (i := 40) (n := 7) ?_
    (range_succ (i := 41) (n := 6) ?_
    (range_succ (i := 42) (n := 5) ?_
    (range_succ (i := 43) (n := 4) ?_
    (range_succ (i := 44) (n := 3) ?_
    (range_succ (i := 45) (n := 2) ?_
    (range_succ (i := 46) (n := 1) ?_
    (range_succ (i := 47) (n := 0) ?_
    (range_zero 48)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange48 : CheckedRange 48 24 := by
  refine (range_succ (i := 48) (n := 23) ?_
    (range_succ (i := 49) (n := 22) ?_
    (range_succ (i := 50) (n := 21) ?_
    (range_succ (i := 51) (n := 20) ?_
    (range_succ (i := 52) (n := 19) ?_
    (range_succ (i := 53) (n := 18) ?_
    (range_succ (i := 54) (n := 17) ?_
    (range_succ (i := 55) (n := 16) ?_
    (range_succ (i := 56) (n := 15) ?_
    (range_succ (i := 57) (n := 14) ?_
    (range_succ (i := 58) (n := 13) ?_
    (range_succ (i := 59) (n := 12) ?_
    (range_succ (i := 60) (n := 11) ?_
    (range_succ (i := 61) (n := 10) ?_
    (range_succ (i := 62) (n := 9) ?_
    (range_succ (i := 63) (n := 8) ?_
    (range_succ (i := 64) (n := 7) ?_
    (range_succ (i := 65) (n := 6) ?_
    (range_succ (i := 66) (n := 5) ?_
    (range_succ (i := 67) (n := 4) ?_
    (range_succ (i := 68) (n := 3) ?_
    (range_succ (i := 69) (n := 2) ?_
    (range_succ (i := 70) (n := 1) ?_
    (range_succ (i := 71) (n := 0) ?_
    (range_zero 72)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange72 : CheckedRange 72 24 := by
  refine (range_succ (i := 72) (n := 23) ?_
    (range_succ (i := 73) (n := 22) ?_
    (range_succ (i := 74) (n := 21) ?_
    (range_succ (i := 75) (n := 20) ?_
    (range_succ (i := 76) (n := 19) ?_
    (range_succ (i := 77) (n := 18) ?_
    (range_succ (i := 78) (n := 17) ?_
    (range_succ (i := 79) (n := 16) ?_
    (range_succ (i := 80) (n := 15) ?_
    (range_succ (i := 81) (n := 14) ?_
    (range_succ (i := 82) (n := 13) ?_
    (range_succ (i := 83) (n := 12) ?_
    (range_succ (i := 84) (n := 11) ?_
    (range_succ (i := 85) (n := 10) ?_
    (range_succ (i := 86) (n := 9) ?_
    (range_succ (i := 87) (n := 8) ?_
    (range_succ (i := 88) (n := 7) ?_
    (range_succ (i := 89) (n := 6) ?_
    (range_succ (i := 90) (n := 5) ?_
    (range_succ (i := 91) (n := 4) ?_
    (range_succ (i := 92) (n := 3) ?_
    (range_succ (i := 93) (n := 2) ?_
    (range_succ (i := 94) (n := 1) ?_
    (range_succ (i := 95) (n := 0) ?_
    (range_zero 96)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange96 : CheckedRange 96 24 := by
  refine (range_succ (i := 96) (n := 23) ?_
    (range_succ (i := 97) (n := 22) ?_
    (range_succ (i := 98) (n := 21) ?_
    (range_succ (i := 99) (n := 20) ?_
    (range_succ (i := 100) (n := 19) ?_
    (range_succ (i := 101) (n := 18) ?_
    (range_succ (i := 102) (n := 17) ?_
    (range_succ (i := 103) (n := 16) ?_
    (range_succ (i := 104) (n := 15) ?_
    (range_succ (i := 105) (n := 14) ?_
    (range_succ (i := 106) (n := 13) ?_
    (range_succ (i := 107) (n := 12) ?_
    (range_succ (i := 108) (n := 11) ?_
    (range_succ (i := 109) (n := 10) ?_
    (range_succ (i := 110) (n := 9) ?_
    (range_succ (i := 111) (n := 8) ?_
    (range_succ (i := 112) (n := 7) ?_
    (range_succ (i := 113) (n := 6) ?_
    (range_succ (i := 114) (n := 5) ?_
    (range_succ (i := 115) (n := 4) ?_
    (range_succ (i := 116) (n := 3) ?_
    (range_succ (i := 117) (n := 2) ?_
    (range_succ (i := 118) (n := 1) ?_
    (range_succ (i := 119) (n := 0) ?_
    (range_zero 120)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange120 : CheckedRange 120 24 := by
  refine (range_succ (i := 120) (n := 23) ?_
    (range_succ (i := 121) (n := 22) ?_
    (range_succ (i := 122) (n := 21) ?_
    (range_succ (i := 123) (n := 20) ?_
    (range_succ (i := 124) (n := 19) ?_
    (range_succ (i := 125) (n := 18) ?_
    (range_succ (i := 126) (n := 17) ?_
    (range_succ (i := 127) (n := 16) ?_
    (range_succ (i := 128) (n := 15) ?_
    (range_succ (i := 129) (n := 14) ?_
    (range_succ (i := 130) (n := 13) ?_
    (range_succ (i := 131) (n := 12) ?_
    (range_succ (i := 132) (n := 11) ?_
    (range_succ (i := 133) (n := 10) ?_
    (range_succ (i := 134) (n := 9) ?_
    (range_succ (i := 135) (n := 8) ?_
    (range_succ (i := 136) (n := 7) ?_
    (range_succ (i := 137) (n := 6) ?_
    (range_succ (i := 138) (n := 5) ?_
    (range_succ (i := 139) (n := 4) ?_
    (range_succ (i := 140) (n := 3) ?_
    (range_succ (i := 141) (n := 2) ?_
    (range_succ (i := 142) (n := 1) ?_
    (range_succ (i := 143) (n := 0) ?_
    (range_zero 144)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange144 : CheckedRange 144 24 := by
  refine (range_succ (i := 144) (n := 23) ?_
    (range_succ (i := 145) (n := 22) ?_
    (range_succ (i := 146) (n := 21) ?_
    (range_succ (i := 147) (n := 20) ?_
    (range_succ (i := 148) (n := 19) ?_
    (range_succ (i := 149) (n := 18) ?_
    (range_succ (i := 150) (n := 17) ?_
    (range_succ (i := 151) (n := 16) ?_
    (range_succ (i := 152) (n := 15) ?_
    (range_succ (i := 153) (n := 14) ?_
    (range_succ (i := 154) (n := 13) ?_
    (range_succ (i := 155) (n := 12) ?_
    (range_succ (i := 156) (n := 11) ?_
    (range_succ (i := 157) (n := 10) ?_
    (range_succ (i := 158) (n := 9) ?_
    (range_succ (i := 159) (n := 8) ?_
    (range_succ (i := 160) (n := 7) ?_
    (range_succ (i := 161) (n := 6) ?_
    (range_succ (i := 162) (n := 5) ?_
    (range_succ (i := 163) (n := 4) ?_
    (range_succ (i := 164) (n := 3) ?_
    (range_succ (i := 165) (n := 2) ?_
    (range_succ (i := 166) (n := 1) ?_
    (range_succ (i := 167) (n := 0) ?_
    (range_zero 168)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange168 : CheckedRange 168 24 := by
  refine (range_succ (i := 168) (n := 23) ?_
    (range_succ (i := 169) (n := 22) ?_
    (range_succ (i := 170) (n := 21) ?_
    (range_succ (i := 171) (n := 20) ?_
    (range_succ (i := 172) (n := 19) ?_
    (range_succ (i := 173) (n := 18) ?_
    (range_succ (i := 174) (n := 17) ?_
    (range_succ (i := 175) (n := 16) ?_
    (range_succ (i := 176) (n := 15) ?_
    (range_succ (i := 177) (n := 14) ?_
    (range_succ (i := 178) (n := 13) ?_
    (range_succ (i := 179) (n := 12) ?_
    (range_succ (i := 180) (n := 11) ?_
    (range_succ (i := 181) (n := 10) ?_
    (range_succ (i := 182) (n := 9) ?_
    (range_succ (i := 183) (n := 8) ?_
    (range_succ (i := 184) (n := 7) ?_
    (range_succ (i := 185) (n := 6) ?_
    (range_succ (i := 186) (n := 5) ?_
    (range_succ (i := 187) (n := 4) ?_
    (range_succ (i := 188) (n := 3) ?_
    (range_succ (i := 189) (n := 2) ?_
    (range_succ (i := 190) (n := 1) ?_
    (range_succ (i := 191) (n := 0) ?_
    (range_zero 192)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange192 : CheckedRange 192 24 := by
  refine (range_succ (i := 192) (n := 23) ?_
    (range_succ (i := 193) (n := 22) ?_
    (range_succ (i := 194) (n := 21) ?_
    (range_succ (i := 195) (n := 20) ?_
    (range_succ (i := 196) (n := 19) ?_
    (range_succ (i := 197) (n := 18) ?_
    (range_succ (i := 198) (n := 17) ?_
    (range_succ (i := 199) (n := 16) ?_
    (range_succ (i := 200) (n := 15) ?_
    (range_succ (i := 201) (n := 14) ?_
    (range_succ (i := 202) (n := 13) ?_
    (range_succ (i := 203) (n := 12) ?_
    (range_succ (i := 204) (n := 11) ?_
    (range_succ (i := 205) (n := 10) ?_
    (range_succ (i := 206) (n := 9) ?_
    (range_succ (i := 207) (n := 8) ?_
    (range_succ (i := 208) (n := 7) ?_
    (range_succ (i := 209) (n := 6) ?_
    (range_succ (i := 210) (n := 5) ?_
    (range_succ (i := 211) (n := 4) ?_
    (range_succ (i := 212) (n := 3) ?_
    (range_succ (i := 213) (n := 2) ?_
    (range_succ (i := 214) (n := 1) ?_
    (range_succ (i := 215) (n := 0) ?_
    (range_zero 216)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange216 : CheckedRange 216 24 := by
  refine (range_succ (i := 216) (n := 23) ?_
    (range_succ (i := 217) (n := 22) ?_
    (range_succ (i := 218) (n := 21) ?_
    (range_succ (i := 219) (n := 20) ?_
    (range_succ (i := 220) (n := 19) ?_
    (range_succ (i := 221) (n := 18) ?_
    (range_succ (i := 222) (n := 17) ?_
    (range_succ (i := 223) (n := 16) ?_
    (range_succ (i := 224) (n := 15) ?_
    (range_succ (i := 225) (n := 14) ?_
    (range_succ (i := 226) (n := 13) ?_
    (range_succ (i := 227) (n := 12) ?_
    (range_succ (i := 228) (n := 11) ?_
    (range_succ (i := 229) (n := 10) ?_
    (range_succ (i := 230) (n := 9) ?_
    (range_succ (i := 231) (n := 8) ?_
    (range_succ (i := 232) (n := 7) ?_
    (range_succ (i := 233) (n := 6) ?_
    (range_succ (i := 234) (n := 5) ?_
    (range_succ (i := 235) (n := 4) ?_
    (range_succ (i := 236) (n := 3) ?_
    (range_succ (i := 237) (n := 2) ?_
    (range_succ (i := 238) (n := 1) ?_
    (range_succ (i := 239) (n := 0) ?_
    (range_zero 240)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange240 : CheckedRange 240 24 := by
  refine (range_succ (i := 240) (n := 23) ?_
    (range_succ (i := 241) (n := 22) ?_
    (range_succ (i := 242) (n := 21) ?_
    (range_succ (i := 243) (n := 20) ?_
    (range_succ (i := 244) (n := 19) ?_
    (range_succ (i := 245) (n := 18) ?_
    (range_succ (i := 246) (n := 17) ?_
    (range_succ (i := 247) (n := 16) ?_
    (range_succ (i := 248) (n := 15) ?_
    (range_succ (i := 249) (n := 14) ?_
    (range_succ (i := 250) (n := 13) ?_
    (range_succ (i := 251) (n := 12) ?_
    (range_succ (i := 252) (n := 11) ?_
    (range_succ (i := 253) (n := 10) ?_
    (range_succ (i := 254) (n := 9) ?_
    (range_succ (i := 255) (n := 8) ?_
    (range_succ (i := 256) (n := 7) ?_
    (range_succ (i := 257) (n := 6) ?_
    (range_succ (i := 258) (n := 5) ?_
    (range_succ (i := 259) (n := 4) ?_
    (range_succ (i := 260) (n := 3) ?_
    (range_succ (i := 261) (n := 2) ?_
    (range_succ (i := 262) (n := 1) ?_
    (range_succ (i := 263) (n := 0) ?_
    (range_zero 264)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange264 : CheckedRange 264 24 := by
  refine (range_succ (i := 264) (n := 23) ?_
    (range_succ (i := 265) (n := 22) ?_
    (range_succ (i := 266) (n := 21) ?_
    (range_succ (i := 267) (n := 20) ?_
    (range_succ (i := 268) (n := 19) ?_
    (range_succ (i := 269) (n := 18) ?_
    (range_succ (i := 270) (n := 17) ?_
    (range_succ (i := 271) (n := 16) ?_
    (range_succ (i := 272) (n := 15) ?_
    (range_succ (i := 273) (n := 14) ?_
    (range_succ (i := 274) (n := 13) ?_
    (range_succ (i := 275) (n := 12) ?_
    (range_succ (i := 276) (n := 11) ?_
    (range_succ (i := 277) (n := 10) ?_
    (range_succ (i := 278) (n := 9) ?_
    (range_succ (i := 279) (n := 8) ?_
    (range_succ (i := 280) (n := 7) ?_
    (range_succ (i := 281) (n := 6) ?_
    (range_succ (i := 282) (n := 5) ?_
    (range_succ (i := 283) (n := 4) ?_
    (range_succ (i := 284) (n := 3) ?_
    (range_succ (i := 285) (n := 2) ?_
    (range_succ (i := 286) (n := 1) ?_
    (range_succ (i := 287) (n := 0) ?_
    (range_zero 288)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange288 : CheckedRange 288 24 := by
  refine (range_succ (i := 288) (n := 23) ?_
    (range_succ (i := 289) (n := 22) ?_
    (range_succ (i := 290) (n := 21) ?_
    (range_succ (i := 291) (n := 20) ?_
    (range_succ (i := 292) (n := 19) ?_
    (range_succ (i := 293) (n := 18) ?_
    (range_succ (i := 294) (n := 17) ?_
    (range_succ (i := 295) (n := 16) ?_
    (range_succ (i := 296) (n := 15) ?_
    (range_succ (i := 297) (n := 14) ?_
    (range_succ (i := 298) (n := 13) ?_
    (range_succ (i := 299) (n := 12) ?_
    (range_succ (i := 300) (n := 11) ?_
    (range_succ (i := 301) (n := 10) ?_
    (range_succ (i := 302) (n := 9) ?_
    (range_succ (i := 303) (n := 8) ?_
    (range_succ (i := 304) (n := 7) ?_
    (range_succ (i := 305) (n := 6) ?_
    (range_succ (i := 306) (n := 5) ?_
    (range_succ (i := 307) (n := 4) ?_
    (range_succ (i := 308) (n := 3) ?_
    (range_succ (i := 309) (n := 2) ?_
    (range_succ (i := 310) (n := 1) ?_
    (range_succ (i := 311) (n := 0) ?_
    (range_zero 312)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange312 : CheckedRange 312 24 := by
  refine (range_succ (i := 312) (n := 23) ?_
    (range_succ (i := 313) (n := 22) ?_
    (range_succ (i := 314) (n := 21) ?_
    (range_succ (i := 315) (n := 20) ?_
    (range_succ (i := 316) (n := 19) ?_
    (range_succ (i := 317) (n := 18) ?_
    (range_succ (i := 318) (n := 17) ?_
    (range_succ (i := 319) (n := 16) ?_
    (range_succ (i := 320) (n := 15) ?_
    (range_succ (i := 321) (n := 14) ?_
    (range_succ (i := 322) (n := 13) ?_
    (range_succ (i := 323) (n := 12) ?_
    (range_succ (i := 324) (n := 11) ?_
    (range_succ (i := 325) (n := 10) ?_
    (range_succ (i := 326) (n := 9) ?_
    (range_succ (i := 327) (n := 8) ?_
    (range_succ (i := 328) (n := 7) ?_
    (range_succ (i := 329) (n := 6) ?_
    (range_succ (i := 330) (n := 5) ?_
    (range_succ (i := 331) (n := 4) ?_
    (range_succ (i := 332) (n := 3) ?_
    (range_succ (i := 333) (n := 2) ?_
    (range_succ (i := 334) (n := 1) ?_
    (range_succ (i := 335) (n := 0) ?_
    (range_zero 336)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange336 : CheckedRange 336 24 := by
  refine (range_succ (i := 336) (n := 23) ?_
    (range_succ (i := 337) (n := 22) ?_
    (range_succ (i := 338) (n := 21) ?_
    (range_succ (i := 339) (n := 20) ?_
    (range_succ (i := 340) (n := 19) ?_
    (range_succ (i := 341) (n := 18) ?_
    (range_succ (i := 342) (n := 17) ?_
    (range_succ (i := 343) (n := 16) ?_
    (range_succ (i := 344) (n := 15) ?_
    (range_succ (i := 345) (n := 14) ?_
    (range_succ (i := 346) (n := 13) ?_
    (range_succ (i := 347) (n := 12) ?_
    (range_succ (i := 348) (n := 11) ?_
    (range_succ (i := 349) (n := 10) ?_
    (range_succ (i := 350) (n := 9) ?_
    (range_succ (i := 351) (n := 8) ?_
    (range_succ (i := 352) (n := 7) ?_
    (range_succ (i := 353) (n := 6) ?_
    (range_succ (i := 354) (n := 5) ?_
    (range_succ (i := 355) (n := 4) ?_
    (range_succ (i := 356) (n := 3) ?_
    (range_succ (i := 357) (n := 2) ?_
    (range_succ (i := 358) (n := 1) ?_
    (range_succ (i := 359) (n := 0) ?_
    (range_zero 360)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange360 : CheckedRange 360 24 := by
  refine (range_succ (i := 360) (n := 23) ?_
    (range_succ (i := 361) (n := 22) ?_
    (range_succ (i := 362) (n := 21) ?_
    (range_succ (i := 363) (n := 20) ?_
    (range_succ (i := 364) (n := 19) ?_
    (range_succ (i := 365) (n := 18) ?_
    (range_succ (i := 366) (n := 17) ?_
    (range_succ (i := 367) (n := 16) ?_
    (range_succ (i := 368) (n := 15) ?_
    (range_succ (i := 369) (n := 14) ?_
    (range_succ (i := 370) (n := 13) ?_
    (range_succ (i := 371) (n := 12) ?_
    (range_succ (i := 372) (n := 11) ?_
    (range_succ (i := 373) (n := 10) ?_
    (range_succ (i := 374) (n := 9) ?_
    (range_succ (i := 375) (n := 8) ?_
    (range_succ (i := 376) (n := 7) ?_
    (range_succ (i := 377) (n := 6) ?_
    (range_succ (i := 378) (n := 5) ?_
    (range_succ (i := 379) (n := 4) ?_
    (range_succ (i := 380) (n := 3) ?_
    (range_succ (i := 381) (n := 2) ?_
    (range_succ (i := 382) (n := 1) ?_
    (range_succ (i := 383) (n := 0) ?_
    (range_zero 384)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange384 : CheckedRange 384 24 := by
  refine (range_succ (i := 384) (n := 23) ?_
    (range_succ (i := 385) (n := 22) ?_
    (range_succ (i := 386) (n := 21) ?_
    (range_succ (i := 387) (n := 20) ?_
    (range_succ (i := 388) (n := 19) ?_
    (range_succ (i := 389) (n := 18) ?_
    (range_succ (i := 390) (n := 17) ?_
    (range_succ (i := 391) (n := 16) ?_
    (range_succ (i := 392) (n := 15) ?_
    (range_succ (i := 393) (n := 14) ?_
    (range_succ (i := 394) (n := 13) ?_
    (range_succ (i := 395) (n := 12) ?_
    (range_succ (i := 396) (n := 11) ?_
    (range_succ (i := 397) (n := 10) ?_
    (range_succ (i := 398) (n := 9) ?_
    (range_succ (i := 399) (n := 8) ?_
    (range_succ (i := 400) (n := 7) ?_
    (range_succ (i := 401) (n := 6) ?_
    (range_succ (i := 402) (n := 5) ?_
    (range_succ (i := 403) (n := 4) ?_
    (range_succ (i := 404) (n := 3) ?_
    (range_succ (i := 405) (n := 2) ?_
    (range_succ (i := 406) (n := 1) ?_
    (range_succ (i := 407) (n := 0) ?_
    (range_zero 408)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange408 : CheckedRange 408 24 := by
  refine (range_succ (i := 408) (n := 23) ?_
    (range_succ (i := 409) (n := 22) ?_
    (range_succ (i := 410) (n := 21) ?_
    (range_succ (i := 411) (n := 20) ?_
    (range_succ (i := 412) (n := 19) ?_
    (range_succ (i := 413) (n := 18) ?_
    (range_succ (i := 414) (n := 17) ?_
    (range_succ (i := 415) (n := 16) ?_
    (range_succ (i := 416) (n := 15) ?_
    (range_succ (i := 417) (n := 14) ?_
    (range_succ (i := 418) (n := 13) ?_
    (range_succ (i := 419) (n := 12) ?_
    (range_succ (i := 420) (n := 11) ?_
    (range_succ (i := 421) (n := 10) ?_
    (range_succ (i := 422) (n := 9) ?_
    (range_succ (i := 423) (n := 8) ?_
    (range_succ (i := 424) (n := 7) ?_
    (range_succ (i := 425) (n := 6) ?_
    (range_succ (i := 426) (n := 5) ?_
    (range_succ (i := 427) (n := 4) ?_
    (range_succ (i := 428) (n := 3) ?_
    (range_succ (i := 429) (n := 2) ?_
    (range_succ (i := 430) (n := 1) ?_
    (range_succ (i := 431) (n := 0) ?_
    (range_zero 432)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange432 : CheckedRange 432 24 := by
  refine (range_succ (i := 432) (n := 23) ?_
    (range_succ (i := 433) (n := 22) ?_
    (range_succ (i := 434) (n := 21) ?_
    (range_succ (i := 435) (n := 20) ?_
    (range_succ (i := 436) (n := 19) ?_
    (range_succ (i := 437) (n := 18) ?_
    (range_succ (i := 438) (n := 17) ?_
    (range_succ (i := 439) (n := 16) ?_
    (range_succ (i := 440) (n := 15) ?_
    (range_succ (i := 441) (n := 14) ?_
    (range_succ (i := 442) (n := 13) ?_
    (range_succ (i := 443) (n := 12) ?_
    (range_succ (i := 444) (n := 11) ?_
    (range_succ (i := 445) (n := 10) ?_
    (range_succ (i := 446) (n := 9) ?_
    (range_succ (i := 447) (n := 8) ?_
    (range_succ (i := 448) (n := 7) ?_
    (range_succ (i := 449) (n := 6) ?_
    (range_succ (i := 450) (n := 5) ?_
    (range_succ (i := 451) (n := 4) ?_
    (range_succ (i := 452) (n := 3) ?_
    (range_succ (i := 453) (n := 2) ?_
    (range_succ (i := 454) (n := 1) ?_
    (range_succ (i := 455) (n := 0) ?_
    (range_zero 456)))))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange456 : CheckedRange 456 21 := by
  refine (range_succ (i := 456) (n := 20) ?_
    (range_succ (i := 457) (n := 19) ?_
    (range_succ (i := 458) (n := 18) ?_
    (range_succ (i := 459) (n := 17) ?_
    (range_succ (i := 460) (n := 16) ?_
    (range_succ (i := 461) (n := 15) ?_
    (range_succ (i := 462) (n := 14) ?_
    (range_succ (i := 463) (n := 13) ?_
    (range_succ (i := 464) (n := 12) ?_
    (range_succ (i := 465) (n := 11) ?_
    (range_succ (i := 466) (n := 10) ?_
    (range_succ (i := 467) (n := 9) ?_
    (range_succ (i := 468) (n := 8) ?_
    (range_succ (i := 469) (n := 7) ?_
    (range_succ (i := 470) (n := 6) ?_
    (range_succ (i := 471) (n := 5) ?_
    (range_succ (i := 472) (n := 4) ?_
    (range_succ (i := 473) (n := 3) ?_
    (range_succ (i := 474) (n := 2) ?_
    (range_succ (i := 475) (n := 1) ?_
    (range_succ (i := 476) (n := 0) ?_
    (range_zero 477))))))))))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificates : CheckedRange 0 477 := by
  exact (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join checkedRange0 checkedRange24) checkedRange48) checkedRange72) checkedRange96) checkedRange120) checkedRange144) checkedRange168) checkedRange192) checkedRange216) checkedRange240) checkedRange264) checkedRange288) checkedRange312) checkedRange336) checkedRange360) checkedRange384) checkedRange408) checkedRange432) checkedRange456)

private def MatchesSet (K : Finset ℕ) (s : State) : Prop :=
  0 < s.2.1 ∧ (s.1 : ℚ) / s.2.1 = (∏ r ∈ K, (1+1/(r:ℚ))) ∧
    s.2.2.1.Nodup ∧ s.2.2.1.toFinset = K.filter (fun t ↦ ∀ r ∈ K, ¬ t ∣ r+1) ∧
    s.2.2.2.2 = ∑ r ∈ K, (r+1).factorization 3

private theorem from_exact_support {T S : Finset ℕ} {s : State}
    (fixed : T.filter (· ≤ s.2.2.2.1) = S) (checked : MatchesSet S s) : Matches T s := by
  change MatchesSet (T.filter (· ≤ s.2.2.2.1)) s
  rwa [fixed]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem from_checks (checks : CheckedRange 0 477) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := by
  intro p hp h400 hp3 far T allowed balance w listed equal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have state_eq : stateAt 470 = (160861782728152349870653440, 100539908851162041348455555, [1531, 487, 257, 127, 73, 47], 1531, 5) := by decide +kernel
    have excluded : Dead (160861782728152349870653440, 100539908851162041348455555, [1531, 487, 257, 127, 73, 47], 1531, 5) := state_eq ▸ close_search checks 470 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 250 = (78140400863757289390080, 48804912713320176527015, [487, 383, 191, 127, 73, 47, 43], 487, 5) := by decide +kernel
    have excluded : Dead (78140400863757289390080, 48804912713320176527015, [487, 383, 191, 127, 73, 47, 43], 487, 5) := state_eq ▸ close_search checks 250 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 236 = (360090971122814711375572500480, 224805522757681122107459309195, [1951, 1531, 751, 191, 127, 73, 43], 1951, 5) := by decide +kernel
    have excluded : Dead (360090971122814711375572500480, 224805522757681122107459309195, [1951, 1531, 751, 191, 127, 73, 43], 1951, 5) := state_eq ▸ close_search checks 236 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 234 = (845623469071200121386078044160, 528079810762917776841868792435, [4583, 1531, 751, 127, 73, 61, 43], 4583, 6) := by decide +kernel
    have excluded : Dead (845623469071200121386078044160, 528079810762917776841868792435, [4583, 1531, 751, 127, 73, 61, 43], 4583, 6) := state_eq ▸ close_search checks 234 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 15 = (469112614048235520, 293329566007342535, [383, 73, 71, 61, 47, 43], 383, 6) := by decide +kernel
    have excluded : Dead (469112614048235520, 293329566007342535, [383, 73, 71, 61, 47, 43], 383, 6) := state_eq ▸ close_search checks 15 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 251 = (245309619105074113413120, 153429817996084579595195, [1531, 191, 127, 73, 61, 47, 43], 1531, 5) := by decide +kernel
    have excluded : Dead (245309619105074113413120, 153429817996084579595195, [1531, 191, 127, 73, 61, 47, 43], 1531, 5) := state_eq ▸ close_search checks 251 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 233 = (7115492039477605008836755382599680, 4443061767395095505129231758527895, [6277, 6143, 1531, 751, 191, 127, 61], 6277, 6) := by decide +kernel
    have excluded : Dead (7115492039477605008836755382599680, 4443061767395095505129231758527895, [6277, 6143, 1531, 751, 191, 127, 61], 6277, 6) := state_eq ▸ close_search checks 233 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 235 = (540136456684222067063358750720, 337265897033179212920826959515, [2927, 1531, 751, 191, 127, 73, 43], 2927, 6) := by decide +kernel
    have excluded : Dead (540136456684222067063358750720, 337265897033179212920826959515, [2927, 1531, 751, 191, 127, 73, 43], 2927, 6) := state_eq ▸ close_search checks 235 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 474 = (174094068232897637918485230765208355639132160, 108719239075967866862672156830280593715354815, [6091, 6007, 4111, 3061, 73, 61], 6091, 6) := by decide +kernel
    have excluded : Dead (174094068232897637918485230765208355639132160, 108719239075967866862672156830280593715354815, [6091, 6007, 4111, 3061, 73, 61], 6091, 6) := state_eq ▸ close_search checks 474 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 120 = (6716583822696358022645199384084480, 4193924915499261320778482711710345, [6091, 6007, 383, 191, 73, 61, 43], 6091, 6) := by decide +kernel
    have excluded : Dead (6716583822696358022645199384084480, 4193924915499261320778482711710345, [6091, 6007, 383, 191, 73, 61, 43], 6091, 6) := state_eq ▸ close_search checks 120 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 253 = (118441312609240111393013760, 73965947778550486751006365, [1031, 563, 487, 191, 127, 73], 1031, 6) := by decide +kernel
    have excluded : Dead (118441312609240111393013760, 73965947778550486751006365, [1031, 563, 487, 191, 127, 73], 1031, 6) := state_eq ▸ close_search checks 253 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 117 = (176284744348636444864020480, 110077927285782659259893485, [1951, 563, 383, 191, 127, 73, 43], 1951, 6) := by decide +kernel
    have excluded : Dead (176284744348636444864020480, 110077927285782659259893485, [1951, 563, 383, 191, 127, 73, 43], 1951, 6) := state_eq ▸ close_search checks 117 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 0 = (12381561815040, 7831622158195, [61, 53, 47, 43, 37], 61, 6) := by decide +kernel
    have excluded : Dead (12381561815040, 7831622158195, [61, 53, 47, 43, 37], 61, 6) := state_eq ▸ close_search checks 0 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 476 = (8011298041500683351413559619622010880, 5001910576812908113245664911567375055, [15583, 8191, 1531, 421, 127, 73, 43], 15583, 6) := by decide +kernel
    have excluded : Dead (8011298041500683351413559619622010880, 5001910576812908113245664911567375055, [15583, 8191, 1531, 421, 127, 73, 43], 15583, 6) := state_eq ▸ close_search checks 476 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 254 = (8258114383717331706726199006058250240, 5156117351763425498388910078313208265, [8191, 4111, 1531, 1523, 487, 73, 47], 8191, 6) := by decide +kernel
    have excluded : Dead (8258114383717331706726199006058250240, 5156117351763425498388910078313208265, [8191, 4111, 1531, 1523, 487, 73, 47], 8191, 6) := state_eq ▸ close_search checks 254 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel
  · have state_eq : stateAt 475 = (29119739169228710027496894672954269368320, 18187899767460572884046385000844593203395, [6121, 4111, 1523, 751, 73, 61], 6121, 6) := by decide +kernel
    have excluded : Dead (29119739169228710027496894672954269368320, 18187899767460572884046385000844593203395, [6121, 4111, 1523, 751, 73, 61], 6121, 6) := state_eq ▸ close_search checks 475 (by decide)
    apply excluded p hp h400 hp3 far T allowed balance
    apply from_exact_support equal
    unfold MatchesSet
    decide +kernel

theorem bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := from_checks certificates

end
end H4Without23

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := H4Without23.bound
