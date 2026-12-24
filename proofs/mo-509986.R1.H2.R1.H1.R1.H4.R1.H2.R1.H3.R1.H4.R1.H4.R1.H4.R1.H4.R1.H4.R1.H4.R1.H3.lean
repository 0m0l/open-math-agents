import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kernel exclusion: no prime `318767104 < q <= 335544320` with `q % 8` in `{1, 3, 5}` has
`q ^ 2 ∣ 2 ^ (q - 1) - 1`.

Each candidate `q = 8 * (39845888 + j) + r` (`r` in `{1, 3, 5}`, `j < 2097152`) is either
filtered by `Nat.gcd q F ≠ 1` with `F = 4096 !` (impossible for a prime `q > 4096`), or
the kernel evaluates `2 ^ (q - 1) % q ^ 2` with GMP-accelerated `Nat.pow` calls
(`q - 1 = 2048 * h + l`) and finds a value different from `1`.
-/

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

def F : ℕ := 364273638945704193156582747031164692057124492350985542995093848478037874935832413874911388522601924140891623559751804416272059989050947403083905593144607140864780865563877083016858744291222620028736518359143885077476828236052811215226577977366900003486516084407006124804757734802670252003255573271909405070405489095939111644332882127299206876767540287827143344139131740972056353826154697115312092071048875123602717508202331490356780500479545365440905612916948636705878725157544232003427924882523487688053953194328835298217036438745983226072486172401073086432340778391528724436743763446801685568833263738639580497693486499913498951789104908975441457409757087583463448077112563058862371618900940163633053646993798805858616415177816195672825567716704614583969786253408039236584854356908643177953076931301027201621640265991660426111519501968931122679609394928458398078100113442228613143904163956274722899432279182381175801431729436236647788828054830138775105564028503534206213046181660639686595689630286641598194855461165121960746503127778591908645352536976469142211904390782083457230155149002324902114496694453040301645114156085038405713871745252163181012414117847330924157706064661223486314733327431651554796556720258741050554812638740054596320919678135257157165896931704333085482371580601686017982399210625094851407596769999413049147266421215221178538844539709568640555023490874879277619942955696541293033197148703450477211713369242157726411517927388590616237286137120137042922988454003047849833760673016223170248398447842606260592722174490055358838392125829991214836449889162856310294197119997515028819431794525437180923381816442983789306703885638574343065044395728670113716355992964776736574971199568205480928431052193293749489177156862427223816287254733997372828715556763095744254521708286724240555013733899038779826830442052344208753357952887977021815033676959461231434905044519497978446883785603791720709320311662885681041694000355495940965566640021459509370815198059571878663002675007914091395105579429388210632420577931871329120168819948075375491689564836729652295536675468060137806332182604573631470946056208612968224344233898994836471445548023771674088047295116853014562072695023735534150590123829829023175320390898489714616191079152500160148312362385386548148999469239630259588685715940144458215501540896469816033400931820262017453457576313658258905629556656958662497665454332919551038868983267629896865396428969672521341013481496598618823960785897291905907636941294725118003292772188372632949960664158503313136448068629511935929651312969971133661409649040128525759029166129098087692872504628099670816498692264864662073433571689768351150810237100749684914817871679652216950612271232355403134085154215987627834659294948851788367105098669548657248660045515752134569765362846212796284409822804210093887097271062618886280887810191956739547356974739477224875961580186861549824824196958589394220249002098851590676178657798938038215126965439162933164022458962606534189827026386527559579652045420753086480666955060459395949766802238512929396739882827244777215807217286605754761993027464606060793409248319488688259841640493639590264707610618381285762382032703110478990939023730832983638989041958973882775936476920301428047744707561614824394442871976396883082630843110487402814537646791228130895046515045914391964275592231149601779853217504346285499321346930041336747875962981022858924946156006022480445428436062909030983354170826460690411699726669245497259756396116418648257025392950441991738155664280464228672219626440161050938738949600773145044547860243262059035557928212018966452513951454067335909371516648750342969475904385334395114798845438648652070589306591735448823750935347565722954365113052262359425183149146515606586288552808594755228662940137802326522460887967427444104878239898934041584963997626302189888067973676230201690561635628959074046073991860219431450987628441036526644442153282467677719384124811751646525547172746795372377699765838269715139709926420324071644994002695873706011010084140358417913631534698206709614694213091003748850519174754219911935152274830950609486240122477274949948175361325803965893668756476999198477393569483983568588015568938889925410408979078954780434059273785668929010253607072432304293854066198011048083431288219540451429167083096797393656114876886620827072968211125333515167730503439910157885761326190575889178577457489053033717525920991367031651512823331004944993233471280319484976902881766394475461525991737720009115652978418284853009372535302633741167226822951281670323446947301371749751420115023980455620924032300629560206166445878040058150999740691018322106737571639250383698914898855184176622054522420001452078604195865777221288628762369966539502049672383011548039199455120250348602003212025393162336940063591684394080912559276424035181045592412927626064799049758414488405977573013263504105599252090446182272325256729137346978179219678246752223880884692517978816838410176242510866271824695293539565621187107502766152511505657498922927846212127960200180369732511088739805534344947312318447795091991564251268676423355849668266159481493700856673636672625212289391277075680601451021972410264960757655567603555819188991771808172057954892007215261170873726241172393763218260229718814603574218473998207157080167047927847516229320205078788004467357272275576623074184484920981754172406980963360979187075078641110772014094850639445341168955848573268729666007205934602411993024705007512800991460542290401458775056425199199293879762658289393632779108744631811825828634918818364668835053658683687739654870089250799053156012926397326249513425680157460056792069261847141849344594437514603375088484154934859399450403643927321803663661275933332699744411959049037476388595090458823551609562724199182791494518499219590644637893576786219670656962453751416566885966000797106011597388451804556408721378565160521434260807651276769695192512605683624612339419683266617007807585238172448106626580825372163351752798357923691911782400981004194131471737120941029047130452335046010835366394163230324532235151131836349998104907178262819354606145923371057127413957229079506399247930047442055291984569372722568090903922877600905502006275568971114588835937431490479735519535592017873975992754635045877182883946369955211136725311999929461773000875067305557158363491884187912686093334000334812536706414392954068309712419614939329778124590484559274421546432997872869679550425201820588831987857423792478480956079306395824738844157868212780122724324471096045186036747357174095125531851631062416897458269485706881498083546029121123795761928233886480672822931253264819154143116743426326308896236066022090819463632583033276384395876788672907512283546259944684635596887511928674690753598900095915109530293413066965474109133708090087344454002729407507277439901610645219332279546205085652659428993425095900583129656114076586926168599520907237515791938856503924152004989486488652979138099816470903092880815289483296844347575278701783545632344711640083988043013423170493495843625211966405184791690130270861260063044843918647003373254528983002263410178035451197566047451677781001530494060689889172831358155330093304553073031519209150437455115786892798951941379955590514322738783346771892369848180693765920110881889188953398072833139463668991809952346163400688357827545954559967898642295645786741172973794455635547430019574153677416999940204998994683922444397291442627217521150548621573299748626647720871722457646746446585504950815942621654065732528495710144767280780681975005931343861868852999227165145783822248312447440025236100453880042895705751389247786408261926539493092831106767328385056104734119090262256541935513272374278222533360356526001518198853278268235351907046913791354576635220772299065755245339664536104617507130000299418224976537843988181775758175766915473299209570893913289990182605820751842909315450390053892128278375448068342740887982153661592177649487051063875435823974487047091135025131037525679147126867537230731708113072742830726797331042729558880781569365658606412909679009266060339461476868527944199151589902941967738761944286956393265025304324417117941080877061012470638512215856594799982587116853772001901644033030819925204925351466014615770749861793750685507032845268370507752392073141363431036683456418500669306205736898207748589212504288123962047620912784875198286222456780717439579938621246414756581890748398892938904053872570926194129092009009558498907683845225486837717259122688824397944510200353824114622253249620463392457557302224921732629181941791892054650145621955009292833905044736855789559032224182361526561480714697726703442875949128573561172684555831376265701163152286637155608646529110874557687162693983969652686218087361243846848101049434907943255294959632516097510610420682293639135594874533386159196293499579648733291992792851778889369765189231928086308943255036596619624810139509051435798737097971023646955660216911494610739730437871421699334289872805488751634810127654918579785467746109172416838021824423822402204401556738361156382739063402418514383755371682246015824002438099530639277855786166893012748129579184756313625455797647322137651541260924320449330182786554734299529835621123643118919008676367706175427387124468195295148414388024957301295479209289005664171497396770096067930625703140808350348149581122926465261575170598109793261137181522559061159650296254117842888365186176459817262875470581752438519477484578567778168313603258348377717633591791465094930330116808251249245540110372237590783368451668660638377118815241903936517979124883961377652571987683959622904718089890707844846177189198647892865742829513920457060053618591097952156052158910369682365018148164631407150543372332392611228383225697881990279647532295566423275888982784519564599208208390035117256254892771716252605350075048315169893033651546003389723866649229912587323643611742592582556155755951518749197988850729875916543688991445163950759486808159838138834063924583076393341736569942961807248081327861638158165144222651381212623229629513931799055727185173553990703982396436648001637015114745652547145224867806480184609154204029863948894797528149178996087904525173509905742380023107676728164986130437527136314204606330209454360381496598857295036982221439411539623525601187949690398497979176553798990323672605493962743256906584137441988285323199416592533725190606455350257032476757548008055194404834714164313669871426392367837325661791396498502470484687737816463081830865145459143722150559339053122892609537294089238806337761371418148917591519586101693856942201752897391828058569692342326838630777017257884843221046778601795120613514323070254165759045092472806728375363558685669234112805888796861845782105016945267506330317174479943199423165823438165568592117566787026426395016563193985322329322090540892520145213308630572882338325331699213800200751365176851915234952325743570141012210053660782325451156645514216617305138064765818147243083294802113471932282687286002243917812391971067138390232515026329536757474008913182496488941350746860321588759077957957523770966920151358424413016483038064583849116476056414730273792527807785533586813629589541976899185560373045365800141385442270907586655316340036604167228976000277130672412811873264639505207835166227875984511181175251474527057729162186311247044087962026784363816027773700455019430772369910299876882813803795235741523672160476690898455450453556099143013063913291525822657514008124436646449755913874174049422217427857061203190929390099015187993316990734821764472063651160530351996144569828629496706962497160465582258924387170361070889007101722338326119213769299766240721918398546577910638693146892477495548410231826072920225809806629202490509139539829520312977101778880298351947911469925091637531055199840047030511110891105788079670261914250803451795008703599664901702662077476238607201894008199372197378412754960851836322106500605575411996862895235585063984260192096369375716781254292857272352981928108827207040151749249157190137461910549106058492054773376295749315740021252897862578264065069508535998026980473800344207360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma F_eq : F = Nat.factorial 4096 := by decide +kernel

def powQ (q : ℕ) : ℕ :=
  Nat.pow (Nat.pow 2 ((q - 1) / 2048) % (q * q)) 2048 % (q * q) * Nat.pow 2 ((q - 1) % 2048) % (q * q)

def checkQ (q : ℕ) : Bool :=
  cond (Nat.beq (Nat.gcd q F) 1) (Bool.not (Nat.beq (powQ q) 1)) true

def checkTrip (j : ℕ) : Bool :=
  and (checkQ (8 * (39845888 + j) + 1)) (and (checkQ (8 * (39845888 + j) + 3)) (checkQ (8 * (39845888 + j) + 5)))

def tree (d : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun s => checkTrip s)
    (fun d ih s => and (ih s) (ih (s + Nat.pow 2 d))) d

lemma tree_zero (s : ℕ) : tree 0 s = checkTrip s := rfl

lemma tree_succ (d s : ℕ) : tree (d + 1) s = and (tree d s) (tree d (s + 2 ^ d)) := rfl

lemma tree_sound :
    ∀ (d start : ℕ), tree d start = true → ∀ i < 2 ^ d, checkTrip (start + i) = true
  | 0, start, h, i, hi => by
    have hi0 : i = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hi0
    rw [tree_zero] at h
    simpa using h
  | d + 1, start, h, i, hi => by
    rw [tree_succ] at h
    have hL : tree d start = true := (Bool.and_eq_true_iff.mp h).1
    have hR : tree d (start + 2 ^ d) = true := (Bool.and_eq_true_iff.mp h).2
    by_cases hlt : i < 2 ^ d
    · exact tree_sound d start hL i hlt
    · have hi' : i - 2 ^ d < 2 ^ d := by
        rw [pow_succ] at hi
        omega
      have hR' := tree_sound d (start + 2 ^ d) hR (i - 2 ^ d) hi'
      have heq : start + 2 ^ d + (i - 2 ^ d) = start + i := by omega
      rwa [heq] at hR'

theorem chunk0 : tree 13 (8192 * 0) = true := by decide +kernel
theorem chunk1 : tree 13 (8192 * 1) = true := by decide +kernel
theorem chunk2 : tree 13 (8192 * 2) = true := by decide +kernel
theorem chunk3 : tree 13 (8192 * 3) = true := by decide +kernel
theorem chunk4 : tree 13 (8192 * 4) = true := by decide +kernel
theorem chunk5 : tree 13 (8192 * 5) = true := by decide +kernel
theorem chunk6 : tree 13 (8192 * 6) = true := by decide +kernel
theorem chunk7 : tree 13 (8192 * 7) = true := by decide +kernel
theorem chunk8 : tree 13 (8192 * 8) = true := by decide +kernel
theorem chunk9 : tree 13 (8192 * 9) = true := by decide +kernel
theorem chunk10 : tree 13 (8192 * 10) = true := by decide +kernel
theorem chunk11 : tree 13 (8192 * 11) = true := by decide +kernel
theorem chunk12 : tree 13 (8192 * 12) = true := by decide +kernel
theorem chunk13 : tree 13 (8192 * 13) = true := by decide +kernel
theorem chunk14 : tree 13 (8192 * 14) = true := by decide +kernel
theorem chunk15 : tree 13 (8192 * 15) = true := by decide +kernel
theorem chunk16 : tree 13 (8192 * 16) = true := by decide +kernel
theorem chunk17 : tree 13 (8192 * 17) = true := by decide +kernel
theorem chunk18 : tree 13 (8192 * 18) = true := by decide +kernel
theorem chunk19 : tree 13 (8192 * 19) = true := by decide +kernel
theorem chunk20 : tree 13 (8192 * 20) = true := by decide +kernel
theorem chunk21 : tree 13 (8192 * 21) = true := by decide +kernel
theorem chunk22 : tree 13 (8192 * 22) = true := by decide +kernel
theorem chunk23 : tree 13 (8192 * 23) = true := by decide +kernel
theorem chunk24 : tree 13 (8192 * 24) = true := by decide +kernel
theorem chunk25 : tree 13 (8192 * 25) = true := by decide +kernel
theorem chunk26 : tree 13 (8192 * 26) = true := by decide +kernel
theorem chunk27 : tree 13 (8192 * 27) = true := by decide +kernel
theorem chunk28 : tree 13 (8192 * 28) = true := by decide +kernel
theorem chunk29 : tree 13 (8192 * 29) = true := by decide +kernel
theorem chunk30 : tree 13 (8192 * 30) = true := by decide +kernel
theorem chunk31 : tree 13 (8192 * 31) = true := by decide +kernel
theorem chunk32 : tree 13 (8192 * 32) = true := by decide +kernel
theorem chunk33 : tree 13 (8192 * 33) = true := by decide +kernel
theorem chunk34 : tree 13 (8192 * 34) = true := by decide +kernel
theorem chunk35 : tree 13 (8192 * 35) = true := by decide +kernel
theorem chunk36 : tree 13 (8192 * 36) = true := by decide +kernel
theorem chunk37 : tree 13 (8192 * 37) = true := by decide +kernel
theorem chunk38 : tree 13 (8192 * 38) = true := by decide +kernel
theorem chunk39 : tree 13 (8192 * 39) = true := by decide +kernel
theorem chunk40 : tree 13 (8192 * 40) = true := by decide +kernel
theorem chunk41 : tree 13 (8192 * 41) = true := by decide +kernel
theorem chunk42 : tree 13 (8192 * 42) = true := by decide +kernel
theorem chunk43 : tree 13 (8192 * 43) = true := by decide +kernel
theorem chunk44 : tree 13 (8192 * 44) = true := by decide +kernel
theorem chunk45 : tree 13 (8192 * 45) = true := by decide +kernel
theorem chunk46 : tree 13 (8192 * 46) = true := by decide +kernel
theorem chunk47 : tree 13 (8192 * 47) = true := by decide +kernel
theorem chunk48 : tree 13 (8192 * 48) = true := by decide +kernel
theorem chunk49 : tree 13 (8192 * 49) = true := by decide +kernel
theorem chunk50 : tree 13 (8192 * 50) = true := by decide +kernel
theorem chunk51 : tree 13 (8192 * 51) = true := by decide +kernel
theorem chunk52 : tree 13 (8192 * 52) = true := by decide +kernel
theorem chunk53 : tree 13 (8192 * 53) = true := by decide +kernel
theorem chunk54 : tree 13 (8192 * 54) = true := by decide +kernel
theorem chunk55 : tree 13 (8192 * 55) = true := by decide +kernel
theorem chunk56 : tree 13 (8192 * 56) = true := by decide +kernel
theorem chunk57 : tree 13 (8192 * 57) = true := by decide +kernel
theorem chunk58 : tree 13 (8192 * 58) = true := by decide +kernel
theorem chunk59 : tree 13 (8192 * 59) = true := by decide +kernel
theorem chunk60 : tree 13 (8192 * 60) = true := by decide +kernel
theorem chunk61 : tree 13 (8192 * 61) = true := by decide +kernel
theorem chunk62 : tree 13 (8192 * 62) = true := by decide +kernel
theorem chunk63 : tree 13 (8192 * 63) = true := by decide +kernel
theorem chunk64 : tree 13 (8192 * 64) = true := by decide +kernel
theorem chunk65 : tree 13 (8192 * 65) = true := by decide +kernel
theorem chunk66 : tree 13 (8192 * 66) = true := by decide +kernel
theorem chunk67 : tree 13 (8192 * 67) = true := by decide +kernel
theorem chunk68 : tree 13 (8192 * 68) = true := by decide +kernel
theorem chunk69 : tree 13 (8192 * 69) = true := by decide +kernel
theorem chunk70 : tree 13 (8192 * 70) = true := by decide +kernel
theorem chunk71 : tree 13 (8192 * 71) = true := by decide +kernel
theorem chunk72 : tree 13 (8192 * 72) = true := by decide +kernel
theorem chunk73 : tree 13 (8192 * 73) = true := by decide +kernel
theorem chunk74 : tree 13 (8192 * 74) = true := by decide +kernel
theorem chunk75 : tree 13 (8192 * 75) = true := by decide +kernel
theorem chunk76 : tree 13 (8192 * 76) = true := by decide +kernel
theorem chunk77 : tree 13 (8192 * 77) = true := by decide +kernel
theorem chunk78 : tree 13 (8192 * 78) = true := by decide +kernel
theorem chunk79 : tree 13 (8192 * 79) = true := by decide +kernel
theorem chunk80 : tree 13 (8192 * 80) = true := by decide +kernel
theorem chunk81 : tree 13 (8192 * 81) = true := by decide +kernel
theorem chunk82 : tree 13 (8192 * 82) = true := by decide +kernel
theorem chunk83 : tree 13 (8192 * 83) = true := by decide +kernel
theorem chunk84 : tree 13 (8192 * 84) = true := by decide +kernel
theorem chunk85 : tree 13 (8192 * 85) = true := by decide +kernel
theorem chunk86 : tree 13 (8192 * 86) = true := by decide +kernel
theorem chunk87 : tree 13 (8192 * 87) = true := by decide +kernel
theorem chunk88 : tree 13 (8192 * 88) = true := by decide +kernel
theorem chunk89 : tree 13 (8192 * 89) = true := by decide +kernel
theorem chunk90 : tree 13 (8192 * 90) = true := by decide +kernel
theorem chunk91 : tree 13 (8192 * 91) = true := by decide +kernel
theorem chunk92 : tree 13 (8192 * 92) = true := by decide +kernel
theorem chunk93 : tree 13 (8192 * 93) = true := by decide +kernel
theorem chunk94 : tree 13 (8192 * 94) = true := by decide +kernel
theorem chunk95 : tree 13 (8192 * 95) = true := by decide +kernel
theorem chunk96 : tree 13 (8192 * 96) = true := by decide +kernel
theorem chunk97 : tree 13 (8192 * 97) = true := by decide +kernel
theorem chunk98 : tree 13 (8192 * 98) = true := by decide +kernel
theorem chunk99 : tree 13 (8192 * 99) = true := by decide +kernel
theorem chunk100 : tree 13 (8192 * 100) = true := by decide +kernel
theorem chunk101 : tree 13 (8192 * 101) = true := by decide +kernel
theorem chunk102 : tree 13 (8192 * 102) = true := by decide +kernel
theorem chunk103 : tree 13 (8192 * 103) = true := by decide +kernel
theorem chunk104 : tree 13 (8192 * 104) = true := by decide +kernel
theorem chunk105 : tree 13 (8192 * 105) = true := by decide +kernel
theorem chunk106 : tree 13 (8192 * 106) = true := by decide +kernel
theorem chunk107 : tree 13 (8192 * 107) = true := by decide +kernel
theorem chunk108 : tree 13 (8192 * 108) = true := by decide +kernel
theorem chunk109 : tree 13 (8192 * 109) = true := by decide +kernel
theorem chunk110 : tree 13 (8192 * 110) = true := by decide +kernel
theorem chunk111 : tree 13 (8192 * 111) = true := by decide +kernel
theorem chunk112 : tree 13 (8192 * 112) = true := by decide +kernel
theorem chunk113 : tree 13 (8192 * 113) = true := by decide +kernel
theorem chunk114 : tree 13 (8192 * 114) = true := by decide +kernel
theorem chunk115 : tree 13 (8192 * 115) = true := by decide +kernel
theorem chunk116 : tree 13 (8192 * 116) = true := by decide +kernel
theorem chunk117 : tree 13 (8192 * 117) = true := by decide +kernel
theorem chunk118 : tree 13 (8192 * 118) = true := by decide +kernel
theorem chunk119 : tree 13 (8192 * 119) = true := by decide +kernel
theorem chunk120 : tree 13 (8192 * 120) = true := by decide +kernel
theorem chunk121 : tree 13 (8192 * 121) = true := by decide +kernel
theorem chunk122 : tree 13 (8192 * 122) = true := by decide +kernel
theorem chunk123 : tree 13 (8192 * 123) = true := by decide +kernel
theorem chunk124 : tree 13 (8192 * 124) = true := by decide +kernel
theorem chunk125 : tree 13 (8192 * 125) = true := by decide +kernel
theorem chunk126 : tree 13 (8192 * 126) = true := by decide +kernel
theorem chunk127 : tree 13 (8192 * 127) = true := by decide +kernel
theorem chunk128 : tree 13 (8192 * 128) = true := by decide +kernel
theorem chunk129 : tree 13 (8192 * 129) = true := by decide +kernel
theorem chunk130 : tree 13 (8192 * 130) = true := by decide +kernel
theorem chunk131 : tree 13 (8192 * 131) = true := by decide +kernel
theorem chunk132 : tree 13 (8192 * 132) = true := by decide +kernel
theorem chunk133 : tree 13 (8192 * 133) = true := by decide +kernel
theorem chunk134 : tree 13 (8192 * 134) = true := by decide +kernel
theorem chunk135 : tree 13 (8192 * 135) = true := by decide +kernel
theorem chunk136 : tree 13 (8192 * 136) = true := by decide +kernel
theorem chunk137 : tree 13 (8192 * 137) = true := by decide +kernel
theorem chunk138 : tree 13 (8192 * 138) = true := by decide +kernel
theorem chunk139 : tree 13 (8192 * 139) = true := by decide +kernel
theorem chunk140 : tree 13 (8192 * 140) = true := by decide +kernel
theorem chunk141 : tree 13 (8192 * 141) = true := by decide +kernel
theorem chunk142 : tree 13 (8192 * 142) = true := by decide +kernel
theorem chunk143 : tree 13 (8192 * 143) = true := by decide +kernel
theorem chunk144 : tree 13 (8192 * 144) = true := by decide +kernel
theorem chunk145 : tree 13 (8192 * 145) = true := by decide +kernel
theorem chunk146 : tree 13 (8192 * 146) = true := by decide +kernel
theorem chunk147 : tree 13 (8192 * 147) = true := by decide +kernel
theorem chunk148 : tree 13 (8192 * 148) = true := by decide +kernel
theorem chunk149 : tree 13 (8192 * 149) = true := by decide +kernel
theorem chunk150 : tree 13 (8192 * 150) = true := by decide +kernel
theorem chunk151 : tree 13 (8192 * 151) = true := by decide +kernel
theorem chunk152 : tree 13 (8192 * 152) = true := by decide +kernel
theorem chunk153 : tree 13 (8192 * 153) = true := by decide +kernel
theorem chunk154 : tree 13 (8192 * 154) = true := by decide +kernel
theorem chunk155 : tree 13 (8192 * 155) = true := by decide +kernel
theorem chunk156 : tree 13 (8192 * 156) = true := by decide +kernel
theorem chunk157 : tree 13 (8192 * 157) = true := by decide +kernel
theorem chunk158 : tree 13 (8192 * 158) = true := by decide +kernel
theorem chunk159 : tree 13 (8192 * 159) = true := by decide +kernel
theorem chunk160 : tree 13 (8192 * 160) = true := by decide +kernel
theorem chunk161 : tree 13 (8192 * 161) = true := by decide +kernel
theorem chunk162 : tree 13 (8192 * 162) = true := by decide +kernel
theorem chunk163 : tree 13 (8192 * 163) = true := by decide +kernel
theorem chunk164 : tree 13 (8192 * 164) = true := by decide +kernel
theorem chunk165 : tree 13 (8192 * 165) = true := by decide +kernel
theorem chunk166 : tree 13 (8192 * 166) = true := by decide +kernel
theorem chunk167 : tree 13 (8192 * 167) = true := by decide +kernel
theorem chunk168 : tree 13 (8192 * 168) = true := by decide +kernel
theorem chunk169 : tree 13 (8192 * 169) = true := by decide +kernel
theorem chunk170 : tree 13 (8192 * 170) = true := by decide +kernel
theorem chunk171 : tree 13 (8192 * 171) = true := by decide +kernel
theorem chunk172 : tree 13 (8192 * 172) = true := by decide +kernel
theorem chunk173 : tree 13 (8192 * 173) = true := by decide +kernel
theorem chunk174 : tree 13 (8192 * 174) = true := by decide +kernel
theorem chunk175 : tree 13 (8192 * 175) = true := by decide +kernel
theorem chunk176 : tree 13 (8192 * 176) = true := by decide +kernel
theorem chunk177 : tree 13 (8192 * 177) = true := by decide +kernel
theorem chunk178 : tree 13 (8192 * 178) = true := by decide +kernel
theorem chunk179 : tree 13 (8192 * 179) = true := by decide +kernel
theorem chunk180 : tree 13 (8192 * 180) = true := by decide +kernel
theorem chunk181 : tree 13 (8192 * 181) = true := by decide +kernel
theorem chunk182 : tree 13 (8192 * 182) = true := by decide +kernel
theorem chunk183 : tree 13 (8192 * 183) = true := by decide +kernel
theorem chunk184 : tree 13 (8192 * 184) = true := by decide +kernel
theorem chunk185 : tree 13 (8192 * 185) = true := by decide +kernel
theorem chunk186 : tree 13 (8192 * 186) = true := by decide +kernel
theorem chunk187 : tree 13 (8192 * 187) = true := by decide +kernel
theorem chunk188 : tree 13 (8192 * 188) = true := by decide +kernel
theorem chunk189 : tree 13 (8192 * 189) = true := by decide +kernel
theorem chunk190 : tree 13 (8192 * 190) = true := by decide +kernel
theorem chunk191 : tree 13 (8192 * 191) = true := by decide +kernel
theorem chunk192 : tree 13 (8192 * 192) = true := by decide +kernel
theorem chunk193 : tree 13 (8192 * 193) = true := by decide +kernel
theorem chunk194 : tree 13 (8192 * 194) = true := by decide +kernel
theorem chunk195 : tree 13 (8192 * 195) = true := by decide +kernel
theorem chunk196 : tree 13 (8192 * 196) = true := by decide +kernel
theorem chunk197 : tree 13 (8192 * 197) = true := by decide +kernel
theorem chunk198 : tree 13 (8192 * 198) = true := by decide +kernel
theorem chunk199 : tree 13 (8192 * 199) = true := by decide +kernel
theorem chunk200 : tree 13 (8192 * 200) = true := by decide +kernel
theorem chunk201 : tree 13 (8192 * 201) = true := by decide +kernel
theorem chunk202 : tree 13 (8192 * 202) = true := by decide +kernel
theorem chunk203 : tree 13 (8192 * 203) = true := by decide +kernel
theorem chunk204 : tree 13 (8192 * 204) = true := by decide +kernel
theorem chunk205 : tree 13 (8192 * 205) = true := by decide +kernel
theorem chunk206 : tree 13 (8192 * 206) = true := by decide +kernel
theorem chunk207 : tree 13 (8192 * 207) = true := by decide +kernel
theorem chunk208 : tree 13 (8192 * 208) = true := by decide +kernel
theorem chunk209 : tree 13 (8192 * 209) = true := by decide +kernel
theorem chunk210 : tree 13 (8192 * 210) = true := by decide +kernel
theorem chunk211 : tree 13 (8192 * 211) = true := by decide +kernel
theorem chunk212 : tree 13 (8192 * 212) = true := by decide +kernel
theorem chunk213 : tree 13 (8192 * 213) = true := by decide +kernel
theorem chunk214 : tree 13 (8192 * 214) = true := by decide +kernel
theorem chunk215 : tree 13 (8192 * 215) = true := by decide +kernel
theorem chunk216 : tree 13 (8192 * 216) = true := by decide +kernel
theorem chunk217 : tree 13 (8192 * 217) = true := by decide +kernel
theorem chunk218 : tree 13 (8192 * 218) = true := by decide +kernel
theorem chunk219 : tree 13 (8192 * 219) = true := by decide +kernel
theorem chunk220 : tree 13 (8192 * 220) = true := by decide +kernel
theorem chunk221 : tree 13 (8192 * 221) = true := by decide +kernel
theorem chunk222 : tree 13 (8192 * 222) = true := by decide +kernel
theorem chunk223 : tree 13 (8192 * 223) = true := by decide +kernel
theorem chunk224 : tree 13 (8192 * 224) = true := by decide +kernel
theorem chunk225 : tree 13 (8192 * 225) = true := by decide +kernel
theorem chunk226 : tree 13 (8192 * 226) = true := by decide +kernel
theorem chunk227 : tree 13 (8192 * 227) = true := by decide +kernel
theorem chunk228 : tree 13 (8192 * 228) = true := by decide +kernel
theorem chunk229 : tree 13 (8192 * 229) = true := by decide +kernel
theorem chunk230 : tree 13 (8192 * 230) = true := by decide +kernel
theorem chunk231 : tree 13 (8192 * 231) = true := by decide +kernel
theorem chunk232 : tree 13 (8192 * 232) = true := by decide +kernel
theorem chunk233 : tree 13 (8192 * 233) = true := by decide +kernel
theorem chunk234 : tree 13 (8192 * 234) = true := by decide +kernel
theorem chunk235 : tree 13 (8192 * 235) = true := by decide +kernel
theorem chunk236 : tree 13 (8192 * 236) = true := by decide +kernel
theorem chunk237 : tree 13 (8192 * 237) = true := by decide +kernel
theorem chunk238 : tree 13 (8192 * 238) = true := by decide +kernel
theorem chunk239 : tree 13 (8192 * 239) = true := by decide +kernel
theorem chunk240 : tree 13 (8192 * 240) = true := by decide +kernel
theorem chunk241 : tree 13 (8192 * 241) = true := by decide +kernel
theorem chunk242 : tree 13 (8192 * 242) = true := by decide +kernel
theorem chunk243 : tree 13 (8192 * 243) = true := by decide +kernel
theorem chunk244 : tree 13 (8192 * 244) = true := by decide +kernel
theorem chunk245 : tree 13 (8192 * 245) = true := by decide +kernel
theorem chunk246 : tree 13 (8192 * 246) = true := by decide +kernel
theorem chunk247 : tree 13 (8192 * 247) = true := by decide +kernel
theorem chunk248 : tree 13 (8192 * 248) = true := by decide +kernel
theorem chunk249 : tree 13 (8192 * 249) = true := by decide +kernel
theorem chunk250 : tree 13 (8192 * 250) = true := by decide +kernel
theorem chunk251 : tree 13 (8192 * 251) = true := by decide +kernel
theorem chunk252 : tree 13 (8192 * 252) = true := by decide +kernel
theorem chunk253 : tree 13 (8192 * 253) = true := by decide +kernel
theorem chunk254 : tree 13 (8192 * 254) = true := by decide +kernel
theorem chunk255 : tree 13 (8192 * 255) = true := by decide +kernel

lemma chunks_ok (k : ℕ) (hk : k < 256) : tree 13 (8192 * k) = true := by
  interval_cases k
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39, chunk40, chunk41, chunk42, chunk43, chunk44, chunk45, chunk46, chunk47, chunk48, chunk49, chunk50, chunk51, chunk52, chunk53, chunk54, chunk55, chunk56, chunk57, chunk58, chunk59, chunk60, chunk61, chunk62, chunk63, chunk64, chunk65, chunk66, chunk67, chunk68, chunk69, chunk70, chunk71, chunk72, chunk73, chunk74, chunk75, chunk76, chunk77, chunk78, chunk79, chunk80, chunk81, chunk82, chunk83, chunk84, chunk85, chunk86, chunk87, chunk88, chunk89, chunk90, chunk91, chunk92, chunk93, chunk94, chunk95, chunk96, chunk97, chunk98, chunk99, chunk100, chunk101, chunk102, chunk103, chunk104, chunk105, chunk106, chunk107, chunk108, chunk109, chunk110, chunk111, chunk112, chunk113, chunk114, chunk115, chunk116, chunk117, chunk118, chunk119, chunk120, chunk121, chunk122, chunk123, chunk124, chunk125, chunk126, chunk127, chunk128, chunk129, chunk130, chunk131, chunk132, chunk133, chunk134, chunk135, chunk136, chunk137, chunk138, chunk139, chunk140, chunk141, chunk142, chunk143, chunk144, chunk145, chunk146, chunk147, chunk148, chunk149, chunk150, chunk151, chunk152, chunk153, chunk154, chunk155, chunk156, chunk157, chunk158, chunk159, chunk160, chunk161, chunk162, chunk163, chunk164, chunk165, chunk166, chunk167, chunk168, chunk169, chunk170, chunk171, chunk172, chunk173, chunk174, chunk175, chunk176, chunk177, chunk178, chunk179, chunk180, chunk181, chunk182, chunk183, chunk184, chunk185, chunk186, chunk187, chunk188, chunk189, chunk190, chunk191, chunk192, chunk193, chunk194, chunk195, chunk196, chunk197, chunk198, chunk199, chunk200, chunk201, chunk202, chunk203, chunk204, chunk205, chunk206, chunk207, chunk208, chunk209, chunk210, chunk211, chunk212, chunk213, chunk214, chunk215, chunk216, chunk217, chunk218, chunk219, chunk220, chunk221, chunk222, chunk223, chunk224, chunk225, chunk226, chunk227, chunk228, chunk229, chunk230, chunk231, chunk232, chunk233, chunk234, chunk235, chunk236, chunk237, chunk238, chunk239, chunk240, chunk241, chunk242, chunk243, chunk244, chunk245, chunk246, chunk247, chunk248, chunk249, chunk250, chunk251, chunk252, chunk253, chunk254, chunk255]

lemma all_trips_ok {j : ℕ} (hj : j < 2097152) : checkTrip j = true := by
  have hk : j / 8192 < 256 := by omega
  have hi : j % 8192 < 2 ^ 13 := by
    have : (2 : ℕ) ^ 13 = 8192 := by norm_num
    rw [this]
    exact Nat.mod_lt _ (by norm_num)
  have h := tree_sound 13 (8192 * (j / 8192)) (chunks_ok (j / 8192) hk) (j % 8192) hi
  rwa [Nat.div_add_mod j 8192] at h

lemma powQ_eq (q : ℕ) : powQ q = 2 ^ (q - 1) % (q * q) := by
  have e : q - 1 = (q - 1) / 2048 * 2048 + (q - 1) % 2048 := (Nat.div_add_mod' (q - 1) 2048).symm
  have hp : powQ q =
      ((2 ^ ((q - 1) / 2048) % (q * q)) ^ 2048 % (q * q) * 2 ^ ((q - 1) % 2048)) % (q * q) := rfl
  rw [hp]
  conv_rhs => rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ ((q - 1) / 2048)) 2048 (q * q)]
  rw [Nat.mul_mod_mod]

lemma gcd_F_of_prime {q : ℕ} (hq : 4096 < q) (hqp : q.Prime) : Nat.gcd q F = 1 := by
  rw [F_eq]
  have hc : Nat.Coprime q (Nat.factorial 4096) :=
    (Nat.Prime.coprime_iff_not_dvd hqp).2 (fun h => by
      have := (Nat.Prime.dvd_factorial hqp).1 h
      omega)
  exact hc

lemma checkQ_spec {q : ℕ} (hqlo : 318767104 < q) (hqp : q.Prime)
    (hok : checkQ q = true) : ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1) := by
  intro hdvd
  have hg : Nat.gcd q F = 1 := gcd_F_of_prime (by omega) hqp
  have hb : Nat.beq (Nat.gcd q F) 1 = true := by rw [hg]; rfl
  unfold checkQ at hok
  rw [hb] at hok
  have hm_gt1 : 1 < q * q := by nlinarith
  have h1le : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow (q - 1) 2 (by decide)
  have hdvd' : q * q ∣ 2 ^ (q - 1) - 1 := by rwa [← sq]
  have hmod1 : 1 ≡ 2 ^ (q - 1) [MOD q * q] := (Nat.modEq_iff_dvd' h1le).mpr hdvd'
  have hmod_val : 2 ^ (q - 1) % (q * q) = 1 := by
    rw [← hmod1, Nat.mod_eq_of_lt hm_gt1]
  have hpow1 : powQ q = 1 := (powQ_eq q).trans hmod_val
  rw [hpow1] at hok
  exact absurd hok Bool.false_ne_true

lemma checkTrip_split (j : ℕ) (h : checkTrip j = true) :
    checkQ (8 * (39845888 + j) + 1) = true ∧ checkQ (8 * (39845888 + j) + 3) = true ∧
      checkQ (8 * (39845888 + j) + 5) = true := by
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨h'.1, (Bool.and_eq_true_iff.mp h'.2).1, (Bool.and_eq_true_iff.mp h'.2).2⟩

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro q hqlo hq_le hqp hmod8
  have hj : q / 8 - 39845888 < 2097152 := by omega
  obtain ⟨h1, h3, h5⟩ := checkTrip_split (q / 8 - 39845888) (all_trips_ok hj)
  rcases hmod8 with hq1 | hq3 | hq5
  · have hq_eq : q = 8 * (39845888 + (q / 8 - 39845888)) + 1 := by omega
    have hok : checkQ q = true := hq_eq.symm ▸ h1
    exact checkQ_spec hqlo hqp hok
  · have hq_eq : q = 8 * (39845888 + (q / 8 - 39845888)) + 3 := by omega
    have hok : checkQ q = true := hq_eq.symm ▸ h3
    exact checkQ_spec hqlo hqp hok
  · have hq_eq : q = 8 * (39845888 + (q / 8 - 39845888)) + 5 := by omega
    have hok : checkQ q = true := hq_eq.symm ▸ h5
    exact checkQ_spec hqlo hqp hok
