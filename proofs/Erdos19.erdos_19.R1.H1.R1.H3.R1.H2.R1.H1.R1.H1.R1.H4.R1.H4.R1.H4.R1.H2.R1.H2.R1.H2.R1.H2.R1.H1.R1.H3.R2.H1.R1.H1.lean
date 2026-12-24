import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

private def treecertify148_162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0x1a97b87236488423656534023615989537b728b9a56417a9201017430 [(200, 11), (274, 10), (304, 10), (324, 6), (328, 6), (530, 10), (560, 10), (580, 10), (648, 8), (770, 10), (776, 2), (784, 10), (800, 10), (1042, 11), (1072, 11), (1096, 2), (1160, 9), (2096, 11), (2116, 4), (2564, 11), (2576, 1), (3088, 10), (3104, 10), (3200, 10), (3328, 10), (4288, 5), (4368, 5), (4384, 11), (4640, 4), (4736, 9), (5248, 4), (5376, 11)] [exclude, exclude, exclude, color 0x962432781a5973a688713a593a02487539452190456a81276065130, exclude, exclude, branch [
    reject 15,
    color 0x28573109a3468692b45671273a874695841ab6787a35102120630,
    color 0x9135892443a8276558760128793a6786452794567613201014530,
    color 0x5a4316073875b28474389812a61b8676745b2467ab13102620430,
    color 0x2362316a745856a91895749876456857493198259710312024360,
    color 0x38238a04674a2195146574b2685b4b19a67a81655613302720a40,
    color 0x3596728053b19247a39b841598b6584625a154676a43201710230,
    color 0x81246594365372897653858390b73869276b0456a914214071230,
    color 0x315b8302a869873b69a87176939ab31764557a6bb512102290830,
    color 0x63321808659219a774a89a9843b34954178254675a65102720130,
    color 0x689a5703b5723a48754a4326b86a7417685254678631102120530,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x1837240976389541b456787a648976ba052b5a86b913243210570,
    color 0x172986317b5a32b95843093876a8936465796b826a15102027130,
    color 0x2b856974367753178605419aa28494291b64a1869612205054b70,
    color 0x14385a2732a26859893409267a9178a456779641a713502041530,
    color 0x27795909a866832546585a375a849a6042748a16b414213130250,
    color 0x136280532685a439a5b4384a969b6a845768a92bb611102240530,
    color 0x85973464a322815662a89a9463574547a23278933910581017260,
    color 0x94352087936b7254456a51976a4581ba296b47166313203710250,
    color 0x192458353763a8680718425938a967a6094597239610412425780,
    color 0x7563824ba2a3b88715943680b7546a48207436575611253074a10,
    color 0x1a23974094b23858604864a3748366238ba86a9b9310219b61240,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0], exclude, exclude, color 0x1943a728856a243973857071a53898963552764a4569a1201016230, exclude, color 0x6329187aa4585620337856751649a45641a397973828a1102024350, color 0x782135095a37621844395aa74685476a94681526475863102a20130, exclude, color 0x71399726a39258a483508651437a73896a428768519544201016230, exclude, color 0x13956803287a9783687a45516a24993a417645567284a1102290730, exclude, exclude, exclude, color 0x473971898a5a23453046165238968931849a5626457650102127430, exclude, exclude, reject 7, reject 7, exclude, reject 7, exclude, reject 7, reject 7, reject 7, reject 7, reject 7, reject 7, reject 7, exclude, exclude, color 0x8413a86272a96947529570376583894a9625481a3244a1601013270, branch [
    color 0x5443265891376076328b51a38087965a28bab7466712574041230,
    color 0x5384623b19367a76450472589186415b6988b7962712302051340,
    color 0x3a591b0748683745626914576b92a857a3217ab89821301250360,
    color 0x53b348a8a67439267404527168657b2ab5818ba91721301025340,
    color 0xb42532797b1a4676890a589296a37356a4b1598b6712401015420,
    color 0x266140879a8a734563a89527357895943a6749519721301120680,
    color 0x9367258a469335478a4529807359a86a40718a572712612041630,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    color 0x2b392a0476a52b83456ba841376b45769a43759667712011302b0,
    color 0x5127ab434ab3967923036578a639464912a7b9549612605051230,
    color 0x8b5860361aa475456b360297a98b675914b749853912382270460,
    color 0x7935367549068652964a1570348659720481a2484112731803260,
    color 0x917a3723a584a056894685319a389164657268542512702061730,
    color 0x356682441589307942336578b978494781687a545712605091230,
    color 0x784571046724585a9a9512673865a8396a7b94386a31201230450,
    color 0x51394707a98b87965256814ab4a15b6458a37269a812402260710,
    color 0x53612a86673478140479a356b76483a8179459a88421305052160,
    color 0x2357471636806ba734a7b258b3a84518467528918412402051630,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7], color 0x3217a94946a295807864377a165398931a4756a2648651502021430, color 0x128a9a6a48573420969534367583486a58912679584451207071230, color 0x72189466a805917a346583a2067598122704589a345a61293370410, color 0x1342358867aa43295260749568367a5957a12689752281104047130, exclude, exclude, color 0x68395077249863a254562416897a546717983474a15591302210360, color 0x143450a7892236a836725678394a693862897524871971501510230, color 0x83412a89079154aa5796645092167358279a0343567361284270a10, color 0xa3452861232490725769149865a6a79867538a85a67781304041320, reject 7, exclude, exclude, reject 7, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_162 : Classical.choose (branch_form_goal 2 2 [44, 148, 162]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 162] treecertify148_162 (by decide +kernel)

private def treecertify148_194 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x8771189a2a584926535420964192386374a56a4383546793101067520

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_194 : Classical.choose (branch_form_goal 2 2 [44, 148, 194]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 194] treecertify148_194 (by decide +kernel)

private def treecertify148_200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x62974513783629a588341901a820475463678a09a7435654152026310

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_200 : Classical.choose (branch_form_goal 2 2 [44, 148, 200]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 200] treecertify148_200 (by decide +kernel)

private def treecertify148_290 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0x6ba654a0b398214385497b6182739535b1675846a524768a102120430 [(328, 8), (336, 9), (560, 11), (592, 9), (642, 8), (648, 8), (672, 8), (772, 9), (776, 9), (784, 7), (1154, 9), (1160, 9), (1184, 7), (1288, 10), (1296, 10), (2096, 8), (2116, 1), (2208, 3), (2576, 7), (2592, 9), (3076, 11), (3088, 2), (3104, 7), (3136, 11), (4176, 9), (4288, 11), (4356, 7), (4368, 3), (4612, 9), (4624, 10), (4640, 10), (4672, 3), (4736, 10), (4864, 9), (5248, 9)] [color 0x2312974a7914519633675884a9320836a74a57685a7650162024130, exclude, exclude, reject 15, exclude, color 0x2932956aa75946302638747a143897543a58a679465841201015230, color 0x9146830512832a79638a79a9382564a653546759a87651102240130, color 0xa74625096a835938281574126574a4657398461a978981302210350, exclude, exclude, exclude, exclude, branch [
    color 0x93274958467126584a93208a978975aa675a67456503112120430,
    color 0x37915a04212589762488497b65a9419468a6857a6823103570120,
    color 0x92a153a75029b7367586a31952b6ab78965174658b03221610730,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x3428576a37916379a388290a565786a46578a9276504112120430,
    color 0x238a95659431807459116ab4985646294a5638a54b12203036210,
    color 0x1a6bb84573457383659213842a68b74b05a51467a602261810530,
    color 0x28594588301b64735374092864b98b69a05524769a36112120530,
    color 0x9781250a5b8a46b456764531176a518a972342877323103240850,
    color 0x268453a09877483705a1a32968896154567974256513102129730,
    color 0x9a245730b158ba794681879368b914b798525476a823102120430,
    color 0x6a75932438284645689105a772a59170985986735121143370620,
    color 0x3668904429871a14578794a3268b6a9279ba5168a313203270140,
    color 0x78833576794506564982a0b736427b465821b486ab11231203570,
    color 0x68923561472945a8683407692743857038434971b915221103560,
    color 0xa463809421865273b48257ba163a6795674856741a13102250830,
    color 0x3a1980a8752917a38495438bb94a5719b54254674b23102720130,
    color 0x39613082619586457847592667584524971a45737a13203240160,
    color 0x78435a368a1656a04154b70837482670384b613a9415221207650,
    color 0x767a2305b923b9346979683b45487364567542878911102240130,
    color 0x726150a8b2478959b4637658a8b966a9b82695a49411207570210,
    color 0x57683a0698a7454573a91786694a11824967839494122033102a0,
    color 0x212459083538693a456032a8683297486b2a96419817791410730,
    color 0x2837856419603794b627b438493289b812a32649b617106092170,
    color 0xa16378379256470566a305186849a75438089a745414221203760,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0], exclude, exclude, exclude, color 0x942946037518216a3678583a794a48951a769425476753102820130, reject 7, reject 7, reject 7, reject 7, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude, exclude, color 0x28741946621a8920757a393657831a4543598a783649a1206054210, exclude, color 0x5273157a24946808734664918a0a548936829716a37a81251035240, branch [
    color 0x94453ab5a28316b436580260592b69aa890b36986712431012450,
    color 0x84b7501b399704123a7421396596b5a26757563b561320424b710,
    color 0x2338a764895603465871572649964a87459145789712301012360,
    color 0x54a764324396abb637a251b07472b411830a87536712165052a40,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6a9557382a81026b569079b3583645727898b1a7a713261103250,
    color 0x6bb856564159a8a409b8124706a2493980b15a494912331302560,
    color 0x984b0821734317a88749aab354925a74b65ab5277a12103290140,
    color 0x6a85064b12752348b675a357683a8518b7a896b4a112104430250,
    color 0x3a67088295a782414564869537276a557a61349a6511203430180,
    color 0x2726494537980a586423415869a32647582968528613701013740,
    color 0x254578a4329508683794182ba5b9a5776a4a37b98713402021350,
    color 0x8185b5a4472b6176b0259067846548367a0426a1a412331305280,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7], color 0x278a367a61412405868097596a48342675a28931578491231503760, color 0x72a93561864892a460575413708a7495673084413692a1221803650, color 0x79258046318124a37863793429685839564675a6497971102520130, exclude, exclude, color 0x1a2480a529332767385a67589427428986473539481951601610320, color 0x432a5176772940887295946825a8a92616538aa5931581604041720, color 0x46635159398756479a06a304718874a2543980187a9871221203560, exclude, exclude, exclude, exclude, reject 7, reject 7, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_290 : Classical.choose (branch_form_goal 2 2 [44, 148, 290]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 290] treecertify148_290 (by decide +kernel)

private def treecertify148_304 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x241a539846a2325907a96386517a76458983576846315987201014320

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_304 : Classical.choose (branch_form_goal 2 2 [44, 148, 304]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 304] treecertify148_304 (by decide +kernel)

private def treecertify148_322 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x964a27a8193762854831602315249a2198a58796343657a4104057620

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_322 : Classical.choose (branch_form_goal 2 2 [44, 148, 322]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 322] treecertify148_322 (by decide +kernel)

private def treecertify148_324 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x9a461463a21885319387205738954a5793a67452a8674151201076230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_324 : Classical.choose (branch_form_goal 2 2 [44, 148, 324]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 324] treecertify148_324 (by decide +kernel)

private def treecertify148_328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x4682397a983563874a4960151a962854675138a215793417102025360

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_328 : Classical.choose (branch_form_goal 2 2 [44, 148, 328]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 328] treecertify148_328 (by decide +kernel)

private def treecertify148_336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0x2354920a17b93b46589a263a67859b72a48635757369b465101140320 [(530, 8), (546, 7), (560, 2), (584, 6), (770, 10), (772, 10), (776, 11), (1058, 10), (1072, 7), (1090, 8), (1096, 4), (1154, 8), (1160, 8), (1184, 10), (1216, 8), (1282, 8), (1288, 8), (2096, 9), (2116, 8), (2208, 7), (2308, 8), (2592, 4), (2816, 10), (3076, 8), (3104, 10), (4164, 7), (4256, 8), (4356, 9), (4384, 8), (5136, 2), (5152, 8), (5184, 2), (5248, 11)] [exclude, exclude, exclude, color 0x4187957a639272a538250719564346a9a6892464897541301016230, color 0x21983a868734135942a305657a9659a876459126a78542401016230, exclude, color 0x8a6496124572357a3249a0a125898326186a4935467571035081420, color 0x8337942a750519836a507819a52456a679821436a98282041614350, color 0x71289485a621734852a0694a896a4583596a6137945453201016320, color 0x8248930217a259397a626a59847a867436586589a47563101140320, exclude, exclude, exclude, color 0x862147935241359a724898165a5697697a843756894543201016320, reject 7, exclude, exclude, exclude, reject 7, exclude, exclude, exclude, exclude, exclude, exclude, reject 7, exclude, reject 7, exclude, exclude, exclude, color 0x326345a189a752548720176494536826798a186243aa81031076250, exclude, color 0x1a869032430687153657a79484961a435a7987a9345791262280310, color 0x325148968a725789796403874259354a45761a654899a1302021630, color 0x2493695526a8a174a73208679a84957954a3867395a451201016320, exclude, color 0x426a569948227573581037942a7263863579134789a181014036520, color 0x1524a793852a346847027364998276872a1935697a2961805051a40, exclude, exclude, reject 7, exclude, reject 7, reject 7, reject 7, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_336 : Classical.choose (branch_form_goal 2 2 [44, 148, 336]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 336] treecertify148_336 (by decide +kernel)

private def treecertify148_546 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x8a58a403495a2134686395732167987983515679a4267596102210430

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_546 : Classical.choose (branch_form_goal 2 2 [44, 148, 546]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 546] treecertify148_546 (by decide +kernel)

private def treecertify148_560 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0x46613b2427a812895375304891ab958b7935a647395a8454201016320 [(584, 7), (648, 11), (704, 9), (772, 7), (776, 4), (1042, 1), (1058, 11), (1092, 8), (1104, 11), (1160, 9), (1184, 10), (1282, 7), (1288, 2), (2308, 11), (2320, 10), (2336, 11), (2564, 10), (2688, 7), (2816, 11), (3088, 6), (3136, 8), (3200, 6), (3328, 11), (4176, 11), (4368, 10), (4384, 7), (4612, 10), (4736, 6), (5124, 11), (5152, 11), (5248, 10)] [color 0x468a7206942325798398a658134945a667a98334576a31201510720, color 0x951832672379a138447205864a98a96769a5164a587542301016230, exclude, color 0x3792a1081a5592436248594892aa5628836a97471a5653601140320, exclude, exclude, color 0xa382560279364857a35291791827928141573945376981406640320, exclude, exclude, color 0x5863392267912947430581a754a5879764a31543a89458201016320, exclude, exclude, color 0x5472a59023683762568a494987a29674167489534769a1103310520, exclude, color 0xa9376589723a28405935a8562795461a46376829374841102016350, exclude, color 0xa479235a87658026932975612848192a956817543674a1034301520, exclude, exclude, color 0x1a978693a5843103854951876642757436a97a53869692201017320, exclude, color 0x74315892a97a21608865a319845a42696754687539a953201017320, exclude, color 0x8397610189324653a427857a1a25793548975476839562601140320, color 0x2853917451836790a7a98296464571a746855a43267643102028310, color 0x5265348436118927930a9146a84275869354a718345a77201096320, color 0x275336a2951663892784038254a9a8474675891a467141102075630, color 0x3965230812478a2955a84646774593a459672a184759613011a0230, color 0x98a5360185979268346727a4117a456378543297a585a1302420610, color 0x538442699726078a7436352149a74526a35986a5397781081102640, exclude, exclude, exclude, color 0x195223a472830467a4918674a5169863a9878753962941052605310, exclude, color 0x53832059487479676a422516864a5367498a967a284a81301210730, exclude, exclude, color 0x835987063547a4628a635927a39694a3476598a2176591102210830, exclude, color 0x7541968935a8a29064a83295436475a84137827419a671702023150, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_560 : Classical.choose (branch_form_goal 2 2 [44, 148, 560]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 560] treecertify148_560 (by decide +kernel)

private def treecertify148_578 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x7926a25964355786a3a28099813427a47834567894376583101014620

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_578 : Classical.choose (branch_form_goal 2 2 [44, 148, 578]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 578] treecertify148_578 (by decide +kernel)

private def treecertify148_580 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x13548263a7299a4082897a3617a534a89677654867415945201016230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_580 : Classical.choose (branch_form_goal 2 2 [44, 148, 580]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 580] treecertify148_580 (by decide +kernel)

private def treecertify148_584 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x675389063524a2379961a587192a5454618a936472a8364a102810350

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_584 : Classical.choose (branch_form_goal 2 2 [44, 148, 584]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 584] treecertify148_584 (by decide +kernel)

private def treecertify148_592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x91a96738862372a5423540754728864a93a659847a539645101016320

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_592 : Classical.choose (branch_form_goal 2 2 [44, 148, 592]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 592] treecertify148_592 (by decide +kernel)

private def treecertify148_642 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x42743109173985326238a65a59871465a8789a65478a9656201140230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_642 : Classical.choose (branch_form_goal 2 2 [44, 148, 642]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 642] treecertify148_642 (by decide +kernel)

private def treecertify148_648 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x3119632876957860a9473a5825749665428a493457318a4a201012360

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_648 : Classical.choose (branch_form_goal 2 2 [44, 148, 648]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 648] treecertify148_648 (by decide +kernel)

private def treecertify148_672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x2734720a61519856343a98539146983a79a67524689a5756201140230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_672 : Classical.choose (branch_form_goal 2 2 [44, 148, 672]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 672] treecertify148_672 (by decide +kernel)

private def treecertify148_704 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x4287650a93a319729563818349a773864746528891764556201140230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_704 : Classical.choose (branch_form_goal 2 2 [44, 148, 704]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 704] treecertify148_704 (by decide +kernel)

private def treecertify148_770 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x482576092a75723a864985183794121a269a95486354761a103630520

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_770 : Classical.choose (branch_form_goal 2 2 [44, 148, 770]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 770] treecertify148_770 (by decide +kernel)

private def treecertify148_772 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x2337980159a4176a2628953a965384a4683764558169a754201170230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_772 : Classical.choose (branch_form_goal 2 2 [44, 148, 772]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 772] treecertify148_772 (by decide +kernel)

private def treecertify148_776 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0xa2837481a953679046537a8416a52946597143a529384759102021360

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_776 : Classical.choose (branch_form_goal 2 2 [44, 148, 776]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 776] treecertify148_776 (by decide +kernel)

private def treecertify148_784 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x32a6170518328453774596249618785a983a7969486a3565201140320

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_784 : Classical.choose (branch_form_goal 2 2 [44, 148, 784]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 784] treecertify148_784 (by decide +kernel)

private def treecertify148_800 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x97731805638a24569348a81a97356a3784a2657549217665201140230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_800 : Classical.choose (branch_form_goal 2 2 [44, 148, 800]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 800] treecertify148_800 (by decide +kernel)

private def treecertify148_832 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x72438705138a45939876298a61359a36726495865971a465201140230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_832 : Classical.choose (branch_form_goal 2 2 [44, 148, 832]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 832] treecertify148_832 (by decide +kernel)

private def treecertify148_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0x138465902a599ba13646783b45728a1b73976b8b3284a956102240310 [(2116, 8), (2308, 5), (2368, 5), (2564, 4), (2624, 11), (3076, 7), (4356, 10), (4368, 6), (4624, 8), (4640, 7), (5124, 7), (5184, 10), (5248, 1)] [exclude, color 0x24a375169573749438a0165088246556a980913827a871231026940, exclude, exclude, exclude, exclude, color 0x253634578a47905937a441896648a2869a13a273865571205021340, color 0x2398515a4346509496386739a8a63776184242768a5571205021430, exclude, reject 7, reject 7, reject 7, color 0x2592a143731a83605385794a89774869467591642a5671602024130, color 0x6178493236243890a853a775696582954a86a179564571201014320, branch [
    color 0x43b82b09073a2685657892ab8a4195a977368145ab12163130720,
    color 0x843896215472a159170954368ab56b9a82a4b3584512304036210,
    color 0x4639285a717a2436a654931a738539706284597a7412184065210,
    color 0x7a86b303b48693456754592a4589128ab169a24ba712103210650,
    color 0xa75540918449261557668a92b68264a3b18a934b6a13201320450,
    color 0x3824325694940b79a5a7636a9576753821673a597512401016240,
    color 0x329644b64a9538670683a0a8b165b14825293b417312593051260,
    reject 7,
    reject 7,
    reject 7,
    reject 7], color 0x35264915249a8407a128563872a6596197a5783a259831403076140, exclude, exclude, color 0x9867904a319412a656577513848a6725a0797258346561243320910, color 0x2335289491aa74374602658a99157656a7426235894841103065210, color 0xa673174481392350a548a9629588697445679285671851302021a30, exclude, exclude, color 0x217357a486343296081258640a4978724086926a547861315507230, color 0x4a82495273582045698a61a7956a877934162369a48861302031450, color 0x2a575496a38426767980516a0384597193058791a53831482021740, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2096 : Classical.choose (branch_form_goal 2 2 [44, 148, 2096]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2096] treecertify148_2096 (by decide +kernel)

private def treecertify148_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x38231a96795182943641a0897a83657456a4657478a59256102027130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2116 : Classical.choose (branch_form_goal 2 2 [44, 148, 2116]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2116] treecertify148_2116 (by decide +kernel)

private def treecertify148_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x6214a84247187593a9a3702375689376825a6948a1925489101056270

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2128 : Classical.choose (branch_form_goal 2 2 [44, 148, 2128]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2128] treecertify148_2128 (by decide +kernel)

private def treecertify148_2208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x879643102a45931273576140a9689856468457a63a9842a5132280710

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2208 : Classical.choose (branch_form_goal 2 2 [44, 148, 2208]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2208] treecertify148_2208 (by decide +kernel)

private def treecertify148_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x849352a1635297446720aa51436968943372a685682a3718101075240

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2240 : Classical.choose (branch_form_goal 2 2 [44, 148, 2240]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2240] treecertify148_2240 (by decide +kernel)

private def treecertify148_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x13a754662589a240374839a3962a85a93174756912456726102071430

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2308 : Classical.choose (branch_form_goal 2 2 [44, 148, 2308]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2308] treecertify148_2308 (by decide +kernel)

private def treecertify148_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0xa21593778426483092954a3376586941a4a98521a2576487107061230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2320 : Classical.choose (branch_form_goal 2 2 [44, 148, 2320]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2320] treecertify148_2320 (by decide +kernel)

private def treecertify148_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0x4a9423057137695823568b861937ba7646b87517869b4289102240530 [(2564, 4), (2576, 4), (2624, 5), (2688, 3), (3076, 10), (3088, 10), (3136, 10), (3200, 10), (4144, 10), (4164, 1), (4176, 10), (4256, 10), (4288, 10), (4356, 10), (4368, 10), (4416, 10), (4612, 9), (4624, 1), (4640, 9), (5124, 4), (5136, 4), (5248, 1)] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2183094395547263a85a72684a75697954868347a91841201610320, color 0xa7576a6389120a69353254968463759a875429843a7541102027160, color 0x4139658a5479a376042657308a85768705423472859981213201460, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2336 : Classical.choose (branch_form_goal 2 2 [44, 148, 2336]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2336] treecertify148_2336 (by decide +kernel)

private def treecertify148_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x4a1835a53192937653078790586282465862790746a89197141604350

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2368 : Classical.choose (branch_form_goal 2 2 [44, 148, 2368]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2368] treecertify148_2368 (by decide +kernel)

private def treecertify148_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x8a6351a976428390573984a19236757583445764791a6856102021a30

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2564 : Classical.choose (branch_form_goal 2 2 [44, 148, 2564]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2564] treecertify148_2564 (by decide +kernel)

private def treecertify148_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x1654a02258a827359a32694357689763a673984a83617478101410250

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2576 : Classical.choose (branch_form_goal 2 2 [44, 148, 2576]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2576] treecertify148_2576 (by decide +kernel)

private def treecertify148_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x79a970385466a385235672319a48a4839186547872914654102210730

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2592 : Classical.choose (branch_form_goal 2 2 [44, 148, 2592]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2592] treecertify148_2592 (by decide +kernel)

private def treecertify148_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x433162775a92806691834587a94052a198a6453954372692127085310

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2624 : Classical.choose (branch_form_goal 2 2 [44, 148, 2624]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2624] treecertify148_2624 (by decide +kernel)

private def treecertify148_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x122943aa773690535487246872a9a589487531296538a158106061340

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2688 : Classical.choose (branch_form_goal 2 2 [44, 148, 2688]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2688] treecertify148_2688 (by decide +kernel)

private def treecertify148_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x4932756121584396a254074690283764a875690a85763193131087540

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148_2816 : Classical.choose (branch_form_goal 2 2 [44, 148, 2816]) :=
  from_hybrid_partial_tree 2 2 [44, 148, 2816] treecertify148_2816 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify148 : Classical.choose (branch_form_goal 2 3 [44, 148]) := by
  apply from_cover_form_goal 2 2 [44, 148] [162, 194, 200, 290, 304, 322, 324, 328, 336, 546, 560, 578, 580, 584, 592, 642, 648, 672, 704, 770, 772, 776, 784, 800, 832, 2096, 2116, 2128, 2208, 2240, 2308, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2688, 2816] [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 2 2 [44, 148] [162, 194, 200, 290, 304, 322, 324, 328, 336, 546, 560, 578, 580, 584, 592, 642, 648, 672, 704, 770, 772, 776, 784, 800, 832, 2096, 2116, 2128, 2208, 2240, 2308, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2688, 2816])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 162])).mp certify148_162 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 194])).mp certify148_194 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 200])).mp certify148_200 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 290])).mp certify148_290 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 304])).mp certify148_304 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 322])).mp certify148_322 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 324])).mp certify148_324 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 328])).mp certify148_328 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 336])).mp certify148_336 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 546])).mp certify148_546 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 560])).mp certify148_560 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 578])).mp certify148_578 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 580])).mp certify148_580 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 584])).mp certify148_584 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 592])).mp certify148_592 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 642])).mp certify148_642 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 648])).mp certify148_648 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 672])).mp certify148_672 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 704])).mp certify148_704 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 770])).mp certify148_770 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 772])).mp certify148_772 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 776])).mp certify148_776 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 784])).mp certify148_784 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 800])).mp certify148_800 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 832])).mp certify148_832 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2096])).mp certify148_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2116])).mp certify148_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2128])).mp certify148_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2208])).mp certify148_2208 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2240])).mp certify148_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2308])).mp certify148_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2320])).mp certify148_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2336])).mp certify148_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2368])).mp certify148_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2564])).mp certify148_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2576])).mp certify148_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2592])).mp certify148_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2624])).mp certify148_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2688])).mp certify148_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 148, 2816])).mp certify148_2816 ht

private def tree2208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    color 0x35948625162a301857a328497097a4576419a857a5894647123036120,
    reject 15,
    reject 15,
    color 0x64823a7574924073a9a51286309568a46590387835a74937121015420,
    color 0x3472a16463859049a0951367487845a86597a20268975a57123031240,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3a986520063827a5415613a74941856279548a06a9457884123730210,
    reject 4,
    reject 4,
    color 0x814a3596087826a165a69023474765994a20758718934525123340160,
    color 0x43324966a8a64075a82871a5931529359273480895274686116072410,
    reject 16,
    reject 16,
    color 0x9a5a24657078341265632809a78a74916098a54539864184213130520,
    color 0x2173672568358a7a944a86097334579684a902595a348184121016270,
    color 0x71386295a5823430a524a8760936a9757901a63654397168124401520,
    color 0x492656143a2570763828a6934089a7651380a977a3984183152021560,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2208 : Classical.choose (branch_form_goal 2 3 [44, 2208]) :=
  from_hybrid_partial_tree 2 3 [44, 2208] tree2208 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H1_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 2 3 [44] [148, 2208])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 148])).mp certify148 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 2208])).mp certify2208 ht
