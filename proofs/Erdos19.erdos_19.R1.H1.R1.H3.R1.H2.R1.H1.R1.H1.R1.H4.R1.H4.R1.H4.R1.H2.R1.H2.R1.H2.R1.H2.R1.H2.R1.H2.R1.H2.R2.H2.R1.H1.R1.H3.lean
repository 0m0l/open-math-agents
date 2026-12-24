import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2816_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x532965a412038745275367968a468a3964392aa4296481710071250, (packedPaletteRows 6 0x2b1011440a9404c880228110a0)) [(0x4637a7251302a547928347829365629864a597948a6581310061420, (packedPaletteRows 3 0x4488022815120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x573262941a826305a5477895457a696947a2a469271483110031250, (packedPaletteRows 5 0x1388089200450221811042)) [(0x573845346902159a8675792a8a431664a8799276834681210024510, (packedPaletteRows 4 0x7a401ca00228150c0)), (0x47295425860312a9682779386a571865a9748376a45681310035410, (packedPaletteRows 4 0x4c404c80822805082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a290434953769a45376751234a34a7876a85287519582110021630, (packedPaletteRows 5 0x15c00894044882242110a0)) [(0x452789a6193750238a579538246a365976438942781286110041750, (packedPaletteRows 3 0x56202702070a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x512468243636928342a77a895935a76054a975a3946980811701420, (packedPaletteRows 5 0xb8801a0154809a240f102)) [(0x512643234848a79795a66a384546737029633695a27980811701240, (packedPaletteRows 5 0xb8801a0154480a1415082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56284568aa31709935822493a5772958749621a6748781310036150, (packedPaletteRows 5 0x158406a080450122405110)) [(0x46379271a025376398a58546397756386a9842845a1582110041230, (packedPaletteRows 4 0xac083508022815120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4326956780314a9857a597286638a77a246384a6253781510032410, (packedPaletteRows 5 0x5c00ac0804500a2213102)) [(0x5326a469303172562874a86955a9287853a99745a62281410074310, (packedPaletteRows 4 0x3a014484264041140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x392578634563a1a8572406973193a475a026a426918680811729530, (packedPaletteRows 6 0x2780098104a012c8092240f102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30a88796458973a4597262134084a53643092a75149952115201780, (packedPaletteRows 5 0x15c007c40360422500d210)) [(0x3548a721608275347295678539a637945946a339864962110041270, (packedPaletteRows 3 0x56202a5011220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a27685760382a16597274563945a761849a13a9458582310034120, (packedPaletteRows 4 0xae004e2026440f202)) [(0x4726435092380a796a846a84254369792653a179863580811321740, (packedPaletteRows 2 0x1e8403402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x352867a350846a29a86417853843675a3794472913a972110041280, (packedPaletteRows 3 0x56201b020b402)) [(0x3078875a65497a35a9691340739648a405634659128962112201570, (packedPaletteRows 3 0x5520225009202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3427aa698439786a432514967726487863a29537128680110021340, (packedPaletteRows 5 0x158805c082d0096500b220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x30683728359a8244276a6814a097a593a4097394167942115501280 (packedPaletteRows 4 0x7c402e100f0215440),
    share 0x432278543630492a8746756a998a716a98737153a84180511605320 (packedPaletteRows 1 0x13880),
    share 0x35983742a02a978659671043875936608a43483215a952115401270 (packedPaletteRows 1 0x15440),
    share 0x3720556845367845a3941a387674a97a684269871a2482110021530 (packedPaletteRows 1 0x13810),
    share 0x512846993562a73a58a40267969a787849066a37548480311731520 (packedPaletteRows 4 0x2e004e102b0203402),
    share 0x658527489a2430597a32231746896738765a9448a79483110061520 (packedPaletteRows 1 0x15840),
    share 0x436843579529034965a263274149687586a31a75869780211201540 (packedPaletteRows 1 0x15880),
    share 0x347986512029a73367a67924568a957a45694563a81582110041320 (packedPaletteRows 1 0x15810),
    share 0x876369a454792453277230586927633294682148359a50511801470 (packedPaletteRows 1 0x11880),
    share 0x5393563624a87a756824a6059672a9798a038149237780411241350 (packedPaletteRows 0 0x0),
    share 0x64513a672309598752459328a5968a71846387a3916380210274150 (packedPaletteRows 0 0x0),
    share 0x533a9451774280396a48748654569a6893528a25691672110021340 (packedPaletteRows 0 0x0),
    share 0x13806958a93a4746316472519a986762748a3549768472510025310 (packedPaletteRows 0 0x0),
    share 0x638728704159a952a13574628a653769a837149368a572410046120 (packedPaletteRows 0 0x0),
    share 0x4a395680359476478384156298674a673982392516a572110021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4108 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4108]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4108] treecertify2816_4108 (by decide +kernel)

private def treecertify2816_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3427058514678a9a92354369279857237928546a478281610064130, (packedPaletteRows 3 0x56202b0215088)) [(0x592a26347961402453863879527528a3738a94a3714488110057120, (packedPaletteRows 3 0x4f0026810d210)), (0x542707845936827a681268459793a6257129a89346a681310034150, (packedPaletteRows 3 0x562012810f208))] [exclude, color 0x305786415260a39238583a796a394a79586289748921412407130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x362789143967805a536a58642752677145385437891984210021360, (packedPaletteRows 3 0x56042a4215110)) [(0x342a7896374950aa3988574a2652417165391683579586210021340, (packedPaletteRows 4 0x9c402520265015202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x592368834241a29a94776498437a656083791765a83780211503240, (packedPaletteRows 6 0x27800b8809a015442221115082)) [(0x312543247359a68a95665783648793702945784a519980811607a30, (packedPaletteRows 5 0x158801a0454408a1105082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45298376223a80546596517298a9468768574173964781310041320, (packedPaletteRows 4 0x5a045482022815108)) [(0x4237a8645027a985462651273a9a327679654168459581310031420, (packedPaletteRows 3 0x4540264101140)), (0x492a507346310a9a98535487267536a46754898295a081210627130, (packedPaletteRows 5 0x13c009a0844841e4107110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47369665a02457889573512864a4397934a8827a439581210021760, (packedPaletteRows 4 0xac084480822815102)) [(0x452793785037684697265a829494a561a42884253a1281310061370, (packedPaletteRows 4 0xaa083c84022813102)), (0x4528a764503194a6a279537681a382784965692587a781310035410, (packedPaletteRows 4 0x2e004e040a4041140))] [exclude, color 0x462757349315408a755a876968a642987a7328641802311062350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a2463689375a6274245709a91657479a4621439a26780311021350, (packedPaletteRows 8 0xae00550222421120889014444222111102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3048362755a104857a978a96234938a79865326a395952114206170, (packedPaletteRows 5 0xd880ac203e04028209208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x357846532021934a6897925684978a483a6546a9173962110075120, (packedPaletteRows 4 0xac405604168049202)) [(0x3098876495836a165386753409a459a709434175328952112207160, (packedPaletteRows 3 0x54a02a4215202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x512699453836a47456a732983a8762687504479a856a80211021530, (packedPaletteRows 4 0x9c400d02068049202)) [(0x4826a7593a36420754874a8991784565879a1395a76580311061340, (packedPaletteRows 6 0xb80158408a0114a00a4105202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x372536418697aa689456928784a632782439954a213280110074160, (packedPaletteRows 5 0x158107a043d0096500b208)) [(0x4627553486159729aa589346834a277a682939a2187280110063140, (packedPaletteRows 6 0x2b020d4086a013ca0264207202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3058269a8529a4137647684509473a568403791973a942112608150 (packedPaletteRows 3 0x1e200f0215480),
    share 0x35782743a0916786859680795a8a545903a64a961239a2112403170 (packedPaletteRows 2 0x1b020b402),
    share 0x40296158273950654896341a613a747495a82a67485a88310732910 (packedPaletteRows 1 0xb880),
    share 0x512268357634a85723472a5979854270a8934a63978a80611401650 (packedPaletteRows 2 0x68103402),
    share 0x5133a657206944389846703a69a2387895a49746852480211271530 (packedPaletteRows 3 0x5540068103402),
    share 0x3627a6435029a318749957364aa5498772985665a82584110026130 (packedPaletteRows 1 0x13810),
    share 0x4693a2357024389742a85964a38547782953a357861581610061240 (packedPaletteRows 0 0x0),
    share 0x538a734691294855a687356961527a647309986427a780211203450 (packedPaletteRows 1 0x9880),
    share 0x2646394525a939376a329478146a787802437185a26380511701590 (packedPaletteRows 2 0x271015810),
    share 0x5449a69625a37826a2365089a17589798402126834a780311321450 (packedPaletteRows 0 0x0),
    share 0x46395a47250a142936329745a3546979a382216573a580110726140 (packedPaletteRows 1 0x13880),
    share 0x4358695a404789359a79a468a2671561752818236a5672310021340 (packedPaletteRows 0 0x0),
    share 0x83a377465230848694591a639564376175485a48297671220015230 (packedPaletteRows 0 0x0),
    share 0x13592a6049a8759a3654371887469568253a7683529372410046210 (packedPaletteRows 0 0x0),
    share 0xa697438037546a689154379285431a612587967a528572410021630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4132 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4132]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4132] treecertify2816_4132 (by decide +kernel)

private def treecertify2816_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x392a067355789451486864231aa74664835a2956a89481210023510, (packedPaletteRows 5 0x13c009a103c481e220f104)) [(0x5722067a6485a284a93931827537494659837a9438a381610051620, (packedPaletteRows 3 0x4e041ea005220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45290376a5a389476831247a785a2426947153782353816100526a0, (packedPaletteRows 3 0x4c84264115108)) [(0x63270574a319a6869a4657835748928593472aa8259981410035160, (packedPaletteRows 4 0x2e0056040e8105210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x523774816a4360358a987a9356a6523898a71492874640112052130, (packedPaletteRows 5 0x5c0049403c8826420f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4066552387a46931574738092679638947302593475952111208460, (packedPaletteRows 7 0x56202b0211804a94054882a4215204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30276247658039635a179a644582375612948aa9482988110452170, (packedPaletteRows 3 0x56200f008f220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x9827041a8490721653762584679835583196745a479052130463120 (packedPaletteRows 5 0x13880ac0856012a900b204),
    share 0x5277139616a394a97354306a58934578a84716496a7640122502130 (packedPaletteRows 2 0x231005408),
    share 0x30a8969255632a45963548a7021a84783049a678346962111408320 (packedPaletteRows 2 0x2b800f804),
    share 0x6520683174389a17a8279563a497519582a743a5398384210045210 (packedPaletteRows 3 0x36201b008f420),
    share 0x30a865479648529a3678a30541678972509a63274a9952111307280 (packedPaletteRows 1 0x15c00),
    share 0x542087a396a5732981479586a58647961734a26479a683210021350 (packedPaletteRows 3 0x4e0112a009420),
    share 0x633802467890719286342a6537742356794258842a90a1510594130 (packedPaletteRows 0 0x0),
    share 0x64a3973a475302825799572a63785a526849a336281281410061470 (packedPaletteRows 1 0x13810),
    share 0x65759a3782a6852657974693189a64942037a51a425480311301260 (packedPaletteRows 2 0x2b1013804),
    share 0x6389537924690843152a7836a73452451627988a749782110065130 (packedPaletteRows 0 0x0),
    share 0x45902782859a2a639537a814743a568632745964529a81310047210 (packedPaletteRows 1 0xd804),
    share 0x5229614983704968783670457594360748651a75289643112052130 (packedPaletteRows 2 0x2b1011810),
    share 0x7598a31287630443195539728a6823791675844a596a82140062130 (packedPaletteRows 0 0x0),
    share 0x13474968342605a7894a587669257885673921596a1572310021340 (packedPaletteRows 0 0x0),
    share 0x93a0746428a546958851346a7a461916859723528a9672310031240 (packedPaletteRows 0 0x0),
    share 0x05168799874a45a817403a563927568a619074a8249972162402150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4162 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4162]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4162] treecertify2816_4162 (by decide +kernel)

private def treecertify2816_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x31286a7644792594278a53708675649369583a8a569582011031270, (packedPaletteRows 6 0x2b02094201a044482262409108)) [(0x49285675a3157418793750238aa73486639a42a6894382011402950, (packedPaletteRows 4 0x9e00354016240b108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3125467525849a973262406738a73263a8597485369688011901520, (packedPaletteRows 5 0x158101a0124482a2215102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a259765746253862250869319a827749a56714398a684011301420, (packedPaletteRows 5 0x15c0089082c82164051108)) [(0x48297674531a49a48a50896719756865239a576a823682011305240, (packedPaletteRows 2 0x130213202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3126395844739184a6346a905775246876581398a63582012072140, (packedPaletteRows 4 0x9c4055042a440f208)) [(0x312758495543716a983563a09796237878691474a68482012062150, (packedPaletteRows 3 0x5508225015210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3480952637a43875841697580237a5a0673881a6723942114206150, (packedPaletteRows 4 0x5c403604128055202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41274256835674394276029558a9327a95846753984988011301720, (packedPaletteRows 4 0xac400d02068055208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34283a45951276a37960a4387956387869145648197682012704130, (packedPaletteRows 3 0x5620270211280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x312976537653484a561840951776a849796a3583976582012402310 (packedPaletteRows 4 0xac4056042a8403408),
    share 0x312a74583638518a9475407691986775a3647652a48682012402310 (packedPaletteRows 1 0x13880),
    share 0x512437348467892849a6702585a6237a5269a927658683011051430 (packedPaletteRows 2 0x68103402),
    share 0x3450654382834717a68745a38273697a6985795a162962110025140 (packedPaletteRows 1 0x9408),
    share 0x4523679375a47842a850972661a5396479381a84563982011301420 (packedPaletteRows 3 0x5604168415402),
    share 0x5603064152389a49723237645875a68474985245279988110276130 (packedPaletteRows 1 0x15810),
    share 0x5787343264a568a43893a97026425985942a18297352960110a1860 (packedPaletteRows 0 0x0),
    share 0x63a9738154285025387576945423677640987a62938820112946150 (packedPaletteRows 0 0x0),
    share 0x62826a587439826a953a096447a56175248939574a8981011405260 (packedPaletteRows 1 0x15880),
    share 0x52a6a764879545289239540776854a6730a28197a26980118426150 (packedPaletteRows 1 0x7810),
    share 0x3228476689027a361956a872a97253738a9661579a3485110035120 (packedPaletteRows 1 0x13810),
    share 0x13748a4725963832a69097a8964a526435786a89374872011501320 (packedPaletteRows 0 0x0),
    share 0x8336758542975a739740983691543662a5481942685472011601230 (packedPaletteRows 0 0x0),
    share 0x56973415834997a3834098762347a66a851942716a5871022602130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4164 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4164]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4164] treecertify2816_4164 (by decide +kernel)

private def treecertify2816_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5436a69782749a78a45a46980291234672356858617180311023540, (packedPaletteRows 3 0x16102b0205208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x30984576548739435826810529a98672539061647a3962114201780 (packedPaletteRows 5 0x158107c0254882a4215204),
    shareMany (0x583796540219a736a427486962389494a673157568a482110035120, (packedPaletteRows 5 0x138048a1045011e440f208)) [(0x4123675473428a8954668793a7698595a820733976a580211031240, (packedPaletteRows 3 0x4e0106810d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3068958658374a1577a596084a3892624051977a392972113206180, (packedPaletteRows 3 0x56042a8109208)) [(0x30984569523a7414376a3509456a78647081a387394972112206150, (packedPaletteRows 3 0x5504164811210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3527a748482347526861a7932368a5a5946781639a5980110051420 (packedPaletteRows 3 0x36040f008d208),
    share 0x4729669403a8473895aa51632763a78975864147a59582110021430 (packedPaletteRows 2 0x2b0211420),
    share 0x3068aa285239464936774802a557486714508a46379982113701620 (packedPaletteRows 2 0x170815500),
    share 0x4329764a530648a13657629468752a25a9378492a15180711502360 (packedPaletteRows 1 0x11408),
    share 0x35a86675071354379784932a4279386284a915964a5952110026170 (packedPaletteRows 2 0x2b8007804),
    share 0x472647593126a34588597a462a3948960a851785793580112607140 (packedPaletteRows 2 0x270087420),
    share 0x35692687723045a68538492a671a5729738a941a385580411401320 (packedPaletteRows 1 0x5840),
    share 0x5494379302768a352a41387256a61986a574931493a782610051420 (packedPaletteRows 0 0x0),
    share 0x43735698627495942a37a8361a5478a5296073137a9580211601240 (packedPaletteRows 1 0x15804),
    share 0x537a5742027589a4836192479867a384a39651946a8482110031520 (packedPaletteRows 1 0xd810),
    share 0x42676749342a978a3a5834963125868630975a97382280511501740 (packedPaletteRows 1 0x15810),
    share 0x43a75902976487546361285978352a956873a1a6987582110031420 (packedPaletteRows 2 0x1b0209804),
    share 0x5449361a03a75876345159872a82967475869182a96672310021340 (packedPaletteRows 0 0x0),
    share 0x54a76639432507687547698a9a23868513a927948a3372110021560 (packedPaletteRows 0 0x0),
    share 0x63a04659973a813a435268477826359478512aa4789472110026130 (packedPaletteRows 0 0x0),
    share 0x5386a40348a947963156372aa36975749256811a479672810021430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4226 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4226]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4226] treecertify2816_4226 (by decide +kernel)

private def treecertify2816_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3058947552194684a78305a64a67386a4780396a834962112207150, (packedPaletteRows 3 0x3e042b0095408)) [(0x308834a35219475a76a408394759687964503a965a7972112206180, (packedPaletteRows 3 0x2e101b020f204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x582a97a96342803467463a59918367657a841752498480211051230 (packedPaletteRows 5 0x784069201c842a4115202),
    reject 15,
    reject 15,
    shareMany (0x342737564982628568421a615a9385a9764227358a9980110045710, (packedPaletteRows 5 0x78103c0225022a8089402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3058997a561843453723450a42765a64a027938a496982118602150 (packedPaletteRows 2 0x1f0215404),
    share 0x5624775903479a84a249a8573a26486321977165823988110036140 (packedPaletteRows 2 0x1a8215408),
    reject 15,
    reject 15,
    share 0x572807483165375648379a96243846a532873549672a80110924510 (packedPaletteRows 1 0x5c00),
    share 0x455a276802a635839961a5743497181392647a48a93687210041250 (packedPaletteRows 1 0x13810),
    share 0x5497267432685aa734392a081864977a8953a159347680211301520 (packedPaletteRows 0 0x0),
    reject 15,
    reject 15,
    share 0x6354574a438696aa2847538192377560928a17865a9380211201640 (packedPaletteRows 1 0x15810),
    share 0x46574a327089a94a58674323495a93572168813a269780110235140 (packedPaletteRows 2 0x2b0213804),
    share 0x348a5683032a8595715694729a76147639a5512976a672410021340 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x9370567aa84313a54293683458971584692a862951a672410025130 (packedPaletteRows 0 0x0),
    share 0x69368903684aa752473a587958418541679a45a7291571320012630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4256 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4256]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4256] treecertify2816_4256 (by decide +kernel)

private def treecertify2816_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3726573a51469a5811483a9784239a4697083569835582012042610, (packedPaletteRows 5 0x15804aa103d021a4411208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5123763938769a24724509a87452897045366983a47488011651320 (packedPaletteRows 4 0xaa100d02068055208),
    reject 15,
    reject 15,
    share 0x346087598739a536217a097986a559063a7283a7625952118206310 (packedPaletteRows 6 0x1380094104a042501128055202),
    share 0x34509489a3867654a67a42988273545216879a7a653962110072140 (packedPaletteRows 2 0xf0095410),
    share 0x38256798547a6792a945a768a169436309477a48623482011031250 (packedPaletteRows 2 0x270203408),
    reject 15,
    reject 15,
    share 0x346034898245a9662978a5756a295978461381563749a2110073120 (packedPaletteRows 3 0x1e04170089408),
    share 0x48907a36327a89a275748693752384a51398464895a396110046170 (packedPaletteRows 2 0xb0205804),
    share 0x4268674a379a38471259701673892663249a9a24683a81018032470 (packedPaletteRows 1 0xb810),
    reject 15,
    reject 15,
    share 0x46964782394a876852607917a29672a39548a178423283011031460 (packedPaletteRows 1 0xb810),
    share 0x345759230661893a6978424825679524387a873a295280110645310 (packedPaletteRows 2 0x2b0213804),
    share 0x133586245a72a92757458a969654a349063867a9843472011031250 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x5376a73941653a4943a867a26935756108942496175471022052130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4288 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4288]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4288] treecertify2816_4288 (by decide +kernel)

private def treecertify2816_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x31a0567a48276986342653980a746915285a9394831940214531260 (packedPaletteRows 1 0x15c00),
    share 0x45787234081246368a96549731a68981269a4797a58961230017230 (packedPaletteRows 4 0xac082d2016840b404),
    share 0x345769372409a88a36278539768451582a967395a76960121105240 (packedPaletteRows 2 0x129009420),
    share 0x4528714a05a193976873564a3794866817a24564572962130028130 (packedPaletteRows 1 0x15440),
    share 0x31674283425a856395a9863773a95865078924a9674980211401230 (packedPaletteRows 2 0x2b0203408),
    share 0x53a99707462a785a3915873646a819861945272768a642130051230 (packedPaletteRows 3 0x5700230087408),
    share 0x3445a637129685685a1756390497864a7a34951983a580212207160 (packedPaletteRows 1 0x15880),
    share 0x4778863905a267324a55a403973748620a438995a46931211601270 (packedPaletteRows 2 0x231015810),
    share 0x3503578246297a843598645a765a4862a480719a137941213701250 (packedPaletteRows 0 0x0),
    share 0x3a88692a0452739355603a8743657175406928658a9981211706230 (packedPaletteRows 1 0xf804),
    share 0x3708482692578573a560873474965862a540936a349951211306280 (packedPaletteRows 2 0x131015810),
    share 0x3704a342658972a545437a068a465765027a3156731961218801240 (packedPaletteRows 0 0x0),
    share 0x350964215802a984a737918465984173a684256587a461230751230 (packedPaletteRows 0 0x0),
    share 0x410a6574395a4279823875068317a6570968426587a962131201430 (packedPaletteRows 0 0x0),
    share 0x3a065721827484a9646091a57148966978402596857941233503210 (packedPaletteRows 0 0x0),
    share 0x17048446293a763925897a0483a59769027854a87569a3211501230 (packedPaletteRows 0 0x0),
    share 0x088654234a175784995067826a75294765901891a54741323306120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4354 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4354]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4354] treecertify2816_4354 (by decide +kernel)

private def treecertify2816_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x537248a10a859784962719684395846396425a17965642130051230 (packedPaletteRows 2 0x2b0807480),
    share 0x5216a8790397a27a6833781459396465a847945716a648120051230 (packedPaletteRows 3 0x56200a8405402),
    share 0x462795a753024873a8464a92a18926789a651962378280311501340 (packedPaletteRows 2 0x27100d480),
    share 0x314565074620387a9598a4767a684976918289561a2982013325140 (packedPaletteRows 2 0x2b1015408),
    share 0x6120547a3842346588567a9193471a7936a57a28653480210537210 (packedPaletteRows 1 0x15402),
    share 0x413872320846672a425a709396a257694a838437956780511531420 (packedPaletteRows 3 0x5504068103402),
    share 0x45a876a92a640593162892731469348784697a57436371520018520 (packedPaletteRows 0 0x0),
    share 0x467563a5029648382a725386a9394572935a54a3971981810021760 (packedPaletteRows 1 0x9810),
    share 0x457763a292648529547689a312a697749065516a437a80311301420 (packedPaletteRows 1 0x13840),
    share 0x539037860465a136469274354527a8a48973a943278781210a52160 (packedPaletteRows 1 0xd810),
    share 0x4662a28452763589713a549227a39874936559763a8980810354620 (packedPaletteRows 1 0x15880),
    share 0x3573695278a346392a49560761a7547406a91a48792980211241350 (packedPaletteRows 1 0x15810),
    share 0x544365a9037241a639896587815679628a13187a364372710025a90 (packedPaletteRows 0 0x0),
    share 0x930725480389784a664215795a96726574184159368871320615320 (packedPaletteRows 0 0x0),
    share 0x6344a5741609189a3a592834873945658a7292a5186572310062140 (packedPaletteRows 0 0x0),
    share 0xa054692340588574245763196948a76a593192167a8071720816240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4356 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4356]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4356] treecertify2816_4356 (by decide +kernel)

private def treecertify2816_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x40688a35512a79472689043a358a7672a6509479645952131108230 (packedPaletteRows 3 0x26201f0095404),
    share 0x32696854470851a3254193a878a4399483568357926950127706210 (packedPaletteRows 1 0x15880),
    reject 15,
    reject 15,
    share 0x32506874718963a49a165874a9135436729889742a3960120834210 (packedPaletteRows 2 0x2b0095410),
    share 0x3876849a1406297750382a2574985496738a6315a79410121a35620 (packedPaletteRows 2 0x270811402),
    share 0x32897532064a7873a57a0396457a616a09528358934981211605270 (packedPaletteRows 1 0x15804),
    share 0x344576a51290a37919536784a639477a6485617495a580212206130 (packedPaletteRows 1 0x13810),
    reject 15,
    reject 15,
    share 0x34035794265a7a349827068a76246803a74576948359a1211508320 (packedPaletteRows 2 0x17100d804),
    share 0x3a064a4238a78756805419756389569280a4823965a951213406210 (packedPaletteRows 0 0x0),
    share 0x28065634457a1917869037857468a3a840698915764941322502130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x290a75610593864563a48995368468491a5781459674a1322702130 (packedPaletteRows 0 0x0),
    share 0x71024758314a6858406529652789978a60343a48967452131907320 (packedPaletteRows 0 0x0),
    share 0x074581a34682296570891486517996a7508425a4976641323305210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4384 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4384]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4384] treecertify2816_4384 (by decide +kernel)

private def treecertify2816_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3256479881758495256847317368a961759234a3649941020016280 (packedPaletteRows 3 0x1e202b0215804),
    share 0x572a963536428936714873953425877125494597182286010041630 (packedPaletteRows 2 0x271015810),
    reject 15,
    reject 15,
    share 0x31734a57289669365284a784562758a6714979a5143942010085120 (packedPaletteRows 4 0xac4036040f0095404),
    share 0x572a73654169745134697aa126483469528748a7692988010023510 (packedPaletteRows 1 0x5c00),
    share 0x5485278367957256aa361428394a6848a73195674356a1020014720 (packedPaletteRows 2 0x271013810),
    share 0xa7895436965864321368754995237a2973a67a469122310100a7150 (packedPaletteRows 2 0x131015810),
    reject 15,
    reject 15,
    share 0x398a6a5962514627286435a6357445372a89572348a241010087160 (packedPaletteRows 2 0xf100f810),
    share 0x468a765278a89637394265645729925a41785729438281010054160 (packedPaletteRows 2 0xf0213804),
    share 0x533686255483a7194741a59828749696873a9a43712471020012350 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x537a4861439762165293a43859a2149a57868634597472010065120 (packedPaletteRows 0 0x0),
    share 0x35536853648749a24976839413277629415a4a58791671020012530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4416 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4416]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4416] treecertify2816_4416 (by decide +kernel)

private def treecertify2816_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x345845269260711a42786174a573a69878a56473849680213503210 (packedPaletteRows 2 0x2b1013840),
    share 0x3483752a068794468295806437958a69a472537a359971211501280 (packedPaletteRows 1 0x15810),
    share 0x3483762492736aa67597695361a45845a970239a314180211504260 (packedPaletteRows 2 0x27080b804),
    share 0x35765628097a237348704a6549687168a0542384a539a1211308270 (packedPaletteRows 0 0x0),
    share 0x3a055687957382a41654982379834a4273a89669a47941210026150 (packedPaletteRows 0 0x0),
    share 0x35477a52a389785939628504197a54843907a213467680211421350 (packedPaletteRows 1 0x13810),
    share 0x51389a827964734920a674584a8173974280a5875a9642131501230 (packedPaletteRows 2 0x2b0213804),
    share 0x1249863a07a324376a9734916595437887692a67158645280051230 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x3a09546824507594149867a2847a96657a198216785961233023140 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x6974868941203678958240714a85230a754621375a9921233015680 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4610 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4610]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4610] treecertify2816_4610 (by decide +kernel)

private def treecertify2816_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x478a7a9898260525971593427864592a5841a775436a61310034120 (packedPaletteRows 0 0x0),
    share 0x869875266975084532953987467543734a863496a21a41210031250 (packedPaletteRows 0 0x0),
    share 0x5483937612a975257616458a7189a6764085a852437680312204310 (packedPaletteRows 1 0x13880),
    share 0x348975a80276a95631659248a827657153a996a3187582410041320 (packedPaletteRows 1 0xd810),
    share 0x258693a7a47869841a71052347632184937a38a2564760516305810 (packedPaletteRows 1 0x13880),
    share 0x435676a24978723943598406814396670385987a352680211521740 (packedPaletteRows 1 0x15840),
    share 0x53418a3927a6a685286493077948357a64912764981641025501230 (packedPaletteRows 2 0x270811810),
    share 0x9364457a7405a856729839641a43626589a7816523a372011201540 (packedPaletteRows 0 0x0),
    share 0x635a2583940aa5647342876997186261358484a6971471720013520 (packedPaletteRows 0 0x0),
    share 0xa39649041a85758466584739425a766917a8871529a571320032140 (packedPaletteRows 0 0x0),
    share 0x8575960369186287a543a629987a24674a15a459178471320035120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4612 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4612]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4612] treecertify2816_4612 (by decide +kernel)

private def treecertify2816_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x49658a37032695634568074a37586175032894842a9981211407260 (packedPaletteRows 2 0x2b100f804),
    share 0x3583a6451270a985354287699174287493a6493675a780211604320 (packedPaletteRows 1 0xd880),
    reject 15,
    reject 15,
    share 0x38044678a43535a69258718a76125263a974756938a951210026310 (packedPaletteRows 1 0x9880),
    share 0x35637a52739847676940a3a19834942750a61a84962480211621530 (packedPaletteRows 1 0x13804),
    share 0x3489a76520a3694987654a7846512198375aa158293570120318260 (packedPaletteRows 1 0xd840),
    share 0x23065a76481530849654987a75194aa85976897a361961322012340 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x290368a158494155786a3997463a751986a286a9472461320072130 (packedPaletteRows 0 0x0),
    share 0x810368250a479a2a7469384736a9962781456a47981743120516230 (packedPaletteRows 0 0x0),
    share 0x92683479410554a357682158762384657a314a85769a61230018420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4640 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4640]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4640] treecertify2816_4640 (by decide +kernel)

private def treecertify2816_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3a899753470272154296431843568a5649783174635051620819720 (packedPaletteRows 0 0x0),
    share 0x64872a68286393625390251742a397379a867a34196a71014904820 (packedPaletteRows 0 0x0),
    reject 15,
    reject 15,
    share 0x27684598865264796547088372647405912a5493172a31313209160 (packedPaletteRows 1 0x13810),
    share 0x366a72475613785524a90648623a251309479243a17780818542160 (packedPaletteRows 2 0xf0215804),
    share 0x6524367608a423792137487a491313296a583984a25488510051670 (packedPaletteRows 1 0x13810),
    share 0x538a9687569aa456334062781794239a58764187529672011201530 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x73056541a7a8769869a3245439283524891a4a91835271620045160 (packedPaletteRows 0 0x0),
    share 0x3774866403651a923a869486a92195278a34a394571471520012560 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4672 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4672]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4672] treecertify2816_4672 (by decide +kernel)

private def treecertify2816_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7398856a24098476146a827337a568546371a964735a91210035120 (packedPaletteRows 1 0xb804),
    share 0x34a56772603a43768951648a6832947489152987413180512205760 (packedPaletteRows 1 0x13810),
    reject 15,
    reject 15,
    share 0x56984967430a7463a2678587a63578a52934a583719491210052160 (packedPaletteRows 1 0x7810),
    share 0x5423796975453a692756a8a1452873a284966879a34180810642350 (packedPaletteRows 2 0x270207804),
    share 0x59360a78928264a46a38597451932819745a957a461643120051230 (packedPaletteRows 1 0x15840),
    share 0x439661a428056a248157683989a73654a9715893472372710021460 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x4305626839286758571a296a948774958a3191a6754571320014320 (packedPaletteRows 0 0x0),
    share 0x3a640351929268524685714957866539487187463a9571720014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4736 : Classical.choose (branch_form_goal 1 4 [148, 2816, 4736]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 4736] treecertify2816_4736 (by decide +kernel)

private def treecertify2816_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x66a38593038a469476a34a857245281974958a57429572110021630 (packedPaletteRows 0 0x0),
    share 0x368676a90a4825483925073a3925475704396854368952111701620 (packedPaletteRows 0 0x0),
    share 0xa6560549843a49387835a402375a897938015227359982116026140 (packedPaletteRows 0 0x0),
    share 0x643493a385077569a95a78638327546479518aa2894572110062130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5122 : Classical.choose (branch_form_goal 1 4 [148, 2816, 5122]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 5122] treecertify2816_5122 (by decide +kernel)

private def treecertify2816_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x4a37853643906268547578a316359764a8927182456572011201430 (packedPaletteRows 0 0x0),
    share 0x5598837a9734a4359743016832476a69a8712a84159471022102530 (packedPaletteRows 0 0x0),
    share 0x5683874395a03795454607287184966497a214a2389972011261350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5124 : Classical.choose (branch_form_goal 1 4 [148, 2816, 5124]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 5124] treecertify2816_5124 (by decide +kernel)

private def treecertify2816_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa768562405782a2538450a3746537906748a34a9816982111306250 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x55089368497a254762348949a37134a76582874956a672110023510 (packedPaletteRows 0 0x0),
    share 0x7680a9062854293734a29648537a5a9473863674815942110367120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5152 : Classical.choose (branch_form_goal 1 4 [148, 2816, 5152]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 5152] treecertify2816_5152 (by decide +kernel)

private def treecertify2816_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5956649a64234a375734085217598a37a8648164279372011201650 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x69a84748311964385a329761579253749a2843a5876372010265410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5184 : Classical.choose (branch_form_goal 1 4 [148, 2816, 5184]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 5184] treecertify2816_5184 (by decide +kernel)

private def treecertify2816_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x536969834072786a454680a217548637895a9142a57472011251360 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x450864a73843269856394a67a45973965182958a762372110025140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5248 : Classical.choose (branch_form_goal 1 4 [148, 2816, 5248]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 5248] treecertify2816_5248 (by decide +kernel)

private def treecertify2816_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6725946320a89461754786138a54675a7923389514a471020135260 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x659526430887943241879a7546a263975a18a819475471320015320 (packedPaletteRows 0 0x0),
    share 0xa57a378296954624631807897a45056874a174618a5641239051230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5376 : Classical.choose (branch_form_goal 1 4 [148, 2816, 5376]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 5376] treecertify2816_5376 (by decide +kernel)

private def treecertify2816_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_6148 : Classical.choose (branch_form_goal 1 4 [148, 2816, 6148]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 6148] treecertify2816_6148 (by decide +kernel)

private def treecertify2816_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_6208 : Classical.choose (branch_form_goal 1 4 [148, 2816, 6208]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 6208] treecertify2816_6208 (by decide +kernel)

private def treecertify2816_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_6272 : Classical.choose (branch_form_goal 1 4 [148, 2816, 6272]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 6272] treecertify2816_6272 (by decide +kernel)

private def treecertify2816_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_7168 : Classical.choose (branch_form_goal 1 4 [148, 2816, 7168]) :=
  from_hybrid_multiple_tree 1 4 [148, 2816, 7168] treecertify2816_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816 : Classical.choose (branch_form_goal 1 5 [148, 2816]) := by
  apply from_cover_form_goal 1 4 [148, 2816] [4108, 4132, 4162, 4164, 4226, 4256, 4288, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 5122, 5124, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 7168] [2, 2, 2, 2, 0, 16, 0, 16, 0, 0, 16, 16, 0, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 16, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [148, 2816] [4108, 4132, 4162, 4164, 4226, 4256, 4288, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 5122, 5124, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4108])).mp certify2816_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4132])).mp certify2816_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4162])).mp certify2816_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4164])).mp certify2816_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4226])).mp certify2816_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4256])).mp certify2816_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4288])).mp certify2816_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4354])).mp certify2816_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4356])).mp certify2816_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4384])).mp certify2816_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4416])).mp certify2816_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4610])).mp certify2816_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4612])).mp certify2816_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4640])).mp certify2816_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4672])).mp certify2816_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 4736])).mp certify2816_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 5122])).mp certify2816_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 5124])).mp certify2816_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 5152])).mp certify2816_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 5184])).mp certify2816_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 5248])).mp certify2816_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 5376])).mp certify2816_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 6148])).mp certify2816_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 6208])).mp certify2816_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 6272])).mp certify2816_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [148, 2816, 7168])).mp certify2816_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [2816])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 2816])).mp certify2816 ht
