import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

private def treecertify164_208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 31,
    color 0x56658203712a3710929a49a37416857a8794263927683543140856210,
    reject 5,
    reject 97,
    reject 97,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 111,
    color 0x3a75a89192542378016258467164857498a2653423798a57310064210,
    reject 17,
    reject 97,
    reject 97,
    reject 63,
    reject 97,
    reject 67,
    color 0x28a1543425367a919a078867294962a837563a4157846339001465120,
    reject 97,
    reject 97,
    color 0xa5622977495832a04a65684a319567898476503384a67937112089210,
    reject 97,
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
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x9a23465aa84615892691433657837154a5780692187a5484102097230,
    color 0x7a166914579243872238a3657598a14a54309872a5867494106035210,
    reject 97,
    color 0x371692454972803582a566a59704286914607851a3869479113804320,
    reject 97,
    color 0x8774265a52949a8764292038a964318183095425a342915a167103760,
    reject 97,
    color 0x139a84247a6745312a9876985042798a3365874746195385120036120,
    reject 97,
    color 0x3929a855629a316776448a76554379a157802964328591671030182a0,
    reject 97,
    color 0x639724a428694327a583417065897a4a5821796765923a58150061240,
    color 0x82576475214a696398aa63724438675257403891a4987598101032160,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_208 : Classical.choose (branch_form_goal 2 3 [164, 208]) :=
  from_hybrid_partial_tree 2 3 [164, 208] treecertify164_208 (by decide +kernel)

private def treecertify164_324 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 111,
    color 0x61598391720315a249a32245768286934a68795764895338001457120,
    reject 5,
    reject 5,
    reject 5,
    reject 31,
    reject 31,
    reject 31,
    color 0x17865124a946353a809420768953986a29463a591a586378201a34120,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 5,
    reject 5,
    reject 5,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x67284903a296538418a37135087964a63757a98257869494124150230,
    color 0x128324a19704589a2a37535078645917845829a79653247a106634210,
    reject 5,
    reject 31,
    color 0x16a9312667375458a29240578964759a39530a69145673472818a0120,
    reject 5,
    reject 5,
    color 0x938745615a4367526a4725912a380298745467a8316a94a8108091620,
    color 0x12463a27630548918a9513058675789a4a748967a9526498102643210,
    color 0x692a5479a78135645a6462580938395247439161426a9732102017a50,
    reject 5,
    reject 31,
    reject 5,
    reject 7,
    reject 7,
    reject 7,
    reject 5,
    reject 7,
    reject 5,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_324 : Classical.choose (branch_form_goal 2 3 [164, 324]) :=
  from_hybrid_partial_tree 2 3 [164, 324] treecertify164_324 (by decide +kernel)

private def treecertify164_336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 111,
    color 0x877956281894a132692a36a451a9758245678936342958451000a7210,
    reject 17,
    reject 101,
    reject 101,
    reject 31,
    reject 31,
    reject 31,
    color 0x965419288342a3a17237513a9a94685425769838a5976438100074210,
    reject 31,
    reject 31,
    reject 31,
    reject 31,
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
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x17984a3223a16923452849a456797685a3567846a1973874100051320,
    color 0x5319a8749a1272986247936588a571385236a79a62538467100035210,
    reject 101,
    reject 31,
    color 0x23a276193784876751295a62494356a1465a9324356a9858100043170,
    reject 31,
    reject 31,
    color 0x4359a24a29878124167a824a659896732357684635194789100035120,
    reject 101,
    color 0x1427639835a5728438262a37974529a4a67815395a634195100016820,
    reject 101,
    reject 31,
    reject 31,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_336 : Classical.choose (branch_form_goal 2 3 [164, 336]) :=
  from_hybrid_partial_tree 2 3 [164, 336] treecertify164_336 (by decide +kernel)

private def treecertify164_560 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 17,
    reject 17,
    reject 111,
    reject 31,
    reject 31,
    color 0x246a791381a1308957258603487a95442586793354698737210956210,
    reject 67,
    color 0x2586a983a177149029372426785a239655803979564a1367106358120,
    reject 147,
    color 0x2934563735a82046a78984765a82973a7859306194865345121609120,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 25,
    reject 25,
    reject 111,
    reject 111,
    reject 39,
    reject 39,
    reject 111,
    reject 111,
    reject 75,
    color 0x29a198375326719a0534242678578592684639a871649336001548120,
    reject 111,
    reject 111,
    color 0x96542907a281749a3a385746056842741876593317984a38120a56120,
    color 0xa9741a8856351a043503674a989514698457603326479567212098210,
    color 0xa7192493458a9a3206724a82794568219368574146753a56150018320,
    color 0xa9275284142064597867a980352167982468075591834675113360420,
    reject 111,
    color 0x5a259308647791a4212853765931586a634208729736a4871096a3210,
    color 0x5275a34246389a51739647852a8697536097412861734998108106350,
    color 0xa318829291474905a45766a045385a62335768443781a957120638120,
    color 0x231879256194287a08a743576438a1667045389a568934a4102635210,
    color 0x6327428145a82a937a835479073a259769451a8159867258160064130,
    color 0x4285a7956a3786467581432959247a3230769a56a5239738101102640,
    reject 111,
    reject 111,
    color 0x832127345641907a794764a25a4538235268a97679821398180063140,
    color 0x936258427326a0557a87649a8726149a584791315a974248130031560,
    reject 111,
    reject 111,
    reject 111,
    reject 111,
    reject 111,
    color 0x2355a935462490187a346798a684739a4862735927a86578110065210,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_560 : Classical.choose (branch_form_goal 2 3 [164, 560]) :=
  from_hybrid_partial_tree 2 3 [164, 560] treecertify164_560 (by decide +kernel)

private def treecertify164_580 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    reject 53,
    reject 53,
    color 0x31a54a992578621379a24095678847a566743a97164a5353201604120,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 39,
    color 0x436871257639a152a290324596087259a3489a7814975335041786120,
    reject 171,
    color 0x963a418721465293198232468753729a653a798495a873a7010564120,
    color 0x243a1645398915a2a7242065789892a368967a4a18475365301704120,
    reject 17,
    color 0x43a2281616548523a97830307589671934a7a4868a97545a102971230,
    color 0x6956851928041382aa724358067a73149724a952a6598494103375210,
    reject 17,
    color 0xa81379422374691a9214030857669a4876a2893763928487105563210,
    color 0x31896a83925a52129a024075896724a637861a9a69147356304478120,
    color 0x827635415a8637925a6122409765842a78949a51584a73a8103304120,
    color 0x89722399471a645867140305678a345194a58962863954581026a3210,
    color 0x437a25812963987592487026a4575432a56a9316934a81a5107106920,
    color 0x321489776154a295426236908577623986753a4835971458180043120,
    reject 17,
    reject 17,
    color 0x67a1594405123a7932a24590876a325689348a717698533a601874120,
    color 0x12745547226489a594693857a02a92673876a15389157668130031420,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    color 0x2673a539148a6272489198207566924758574a135769a49a130081320,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_580 : Classical.choose (branch_form_goal 2 3 [164, 580]) :=
  from_hybrid_partial_tree 2 3 [164, 580] treecertify164_580 (by decide +kernel)

private def treecertify164_592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    color 0x6143980a6928a23127314567849537a32a674987a2894379100846210,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 39,
    reject 39,
    reject 39,
    reject 113,
    reject 39,
    reject 39,
    reject 39,
    reject 113,
    color 0x27163926a98834a57254156788a5316a5648297a97264358100349210,
    reject 113,
    color 0x35a21a0449a36329187962987537836a1267584496275a76100184230,
    color 0x1a2798237431a9415594a3658796a83830a4675567928445102807210,
    reject 113,
    color 0x975825196241948582a14356786a739460a72856239754a4103306210,
    color 0x237692a845239414035a5768265732957493a1884176a368106107420,
    color 0x24987044796891251582a6275a9a532763576846a9137456100384120,
    color 0x4825824a438527699a6377a541a3645130658975197a8636102901240,
    color 0x926375a1748467855a9a439676749388504612a853a94138103102570,
    color 0x135a25785796a346928a729656142537803624986349a132101407850,
    reject 113,
    reject 113,
    color 0xa356298268745a3659415709287156a9416728324a897678130031450,
    color 0x3a62572841367a840295648937543869523647a1a3597247101905180,
    reject 113,
    reject 113,
    reject 113,
    reject 113,
    reject 113,
    color 0x363287985857a65a476185039a19238476239a59a7123696140041780,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_592 : Classical.choose (branch_form_goal 2 3 [164, 592]) :=
  from_hybrid_partial_tree 2 3 [164, 592] treecertify164_592 (by decide +kernel)

private def treecertify164_704 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    color 0x53a497281679102a742086a5986a74316458379a75964365120948120,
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
    reject 7,
    reject 7,
    reject 39,
    reject 39,
    reject 39,
    reject 39,
    color 0xa6987505313a81614420769585a9743174539a8918a65389220347120,
    color 0x213653a683941a78242607985a48573854713a6896a543a7020546120,
    color 0x93142a7057a4289a5423308596769147882645a1762a9479130581230,
    color 0x18a66a2442697357a383570969517865349728a7298a5489110034210,
    color 0x75861920681a4332a182407598665a3795947a88a679439a120345120,
    color 0x92586980a617342479130759841a763435a7869a3285648712063a210,
    color 0x2964523a7a47188a4173580697518a6a8639074896352496125043210,
    color 0x97435372a58429a9126764a290889a367368754a68754368110043120,
    color 0x1968a7024a76259752430598639874a42839a766a239848a110463210,
    color 0x4278269a596a3858393105274a4389739027485764359a87116502610,
    color 0x12a44353745685a9793560172738691768294a59765a4868180023410,
    color 0x359639a47a187086132240859672473a57843a9471659359120684120,
    color 0x425857a7a89601a41323509876431a828a79365386579467120945210,
    color 0x733942a6785617465824503a9a285932596381758623a7a8140012640,
    color 0x123a02756534569a243697a084531977486921aa28974598180761230,
    color 0x6534230a591a26298718742930a59768338576476a194594140a85120,
    color 0x895197257276042394538095647a83148a362755a86974a4110638210,
    color 0x29687627a9a38945312530478481657657a429337a849638110056a10,
    color 0x85432a6a7665952a8437802a147952326514798927486578130014630,
    color 0xa243251846279547a139647808594a3576903a17a8396578102361240,
    color 0x25637823635a489a217830496a95741754892a6624a83594110067210,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_704 : Classical.choose (branch_form_goal 2 3 [164, 704]) :=
  from_hybrid_partial_tree 2 3 [164, 704] treecertify164_704 (by decide +kernel)

private def treecertify164_832 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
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
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x6a15973794224738324530865978341a645628917a659456100981230,
    color 0x961aa9383197456670430567847153957a38096267a9844512280a210,
    color 0xa465865273179513849487309a227a635368754193847659120046120,
    color 0x231492656424a9751a4307589831a768a79326596a352469100573210,
    reject 31,
    color 0x416a5231a27293781240769859376a2876491a581479a3a9500586120,
    reject 31,
    reject 31,
    reject 31,
    color 0x785a564a27921619324240a9538a8297635786496814a767100435120,
    color 0x24975a59121267835a1309687376a54a67483599528a6467100839210,
    color 0x194534843075826079a276548a327693678a9045986a43a7211693120,
    reject 31,
    color 0x72a42a978458021549689260a4363759837865498513a764110537120,
    color 0x62a562a543925813867389670a781358974305635a76947811290a210,
    color 0x24274357a868593981987a3064a61328a93524775964a293110027510,
    color 0x72445883469267982526709a125976316597438316574838130015420,
    reject 31,
    reject 31,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_832 : Classical.choose (branch_form_goal 2 3 [164, 832]) :=
  from_hybrid_partial_tree 2 3 [164, 832] treecertify164_832 (by decide +kernel)

private def treecertify164_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x3495536147a628aa69741a6087353864271493a827391587120025960,
    reject 31,
    color 0x3413269852779a3461536740158a85967956a84827649a57120042310,
    color 0x34963285694156a027152539a7871438a487a35a67893487210014620,
    color 0x64423567523a90836194937a6588a79358a594172846a157120012430,
    reject 31,
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x76a3982449a2854136498056780195726685a943765a145a213017320,
    color 0xa712982435893560a5a483793a48637569165741a6249586210017230,
    color 0x7591a6946a377283424168650874a15695a37988259a3489120025310,
    reject 31,
    color 0x78934a51748634969a23365098716837489720a2a7158454215061230,
    reject 31,
    reject 31,
    reject 31,
    color 0x2a3986243184756618a75419703374a95794a385639a4887120052610,
    color 0x81a230996a439401868357798436a73a25956742781a45a4120652130,
    color 0x369a7822493730a4148a6150867186a5967539427968549a120452310,
    color 0x45329385726321a50a646750849876a95792a64a47982384113017250,
    color 0x38a257657649283429836430975a798517524a619a247884110016230,
    reject 31,
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2068 : Classical.choose (branch_form_goal 2 3 [164, 2068]) :=
  from_hybrid_partial_tree 2 3 [164, 2068] treecertify164_2068 (by decide +kernel)

private def treecertify164_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa49345267682294036789135a4717358a56a784518a63937120015620,
    color 0x75a354628a513792947326a0889364a961805474187a5947213016520,
    color 0x93156495674846273758a4a3890173a54286a592a5896137120021640,
    color 0x4354378a68125731a398160596247a57529a6489a5486767120024310,
    color 0x6419523a678831605354743789a95a3487a49518a6479257210012630,
    color 0x3482387a679520445a919653aa562877513468964a891767120013420,
    color 0x1459564496358078a6772935a7183452683a149372694837210012650,
    color 0xa3586258a3426974795143a909723869614358a5871a3667120041520,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    color 0x546a271086935a2949643305678714a68837a95298175479112850260,
    color 0x96738409481a9a235a41550672419782a36748575a683457120826310,
    color 0x83a928736243462a0647005675847917a901586a69815447123158320,
    color 0x352a4761948827a78426150a97936515296837aa39245884130056210,
    color 0x2a796959354a4823140a836078573a695746098382769468112107250,
    shareSome 0x833b7425a2928b53441a95670946b78b4670a85a8569b4a5123086320 [(4612, 7), (4736, 9), (5124, 6), (5152, 7)] [exclude, color 0x41647958219a30648a0875a75614759428636389254692130537210, color 0x385a584972729569a76430a7468254136a894938657761210013520, exclude, exclude, exclude, exclude, exclude],
    color 0x21843657643a5397186671a8057492a37a298569a8563458120024310,
    color 0x35218754a2664a7798a5649808765946719432aa32981784130032150,
    color 0x8791524a436630a82793a368075453176657198a76895458210194230,
    color 0x9635128384aa932458097567086921464a0378515a68344a121706320,
    color 0x153a23737645421098564892a796a8386954731a68539798210016520,
    color 0x2363972458a74a27638514069586931619758a4a54769884120015720,
    color 0x982291334862a75a76445769039a71837a40986685a4936a112083210,
    color 0x3a6264978254306725958972a12457867548913975186484130031620,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2096 : Classical.choose (branch_form_goal 2 3 [164, 2096]) :=
  from_hybrid_partial_tree 2 3 [164, 2096] treecertify164_2096 (by decide +kernel)

private def treecertify164_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    color 0x73948634651a48073527928536aa2793861a49596a854757120021430,
    color 0x19a86305a417a2934732405768927a9483845a659176a397210685120,
    color 0x2445368a67918573351a29305685394a7896a41a24896767120014230,
    color 0x546756aa619195389282378046a3295763a41588743a5987120024160,
    color 0xa34156364978a5869745429073a1a8342786915527963837120021640,
    color 0x4339515a851687a69232465a30787463587469a2974a1867120024130,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    color 0x68a19540542857a379123305678a47695436891732986486120914250,
    reject 32,
    color 0x81a965736384013a9425802a467259a784a7896514786397231605120,
    color 0x825350129361a895a872696507a244728396a8514876536a341940120,
    color 0x628a9429516a378446735305768a47891350a96816a29458112930270,
    color 0x493282556a165798a642579340838624578a069164937a84113072150,
    color 0x51643a7a6756a9873954580937243285a908467918436a78121204150,
    color 0x12596484a31a743984a61579a0823635782576487a569478210025130,
    color 0x89a67495632917047854240578673895a4a839125a8613a5120613270,
    color 0x2753a4259876587469043169a053a56287a368464839a284112013750,
    color 0xa1364097630879374659527843a923548568a07741a52648121520130,
    color 0x857a340a0675295916834a961822196a44687059a1837516213350720,
    color 0x27685524a68207436593a076942a4213873841613a697884150931520,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2116 : Classical.choose (branch_form_goal 2 3 [164, 2116]) :=
  from_hybrid_partial_tree 2 3 [164, 2116] treecertify164_2116 (by decide +kernel)

private def treecertify164_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    color 0x14a33942576762086a7429538857a319631a574586493a57210014620,
    color 0x74323564687568a915a94635028249573a17346918a46787210012a50,
    color 0xa4323566539924a758479a08375928a46178523687431587210016490,
    color 0x73614684139a0696a45825a73539871a5872496497a58657210032410,
    color 0x135369473897052546a4a9863824a37762854195491a8767120021530,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    color 0x7214a708586954496353506973794a19a42378619273a463210a18250,
    reject 32,
    color 0x46953a112947038a591845067829746372a698536785a468210752310,
    color 0xa28a6375892680a77463058695491384563297a795a23479110145280,
    color 0x126438786319a795081570496a3645747695038429563878212504210,
    color 0x183629a85717468259241358067a75398a635943579a6496210043210,
    color 0x153a94672989240347613056885247a34a986713a7589486210715320,
    color 0x959a8404a237a6383723075693467986412958a65792a457110814230,
    color 0x2a446376842785931523590766a53987596138483a167457120094120,
    color 0x843a96053629474a7533085965476311296857a1728a9476210a18230,
    color 0x3862597137a2948370a405689473681a5648079287a64364112905210,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2128 : Classical.choose (branch_form_goal 2 3 [164, 2128]) :=
  from_hybrid_partial_tree 2 3 [164, 2128] treecertify164_2128 (by decide +kernel)

private def treecertify164_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    color 0x796a4a2108931856324506a792756a8a315068989754a336124490120,
    color 0xa317568453285996471342607a579486a81a4939a3672867210023150,
    color 0x14a23653a997405638742a8595781a275931864869534767120041320,
    color 0x251534648a675a739a497038564859a86a91327137928637210024150,
    color 0x8367291746a326a3534580a79758394a542981694a857657120041230,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    reject 32,
    color 0x453a2877a969546282374580a62a48958319a67163275987110063140,
    color 0x9a31342678078750a78259a64847956463958021a6542354121603170,
    color 0x825531463a756a3697294a3082171829576985448653a7a8210074610,
    color 0x96329a642a532037158405986841579a2594673487692365110734210,
    color 0x282354773a509269849a3186018a6736a50937474698a583112604210,
    color 0x5439526a856a8714331970482a27349463987a578493a578120015620,
    color 0x58317493308575946461a0973a127686a75842327369a8892106a2510,
    color 0x3254674957494987a2a165803523a8661a872949a8165486130021730,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2240 : Classical.choose (branch_form_goal 2 3 [164, 2240]) :=
  from_hybrid_partial_tree 2 3 [164, 2240] treecertify164_2240 (by decide +kernel)

private def treecertify164_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x14748a65a98954a6249236801753678a19736a5536728957210023410,
    color 0x835a96247a7435965843206971489a215697843a75163847120031520,
    color 0x3419a4869a2584568438605797563a4a5193628235197a67210023140,
    reject 31,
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
    color 0x52583726a47938341864369a7054293a7784625762159868110052130,
    color 0x85a428a2643a652890330698575a8965642907319532a469111304280,
    color 0x434a8225618269719627504a897685216a95734584736978310034120,
    color 0x243578a7849595126413506a86a914386a7439559a264768120037210,
    reject 31,
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2368 : Classical.choose (branch_form_goal 2 3 [164, 2368]) :=
  from_hybrid_partial_tree 2 3 [164, 2368] treecertify164_2368 (by decide +kernel)

private def treecertify164_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x4a748615692308a48674357089293175a6a5734319a65437120521680,
    color 0x543571a69724650186a732085944863a5134867839472a97120a23150,
    color 0x91547836272498854a2736504a1a36579a5369136a957867120013240,
    reject 31,
    reject 31,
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
    color 0x468503a479982675619a2356807a49315734a9817a23843a120814250,
    color 0x736821429319504a50a9a48562765783958370a179564336241a08120,
    color 0x84916856a032786793aa509476236594871053a743195848124520160,
    reject 31,
    reject 31,
    color 0x197a0528a665218987342a29045765264399a87681745356431730120,
    color 0x97574a4268a5260336529a56978398517273846842791383110014250,
    color 0x3629a05248487563a9337948015837a927042a56759a8285116210630,
    color 0x74349a5268356a654372a59037832598178296aa68749186110012430,
    reject 31,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2564 : Classical.choose (branch_form_goal 2 3 [164, 2564]) :=
  from_hybrid_partial_tree 2 3 [164, 2564] treecertify164_2564 (by decide +kernel)

private def treecertify164_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    color 0x9a8435564843160273a259a7884279115697a43a76984337210015620,
    color 0x7983673542140664189482a9535a972a6935871a64857357210013620,
    reject 31,
    reject 31,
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
    color 0x96478a542989a6038353067594836717a54218915982a465210714230,
    color 0xa612964530418a6843030589775a169795a406829367a49a212875210,
    reject 31,
    reject 31,
    reject 8,
    color 0x4a6a0829a45723988159356078127a67536418995736a496120714320,
    color 0x495764a285753206a736789a513a78418a69435982316486210019270,
    color 0x69584645083a9269a4239076873a985823074568216534a4111530290,
    reject 31,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2576 : Classical.choose (branch_form_goal 2 3 [164, 2576]) :=
  from_hybrid_partial_tree 2 3 [164, 2576] treecertify164_2576 (by decide +kernel)

private def treecertify164_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    color 0x31a49585792864548435706a9643a9796832715267351867120013240,
    share 0x8954a3a823610b139354a678b25b3a6465b1928b6854a967120025130 [(4144, 11), (4164, 7), (4240, 7), (4288, 11), (4356, 7), (4384, 7), (4416, 7), (4612, 4), (4672, 7), (4736, 9), (4864, 7), (5124, 7), (5152, 7), (5184, 7), (5376, 7)],
    color 0x4a36957473a1568376485a309238a9616594827689125757120024130,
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
    color 0x5138469a073624875752098a495a28169a8051784769a3a7123310620,
    color 0x375493368904a5418968504274978352856173a286719a75120a26140,
    color 0x643736277510299a821045a839648355738946a8365a79a8121506720,
    reject 8,
    reject 8,
    color 0x15a74046088a321989856274a6a925775a93604916a75369241750120,
    color 0x74325a6392897a7282a4308616897235186439a316459786150014520,
    color 0x62945a75639072a82320864a727385675a61894748619558113304120,
    color 0x34a7695325689a7a3327584064957325726419a926175a86110024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2592 : Classical.choose (branch_form_goal 2 3 [164, 2592]) :=
  from_hybrid_partial_tree 2 3 [164, 2592] treecertify164_2592 (by decide +kernel)

private def treecertify164_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    reject 7,
    reject 39,
    color 0x315995287864a4678437506a9a34795269a751856a132867120031240,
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
    reject 32,
    color 0x47a87318357464295286a490394356a56a72918369287585120061740,
    reject 8,
    reject 8,
    reject 8,
    color 0x531389794208a6974987a2065357a428a64573916a358457211063120,
    reject 40,
    color 0x75579438389a731464296a70843867a86a934125a4269368210012570]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164_2624 : Classical.choose (branch_form_goal 2 3 [164, 2624]) :=
  from_hybrid_partial_tree 2 3 [164, 2624] treecertify164_2624 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify164 : Classical.choose (branch_form_goal 2 4 [164]) := by
  apply from_cover_form_goal 2 3 [164] [208, 324, 336, 560, 580, 592, 704, 832, 2068, 2096, 2116, 2128, 2240, 2368, 2564, 2576, 2592, 2624] [2, 98, 0, 4, 4, 4, 4, 32, 32, 6, 0, 102, 0, 16, 16, 16, 16, 112, 0, 18, 0, 114, 0, 32, 32, 32, 0, 32, 32, 32, 32, 32, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 32, 0, 32, 32, 32, 0, 0, 0, 0, 0, 32, 32, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 2 3 [164] [208, 324, 336, 560, 580, 592, 704, 832, 2068, 2096, 2116, 2128, 2240, 2368, 2564, 2576, 2592, 2624])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 208])).mp certify164_208 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 324])).mp certify164_324 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 336])).mp certify164_336 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 560])).mp certify164_560 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 580])).mp certify164_580 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 592])).mp certify164_592 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 704])).mp certify164_704 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 832])).mp certify164_832 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2068])).mp certify164_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2096])).mp certify164_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2116])).mp certify164_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2128])).mp certify164_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2240])).mp certify164_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2368])).mp certify164_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2564])).mp certify164_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2576])).mp certify164_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2592])).mp certify164_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 2 3 [164, 2624])).mp certify164_2624 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 2 4 [] [164])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 2 4 [164])).mp certify164 ht
