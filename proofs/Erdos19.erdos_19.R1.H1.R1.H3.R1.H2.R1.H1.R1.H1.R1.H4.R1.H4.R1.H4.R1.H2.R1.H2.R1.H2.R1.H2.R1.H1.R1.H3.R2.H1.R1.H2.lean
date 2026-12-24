import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

private def tree82 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x811a3879962323540774352a6748596748959a26896a4845011016230,
    color 0x1a213628548989370a7365a68435799a736a274965056495211014230,
    color 0x9732215019056824a383469458a7a8679746938503786556211140320,
    reject 97,
    reject 97,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x1a5123068496738a5492783386097a73569928a704554676211410230,
    shareSome 0xb1186b93723892a7643792a345708686a43256849ab49856011410230 [(770, 5), (776, 5), (800, 2), (832, 5), (1058, 7), (1072, 5), (1168, 5), (1288, 9), (1296, 0), (2068, 10), (2116, 5), (2208, 10), (2308, 5), (2320, 11), (2336, 11), (2368, 7), (2576, 7), (2624, 10), (3104, 7), (4116, 9), (4256, 10), (4640, 9), (4672, 10), (5124, 11), (5136, 11), (5152, 11), (5184, 11), (5248, 11), (5376, 9)] [exclude, exclude, color 0x288261a193956a38a3498234576739544a0528942a5560611140230, exclude, exclude, reject 7, exclude, exclude, reject 7, reject 7, reject 7, reject 15, exclude, reject 15, reject 15, reject 11, color 0x9a82169a73298a357325a9345078673516517967824650618140230, exclude, exclude, color 0x189132a67a7a2683895243570863869424695a9254a567011410230, color 0x9113580270792a4a78233486a955974882a94727489653511410230, exclude, color 0x733651841946729a39086745706a275825934865984842011125370, exclude, color 0x26871832983a79605940a645607a4972650748954a3742311158320, exclude, color 0x73549a01a8367549a67267538411a26426948a48695851023230910, exclude, exclude, exclude, exclude, exclude, reject 15, exclude, color 0x425631397684a295a826240398772849875416197a4381053650120, reject 15, reject 15, exclude, reject 15, reject 15, color 0x3172a78554628a692374428059a789238a049195618931675401620, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 97,
    reject 97,
    color 0x5119239642087324598a7a67058228a69348507696789465311410320,
    reject 97,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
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
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x1a31678284397845a6a37490456078284595673a09a52695211012340,
    color 0xa113267857268a4239359a846750849a5793504689a43665211017320,
    reject 97,
    color 0xa32991481503596a87824636703549873944650787a26554211170230,
    reject 97,
    color 0x43352196107876253a58774208a684a59687a0945a936456211140320,
    reject 97,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x452176537623a948317a07896054a82975983420a243699a116085370,
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 3,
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify82 : Classical.choose (branch_form_goal 2 3 [44, 82]) :=
  from_hybrid_partial_tree 2 3 [44, 82] tree82 (by decide +kernel)

private def tree84 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x136a24934862a1578352780996a153497a687246585a9679701014230,
    color 0x32461903745a8a72439867a238960595786574086a859765112120430,
    shareSome 0x922a5b34136569732a3580741a76b6985765ba94917b6587201104320 [(194, 10), (200, 8), (274, 8), (322, 1), (328, 2), (530, 8), (546, 9), (578, 3), (644, 11), (648, 8), (770, 8), (772, 4), (776, 4), (784, 8), (832, 8), (1042, 10), (1058, 8), (1096, 7), (1154, 4), (1160, 11), (1282, 3), (1284, 3), (1312, 8), (2180, 3), (2308, 8), (2320, 8), (2336, 11), (2368, 8), (2564, 8), (2576, 8), (2592, 10), (2624, 8), (2816, 4), (3104, 8), (4288, 1), (4356, 10), (4612, 11), (5136, 9), (5152, 9)] [exclude, exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, color 0x67524327345a76908a186918a964569513a73489a72291042015360, color 0x91728425a97238a945a0463758169a8718a67543576651203301420, exclude, exclude, color 0x922431a64958a6253087167598a479a74986375a164783201104320, exclude, exclude, exclude, exclude, color 0x31641289a03296a375374798aa54818659744795862780102264310, exclude, exclude, exclude, reject 7, exclude, exclude, reject 7, exclude, reject 7, exclude, exclude, reject 7, reject 7, exclude, reject 7, exclude, color 0x6314a298253942386197758a47619a372508a754823481064065210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7321695963816a26247054a98847a94928355328491871301045260, exclude, reject 7, reject 7, exclude, reject 7, reject 7, reject 7, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x98a36a323457196585278094516783a946787249a4156a76201014230,
    color 0x2a188372963aa149557930449856725643567a8149538a74201016320,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0xa445189a32827583a9a62047316298276598179563467559103071420,
    color 0x72476193368a365212508798956a433a45954a8495a76198201104230,
    color 0x8496637835aa23754486509279418a5465913a72a968757a102021340,
    color 0x1984486262aa126373509787a8924a5985637a4731596497101504320,
    color 0x43643a02126a729632578815a973974a8968574a81956478001154230,
    color 0x2973a8363461a57527809461a583849a365a947412586787201014230,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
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
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    shareSome 0xb485921447312376593078665ab2ab7517a693b936ab5456102204310 [(2180, 8), (2240, 8), (2308, 10), (2564, 5), (3076, 4), (3136, 8), (3200, 8), (4228, 4), (4368, 9), (4384, 9), (4416, 10), (4612, 8), (4624, 8), (4672, 8), (4736, 1), (5152, 11), (5376, 1)] [exclude, exclude, exclude, reject 3, exclude, reject 15, color 0x738345646254a975a908187a314796a69215258a379671203021540, reject 3, exclude, exclude, exclude, reject 3, exclude, color 0x5463a91469891a734789036572157685726a3a852644a1204025310, color 0x85986710a042643a7675a36987586979a1429a25841511253230460, color 0x26354812a599a76638027843691543524a9376a8295831107075210, reject 3, exclude, exclude, exclude, exclude, exclude, reject 15, exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x2a628914387189a34a4610576385a953a964756497658295102027130,
    color 0x188946a265425439774260936758758a65291783a1285497103031260,
    color 0xa7539682860659742356772340984a3784a08532915346241121a0570,
    color 0x2472537195a684a15368236189406927387a50393485a748124067510,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0xa28437673964758348a0925631a75986a67149595a426858102021430,
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 3,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify84 : Classical.choose (branch_form_goal 2 3 [44, 84]) :=
  from_hybrid_partial_tree 2 3 [44, 84] tree84 (by decide +kernel)

private def treecertify162_196 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x1971a236270a5483993a513a60582449736465807748a965162240130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_196 : Classical.choose (branch_form_goal 2 2 [44, 162, 196]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 196] treecertify162_196 (by decide +kernel)

private def treecertify162_200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x841aa230450671a255368729138764594672598409468596321710a30

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_200 : Classical.choose (branch_form_goal 2 2 [44, 162, 200]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 200] treecertify162_200 (by decide +kernel)

private def treecertify162_208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x12a7560835746391279a53813094437689452a076894574aa21610230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_208 : Classical.choose (branch_form_goal 2 2 [44, 162, 208]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 208] treecertify162_208 (by decide +kernel)

private def treecertify162_304 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0xa341821754909786537645197a625398a2a09674868415653212a0430

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_304 : Classical.choose (branch_form_goal 2 2 [44, 162, 304]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 304] treecertify162_304 (by decide +kernel)

private def treecertify162_322 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0xa1493a271653847a07381b67928b30386a228b6079a654b2124046130 [(530, 5), (584, 11), (648, 8), (656, 11), (776, 7), (800, 11), (1042, 4), (1072, 9), (1092, 11), (1096, 7), (1156, 5), (1160, 5), (1168, 5), (1216, 5), (1296, 9), (2068, 5), (2096, 5), (2116, 5), (2128, 5), (2180, 8), (2192, 11), (2308, 5), (2320, 5), (2336, 5), (2592, 9), (2624, 11), (2688, 9), (2816, 9), (3076, 1), (3136, 4), (3200, 5), (4116, 5), (4144, 5), (4164, 5), (4176, 5), (4228, 1), (4288, 8), (4356, 5), (4368, 5), (4384, 5), (5136, 9), (5152, 10), (5248, 5)] [exclude, reject 15, color 0x59759a23371428a96a3684630878a79314726a09465611125054230, color 0x75186917239431a85739a92034a588a5794a6857456860212204130, exclude, color 0x2895a678136a32976a043813497a3946495728a6465740121108230, color 0xa29883977143a628657a01703695835a6459827a564460121159230, exclude, exclude, color 0x4384382a15029797a5671509683695746297085486a563121140230, branch [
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
    color 0x39b71652b4985637b4938103a67589b2487196544570216180230,
    color 0x19a13b4578526939735884301b8296b265987ab9b820421410530,
    color 0x913a6229071874b7464360782549b5687ba598ba5631912240130,
    color 0x841a6b24906729859714aa7983466b9812576a7bb610323310240,
    color 0x169869253a48471645673075828b4757249b69542710323310980,
    color 0x176a83a32097358a487928437690986a4467554a5910212246130,
    color 0x9b42a57b90a35762345656397a3b154162384a6b6710217140250,
    color 0x2147a34639829573681b15a37860786a376a9564b842125054230,
    color 0x5a48a26b9284295293653059678a463964ab8b346b10181130250,
    color 0x286b12a367892b65494318507ab185497486279b7910323340610,
    color 0x72a5b86830239b19653a306758b935a5b6a89a748a12621190230,
    color 0x311970a768b64794569a806237a39b86890147458b3a212240130,
    color 0x5274868514243a79a485309657a57986973088641712121906250,
    color 0x185269693ab56784578b04a796768549741a2a857a10123240160,
    color 0x69b9a42514357843a142085a6b85b34167983a395b10262280140,
    color 0x129a3435260a78a90647a3568b3684554689075969121218032a0,
    color 0x61283938b75a2b99783a297a603b365a84675a987610152520130,
    color 0x75b8529801a94276487a307659a4658265a389841a19121630270,
    color 0x28514a98713792a4677a64308587956a354194925910532320170,
    color 0x71997a84653672a8456837405998624a5498253a4610213230170,
    color 0x516b9737a24068763a2a09358b2584b65a8743a77b12121805690,
    color 0xa9432593134b746378627ab0858694ab76a94b897810212260130,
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
    reject 0], exclude, color 0x3519236540772183684a9a67853a38694785a9629618a0421210430, exclude, exclude, reject 7, exclude, exclude, exclude, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, reject 7, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7238249aa84569950631a3059785786a69a27504456873121104230, exclude, exclude, exclude, color 0x9a7256419835730236087824536911694845876079a681152204730, color 0x1342a65964a87293758033078599385aa8524706a84541121706230, exclude, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_322 : Classical.choose (branch_form_goal 2 2 [44, 162, 322]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 322] treecertify162_322 (by decide +kernel)

private def treecertify162_324 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x12a165a7760343825974832935047a6489a547086564988a112920130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_324 : Classical.choose (branch_form_goal 2 2 [44, 162, 324]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 324] treecertify162_324 (by decide +kernel)

private def treecertify162_328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x439256a7847569283758302a918056546381649076a37417112024350

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_328 : Classical.choose (branch_form_goal 2 2 [44, 162, 328]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 328] treecertify162_328 (by decide +kernel)

private def treecertify162_336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x279a360863a014569a593789317462a43428795a01547678221410530

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_336 : Classical.choose (branch_form_goal 2 2 [44, 162, 336]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 336] treecertify162_336 (by decide +kernel)

private def treecertify162_560 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x672415979340825936a98641087a35a8476a805192647558312120630

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_560 : Classical.choose (branch_form_goal 2 2 [44, 162, 560]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 560] treecertify162_560 (by decide +kernel)

private def treecertify162_578 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x9aa225378753467097368939168420854635429a08746568121015a30

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_578 : Classical.choose (branch_form_goal 2 2 [44, 162, 578]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 578] treecertify162_578 (by decide +kernel)

private def treecertify162_580 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x19538139270438726645a79240a358a8694456087874a676112250130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_580 : Classical.choose (branch_form_goal 2 2 [44, 162, 580]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 580] treecertify162_580 (by decide +kernel)

private def treecertify162_584 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x9a277150438989436a4689187a60233a765048a192647556512120430

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_584 : Classical.choose (branch_form_goal 2 2 [44, 162, 584]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 584] treecertify162_584 (by decide +kernel)

private def treecertify162_592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x127a560839504831aa749323a978937866571a4908247694512620130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_592 : Classical.choose (branch_form_goal 2 2 [44, 162, 592]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 592] treecertify162_592 (by decide +kernel)

private def treecertify162_644 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  shareSome 0xb63489069ba213a786389b4291a3077834ba742981746578021214630 [(776, 5), (800, 5), (832, 5), (1042, 5), (1092, 5), (1096, 5), (1160, 5), (1216, 5), (1284, 5), (1288, 5), (1312, 0), (1344, 5), (2116, 5), (2192, 11), (2240, 5), (2308, 5), (2320, 10), (2336, 5), (2368, 5), (2592, 5), (2624, 5), (2816, 5), (3076, 5), (3104, 5), (3136, 5), (3200, 5), (3328, 5), (4164, 5), (4288, 5), (4356, 5), (4384, 5), (4416, 5), (4624, 1), (4640, 5), (4672, 5), (4864, 5), (5124, 5), (5136, 11), (5152, 5), (5184, 5), (5248, 5), (5376, 5)] [color 0x1954238a769238a581796380a59744398646a7125466a1025240130, exclude, color 0xa253687764149a3535849910387395a2495a76174652a2021610430, exclude, exclude, exclude, reject 7, reject 7, reject 7, exclude, exclude, reject 7, exclude, color 0xa89432081773621589537516a949758a26794845687653021140230, exclude, color 0x43587531a98951636789a92a40873679522178a6645a61024240130, exclude, exclude, color 0x31892a663472a1384865995374a947a5a6759257461570021210630, exclude, exclude, color 0x26584703739a439161a8799425a8654a173765a6827651052120340, color 0xa953750418426891745768263a57a9539438a762a493a1032120450, exclude, branch [
    color 0x936441336254a80157892650735ba837a988267a8721146052430,
    color 0xa3b446596b386026185298a092a8b8549a65319b1721143035420,
    color 0x846139425b520a4a584ab560156a33602986ab89b721134306250,
    color 0x63a59354257089625147930814a26b4a8968643a1721173064520,
    color 0x434a36756889540251807325965983669b0761281721147023450,
    color 0x534130546a83a67a6928973462894954a267849a6721051120530,
    color 0x5841306b7624825497ab52988794b967a549b8a74721061150620,
    color 0x4531436a27a689568385209737a29a498568693a6721041150420,
    reject 0,
    reject 0,
    reject 0,
    color 0x46921a233773a98371040658517a684a607978246921562805310,
    color 0x1372a4915483b972a3306598b983a48a697782548921015570230,
    color 0x7b94a20a7453892b98a3305687978b42ab9527a44311315150280,
    color 0x4a1363757b782543478a0586548696824371ab64a221021610350,
    color 0x74629139ba534066ba3056796174a17249857a244321015957260,
    color 0x417439aa63ab485094960781862b927b60a7386b3812123207490,
    color 0x978654a3a658739a93585087a915613b746239a48621012120350,
    color 0x29b726a4576894b7a5357089158a75a3b26b69a49611024410270,
    color 0x48774651a7a956208a3590679a347a93268261849621091184270,
    color 0x8a36175359a0698543307596457a867294879a34a921021687250,
    color 0x368178989a50ba2b65a236507897b58b679725347a21013139280,
    color 0x537563421660b944978150869185a934a87862748412032275310,
    color 0x3ab8421b966027474a35607978b19724938836b44611026938210,
    color 0x37a9781a968b5b809a395076b65892576a8a32648b12013237190,
    color 0x572572688049a4639b3650989a4b5294837731b49411021837250,
    color 0x7a2917525694bb437535609895748481b27a82741b81016460250], exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a2476aa67892705653893058679684a58423989314731021514260, exclude, exclude, exclude, exclude, color 0x2938402a85154a9659a7636570865397463a29917846a1021813250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_644 : Classical.choose (branch_form_goal 2 2 [44, 162, 644]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 644] treecertify162_644 (by decide +kernel)

private def treecertify162_648 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x785937186a91536909457a264a0178654832465a9a1285a1231042370

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_648 : Classical.choose (branch_form_goal 2 2 [44, 162, 648]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 648] treecertify162_648 (by decide +kernel)

private def treecertify162_656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x578923073a4a8619545a3612384984a637496582a1547696021210730

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_656 : Classical.choose (branch_form_goal 2 2 [44, 162, 656]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 656] treecertify162_656 (by decide +kernel)

private def treecertify162_704 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0xa66a25894907196584733271084a387a29450a786154a987321210530

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_704 : Classical.choose (branch_form_goal 2 2 [44, 162, 704]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 704] treecertify162_704 (by decide +kernel)

private def treecertify162_770 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x75675321a84326a0998357a4129380a38542198407545689126061730

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_770 : Classical.choose (branch_form_goal 2 2 [44, 162, 770]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 770] treecertify162_770 (by decide +kernel)

private def treecertify162_772 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x45629a7396817a354763a883091a248435951978627465a8012120730

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_772 : Classical.choose (branch_form_goal 2 2 [44, 162, 772]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 772] treecertify162_772 (by decide +kernel)

private def treecertify162_776 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x8639a10684543925a54a83723089165371574908a274659a612120430

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_776 : Classical.choose (branch_form_goal 2 2 [44, 162, 776]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 776] treecertify162_776 (by decide +kernel)

private def treecertify162_784 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x768763994a6425a133589728359443a86a9045781254765a012120730

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_784 : Classical.choose (branch_form_goal 2 2 [44, 162, 784]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 784] treecertify162_784 (by decide +kernel)

private def treecertify162_800 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x23a9186510736582974a874603197458a428096759574a65321140230

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_800 : Classical.choose (branch_form_goal 2 2 [44, 162, 800]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 800] treecertify162_800 (by decide +kernel)

private def treecertify162_832 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x1832690846a4635a57937398a024a45395a4079862647597112520130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_832 : Classical.choose (branch_form_goal 2 2 [44, 162, 832]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 832] treecertify162_832 (by decide +kernel)

private def treecertify162_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x8aa2743945612943509654a52867a0971a83750861687967132021340

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2068 : Classical.choose (branch_form_goal 2 2 [44, 162, 2068]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2068] treecertify162_2068 (by decide +kernel)

private def treecertify162_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x985a83a6147039184546752340864126765091a27537a9a6123290580

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2096 : Classical.choose (branch_form_goal 2 2 [44, 162, 2096]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2096] treecertify162_2096 (by decide +kernel)

private def treecertify162_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0xa4125a19657329834378649324607a3589a4670855a76878112025130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2116 : Classical.choose (branch_form_goal 2 2 [44, 162, 2116]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2116] treecertify162_2116 (by decide +kernel)

private def treecertify162_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x244513906983a7825576a4306579578499a327068a9634761211a0250

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2128 : Classical.choose (branch_form_goal 2 2 [44, 162, 2128]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2128] treecertify162_2128 (by decide +kernel)

private def treecertify162_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x972a13a0a0449218584675625847394968a3857601697a75132320140

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2180 : Classical.choose (branch_form_goal 2 2 [44, 162, 2180]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2180] treecertify162_2180 (by decide +kernel)

private def treecertify162_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x73258a46357492016986a55a498083745a7092836983a764121107250

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2192 : Classical.choose (branch_form_goal 2 2 [44, 162, 2192]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2192] treecertify162_2192 (by decide +kernel)

private def treecertify162_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x258619323675034974a574a0859375648a394782689a7148121106250

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2240 : Classical.choose (branch_form_goal 2 2 [44, 162, 2240]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2240] treecertify162_2240 (by decide +kernel)

private def treecertify162_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x265a3096743893645958461398702aa7891450876725a474112120530

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2308 : Classical.choose (branch_form_goal 2 2 [44, 162, 2308]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2308] treecertify162_2308 (by decide +kernel)

private def treecertify162_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x4664703297515829a58274350869a9843839a204738a749a116160250

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2320 : Classical.choose (branch_form_goal 2 2 [44, 162, 2320]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2320] treecertify162_2320 (by decide +kernel)

private def treecertify162_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x1a296585804a547314653420a697964a8938107657a92886132320140

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2336 : Classical.choose (branch_form_goal 2 2 [44, 162, 2336]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2336] treecertify162_2336 (by decide +kernel)

private def treecertify162_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x15423876a9523a787a065648a30279528780124692349793113604150

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2368 : Classical.choose (branch_form_goal 2 2 [44, 162, 2368]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2368] treecertify162_2368 (by decide +kernel)

private def treecertify162_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x235174a7469a813526a80336982a07a48394068755296489112704130

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2564 : Classical.choose (branch_form_goal 2 2 [44, 162, 2564]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2564] treecertify162_2564 (by decide +kernel)

private def treecertify162_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0xa659a274850621839753a43067598953727930648768a489121410250

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2576 : Classical.choose (branch_form_goal 2 2 [44, 162, 2576]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2576] treecertify162_2576 (by decide +kernel)

private def treecertify162_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x276a94886a0586923457341705a69a5741a0269788531995123310240

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2592 : Classical.choose (branch_form_goal 2 2 [44, 162, 2592]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2592] treecertify162_2592 (by decide +kernel)

private def treecertify162_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x4631582635823a0827695a243970a762979150a869a46898113075120

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2624 : Classical.choose (branch_form_goal 2 2 [44, 162, 2624]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2624] treecertify162_2624 (by decide +kernel)

private def treecertify162_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0xa357813352a894669405156a9708762459407683298a1446121207350

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2688 : Classical.choose (branch_form_goal 2 2 [44, 162, 2688]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2688] treecertify162_2688 (by decide +kernel)

private def treecertify162_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  color 0x9325a15848426376745042687a097a49536178095596a178132021340

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162_2816 : Classical.choose (branch_form_goal 2 2 [44, 162, 2816]) :=
  from_hybrid_partial_tree 2 2 [44, 162, 2816] treecertify162_2816 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify162 : Classical.choose (branch_form_goal 2 3 [44, 162]) := by
  apply from_cover_form_goal 2 2 [44, 162] [196, 200, 208, 304, 322, 324, 328, 336, 560, 578, 580, 584, 592, 644, 648, 656, 704, 770, 772, 776, 784, 800, 832, 2068, 2096, 2116, 2128, 2180, 2192, 2240, 2308, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2688, 2816] [0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 2 2 [44, 162] [196, 200, 208, 304, 322, 324, 328, 336, 560, 578, 580, 584, 592, 644, 648, 656, 704, 770, 772, 776, 784, 800, 832, 2068, 2096, 2116, 2128, 2180, 2192, 2240, 2308, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2688, 2816])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 196])).mp certify162_196 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 200])).mp certify162_200 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 208])).mp certify162_208 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 304])).mp certify162_304 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 322])).mp certify162_322 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 324])).mp certify162_324 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 328])).mp certify162_328 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 336])).mp certify162_336 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 560])).mp certify162_560 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 578])).mp certify162_578 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 580])).mp certify162_580 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 584])).mp certify162_584 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 592])).mp certify162_592 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 644])).mp certify162_644 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 648])).mp certify162_648 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 656])).mp certify162_656 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 704])).mp certify162_704 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 770])).mp certify162_770 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 772])).mp certify162_772 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 776])).mp certify162_776 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 784])).mp certify162_784 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 800])).mp certify162_800 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 832])).mp certify162_832 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2068])).mp certify162_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2096])).mp certify162_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2116])).mp certify162_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2128])).mp certify162_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2180])).mp certify162_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2192])).mp certify162_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2240])).mp certify162_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2308])).mp certify162_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2320])).mp certify162_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2336])).mp certify162_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2368])).mp certify162_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2564])).mp certify162_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2576])).mp certify162_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2592])).mp certify162_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2624])).mp certify162_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2688])).mp certify162_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 2 2 [44, 162, 2816])).mp certify162_2816 ht

private def tree642 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x72341a9875a3174295862428095a6345769516987365746901aa30120,
    color 0x2843315526147508763894891643a09a3a5478062a69576a211072530,
    color 0x789134643a1238796723958a16549758a250687495a68756021410230,
    color 0x19714703a593652868278430561a7864a25a689478a75956321410230,
    color 0xa945625178917a8326957a60138437a6424087965485a956321140230,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x894a13027091378532a569a54391686853464597820a4756261140230,
    color 0x91a418226773289a6a89538945706267a9535681a5647357014340120,
    color 0x2836490840a7392572948a9562a781726634a7910754631a115530420,
    color 0x846a3172907839219524a81207465286a43780a65a657856931140320,
    color 0x385284776aa569249a85297318061a9271396508a5637467014431520,
    color 0x43968103a07948527a96a897615385a7324587960a518465221140230,
    color 0x976243155838a24797643a028a9605a784636807556387a5112021340,
    color 0x235742086979813a23426878a905a91478a9073645347614115650320,
    color 0x83689a2454975a831569373970162a43719407685a5684a2122104830,
    color 0x29654618534984a2826a50359067739a5a4372908a36941a111073250,
    color 0x753a91826483146a5936401629a307a5389468075975a8a8211052430,
    color 0x9a841726352347865609474859037154a6510a8976358aa9122301640,
    color 0x54a346219315670a796a621597808976327a480937348a38125052410,
    color 0x2543987a307a638a4526143065978957462970a586189a56121140230,
    color 0x6934589a201732469a1528852607a45a6497a05894756346113730120,
    color 0x85642a7a894732817a48523097567a4365623049863a9493151160270,
    color 0xa1438956577628035368978a12406279a1a5730964657339214041520,
    color 0x9235467567a38267129023890465a4287145689074598a78113034120,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x7a32445818659a8957a05396710424573943806721843aa7121032850,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x5a63014982a1736549277382a0916792497084a56786a428153360510,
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642 : Classical.choose (branch_form_goal 2 3 [44, 642]) :=
  from_hybrid_partial_tree 2 3 [44, 642] tree642 (by decide +kernel)

private def tree672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0xa11227538654928976968a401228a974309876536948a765351410320,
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
    reject 15,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    color 0x3a76120a8093257149514937a85a9642478596094a587665621140230,
    color 0x917a850a23631437a61953a78468397248976507248a9656251410230,
    color 0x6a369245890147a32581a4580769917587806a93986572a5142210340,
    color 0x561793188a72489a1645794025a6497480a75363524678a5132260310,
    color 0x865a290367374859a31714a982359645a45768071a428698102216730,
    color 0x832514284a997652564a357069a4358720963486391a7469101173250,
    color 0x74379851a38310266a94296438a089a74408657a67291556152207130,
    color 0x6917581247a649328a34308659a3987952403878a79154741615a0260,
    color 0x72164389395a8627506435170847a699563702a1a28769a8141053240,
    color 0x59238357a492087638a6152a49377691a46785084a519667102124830,
    color 0x699a2a4184457289872335860985973540362a7367a15473101156280,
    shareSome 0x173450629865a72174b2917a83ba8644358970669ab354a610224b510 [(2564, 8), (2624, 5), (3076, 3), (3136, 10), (3200, 8), (4116, 11), (4176, 8), (4356, 9), (4368, 11), (4612, 8), (4624, 11), (4864, 3), (5136, 9), (5248, 8)] [exclude, reject 15, exclude, exclude, reject 15, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x7a9568470357289a136084514568284075a9834a972641213230710, exclude, exclude, reject 16, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0xa3342987629724576a12053a648a495654703895671a9848101153720,
    reject 15,
    reject 15,
    reject 15,
    color 0x59320682456a81831617a54309365a77a82359678a435296104472810,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x25a34697123984840945627803465a778a06359932567a9611280a140,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672 : Classical.choose (branch_form_goal 2 3 [44, 672]) :=
  from_hybrid_partial_tree 2 3 [44, 672] tree672 (by decide +kernel)

private def tree2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x9574830117a26892356a9834076525a974765081865a79a8123340120,
    color 0xa87524191733621a99085a6347509a845450678423687983213604210,
    color 0xa5438491369245a18a70618570763a996270483326574957125023410,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    color 0xa5213854974369584a065637087968a9628470114a327937123021450,
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 3,
    reject 0,
    color 0xa5948391170691723735a82480567a6988605a7837254956412240310,
    color 0x234a89a2916348752a483706759548a37506498791a35475121106320,
    color 0x951aa3172806839214a6577046957896a76504a438579256312240310,
    color 0xa329859080a412537784a356706829a3a476598731685497121146320,
    color 0x487159087943a5216657a1043726a8925a960487a3584984123320510,
    color 0x47362851927a684732086a5930193a75284a0979a7524883116065210,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x3a429168446935276509657a307985a572a4081823a74983123071460,
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2096 : Classical.choose (branch_form_goal 2 3 [44, 2096]) :=
  from_hybrid_partial_tree 2 3 [44, 2096] tree2096 (by decide +kernel)

private def tree2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    color 0x846493a453a7a57369932781606537876190845582694a27122051430,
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
    reject 4,
    reject 4,
    reject 4,
    color 0xa594768315767640a92a915408839a5590a4783372845648122203710,
    reject 16,
    reject 16,
    reject 16,
    color 0x5937105410488436a7a68429716948368a73590789a65337122260510,
    color 0x64793859350459a4082509a763137594a3610787a2486178122261450,
    color 0x2863549a67425768433402a6594785975a9603815928a78a112370140,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240 : Classical.choose (branch_form_goal 2 3 [44, 2240]) :=
  from_hybrid_partial_tree 2 3 [44, 2240] tree2240 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H1_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 2 3 [44] [82, 84, 162, 642, 672, 2096, 2240])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 82])).mp certify82 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 84])).mp certify84 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 162])).mp certify162 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 642])).mp certify642 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 672])).mp certify672 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 2096])).mp certify2096 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [44, 2240])).mp certify2240 ht
